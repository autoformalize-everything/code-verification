/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.FastExec.Data
public import AsmCore.Memory
public import AsmCore.Linux.State
public import AsmCore.Process.Types
public import AsmCore.Syscalls.Mm.Mmap
public import AsmCore.Syscalls.Mm.Madvise
public import AsmCore.Syscalls.Mm.Mremap
public import AsmCore.Syscalls.Fs.Open

/-!
# Layered VMA Fast Memory Engine & Interval Evaluators (`ProofLib.Core.FastExec.FastMem`)

- **Layer / Role**: ISA-agnostic, pure kernel-reducible memory engine (`ProofLibFastExecCore`,
  zero target-ISA or `Iris` dependencies).
- **Purpose & Key Exports**:
  1. `Cell` and call-by-value WHNF forcing (`forceCell`, `forcePermMeta`) plus cell accessors
     (`cellByte`, `cellPerm`, `cellVmMeta`, `cellIsLazyFree`, `cellIsAnon`, `cellMetaReadable`,
     `cellPermAnon`).
  2. `FastRegion`: immutable ELF segment region backed by `ByteTree` with lazy `.bss` zero-padding,
     fast byte and 32-bit word lookups (`get?`, `get4?`, `contains`, `lookup`, `lookup32?`), and
     unconditional equivalence to `Snapshot.loadCellAt` / `Snapshot.cellAt`.
  3. `VmaLayer` and layered `FastMem`: `O(1)` virtual-memory overlay layers (`mapZero`,
     `unmapNonFrozen`, `setPermNonFrozen`, `zeroNonFrozen`, `madvFreeNonFrozen`, `remapRw`)
     combined with per-layer sparse `DirtyMap Cell` overlays, warm-cache `pushVmaOp`, and
     base-region sharing helpers (`FastMem.baseInit`, `FastMem.withBaseDirty`).
  4. Fast kernel-reducible reads and writes (unchecked `read8`..`read128`, `readBytes`,
     `write8`..`write128`, `writeBytes`, and permission-checked `read8?`..`read128?`,
     `readBytes?`, `readCString`, `readCString?`, `write8?`..`write128?`, `writeBytes?`, plus
     frozen-executable `read32Exec?` / `fastRead32Exec?`), with exact `toMem` / `Agrees` soundness
     proofs against `AsmCore.Memory`.
  5. `O(#VMA boundaries)` interval permission evaluators (`PermSound`, `fastAllMeta`,
     `fastCountMeta`, `fastAllPerm`, `fastCanMap`, `fastAllUnmapped`, `fastAllMapped`,
     `fastAllNonFrozen`, `fastAllRw`, `fastAllRx`, `fastAllAnon`, `fastCountRw`, `fastCanRead`,
     `fastCanReadOpt`, `fastCanWrite`, `fastCanExec`, `fastCanExecFrozen`) proved identical to
     `AsmCore.Memory`'s byte-by-byte predicates.
  6. `Mem.KeepsFrozen` preservation theorems for every write and VMA operation, plus frozen
     instruction-word stability lemmas.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.FastExec

open AsmCore AsmCore.Process

/-! ## 1. Linux Memory Cell Representation & WHNF Forcing -/

/-- A single Linux virtual-memory cell matching `AsmCore.Memory.cells`. -/
abbrev Cell := Option (Option (Perm × LinuxVmMeta) × BitVec 8)

/-- Force an optional `(Perm × LinuxVmMeta)` metadata pair to constructor WHNF before invoking `k`. -/
@[expose, inline] def forcePermMeta {α : Type} (pv : Option (Perm × LinuxVmMeta))
    (k : Option (Perm × LinuxVmMeta) → α) : α :=
  Option.casesOn (motive := fun _ => α) pv (k none) fun p =>
    Perm.casesOn (motive := fun _ => α) p.1 fun r w x =>
      LinuxVmMeta.casesOn (motive := fun _ => α) p.2 fun lf an =>
        forceBool r fun r' =>
          forceBool w fun w' =>
            forceBool x fun x' =>
              forceBool lf fun lf' =>
                forceBool an fun an' =>
                  k (some ({ r := r', w := w', x := x' }, { lazyFree := lf', anon := an' }))

/-- Force a `Cell` to ground constructor WHNF before invoking `k`. -/
@[expose, inline] def forceCell {α : Type} (c : Cell) (k : Cell → α) : α :=
  Option.casesOn (motive := fun _ => α) c (k none) fun pb =>
    forcePermMeta pb.1 fun pv' =>
      forceBv8 pb.2 fun b' =>
        k (some (pv', b'))

@[simp] theorem forcePermMeta_eq {α : Type} (pv : Option (Perm × LinuxVmMeta))
    (k : Option (Perm × LinuxVmMeta) → α) :
    forcePermMeta pv k = k pv := by
  rcases pv with _ | ⟨⟨r, w, x⟩, ⟨lf, an⟩⟩
  · rfl
  · simp only [forcePermMeta, forceBool_eq]

@[simp] theorem forceCell_eq {α : Type} (c : Cell) (k : Cell → α) :
    forceCell c k = k c := by
  rcases c with _ | ⟨pv, b⟩
  · rfl
  · simp only [forceCell, forcePermMeta_eq, forceBv8_eq]

/-- Extract the byte stored in `c` (`0#8` when unmapped). -/
@[expose, inline] def cellByte : Cell → BitVec 8
  | some (_, b) => b
  | none => 0#8

/-- Extract the architectural protection bits of `c` (`none` when unmapped). -/
@[expose, inline] def cellPerm : Cell → Option Perm
  | some (some (p, _), _) => some p
  | _ => none

/-- Extract the Linux VM metadata of `c` (`none` when unmapped). -/
@[expose, inline] def cellVmMeta : Cell → Option LinuxVmMeta
  | some (some (_, v), _) => some v
  | _ => none

/-- True iff `c` is mapped and marked `lazyFree`. -/
@[expose, inline] def cellIsLazyFree : Cell → Bool
  | some (some (_, v), _) => v.lazyFree
  | _ => false

/-- True iff `c` is mapped and marked anonymous (`anon = true`). -/
@[expose, inline] def cellIsAnon : Cell → Bool
  | some (some (_, v), _) => v.anon
  | _ => false

/-- True iff OS VM metadata permits deterministic reads of `c` (`true` when unmapped or `!lazyFree`). -/
@[expose, inline] def cellMetaReadable : Cell → Bool
  | some (some (_, v), _) => !v.lazyFree
  | _ => true

/-- Extract `(perm, anon)` metadata from `c` (`none` when unmapped). -/
@[expose, inline] def cellPermAnon : Cell → Option (Perm × Bool)
  | some (some (p, v), _) => some (p, v.anon)
  | _ => none

/-- Default an optional byte to `0#8` (used for lazy `.bss` zero-padding). -/
@[expose, inline] def optByteZero : Option (BitVec 8) → BitVec 8
  | some b => b
  | none => 0#8

/-- Extract the `(Perm × LinuxVmMeta)` updated by a store to cell `c`. -/
@[expose, inline] def cellWriteMeta : Cell → Option (Perm × LinuxVmMeta)
  | some (some (p, v), _) => some (p, VmMeta.onWrite v)
  | _ => none

/-! ## 2. Immutable `ByteTree`-Backed Regions (`FastRegion`) -/

/-- Immutable mapped memory region backed by a balanced `ByteTree`.
    Addresses in `[start, start + len)` carry protection `perm`; bytes at offset `i < nonAnonLen`
    are file-backed (`anon := false`), and bytes at `nonAnonLen ≤ i < len` are anonymous
    (`anon := true`). Missing tail entries in `tree` default to `0#8` for lazy `.bss` padding. -/
structure FastRegion where
  start      : BitVec 64
  len        : Nat
  perm       : Perm
  nonAnonLen : Nat := 0
  tree       : ByteTree
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for FastRegion
end

/-- Alias for `FastRegion.start`. -/
abbrev FastRegion.base (r : FastRegion) : BitVec 64 := r.start

/-- Alias for `FastRegion.len`. -/
abbrev FastRegion.size (r : FastRegion) : Nat := r.len

/-- Linux VM metadata of `r` at byte offset `off`. -/
@[expose, inline] def FastRegion.vmetaAt (r : FastRegion) (off : Nat) : LinuxVmMeta :=
  { lazyFree := false, anon := !(off < r.nonAnonLen) }

/-- True iff `a` lies in `[r.start, r.start + r.len)` (modulo `2^64`). -/
@[expose, inline] def FastRegion.contains (r : FastRegion) (a : BitVec 64) : Bool :=
  (a - r.start).toNat < r.len

/-- Look up the byte at `a` within `r` (`none` if outside `[r.start, r.start + r.len)`). -/
@[expose] def FastRegion.get? (r : FastRegion) (a : BitVec 64) : Option (BitVec 8) :=
  let i := (a - r.start).toNat
  if i < r.len then some (optByteZero (r.tree.get? i)) else none

/-- Fast 4-byte little-endian word lookup within `r` when `[a, a + 4)` sits inside `r` and `r.tree`. -/
@[expose] def FastRegion.get4? (r : FastRegion) (a : BitVec 64) : Option (BitVec 32) :=
  let i := (a - r.start).toNat
  if i + 4 ≤ r.len && i + 4 ≤ 2 ^ 64 then r.tree.get4? i else none

/-- Build a `FastRegion` from an `AsmCore.Snapshot.Region` (preserving `nonAnonLen`). -/
@[expose] def FastRegion.ofRegion (r : Snapshot.Region) : FastRegion :=
  { start      := r.start
    len        := r.bytes.length
    perm       := r.perm
    nonAnonLen := r.nonAnonLen
    tree       := ByteTree.ofBytes r.bytes }

/-- Build a `FastRegion` from an `AsmCore.Snapshot.Region` with uniform `anon := true`
    (matching `Snapshot.cellAt`). -/
@[expose] def FastRegion.ofSnapshotRegion (r : Snapshot.Region) : FastRegion :=
  { start      := r.start
    len        := r.bytes.length
    perm       := r.perm
    nonAnonLen := 0
    tree       := ByteTree.ofBytes r.bytes }

/-- Build a `FastRegion` from a file-backed prefix `fileBytes` and zero-filled `.bss` tail up to
    `totalLen`, using a DAG-shared `ByteTree.zeroTree` for the `.bss` portion. -/
@[expose] def FastRegion.ofFileAndBss (start : BitVec 64) (totalLen : Nat) (perm : Perm)
    (nonAnonLen : Nat) (fileBytes : List (BitVec 8)) : FastRegion :=
  let fileTree := ByteTree.ofBytes fileBytes
  let tree :=
    if fileBytes.length < totalLen then
      .node fileBytes.length fileTree (ByteTree.zeroTree (totalLen - fileBytes.length))
    else
      fileTree
  { start      := start
    len        := totalLen
    perm       := perm
    nonAnonLen := nonAnonLen
    tree       := tree }

/-- Look up cell `a` in the first region of `regs` containing `a`. -/
@[expose] def FastRegion.lookup : List FastRegion → BitVec 64 → Cell
  | [], _ => none
  | r :: rest, a =>
    let i := (a - r.start).toNat
    if i < r.len then
      some (some (r.perm, r.vmetaAt i), optByteZero (r.tree.get? i))
    else FastRegion.lookup rest a

/-- Fast 32-bit little-endian lookup across `regs`:
    - `some (some w)`: `[a, a + 4)` lies in one region with word `w`;
    - `some none`: `[a, a + 4)` misses all regions in `regs`;
    - `none`: straddles a region boundary or tree gap (fall back to byte reads). -/
@[expose] def FastRegion.lookup32? : List FastRegion → BitVec 64 → Option (Option (BitVec 32))
  | [], _ => some none
  | r :: rest, a =>
    let i := (a - r.start).toNat
    if i + 4 ≤ r.len && i + 4 ≤ 2 ^ 64 then
      Option.casesOn (motive := fun _ => Option (Option (BitVec 32))) (r.tree.get4? i)
        none fun w => some (some w)
    else if r.len ≤ i && i + 4 ≤ 2 ^ 64 then FastRegion.lookup32? rest a
    else none

theorem FastRegion.lookup_eq_loadCellAt (regs : List Snapshot.Region) (a : BitVec 64) :
    FastRegion.lookup (regs.map FastRegion.ofRegion) a = Snapshot.loadCellAt regs a := by
  induction regs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, FastRegion.lookup, FastRegion.ofRegion, FastRegion.vmetaAt,
      Snapshot.loadCellAt, List.findSome?_cons]
    by_cases hi : (a - r.start).toNat < r.bytes.length
    · have hg : (ByteTree.ofBytes r.bytes).get? (a - r.start).toNat = some (r.bytes[(a - r.start).toNat]'hi) := by
        rw [ByteTree.get?_ofBytes, List.getElem?_eq_getElem hi]
      simp only [hi, ↓reduceIte, ↓reduceDIte, hg, optByteZero]
      congr 2; split <;> simp_all
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      exact ih

theorem FastRegion.lookup_eq_cellAt (regs : List Snapshot.Region) (a : BitVec 64) :
    FastRegion.lookup (regs.map FastRegion.ofSnapshotRegion) a = Snapshot.cellAt regs a := by
  induction regs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, FastRegion.lookup, FastRegion.ofSnapshotRegion, FastRegion.vmetaAt,
      Snapshot.cellAt, List.findSome?_cons]
    by_cases hi : (a - r.start).toNat < r.bytes.length
    · have hg : (ByteTree.ofBytes r.bytes).get? (a - r.start).toNat = some (r.bytes[(a - r.start).toNat]'hi) := by
        rw [ByteTree.get?_ofBytes, List.getElem?_eq_getElem hi]
      simp only [hi, ↓reduceIte, ↓reduceDIte, hg, optByteZero, Nat.not_lt_zero, decide_false,
        Bool.not_false]
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      exact ih

theorem FastRegion.ofFileAndBss_tree_matches {start : BitVec 64} {totalLen : Nat} {perm : Perm}
    {nonAnonLen : Nat} {fileBytes : List (BitVec 8)} (hle : fileBytes.length ≤ totalLen) :
    (FastRegion.ofFileAndBss start totalLen perm nonAnonLen fileBytes).tree.Matches
      (fileBytes ++ List.replicate (totalLen - fileBytes.length) 0#8) := by
  unfold FastRegion.ofFileAndBss
  dsimp only
  by_cases hlt : fileBytes.length < totalLen
  · simp only [hlt, ↓reduceIte]
    exact ByteTree.matches_node (ByteTree.ofBytes_matches fileBytes)
      (ByteTree.zeroTree_matches (totalLen - fileBytes.length))
  · have heq : totalLen - fileBytes.length = 0 := by omega
    simp only [hlt, ↓reduceIte, heq, List.replicate_zero, List.append_nil]
    exact ByteTree.ofBytes_matches fileBytes

private theorem bv64_sub_add_toNat {a b : BitVec 64} {k : Nat}
    (hno : (a - b).toNat + k < 2 ^ 64) :
    ((a + BitVec.ofNat 64 k) - b).toNat = (a - b).toNat + k := by
  have hsub : (a + BitVec.ofNat 64 k) - b = (a - b) + BitVec.ofNat 64 k := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) (-b),
      ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  rw [hsub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem FastRegion.lookup32?_eq_some {regs : List FastRegion} {a : BitVec 64} {w : BitVec 32}
    (h : FastRegion.lookup32? regs a = some (some w)) :
    ∃ b0 b1 b2 b3 pv0 pv1 pv2 pv3,
      FastRegion.lookup regs (a + 0#64) = some (some pv0, b0) ∧
      FastRegion.lookup regs (a + 1#64) = some (some pv1, b1) ∧
      FastRegion.lookup regs (a + 2#64) = some (some pv2, b2) ∧
      FastRegion.lookup regs (a + 3#64) = some (some pv3, b3) ∧
      w = b3 ++ b2 ++ b1 ++ b0 := by
  induction regs with
  | nil => cases h
  | cons r rest ih =>
    unfold FastRegion.lookup32? at h
    dsimp only at h
    by_cases h1 : (a - r.start).toNat + 4 ≤ r.len ∧ (a - r.start).toNat + 4 ≤ 2 ^ 64
    · have hb1 : (decide ((a - r.start).toNat + 4 ≤ r.len) &&
          decide ((a - r.start).toNat + 4 ≤ 2 ^ 64)) = true := by
        simp only [h1.1, h1.2, decide_true, Bool.and_self]
      simp only [hb1, ↓reduceIte] at h
      cases hg4 : r.tree.get4? (a - r.start).toNat with
      | none => rw [hg4] at h; cases h
      | some w0 =>
        rw [hg4] at h; injection h with h2; injection h2 with hw; subst hw
        obtain ⟨b0, b1, b2, b3, g0, g1, g2, g3, rfl⟩ :=
          (ByteTree.get4?_eq_some r.tree (a - r.start).toNat w0).mp hg4
        have hk0 : (a + 0#64 - r.start).toNat = (a - r.start).toNat := by simp
        have hk1 : (a + 1#64 - r.start).toNat = (a - r.start).toNat + 1 :=
          bv64_sub_add_toNat (a := a) (b := r.start) (k := 1) (by omega)
        have hk2 : (a + 2#64 - r.start).toNat = (a - r.start).toNat + 2 :=
          bv64_sub_add_toNat (a := a) (b := r.start) (k := 2) (by omega)
        have hk3 : (a + 3#64 - r.start).toNat = (a - r.start).toNat + 3 :=
          bv64_sub_add_toNat (a := a) (b := r.start) (k := 3) (by omega)
        refine ⟨b0, b1, b2, b3,
          (r.perm, r.vmetaAt (a - r.start).toNat),
          (r.perm, r.vmetaAt ((a - r.start).toNat + 1)),
          (r.perm, r.vmetaAt ((a - r.start).toNat + 2)),
          (r.perm, r.vmetaAt ((a - r.start).toNat + 3)),
          ?_, ?_, ?_, ?_, rfl⟩ <;>
          simp only [FastRegion.lookup, hk0, hk1, hk2, hk3,
            show (a - r.start).toNat < r.len by omega,
            show (a - r.start).toNat + 1 < r.len by omega,
            show (a - r.start).toNat + 2 < r.len by omega,
            show (a - r.start).toNat + 3 < r.len by omega,
            ↓reduceIte, g0, g1, g2, g3, optByteZero]
    · have hb1 : (decide ((a - r.start).toNat + 4 ≤ r.len) &&
          decide ((a - r.start).toNat + 4 ≤ 2 ^ 64)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases ha : (a - r.start).toNat + 4 ≤ r.len
        · exact Or.inr (fun hb => h1 ⟨ha, hb⟩)
        · exact Or.inl ha
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : r.len ≤ (a - r.start).toNat ∧ (a - r.start).toNat + 4 ≤ 2 ^ 64
      · have hb2 : (decide (r.len ≤ (a - r.start).toNat) &&
            decide ((a - r.start).toNat + 4 ≤ 2 ^ 64)) = true := by
          simp only [h2.1, h2.2, decide_true, Bool.and_self]
        simp only [hb2, ↓reduceIte] at h
        have hk0 : (a + 0#64 - r.start).toNat = (a - r.start).toNat := by simp
        have hk1 : (a + 1#64 - r.start).toNat = (a - r.start).toNat + 1 :=
          bv64_sub_add_toNat (a := a) (b := r.start) (k := 1) (by omega)
        have hk2 : (a + 2#64 - r.start).toNat = (a - r.start).toNat + 2 :=
          bv64_sub_add_toNat (a := a) (b := r.start) (k := 2) (by omega)
        have hk3 : (a + 3#64 - r.start).toNat = (a - r.start).toNat + 3 :=
          bv64_sub_add_toNat (a := a) (b := r.start) (k := 3) (by omega)
        obtain ⟨b0, b1, b2, b3, pv0, pv1, pv2, pv3, l0, l1, l2, l3, rw_eq⟩ := ih h
        refine ⟨b0, b1, b2, b3, pv0, pv1, pv2, pv3, ?_, ?_, ?_, ?_, rw_eq⟩ <;>
          simp only [FastRegion.lookup, hk0, hk1, hk2, hk3,
            show ¬ ((a - r.start).toNat < r.len) by omega,
            show ¬ ((a - r.start).toNat + 1 < r.len) by omega,
            show ¬ ((a - r.start).toNat + 2 < r.len) by omega,
            show ¬ ((a - r.start).toNat + 3 < r.len) by omega,
            ↓reduceIte]
        · exact l0
        · exact l1
        · exact l2
        · exact l3
      · have hb2 : (decide (r.len ≤ (a - r.start).toNat) &&
            decide ((a - r.start).toNat + 4 ≤ 2 ^ 64)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_cases ha : r.len ≤ (a - r.start).toNat
          · exact Or.inr (fun hb => h2 ⟨ha, hb⟩)
          · exact Or.inl ha
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
        cases h

private theorem FastRegion.lookup32?_eq_none {regs : List FastRegion} {a : BitVec 64}
    (h : FastRegion.lookup32? regs a = some none) (k : Nat) (hk : k < 4) :
    FastRegion.lookup regs (a + BitVec.ofNat 64 k) = none := by
  induction regs with
  | nil => rfl
  | cons r rest ih =>
    unfold FastRegion.lookup32? at h
    dsimp only at h
    by_cases h1 : (a - r.start).toNat + 4 ≤ r.len ∧ (a - r.start).toNat + 4 ≤ 2 ^ 64
    · have hb1 : (decide ((a - r.start).toNat + 4 ≤ r.len) &&
          decide ((a - r.start).toNat + 4 ≤ 2 ^ 64)) = true := by
        simp only [h1.1, h1.2, decide_true, Bool.and_self]
      simp only [hb1, ↓reduceIte] at h
      cases hg4 : r.tree.get4? (a - r.start).toNat with
      | none => rw [hg4] at h; cases h
      | some w0 => rw [hg4] at h; cases h
    · have hb1 : (decide ((a - r.start).toNat + 4 ≤ r.len) &&
          decide ((a - r.start).toNat + 4 ≤ 2 ^ 64)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases ha : (a - r.start).toNat + 4 ≤ r.len
        · exact Or.inr (fun hb => h1 ⟨ha, hb⟩)
        · exact Or.inl ha
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : r.len ≤ (a - r.start).toNat ∧ (a - r.start).toNat + 4 ≤ 2 ^ 64
      · have hb2 : (decide (r.len ≤ (a - r.start).toNat) &&
            decide ((a - r.start).toNat + 4 ≤ 2 ^ 64)) = true := by
          simp only [h2.1, h2.2, decide_true, Bool.and_self]
        simp only [hb2, ↓reduceIte] at h
        have hkk : (a + BitVec.ofNat 64 k - r.start).toNat = (a - r.start).toNat + k :=
          bv64_sub_add_toNat (a := a) (b := r.start) (k := k) (by omega)
        simp only [FastRegion.lookup, hkk, show ¬ ((a - r.start).toNat + k < r.len) by omega,
          ↓reduceIte]
        exact ih h
      · have hb2 : (decide (r.len ≤ (a - r.start).toNat) &&
            decide ((a - r.start).toNat + 4 ≤ 2 ^ 64)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_cases ha : r.len ≤ (a - r.start).toNat
          · exact Or.inr (fun hb => h2 ⟨ha, hb⟩)
          · exact Or.inl ha
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
        cases h

/-! ## 3. Layered `VmaLayer` & `FastMem` Model -/

/-- `O(1)` virtual-memory overlay operations corresponding to Linux `mmap`, `brk`, `munmap`,
    `mprotect`, `madvise`, `mremap`, and bulk byte-block writes. -/
inductive VmaLayer where
  | mapZero (base : BitVec 64) (len : Nat) (perm : Perm) (anon : Bool := true)
  | unmapNonFrozen (base : BitVec 64) (len : Nat)
  | setPermNonFrozen (base : BitVec 64) (len : Nat) (perm : Perm)
  | zeroNonFrozen (base : BitVec 64) (len : Nat)
  | madvFreeNonFrozen (base : BitVec 64) (len : Nat)
  | remapRw (oldBase : BitVec 64) (oldSize : Nat) (newBase : BitVec 64) (newSize : Nat)
  | writeBlock (base : BitVec 64) (len : Nat) (bs : List (BitVec 8)) (tree : ByteTree)
      (hmatch : tree.Matches bs ∧ bs.length = len)

instance : Inhabited VmaLayer := ⟨.unmapNonFrozen 0#64 0⟩

instance : Repr VmaLayer where
  reprPrec op _ :=
    match op with
    | .mapZero b l p a => s!"VmaLayer.mapZero {repr b} {l} {repr p} {a}"
    | .unmapNonFrozen b l => s!"VmaLayer.unmapNonFrozen {repr b} {l}"
    | .setPermNonFrozen b l p => s!"VmaLayer.setPermNonFrozen {repr b} {l} {repr p}"
    | .zeroNonFrozen b l => s!"VmaLayer.zeroNonFrozen {repr b} {l}"
    | .madvFreeNonFrozen b l => s!"VmaLayer.madvFreeNonFrozen {repr b} {l}"
    | .remapRw ob ol nb nl => s!"VmaLayer.remapRw {repr ob} {ol} {repr nb} {nl}"
    | .writeBlock b l _ _ _ => s!"VmaLayer.writeBlock {repr b} {l}"

instance : DecidableEq VmaLayer := fun x y =>
  match x, y with
  | .mapZero b1 l1 p1 a1, .mapZero b2 l2 p2 a2 =>
    if h : b1 = b2 ∧ l1 = l2 ∧ p1 = p2 ∧ a1 = a2 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl, rfl⟩)
  | .unmapNonFrozen b1 l1, .unmapNonFrozen b2 l2 =>
    if h : b1 = b2 ∧ l1 = l2 then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl⟩)
  | .setPermNonFrozen b1 l1 p1, .setPermNonFrozen b2 l2 p2 =>
    if h : b1 = b2 ∧ l1 = l2 ∧ p1 = p2 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl⟩)
  | .zeroNonFrozen b1 l1, .zeroNonFrozen b2 l2 =>
    if h : b1 = b2 ∧ l1 = l2 then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl⟩)
  | .madvFreeNonFrozen b1 l1, .madvFreeNonFrozen b2 l2 =>
    if h : b1 = b2 ∧ l1 = l2 then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl⟩)
  | .remapRw ob1 ol1 nb1 nl1, .remapRw ob2 ol2 nb2 nl2 =>
    if h : ob1 = ob2 ∧ ol1 = ol2 ∧ nb1 = nb2 ∧ nl1 = nl2 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl, rfl⟩)
  | .writeBlock b1 l1 bs1 t1 _, .writeBlock b2 l2 bs2 t2 _ =>
    if h : b1 = b2 ∧ l1 = l2 ∧ bs1 = bs2 ∧ t1 = t2 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl, rfl⟩)
  | .mapZero _ _ _ _, .unmapNonFrozen _ _
  | .mapZero _ _ _ _, .setPermNonFrozen _ _ _
  | .mapZero _ _ _ _, .zeroNonFrozen _ _
  | .mapZero _ _ _ _, .madvFreeNonFrozen _ _
  | .mapZero _ _ _ _, .remapRw _ _ _ _
  | .mapZero _ _ _ _, .writeBlock _ _ _ _ _
  | .unmapNonFrozen _ _, .mapZero _ _ _ _
  | .unmapNonFrozen _ _, .setPermNonFrozen _ _ _
  | .unmapNonFrozen _ _, .zeroNonFrozen _ _
  | .unmapNonFrozen _ _, .madvFreeNonFrozen _ _
  | .unmapNonFrozen _ _, .remapRw _ _ _ _
  | .unmapNonFrozen _ _, .writeBlock _ _ _ _ _
  | .setPermNonFrozen _ _ _, .mapZero _ _ _ _
  | .setPermNonFrozen _ _ _, .unmapNonFrozen _ _
  | .setPermNonFrozen _ _ _, .zeroNonFrozen _ _
  | .setPermNonFrozen _ _ _, .madvFreeNonFrozen _ _
  | .setPermNonFrozen _ _ _, .remapRw _ _ _ _
  | .setPermNonFrozen _ _ _, .writeBlock _ _ _ _ _
  | .zeroNonFrozen _ _, .mapZero _ _ _ _
  | .zeroNonFrozen _ _, .unmapNonFrozen _ _
  | .zeroNonFrozen _ _, .setPermNonFrozen _ _ _
  | .zeroNonFrozen _ _, .madvFreeNonFrozen _ _
  | .zeroNonFrozen _ _, .remapRw _ _ _ _
  | .zeroNonFrozen _ _, .writeBlock _ _ _ _ _
  | .madvFreeNonFrozen _ _, .mapZero _ _ _ _
  | .madvFreeNonFrozen _ _, .unmapNonFrozen _ _
  | .madvFreeNonFrozen _ _, .setPermNonFrozen _ _ _
  | .madvFreeNonFrozen _ _, .zeroNonFrozen _ _
  | .madvFreeNonFrozen _ _, .remapRw _ _ _ _
  | .madvFreeNonFrozen _ _, .writeBlock _ _ _ _ _
  | .remapRw _ _ _ _, .mapZero _ _ _ _
  | .remapRw _ _ _ _, .unmapNonFrozen _ _
  | .remapRw _ _ _ _, .setPermNonFrozen _ _ _
  | .remapRw _ _ _ _, .zeroNonFrozen _ _
  | .remapRw _ _ _ _, .madvFreeNonFrozen _ _
  | .remapRw _ _ _ _, .writeBlock _ _ _ _ _
  | .writeBlock _ _ _ _ _, .mapZero _ _ _ _
  | .writeBlock _ _ _ _ _, .unmapNonFrozen _ _
  | .writeBlock _ _ _ _ _, .setPermNonFrozen _ _ _
  | .writeBlock _ _ _ _ _, .zeroNonFrozen _ _
  | .writeBlock _ _ _ _ _, .madvFreeNonFrozen _ _
  | .writeBlock _ _ _ _ _, .remapRw _ _ _ _ => isFalse (by intro h; cases h)

/-- Layered sparse virtual memory:
    - `init baseRegs stackBase stackLen dirty`: immutable `ByteTree`-backed ELF regions plus lazy
      zero-initialized RW stack `[stackBase, stackBase + stackLen)` beneath a sparse `DirtyMap`.
    - `vmaOp prev op dirty`: an `O(1)` `VmaLayer` over `prev` beneath a fresh `DirtyMap` overlay
      capturing subsequent stores. -/
inductive FastMem where
  | init (baseRegs : List FastRegion) (stackBase : BitVec 64) (stackLen : Nat) (dirty : DirtyMap Cell)
  | vmaOp (prev : FastMem) (op : VmaLayer) (dirty : DirtyMap Cell)
  deriving Repr, Inhabited

@[simp] theorem DirtyMap.get?_none {α : Type} (a : BitVec 64) :
    DirtyMap.get? (.none : DirtyMap α) a = none := rfl

/-- Empty unmapped `FastMem`. -/
@[expose] def FastMem.empty : FastMem := .init [] 0#64 0 .none

/-- Construct an initial `FastMem` with empty dirty cache from base regions and stack range. -/
@[expose] def FastMem.initEmpty (baseRegs : List FastRegion) (stackBase : BitVec 64)
    (stackLen : Nat) : FastMem :=
  .init baseRegs stackBase stackLen .none

/-- Construct an initial `FastMem` from base regions and stack bounds `[stackLo, stackHi)`. -/
@[expose] def FastMem.ofStackRange (baseRegs : List FastRegion) (stackLo stackHi : BitVec 64) :
    FastMem :=
  .init baseRegs stackLo (stackHi - stackLo).toNat .none

/-- Extract the underlying `(baseRegs, stackBase, stackLen)` triple from the bottom `.init` layer
    of `fm`, discarding all `VmaLayer` overlays and `DirtyMap` entries. -/
@[expose] def FastMem.baseInit : FastMem → List FastRegion × BitVec 64 × Nat
  | .init baseRegs stackBase stackLen _ => (baseRegs, stackBase, stackLen)
  | .vmaOp prev _ _ => prev.baseInit

/-- Reconstruct a base `.init` `FastMem` sharing the bottom `(baseRegs, stackBase, stackLen)` of
    `initMem` with a replacement `dirty0 : DirtyMap Cell`, avoiding re-serializing immutable base
    regions in checkpoint constructors. -/
@[expose] def FastMem.withBaseDirty : FastMem → DirtyMap Cell → FastMem
  | .init baseRegs stackBase stackLen _, dirty0 => .init baseRegs stackBase stackLen dirty0
  | .vmaOp prev _ _, dirty0 => prev.withBaseDirty dirty0

@[simp] theorem FastMem.baseInit_init (baseRegs : List FastRegion) (stackBase : BitVec 64)
    (stackLen : Nat) (dirty : DirtyMap Cell) :
    (FastMem.init baseRegs stackBase stackLen dirty).baseInit =
      (baseRegs, stackBase, stackLen) := rfl

@[simp] theorem FastMem.baseInit_vmaOp (prev : FastMem) (op : VmaLayer) (dirty : DirtyMap Cell) :
    (FastMem.vmaOp prev op dirty).baseInit = prev.baseInit := rfl

@[simp] theorem FastMem.baseInit_initEmpty (baseRegs : List FastRegion) (stackBase : BitVec 64)
    (stackLen : Nat) :
    (FastMem.initEmpty baseRegs stackBase stackLen).baseInit =
      (baseRegs, stackBase, stackLen) := rfl

@[simp] theorem FastMem.withBaseDirty_init (baseRegs : List FastRegion) (stackBase : BitVec 64)
    (stackLen : Nat) (dirty dirty0 : DirtyMap Cell) :
    (FastMem.init baseRegs stackBase stackLen dirty).withBaseDirty dirty0 =
      .init baseRegs stackBase stackLen dirty0 := rfl

@[simp] theorem FastMem.withBaseDirty_vmaOp (prev : FastMem) (op : VmaLayer)
    (dirty dirty0 : DirtyMap Cell) :
    (FastMem.vmaOp prev op dirty).withBaseDirty dirty0 = prev.withBaseDirty dirty0 := rfl

@[simp] theorem FastMem.withBaseDirty_initEmpty (baseRegs : List FastRegion)
    (stackBase : BitVec 64) (stackLen : Nat) (dirty0 : DirtyMap Cell) :
    (FastMem.initEmpty baseRegs stackBase stackLen).withBaseDirty dirty0 =
      .init baseRegs stackBase stackLen dirty0 := rfl

theorem FastMem.withBaseDirty_eq_init (fm : FastMem) (dirty0 : DirtyMap Cell) :
    fm.withBaseDirty dirty0 = .init fm.baseInit.1 fm.baseInit.2.1 fm.baseInit.2.2 dirty0 := by
  induction fm with
  | init _ _ _ _ => rfl
  | vmaOp prev _ _ ih => exact ih

@[simp] theorem FastMem.baseInit_withBaseDirty (fm : FastMem) (dirty0 : DirtyMap Cell) :
    (fm.withBaseDirty dirty0).baseInit = fm.baseInit := by
  rw [FastMem.withBaseDirty_eq_init]
  rfl

@[simp] theorem FastMem.withBaseDirty_withBaseDirty (fm : FastMem)
    (dirty1 dirty2 : DirtyMap Cell) :
    (fm.withBaseDirty dirty1).withBaseDirty dirty2 = fm.withBaseDirty dirty2 := by
  rw [FastMem.withBaseDirty_eq_init, FastMem.baseInit_withBaseDirty, ← FastMem.withBaseDirty_eq_init]

theorem FastMem.withBaseDirty_eq_of_baseInit_eq {fm1 fm2 : FastMem}
    (h : fm1.baseInit = fm2.baseInit) (dirty0 : DirtyMap Cell) :
    fm1.withBaseDirty dirty0 = fm2.withBaseDirty dirty0 := by
  rw [FastMem.withBaseDirty_eq_init, FastMem.withBaseDirty_eq_init, h]

/-- Fallback from base regions to the lazy zero-initialized RW stack range `[stackBase, stackBase + stackLen)`. -/
@[expose, inline] def fallbackStack (stackBase : BitVec 64) (stackLen : Nat) (a : BitVec 64) :
    Cell → Cell
  | some (some pv, b) => some (some pv, b)
  | baseCell =>
    if (a - stackBase).toNat < stackLen then some (some (Perm.rw, {}), 0#8)
    else baseCell

/-- Single-cell transition for `VmaLayer.mapZero`. -/
@[expose, inline] def applyMapZeroCell (base : BitVec 64) (len : Nat) (perm : Perm) (anon : Bool)
    (a : BitVec 64) : Cell → Cell
  | some (some pv, b) => some (some pv, b)
  | baseCell =>
    if (a - base).toNat < len then
      some (some (perm, { lazyFree := false, anon := anon }), 0#8)
    else baseCell

/-- Single-cell transition for `VmaLayer.unmapNonFrozen`. -/
@[expose, inline] def applyUnmapCell (base : BitVec 64) (len : Nat) (baseCell : Cell)
    (a : BitVec 64) : Cell :=
  if (a - base).toNat < len && !(cellPerm baseCell).frozen then none else baseCell

/-- Single-cell transition for `VmaLayer.setPermNonFrozen`. -/
@[expose, inline] def applySetPermCell (base : BitVec 64) (len : Nat) (perm : Perm)
    (baseCell : Cell) (a : BitVec 64) : Cell :=
  let p := cellPerm baseCell
  if (a - base).toNat < len && p.mapped && !p.frozen then
    some (some (perm, { lazyFree := cellIsLazyFree baseCell, anon := cellIsAnon baseCell }),
      cellByte baseCell)
  else baseCell

/-- Single-cell transition for `VmaLayer.zeroNonFrozen`. -/
@[expose, inline] def applyZeroCell (base : BitVec 64) (len : Nat) (baseCell : Cell)
    (a : BitVec 64) : Cell :=
  let p := cellPerm baseCell
  if (a - base).toNat < len && p.mapped && !p.frozen then
    some (p.map (fun q => (q, { lazyFree := false, anon := cellIsAnon baseCell })), 0#8)
  else baseCell

/-- Single-cell transition for `VmaLayer.madvFreeNonFrozen`. -/
@[expose, inline] def applyMadvFreeCell (base : BitVec 64) (len : Nat) (baseCell : Cell)
    (a : BitVec 64) : Cell :=
  let p := cellPerm baseCell
  if (a - base).toNat < len && p.mapped && !p.frozen then
    some (p.map (fun q => (q, { lazyFree := true, anon := cellIsAnon baseCell })),
      cellByte baseCell)
  else baseCell

/-- Single-cell transition for `VmaLayer.writeBlock`.
    Preserves architectural permissions and `anon`, clears `lazyFree`, and unconditionally
    preserves frozen cells. -/
@[expose, inline] def applyWriteBlockCell (base : BitVec 64) (len : Nat) (tree : ByteTree)
    (baseCell : Cell) (a : BitVec 64) : Cell :=
  if (a - base).toNat < len && !(cellPerm baseCell).frozen then
    Option.casesOn (motive := fun _ => Cell) (tree.get? (a - base).toNat) baseCell fun b =>
      some (cellWriteMeta baseCell, b)
  else baseCell

/-- Look up the exact `Cell` at address `a` in `fm`. -/
@[expose] def FastMem.lookup : FastMem → BitVec 64 → Cell
  | .init baseRegs stackBase stackLen dirty, a =>
    Option.casesOn (motive := fun _ => Cell) (dirty.get? a)
      (fallbackStack stackBase stackLen a (FastRegion.lookup baseRegs a))
      id
  | .vmaOp prev op dirty, a =>
    Option.casesOn (motive := fun _ => Cell) (dirty.get? a)
      (VmaLayer.casesOn (motive := fun _ => Cell) op
        (fun base len perm anon => applyMapZeroCell base len perm anon a (prev.lookup a))
        (fun base len => applyUnmapCell base len (prev.lookup a) a)
        (fun base len perm => applySetPermCell base len perm (prev.lookup a) a)
        (fun base len => applyZeroCell base len (prev.lookup a) a)
        (fun base len => applyMadvFreeCell base len (prev.lookup a) a)
        (fun oldBase oldSize newBase newSize =>
          let cur := prev.lookup a
          if (cellPerm cur).frozen then cur
          else if (a - newBase).toNat < newSize then
            let off := (a - newBase).toNat
            if off < oldSize then
              let src := prev.lookup (oldBase + BitVec.ofNat 64 off)
              some (some (Perm.rw, { lazyFree := cellIsLazyFree src, anon := cellIsAnon src }),
                cellByte src)
            else
              some (some (Perm.rw, {}), 0#8)
          else if (a - oldBase).toNat < oldSize then none
          else cur)
        (fun base len _ tree _ => applyWriteBlockCell base len tree (prev.lookup a) a))
      id

/-- Alias for `FastMem.lookup`. -/
abbrev FastMem.cellAt := FastMem.lookup

/-- Convert `fm : FastMem` to its semantic `AsmCore.Memory`. -/
@[expose] def FastMem.toMem (fm : FastMem) : Memory := ⟨fm.lookup⟩

/-- Extensional agreement between `fm : FastMem` and `m : AsmCore.Memory`. -/
@[expose] def FastMem.Agrees (fm : FastMem) (m : Memory) : Prop :=
  ∀ a, fm.cellAt a = m.cells a

theorem FastMem.agrees_toMem (fm : FastMem) : fm.Agrees fm.toMem :=
  fun _ => rfl

theorem FastMem.toMem_eq_of_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m) :
    fm.toMem = m :=
  Mem.ext (funext h)

theorem FastMem.agrees_iff_toMem_eq (fm : FastMem) (m : Memory) :
    fm.Agrees m ↔ fm.toMem = m :=
  ⟨FastMem.toMem_eq_of_agrees, fun h a => by rw [← h]; rfl⟩

/-- Access the top-level `DirtyMap` overlay of `fm`. -/
@[expose, inline] def FastMem.dirty : FastMem → DirtyMap Cell
  | .init _ _ _ dirty => dirty
  | .vmaOp _ _ dirty => dirty

@[simp] theorem FastMem.dirty_withBaseDirty (fm : FastMem) (dirty0 : DirtyMap Cell) :
    (fm.withBaseDirty dirty0).dirty = dirty0 := by
  rw [FastMem.withBaseDirty_eq_init]
  rfl

theorem FastMem.lookup_withBaseDirty (fm : FastMem) (dirty0 : DirtyMap Cell) (a : BitVec 64) :
    (fm.withBaseDirty dirty0).lookup a =
      Option.casesOn (motive := fun _ => Cell) (dirty0.get? a)
        (fallbackStack fm.baseInit.2.1 fm.baseInit.2.2 a (FastRegion.lookup fm.baseInit.1 a))
        id := by
  rw [FastMem.withBaseDirty_eq_init]
  rfl

theorem FastMem.lookup_withBaseDirty_none (fm : FastMem) (a : BitVec 64) :
    (fm.withBaseDirty .none).lookup a =
      fallbackStack fm.baseInit.2.1 fm.baseInit.2.2 a (FastRegion.lookup fm.baseInit.1 a) := by
  rw [FastMem.lookup_withBaseDirty]
  rfl

/-- Architectural permission at `a` in `fm`. -/
@[expose, inline] def FastMem.perm (fm : FastMem) (a : BitVec 64) : Option Perm :=
  cellPerm (fm.lookup a)

/-- Linux VM metadata at `a` in `fm`. -/
@[expose, inline] def FastMem.vmMeta (fm : FastMem) (a : BitVec 64) : Option LinuxVmMeta :=
  cellVmMeta (fm.lookup a)

/-- True iff byte `a` is mapped and marked `lazyFree` in `fm`. -/
@[expose, inline] def FastMem.isLazyFree (fm : FastMem) (a : BitVec 64) : Bool :=
  cellIsLazyFree (fm.lookup a)

/-- True iff byte `a` is mapped anonymous in `fm`. -/
@[expose, inline] def FastMem.isAnon (fm : FastMem) (a : BitVec 64) : Bool :=
  cellIsAnon (fm.lookup a)

/-- True iff OS VM metadata permits deterministic reads at `a` in `fm`. -/
@[expose, inline] def FastMem.metaReadable (fm : FastMem) (a : BitVec 64) : Bool :=
  cellMetaReadable (fm.lookup a)

theorem FastMem.perm_eq (fm : FastMem) (a : BitVec 64) : fm.perm a = fm.toMem.perm a := by
  simp only [FastMem.perm, FastMem.toMem, Mem.perm]
  rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

theorem FastMem.vmMeta_eq (fm : FastMem) (a : BitVec 64) : fm.vmMeta a = fm.toMem.vmMeta a := by
  simp only [FastMem.vmMeta, FastMem.toMem, Mem.vmMeta]
  rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

theorem FastMem.isLazyFree_eq (fm : FastMem) (a : BitVec 64) :
    fm.isLazyFree a = fm.toMem.isLazyFree a := by
  simp only [FastMem.isLazyFree, FastMem.toMem, Mem.isLazyFree]
  rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

theorem FastMem.isAnon_eq (fm : FastMem) (a : BitVec 64) : fm.isAnon a = fm.toMem.isAnon a := by
  simp only [FastMem.isAnon, FastMem.toMem, Mem.isAnon]
  rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

theorem FastMem.metaReadable_eq (fm : FastMem) (a : BitVec 64) :
    fm.metaReadable a = fm.toMem.metaReadable a := by
  simp only [FastMem.metaReadable, FastMem.toMem, Mem.metaReadable]
  rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

/-! ### 3a. Sparse `DirtyMap` Range Predicates & Unconditional Non-Frozen Check -/

/-- Force `n` to a ground `Nat` literal while supplying the equality `n = m` to `k`. -/
@[expose, inline] def forceNatEq {α : Type} (n : Nat) (k : (m : Nat) → n = m → α) : α :=
  Nat.casesOn (motive := fun x => n + 1 = x → α) (n + 1)
    (fun h => False.elim (Nat.succ_ne_zero n h))
    (fun m h => k m (Nat.succ.inj h))
    rfl

@[simp] theorem forceNatEq_eq {α : Type} (n : Nat) (k : (m : Nat) → n = m → α) :
    forceNatEq n k = k n rfl := rfl

/-- `O(1)` check that modular 64-bit half-open intervals `[a, a + lenA)` and `[b, b + lenB)`
    are disjoint. -/
@[expose, inline] def rangeDisjoint (a : BitVec 64) (lenA : Nat) (b : BitVec 64)
    (lenB : Nat) : Bool :=
  lenA == 0 || lenB == 0 ||
    (let d := (a - b).toNat; decide (lenB ≤ d) && decide (d + lenA ≤ 2 ^ 64))

private theorem rangeDisjoint_sound {a b : BitVec 64} {lenA lenB : Nat}
    (h : rangeDisjoint a lenA b lenB = true) {k : Nat} (hk : k < lenA) :
    ¬ ((a + BitVec.ofNat 64 k - b).toNat < lenB) := by
  unfold rangeDisjoint at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨h1, h2⟩
  · omega
  · omega
  · have hsub := bv64_sub_add_toNat (a := a) (b := b) (k := k) (by omega)
    omega

/-- `O(#regions)` check that no byte in `[addr, addr + len)` hits a frozen region in `regs`. -/
@[expose] def FastRegion.allNonFrozen : List FastRegion → BitVec 64 → Nat → Bool
  | [], _, _ => true
  | r :: rest, addr, len =>
    (!r.perm.frozen || rangeDisjoint addr len r.start r.len) &&
      FastRegion.allNonFrozen rest addr len

private theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

private theorem FastRegion.allNonFrozen_sound {regs : List FastRegion} {addr : BitVec 64}
    {len : Nat} (h : FastRegion.allNonFrozen regs addr len = true) {k : Nat} (hk : k < len) :
    (cellPerm (FastRegion.lookup regs (addr + BitVec.ofNat 64 k))).frozen = false := by
  induction regs with
  | nil => rfl
  | cons r rest ih =>
    simp only [FastRegion.allNonFrozen, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [FastRegion.lookup]
    by_cases hin : (addr + BitVec.ofNat 64 k - r.start).toNat < r.len
    · simp only [hin, ↓reduceIte, cellPerm, Option.frozen]
      rcases h.1 with hnf | hdisj
      · exact eq_false_of_not_eq_true hnf
      · exact absurd hin (rangeDisjoint_sound hdisj hk)
    · simp only [hin, ↓reduceIte]
      exact ih h.2

/-- Check a single child `idx` of an `Oct1` covering `[idx * blk, (idx + 1) * blk)` against
    relative query range `[lo, hi)`. -/
@[expose, inline] def oct1ChildRangeAll {α : Type} (blk : Nat) (childOk : Nat → Nat → α → Bool)
    (lo hi idx : Nat) (c : α) : Bool :=
  let start := idx * blk
  let stop := start + blk
  if lo < stop && start < hi then
    childOk (lo - start) (min (hi - start) blk) c
  else true

/-- Check `childOk` on every occupied child of an `Oct1 α` overlapping relative range `[lo, hi)`. -/
@[expose] def oct1RangeAll {α : Type} (blk : Nat) (childOk : Nat → Nat → α → Bool)
    (lo hi : Nat) : Oct1 α → Bool
  | .none => true
  | .branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    oct1ChildRangeAll blk childOk lo hi 0 c0 &&
    oct1ChildRangeAll blk childOk lo hi 1 c1 &&
    oct1ChildRangeAll blk childOk lo hi 2 c2 &&
    oct1ChildRangeAll blk childOk lo hi 3 c3 &&
    oct1ChildRangeAll blk childOk lo hi 4 c4 &&
    oct1ChildRangeAll blk childOk lo hi 5 c5 &&
    oct1ChildRangeAll blk childOk lo hi 6 c6 &&
    oct1ChildRangeAll blk childOk lo hi 7 c7

/-- Check a leaf `Option α` slot inside `page4096RangeAll`. -/
@[expose, inline] def optSlotOk {α : Type} (slotOk : α → Bool) (_ _ : Nat) : Option α → Bool
  | none => true
  | some x => slotOk x

/-- Check `slotOk` on every occupied byte slot in `[lo, hi)` of a sparse `Page4096 α`. -/
@[expose] def page4096RangeAll {α : Type} (slotOk : α → Bool) (lo hi : Nat)
    (pg : Page4096 α) : Bool :=
  oct1RangeAll 512 (oct1RangeAll 64 (oct1RangeAll 8 (oct1RangeAll 1 (optSlotOk slotOk)))) lo hi pg

/-- Check `p` on every occupied child of an `Oct1 α`. -/
@[expose] def oct1All {α : Type} (p : α → Bool) : Oct1 α → Bool
  | .none => true
  | .branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    p c0 && p c1 && p c2 && p c3 && p c4 && p c5 && p c6 && p c7

/-- Check `slotOk` on every page in a bucket whose page number lies in `[pStart, pEnd)`. -/
@[expose] def bucketRangeAll {α : Type} (slotOk : α → Bool) (pStart pEnd : Nat) :
    List (Nat × Page4096 α) → Bool
  | [] => true
  | (k, pg) :: rest =>
    (if pStart ≤ k && k < pEnd then page4096RangeAll slotOk 0 4096 pg else true) &&
      bucketRangeAll slotOk pStart pEnd rest

/-- Check `slotOk` on `[lo, hi)` within a single 4 KiB page `page` of `dm`. -/
@[expose, inline] def dirtyPageRangeAll {α : Type} (slotOk : α → Bool) (dm : DirtyMap α)
    (page lo hi : Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (assocGet? (dm.bucket page) page)
    true (page4096RangeAll slotOk lo hi)

/-- Check `slotOk` on `np` consecutive full 4 KiB pages starting at `p0` in `dm`. -/
@[expose] def dirtyPagesRangeAll {α : Type} (slotOk : α → Bool) (dm : DirtyMap α) :
    Nat → Nat → Bool
  | _, 0 => true
  | p0, k + 1 => dirtyPageRangeAll slotOk dm p0 0 4096 && dirtyPagesRangeAll slotOk dm (p0 + 1) k

/-- Walk all occupied buckets of `dm` and check `slotOk` on every page in `[pStart, pEnd)`. -/
@[expose] def dirtyAllPagesInRange {α : Type} (slotOk : α → Bool) (pStart pEnd : Nat)
    (dm : DirtyMap α) : Bool :=
  oct1All (oct1All (oct1All (bucketRangeAll slotOk pStart pEnd))) dm

/-- Check `slotOk` on every entry of `dm` lying in `[addr, addr + len)` without scanning bytes.
    Handles arbitrary unaligned sub-page boundaries (`O(#touched pages + boundary leaves)`). -/
@[expose] def dirtyRangeAll {α : Type} (slotOk : α → Bool) (dm : DirtyMap α)
    (addr : BitVec 64) (len : Nat) : Bool :=
  if dm.isEmpty || len == 0 then true
  else
    let a0 := addr.toNat
    if decide (a0 + len ≤ 2 ^ 64) then
      let pLo := a0 >>> 12
      let offLo := a0 &&& 0xfff
      let last := a0 + len - 1
      let pHi := last >>> 12
      let offHi := (last &&& 0xfff) + 1
      if pLo == pHi then
        dirtyPageRangeAll slotOk dm pLo offLo offHi
      else
        dirtyPageRangeAll slotOk dm pLo offLo 4096 &&
        dirtyPageRangeAll slotOk dm pHi 0 offHi &&
        let npMid := pHi - pLo - 1
        if npMid == 0 then true
        else if npMid ≤ 64 then dirtyPagesRangeAll slotOk dm (pLo + 1) npMid
        else dirtyAllPagesInRange slotOk (pLo + 1) pHi dm
    else false

/-- Check that `dm` has no occupied byte slots in `[addr, addr + len)`. -/
@[expose, inline] def dirtyRangeClean {α : Type} (dm : DirtyMap α)
    (addr : BitVec 64) (len : Nat) : Bool :=
  dirtyRangeAll (fun _ => false) dm addr len

/-- Check that every occupied cell of `dm` in `[addr, addr + len)` is non-frozen. -/
@[expose, inline] def dirtyRangeNoFrozen (dm : DirtyMap Cell)
    (addr : BitVec 64) (len : Nat) : Bool :=
  dirtyRangeAll (fun c => !(cellPerm c).frozen) dm addr len

private theorem oct1RangeAll_sound {α : Type} {d : α} {blk : Nat}
    {childOk : Nat → Nat → α → Bool} {P : Nat → α → Prop}
    (hd : ∀ r, r < blk → P r d)
    (hchild : ∀ lo' hi' c, childOk lo' hi' c = true →
      ∀ r, lo' ≤ r → r < hi' → r < blk → P r c)
    {lo hi : Nat} {t : Oct1 α}
    (ht : oct1RangeAll blk childOk lo hi t = true)
    {i r : Nat} (hi8 : i < 8) (hr : r < blk)
    (hlo : lo ≤ i * blk + r) (hhi : i * blk + r < hi) :
    P r (Oct1.get d t i) := by
  cases t with
  | none => exact hd r hr
  | branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    simp only [oct1RangeAll, Bool.and_eq_true] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    have hstep : ∀ {c : α}, oct1ChildRangeAll blk childOk lo hi i c = true → P r c := by
      intro c hc
      unfold oct1ChildRangeAll at hc
      have hov : (lo < i * blk + blk && i * blk < hi) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hov, ↓reduceIte] at hc
      exact hchild _ _ c hc r (by omega) (by omega) hr
    match i, hi8 with
    | 0, _ => exact hstep h0
    | 1, _ => exact hstep h1
    | 2, _ => exact hstep h2
    | 3, _ => exact hstep h3
    | 4, _ => exact hstep h4
    | 5, _ => exact hstep h5
    | 6, _ => exact hstep h6
    | 7, _ => exact hstep h7
    | _ + 8, hi8 => omega

private theorem oct1All_sound {α : Type} {d : α} {p : α → Bool} {t : Oct1 α}
    (ht : oct1All p t = true) (hd : p d = true) (i : Nat) :
    p (Oct1.get d t i) = true := by
  cases t with
  | none => exact hd
  | branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    simp only [oct1All, Bool.and_eq_true] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | _ + 7 => exact h7

private theorem page4096RangeAll_sound {α : Type} {slotOk : α → Bool} {lo hi : Nat}
    {pg : Page4096 α} (h : page4096RangeAll slotOk lo hi pg = true)
    {off : Nat} (hlo : lo ≤ off) (hhi : off < hi) (hlt : off < 4096)
    {x : α} (hg : pg.get? off = some x) :
    slotOk x = true := by
  have hL3 : ∀ lo3 hi3 (t3 : Oct1 (Option α)),
      oct1RangeAll 1 (optSlotOk slotOk) lo3 hi3 t3 = true →
      ∀ r3, lo3 ≤ r3 → r3 < hi3 → r3 < 8 →
      ∀ y, Oct1.get none t3 r3 = some y → slotOk y = true := by
    intro lo3 hi3 t3 ht3 r3 hlo3 hhi3 hr3 y hy
    have hres := oct1RangeAll_sound (d := none) (blk := 1)
      (P := fun _ o => ∀ y, o = some y → slotOk y = true)
      (fun _ _ _ hne => by cases hne)
      (fun _ _ c hc _ _ _ _ y hy' => by cases c with | none => cases hy' | some z => cases hy'; exact hc)
      ht3 (i := r3) (r := 0) hr3 (by omega) (by omega) (by omega)
    exact hres y hy
  have hL2 : ∀ lo2 hi2 (t2 : Oct1 (Oct1 (Option α))),
      oct1RangeAll 8 (oct1RangeAll 1 (optSlotOk slotOk)) lo2 hi2 t2 = true →
      ∀ r2, lo2 ≤ r2 → r2 < hi2 → r2 < 64 →
      ∀ y, Oct1.get none (Oct1.get .none t2 (r2 / 8)) (r2 % 8) = some y → slotOk y = true := by
    intro lo2 hi2 t2 ht2 r2 hlo2 hhi2 hr2 y hy
    have hres := oct1RangeAll_sound (d := .none) (blk := 8)
      (P := fun r t3 => ∀ y, Oct1.get none t3 r = some y → slotOk y = true)
      (fun _ _ _ hne => by cases hne)
      (fun lo' hi' t3 ht3 r h1 h2 h3 => hL3 lo' hi' t3 ht3 r h1 h2 h3)
      ht2 (i := r2 / 8) (r := r2 % 8) (by omega) (by omega) (by omega) (by omega)
    exact hres y hy
  have hL1 : ∀ lo1 hi1 (t1 : Oct1 (Oct1 (Oct1 (Option α)))),
      oct1RangeAll 64 (oct1RangeAll 8 (oct1RangeAll 1 (optSlotOk slotOk))) lo1 hi1 t1 = true →
      ∀ r1, lo1 ≤ r1 → r1 < hi1 → r1 < 512 →
      ∀ y, Oct1.get none (Oct1.get .none (Oct1.get .none t1 (r1 / 64)) ((r1 % 64) / 8)) (r1 % 8) = some y →
        slotOk y = true := by
    intro lo1 hi1 t1 ht1 r1 hlo1 hhi1 hr1 y hy
    have hres := oct1RangeAll_sound (d := .none) (blk := 64)
      (P := fun r t2 => ∀ y, Oct1.get none (Oct1.get .none t2 (r / 8)) (r % 8) = some y → slotOk y = true)
      (fun _ _ _ hne => by cases hne)
      (fun lo' hi' t2 ht2 r h1 h2 h3 => hL2 lo' hi' t2 ht2 r h1 h2 h3)
      ht1 (i := r1 / 64) (r := r1 % 64) (by omega) (by omega) (by omega) (by omega)
    have hmod : (r1 % 64) % 8 = r1 % 8 := by omega
    rw [hmod] at hres
    exact hres y hy
  have hres := oct1RangeAll_sound (d := .none) (blk := 512)
    (P := fun r t1 => ∀ y,
      Oct1.get none (Oct1.get .none (Oct1.get .none t1 (r / 64)) ((r % 64) / 8)) (r % 8) = some y →
        slotOk y = true)
    (fun _ _ _ hne => by cases hne)
    (fun lo' hi' t1 ht1 r h1 h2 h3 => hL1 lo' hi' t1 ht1 r h1 h2 h3)
    h (i := off / 512) (r := off % 512) (by omega) (by omega) (by omega) (by omega)
  have hi0 : (off >>> 9) &&& 7 = off / 512 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.shiftRight_eq_div_pow]; omega
  have hi1 : (off >>> 6) &&& 7 = (off % 512) / 64 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.shiftRight_eq_div_pow]; omega
  have hi2 : (off >>> 3) &&& 7 = ((off % 512) % 64) / 8 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.shiftRight_eq_div_pow]; omega
  have hi3 : off &&& 7 = (off % 512) % 8 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
  unfold Page4096.get? Page4096.leaf8 at hg
  simp only [forceNat_eq, hi0, hi1, hi2, hi3] at hg
  exact hres x hg

private theorem bucketRangeAll_sound {α : Type} {slotOk : α → Bool} {pStart pEnd : Nat}
    {bkt : List (Nat × Page4096 α)}
    (h : bucketRangeAll slotOk pStart pEnd bkt = true)
    {k : Nat} (hk1 : pStart ≤ k) (hk2 : k < pEnd) {pg : Page4096 α}
    (hg : assocGet? bkt k = some pg) :
    page4096RangeAll slotOk 0 4096 pg = true := by
  induction bkt with
  | nil => cases hg
  | cons kv rest ih =>
    rcases kv with ⟨k0, pg0⟩
    simp only [bucketRangeAll, Bool.and_eq_true] at h
    simp only [assocGet?] at hg
    by_cases heq : k = k0
    · subst heq
      simp only [beq_self_eq_true, Bool.cond_true, Option.some.injEq] at hg
      subst hg
      have hin : (pStart ≤ k && k < pEnd) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hk1, hk2⟩
      simpa [hin] using h.1
    · have hne : (k == k0) = false := beq_false_of_ne heq
      simp only [hne, Bool.cond_false] at hg
      exact ih h.2 hg

private theorem dirtyPageRangeAll_sound {α : Type} {slotOk : α → Bool} {dm : DirtyMap α}
    {page lo hi : Nat} (h : dirtyPageRangeAll slotOk dm page lo hi = true)
    {pg : Page4096 α} (hpg : assocGet? (dm.bucket page) page = some pg) :
    page4096RangeAll slotOk lo hi pg = true := by
  unfold dirtyPageRangeAll at h
  rw [hpg] at h
  exact h

private theorem dirtyPagesRangeAll_sound {α : Type} {slotOk : α → Bool} {dm : DirtyMap α}
    {p0 np : Nat} (h : dirtyPagesRangeAll slotOk dm p0 np = true)
    {p : Nat} (hp1 : p0 ≤ p) (hp2 : p < p0 + np) :
    dirtyPageRangeAll slotOk dm p 0 4096 = true := by
  induction np generalizing p0 with
  | zero => omega
  | succ k ih =>
    simp only [dirtyPagesRangeAll, Bool.and_eq_true] at h
    by_cases heq : p = p0
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private theorem dirtyAllPagesInRange_sound {α : Type} {slotOk : α → Bool} {pStart pEnd : Nat}
    {dm : DirtyMap α} (h : dirtyAllPagesInRange slotOk pStart pEnd dm = true)
    {p : Nat} (hp1 : pStart ≤ p) (hp2 : p < pEnd) {pg : Page4096 α}
    (hpg : assocGet? (dm.bucket p) p = some pg) :
    page4096RangeAll slotOk 0 4096 pg = true := by
  have h1 := oct1All_sound (d := .none) h rfl ((p >>> 6) &&& 7)
  have h2 := oct1All_sound (d := .none) h1 rfl ((p >>> 3) &&& 7)
  have h3 := oct1All_sound (d := []) h2 rfl (p &&& 7)
  exact bucketRangeAll_sound h3 hp1 hp2 hpg

private theorem dirtyRangeAll_sound {α : Type} {slotOk : α → Bool} {dm : DirtyMap α}
    {addr : BitVec 64} {len : Nat} (h : dirtyRangeAll slotOk dm addr len = true)
    {k : Nat} (hk : k < len) {x : α} (hg : dm.get? (addr + BitVec.ofNat 64 k) = some x) :
    slotOk x = true := by
  cases dm with
  | none => cases hg
  | branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    have hne : (DirtyMap.isEmpty (.branch c0 c1 c2 c3 c4 c5 c6 c7) || len == 0) = false := by
      have hlen0 : (len == 0) = false := beq_false_of_ne (by omega)
      simp [DirtyMap.isEmpty, hlen0]
    unfold dirtyRangeAll at h
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hno
      have hno' : addr.toNat + len ≤ 2 ^ 64 := of_decide_eq_true hno
      have htoNat : (addr + BitVec.ofNat 64 k).toNat = addr.toNat + k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [DirtyMap.get?, forceNat_eq, htoNat] at hg
      cases hpg : assocGet?
          (DirtyMap.bucket (.branch c0 c1 c2 c3 c4 c5 c6 c7) ((addr.toNat + k) >>> 12))
          ((addr.toNat + k) >>> 12) with
      | none => rw [hpg] at hg; cases hg
      | some pg =>
        rw [hpg] at hg
        have hoff_mod : (addr.toNat + k) &&& 0xfff = (addr.toNat + k) % 4096 :=
          Nat.and_two_pow_sub_one_eq_mod _ 12
        have hoff_lt : (addr.toNat + k) &&& 0xfff < 4096 := by omega
        have hp_div : (addr.toNat + k) >>> 12 = (addr.toNat + k) / 4096 :=
          Nat.shiftRight_eq_div_pow _ 12
        have hpLo_div : addr.toNat >>> 12 = addr.toNat / 4096 :=
          Nat.shiftRight_eq_div_pow _ 12
        have hoffLo_mod : addr.toNat &&& 0xfff = addr.toNat % 4096 :=
          Nat.and_two_pow_sub_one_eq_mod _ 12
        have hpHi_div : (addr.toNat + len - 1) >>> 12 = (addr.toNat + len - 1) / 4096 :=
          Nat.shiftRight_eq_div_pow _ 12
        have hoffHi_mod : (addr.toNat + len - 1) &&& 0xfff = (addr.toNat + len - 1) % 4096 :=
          Nat.and_two_pow_sub_one_eq_mod _ 12
        split at h
        · rename_i hsame
          have hsame' : addr.toNat >>> 12 = (addr.toNat + len - 1) >>> 12 := beq_iff_eq.mp hsame
          have hpEq : (addr.toNat + k) >>> 12 = addr.toNat >>> 12 := by omega
          rw [hpEq] at hpg
          have hpr := dirtyPageRangeAll_sound h hpg
          exact page4096RangeAll_sound hpr (by omega) (by omega) hoff_lt hg
        · rename_i hdiff
          have hdiff' : addr.toNat >>> 12 ≠ (addr.toNat + len - 1) >>> 12 :=
            fun heq => hdiff (beq_iff_eq.mpr heq)
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨⟨hLo, hHi⟩, hMid⟩
          by_cases hIsLo : (addr.toNat + k) >>> 12 = addr.toNat >>> 12
          · rw [hIsLo] at hpg
            exact page4096RangeAll_sound (dirtyPageRangeAll_sound hLo hpg) (by omega) (by omega)
              hoff_lt hg
          · by_cases hIsHi : (addr.toNat + k) >>> 12 = (addr.toNat + len - 1) >>> 12
            · rw [hIsHi] at hpg
              exact page4096RangeAll_sound (dirtyPageRangeAll_sound hHi hpg) (by omega) (by omega)
                hoff_lt hg
            · have hpMid1 : (addr.toNat >>> 12) + 1 ≤ (addr.toNat + k) >>> 12 := by omega
              have hpMid2 : (addr.toNat + k) >>> 12 < (addr.toNat + len - 1) >>> 12 := by omega
              have hnpPos : ((addr.toNat + len - 1) >>> 12) - (addr.toNat >>> 12) - 1 ≠ 0 := by omega
              have hnpBeq :
                  ((((addr.toNat + len - 1) >>> 12) - (addr.toNat >>> 12) - 1) == 0) = false :=
                beq_false_of_ne hnpPos
              simp only [hnpBeq, Bool.false_eq_true, ↓reduceIte] at hMid
              split at hMid
              · have hpr := dirtyPageRangeAll_sound
                  (dirtyPagesRangeAll_sound hMid hpMid1 (by omega)) hpg
                exact page4096RangeAll_sound hpr (by omega) (by omega) hoff_lt hg
              · have hpr := dirtyAllPagesInRange_sound hMid hpMid1 hpMid2 hpg
                exact page4096RangeAll_sound hpr (by omega) (by omega) hoff_lt hg
    · cases h

private theorem dirtyRangeClean_sound {α : Type} {dm : DirtyMap α} {addr : BitVec 64} {len : Nat}
    (h : dirtyRangeClean dm addr len = true) {k : Nat} (hk : k < len) :
    dm.get? (addr + BitVec.ofNat 64 k) = none := by
  cases hg : dm.get? (addr + BitVec.ofNat 64 k) with
  | none => rfl
  | some x => exact absurd (dirtyRangeAll_sound h hk hg) (by decide)

private theorem dirtyRangeNoFrozen_sound {dm : DirtyMap Cell} {addr : BitVec 64} {len : Nat}
    (h : dirtyRangeNoFrozen dm addr len = true) {k : Nat} (hk : k < len) {c : Cell}
    (hg : dm.get? (addr + BitVec.ofNat 64 k) = some c) :
    (cellPerm c).frozen = false :=
  eq_false_of_not_eq_true (dirtyRangeAll_sound h hk hg)

/-- Unconditional `O(#VMA layers + #touched dirty pages)` check that no byte in `[addr, addr + len)`
    is frozen in `fm` (requires no `PermSound` precondition). -/
@[expose] def FastMem.exactAllNonFrozen : FastMem → BitVec 64 → Nat → Bool
  | .init baseRegs _ _ dirty, addr, len =>
    len == 0 || (dirtyRangeNoFrozen dirty addr len && FastRegion.allNonFrozen baseRegs addr len)
  | .vmaOp prev op dirty, addr, len =>
    len == 0 ||
      (dirtyRangeNoFrozen dirty addr len &&
        VmaLayer.casesOn (motive := fun _ => Bool) op
          (fun b l perm _ =>
            (!perm.frozen || rangeDisjoint addr len b l) && prev.exactAllNonFrozen addr len)
          (fun _ _ => prev.exactAllNonFrozen addr len)
          (fun b l perm =>
            (!perm.frozen || rangeDisjoint addr len b l) && prev.exactAllNonFrozen addr len)
          (fun _ _ => prev.exactAllNonFrozen addr len)
          (fun _ _ => prev.exactAllNonFrozen addr len)
          (fun _ _ _ _ => prev.exactAllNonFrozen addr len)
          (fun _ _ _ _ _ => prev.exactAllNonFrozen addr len))

theorem FastMem.exactAllNonFrozen_sound {fm : FastMem} {addr : BitVec 64} {len : Nat}
    (h : fm.exactAllNonFrozen addr len = true) {k : Nat} (hk : k < len) :
    (fm.toMem.perm (addr + BitVec.ofNat 64 k)).frozen = false := by
  rw [← fm.perm_eq, FastMem.perm]
  induction fm with
  | init baseRegs stackBase stackLen dirty =>
    simp only [FastMem.exactAllNonFrozen, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with rfl | ⟨hdnf, hrnf⟩
    · omega
    · simp only [FastMem.lookup]
      cases hg : dirty.get? (addr + BitVec.ofNat 64 k) with
      | some c => exact dirtyRangeNoFrozen_sound hdnf hk hg
      | none =>
        have hr := FastRegion.allNonFrozen_sound hrnf hk
        rcases hlk : FastRegion.lookup baseRegs (addr + BitVec.ofNat 64 k) with _ | ⟨_ | ⟨p, v⟩, b⟩
        · simp only [fallbackStack]
          split <;> rfl
        · simp only [fallbackStack]
          split <;> rfl
        · rw [hlk] at hr; exact hr
  | vmaOp prev op dirty ih =>
    simp only [FastMem.exactAllNonFrozen, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with rfl | ⟨hdnf, hop⟩
    · omega
    · simp only [FastMem.lookup]
      cases hg : dirty.get? (addr + BitVec.ofNat 64 k) with
      | some c => exact dirtyRangeNoFrozen_sound hdnf hk hg
      | none =>
        cases op with
        | mapZero b l perm anon =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hop
          have hp := ih hop.2
          rcases hlk : prev.lookup (addr + BitVec.ofNat 64 k) with _ | ⟨_ | ⟨p, v⟩, by0⟩
          · simp only [applyMapZeroCell]
            split
            · rename_i hin
              rcases hop.1 with hpf | hdisj
              · exact eq_false_of_not_eq_true hpf
              · exact absurd hin (rangeDisjoint_sound hdisj hk)
            · rfl
          · simp only [applyMapZeroCell]
            split
            · rename_i hin
              rcases hop.1 with hpf | hdisj
              · exact eq_false_of_not_eq_true hpf
              · exact absurd hin (rangeDisjoint_sound hdisj hk)
            · rfl
          · rw [hlk] at hp; exact hp
        | unmapNonFrozen b l =>
          have hp := ih hop
          simp only [applyUnmapCell]
          split
          · rfl
          · exact hp
        | setPermNonFrozen b l perm =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hop
          have hp := ih hop.2
          simp only [applySetPermCell]
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hop.1 with hpf | hdisj
            · exact eq_false_of_not_eq_true hpf
            · exact absurd hcond.1.1 (rangeDisjoint_sound hdisj hk)
          · exact hp
        | zeroNonFrozen b l =>
          have hp := ih hop
          simp only [applyZeroCell]
          split
          · cases hcp : cellPerm (prev.lookup (addr + BitVec.ofNat 64 k)) with
            | none => rfl
            | some p => rw [hcp] at hp; exact hp
          · exact hp
        | madvFreeNonFrozen b l =>
          have hp := ih hop
          simp only [applyMadvFreeCell]
          split
          · cases hcp : cellPerm (prev.lookup (addr + BitVec.ofNat 64 k)) with
            | none => rfl
            | some p => rw [hcp] at hp; exact hp
          · exact hp
        | remapRw ob ol nb nl =>
          have hp := ih hop
          dsimp only
          simp only [hp, Bool.false_eq_true, ↓reduceIte]
          split
          · split <;> rfl
          · split
            · rfl
            · exact hp
        | writeBlock b l bs tree hmatch =>
          have hp := ih hop
          simp only [applyWriteBlockCell]
          split
          · cases tree.get? (addr + BitVec.ofNat 64 k - b).toNat with
            | none => exact hp
            | some bv =>
              rcases hlk : prev.lookup (addr + BitVec.ofNat 64 k) with _ | ⟨_ | ⟨p, v⟩, by0⟩
              · rfl
              · rfl
              · rw [hlk] at hp; exact hp
          · exact hp

/-! ## 4. Fast Unchecked Reads (`read8`..`read128`, `readBytes`) & Soundness -/

/-- Read a single byte from `fm` (`0#8` if unmapped). -/
@[expose, inline] def FastMem.read8 (fm : FastMem) (a : BitVec 64) : BitVec 8 :=
  cellByte (fm.lookup a)

private theorem FastMem.read8_of_dirty_eq (fm : FastMem) {a : BitVec 64} {c : Cell}
    (h : fm.dirty.get? a = some c) :
    fm.read8 a = cellByte c := by
  cases fm <;> simp only [FastMem.dirty] at h <;>
    simp only [FastMem.read8, FastMem.lookup, h] <;> rfl

/-- Read a 16-bit little-endian halfword from `fm`. -/
@[expose] def FastMem.read16 (fm : FastMem) (a : BitVec 64) : BitVec 16 :=
  fm.read8 (a + 1#64) ++ fm.read8 (a + 0#64)

/-- Read a 32-bit little-endian word from an 8-byte dirty leaf at offset `off ≤ 4`. -/
@[expose, inline] def readLeaf8Word32? (off : Nat) : Oct1 (Option Cell) → Option (BitVec 32)
  | .none => none
  | leaf@(.branch _ _ _ _ _ _ _ _) =>
    Option.casesOn (motive := fun _ => Option (BitVec 32)) (Oct1.get none leaf off) none fun x0 =>
    Option.casesOn (motive := fun _ => Option (BitVec 32)) (Oct1.get none leaf (off + 1)) none fun x1 =>
    Option.casesOn (motive := fun _ => Option (BitVec 32)) (Oct1.get none leaf (off + 2)) none fun x2 =>
    Option.casesOn (motive := fun _ => Option (BitVec 32)) (Oct1.get none leaf (off + 3)) none fun x3 =>
      some (cellByte x3 ++ cellByte x2 ++ cellByte x1 ++ cellByte x0)

/-- Read an aligned 64-bit little-endian doubleword from a fully populated 8-byte dirty leaf. -/
@[expose, inline] def readLeaf8Word64? : Oct1 (Option Cell) → Option (BitVec 64)
  | .branch (some c0) (some c1) (some c2) (some c3) (some c4) (some c5) (some c6) (some c7) =>
    some (cellByte c7 ++ cellByte c6 ++ cellByte c5 ++ cellByte c4 ++
          cellByte c3 ++ cellByte c2 ++ cellByte c1 ++ cellByte c0)
  | _ => none

/-- Helper resolving a clean 32-bit word from `.init` regions or zero stack. -/
@[expose, inline] def read32FastInit (baseRegs : List FastRegion) (stackBase : BitVec 64)
    (stackLen : Nat) (a : BitVec 64) : Option (BitVec 32) :=
  Option.casesOn (motive := fun _ => Option (BitVec 32)) (FastRegion.lookup32? baseRegs a) none
    fun ow =>
      Option.casesOn (motive := fun _ => Option (BitVec 32)) ow
        (let d := (a - stackBase).toNat
         if d + 4 ≤ stackLen && d + 4 ≤ 2 ^ 64 then some 0#32 else none)
        some

/-- Fast 32-bit little-endian read avoiding per-byte lookups on dirty 8-byte leaves, `ByteTree`
    regions, zero stack, and non-overlapping VMA layers. -/
@[expose] def FastMem.read32Fast? : FastMem → BitVec 64 → Option (BitVec 32)
  | .init baseRegs stackBase stackLen dirty, a =>
    let off := a.toNat &&& 7
    if off ≤ 4 then
      Option.casesOn (motive := fun _ => Option (BitVec 32)) (dirty.getLeaf8? a)
        (read32FastInit baseRegs stackBase stackLen a)
        (readLeaf8Word32? off)
    else none
  | .vmaOp prev op dirty, a =>
    let off := a.toNat &&& 7
    if off ≤ 4 then
      Option.casesOn (motive := fun _ => Option (BitVec 32)) (dirty.getLeaf8? a)
        (VmaLayer.casesOn (motive := fun _ => Option (BitVec 32)) op
          (fun b len _ _ =>
            let d := (a - b).toNat
            if len ≤ d && d + 4 ≤ 2 ^ 64 then prev.read32Fast? a else none)
          (fun b len =>
            let d := (a - b).toNat
            if len ≤ d && d + 4 ≤ 2 ^ 64 then prev.read32Fast? a else none)
          (fun _ _ _ => prev.read32Fast? a)
          (fun b len =>
            let d := (a - b).toNat
            if len ≤ d && d + 4 ≤ 2 ^ 64 then prev.read32Fast? a else none)
          (fun _ _ => prev.read32Fast? a)
          (fun ob ol nb nl =>
            let dOld := (a - ob).toNat
            let dNew := (a - nb).toNat
            if ol ≤ dOld && dOld + 4 ≤ 2 ^ 64 && nl ≤ dNew && dNew + 4 ≤ 2 ^ 64 then
              prev.read32Fast? a
            else none)
          (fun b len _ _ _ =>
            let d := (a - b).toNat
            if len ≤ d && d + 4 ≤ 2 ^ 64 then prev.read32Fast? a else none))
        (readLeaf8Word32? off)
    else none

private theorem readLeaf8Word32?_eq_some {fm : FastMem} {a : BitVec 64} {leaf : Oct1 (Option Cell)}
    {w : BitVec 32} (hoff : (a.toNat &&& 7) ≤ 4)
    (hleaf : fm.dirty.getLeaf8? a = some leaf)
    (hw : readLeaf8Word32? (a.toNat &&& 7) leaf = some w) :
    w = fm.read8 (a + 3#64) ++ fm.read8 (a + 2#64) ++ fm.read8 (a + 1#64) ++ fm.read8 (a + 0#64) := by
  cases leaf with
  | none => cases hw
  | branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    unfold readLeaf8Word32? at hw
    cases h0 : Oct1.get none (.branch c0 c1 c2 c3 c4 c5 c6 c7) (a.toNat &&& 7) with
    | none => simp only [h0] at hw; cases hw
    | some x0 =>
      cases h1 : Oct1.get none (.branch c0 c1 c2 c3 c4 c5 c6 c7) ((a.toNat &&& 7) + 1) with
      | none => simp only [h0, h1] at hw; cases hw
      | some x1 =>
        cases h2 : Oct1.get none (.branch c0 c1 c2 c3 c4 c5 c6 c7) ((a.toNat &&& 7) + 2) with
        | none => simp only [h0, h1, h2] at hw; cases hw
        | some x2 =>
          cases h3 : Oct1.get none (.branch c0 c1 c2 c3 c4 c5 c6 c7) ((a.toNat &&& 7) + 3) with
          | none => simp only [h0, h1, h2, h3] at hw; cases hw
          | some x3 =>
            simp only [h0, h1, h2, h3, Option.some.injEq] at hw
            subst hw
            have hg0 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 0) (by omega)
            have hg1 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 1) (by omega)
            have hg2 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 2) (by omega)
            have hg3 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 3) (by omega)
            simp only [Nat.add_zero] at hg0
            rw [h0] at hg0; rw [h1] at hg1; rw [h2] at hg2; rw [h3] at hg3
            rw [fm.read8_of_dirty_eq hg0, fm.read8_of_dirty_eq hg1,
                fm.read8_of_dirty_eq hg2, fm.read8_of_dirty_eq hg3]

private theorem cellByte_applySetPermCell (b : BitVec 64) (len : Nat) (perm : Perm)
    (cell : Cell) (x : BitVec 64) :
    cellByte (applySetPermCell b len perm cell x) = cellByte cell := by
  unfold applySetPermCell; dsimp only
  cases (decide ((x - b).toNat < len) && (cellPerm cell).mapped && !(cellPerm cell).frozen) <;> rfl

private theorem cellByte_applyMadvFreeCell (b : BitVec 64) (len : Nat)
    (cell : Cell) (x : BitVec 64) :
    cellByte (applyMadvFreeCell b len cell x) = cellByte cell := by
  unfold applyMadvFreeCell; dsimp only
  cases (decide ((x - b).toNat < len) && (cellPerm cell).mapped && !(cellPerm cell).frozen) <;> rfl

private theorem FastMem.read32Fast?_eq (fm : FastMem) {a : BitVec 64} {w : BitVec 32}
    (h : fm.read32Fast? a = some w) :
    w = fm.read8 (a + 3#64) ++ fm.read8 (a + 2#64) ++ fm.read8 (a + 1#64) ++ fm.read8 (a + 0#64) := by
  induction fm with
  | init baseRegs stackBase stackLen dirty =>
    unfold FastMem.read32Fast? at h; dsimp only at h
    split at h
    · rename_i hoff
      cases hleaf : dirty.getLeaf8? a with
      | some leaf =>
        rw [hleaf] at h
        exact readLeaf8Word32?_eq_some (fm := .init baseRegs stackBase stackLen dirty) hoff hleaf h
      | none =>
        rw [hleaf] at h
        have hd0 : dirty.get? (a + 0#64) = none := by
          simpa using DirtyMap.getLeaf8?_add_none dirty hleaf (i := 0) (by omega)
        have hd1 : dirty.get? (a + 1#64) = none := by
          simpa using DirtyMap.getLeaf8?_add_none dirty hleaf (i := 1) (by omega)
        have hd2 : dirty.get? (a + 2#64) = none := by
          simpa using DirtyMap.getLeaf8?_add_none dirty hleaf (i := 2) (by omega)
        have hd3 : dirty.get? (a + 3#64) = none := by
          simpa using DirtyMap.getLeaf8?_add_none dirty hleaf (i := 3) (by omega)
        unfold read32FastInit at h
        cases hl32 : FastRegion.lookup32? baseRegs a with
        | none => rw [hl32] at h; cases h
        | some ow =>
          rw [hl32] at h
          cases ow with
          | some w0 =>
            injection h with hw; subst hw
            obtain ⟨b0, b1, b2, b3, pv0, pv1, pv2, pv3, r0, r1, r2, r3, rw_eq⟩ :=
              FastRegion.lookup32?_eq_some hl32
            rw [rw_eq]
            simp only [FastMem.read8, FastMem.lookup, hd0, hd1, hd2, hd3, r0, r1, r2, r3,
              fallbackStack, cellByte]
          | none =>
            dsimp only at h
            split at h
            · rename_i hstk
              injection h with hw; subst hw
              have hstk' := (Bool.and_eq_true _ _).mp hstk
              have hs1 : (a - stackBase).toNat + 4 ≤ stackLen := of_decide_eq_true hstk'.1
              have hs2 : (a - stackBase).toNat + 4 ≤ 2 ^ 64 := of_decide_eq_true hstk'.2
              have hk0 : (a + 0#64 - stackBase).toNat = (a - stackBase).toNat := by simp
              have hk1 : (a + 1#64 - stackBase).toNat = (a - stackBase).toNat + 1 :=
                bv64_sub_add_toNat (a := a) (b := stackBase) (k := 1) (by omega)
              have hk2 : (a + 2#64 - stackBase).toNat = (a - stackBase).toNat + 2 :=
                bv64_sub_add_toNat (a := a) (b := stackBase) (k := 2) (by omega)
              have hk3 : (a + 3#64 - stackBase).toNat = (a - stackBase).toNat + 3 :=
                bv64_sub_add_toNat (a := a) (b := stackBase) (k := 3) (by omega)
              have fn0 := FastRegion.lookup32?_eq_none hl32 0 (by omega)
              have fn1 := FastRegion.lookup32?_eq_none hl32 1 (by omega)
              have fn2 := FastRegion.lookup32?_eq_none hl32 2 (by omega)
              have fn3 := FastRegion.lookup32?_eq_none hl32 3 (by omega)
              simp only [FastMem.read8, FastMem.lookup, hd0, hd1, hd2, hd3, fn0, fn1, fn2, fn3,
                fallbackStack, hk0, hk1, hk2, hk3,
                show (a - stackBase).toNat < stackLen by omega,
                show (a - stackBase).toNat + 1 < stackLen by omega,
                show (a - stackBase).toNat + 2 < stackLen by omega,
                show (a - stackBase).toNat + 3 < stackLen by omega,
                ↓reduceIte, cellByte]
              rfl
            · cases h
    · cases h
  | vmaOp prev op dirty ih =>
    unfold FastMem.read32Fast? at h; dsimp only at h
    split at h
    · rename_i hoff
      cases hleaf : dirty.getLeaf8? a with
      | some leaf =>
        rw [hleaf] at h
        exact readLeaf8Word32?_eq_some (fm := .vmaOp prev op dirty) hoff hleaf h
      | none =>
        rw [hleaf] at h
        cases op with
        | mapZero b len perm anon =>
          dsimp only at h
          split at h
          · rename_i hc
            have hc' := (Bool.and_eq_true _ _).mp hc
            have h1 : len ≤ (a - b).toNat := of_decide_eq_true hc'.1
            have h2 : (a - b).toNat + 4 ≤ 2 ^ 64 := of_decide_eq_true hc'.2
            rw [ih h]
            have hcb : ∀ k < 4,
                (FastMem.vmaOp prev (.mapZero b len perm anon) dirty).read8 (a + BitVec.ofNat 64 k) =
                  prev.read8 (a + BitVec.ofNat 64 k) := by
              intro k hk
              have hdk := DirtyMap.getLeaf8?_add_none dirty hleaf (i := k) (by omega)
              have hno : (a + BitVec.ofNat 64 k - b).toNat = (a - b).toNat + k :=
                bv64_sub_add_toNat (a := a) (b := b) (k := k) (by omega)
              simp only [FastMem.read8, FastMem.lookup, hdk]
              rcases prev.lookup (a + BitVec.ofNat 64 k) with _ | ⟨_ | ⟨p, v⟩, by0⟩ <;>
                simp only [applyMapZeroCell, hno, show ¬ ((a - b).toNat + k < len) by omega,
                  ↓reduceIte]
            rw [hcb 0 (by omega), hcb 1 (by omega), hcb 2 (by omega), hcb 3 (by omega)]
          · cases h
        | unmapNonFrozen b len =>
          dsimp only at h
          split at h
          · rename_i hc
            have hc' := (Bool.and_eq_true _ _).mp hc
            have h1 : len ≤ (a - b).toNat := of_decide_eq_true hc'.1
            have h2 : (a - b).toNat + 4 ≤ 2 ^ 64 := of_decide_eq_true hc'.2
            rw [ih h]
            have hcb : ∀ k < 4,
                (FastMem.vmaOp prev (.unmapNonFrozen b len) dirty).read8 (a + BitVec.ofNat 64 k) =
                  prev.read8 (a + BitVec.ofNat 64 k) := by
              intro k hk
              have hdk := DirtyMap.getLeaf8?_add_none dirty hleaf (i := k) (by omega)
              have hno : (a + BitVec.ofNat 64 k - b).toNat = (a - b).toNat + k :=
                bv64_sub_add_toNat (a := a) (b := b) (k := k) (by omega)
              simp only [FastMem.read8, FastMem.lookup, hdk, applyUnmapCell, hno,
                show ¬ ((a - b).toNat + k < len) by omega,
                decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hcb 0 (by omega), hcb 1 (by omega), hcb 2 (by omega), hcb 3 (by omega)]
          · cases h
        | setPermNonFrozen b len perm =>
          dsimp only at h
          rw [ih h]
          have hcb : ∀ k < 4,
              (FastMem.vmaOp prev (.setPermNonFrozen b len perm) dirty).read8 (a + BitVec.ofNat 64 k) =
                prev.read8 (a + BitVec.ofNat 64 k) := by
            intro k hk
            have hdk := DirtyMap.getLeaf8?_add_none dirty hleaf (i := k) (by omega)
            simp only [FastMem.read8, FastMem.lookup, hdk, cellByte_applySetPermCell]
          rw [hcb 0 (by omega), hcb 1 (by omega), hcb 2 (by omega), hcb 3 (by omega)]
        | zeroNonFrozen b len =>
          dsimp only at h
          split at h
          · rename_i hc
            have hc' := (Bool.and_eq_true _ _).mp hc
            have h1 : len ≤ (a - b).toNat := of_decide_eq_true hc'.1
            have h2 : (a - b).toNat + 4 ≤ 2 ^ 64 := of_decide_eq_true hc'.2
            rw [ih h]
            have hcb : ∀ k < 4,
                (FastMem.vmaOp prev (.zeroNonFrozen b len) dirty).read8 (a + BitVec.ofNat 64 k) =
                  prev.read8 (a + BitVec.ofNat 64 k) := by
              intro k hk
              have hdk := DirtyMap.getLeaf8?_add_none dirty hleaf (i := k) (by omega)
              have hno : (a + BitVec.ofNat 64 k - b).toNat = (a - b).toNat + k :=
                bv64_sub_add_toNat (a := a) (b := b) (k := k) (by omega)
              simp only [FastMem.read8, FastMem.lookup, hdk, applyZeroCell, hno,
                show ¬ ((a - b).toNat + k < len) by omega,
                decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hcb 0 (by omega), hcb 1 (by omega), hcb 2 (by omega), hcb 3 (by omega)]
          · cases h
        | madvFreeNonFrozen b len =>
          dsimp only at h
          rw [ih h]
          have hcb : ∀ k < 4,
              (FastMem.vmaOp prev (.madvFreeNonFrozen b len) dirty).read8 (a + BitVec.ofNat 64 k) =
                prev.read8 (a + BitVec.ofNat 64 k) := by
            intro k hk
            have hdk := DirtyMap.getLeaf8?_add_none dirty hleaf (i := k) (by omega)
            simp only [FastMem.read8, FastMem.lookup, hdk, cellByte_applyMadvFreeCell]
          rw [hcb 0 (by omega), hcb 1 (by omega), hcb 2 (by omega), hcb 3 (by omega)]
        | remapRw ob ol nb nl =>
          dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨⟨hOld1, hOld2⟩, hNew1⟩, hNew2⟩
            rw [ih h]
            have hcb : ∀ k < 4,
                (FastMem.vmaOp prev (.remapRw ob ol nb nl) dirty).read8 (a + BitVec.ofNat 64 k) =
                  prev.read8 (a + BitVec.ofNat 64 k) := by
              intro k hk
              have hdk := DirtyMap.getLeaf8?_add_none dirty hleaf (i := k) (by omega)
              have hnoOld : (a + BitVec.ofNat 64 k - ob).toNat = (a - ob).toNat + k :=
                bv64_sub_add_toNat (a := a) (b := ob) (k := k) (by omega)
              have hnoNew : (a + BitVec.ofNat 64 k - nb).toNat = (a - nb).toNat + k :=
                bv64_sub_add_toNat (a := a) (b := nb) (k := k) (by omega)
              simp only [FastMem.read8, FastMem.lookup, hdk, hnoOld, hnoNew,
                show ¬ ((a - ob).toNat + k < ol) by omega,
                show ¬ ((a - nb).toNat + k < nl) by omega, ↓reduceIte]
              split <;> rfl
            rw [hcb 0 (by omega), hcb 1 (by omega), hcb 2 (by omega), hcb 3 (by omega)]
          · cases h
        | writeBlock b len bs tree hmatch =>
          dsimp only at h
          split at h
          · rename_i hc
            have hc' := (Bool.and_eq_true _ _).mp hc
            have h1 : len ≤ (a - b).toNat := of_decide_eq_true hc'.1
            have h2 : (a - b).toNat + 4 ≤ 2 ^ 64 := of_decide_eq_true hc'.2
            rw [ih h]
            have hcb : ∀ k < 4,
                (FastMem.vmaOp prev (.writeBlock b len bs tree hmatch) dirty).read8
                    (a + BitVec.ofNat 64 k) =
                  prev.read8 (a + BitVec.ofNat 64 k) := by
              intro k hk
              have hdk := DirtyMap.getLeaf8?_add_none dirty hleaf (i := k) (by omega)
              have hno : (a + BitVec.ofNat 64 k - b).toNat = (a - b).toNat + k :=
                bv64_sub_add_toNat (a := a) (b := b) (k := k) (by omega)
              simp only [FastMem.read8, FastMem.lookup, hdk, applyWriteBlockCell, hno,
                show ¬ ((a - b).toNat + k < len) by omega,
                decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hcb 0 (by omega), hcb 1 (by omega), hcb 2 (by omega), hcb 3 (by omega)]
          · cases h
    · cases h

/-- Read a 32-bit little-endian word from `fm` using the fast path when available. -/
@[expose] def FastMem.read32 (fm : FastMem) (a : BitVec 64) : BitVec 32 :=
  Option.casesOn (motive := fun _ => BitVec 32) (fm.read32Fast? a)
    (fm.read8 (a + 3#64) ++ fm.read8 (a + 2#64) ++ fm.read8 (a + 1#64) ++ fm.read8 (a + 0#64))
    id

/-- Read a 64-bit little-endian doubleword from `fm` using the aligned 8-byte dirty-leaf fast path
    and 32-bit word fallback. -/
@[expose] def FastMem.read64 (fm : FastMem) (a : BitVec 64) : BitVec 64 :=
  if (a.toNat &&& 7) == 0 then
    Option.casesOn (motive := fun _ => BitVec 64)
      ((fm.dirty.getLeaf8? a).bind readLeaf8Word64?)
      (fm.read32 (a + 4#64) ++ fm.read32 a)
      id
  else
    fm.read32 (a + 4#64) ++ fm.read32 a

/-- Read a 128-bit little-endian quadword from `fm`. -/
@[expose] def FastMem.read128 (fm : FastMem) (a : BitVec 64) : BitVec 128 :=
  fm.read64 (a + 8#64) ++ fm.read64 a

/-- Byte-by-byte fallback for `FastMem.readBytes`. -/
@[expose] def FastMem.readBytesSlow (fm : FastMem) (a : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => fm.read8 a :: fm.readBytesSlow (a + 1#64) n

/-- 8-byte chunked reader using forced `FastMem.read64` words followed by `r` trailing bytes. -/
@[expose] def FastMem.readBytes8Aux (fm : FastMem) (a : BitVec 64) (r : Nat) :
    Nat → List (BitVec 8)
  | 0 => fm.readBytesSlow a r
  | q + 1 =>
    forceBv64 (fm.read64 a) fun w =>
      w.extractLsb' 0 8 :: w.extractLsb' 8 8 :: w.extractLsb' 16 8 :: w.extractLsb' 24 8 ::
      w.extractLsb' 32 8 :: w.extractLsb' 40 8 :: w.extractLsb' 48 8 :: w.extractLsb' 56 8 ::
      fm.readBytes8Aux (a + 8#64) r q

/-- `O(#VMA layers + #touched dirty pages)` fast path for `FastMem.readBytes` when the queried
    range is covered by `VmaLayer.writeBlock` overlays (exact match, sub-slice, or contiguous
    chunked suffix) with no overlapping dirty writes or intervening mutating VMA layers. -/
@[expose] def FastMem.readBytesFast? : FastMem → BitVec 64 → Nat → Option (List (BitVec 8))
  | .init _ _ _ _, _, _ => none
  | .vmaOp prev op dirty, addr, n =>
    if dirtyRangeClean dirty addr n then
      VmaLayer.casesOn (motive := fun _ => Option (List (BitVec 8))) op
        (fun b l _ _ => if rangeDisjoint addr n b l then prev.readBytesFast? addr n else none)
        (fun b l => if rangeDisjoint addr n b l then prev.readBytesFast? addr n else none)
        (fun _ _ _ => prev.readBytesFast? addr n)
        (fun b l => if rangeDisjoint addr n b l then prev.readBytesFast? addr n else none)
        (fun _ _ => prev.readBytesFast? addr n)
        (fun ob ol nb nl =>
          if rangeDisjoint addr n ob ol && rangeDisjoint addr n nb nl then
            prev.readBytesFast? addr n
          else none)
        (fun b l bs _ _ =>
          if addr == b && n == l && decide (l ≤ 2 ^ 64) && prev.exactAllNonFrozen addr n then
            some bs
          else if rangeDisjoint addr n b l then
            prev.readBytesFast? addr n
          else
            let off := (addr - b).toNat
            if decide (l ≤ 2 ^ 64) && decide (off + n ≤ l) && prev.exactAllNonFrozen addr n then
              some ((bs.drop off).take n)
            else
              let pfxLen := (b - addr).toNat
              if 0 < pfxLen && pfxLen + l == n && decide (n ≤ 2 ^ 64) &&
                  prev.exactAllNonFrozen b l then
                Option.casesOn (motive := fun _ => Option (List (BitVec 8)))
                  (prev.readBytesFast? addr pfxLen) none fun pfx => some (pfx ++ bs)
              else none)
    else none

/-- Read `n` contiguous bytes from `fm` starting at `a`. Uses the `O(1)` `writeBlock` fast path
    for ranges `≥ 16` bytes when applicable, and 8-byte chunked `read64` reads otherwise. -/
@[expose] def FastMem.readBytes (fm : FastMem) (a : BitVec 64) (n : Nat) : List (BitVec 8) :=
  if n == 0 then []
  else if n < 8 then fm.readBytesSlow a n
  else if 16 ≤ n then
    Option.casesOn (motive := fun _ => List (BitVec 8)) (fm.readBytesFast? a n)
      (fm.readBytes8Aux a (n &&& 7) (n >>> 3))
      id
  else
    fm.readBytes8Aux a (n &&& 7) (n >>> 3)

theorem FastMem.read8_eq (fm : FastMem) (a : BitVec 64) : fm.read8 a = fm.toMem.read8 a := by
  simp only [FastMem.read8, FastMem.toMem, Mem.read8]
  cases fm.lookup a <;> rfl

theorem FastMem.read16_eq (fm : FastMem) (a : BitVec 64) : fm.read16 a = fm.toMem.read16 a := by
  simp only [FastMem.read16, Mem.read16, FastMem.read8_eq]

theorem FastMem.read32_eq_bytes (fm : FastMem) (a : BitVec 64) :
    fm.read32 a =
      fm.read8 (a + 3#64) ++ fm.read8 (a + 2#64) ++ fm.read8 (a + 1#64) ++ fm.read8 (a + 0#64) := by
  unfold FastMem.read32
  cases h : fm.read32Fast? a with
  | none => rfl
  | some w => exact FastMem.read32Fast?_eq fm h

theorem FastMem.read32_eq (fm : FastMem) (a : BitVec 64) : fm.read32 a = fm.toMem.read32 a := by
  rw [FastMem.read32_eq_bytes]
  simp only [Mem.read32, FastMem.read8_eq]

private theorem bv8_append44_eq (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0) =
      b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  repeat (first | split | rfl | omega | (congr 1; omega))

private theorem readLeaf8Word64?_eq_some {fm : FastMem} {a : BitVec 64}
    {leaf : Oct1 (Option Cell)} {w : BitVec 64}
    (ha0 : a.toNat &&& 7 = 0)
    (hleaf : fm.dirty.getLeaf8? a = some leaf)
    (hw : readLeaf8Word64? leaf = some w) :
    w = fm.read8 (a + 7#64) ++ fm.read8 (a + 6#64) ++ fm.read8 (a + 5#64) ++ fm.read8 (a + 4#64) ++
        fm.read8 (a + 3#64) ++ fm.read8 (a + 2#64) ++ fm.read8 (a + 1#64) ++ fm.read8 (a + 0#64) := by
  unfold readLeaf8Word64? at hw
  split at hw
  · rename_i c0 c1 c2 c3 c4 c5 c6 c7
    injection hw with hwEq; subst hwEq
    have hg0 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 0) (by omega)
    have hg1 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 1) (by omega)
    have hg2 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 2) (by omega)
    have hg3 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 3) (by omega)
    have hg4 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 4) (by omega)
    have hg5 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 5) (by omega)
    have hg6 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 6) (by omega)
    have hg7 := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := 7) (by omega)
    simp only [ha0, Nat.zero_add, Oct1.get] at hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7
    rw [fm.read8_of_dirty_eq hg0, fm.read8_of_dirty_eq hg1,
        fm.read8_of_dirty_eq hg2, fm.read8_of_dirty_eq hg3,
        fm.read8_of_dirty_eq hg4, fm.read8_of_dirty_eq hg5,
        fm.read8_of_dirty_eq hg6, fm.read8_of_dirty_eq hg7]
  · cases hw

theorem FastMem.read64_eq_bytes (fm : FastMem) (a : BitVec 64) :
    fm.read64 a =
      fm.read8 (a + 7#64) ++ fm.read8 (a + 6#64) ++ fm.read8 (a + 5#64) ++ fm.read8 (a + 4#64) ++
      fm.read8 (a + 3#64) ++ fm.read8 (a + 2#64) ++ fm.read8 (a + 1#64) ++ fm.read8 (a + 0#64) := by
  have hfallback : fm.read32 (a + 4#64) ++ fm.read32 a =
      fm.read8 (a + 7#64) ++ fm.read8 (a + 6#64) ++ fm.read8 (a + 5#64) ++ fm.read8 (a + 4#64) ++
      fm.read8 (a + 3#64) ++ fm.read8 (a + 2#64) ++ fm.read8 (a + 1#64) ++ fm.read8 (a + 0#64) := by
    rw [fm.read32_eq_bytes (a + 4#64), fm.read32_eq_bytes a, bv8_append44_eq]
    have h43 : a + 4#64 + 3#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
    have h42 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
    have h41 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
    have h40 : a + 4#64 + 0#64 = a + 4#64 := BitVec.add_zero _
    rw [h43, h42, h41, h40]
  unfold FastMem.read64
  split
  · rename_i halign
    have ha0 : a.toNat &&& 7 = 0 := beq_iff_eq.mp halign
    cases hleaf : fm.dirty.getLeaf8? a with
    | none => exact hfallback
    | some leaf =>
      cases hw : readLeaf8Word64? leaf with
      | none =>
        simp only [Option.bind_some, hw]
        exact hfallback
      | some w =>
        simp only [Option.bind_some, hw, id]
        exact readLeaf8Word64?_eq_some ha0 hleaf hw
  · exact hfallback

theorem FastMem.read64_eq (fm : FastMem) (a : BitVec 64) : fm.read64 a = fm.toMem.read64 a := by
  rw [FastMem.read64_eq_bytes]
  simp only [Mem.read64, FastMem.read8_eq]

theorem FastMem.read128_eq (fm : FastMem) (a : BitVec 64) : fm.read128 a = fm.toMem.read128 a := by
  simp only [FastMem.read128, Mem.read128, FastMem.read64_eq]

private theorem FastMem.readBytesSlow_eq (fm : FastMem) (a : BitVec 64) (n : Nat) :
    fm.readBytesSlow a n = fm.toMem.readBytes a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [FastMem.readBytesSlow, Mem.readBytes, FastMem.read8_eq, ih]

private theorem mem_readBytes_length (m : Memory) (a : BitVec 64) (n : Nat) :
    (m.readBytes a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.readBytes, List.length_cons, ih]

private theorem bv64_add_one_add_ofNat (a : BitVec 64) (k : Nat) :
    a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_comm, Nat.add_mod]

private theorem mem_readBytes_getElem (m : Memory) (a : BitVec 64) (n : Nat) {k : Nat}
    (hk : k < n) :
    (m.readBytes a n)[k]'(by rw [mem_readBytes_length]; exact hk) =
      m.read8 (a + BitVec.ofNat 64 k) := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [Mem.readBytes]
    | succ k' =>
      simp only [Mem.readBytes, List.getElem_cons_succ]
      rw [ih (a + 1#64) (by omega), bv64_add_one_add_ofNat]

private theorem mem_readBytes_congr {m1 m2 : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ k < n, m1.read8 (a + BitVec.ofNat 64 k) = m2.read8 (a + BitVec.ofNat 64 k)) :
    m1.readBytes a n = m2.readBytes a n := by
  apply List.ext_getElem
  · rw [mem_readBytes_length, mem_readBytes_length]
  · intro k h1 h2
    have hk : k < n := by rwa [mem_readBytes_length] at h1
    rw [mem_readBytes_getElem m1 a n hk, mem_readBytes_getElem m2 a n hk]
    exact h k hk

private theorem mem_readBytes_split (m : Memory) (a : BitVec 64) (n1 n2 : Nat) :
    m.readBytes a (n1 + n2) = m.readBytes a n1 ++ m.readBytes (a + BitVec.ofNat 64 n1) n2 := by
  induction n1 generalizing a with
  | zero => simp [Mem.readBytes]
  | succ n1 ih =>
    rw [Nat.succ_add, Mem.readBytes, Mem.readBytes, List.cons_append, ih (a + 1#64),
      bv64_add_one_add_ofNat]

private theorem extractLsb'_append8 (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) :
    let w := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    w.extractLsb' 0 8 = b0 ∧ w.extractLsb' 8 8 = b1 ∧
    w.extractLsb' 16 8 = b2 ∧ w.extractLsb' 24 8 = b3 ∧
    w.extractLsb' 32 8 = b4 ∧ w.extractLsb' 40 8 = b5 ∧
    w.extractLsb' 48 8 = b6 ∧ w.extractLsb' 56 8 = b7 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
       Bool.true_and];
     repeat (first | split | rfl | omega | (congr 1; omega)))

private theorem FastMem.readBytes8Aux_eq (fm : FastMem) (a : BitVec 64) (r q : Nat) :
    fm.readBytes8Aux a r q = fm.toMem.readBytes a (q * 8 + r) := by
  induction q generalizing a with
  | zero =>
    simp only [FastMem.readBytes8Aux, Nat.zero_mul, Nat.zero_add]
    exact fm.readBytesSlow_eq a r
  | succ q ih =>
    have hstep : (q + 1) * 8 + r = (q * 8 + r) + 8 := by omega
    rw [hstep]
    unfold FastMem.readBytes8Aux
    simp only [forceBv64_eq]
    rw [fm.read64_eq_bytes]
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
      extractLsb'_append8 (fm.read8 (a + 7#64)) (fm.read8 (a + 6#64)) (fm.read8 (a + 5#64))
        (fm.read8 (a + 4#64)) (fm.read8 (a + 3#64)) (fm.read8 (a + 2#64))
        (fm.read8 (a + 1#64)) (fm.read8 (a + 0#64))
    rw [e0, e1, e2, e3, e4, e5, e6, e7, ih (a + 8#64)]
    have ha1 : a + 1#64 + 1#64 = a + 2#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : a + 3#64 + 1#64 = a + 4#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : a + 5#64 + 1#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
    have ha6 : a + 6#64 + 1#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
    have ha7 : a + 7#64 + 1#64 = a + 8#64 := by rw [BitVec.add_assoc]; rfl
    simp only [Mem.readBytes, BitVec.add_zero, FastMem.read8_eq,
      ha1, ha2, ha3, ha4, ha5, ha6, ha7]

private theorem FastMem.readBytesFast?_eq (fm : FastMem) {addr : BitVec 64} {n : Nat}
    {res : List (BitVec 8)} (h : fm.readBytesFast? addr n = some res) :
    res = fm.toMem.readBytes addr n := by
  induction fm generalizing addr n res with
  | init _ _ _ _ => cases h
  | vmaOp prev op dirty ih =>
    unfold FastMem.readBytesFast? at h
    split at h
    · rename_i hclean
      have hdm : ∀ k < n, dirty.get? (addr + BitVec.ofNat 64 k) = none :=
        fun k hk => dirtyRangeClean_sound hclean hk
      cases op with
      | mapZero b l perm anon =>
        dsimp only at h
        split at h
        · rename_i hdisj
          rw [ih h]
          refine mem_readBytes_congr fun k hk => ?_
          rw [← FastMem.read8_eq, ← FastMem.read8_eq]
          simp only [FastMem.read8, FastMem.lookup, hdm k hk]
          have hout := rangeDisjoint_sound hdisj hk
          rcases prev.lookup (addr + BitVec.ofNat 64 k) with _ | ⟨_ | ⟨p, v⟩, by0⟩ <;>
            simp only [applyMapZeroCell, hout, ↓reduceIte]
        · cases h
      | unmapNonFrozen b l =>
        dsimp only at h
        split at h
        · rename_i hdisj
          rw [ih h]
          refine mem_readBytes_congr fun k hk => ?_
          rw [← FastMem.read8_eq, ← FastMem.read8_eq]
          have hout := rangeDisjoint_sound hdisj hk
          simp only [FastMem.read8, FastMem.lookup, hdm k hk, applyUnmapCell, hout,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · cases h
      | setPermNonFrozen b l perm =>
        dsimp only at h
        rw [ih h]
        refine mem_readBytes_congr fun k hk => ?_
        rw [← FastMem.read8_eq, ← FastMem.read8_eq]
        simp only [FastMem.read8, FastMem.lookup, hdm k hk, cellByte_applySetPermCell]
      | zeroNonFrozen b l =>
        dsimp only at h
        split at h
        · rename_i hdisj
          rw [ih h]
          refine mem_readBytes_congr fun k hk => ?_
          rw [← FastMem.read8_eq, ← FastMem.read8_eq]
          have hout := rangeDisjoint_sound hdisj hk
          simp only [FastMem.read8, FastMem.lookup, hdm k hk, applyZeroCell, hout,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · cases h
      | madvFreeNonFrozen b l =>
        dsimp only at h
        rw [ih h]
        refine mem_readBytes_congr fun k hk => ?_
        rw [← FastMem.read8_eq, ← FastMem.read8_eq]
        simp only [FastMem.read8, FastMem.lookup, hdm k hk, cellByte_applyMadvFreeCell]
      | remapRw ob ol nb nl =>
        dsimp only at h
        split at h
        · rename_i hdisj
          simp only [Bool.and_eq_true] at hdisj
          rw [ih h]
          refine mem_readBytes_congr fun k hk => ?_
          rw [← FastMem.read8_eq, ← FastMem.read8_eq]
          have houtOld := rangeDisjoint_sound hdisj.1 hk
          have houtNew := rangeDisjoint_sound hdisj.2 hk
          simp only [FastMem.read8, FastMem.lookup, hdm k hk, houtOld, houtNew, ↓reduceIte]
          split <;> rfl
        · cases h
      | writeBlock b l bs tree hmatch =>
        dsimp only at h
        split at h
        · rename_i hexact
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hexact
          rcases hexact with ⟨⟨⟨haddr, hn⟩, hl64⟩, hnf⟩
          subst haddr; subst hn
          apply List.ext_getElem
          · rw [hmatch.2, mem_readBytes_length]
          · intro k h1 _
            have hk : k < n := by omega
            rw [mem_readBytes_getElem _ addr n hk, ← FastMem.read8_eq]
            have hfr := prev.exactAllNonFrozen_sound hnf hk
            rw [← prev.perm_eq, FastMem.perm] at hfr
            have hsub : (addr + BitVec.ofNat 64 k - addr).toNat = k := by
              have hb0 : (addr - addr).toNat = 0 := by simp
              have hs := bv64_sub_add_toNat (a := addr) (b := addr) (k := k) (by omega)
              omega
            have htg : tree.get? k = some bs[k] := by
              rw [hmatch.1.2 k, List.getElem?_eq_getElem h1]
            simp only [FastMem.read8, FastMem.lookup, hdm k hk, applyWriteBlockCell, hsub, hk,
              hfr, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, htg, cellByte]
        · split at h
          · rename_i _ hdisj
            rw [ih h]
            refine mem_readBytes_congr fun k hk => ?_
            rw [← FastMem.read8_eq, ← FastMem.read8_eq]
            have hout := rangeDisjoint_sound hdisj hk
            simp only [FastMem.read8, FastMem.lookup, hdm k hk, applyWriteBlockCell, hout,
              decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · split at h
            · rename_i _ _ hsubc
              simp only [Option.some.injEq] at h; subst h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hsubc
              rcases hsubc with ⟨⟨hl64, hbound⟩, hnf⟩
              apply List.ext_getElem
              · simp only [List.length_take, List.length_drop, mem_readBytes_length, hmatch.2]
                omega
              · intro k h1 _
                have hk : k < n := by
                  simp only [List.length_take, List.length_drop, hmatch.2] at h1; omega
                rw [List.getElem_take, List.getElem_drop,
                  mem_readBytes_getElem _ addr n hk, ← FastMem.read8_eq]
                have hfr := prev.exactAllNonFrozen_sound hnf hk
                rw [← prev.perm_eq, FastMem.perm] at hfr
                have hsub : (addr + BitVec.ofNat 64 k - b).toNat = (addr - b).toNat + k :=
                  bv64_sub_add_toNat (a := addr) (b := b) (k := k) (by omega)
                have hlt : (addr - b).toNat + k < l := by omega
                have hltBs : (addr - b).toNat + k < bs.length := by omega
                have htg : tree.get? ((addr - b).toNat + k) = some bs[(addr - b).toNat + k] := by
                  rw [hmatch.1.2 _, List.getElem?_eq_getElem hltBs]
                simp only [FastMem.read8, FastMem.lookup, hdm k hk, applyWriteBlockCell, hsub, hlt,
                  hfr, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, htg, cellByte]
            · split at h
              · rename_i _ _ _ hsuf
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsuf
                rcases hsuf with ⟨⟨⟨hpPos, hsum⟩, hn64⟩, hnf⟩
                cases hpfx : prev.readBytesFast? addr (b - addr).toNat with
                | none => rw [hpfx] at h; cases h
                | some pfx =>
                  rw [hpfx] at h; simp only [Option.some.injEq] at h; subst h
                  rw [← hsum, mem_readBytes_split]
                  congr 1
                  · rw [ih hpfx]
                    refine mem_readBytes_congr fun k hk => ?_
                    rw [← FastMem.read8_eq, ← FastMem.read8_eq]
                    have hdk := hdm k (by omega)
                    have hout : ¬ ((addr + BitVec.ofNat 64 k - b).toNat < l) := by
                      have ha := addr.isLt
                      have hb := b.isLt
                      have hba := (b - addr).isLt
                      have hba_eq : (b - addr).toNat = (2 ^ 64 - addr.toNat + b.toNat) % 2 ^ 64 :=
                        BitVec.toNat_sub b addr
                      have hcur : (addr + BitVec.ofNat 64 k - b).toNat =
                          (2 ^ 64 - b.toNat + (addr.toNat + k % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 := by
                        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
                      omega
                    simp only [FastMem.read8, FastMem.lookup, hdk, applyWriteBlockCell, hout,
                      decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  · have haddrB : addr + BitVec.ofNat 64 (b - addr).toNat = b := by
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
                      have := addr.isLt; have := b.isLt; omega
                    rw [haddrB]
                    apply List.ext_getElem
                    · rw [hmatch.2, mem_readBytes_length]
                    · intro k h1 _
                      have hk : k < l := by omega
                      rw [mem_readBytes_getElem _ b l hk, ← FastMem.read8_eq]
                      have hfr := prev.exactAllNonFrozen_sound hnf hk
                      rw [← prev.perm_eq, FastMem.perm] at hfr
                      have hbk : b + BitVec.ofNat 64 k =
                          addr + BitVec.ofNat 64 ((b - addr).toNat + k) := by
                        conv => lhs; rw [← haddrB]
                        rw [BitVec.add_assoc]
                        congr 1
                        apply BitVec.eq_of_toNat_eq
                        simp [BitVec.toNat_add, Nat.add_mod]
                      have hdk : dirty.get? (b + BitVec.ofNat 64 k) = none := by
                        rw [hbk]; exact hdm ((b - addr).toNat + k) (by omega)
                      have hsub : (b + BitVec.ofNat 64 k - b).toNat = k := by
                        have hb0 : (b - b).toNat = 0 := by simp
                        have hs := bv64_sub_add_toNat (a := b) (b := b) (k := k) (by omega)
                        omega
                      have htg : tree.get? k = some bs[k] := by
                        rw [hmatch.1.2 k, List.getElem?_eq_getElem h1]
                      simp only [FastMem.read8, FastMem.lookup, hdk, applyWriteBlockCell, hsub, hk,
                        hfr, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, htg, cellByte]
              · cases h
    · cases h

theorem FastMem.readBytes_eq (fm : FastMem) (a : BitVec 64) (n : Nat) :
    fm.readBytes a n = fm.toMem.readBytes a n := by
  have hdiv : (n >>> 3) * 8 + (n &&& 7) = n := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod n 3]; omega
  unfold FastMem.readBytes
  split
  · rename_i h0
    have hn : n = 0 := beq_iff_eq.mp h0
    subst hn; rfl
  · split
    · exact fm.readBytesSlow_eq a n
    · split
      · cases hf : fm.readBytesFast? a n with
        | none =>
          rw [fm.readBytes8Aux_eq, hdiv]
        | some res =>
          exact fm.readBytesFast?_eq hf
      · rw [fm.readBytes8Aux_eq, hdiv]

/-! ## 5. Fast Unchecked Writes (`write8`..`write128`, `writeBytes`) & Soundness -/

/-- Update a single cell in the top-level `DirtyMap` overlay of `fm`, forcing the root to WHNF. -/
@[expose] def FastMem.setDirty : FastMem → BitVec 64 → Cell → FastMem
  | .init baseRegs stackBase stackLen dirty, a, c =>
    forceOct1 (dirty.set a c) fun dirty' => .init baseRegs stackBase stackLen dirty'
  | .vmaOp prev op dirty, a, c =>
    forceOct1 (dirty.set a c) fun dirty' => .vmaOp prev op dirty'

/-- Replace an aligned 8-byte leaf in the top-level `DirtyMap` overlay of `fm`. -/
@[expose] def FastMem.setDirtyLeaf8 : FastMem → BitVec 64 → Oct1 (Option Cell) → FastMem
  | .init baseRegs stackBase stackLen dirty, a, leaf =>
    forceOct1 (dirty.setLeaf8 a leaf) fun dirty' => .init baseRegs stackBase stackLen dirty'
  | .vmaOp prev op dirty, a, leaf =>
    forceOct1 (dirty.setLeaf8 a leaf) fun dirty' => .vmaOp prev op dirty'

theorem FastMem.lookup_setDirty (fm : FastMem) (a a' : BitVec 64) (c : Cell) :
    (fm.setDirty a c).lookup a' = if a' = a then c else fm.lookup a' := by
  cases fm <;> simp only [FastMem.setDirty, forceOct1_eq, FastMem.lookup, DirtyMap.get?_set] <;>
    (by_cases h : a' = a <;> simp [h])

private theorem FastMem.lookup_setDirtyLeaf8_eq (fm : FastMem) (a a' : BitVec 64)
    (leaf : Oct1 (Option Cell)) (hdiv : a'.toNat >>> 3 = a.toNat >>> 3) {c : Cell}
    (hslot : Oct1.get none leaf (a'.toNat &&& 7) = some c) :
    (fm.setDirtyLeaf8 a leaf).lookup a' = c := by
  cases fm <;> simp only [FastMem.setDirtyLeaf8, forceOct1_eq, FastMem.lookup,
    DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte, hslot, id]

private theorem FastMem.lookup_setDirtyLeaf8_ne (fm : FastMem) (a a' : BitVec 64)
    (leaf : Oct1 (Option Cell)) (hdiv : a'.toNat >>> 3 ≠ a.toNat >>> 3) :
    (fm.setDirtyLeaf8 a leaf).lookup a' = fm.lookup a' := by
  cases fm <;> simp only [FastMem.setDirtyLeaf8, forceOct1_eq, FastMem.lookup,
    DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte]

/-- CPS cell-write helper updating `VmMeta.onWrite` and forcing the new cell to WHNF. -/
@[expose, inline] def writeCellK {α : Type} (c : Cell) (b : BitVec 8) (k : Cell → α) : α :=
  forceCell (some (cellWriteMeta c, b)) k

private def writeCellSpec (c : Cell) (b : BitVec 8) : Cell :=
  some (cellWriteMeta c, b)

private theorem writeCellK_eq {α : Type} (c : Cell) (b : BitVec 8) (k : Cell → α) :
    writeCellK c b k = k (writeCellSpec c b) := by
  simp only [writeCellK, writeCellSpec, forceCell_eq]

/-- Write a single byte to `fm` (preserving architectural permissions and clearing `lazyFree`). -/
@[expose] def FastMem.write8 (fm : FastMem) (addr : BitVec 64) (val : BitVec 8) : FastMem :=
  writeCellK (fm.lookup addr) val fun c' => fm.setDirty addr c'

theorem FastMem.toMem_write8 (fm : FastMem) (addr : BitVec 64) (val : BitVec 8) :
    (fm.write8 addr val).toMem = fm.toMem.write8 addr val := by
  apply Mem.ext; funext a
  simp only [FastMem.toMem, FastMem.write8, writeCellK, forceCell_eq, Mem.write8,
    FastMem.lookup_setDirty]
  by_cases h : a = addr
  · simp only [h, ↓reduceIte]
    rcases fm.lookup addr with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl
  · simp only [h, ↓reduceIte]

/-- Write a 16-bit little-endian halfword to `fm`. -/
@[expose] def FastMem.write16 (fm : FastMem) (addr : BitVec 64) (val : BitVec 16) : FastMem :=
  (fm.write8 (addr + 0#64) (val.extractLsb' 0 8)).write8 (addr + 1#64) (val.extractLsb' 8 8)

/-- Write a 32-bit little-endian word to `fm`. -/
@[expose] def FastMem.write32 (fm : FastMem) (addr : BitVec 64) (val : BitVec 32) : FastMem :=
  let fm := fm.write8 (addr + 0#64) (val.extractLsb' 0 8)
  let fm := fm.write8 (addr + 1#64) (val.extractLsb' 8 8)
  let fm := fm.write8 (addr + 2#64) (val.extractLsb' 16 8)
  fm.write8 (addr + 3#64) (val.extractLsb' 24 8)

/-- Unaligned fallback for 64-bit stores. -/
@[expose] def FastMem.write64Slow (fm : FastMem) (addr : BitVec 64) (val : BitVec 64) : FastMem :=
  let fm := fm.write8 (addr + 0#64) (val.extractLsb' 0 8)
  let fm := fm.write8 (addr + 1#64) (val.extractLsb' 8 8)
  let fm := fm.write8 (addr + 2#64) (val.extractLsb' 16 8)
  let fm := fm.write8 (addr + 3#64) (val.extractLsb' 24 8)
  let fm := fm.write8 (addr + 4#64) (val.extractLsb' 32 8)
  let fm := fm.write8 (addr + 5#64) (val.extractLsb' 40 8)
  let fm := fm.write8 (addr + 6#64) (val.extractLsb' 48 8)
  fm.write8 (addr + 7#64) (val.extractLsb' 56 8)

/-- Look up cell `a` bypassing the top-level `DirtyMap` (used when an aligned 8-byte leaf is absent). -/
@[expose] def FastMem.lookupNoDirty : FastMem → BitVec 64 → Cell
  | .init baseRegs stackBase stackLen _, a =>
    fallbackStack stackBase stackLen a (FastRegion.lookup baseRegs a)
  | .vmaOp prev op _, a =>
    VmaLayer.casesOn (motive := fun _ => Cell) op
      (fun base len perm anon => applyMapZeroCell base len perm anon a (prev.lookup a))
      (fun base len => applyUnmapCell base len (prev.lookup a) a)
      (fun base len perm => applySetPermCell base len perm (prev.lookup a) a)
      (fun base len => applyZeroCell base len (prev.lookup a) a)
      (fun base len => applyMadvFreeCell base len (prev.lookup a) a)
      (fun oldBase oldSize newBase newSize =>
        let cur := prev.lookup a
        if (cellPerm cur).frozen then cur
        else if (a - newBase).toNat < newSize then
          let off := (a - newBase).toNat
          if off < oldSize then
            let src := prev.lookup (oldBase + BitVec.ofNat 64 off)
            some (some (Perm.rw, { lazyFree := cellIsLazyFree src, anon := cellIsAnon src }),
              cellByte src)
          else
            some (some (Perm.rw, {}), 0#8)
        else if (a - oldBase).toNat < oldSize then none
        else cur)
      (fun base len _ tree _ => applyWriteBlockCell base len tree (prev.lookup a) a)

private theorem FastMem.lookup_of_dirty_eq (fm : FastMem) {a : BitVec 64} {c : Cell}
    (h : fm.dirty.get? a = some c) :
    fm.lookup a = c := by
  cases fm <;> simp only [FastMem.dirty] at h <;> simp only [FastMem.lookup, h, id]

private theorem FastMem.lookupNoDirty_eq (fm : FastMem) {a : BitVec 64}
    (h : fm.dirty.get? a = none) :
    fm.lookupNoDirty a = fm.lookup a := by
  cases fm <;> simp only [FastMem.dirty] at h <;>
    simp only [FastMem.lookupNoDirty, FastMem.lookup, h]

@[expose, inline] def resolveSlot (fm : FastMem) (a : BitVec 64) : Option Cell → Cell
  | some c => c
  | none => fm.lookup a

private theorem resolveSlot_eq (fm : FastMem) {a : BitVec 64} {o : Option Cell}
    (h : fm.dirty.get? a = o) :
    resolveSlot fm a o = fm.lookup a := by
  cases o with
  | none => rfl
  | some c => exact (FastMem.lookup_of_dirty_eq fm h).symm

@[expose, inline] def writeLeaf8K (fm : FastMem) (addr : BitVec 64) (val : BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 : Cell) : FastMem :=
  writeCellK c0 (val.extractLsb' 0 8) fun c0' =>
  writeCellK c1 (val.extractLsb' 8 8) fun c1' =>
  writeCellK c2 (val.extractLsb' 16 8) fun c2' =>
  writeCellK c3 (val.extractLsb' 24 8) fun c3' =>
  writeCellK c4 (val.extractLsb' 32 8) fun c4' =>
  writeCellK c5 (val.extractLsb' 40 8) fun c5' =>
  writeCellK c6 (val.extractLsb' 48 8) fun c6' =>
  writeCellK c7 (val.extractLsb' 56 8) fun c7' =>
    fm.setDirtyLeaf8 addr
      (.branch (some c0') (some c1') (some c2') (some c3')
               (some c4') (some c5') (some c6') (some c7'))

@[expose, inline] def writeLeaf8Branch (fm : FastMem) (addr val : BitVec 64) :
    Oct1 (Option Cell) → FastMem
  | .branch o0 o1 o2 o3 o4 o5 o6 o7 =>
    writeLeaf8K fm addr val
      (resolveSlot fm (addr + 0#64) o0) (resolveSlot fm (addr + 1#64) o1)
      (resolveSlot fm (addr + 2#64) o2) (resolveSlot fm (addr + 3#64) o3)
      (resolveSlot fm (addr + 4#64) o4) (resolveSlot fm (addr + 5#64) o5)
      (resolveSlot fm (addr + 6#64) o6) (resolveSlot fm (addr + 7#64) o7)
  | .none => fm.write64Slow addr val

/-- Write a 64-bit little-endian doubleword to `fm`, updating an entire 8-byte dirty leaf in one
    `DirtyMap` traversal when 8-byte aligned. -/
@[expose] def FastMem.write64 (fm : FastMem) (addr : BitVec 64) (val : BitVec 64) : FastMem :=
  if (addr.toNat &&& 7) == 0 then
    Option.casesOn (motive := fun _ => FastMem) (fm.dirty.getLeaf8? addr)
      (writeLeaf8K fm addr val
        (fm.lookupNoDirty (addr + 0#64)) (fm.lookupNoDirty (addr + 1#64))
        (fm.lookupNoDirty (addr + 2#64)) (fm.lookupNoDirty (addr + 3#64))
        (fm.lookupNoDirty (addr + 4#64)) (fm.lookupNoDirty (addr + 5#64))
        (fm.lookupNoDirty (addr + 6#64)) (fm.lookupNoDirty (addr + 7#64)))
      (writeLeaf8Branch fm addr val)
  else fm.write64Slow addr val

/-- Write a 128-bit little-endian quadword to `fm`. -/
@[expose] def FastMem.write128 (fm : FastMem) (addr : BitVec 64) (val : BitVec 128) : FastMem :=
  (fm.write64 addr (val.extractLsb' 0 64)).write64 (addr + 8#64) (val.extractLsb' 64 64)

/-- Check whether `xs.length ≥ k` by inspecting at most `k` cons cells. -/
@[expose] def isLenAtLeast {α : Type} : Nat → List α → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, _ :: xs => isLenAtLeast k xs

/-- Byte-by-byte fallback for small or wrapping `writeBytes` calls. -/
@[expose] def FastMem.writeBytesSlow (fm : FastMem) (addr : BitVec 64) :
    List (BitVec 8) → FastMem
  | [] => fm
  | b :: bs => (fm.write8 addr b).writeBytesSlow (addr + 1#64) bs

/-- Write 8-byte aligned chunks via `FastMem.write64` using structural fuel (zero `brecOn` or
    `WellFounded.fix` terms), falling back to `writeBytesSlow` for `< 8` tail bytes or if fuel
    is exhausted. -/
@[expose] def FastMem.writeBytesAligned8Aux (fm : FastMem) (addr : BitVec 64) :
    Nat → List (BitVec 8) → FastMem
  | 0, bs => fm.writeBytesSlow addr bs
  | fuel + 1, bs =>
    match bs with
    | [] => fm
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      forceBv64 (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) fun w64 =>
        forceBv64 (addr + 8#64) fun nextAddr =>
          (fm.write64 addr w64).writeBytesAligned8Aux nextAddr fuel rest
    | bs => fm.writeBytesSlow addr bs

/-- Write up to `k` unaligned prefix bytes via `FastMem.write8`, then switch to 8-byte aligned
    writes via `writeBytesAligned8Aux`. -/
@[expose] def FastMem.writeBytesAlignPrefix (fm : FastMem) (addr : BitVec 64) :
    Nat → List (BitVec 8) → FastMem
  | 0, bs => fm.writeBytesAligned8Aux addr 4096 bs
  | _ + 1, [] => fm
  | k + 1, b :: rest =>
    forceBv64 (addr + 1#64) fun nextAddr =>
      (fm.write8 addr b).writeBytesAlignPrefix nextAddr k rest

/-- Fast contiguous byte-range write into the top `DirtyMap`: writes unaligned prefix bytes via
    `write8`, then 8-byte aligned chunks via `write64` (1 `DirtyMap` traversal per 8 bytes),
    then `< 8` tail bytes via `write8`, with zero new `VmaLayer` overlays and zero `dirty`
    wipes. -/
@[expose] def FastMem.writeBytesFast (fm : FastMem) (addr : BitVec 64)
    (bs : List (BitVec 8)) : FastMem :=
  match bs with
  | [] => fm
  | _ =>
    forceBv64 addr fun a =>
      forceNat (a.toNat &&& 7) fun rem =>
        if rem == 0 then
          fm.writeBytesAligned8Aux a 4096 bs
        else
          fm.writeBytesAlignPrefix a (8 - rem) bs

theorem FastMem.toMem_write16 (fm : FastMem) (addr : BitVec 64) (val : BitVec 16) :
    (fm.write16 addr val).toMem = fm.toMem.write16 addr val := by
  simp only [FastMem.write16, Mem.write16, FastMem.toMem_write8]

theorem FastMem.toMem_write32 (fm : FastMem) (addr : BitVec 64) (val : BitVec 32) :
    (fm.write32 addr val).toMem = fm.toMem.write32 addr val := by
  simp only [FastMem.write32, Mem.write32, FastMem.toMem_write8]

private theorem FastMem.toMem_write64Slow (fm : FastMem) (addr : BitVec 64) (val : BitVec 64) :
    (fm.write64Slow addr val).toMem = fm.toMem.write64 addr val := by
  simp only [FastMem.write64Slow, Mem.write64, FastMem.toMem_write8]

private theorem aligned8_add_props {addr : BitVec 64} (ha : addr.toNat &&& 7 = 0)
    {j : Nat} (hj : j < 8) :
    (addr + BitVec.ofNat 64 j).toNat >>> 3 = addr.toNat >>> 3 ∧
    (addr + BitVec.ofNat 64 j).toNat &&& 7 = j := by
  have hlt : addr.toNat < 2 ^ 64 := addr.isLt
  have hmod : addr.toNat &&& 7 = addr.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod addr.toNat 3
  have hno_ovf : addr.toNat + j < 2 ^ 64 := by omega
  have htoNat : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  constructor
  · rw [htoNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
  · rw [htoNat, Nat.and_two_pow_sub_one_eq_mod _ 3]; omega

private theorem aligned8_eq_add_mod8 {addr a : BitVec 64} (ha : addr.toNat &&& 7 = 0)
    (hdiv : a.toNat >>> 3 = addr.toNat >>> 3) :
    a = addr + BitVec.ofNat 64 (a.toNat &&& 7) := by
  have hlt : addr.toNat < 2 ^ 64 := addr.isLt
  have hmod_addr : addr.toNat &&& 7 = addr.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod addr.toNat 3
  have hmod_a : a.toNat &&& 7 = a.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  simp only [Nat.shiftRight_eq_div_pow] at hdiv
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt2 : a.toNat % 8 < 8 := Nat.mod_lt _ (by omega)
  have hno_ovf : addr.toNat + a.toNat % 8 < 2 ^ 64 := by omega
  omega

private theorem mem_write8_ne {m : Memory} {a b : BitVec 64} {v : BitVec 8} (hne : a ≠ b) :
    (m.write8 b v).cells a = m.cells a := by
  simp [Mem.write8, hne]

private theorem mem_write8_eq (m : Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).cells a = writeCellSpec (m.cells a) v := by
  simp only [Mem.write8, ↓reduceIte, writeCellSpec, cellWriteMeta]
  rcases m.cells a with _ | ⟨_ | ⟨p, vm⟩, b0⟩ <;> rfl

private theorem FastMem.toMem_write64Leaf8 (fm : FastMem) {addr : BitVec 64}
    (ha0 : addr.toNat &&& 7 = 0) (val : BitVec 64) {c0 c1 c2 c3 c4 c5 c6 c7 : Cell}
    (hl0 : fm.lookup (addr + 0#64) = c0) (hl1 : fm.lookup (addr + 1#64) = c1)
    (hl2 : fm.lookup (addr + 2#64) = c2) (hl3 : fm.lookup (addr + 3#64) = c3)
    (hl4 : fm.lookup (addr + 4#64) = c4) (hl5 : fm.lookup (addr + 5#64) = c5)
    (hl6 : fm.lookup (addr + 6#64) = c6) (hl7 : fm.lookup (addr + 7#64) = c7) :
    (writeLeaf8K fm addr val c0 c1 c2 c3 c4 c5 c6 c7).toMem = fm.toMem.write64 addr val := by
  unfold writeLeaf8K
  simp only [writeCellK_eq]
  apply Mem.ext; funext a
  change (fm.setDirtyLeaf8 addr _).lookup a = (fm.toMem.write64 addr val).cells a
  by_cases hdiv : a.toNat >>> 3 = addr.toNat >>> 3
  · have heq := aligned8_eq_add_mod8 ha0 hdiv
    have hlt8 : a.toNat &&& 7 < 8 := by
      rw [Nat.and_two_pow_sub_one_eq_mod a.toNat 3]; exact Nat.mod_lt _ (by omega)
    have hne_of_ne : ∀ (j k : Nat), j < 8 → k < 8 → j ≠ k →
        addr + BitVec.ofNat 64 j ≠ addr + BitVec.ofNat 64 k := by
      intro j k hj hk hjk heq_bv
      have hj_and := (aligned8_add_props ha0 hj).2
      have hk_and := (aligned8_add_props ha0 hk).2
      rw [heq_bv, hk_and] at hj_and
      exact hjk hj_and.symm
    unfold Mem.write64
    match hm : a.toNat &&& 7, hlt8 with
    | 0, _ =>
      have hslot : Oct1.get none (Oct1.branch
          (some (writeCellSpec c0 (val.extractLsb' 0 8)))
          (some (writeCellSpec c1 (val.extractLsb' 8 8)))
          (some (writeCellSpec c2 (val.extractLsb' 16 8)))
          (some (writeCellSpec c3 (val.extractLsb' 24 8)))
          (some (writeCellSpec c4 (val.extractLsb' 32 8)))
          (some (writeCellSpec c5 (val.extractLsb' 40 8)))
          (some (writeCellSpec c6 (val.extractLsb' 48 8)))
          (some (writeCellSpec c7 (val.extractLsb' 56 8)))) (a.toNat &&& 7) =
          some (writeCellSpec c0 (val.extractLsb' 0 8)) := by rw [hm]; rfl
      rw [hm] at heq; subst heq
      rw [fm.lookup_setDirtyLeaf8_eq addr _ _ hdiv hslot]
      rw [mem_write8_ne (hne_of_ne 0 7 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 0 6 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 0 5 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 0 4 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 0 3 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 0 2 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 0 1 (by omega) (by omega) (by omega)),
          mem_write8_eq]
      exact congrArg (fun c => writeCellSpec c _) hl0.symm
    | 1, _ =>
      have hslot : Oct1.get none (Oct1.branch
          (some (writeCellSpec c0 (val.extractLsb' 0 8)))
          (some (writeCellSpec c1 (val.extractLsb' 8 8)))
          (some (writeCellSpec c2 (val.extractLsb' 16 8)))
          (some (writeCellSpec c3 (val.extractLsb' 24 8)))
          (some (writeCellSpec c4 (val.extractLsb' 32 8)))
          (some (writeCellSpec c5 (val.extractLsb' 40 8)))
          (some (writeCellSpec c6 (val.extractLsb' 48 8)))
          (some (writeCellSpec c7 (val.extractLsb' 56 8)))) (a.toNat &&& 7) =
          some (writeCellSpec c1 (val.extractLsb' 8 8)) := by rw [hm]; rfl
      rw [hm] at heq; subst heq
      rw [fm.lookup_setDirtyLeaf8_eq addr _ _ hdiv hslot]
      rw [mem_write8_ne (hne_of_ne 1 7 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 1 6 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 1 5 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 1 4 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 1 3 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 1 2 (by omega) (by omega) (by omega)),
          mem_write8_eq,
          mem_write8_ne (hne_of_ne 1 0 (by omega) (by omega) (by omega))]
      exact congrArg (fun c => writeCellSpec c _) hl1.symm
    | 2, _ =>
      have hslot : Oct1.get none (Oct1.branch
          (some (writeCellSpec c0 (val.extractLsb' 0 8)))
          (some (writeCellSpec c1 (val.extractLsb' 8 8)))
          (some (writeCellSpec c2 (val.extractLsb' 16 8)))
          (some (writeCellSpec c3 (val.extractLsb' 24 8)))
          (some (writeCellSpec c4 (val.extractLsb' 32 8)))
          (some (writeCellSpec c5 (val.extractLsb' 40 8)))
          (some (writeCellSpec c6 (val.extractLsb' 48 8)))
          (some (writeCellSpec c7 (val.extractLsb' 56 8)))) (a.toNat &&& 7) =
          some (writeCellSpec c2 (val.extractLsb' 16 8)) := by rw [hm]; rfl
      rw [hm] at heq; subst heq
      rw [fm.lookup_setDirtyLeaf8_eq addr _ _ hdiv hslot]
      rw [mem_write8_ne (hne_of_ne 2 7 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 2 6 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 2 5 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 2 4 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 2 3 (by omega) (by omega) (by omega)),
          mem_write8_eq,
          mem_write8_ne (hne_of_ne 2 1 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 2 0 (by omega) (by omega) (by omega))]
      exact congrArg (fun c => writeCellSpec c _) hl2.symm
    | 3, _ =>
      have hslot : Oct1.get none (Oct1.branch
          (some (writeCellSpec c0 (val.extractLsb' 0 8)))
          (some (writeCellSpec c1 (val.extractLsb' 8 8)))
          (some (writeCellSpec c2 (val.extractLsb' 16 8)))
          (some (writeCellSpec c3 (val.extractLsb' 24 8)))
          (some (writeCellSpec c4 (val.extractLsb' 32 8)))
          (some (writeCellSpec c5 (val.extractLsb' 40 8)))
          (some (writeCellSpec c6 (val.extractLsb' 48 8)))
          (some (writeCellSpec c7 (val.extractLsb' 56 8)))) (a.toNat &&& 7) =
          some (writeCellSpec c3 (val.extractLsb' 24 8)) := by rw [hm]; rfl
      rw [hm] at heq; subst heq
      rw [fm.lookup_setDirtyLeaf8_eq addr _ _ hdiv hslot]
      rw [mem_write8_ne (hne_of_ne 3 7 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 3 6 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 3 5 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 3 4 (by omega) (by omega) (by omega)),
          mem_write8_eq,
          mem_write8_ne (hne_of_ne 3 2 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 3 1 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 3 0 (by omega) (by omega) (by omega))]
      exact congrArg (fun c => writeCellSpec c _) hl3.symm
    | 4, _ =>
      have hslot : Oct1.get none (Oct1.branch
          (some (writeCellSpec c0 (val.extractLsb' 0 8)))
          (some (writeCellSpec c1 (val.extractLsb' 8 8)))
          (some (writeCellSpec c2 (val.extractLsb' 16 8)))
          (some (writeCellSpec c3 (val.extractLsb' 24 8)))
          (some (writeCellSpec c4 (val.extractLsb' 32 8)))
          (some (writeCellSpec c5 (val.extractLsb' 40 8)))
          (some (writeCellSpec c6 (val.extractLsb' 48 8)))
          (some (writeCellSpec c7 (val.extractLsb' 56 8)))) (a.toNat &&& 7) =
          some (writeCellSpec c4 (val.extractLsb' 32 8)) := by rw [hm]; rfl
      rw [hm] at heq; subst heq
      rw [fm.lookup_setDirtyLeaf8_eq addr _ _ hdiv hslot]
      rw [mem_write8_ne (hne_of_ne 4 7 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 4 6 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 4 5 (by omega) (by omega) (by omega)),
          mem_write8_eq,
          mem_write8_ne (hne_of_ne 4 3 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 4 2 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 4 1 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 4 0 (by omega) (by omega) (by omega))]
      exact congrArg (fun c => writeCellSpec c _) hl4.symm
    | 5, _ =>
      have hslot : Oct1.get none (Oct1.branch
          (some (writeCellSpec c0 (val.extractLsb' 0 8)))
          (some (writeCellSpec c1 (val.extractLsb' 8 8)))
          (some (writeCellSpec c2 (val.extractLsb' 16 8)))
          (some (writeCellSpec c3 (val.extractLsb' 24 8)))
          (some (writeCellSpec c4 (val.extractLsb' 32 8)))
          (some (writeCellSpec c5 (val.extractLsb' 40 8)))
          (some (writeCellSpec c6 (val.extractLsb' 48 8)))
          (some (writeCellSpec c7 (val.extractLsb' 56 8)))) (a.toNat &&& 7) =
          some (writeCellSpec c5 (val.extractLsb' 40 8)) := by rw [hm]; rfl
      rw [hm] at heq; subst heq
      rw [fm.lookup_setDirtyLeaf8_eq addr _ _ hdiv hslot]
      rw [mem_write8_ne (hne_of_ne 5 7 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 5 6 (by omega) (by omega) (by omega)),
          mem_write8_eq,
          mem_write8_ne (hne_of_ne 5 4 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 5 3 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 5 2 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 5 1 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 5 0 (by omega) (by omega) (by omega))]
      exact congrArg (fun c => writeCellSpec c _) hl5.symm
    | 6, _ =>
      have hslot : Oct1.get none (Oct1.branch
          (some (writeCellSpec c0 (val.extractLsb' 0 8)))
          (some (writeCellSpec c1 (val.extractLsb' 8 8)))
          (some (writeCellSpec c2 (val.extractLsb' 16 8)))
          (some (writeCellSpec c3 (val.extractLsb' 24 8)))
          (some (writeCellSpec c4 (val.extractLsb' 32 8)))
          (some (writeCellSpec c5 (val.extractLsb' 40 8)))
          (some (writeCellSpec c6 (val.extractLsb' 48 8)))
          (some (writeCellSpec c7 (val.extractLsb' 56 8)))) (a.toNat &&& 7) =
          some (writeCellSpec c6 (val.extractLsb' 48 8)) := by rw [hm]; rfl
      rw [hm] at heq; subst heq
      rw [fm.lookup_setDirtyLeaf8_eq addr _ _ hdiv hslot]
      rw [mem_write8_ne (hne_of_ne 6 7 (by omega) (by omega) (by omega)),
          mem_write8_eq,
          mem_write8_ne (hne_of_ne 6 5 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 6 4 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 6 3 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 6 2 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 6 1 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 6 0 (by omega) (by omega) (by omega))]
      exact congrArg (fun c => writeCellSpec c _) hl6.symm
    | 7, _ =>
      have hslot : Oct1.get none (Oct1.branch
          (some (writeCellSpec c0 (val.extractLsb' 0 8)))
          (some (writeCellSpec c1 (val.extractLsb' 8 8)))
          (some (writeCellSpec c2 (val.extractLsb' 16 8)))
          (some (writeCellSpec c3 (val.extractLsb' 24 8)))
          (some (writeCellSpec c4 (val.extractLsb' 32 8)))
          (some (writeCellSpec c5 (val.extractLsb' 40 8)))
          (some (writeCellSpec c6 (val.extractLsb' 48 8)))
          (some (writeCellSpec c7 (val.extractLsb' 56 8)))) (a.toNat &&& 7) =
          some (writeCellSpec c7 (val.extractLsb' 56 8)) := by rw [hm]; rfl
      rw [hm] at heq; subst heq
      rw [fm.lookup_setDirtyLeaf8_eq addr _ _ hdiv hslot]
      rw [mem_write8_eq,
          mem_write8_ne (hne_of_ne 7 6 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 7 5 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 7 4 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 7 3 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 7 2 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 7 1 (by omega) (by omega) (by omega)),
          mem_write8_ne (hne_of_ne 7 0 (by omega) (by omega) (by omega))]
      exact congrArg (fun c => writeCellSpec c _) hl7.symm
    | _ + 8, hlt => omega
  · rw [fm.lookup_setDirtyLeaf8_ne addr _ _ hdiv]
    have hne : ∀ (j : Nat), j < 8 → a ≠ addr + BitVec.ofNat 64 j := by
      intro j hj heq_bv
      apply hdiv
      rw [heq_bv]
      exact (aligned8_add_props ha0 hj).1
    unfold Mem.write64
    rw [mem_write8_ne (hne 7 (by omega)), mem_write8_ne (hne 6 (by omega)),
        mem_write8_ne (hne 5 (by omega)), mem_write8_ne (hne 4 (by omega)),
        mem_write8_ne (hne 3 (by omega)), mem_write8_ne (hne 2 (by omega)),
        mem_write8_ne (hne 1 (by omega)), mem_write8_ne (hne 0 (by omega))]
    rfl

theorem FastMem.toMem_write64 (fm : FastMem) (addr : BitVec 64) (val : BitVec 64) :
    (fm.write64 addr val).toMem = fm.toMem.write64 addr val := by
  unfold FastMem.write64
  split
  · rename_i halign
    have ha0 : addr.toNat &&& 7 = 0 := beq_iff_eq.mp halign
    cases hleaf : fm.dirty.getLeaf8? addr with
    | none =>
      have hg := fun (j : Nat) (hj : j < 8) =>
        DirtyMap.getLeaf8?_add_none fm.dirty hleaf (i := j) (by omega)
      exact fm.toMem_write64Leaf8 ha0 val
        (fm.lookupNoDirty_eq (by simpa using hg 0 (by omega))).symm
        (fm.lookupNoDirty_eq (by simpa using hg 1 (by omega))).symm
        (fm.lookupNoDirty_eq (by simpa using hg 2 (by omega))).symm
        (fm.lookupNoDirty_eq (by simpa using hg 3 (by omega))).symm
        (fm.lookupNoDirty_eq (by simpa using hg 4 (by omega))).symm
        (fm.lookupNoDirty_eq (by simpa using hg 5 (by omega))).symm
        (fm.lookupNoDirty_eq (by simpa using hg 6 (by omega))).symm
        (fm.lookupNoDirty_eq (by simpa using hg 7 (by omega))).symm
    | some leaf =>
      cases leaf with
      | none => exact fm.toMem_write64Slow addr val
      | branch o0 o1 o2 o3 o4 o5 o6 o7 =>
        have hg := fun (j : Nat) (hj : j < 8) => by
          have hd := DirtyMap.getLeaf8?_add_eq fm.dirty hleaf (i := j) (by omega)
          simp only [ha0, Nat.zero_add] at hd
          exact hd
        have hl0 : fm.lookup (addr + 0#64) = resolveSlot fm (addr + 0#64) o0 :=
          (resolveSlot_eq fm (by simpa [Oct1.get] using hg 0 (by omega))).symm
        have hl1 : fm.lookup (addr + 1#64) = resolveSlot fm (addr + 1#64) o1 :=
          (resolveSlot_eq fm (by simpa [Oct1.get] using hg 1 (by omega))).symm
        have hl2 : fm.lookup (addr + 2#64) = resolveSlot fm (addr + 2#64) o2 :=
          (resolveSlot_eq fm (by simpa [Oct1.get] using hg 2 (by omega))).symm
        have hl3 : fm.lookup (addr + 3#64) = resolveSlot fm (addr + 3#64) o3 :=
          (resolveSlot_eq fm (by simpa [Oct1.get] using hg 3 (by omega))).symm
        have hl4 : fm.lookup (addr + 4#64) = resolveSlot fm (addr + 4#64) o4 :=
          (resolveSlot_eq fm (by simpa [Oct1.get] using hg 4 (by omega))).symm
        have hl5 : fm.lookup (addr + 5#64) = resolveSlot fm (addr + 5#64) o5 :=
          (resolveSlot_eq fm (by simpa [Oct1.get] using hg 5 (by omega))).symm
        have hl6 : fm.lookup (addr + 6#64) = resolveSlot fm (addr + 6#64) o6 :=
          (resolveSlot_eq fm (by simpa [Oct1.get] using hg 6 (by omega))).symm
        have hl7 : fm.lookup (addr + 7#64) = resolveSlot fm (addr + 7#64) o7 :=
          (resolveSlot_eq fm (by simpa [Oct1.get] using hg 7 (by omega))).symm
        dsimp only [writeLeaf8Branch]
        exact fm.toMem_write64Leaf8 ha0 val hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
  · exact fm.toMem_write64Slow addr val

theorem FastMem.toMem_write128 (fm : FastMem) (addr : BitVec 64) (val : BitVec 128) :
    (fm.write128 addr val).toMem = fm.toMem.write128 addr val := by
  simp only [FastMem.write128, Mem.write128, FastMem.toMem_write64]

private theorem FastMem.toMem_writeBytesSlow (fm : FastMem) (addr : BitVec 64)
    (bs : List (BitVec 8)) :
    (fm.writeBytesSlow addr bs).toMem = fm.toMem.writeBytes addr bs := by
  induction bs generalizing fm addr with
  | nil => rfl
  | cons b bs ih =>
    simp only [FastMem.writeBytesSlow, Mem.writeBytes]; rw [ih, FastMem.toMem_write8]

private theorem mem_write64_append8_eq_writeBytes (m : Memory) (addr : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    (m.write64 addr (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)).writeBytes (addr + 8#64) rest =
      m.writeBytes addr (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := extractLsb'_append8 b7 b6 b5 b4 b3 b2 b1 b0
  have ha1 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : addr + 3#64 + 1#64 = addr + 4#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : addr + 4#64 + 1#64 = addr + 5#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : addr + 5#64 + 1#64 = addr + 6#64 := by rw [BitVec.add_assoc]; rfl
  have ha6 : addr + 6#64 + 1#64 = addr + 7#64 := by rw [BitVec.add_assoc]; rfl
  have ha7 : addr + 7#64 + 1#64 = addr + 8#64 := by rw [BitVec.add_assoc]; rfl
  simp only [Mem.write64, Mem.writeBytes, e0, e1, e2, e3, e4, e5, e6, e7,
    BitVec.add_zero, ha1, ha2, ha3, ha4, ha5, ha6, ha7]

private theorem FastMem.toMem_writeBytesAligned8Aux (fm : FastMem) (addr : BitVec 64)
    (fuel : Nat) (bs : List (BitVec 8)) :
    (fm.writeBytesAligned8Aux addr fuel bs).toMem = fm.toMem.writeBytes addr bs := by
  induction fuel generalizing fm addr bs with
  | zero => exact fm.toMem_writeBytesSlow addr bs
  | succ fuel ih =>
    unfold FastMem.writeBytesAligned8Aux
    split
    · rfl
    · rename_i b0 b1 b2 b3 b4 b5 b6 b7 rest
      simp only [forceBv64_eq]
      rw [ih, FastMem.toMem_write64, mem_write64_append8_eq_writeBytes]
    · exact fm.toMem_writeBytesSlow addr _

private theorem FastMem.toMem_writeBytesAlignPrefix (fm : FastMem) (addr : BitVec 64)
    (k : Nat) (bs : List (BitVec 8)) :
    (fm.writeBytesAlignPrefix addr k bs).toMem = fm.toMem.writeBytes addr bs := by
  induction k generalizing fm addr bs with
  | zero => exact fm.toMem_writeBytesAligned8Aux addr 4096 bs
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      simp only [FastMem.writeBytesAlignPrefix, forceBv64_eq, Mem.writeBytes]
      rw [ih, FastMem.toMem_write8]

theorem FastMem.toMem_writeBytesFast (fm : FastMem) (addr : BitVec 64)
    (bs : List (BitVec 8)) :
    (fm.writeBytesFast addr bs).toMem = fm.toMem.writeBytes addr bs := by
  unfold FastMem.writeBytesFast
  cases bs with
  | nil => rfl
  | cons b rest =>
    simp only [forceBv64_eq, forceNat_eq]
    split
    · exact fm.toMem_writeBytesAligned8Aux addr 4096 (b :: rest)
    · exact fm.toMem_writeBytesAlignPrefix addr (8 - (addr.toNat &&& 7)) (b :: rest)

private theorem mem_writeBytes_cells {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64) (a : BitVec 64) :
    (m.writeBytes addr bs).cells a =
      if h : (a - addr).toNat < bs.length then
        writeCellSpec (m.cells a) bs[(a - addr).toNat]
      else m.cells a := by
  induction bs generalizing m addr with
  | nil => simp [Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.length_cons] at hlen ⊢
    simp only [Mem.writeBytes]
    rw [ih (by omega)]
    by_cases heq : a = addr
    · subst heq
      have h0 : (a - a).toNat = 0 := by simp
      have hsub : (a - (a + 1#64)).toNat = 2 ^ 64 - 1 := by
        have := a.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hnot : ¬ ((a - (a + 1#64)).toNat < rest.length) := by omega
      simp only [hnot, h0, Nat.zero_lt_succ, ↓reduceDIte, mem_write8_eq, List.getElem_cons_zero]
    · have hne0 : (a - addr).toNat ≠ 0 := fun h0 =>
        heq (BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_sub] at h0; have := a.isLt; have := addr.isLt; omega))
      have hpos : 1 ≤ (a - addr).toNat := by omega
      have hlt64 : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
      have hsub : (a - (addr + 1#64)).toNat = (a - addr).toNat - 1 := by
        have := a.isLt; have := addr.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hne0 hpos hlt64 ⊢
        omega
      rw [hsub, mem_write8_ne heq]
      by_cases hlt : (a - addr).toNat < rest.length + 1
      · have hlt' : (a - addr).toNat - 1 < rest.length := by omega
        simp only [hlt, hlt', ↓reduceDIte]
        have hd : ∃ d', (a - addr).toNat = d' + 1 := ⟨(a - addr).toNat - 1, by omega⟩
        obtain ⟨d', hd'⟩ := hd
        congr 1
        simp only [hd', Nat.succ_sub_one, List.getElem_cons_succ]
      · have hlt' : ¬ ((a - addr).toNat - 1 < rest.length) := by omega
        simp only [hlt, hlt', ↓reduceDIte]

theorem FastMem.toMem_vmaOp_writeBlock (fm : FastMem) (base : BitVec 64) (len : Nat)
    (bs : List (BitVec 8)) (tree : ByteTree) (hmatch : tree.Matches bs ∧ bs.length = len)
    (hlen : len ≤ 2 ^ 64)
    (hnf : ∀ k < len, (fm.toMem.perm (base + BitVec.ofNat 64 k)).frozen = false) :
    (FastMem.vmaOp fm (.writeBlock base len bs tree hmatch) .none).toMem =
      fm.toMem.writeBytes base bs := by
  apply Mem.ext; funext a
  rw [mem_writeBytes_cells (by omega)]
  simp only [FastMem.toMem, FastMem.lookup, DirtyMap.get?_none, applyWriteBlockCell]
  by_cases hin : (a - base).toNat < len
  · have hinBs : (a - base).toNat < bs.length := by omega
    have hfr := hnf (a - base).toNat hin
    have hadd : base + BitVec.ofNat 64 (a - base).toNat = a := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
      have := a.isLt; have := base.isLt; omega
    rw [hadd, ← fm.perm_eq, FastMem.perm] at hfr
    have htg : tree.get? (a - base).toNat = some bs[(a - base).toNat] := by
      rw [hmatch.1.2 _, List.getElem?_eq_getElem hinBs]
    simp only [hin, hinBs, hfr, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte,
      ↓reduceDIte, htg, writeCellSpec]
  · have hinBs : ¬ ((a - base).toNat < bs.length) := by omega
    simp only [hin, hinBs, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      ↓reduceDIte]

/-! ## 6. `VmaLayer` Soundness Against `AsmCore.Memory` -/

private theorem applyMapZeroCell_eq (c : Cell) (base a : BitVec 64) (len : Nat) (perm : Perm)
    (anon : Bool) :
    applyMapZeroCell base len perm anon a c =
      let m : Memory := ⟨fun _ => c⟩
      if (a - base).toNat < len && !(m.perm a).mapped then
        some (some (perm, { lazyFree := false, anon := anon }), 0#8)
      else c := by
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> simp [applyMapZeroCell, Mem.perm]

private theorem applyUnmapCell_eq (c : Cell) (base a : BitVec 64) (len : Nat) :
    applyUnmapCell base len c a =
      let m : Memory := ⟨fun _ => c⟩
      (m.unmapNonFrozen base len).cells a := by
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

private theorem applySetPermCell_eq (c : Cell) (base a : BitVec 64) (len : Nat) (perm : Perm) :
    applySetPermCell base len perm c a =
      let m : Memory := ⟨fun _ => c⟩
      (m.setPermNonFrozen base len perm).cells a := by
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

private theorem applyZeroCell_eq (c : Cell) (base a : BitVec 64) (len : Nat) :
    applyZeroCell base len c a =
      let m : Memory := ⟨fun _ => c⟩
      (m.zeroNonFrozen base len).cells a := by
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

private theorem applyMadvFreeCell_eq (c : Cell) (base a : BitVec 64) (len : Nat) :
    applyMadvFreeCell base len c a =
      let m : Memory := ⟨fun _ => c⟩
      (m.madvFreeNonFrozen base len).cells a := by
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

theorem FastMem.toMem_vmaOp_mapZero (fm : FastMem) (base : BitVec 64) (len : Nat)
    (perm : Perm) (anon : Bool) :
    (FastMem.vmaOp fm (.mapZero base len perm anon) .none).toMem =
      ⟨fun a =>
        if (a - base).toNat < len && !(fm.toMem.perm a).mapped then
          some (some (perm, { lazyFree := false, anon := anon }), 0#8)
        else fm.toMem.cells a⟩ := by
  apply Mem.ext; funext a
  exact applyMapZeroCell_eq (fm.lookup a) base a len perm anon

theorem FastMem.toMem_vmaOp_mapZeroRw (fm : FastMem) (base : BitVec 64) (len : Nat) :
    (FastMem.vmaOp fm (.mapZero base len Perm.rw true) .none).toMem = fm.toMem.mapZero base len := by
  rw [FastMem.toMem_vmaOp_mapZero]; rfl

theorem FastMem.toMem_vmaOp_unmapNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    (FastMem.vmaOp fm (.unmapNonFrozen base len) .none).toMem =
      fm.toMem.unmapNonFrozen base len := by
  apply Mem.ext; funext a
  exact applyUnmapCell_eq (fm.lookup a) base a len

theorem FastMem.toMem_vmaOp_setPermNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat)
    (perm : Perm) :
    (FastMem.vmaOp fm (.setPermNonFrozen base len perm) .none).toMem =
      fm.toMem.setPermNonFrozen base len perm := by
  apply Mem.ext; funext a
  exact applySetPermCell_eq (fm.lookup a) base a len perm

theorem FastMem.toMem_vmaOp_zeroNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    (FastMem.vmaOp fm (.zeroNonFrozen base len) .none).toMem =
      fm.toMem.zeroNonFrozen base len := by
  apply Mem.ext; funext a
  exact applyZeroCell_eq (fm.lookup a) base a len

theorem FastMem.toMem_vmaOp_madvFreeNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    (FastMem.vmaOp fm (.madvFreeNonFrozen base len) .none).toMem =
      fm.toMem.madvFreeNonFrozen base len := by
  apply Mem.ext; funext a
  exact applyMadvFreeCell_eq (fm.lookup a) base a len

theorem FastMem.toMem_vmaOp_remapRw (fm : FastMem) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    (FastMem.vmaOp fm (.remapRw oldBase oldSize newBase newSize) .none).toMem =
      fm.toMem.remapRw oldBase oldSize newBase newSize := by
  apply Mem.ext; funext a
  have hp : cellPerm (fm.lookup a) = fm.toMem.perm a := fm.perm_eq a
  have hlf : ∀ x, cellIsLazyFree (fm.lookup x) = fm.toMem.isLazyFree x := fm.isLazyFree_eq
  have han : ∀ x, cellIsAnon (fm.lookup x) = fm.toMem.isAnon x := fm.isAnon_eq
  have hr8 : ∀ x, cellByte (fm.lookup x) = fm.toMem.read8 x := fm.read8_eq
  simp only [FastMem.toMem, FastMem.lookup, DirtyMap.get?_none, Mem.remapRw] at hp hlf han hr8 ⊢
  rw [hp]
  by_cases hfr : (fm.toMem.perm a).frozen = true
  · simp only [FastMem.toMem] at hfr; simp only [hfr, ↓reduceIte]
  · simp only [FastMem.toMem] at hfr; simp only [hfr]
    by_cases hnew : (a - newBase).toNat < newSize
    · simp only [hnew, ↓reduceIte]
      by_cases hold : (a - newBase).toNat < oldSize
      · simp only [hold, ↓reduceIte, hlf, han, hr8]
      · simp only [hold, ↓reduceIte]
    · simp only [hnew, ↓reduceIte]

/-! ## 7. Warm-`DirtyMap` VMA Push (`pushVmaOp`) & High-Level VMA Methods -/

/-- Erase a page-aligned, non-wrapping range `[base, base + len)` of at most `256` pages (`1 MiB`)
    from `dm`, returning `none` when unaligned, wrapping, or exceeding the threshold (so large
    mappings such as `32 MiB` take `O(1)` time without scanning pages). -/
@[expose] def eraseAlignedRange (dm : DirtyMap Cell) (base : BitVec 64) (len : Nat) :
    Option (DirtyMap Cell) :=
  let b := base.toNat
  if (b &&& 0xfff) == 0 && (len &&& 0xfff) == 0 &&
      decide (b + len ≤ 2 ^ 64) && decide ((len >>> 12) ≤ 256) then
    forceOct1 (dm.erasePages (b >>> 12) (len >>> 12)) some
  else
    none

/-- Retain untouched pages of `dm` across a `VmaLayer` operation when `dm` is non-empty and the
    affected range is small and page-aligned; otherwise return `.none` in `O(1)`. -/
@[expose] def eraseVmaDirty (dm : DirtyMap Cell) (op : VmaLayer) : DirtyMap Cell :=
  if dm.isEmpty then .none
  else
    VmaLayer.casesOn (motive := fun _ => DirtyMap Cell) op
      (fun b l _ _ => (eraseAlignedRange dm b l).getD .none)
      (fun b l => (eraseAlignedRange dm b l).getD .none)
      (fun b l _ => (eraseAlignedRange dm b l).getD .none)
      (fun b l => (eraseAlignedRange dm b l).getD .none)
      (fun b l => (eraseAlignedRange dm b l).getD .none)
      (fun ob ol nb nl =>
        Option.casesOn (motive := fun _ => DirtyMap Cell) (eraseAlignedRange dm ob ol) .none
          fun dm1 => (eraseAlignedRange dm1 nb nl).getD .none)
      (fun b l _ _ _ => (eraseAlignedRange dm b l).getD .none)

/-- Push a `VmaLayer` onto `fm`, preserving hot dirty pages outside small aligned ranges and
    taking `O(1)` time on large or unaligned ranges. -/
@[expose] def FastMem.pushVmaOp (fm : FastMem) (op : VmaLayer) : FastMem :=
  forceOct1 (eraseVmaDirty fm.dirty op) fun dm' => .vmaOp fm op dm'

/-- `O(1)` zero-filled mapping over `[base, base + len)` with protection `perm` and `anon` flag. -/
@[expose] def FastMem.mapZero (fm : FastMem) (base : BitVec 64) (len : Nat)
    (perm : Perm := Perm.rw) (anon : Bool := true) : FastMem :=
  fm.pushVmaOp (.mapZero base len perm anon)

/-- `O(1)` unmap of non-frozen bytes in `[base, base + len)`. -/
@[expose] def FastMem.unmapNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  fm.pushVmaOp (.unmapNonFrozen base len)

/-- `O(1)` protection update on non-frozen mapped bytes in `[base, base + len)`. -/
@[expose] def FastMem.setPermNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat)
    (perm : Perm) : FastMem :=
  fm.pushVmaOp (.setPermNonFrozen base len perm)

/-- `O(1)` synchronous zero-fill (`MADV_DONTNEED`) on non-frozen mapped bytes in `[base, base + len)`. -/
@[expose] def FastMem.zeroNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  fm.pushVmaOp (.zeroNonFrozen base len)

/-- `O(1)` lazy-free marking (`MADV_FREE`) on non-frozen mapped bytes in `[base, base + len)`. -/
@[expose] def FastMem.madvFreeNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  fm.pushVmaOp (.madvFreeNonFrozen base len)

/-- `O(1)` remap (`mremap`) of `[oldBase, oldBase + oldSize)` onto `[newBase, newBase + newSize)`. -/
@[expose] def FastMem.remapRw (fm : FastMem) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) : FastMem :=
  fm.pushVmaOp (.remapRw oldBase oldSize newBase newSize)

/-- `O(1)` block write pushing a `VmaLayer.writeBlock` overlay via `pushVmaOp` (preserving
    untouched hot dirty pages when page-aligned) when `[addr, addr + bs.length)` is non-frozen
    and fits in the 64-bit address space, falling back to `writeBytesFast` otherwise. -/
@[expose] def FastMem.writeBytesTree (fm : FastMem) (addr : BitVec 64)
    (bs : List (BitVec 8)) (tree : ByteTree) (hmatch : tree.Matches bs) : FastMem :=
  forceBv64 addr fun a =>
    forceNatEq bs.length fun len hlen =>
      if decide (len ≤ 2 ^ 64) && fm.exactAllNonFrozen a len then
        fm.pushVmaOp (.writeBlock a len bs tree ⟨hmatch, hlen⟩)
      else
        fm.writeBytesFast a bs

/-- Write a list of contiguous bytes to `fm` starting at `addr`, pushing an `O(1)`
    `VmaLayer.writeBlock` overlay for blocks of at least 4096 bytes and writing smaller blocks
    directly into the warm top `DirtyMap` via 8-byte aligned `writeBytesFast`. -/
@[expose] def FastMem.writeBytes (fm : FastMem) (addr : BitVec 64) (bs : List (BitVec 8)) :
    FastMem :=
  if isLenAtLeast 4096 bs then
    fm.writeBytesTree addr bs (ByteTree.ofBytes bs) (ByteTree.ofBytes_matches bs)
  else
    fm.writeBytesFast addr bs

private theorem eraseAlignedRange_some {dm dm' : DirtyMap Cell} {base : BitVec 64} {len : Nat}
    (h : eraseAlignedRange dm base len = some dm') (a : BitVec 64) :
    ((a - base).toNat < len → dm'.get? a = none) ∧
    (∀ c, dm'.get? a = some c → dm.get? a = some c) := by
  unfold eraseAlignedRange at h
  dsimp only at h
  split at h
  · next hcond =>
    simp only [forceOct1_eq, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hb_mod, hn_mod⟩, hbn⟩, _⟩
    have hb4096 : base.toNat % 4096 = 0 := by
      have h1 := Nat.and_two_pow_sub_one_eq_mod base.toNat 12
      change base.toNat &&& 4095 = _ at h1; omega
    have hn4096 : len % 4096 = 0 := by
      have h1 := Nat.and_two_pow_sub_one_eq_mod len 12
      change len &&& 4095 = _ at h1; omega
    have ha_lt : a.toNat < 2 ^ 64 := a.isLt
    have hb_lt : base.toNat < 2 ^ 64 := base.isLt
    constructor
    · intro hin
      have ha_range : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
        rw [BitVec.toNat_sub] at hin; omega
      have hpg : (base.toNat >>> 12) ≤ (a.toNat >>> 12) ∧
          (a.toNat >>> 12) < (base.toNat >>> 12) + (len >>> 12) := by
        simp only [Nat.shiftRight_eq_div_pow]; omega
      rw [DirtyMap.get?_erasePages]
      simp only [hpg.1, hpg.2, and_self, ↓reduceIte]
    · intro c hc
      rw [DirtyMap.get?_erasePages] at hc
      split at hc
      · cases hc
      · exact hc
  · cases h

private theorem eraseAlignedRange_getD_some {dm : DirtyMap Cell} {base : BitVec 64} {len : Nat}
    {a : BitVec 64} {c : Cell} (hc : ((eraseAlignedRange dm base len).getD .none).get? a = some c) :
    ¬ ((a - base).toNat < len) ∧ dm.get? a = some c := by
  cases h : eraseAlignedRange dm base len with
  | none => rw [h] at hc; cases hc
  | some dm' =>
    rw [h] at hc; dsimp only [Option.getD] at hc
    have ⟨hin, hget⟩ := eraseAlignedRange_some h a
    exact ⟨(fun hlt => by rw [hin hlt] at hc; cases hc), hget c hc⟩

theorem FastMem.lookup_pushVmaOp (fm : FastMem) (op : VmaLayer) (a : BitVec 64) :
    (fm.pushVmaOp op).lookup a = (FastMem.vmaOp fm op .none).lookup a := by
  unfold FastMem.pushVmaOp
  simp only [forceOct1_eq, FastMem.lookup, DirtyMap.get?_none]
  cases hd : (eraseVmaDirty fm.dirty op).get? a with
  | none => rfl
  | some c =>
    dsimp only [id]
    unfold eraseVmaDirty at hd
    cases hemp : fm.dirty.isEmpty with
    | true => simp only [hemp, ↓reduceIte, DirtyMap.get?_none] at hd; cases hd
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hd
      cases op with
      | mapZero b l perm anon =>
        obtain ⟨hout, hdm⟩ := eraseAlignedRange_getD_some hd
        have hfm := (fm.lookup_of_dirty_eq hdm).symm
        cases hlk : fm.lookup a with
        | none => simp only [applyMapZeroCell, hout, ↓reduceIte]; exact hfm.trans hlk
        | some cell =>
          rcases cell with ⟨_ | ⟨p, v⟩, by0⟩ <;>
            simp only [applyMapZeroCell, hout, ↓reduceIte] <;> exact hfm.trans hlk
      | unmapNonFrozen b l =>
        obtain ⟨hout, hdm⟩ := eraseAlignedRange_getD_some hd
        simp only [applyUnmapCell, hout, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact (fm.lookup_of_dirty_eq hdm).symm
      | setPermNonFrozen b l perm =>
        obtain ⟨hout, hdm⟩ := eraseAlignedRange_getD_some hd
        simp only [applySetPermCell, hout, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact (fm.lookup_of_dirty_eq hdm).symm
      | zeroNonFrozen b l =>
        obtain ⟨hout, hdm⟩ := eraseAlignedRange_getD_some hd
        simp only [applyZeroCell, hout, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact (fm.lookup_of_dirty_eq hdm).symm
      | madvFreeNonFrozen b l =>
        obtain ⟨hout, hdm⟩ := eraseAlignedRange_getD_some hd
        simp only [applyMadvFreeCell, hout, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact (fm.lookup_of_dirty_eq hdm).symm
      | remapRw ob ol nb nl =>
        dsimp only at hd
        cases h1 : eraseAlignedRange fm.dirty ob ol with
        | none => rw [h1] at hd; cases hd
        | some dm1 =>
          rw [h1] at hd
          obtain ⟨houtNew, hdm1⟩ := eraseAlignedRange_getD_some hd
          have ⟨hinOld, hgetOld⟩ := eraseAlignedRange_some h1 a
          have houtOld : ¬ ((a - ob).toNat < ol) := fun hlt => by
            rw [hinOld hlt] at hdm1; cases hdm1
          have hdm := hgetOld c hdm1
          have hfm := (fm.lookup_of_dirty_eq hdm).symm
          simp only [houtNew, houtOld, ↓reduceIte]
          split <;> exact hfm
      | writeBlock b l bs tree hmatch =>
        obtain ⟨hout, hdm⟩ := eraseAlignedRange_getD_some hd
        simp only [applyWriteBlockCell, hout, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact (fm.lookup_of_dirty_eq hdm).symm

theorem FastMem.toMem_pushVmaOp (fm : FastMem) (op : VmaLayer) :
    (fm.pushVmaOp op).toMem = (FastMem.vmaOp fm op .none).toMem := by
  apply Mem.ext; funext a; exact fm.lookup_pushVmaOp op a

theorem FastMem.toMem_mapZero (fm : FastMem) (base : BitVec 64) (len : Nat)
    (perm : Perm) (anon : Bool) :
    (fm.mapZero base len perm anon).toMem =
      ⟨fun a =>
        if (a - base).toNat < len && !(fm.toMem.perm a).mapped then
          some (some (perm, { lazyFree := false, anon := anon }), 0#8)
        else fm.toMem.cells a⟩ := by
  rw [FastMem.mapZero, FastMem.toMem_pushVmaOp, FastMem.toMem_vmaOp_mapZero]

theorem FastMem.toMem_mapZeroRw (fm : FastMem) (base : BitVec 64) (len : Nat) :
    (fm.mapZero base len Perm.rw true).toMem = fm.toMem.mapZero base len := by
  rw [FastMem.mapZero, FastMem.toMem_pushVmaOp, FastMem.toMem_vmaOp_mapZeroRw]

theorem FastMem.toMem_mapZero_protNone {fm : FastMem} {base : BitVec 64} {len : Nat}
    (hunmap : ∀ a, (a - base).toNat < len → (fm.toMem.perm a).mapped = false) :
    (fm.mapZero base len Perm.protNone true).toMem =
      (fm.toMem.mapZero base len).setPermNonFrozen base len Perm.protNone := by
  rw [FastMem.toMem_mapZero fm base len Perm.protNone true]
  apply Mem.ext; funext a
  by_cases hin : (a - base).toNat < len
  · have hu := hunmap a hin
    have hm : (fm.toMem.mapZero base len).cells a =
        some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
      simp only [Mem.mapZero, hin, hu, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
    simp only [hin, hu, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
    simp only [Mem.setPermNonFrozen, Mem.perm, Mem.isLazyFree, Mem.isAnon, Mem.read8, hm,
      hin, decide_true]
    rfl
  · simp only [Mem.setPermNonFrozen, Mem.mapZero, hin, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]

theorem FastMem.toMem_unmapNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    (fm.unmapNonFrozen base len).toMem = fm.toMem.unmapNonFrozen base len := by
  rw [FastMem.unmapNonFrozen, FastMem.toMem_pushVmaOp, FastMem.toMem_vmaOp_unmapNonFrozen]

theorem FastMem.toMem_setPermNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat)
    (perm : Perm) :
    (fm.setPermNonFrozen base len perm).toMem = fm.toMem.setPermNonFrozen base len perm := by
  rw [FastMem.setPermNonFrozen, FastMem.toMem_pushVmaOp, FastMem.toMem_vmaOp_setPermNonFrozen]

theorem FastMem.toMem_zeroNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    (fm.zeroNonFrozen base len).toMem = fm.toMem.zeroNonFrozen base len := by
  rw [FastMem.zeroNonFrozen, FastMem.toMem_pushVmaOp, FastMem.toMem_vmaOp_zeroNonFrozen]

theorem FastMem.toMem_madvFreeNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    (fm.madvFreeNonFrozen base len).toMem = fm.toMem.madvFreeNonFrozen base len := by
  rw [FastMem.madvFreeNonFrozen, FastMem.toMem_pushVmaOp, FastMem.toMem_vmaOp_madvFreeNonFrozen]

theorem FastMem.toMem_remapRw (fm : FastMem) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    (fm.remapRw oldBase oldSize newBase newSize).toMem =
      fm.toMem.remapRw oldBase oldSize newBase newSize := by
  rw [FastMem.remapRw, FastMem.toMem_pushVmaOp, FastMem.toMem_vmaOp_remapRw]

theorem FastMem.toMem_writeBytesTree (fm : FastMem) (addr : BitVec 64)
    (bs : List (BitVec 8)) (tree : ByteTree) (hmatch : tree.Matches bs) :
    (fm.writeBytesTree addr bs tree hmatch).toMem = fm.toMem.writeBytes addr bs := by
  unfold FastMem.writeBytesTree
  simp only [forceBv64_eq, forceNatEq_eq]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [FastMem.toMem_pushVmaOp]
    exact fm.toMem_vmaOp_writeBlock addr bs.length bs tree ⟨hmatch, rfl⟩ hc.1
      (fun k hk => fm.exactAllNonFrozen_sound hc.2 hk)
  · exact fm.toMem_writeBytesFast addr bs

theorem FastMem.toMem_writeBytes (fm : FastMem) (addr : BitVec 64) (bs : List (BitVec 8)) :
    (fm.writeBytes addr bs).toMem = fm.toMem.writeBytes addr bs := by
  unfold FastMem.writeBytes
  split
  · exact fm.toMem_writeBytesTree addr bs (ByteTree.ofBytes bs) (ByteTree.ofBytes_matches bs)
  · exact fm.toMem_writeBytesFast addr bs

/-! ## 8. Exact Permission Predicates & Checked Reads / Writes (`read*?`, `write*?`, `read32Exec?`) -/

/-- Exact byte-by-byte permission predicate matching `AsmCore.Mem.allPerm`. -/
@[expose] def FastMem.allPerm (fm : FastMem) (p : Option Perm → Bool) (addr : BitVec 64) :
    Nat → Bool
  | 0 => true
  | n + 1 => p (fm.perm addr) && fm.allPerm p (addr + 1#64) n

/-- Exact byte-by-byte metadata readability predicate matching `AsmCore.Mem.allMetaReadable`. -/
@[expose] def FastMem.allMetaReadable (fm : FastMem) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => fm.metaReadable addr && fm.allMetaReadable (addr + 1#64) n

/-- Exact readability check matching `AsmCore.Mem.canRead` (`r = true` and `metaReadable = true`). -/
@[expose] def FastMem.canRead (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.allPerm (·.r) addr n && fm.allMetaReadable addr n

/-- Exact writability check matching `AsmCore.Mem.canWrite` (`w = true` and `x = false`). -/
@[expose] def FastMem.canWrite (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.allPerm (fun p => p.w && !p.x) addr n

/-- Exact executability check matching `AsmCore.Mem.canExec` (`x = true`). -/
@[expose] def FastMem.canExec (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.allPerm (·.x) addr n

/-- Exact frozen-executability check (`x = true` and `w = false`, implying `canExec` and `Frozen`). -/
@[expose] def FastMem.canExecFrozen (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.allPerm (fun p => p.x && !p.w) addr n

theorem FastMem.allPerm_eq (fm : FastMem) (p : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    fm.allPerm p addr n = fm.toMem.allPerm p addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp only [FastMem.allPerm, Mem.allPerm, fm.perm_eq, ih]

theorem FastMem.allMetaReadable_eq (fm : FastMem) (addr : BitVec 64) (n : Nat) :
    fm.allMetaReadable addr n = fm.toMem.allMetaReadable addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp only [FastMem.allMetaReadable, Mem.allMetaReadable, fm.metaReadable_eq, ih]

theorem FastMem.canRead_eq (fm : FastMem) (addr : BitVec 64) (n : Nat) :
    fm.canRead addr n = fm.toMem.canRead addr n := by
  simp only [FastMem.canRead, Mem.canRead, fm.allPerm_eq, fm.allMetaReadable_eq]

theorem FastMem.canWrite_eq (fm : FastMem) (addr : BitVec 64) (n : Nat) :
    fm.canWrite addr n = fm.toMem.canWrite addr n :=
  fm.allPerm_eq (fun p => p.w && !p.x) addr n

theorem FastMem.canExec_eq (fm : FastMem) (addr : BitVec 64) (n : Nat) :
    fm.canExec addr n = fm.toMem.canExec addr n :=
  fm.allPerm_eq (·.x) addr n

theorem FastMem.canExecFrozen_eq (fm : FastMem) (addr : BitVec 64) (n : Nat) :
    fm.canExecFrozen addr n = fm.toMem.allPerm (fun p => p.x && !p.w) addr n :=
  fm.allPerm_eq (fun p => p.x && !p.w) addr n

/-- Single-cell readable-byte extraction (`some b` iff `p.r && !v.lazyFree`). -/
@[expose, inline] def cellRead8? : Cell → Option (BitVec 8)
  | some (some (p, v), b) => if p.r && !v.lazyFree then some b else none
  | _ => none

/-- Checked 8-bit read (single `cellAt` lookup). -/
@[expose] def FastMem.read8? (fm : FastMem) (a : BitVec 64) : Option (BitVec 8) :=
  cellRead8? (fm.lookup a)

/-- Checked 16-bit little-endian read. -/
@[expose] def FastMem.read16? (fm : FastMem) (a : BitVec 64) : Option (BitVec 16) :=
  if fm.canRead a 2 then some (fm.read16 a) else none

/-- Checked 32-bit little-endian read. -/
@[expose] def FastMem.read32? (fm : FastMem) (a : BitVec 64) : Option (BitVec 32) :=
  if fm.canRead a 4 then some (fm.read32 a) else none

/-- Checked 64-bit little-endian read. -/
@[expose] def FastMem.read64? (fm : FastMem) (a : BitVec 64) : Option (BitVec 64) :=
  if fm.canRead a 8 then some (fm.read64 a) else none

/-- Checked 128-bit little-endian read. -/
@[expose] def FastMem.read128? (fm : FastMem) (a : BitVec 64) : Option (BitVec 128) :=
  if fm.canRead a 16 then some (fm.read128 a) else none

/-- Checked contiguous byte-range read. -/
@[expose] def FastMem.readBytes? (fm : FastMem) (a : BitVec 64) (n : Nat) : Option (List (BitVec 8)) :=
  if fm.canRead a n then some (fm.readBytes a n) else none

/-- Checked frozen-executable 32-bit instruction-word fetch (ensuring all 4 bytes are executable
    and frozen for decode caching). -/
@[expose] def FastMem.read32Exec? (fm : FastMem) (a : BitVec 64) : Option (BitVec 32) :=
  if fm.canExecFrozen a 4 then some (fm.read32 a) else none

/-- Single-cell classifier for `FastMem.readCStringAux` (`inl` on fault/trap, `inr` on byte). -/
@[expose, inline] def cellCStringByte : Cell → Sum (FsResolve String) (BitVec 8)
  | some (some (p, v), b) =>
    if !p.r then .inl (.errno 14#64)
    else if v.lazyFree then .inl (.trap "openat path in lazy-free memory")
    else .inr b
  | _ => .inl (.errno 14#64)

/-- Fast NUL-terminated string reader matching `AsmCore.readCStringAux` with one cell lookup per byte. -/
@[expose] def FastMem.readCStringAux (fm : FastMem) (ptr : BitVec 64) :
    Nat → List Char → FsResolve String
  | 0, _ => .errno ENAMETOOLONG
  | fuel + 1, acc =>
    Sum.casesOn (motive := fun _ => FsResolve String) (cellCStringByte (fm.lookup ptr))
      id fun b =>
        if b == 0#8 then .ok (String.ofList acc.reverse)
        else fm.readCStringAux (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc)

/-- Fast NUL-terminated string reader matching `AsmCore.readCString`. -/
@[expose] def FastMem.readCString (fm : FastMem) (ptr : BitVec 64) : FsResolve String :=
  fm.readCStringAux ptr PATH_MAX []

/-- Project `FsResolve α` to `Option α`. -/
@[expose, inline] def fsResolveToOption {α : Type} : FsResolve α → Option α
  | .ok v => some v
  | .errno _ => none
  | .trap _ => none

/-- Checked NUL-terminated string reader returning `some s` iff `readCStringAux` succeeds within
    `maxLen` bytes (default `PATH_MAX`). -/
@[expose] def FastMem.readCString? (fm : FastMem) (ptr : BitVec 64)
    (maxLen : Nat := PATH_MAX) : Option String :=
  fsResolveToOption (fm.readCStringAux ptr maxLen [])

/-- Single-lookup checked cell-write CPS combinator. -/
@[expose, inline] def writeCellCheckedK {α : Type} (c : Cell) (b : BitVec 8)
    (onFail : α) (k : Cell → α) : α :=
  Option.casesOn (motive := fun _ => α) c onFail fun pb =>
    Option.casesOn (motive := fun _ => α) pb.1 onFail fun pv =>
      if pv.1.w && !pv.1.x then
        forceCell (some (some (pv.1, VmMeta.onWrite pv.2), b)) k
      else onFail

/-- Checked 8-bit store (single `cellAt` lookup). -/
@[expose] def FastMem.write8? (fm : FastMem) (addr : BitVec 64) (val : BitVec 8) : Option FastMem :=
  writeCellCheckedK (fm.lookup addr) val none fun c' => some (fm.setDirty addr c')

/-- Checked 16-bit little-endian store. -/
@[expose] def FastMem.write16? (fm : FastMem) (addr : BitVec 64) (val : BitVec 16) :
    Option FastMem :=
  if fm.canWrite addr 2 then some (fm.write16 addr val) else none

/-- Checked 32-bit little-endian store. -/
@[expose] def FastMem.write32? (fm : FastMem) (addr : BitVec 64) (val : BitVec 32) :
    Option FastMem :=
  if fm.canWrite addr 4 then some (fm.write32 addr val) else none

/-- Checked 64-bit little-endian store. -/
@[expose] def FastMem.write64? (fm : FastMem) (addr : BitVec 64) (val : BitVec 64) :
    Option FastMem :=
  if fm.canWrite addr 8 then some (fm.write64 addr val) else none

/-- Checked 128-bit little-endian store. -/
@[expose] def FastMem.write128? (fm : FastMem) (addr : BitVec 64) (val : BitVec 128) :
    Option FastMem :=
  if fm.canWrite addr 16 then some (fm.write128 addr val) else none

/-- Checked contiguous byte-range store. -/
@[expose] def FastMem.writeBytes? (fm : FastMem) (addr : BitVec 64) (bs : List (BitVec 8)) :
    Option FastMem :=
  if fm.canWrite addr bs.length then some (fm.writeBytes addr bs) else none

theorem FastMem.read8?_eq (fm : FastMem) (a : BitVec 64) :
    fm.read8? a = if fm.toMem.canRead a 1 then some (fm.toMem.read8 a) else none := by
  simp only [FastMem.read8?, Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_true,
    FastMem.toMem, Mem.perm, Mem.metaReadable, Mem.read8]
  rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩
  · rfl
  · rfl
  · simp only [cellRead8?, Option.r, VmMeta.readable]

theorem FastMem.read16?_eq (fm : FastMem) (a : BitVec 64) :
    fm.read16? a = if fm.toMem.canRead a 2 then some (fm.toMem.read16 a) else none := by
  simp only [FastMem.read16?, fm.canRead_eq, fm.read16_eq]

theorem FastMem.read32?_eq (fm : FastMem) (a : BitVec 64) :
    fm.read32? a = if fm.toMem.canRead a 4 then some (fm.toMem.read32 a) else none := by
  simp only [FastMem.read32?, fm.canRead_eq, fm.read32_eq]

theorem FastMem.read64?_eq (fm : FastMem) (a : BitVec 64) :
    fm.read64? a = if fm.toMem.canRead a 8 then some (fm.toMem.read64 a) else none := by
  simp only [FastMem.read64?, fm.canRead_eq, fm.read64_eq]

theorem FastMem.read128?_eq (fm : FastMem) (a : BitVec 64) :
    fm.read128? a = if fm.toMem.canRead a 16 then some (fm.toMem.read128 a) else none := by
  simp only [FastMem.read128?, fm.canRead_eq, fm.read128_eq]

theorem FastMem.readBytes?_eq (fm : FastMem) (a : BitVec 64) (n : Nat) :
    fm.readBytes? a n = if fm.toMem.canRead a n then some (fm.toMem.readBytes a n) else none := by
  simp only [FastMem.readBytes?, fm.canRead_eq, fm.readBytes_eq]

private theorem readCString_step_eq (c : Cell) (acc : List Char)
    (k1 k2 : BitVec 8 → FsResolve String) (hk : ∀ b, k1 b = k2 b) :
    Sum.casesOn (motive := fun _ => FsResolve String) (cellCStringByte c) id
      (fun b => if b == 0#8 then .ok (String.ofList acc.reverse) else k1 b) =
      let m : Memory := ⟨fun _ => c⟩
      if !(m.perm 0#64).r then .errno 14#64
      else if !m.canRead 0#64 1 then .trap "openat path in lazy-free memory"
      else
        let b := m.read8 0#64
        if b == 0#8 then .ok (String.ofList acc.reverse) else k2 b := by
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩
  · rfl
  · rfl
  · cases hp : p.r <;> cases hlf : v.lazyFree
    · simp [cellCStringByte, hp, Mem.perm]
    · simp [cellCStringByte, hp, Mem.perm]
    · simp only [cellCStringByte, hp, hlf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Mem.perm, Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Mem.metaReadable, Mem.read8,
        Option.r, VmMeta.readable, Bool.not_false, Bool.and_self, id]
      rw [hk b]
      by_cases hb : (b == 0#8) = true
      · simp only [hb, ↓reduceIte]
      · simp only [hb]
    · simp [cellCStringByte, hp, hlf, Mem.perm, Mem.canRead, Mem.allPerm, Mem.allMetaReadable,
        Mem.metaReadable, VmMeta.readable]

theorem FastMem.readCStringAux_eq (fm : FastMem) (ptr : BitVec 64) (fuel : Nat) (acc : List Char) :
    fm.readCStringAux ptr fuel acc = AsmCore.readCStringAux fm.toMem ptr fuel acc := by
  induction fuel generalizing ptr acc with
  | zero => rfl
  | succ fuel ih =>
    exact readCString_step_eq (fm.lookup ptr) acc
      (fun b => fm.readCStringAux (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc))
      (fun b => AsmCore.readCStringAux fm.toMem (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc))
      (fun b => ih (ptr + 1#64) (Char.ofNat b.toNat :: acc))

theorem FastMem.readCString_eq (fm : FastMem) (ptr : BitVec 64) :
    fm.readCString ptr = AsmCore.readCString fm.toMem ptr :=
  fm.readCStringAux_eq ptr PATH_MAX []

theorem FastMem.readCString?_eq (fm : FastMem) (ptr : BitVec 64) (maxLen : Nat := PATH_MAX) :
    fm.readCString? ptr maxLen = fsResolveToOption (AsmCore.readCStringAux fm.toMem ptr maxLen []) := by
  simp only [FastMem.readCString?, fm.readCStringAux_eq]

theorem FastMem.write8?_eq (fm : FastMem) (addr : BitVec 64) (val : BitVec 8) :
    fm.write8? addr val = if fm.toMem.canWrite addr 1 then some (fm.write8 addr val) else none := by
  simp only [FastMem.write8?, FastMem.write8, writeCellK, Mem.canWrite, Mem.allPerm, Bool.and_true,
    FastMem.toMem, Mem.perm]
  rcases fm.lookup addr with _ | ⟨_ | ⟨p, v⟩, b⟩
  · rfl
  · rfl
  · simp only [writeCellCheckedK, cellWriteMeta, Option.w, Option.x, forceCell_eq]

theorem FastMem.write16?_eq (fm : FastMem) (addr : BitVec 64) (val : BitVec 16) :
    fm.write16? addr val = if fm.toMem.canWrite addr 2 then some (fm.write16 addr val) else none := by
  simp only [FastMem.write16?, fm.canWrite_eq]

theorem FastMem.write32?_eq (fm : FastMem) (addr : BitVec 64) (val : BitVec 32) :
    fm.write32? addr val = if fm.toMem.canWrite addr 4 then some (fm.write32 addr val) else none := by
  simp only [FastMem.write32?, fm.canWrite_eq]

theorem FastMem.write64?_eq (fm : FastMem) (addr : BitVec 64) (val : BitVec 64) :
    fm.write64? addr val = if fm.toMem.canWrite addr 8 then some (fm.write64 addr val) else none := by
  simp only [FastMem.write64?, fm.canWrite_eq]

theorem FastMem.write128?_eq (fm : FastMem) (addr : BitVec 64) (val : BitVec 128) :
    fm.write128? addr val =
      if fm.toMem.canWrite addr 16 then some (fm.write128 addr val) else none := by
  simp only [FastMem.write128?, fm.canWrite_eq]

theorem FastMem.writeBytes?_eq (fm : FastMem) (addr : BitVec 64) (bs : List (BitVec 8)) :
    fm.writeBytes? addr bs =
      if fm.toMem.canWrite addr bs.length then some (fm.writeBytes addr bs) else none := by
  simp only [FastMem.writeBytes?, fm.canWrite_eq]

/-! ## 9. `O(#VMA boundaries)` Interval Evaluators (`PermSound`, `fastAllMeta`, `fastCountMeta`) -/

/-- Pure `(Perm × anon)` projection of a list of `FastRegion`s (independent of byte contents). -/
@[expose] def FastRegion.vmaLookup : List FastRegion → BitVec 64 → Option (Perm × Bool)
  | [], _ => none
  | r :: rest, a =>
    let i := (a - r.start).toNat
    if i < r.len then some (r.perm, !(i < r.nonAnonLen))
    else FastRegion.vmaLookup rest a

@[expose, inline] def applyMapZeroMeta (b : BitVec 64) (len : Nat) (perm : Perm) (anon : Bool)
    (a : BitVec 64) : Option (Perm × Bool) → Option (Perm × Bool)
  | some pv => some pv
  | none => if (a - b).toNat < len then some (perm, anon) else none

@[expose, inline] def applyUnmapMeta (b : BitVec 64) (len : Nat) (base : Option (Perm × Bool))
    (a : BitVec 64) : Option (Perm × Bool) :=
  let p := base.map Prod.fst
  if (a - b).toNat < len && !p.frozen then none else base

@[expose, inline] def applySetPermMeta (b : BitVec 64) (len : Nat) (perm : Perm)
    (base : Option (Perm × Bool)) (a : BitVec 64) : Option (Perm × Bool) :=
  let p := base.map Prod.fst
  if (a - b).toNat < len && p.mapped && !p.frozen then
    some (perm, (base.map Prod.snd).getD false)
  else base

/-- Permission and `anon`-flag projection of `fm` computed purely from regions, stack, and VMA layers
    (ignoring `DirtyMap` byte stores). -/
@[expose] def FastMem.vmaAt : FastMem → BitVec 64 → Option (Perm × Bool)
  | .init baseRegs stackBase stackLen _, a =>
    Option.casesOn (motive := fun _ => Option (Perm × Bool)) (FastRegion.vmaLookup baseRegs a)
      (if (a - stackBase).toNat < stackLen then some (Perm.rw, true) else none)
      some
  | .vmaOp prev op _, a =>
    VmaLayer.casesOn (motive := fun _ => Option (Perm × Bool)) op
      (fun b l perm anon => applyMapZeroMeta b l perm anon a (prev.vmaAt a))
      (fun b l => applyUnmapMeta b l (prev.vmaAt a) a)
      (fun b l perm => applySetPermMeta b l perm (prev.vmaAt a) a)
      (fun _ _ => prev.vmaAt a)
      (fun _ _ => prev.vmaAt a)
      (fun ob ol nb nl =>
        let cur := prev.vmaAt a
        if (cur.map Prod.fst).frozen then cur
        else if (a - nb).toNat < nl then
          let off := (a - nb).toNat
          if off < ol then
            some (Perm.rw, (prev.vmaAt (ob + BitVec.ofNat 64 off)).elim false Prod.snd)
          else
            some (Perm.rw, true)
        else if (a - ob).toNat < ol then none
        else cur)
      (fun _ _ _ _ _ => prev.vmaAt a)

/-- Invariant asserting that `DirtyMap` entries agree with `fm.vmaAt` on architectural permissions
    and `anon` metadata at every address. -/
@[expose] def FastMem.PermSound (fm : FastMem) : Prop :=
  ∀ a, cellPermAnon (fm.lookup a) = fm.vmaAt a

theorem FastMem.permSound_init_empty (baseRegs : List FastRegion) (stackBase : BitVec 64)
    (stackLen : Nat) :
    (FastMem.init baseRegs stackBase stackLen .none).PermSound := by
  intro a
  simp only [FastMem.lookup, DirtyMap.get?_none, FastMem.vmaAt]
  induction baseRegs with
  | nil =>
    simp only [FastRegion.lookup, FastRegion.vmaLookup, fallbackStack]
    split <;> rfl
  | cons r rest ih =>
    simp only [FastRegion.lookup, FastRegion.vmaLookup]
    by_cases hi : (a - r.start).toNat < r.len
    · simp only [hi, ↓reduceIte, fallbackStack, FastRegion.vmetaAt, cellPermAnon]
    · simp only [hi, ↓reduceIte]
      exact ih

theorem FastMem.permSound_empty : FastMem.empty.PermSound :=
  FastMem.permSound_init_empty [] 0#64 0

theorem FastMem.permSound_withBaseDirty_none (fm : FastMem) :
    (fm.withBaseDirty .none).PermSound := by
  rw [FastMem.withBaseDirty_eq_init]
  exact FastMem.permSound_init_empty _ _ _

private theorem FastMem.vmaAt_setDirty (fm : FastMem) (addr a : BitVec 64) (c : Cell) :
    (fm.setDirty addr c).vmaAt a = fm.vmaAt a := by
  cases fm <;> simp [FastMem.setDirty, forceOct1_eq, FastMem.vmaAt]

private theorem FastMem.vmaAt_setDirtyLeaf8 (fm : FastMem) (addr a : BitVec 64)
    (leaf : Oct1 (Option Cell)) :
    (fm.setDirtyLeaf8 addr leaf).vmaAt a = fm.vmaAt a := by
  cases fm <;> simp [FastMem.setDirtyLeaf8, forceOct1_eq, FastMem.vmaAt]

private theorem FastMem.vmaAt_write8 (fm : FastMem) (addr : BitVec 64) (val : BitVec 8)
    (a : BitVec 64) :
    (fm.write8 addr val).vmaAt a = fm.vmaAt a := by
  simp only [FastMem.write8, writeCellK, forceCell_eq, FastMem.vmaAt_setDirty]

private theorem FastMem.vmaAt_writeLeaf8K (fm : FastMem) (addr : BitVec 64) (val : BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 : Cell) (a : BitVec 64) :
    (writeLeaf8K fm addr val c0 c1 c2 c3 c4 c5 c6 c7).vmaAt a = fm.vmaAt a := by
  simp only [writeLeaf8K, writeCellK_eq, FastMem.vmaAt_setDirtyLeaf8]

private theorem FastMem.vmaAt_write64 (fm : FastMem) (addr : BitVec 64) (v : BitVec 64)
    (a : BitVec 64) :
    (fm.write64 addr v).vmaAt a = fm.vmaAt a := by
  unfold FastMem.write64
  split
  · cases fm.dirty.getLeaf8? addr with
    | none => exact fm.vmaAt_writeLeaf8K addr v _ _ _ _ _ _ _ _ a
    | some leaf =>
      cases leaf with
      | none => simp only [writeLeaf8Branch, FastMem.write64Slow, FastMem.vmaAt_write8]
      | branch _ _ _ _ _ _ _ _ =>
        exact fm.vmaAt_writeLeaf8K addr v _ _ _ _ _ _ _ _ a
  · simp only [FastMem.write64Slow, FastMem.vmaAt_write8]

private theorem cellPermAnon_write8 (m : Memory) (addr a : BitVec 64) (val : BitVec 8) :
    cellPermAnon ((m.write8 addr val).cells a) = cellPermAnon (m.cells a) := by
  simp only [Mem.write8]
  by_cases h : a = addr
  · simp only [h, ↓reduceIte]
    rcases m.cells addr with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl
  · simp only [h, ↓reduceIte]

private theorem cellPermAnon_write64 (m : Memory) (addr a : BitVec 64) (v : BitVec 64) :
    cellPermAnon ((m.write64 addr v).cells a) = cellPermAnon (m.cells a) := by
  simp only [Mem.write64, cellPermAnon_write8]

theorem FastMem.permSound_write8 {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (val : BitVec 8) :
    (fm.write8 addr val).PermSound := by
  intro a
  have h1 : (fm.write8 addr val).lookup a = (fm.toMem.write8 addr val).cells a := by
    change (fm.write8 addr val).toMem.cells a = _; rw [FastMem.toMem_write8]
  rw [h1, fm.vmaAt_write8 addr val a, ← hs a]
  exact cellPermAnon_write8 fm.toMem addr a val

theorem FastMem.permSound_write16 {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (v : BitVec 16) :
    (fm.write16 addr v).PermSound :=
  permSound_write8 (permSound_write8 hs _ _) _ _

theorem FastMem.permSound_write32 {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (v : BitVec 32) :
    (fm.write32 addr v).PermSound :=
  permSound_write8 (permSound_write8 (permSound_write8 (permSound_write8 hs _ _) _ _) _ _) _ _

theorem FastMem.permSound_write64 {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (v : BitVec 64) :
    (fm.write64 addr v).PermSound := by
  intro a
  have h1 : (fm.write64 addr v).lookup a = (fm.toMem.write64 addr v).cells a := by
    change (fm.write64 addr v).toMem.cells a = _; rw [FastMem.toMem_write64]
  rw [h1, cellPermAnon_write64, FastMem.vmaAt_write64]
  exact hs a

theorem FastMem.permSound_write128 {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (v : BitVec 128) :
    (fm.write128 addr v).PermSound :=
  permSound_write64 (permSound_write64 hs _ _) _ _

private theorem FastMem.permSound_writeBytesSlow {fm : FastMem} (hs : fm.PermSound)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    (fm.writeBytesSlow addr bs).PermSound := by
  induction bs generalizing fm addr with
  | nil => exact hs
  | cons b bs ih => exact ih (permSound_write8 hs addr b) (addr + 1#64)

private theorem FastMem.permSound_writeBytesAligned8Aux {fm : FastMem} (hs : fm.PermSound)
    (addr : BitVec 64) (fuel : Nat) (bs : List (BitVec 8)) :
    (fm.writeBytesAligned8Aux addr fuel bs).PermSound := by
  induction fuel generalizing fm addr bs with
  | zero => exact permSound_writeBytesSlow hs addr bs
  | succ fuel ih =>
    unfold FastMem.writeBytesAligned8Aux
    split
    · exact hs
    · simp only [forceBv64_eq]
      exact ih (permSound_write64 hs _ _) _ _
    · exact permSound_writeBytesSlow hs addr _

private theorem FastMem.permSound_writeBytesAlignPrefix {fm : FastMem} (hs : fm.PermSound)
    (addr : BitVec 64) (k : Nat) (bs : List (BitVec 8)) :
    (fm.writeBytesAlignPrefix addr k bs).PermSound := by
  induction k generalizing fm addr bs with
  | zero => exact permSound_writeBytesAligned8Aux hs addr 4096 bs
  | succ k ih =>
    cases bs with
    | nil => exact hs
    | cons b rest =>
      simp only [FastMem.writeBytesAlignPrefix, forceBv64_eq]
      exact ih (permSound_write8 hs addr b) _ rest

theorem FastMem.permSound_writeBytesFast {fm : FastMem} (hs : fm.PermSound)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    (fm.writeBytesFast addr bs).PermSound := by
  unfold FastMem.writeBytesFast
  cases bs with
  | nil => exact hs
  | cons b rest =>
    simp only [forceBv64_eq, forceNat_eq]
    split
    · exact permSound_writeBytesAligned8Aux hs addr 4096 (b :: rest)
    · exact permSound_writeBytesAlignPrefix hs addr (8 - (addr.toNat &&& 7)) (b :: rest)

private theorem cellPerm_eq_map_cellPermAnon (c : Cell) :
    cellPerm c = (cellPermAnon c).map Prod.fst := by
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

private theorem cellIsAnon_eq_elim_cellPermAnon (c : Cell) :
    cellIsAnon c = (cellPermAnon c).elim false Prod.snd := by
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

theorem FastMem.permSound_vmaOp {fm : FastMem} (hs : fm.PermSound) (op : VmaLayer) :
    (FastMem.vmaOp fm op .none).PermSound := by
  intro a
  simp only [FastMem.lookup, DirtyMap.get?_none, FastMem.vmaAt]
  cases op with
  | mapZero base len perm anon =>
    dsimp only
    rw [← hs a]
    rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
      dsimp only [applyMapZeroCell, applyMapZeroMeta, cellPermAnon] <;>
      by_cases h1 : (a - base).toNat < len <;>
      simp only [h1, ↓reduceIte]
  | unmapNonFrozen base len =>
    dsimp only
    rw [← hs a]
    rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩
    · dsimp only [applyUnmapCell, applyUnmapMeta, cellPerm, cellPermAnon, Option.frozen]
      by_cases h1 : (a - base).toNat < len <;>
        simp only [h1, decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and,
          Bool.not_false, Bool.false_eq_true, Option.map_none]
    · dsimp only [applyUnmapCell, applyUnmapMeta, cellPerm, cellPermAnon, Option.frozen]
      by_cases h1 : (a - base).toNat < len <;>
        simp only [h1, decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and,
          Bool.not_false, Bool.false_eq_true, Option.map_none]
    · dsimp only [applyUnmapCell, applyUnmapMeta, cellPerm, cellPermAnon, Option.frozen]
      by_cases h1 : (a - base).toNat < len <;> by_cases h2 : p.frozen <;>
        simp only [h1, h2, decide_true, decide_false, ↓reduceIte,
          Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          Option.map_some]
  | setPermNonFrozen base len perm =>
    dsimp only
    rw [← hs a]
    rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩
    · simp only [applySetPermCell, applySetPermMeta, cellPerm, cellPermAnon, Option.mapped,
        Option.frozen, Option.map_none, Option.isSome_none, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [applySetPermCell, applySetPermMeta, cellPerm, cellPermAnon, Option.mapped,
        Option.frozen, Option.map_none, Option.isSome_none, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    · dsimp only [applySetPermCell, applySetPermMeta, cellPerm, cellIsAnon, cellPermAnon,
        Option.mapped, Option.frozen]
      by_cases h1 : (a - base).toNat < len <;> by_cases h2 : p.frozen <;>
        simp only [h1, h2, decide_true, decide_false, ↓reduceIte,
          Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          Option.isSome_some, Option.map_some, Option.getD_some]
  | zeroNonFrozen base len =>
    dsimp only
    rw [← hs a]
    rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩
    · simp only [applyZeroCell, cellPerm, cellPermAnon, Option.mapped, Option.frozen,
        Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [applyZeroCell, cellPerm, cellPermAnon, Option.mapped, Option.frozen,
        Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [applyZeroCell, cellPerm, cellIsAnon, cellPermAnon, Option.mapped, Option.frozen]
      by_cases h1 : (a - base).toNat < len <;> by_cases h2 : p.frozen <;>
        simp only [h1, h2, decide_true, decide_false, ↓reduceIte,
          Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          Option.isSome_some, Option.map_some]
  | madvFreeNonFrozen base len =>
    dsimp only
    rw [← hs a]
    rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b⟩
    · simp only [applyMadvFreeCell, cellPerm, cellPermAnon, Option.mapped, Option.frozen,
        Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [applyMadvFreeCell, cellPerm, cellPermAnon, Option.mapped, Option.frozen,
        Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [applyMadvFreeCell, cellPerm, cellIsAnon, cellPermAnon, Option.mapped, Option.frozen]
      by_cases h1 : (a - base).toNat < len <;> by_cases h2 : p.frozen <;>
        simp only [h1, h2, decide_true, decide_false, ↓reduceIte,
          Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          Option.isSome_some, Option.map_some]
  | remapRw ob ol nb nl =>
    dsimp only
    have hp : cellPerm (fm.lookup a) = (fm.vmaAt a).map Prod.fst := by
      rw [cellPerm_eq_map_cellPermAnon, hs a]
    rw [hp]
    by_cases hfr : ((fm.vmaAt a).map Prod.fst).frozen = true
    · simp only [hfr, ↓reduceIte, hs a]
    · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      by_cases hnew : (a - nb).toNat < nl
      · simp only [hnew, ↓reduceIte]
        by_cases hold : (a - nb).toNat < ol
        · simp only [hold, ↓reduceIte]
          change some (Perm.rw, cellIsAnon (fm.lookup (ob + BitVec.ofNat 64 (a - nb).toNat))) = _
          rw [cellIsAnon_eq_elim_cellPermAnon, hs]
        · simp only [hold, ↓reduceIte, cellPermAnon]
      · simp only [hnew, ↓reduceIte]
        by_cases hold : (a - ob).toNat < ol
        · simp only [hold, ↓reduceIte, cellPermAnon]
        · simp only [hold, ↓reduceIte, hs a]
  | writeBlock base len bs tree hmatch =>
    dsimp only
    rw [← hs a]
    simp only [applyWriteBlockCell]
    split
    · cases tree.get? (a - base).toNat with
      | none => rfl
      | some bv =>
        rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b0⟩ <;> rfl
    · rfl

theorem FastMem.vmaAt_pushVmaOp (fm : FastMem) (op : VmaLayer) (a : BitVec 64) :
    (fm.pushVmaOp op).vmaAt a = (FastMem.vmaOp fm op .none).vmaAt a := by
  simp only [FastMem.pushVmaOp, forceOct1_eq, FastMem.vmaAt]

theorem FastMem.permSound_pushVmaOp {fm : FastMem} (hs : fm.PermSound) (op : VmaLayer) :
    (fm.pushVmaOp op).PermSound := by
  intro a
  rw [fm.lookup_pushVmaOp op a, fm.vmaAt_pushVmaOp op a]
  exact FastMem.permSound_vmaOp hs op a

theorem FastMem.permSound_writeBytesTree {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (bs : List (BitVec 8)) (tree : ByteTree) (hmatch : tree.Matches bs) :
    (fm.writeBytesTree addr bs tree hmatch).PermSound := by
  unfold FastMem.writeBytesTree
  simp only [forceBv64_eq, forceNatEq_eq]
  split
  · exact FastMem.permSound_pushVmaOp hs _
  · exact FastMem.permSound_writeBytesFast hs addr bs

theorem FastMem.permSound_writeBytes {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (bs : List (BitVec 8)) :
    (fm.writeBytes addr bs).PermSound := by
  unfold FastMem.writeBytes
  split
  · exact FastMem.permSound_writeBytesTree hs addr bs (ByteTree.ofBytes bs)
      (ByteTree.ofBytes_matches bs)
  · exact FastMem.permSound_writeBytesFast hs addr bs

theorem FastMem.permSound_mapZero {fm : FastMem} (hs : fm.PermSound) (base : BitVec 64) (len : Nat)
    (perm : Perm := Perm.rw) (anon : Bool := true) :
    (fm.mapZero base len perm anon).PermSound :=
  FastMem.permSound_pushVmaOp hs (.mapZero base len perm anon)

theorem FastMem.permSound_unmapNonFrozen {fm : FastMem} (hs : fm.PermSound) (base : BitVec 64)
    (len : Nat) :
    (fm.unmapNonFrozen base len).PermSound :=
  FastMem.permSound_pushVmaOp hs (.unmapNonFrozen base len)

theorem FastMem.permSound_setPermNonFrozen {fm : FastMem} (hs : fm.PermSound) (base : BitVec 64)
    (len : Nat) (perm : Perm) :
    (fm.setPermNonFrozen base len perm).PermSound :=
  FastMem.permSound_pushVmaOp hs (.setPermNonFrozen base len perm)

theorem FastMem.permSound_zeroNonFrozen {fm : FastMem} (hs : fm.PermSound) (base : BitVec 64)
    (len : Nat) :
    (fm.zeroNonFrozen base len).PermSound :=
  FastMem.permSound_pushVmaOp hs (.zeroNonFrozen base len)

theorem FastMem.permSound_madvFreeNonFrozen {fm : FastMem} (hs : fm.PermSound) (base : BitVec 64)
    (len : Nat) :
    (fm.madvFreeNonFrozen base len).PermSound :=
  FastMem.permSound_pushVmaOp hs (.madvFreeNonFrozen base len)

theorem FastMem.permSound_remapRw {fm : FastMem} (hs : fm.PermSound) (oldBase : BitVec 64)
    (oldSize : Nat) (newBase : BitVec 64) (newSize : Nat) :
    (fm.remapRw oldBase oldSize newBase newSize).PermSound :=
  FastMem.permSound_pushVmaOp hs (.remapRw oldBase oldSize newBase newSize)

theorem FastMem.perm_eq_of_permSound {fm : FastMem} (hs : fm.PermSound) (a : BitVec 64) :
    fm.toMem.perm a = (fm.vmaAt a).map Prod.fst := by
  rw [← fm.perm_eq, FastMem.perm, cellPerm_eq_map_cellPermAnon, hs a]

theorem FastMem.isAnon_eq_of_permSound {fm : FastMem} (hs : fm.PermSound) (a : BitVec 64) :
    fm.toMem.isAnon a = (fm.vmaAt a).elim false Prod.snd := by
  rw [← fm.isAnon_eq, FastMem.isAnon, cellIsAnon_eq_elim_cellPermAnon, hs a]

/-- Distance from `cur` to the next boundary of half-open modular interval `[b, b + l)`. -/
@[expose] def intervalStep (b : BitVec 64) (l : Nat) (cur : BitVec 64) : Nat :=
  if 2 ^ 64 ≤ l then 2 ^ 64
  else
    let d := (cur - b).toNat
    if d < l then l - d else 2 ^ 64 - d

private theorem intervalStep_pos (b : BitVec 64) (l : Nat) (cur : BitVec 64) :
    1 ≤ intervalStep b l cur := by
  unfold intervalStep
  have hlt : (cur - b).toNat < 2 ^ 64 := (cur - b).isLt
  by_cases hbig : 2 ^ 64 ≤ l
  · simp [hbig]
  · simp only [hbig, ↓reduceIte]
    split <;> omega

private theorem intervalStep_iff (b : BitVec 64) (l : Nat) (cur : BitVec 64) {j : Nat}
    (hj : j < intervalStep b l cur) :
    ((cur + BitVec.ofNat 64 j - b).toNat < l) ↔ ((cur - b).toNat < l) := by
  unfold intervalStep at hj
  have hcur : (cur - b).toNat < 2 ^ 64 := (cur - b).isLt
  by_cases hbig : 2 ^ 64 ≤ l
  · have h1 : (cur + BitVec.ofNat 64 j - b).toNat < l := Nat.lt_of_lt_of_le (BitVec.isLt _) hbig
    have h2 : (cur - b).toNat < l := Nat.lt_of_lt_of_le hcur hbig
    exact ⟨fun _ => h2, fun _ => h1⟩
  · simp only [hbig, ↓reduceIte] at hj
    have hsub : cur + BitVec.ofNat 64 j - b = (cur - b) + BitVec.ofNat 64 j := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j) (-b),
        ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    rw [hsub]
    by_cases hd : (cur - b).toNat < l
    · simp only [hd, ↓reduceIte] at hj
      have hj2 : (cur - b).toNat + j < 2 ^ 64 := by omega
      have htoNat : ((cur - b) + BitVec.ofNat 64 j).toNat = (cur - b).toNat + j := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htoNat]; omega
    · simp only [hd, ↓reduceIte] at hj
      have hj2 : (cur - b).toNat + j < 2 ^ 64 := by omega
      have htoNat : ((cur - b) + BitVec.ofNat 64 j).toNat = (cur - b).toNat + j := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htoNat]; omega

/-- Distance from `cur` over which `FastRegion.vmaLookup regs` is constant. -/
@[expose] def FastRegion.uniformStep : List FastRegion → BitVec 64 → Nat
  | [], _ => 2 ^ 64
  | r :: rest, cur =>
    min (intervalStep r.start r.len cur)
      (min (intervalStep r.start r.nonAnonLen cur) (FastRegion.uniformStep rest cur))

private theorem FastRegion.uniformStep_pos (regs : List FastRegion) (cur : BitVec 64) :
    1 ≤ FastRegion.uniformStep regs cur := by
  induction regs with
  | nil => simp [FastRegion.uniformStep]
  | cons _ _ ih =>
    simp only [FastRegion.uniformStep]
    exact Nat.le_min.mpr ⟨intervalStep_pos _ _ _, Nat.le_min.mpr ⟨intervalStep_pos _ _ _, ih⟩⟩

private theorem FastRegion.vmaLookup_uniform (regs : List FastRegion) (cur : BitVec 64) {j : Nat}
    (hj : j < FastRegion.uniformStep regs cur) :
    FastRegion.vmaLookup regs (cur + BitVec.ofNat 64 j) = FastRegion.vmaLookup regs cur := by
  induction regs with
  | nil => rfl
  | cons r rest ih =>
    simp only [FastRegion.uniformStep, Nat.lt_min] at hj
    simp only [FastRegion.vmaLookup]
    have hc1 := intervalStep_iff r.start r.len cur hj.1
    have hc2 := intervalStep_iff r.start r.nonAnonLen cur hj.2.1
    rw [ih hj.2.2]
    by_cases h1 : (cur - r.start).toNat < r.len
    · have h1' := hc1.mpr h1
      simp only [h1, h1', ↓reduceIte, decide_eq_decide.mpr hc2]
    · have h1' : ¬ ((cur + BitVec.ofNat 64 j - r.start).toNat < r.len) := fun hx => h1 (hc1.mp hx)
      simp only [h1, h1', ↓reduceIte]

/-- Distance from `cur` over which `fm.vmaAt` is guaranteed constant (`≥ 1`). -/
@[expose] def FastMem.uniformStep : FastMem → BitVec 64 → Nat
  | .init baseRegs stackBase stackLen _, cur =>
    min (FastRegion.uniformStep baseRegs cur) (intervalStep stackBase stackLen cur)
  | .vmaOp prev op _, cur =>
    VmaLayer.casesOn (motive := fun _ => Nat) op
      (fun b l _ _ => min (prev.uniformStep cur) (intervalStep b l cur))
      (fun b l => min (prev.uniformStep cur) (intervalStep b l cur))
      (fun b l _ => min (prev.uniformStep cur) (intervalStep b l cur))
      (fun _ _ => prev.uniformStep cur)
      (fun _ _ => prev.uniformStep cur)
      (fun ob ol nb nl =>
        let s0 := min (prev.uniformStep cur)
          (min (intervalStep nb nl cur) (intervalStep ob ol cur))
        let off := (cur - nb).toNat
        if off < nl then
          let s1 := min s0 (min (intervalStep nb ol cur) (2 ^ 64 - off))
          if off < ol then
            min s1 (prev.uniformStep (ob + BitVec.ofNat 64 off))
          else s1
        else s0)
      (fun _ _ _ _ _ => prev.uniformStep cur)

theorem FastMem.uniformStep_pos (fm : FastMem) (cur : BitVec 64) :
    1 ≤ fm.uniformStep cur := by
  induction fm generalizing cur with
  | init _ _ _ _ =>
    exact Nat.le_min.mpr ⟨FastRegion.uniformStep_pos _ _, intervalStep_pos _ _ _⟩
  | vmaOp prev op _ ih =>
    cases op with
    | mapZero b l _ _ => exact Nat.le_min.mpr ⟨ih cur, intervalStep_pos b l cur⟩
    | unmapNonFrozen b l => exact Nat.le_min.mpr ⟨ih cur, intervalStep_pos b l cur⟩
    | setPermNonFrozen b l _ => exact Nat.le_min.mpr ⟨ih cur, intervalStep_pos b l cur⟩
    | zeroNonFrozen _ _ => exact ih cur
    | madvFreeNonFrozen _ _ => exact ih cur
    | remapRw ob ol nb nl =>
      simp only [FastMem.uniformStep]
      have hs0 : 1 ≤ min (prev.uniformStep cur)
          (min (intervalStep nb nl cur) (intervalStep ob ol cur)) :=
        Nat.le_min.mpr ⟨ih cur, Nat.le_min.mpr ⟨intervalStep_pos nb nl cur, intervalStep_pos ob ol cur⟩⟩
      have hoff_lt : (cur - nb).toNat < 2 ^ 64 := (cur - nb).isLt
      split
      · have hs1 : 1 ≤ min (min (prev.uniformStep cur)
            (min (intervalStep nb nl cur) (intervalStep ob ol cur)))
            (min (intervalStep nb ol cur) (2 ^ 64 - (cur - nb).toNat)) :=
          Nat.le_min.mpr ⟨hs0, Nat.le_min.mpr ⟨intervalStep_pos nb ol cur, by omega⟩⟩
        split
        · exact Nat.le_min.mpr ⟨hs1, ih _⟩
        · exact hs1
      · exact hs0
    | writeBlock _ _ _ _ _ => exact ih cur

private theorem bv64_add_ofNat_add (cur : BitVec 64) (a b : Nat) :
    cur + BitVec.ofNat 64 a + BitVec.ofNat 64 b = cur + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem FastMem.vmaAt_uniform (fm : FastMem) (cur : BitVec 64) {j : Nat}
    (hj : j < fm.uniformStep cur) :
    fm.vmaAt (cur + BitVec.ofNat 64 j) = fm.vmaAt cur := by
  induction fm generalizing cur with
  | init baseRegs stackBase stackLen _ =>
    simp only [FastMem.uniformStep, Nat.lt_min] at hj
    simp only [FastMem.vmaAt]
    rw [FastRegion.vmaLookup_uniform baseRegs cur hj.1]
    have hc := intervalStep_iff stackBase stackLen cur hj.2
    cases FastRegion.vmaLookup baseRegs cur <;> simp only [hc]
  | vmaOp prev op _ ih =>
    cases op with
    | mapZero b l perm anon =>
      simp only [FastMem.uniformStep, Nat.lt_min] at hj
      simp only [FastMem.vmaAt, ih cur hj.1]
      have hc := intervalStep_iff b l cur hj.2
      cases prev.vmaAt cur <;> simp only [applyMapZeroMeta, hc]
    | unmapNonFrozen b l =>
      simp only [FastMem.uniformStep, Nat.lt_min] at hj
      simp only [FastMem.vmaAt, ih cur hj.1, applyUnmapMeta]
      have hc := intervalStep_iff b l cur hj.2
      simp only [decide_eq_decide.mpr hc]
    | setPermNonFrozen b l perm =>
      simp only [FastMem.uniformStep, Nat.lt_min] at hj
      simp only [FastMem.vmaAt, ih cur hj.1, applySetPermMeta]
      have hc := intervalStep_iff b l cur hj.2
      simp only [decide_eq_decide.mpr hc]
    | zeroNonFrozen _ _ =>
      exact ih cur hj
    | madvFreeNonFrozen _ _ =>
      exact ih cur hj
    | remapRw ob ol nb nl =>
      simp only [FastMem.uniformStep] at hj
      simp only [FastMem.vmaAt]
      by_cases hnew : (cur - nb).toNat < nl
      · simp only [hnew, ↓reduceIte] at hj
        by_cases hold : (cur - nb).toNat < ol
        · simp only [hold, ↓reduceIte, Nat.lt_min] at hj
          rcases hj with ⟨⟨⟨hprev, hnb_nl, hob_ol⟩, hnb_ol, hnowrap⟩, hsrc⟩
          rw [ih cur hprev]
          have hcNew := intervalStep_iff nb nl cur hnb_nl
          have hcOld := intervalStep_iff nb ol cur hnb_ol
          have hsub : (cur + BitVec.ofNat 64 j - nb).toNat = (cur - nb).toNat + j :=
            bv64_sub_add_toNat (a := cur) (b := nb) (k := j) (by omega)
          have hsrcEq : ob + BitVec.ofNat 64 ((cur - nb).toNat + j) =
              (ob + BitVec.ofNat 64 (cur - nb).toNat) + BitVec.ofNat 64 j :=
            (bv64_add_ofNat_add ob (cur - nb).toNat j).symm
          have hsrcVma := ih (ob + BitVec.ofNat 64 (cur - nb).toNat) hsrc
          by_cases hfr : ((prev.vmaAt cur).map Prod.fst).frozen = true
          · simp only [hfr, ↓reduceIte]
          · simp only [hfr, ↓reduceIte, hcNew.mpr hnew, hnew, hcOld.mpr hold, hold]
            rw [hsub, hsrcEq, hsrcVma]
        · simp only [hold, ↓reduceIte, Nat.lt_min] at hj
          rcases hj with ⟨⟨hprev, hnb_nl, _⟩, hnb_ol, _⟩
          rw [ih cur hprev]
          have hcNew := intervalStep_iff nb nl cur hnb_nl
          have hcOld := intervalStep_iff nb ol cur hnb_ol
          have hold' : ¬ ((cur + BitVec.ofNat 64 j - nb).toNat < ol) :=
            fun hx => hold (hcOld.mp hx)
          by_cases hfr : ((prev.vmaAt cur).map Prod.fst).frozen = true
          · simp only [hfr, ↓reduceIte]
          · simp only [hfr, ↓reduceIte, hcNew.mpr hnew, hnew, hold', hold]
      · simp only [hnew, ↓reduceIte, Nat.lt_min] at hj
        rcases hj with ⟨hprev, hnb_nl, hob_ol⟩
        rw [ih cur hprev]
        have hcNew := intervalStep_iff nb nl cur hnb_nl
        have hcOld := intervalStep_iff ob ol cur hob_ol
        have hnew' : ¬ ((cur + BitVec.ofNat 64 j - nb).toNat < nl) :=
          fun hx => hnew (hcNew.mp hx)
        by_cases hfr : ((prev.vmaAt cur).map Prod.fst).frozen = true
        · simp only [hfr, ↓reduceIte]
        · simp only [hfr, ↓reduceIte, hnew', hnew, hcOld]
    | writeBlock _ _ _ _ _ =>
      exact ih cur hj

/-- Byte-by-byte reference universal check over `Option (Perm × Bool)`. -/
@[expose] def slowAllMeta (f : BitVec 64 → Option (Perm × Bool))
    (P : Option (Perm × Bool) → Bool) (cur : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => P (f cur) && slowAllMeta f P (cur + 1#64) n

/-- Byte-by-byte reference counter over `Option (Perm × Bool)`. -/
@[expose] def slowCountMeta (f : BitVec 64 → Option (Perm × Bool))
    (P : Option (Perm × Bool) → Bool) (cur : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => (if P (f cur) then 1 else 0) + slowCountMeta f P (cur + 1#64) n

/-- Structural-fuel `O(#VMA boundaries)` interval check (zero `WellFounded.fix` `Acc` terms). -/
@[expose] def fastAllMetaFuel (fm : FastMem) (P : Option (Perm × Bool) → Bool) :
    Nat → BitVec 64 → Nat → Bool
  | 0, cur, rem => slowAllMeta fm.vmaAt P cur rem
  | fuel + 1, cur, rem =>
    if rem == 0 then true
    else
      let step := min rem (fm.uniformStep cur)
      if P (fm.vmaAt cur) then
        if step == rem then true
        else fastAllMetaFuel fm P fuel (cur + BitVec.ofNat 64 step) (rem - step)
      else false

/-- Check predicate `P` over `[cur, cur + rem)` in `O(#VMA boundaries)` jumps. -/
@[expose] def fastAllMeta (fm : FastMem) (P : Option (Perm × Bool) → Bool)
    (cur : BitVec 64) (rem : Nat) : Bool :=
  fastAllMetaFuel fm P 4096 cur rem

/-- Structural-fuel `O(#VMA boundaries)` interval counter (zero `WellFounded.fix` `Acc` terms). -/
@[expose] def fastCountMetaFuel (fm : FastMem) (P : Option (Perm × Bool) → Bool) :
    Nat → BitVec 64 → Nat → Nat
  | 0, cur, rem => slowCountMeta fm.vmaAt P cur rem
  | fuel + 1, cur, rem =>
    if rem == 0 then 0
    else
      let step := min rem (fm.uniformStep cur)
      let head := if P (fm.vmaAt cur) then step else 0
      if step == rem then head
      else head + fastCountMetaFuel fm P fuel (cur + BitVec.ofNat 64 step) (rem - step)

/-- Count bytes satisfying `P` over `[cur, cur + rem)` in `O(#VMA boundaries)` jumps. -/
@[expose] def fastCountMeta (fm : FastMem) (P : Option (Perm × Bool) → Bool)
    (cur : BitVec 64) (rem : Nat) : Nat :=
  fastCountMetaFuel fm P 4096 cur rem

private theorem slowAllMeta_split (f : BitVec 64 → Option (Perm × Bool))
    (P : Option (Perm × Bool) → Bool) (cur : BitVec 64) (a b : Nat) :
    slowAllMeta f P cur (a + b) =
      (slowAllMeta f P cur a && slowAllMeta f P (cur + BitVec.ofNat 64 a) b) := by
  induction a generalizing cur with
  | zero => simp [slowAllMeta]
  | succ a ih =>
    have hassoc : cur + 1#64 + BitVec.ofNat 64 a = cur + BitVec.ofNat 64 (a + 1) := by
      have h := bv64_add_ofNat_add cur 1 a
      rwa [Nat.add_comm 1 a] at h
    rw [Nat.succ_add, slowAllMeta, slowAllMeta, ih (cur + 1#64), hassoc, Bool.and_assoc]

private theorem slowCountMeta_split (f : BitVec 64 → Option (Perm × Bool))
    (P : Option (Perm × Bool) → Bool) (cur : BitVec 64) (a b : Nat) :
    slowCountMeta f P cur (a + b) =
      slowCountMeta f P cur a + slowCountMeta f P (cur + BitVec.ofNat 64 a) b := by
  induction a generalizing cur with
  | zero => simp [slowCountMeta]
  | succ a ih =>
    have hassoc : cur + 1#64 + BitVec.ofNat 64 a = cur + BitVec.ofNat 64 (a + 1) := by
      have h := bv64_add_ofNat_add cur 1 a
      rwa [Nat.add_comm 1 a] at h
    rw [Nat.succ_add, slowCountMeta, slowCountMeta, ih (cur + 1#64), hassoc, Nat.add_assoc]

private theorem slowAllMeta_const {f : BitVec 64 → Option (Perm × Bool)}
    (P : Option (Perm × Bool) → Bool) {cur : BitVec 64} {step : Nat} (hstep : 0 < step)
    (hconst : ∀ j < step, f (cur + BitVec.ofNat 64 j) = f cur) :
    slowAllMeta f P cur step = P (f cur) := by
  match step with
  | 1 => simp [slowAllMeta]
  | k + 2 =>
    change (P (f cur) && slowAllMeta f P (cur + 1#64) (k + 1)) = P (f cur)
    have hrec : slowAllMeta f P (cur + 1#64) (k + 1) = P (f (cur + 1#64)) := by
      refine slowAllMeta_const P (by omega) fun j hj => ?_
      have hassoc : cur + 1#64 + BitVec.ofNat 64 j = cur + BitVec.ofNat 64 (j + 1) := by
        have h := bv64_add_ofNat_add cur 1 j
        rwa [Nat.add_comm 1 j] at h
      rw [hassoc, hconst (j + 1) (by omega), hconst 1 (by omega)]
    have h1 : cur + 1#64 = cur + BitVec.ofNat 64 1 := rfl
    rw [hrec, h1, hconst 1 (by omega), Bool.and_self]

private theorem slowCountMeta_const {f : BitVec 64 → Option (Perm × Bool)}
    (P : Option (Perm × Bool) → Bool) {cur : BitVec 64} {step : Nat}
    (hconst : ∀ j < step, f (cur + BitVec.ofNat 64 j) = f cur) :
    slowCountMeta f P cur step = if P (f cur) then step else 0 := by
  induction step generalizing cur with
  | zero => simp [slowCountMeta]
  | succ k ih =>
    simp only [slowCountMeta]
    cases k with
    | zero => simp [slowCountMeta]
    | succ k' =>
      have h1 : f (cur + 1#64) = f cur := hconst 1 (by omega)
      have hrec : slowCountMeta f P (cur + 1#64) (k' + 1) =
          if P (f (cur + 1#64)) then k' + 1 else 0 := by
        refine ih fun j hj => ?_
        have hassoc : cur + 1#64 + BitVec.ofNat 64 j = cur + BitVec.ofNat 64 (j + 1) := by
          have h := bv64_add_ofNat_add cur 1 j
          rwa [Nat.add_comm 1 j] at h
        rw [hassoc, hconst (j + 1) (by omega), h1]
      rw [hrec, h1]
      split <;> omega

private theorem fastAllMetaFuel_eq_slowAllMeta (fm : FastMem) (P : Option (Perm × Bool) → Bool)
    (fuel : Nat) (cur : BitVec 64) (rem : Nat) :
    fastAllMetaFuel fm P fuel cur rem = slowAllMeta fm.vmaAt P cur rem := by
  induction fuel generalizing cur rem with
  | zero => rfl
  | succ fuel ih =>
    unfold fastAllMetaFuel
    cases rem with
    | zero => rfl
    | succ r =>
      have hb0 : (r + 1 == 0) = false := rfl
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < min (r + 1) (fm.uniformStep cur) :=
        Nat.lt_min.mpr ⟨Nat.succ_pos r, fm.uniformStep_pos cur⟩
      have hsplit := slowAllMeta_split fm.vmaAt P cur (min (r + 1) (fm.uniformStep cur))
        (r + 1 - min (r + 1) (fm.uniformStep cur))
      have hsum : min (r + 1) (fm.uniformStep cur) +
          (r + 1 - min (r + 1) (fm.uniformStep cur)) = r + 1 := by omega
      rw [hsum] at hsplit
      have hconst := slowAllMeta_const P hpos
        (fun j hj => fm.vmaAt_uniform cur (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)))
      rw [hconst] at hsplit
      cases hp : P (fm.vmaAt cur) with
      | false => simp [hp, hsplit]
      | true =>
        simp only [hp, ↓reduceIte, Bool.true_and] at hsplit ⊢
        by_cases hst : min (r + 1) (fm.uniformStep cur) = r + 1
        · have hbeq : (min (r + 1) (fm.uniformStep cur) == r + 1) = true := beq_iff_eq.mpr hst
          have hrem0 : r + 1 - min (r + 1) (fm.uniformStep cur) = 0 := by omega
          rw [hrem0] at hsplit
          simp only [hbeq, ↓reduceIte]
          change true = slowAllMeta fm.vmaAt P cur (r + 1)
          rw [hsplit]; rfl
        · have hbeq : (min (r + 1) (fm.uniformStep cur) == r + 1) = false := beq_false_of_ne hst
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          change fastAllMetaFuel fm P fuel (cur + BitVec.ofNat 64 (min (r + 1) (fm.uniformStep cur)))
              (r + 1 - min (r + 1) (fm.uniformStep cur)) = slowAllMeta fm.vmaAt P cur (r + 1)
          rw [ih, hsplit]

theorem fastAllMeta_eq_slowAllMeta (fm : FastMem) (P : Option (Perm × Bool) → Bool)
    (cur : BitVec 64) (rem : Nat) :
    fastAllMeta fm P cur rem = slowAllMeta fm.vmaAt P cur rem :=
  fastAllMetaFuel_eq_slowAllMeta fm P 4096 cur rem

private theorem fastCountMetaFuel_eq_slowCountMeta (fm : FastMem) (P : Option (Perm × Bool) → Bool)
    (fuel : Nat) (cur : BitVec 64) (rem : Nat) :
    fastCountMetaFuel fm P fuel cur rem = slowCountMeta fm.vmaAt P cur rem := by
  induction fuel generalizing cur rem with
  | zero => rfl
  | succ fuel ih =>
    unfold fastCountMetaFuel
    cases rem with
    | zero => rfl
    | succ r =>
      have hb0 : (r + 1 == 0) = false := rfl
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hsplit := slowCountMeta_split fm.vmaAt P cur (min (r + 1) (fm.uniformStep cur))
        (r + 1 - min (r + 1) (fm.uniformStep cur))
      have hsum : min (r + 1) (fm.uniformStep cur) +
          (r + 1 - min (r + 1) (fm.uniformStep cur)) = r + 1 := by omega
      rw [hsum] at hsplit
      have hconst := slowCountMeta_const P (step := min (r + 1) (fm.uniformStep cur))
        (fun j hj => fm.vmaAt_uniform cur (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)))
      rw [hconst] at hsplit
      by_cases hst : min (r + 1) (fm.uniformStep cur) = r + 1
      · have hbeq : (min (r + 1) (fm.uniformStep cur) == r + 1) = true := beq_iff_eq.mpr hst
        have hrem0 : r + 1 - min (r + 1) (fm.uniformStep cur) = 0 := by omega
        rw [hrem0] at hsplit
        simp only [hbeq, ↓reduceIte]
        change (if P (fm.vmaAt cur) then min (r + 1) (fm.uniformStep cur) else 0) =
            slowCountMeta fm.vmaAt P cur (r + 1)
        rw [hsplit]; rfl
      · have hbeq : (min (r + 1) (fm.uniformStep cur) == r + 1) = false := beq_false_of_ne hst
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        change (if P (fm.vmaAt cur) then min (r + 1) (fm.uniformStep cur) else 0) +
            fastCountMetaFuel fm P fuel (cur + BitVec.ofNat 64 (min (r + 1) (fm.uniformStep cur)))
              (r + 1 - min (r + 1) (fm.uniformStep cur)) = slowCountMeta fm.vmaAt P cur (r + 1)
        rw [ih, hsplit]

theorem fastCountMeta_eq_slowCountMeta (fm : FastMem) (P : Option (Perm × Bool) → Bool)
    (cur : BitVec 64) (rem : Nat) :
    fastCountMeta fm P cur rem = slowCountMeta fm.vmaAt P cur rem :=
  fastCountMetaFuel_eq_slowCountMeta fm P 4096 cur rem

private theorem slowAllMeta_eq_allPerm {fm : FastMem} (hs : fm.PermSound)
    (p : Option Perm → Bool) (cur : BitVec 64) (rem : Nat) :
    slowAllMeta fm.vmaAt (fun pv => p (pv.map Prod.fst)) cur rem = fm.toMem.allPerm p cur rem := by
  induction rem generalizing cur with
  | zero => rfl
  | succ _ ih =>
    simp only [slowAllMeta, Mem.allPerm, FastMem.perm_eq_of_permSound hs, ih]

private theorem slowCountMeta_eq_countPerm {fm : FastMem} (hs : fm.PermSound)
    (p : Option Perm → Bool) (cur : BitVec 64) (rem : Nat) :
    slowCountMeta fm.vmaAt (fun pv => p (pv.map Prod.fst)) cur rem =
      fm.toMem.countPerm p cur rem := by
  induction rem generalizing cur with
  | zero => rfl
  | succ _ ih =>
    simp only [slowCountMeta, Mem.countPerm, FastMem.perm_eq_of_permSound hs, ih]

private theorem slowAllMeta_eq_allAnon {fm : FastMem} (hs : fm.PermSound)
    (cur : BitVec 64) (rem : Nat) :
    slowAllMeta fm.vmaAt (fun pv => pv.elim false Prod.snd) cur rem = fm.toMem.allAnon cur rem := by
  induction rem generalizing cur with
  | zero => rfl
  | succ _ ih =>
    simp only [slowAllMeta, Mem.allAnon, FastMem.isAnon_eq_of_permSound hs, ih]

/-- `O(#VMA boundaries)` interval check matching `AsmCore.Mem.allPerm`. -/
@[expose] def FastMem.fastAllPerm (fm : FastMem) (p : Option Perm → Bool) (addr : BitVec 64)
    (n : Nat) : Bool :=
  fastAllMeta fm (fun pv => p (pv.map Prod.fst)) addr n

/-- `O(#VMA boundaries)` interval check matching `AsmCore.Mem.canMap` (every byte unmapped). -/
@[expose] def FastMem.fastCanMap (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (fun p => !p.mapped) addr n

/-- Alias for `FastMem.fastCanMap` (every byte in `[addr, addr + n)` is unmapped). -/
abbrev FastMem.fastAllUnmapped := FastMem.fastCanMap

/-- `O(#VMA boundaries)` interval check that every byte in `[addr, addr + n)` is mapped. -/
@[expose] def FastMem.fastAllMapped (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (·.mapped) addr n

/-- `O(#VMA boundaries)` interval check that no byte in `[addr, addr + n)` is frozen. -/
@[expose] def FastMem.fastAllNonFrozen (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (fun p => !p.frozen) addr n

/-- `O(#VMA boundaries)` interval check that every byte in `[addr, addr + n)` has `Perm.rw`. -/
@[expose] def FastMem.fastAllRw (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (· == some Perm.rw) addr n

/-- `O(#VMA boundaries)` interval check that every byte in `[addr, addr + n)` has `Perm.rx`. -/
@[expose] def FastMem.fastAllRx (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (· == some Perm.rx) addr n

/-- `O(#VMA boundaries)` interval check matching `AsmCore.Mem.allAnon`. -/
@[expose] def FastMem.fastAllAnon (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fastAllMeta fm (fun pv => pv.elim false Prod.snd) addr n

/-- `O(#VMA boundaries)` interval counter matching `AsmCore.Mem.countPerm`. -/
@[expose] def FastMem.fastCountPerm (fm : FastMem) (p : Option Perm → Bool) (addr : BitVec 64)
    (n : Nat) : Nat :=
  fastCountMeta fm (fun pv => p (pv.map Prod.fst)) addr n

/-- `O(#VMA boundaries)` interval counter matching `AsmCore.Mem.countRw`. -/
@[expose] def FastMem.fastCountRw (fm : FastMem) (addr : BitVec 64) (n : Nat) : Nat :=
  fm.fastCountPerm (· == some Perm.rw) addr n

theorem FastMem.fastAllPerm_eq {fm : FastMem} (hs : fm.PermSound) (p : Option Perm → Bool)
    (addr : BitVec 64) (n : Nat) :
    fm.fastAllPerm p addr n = fm.toMem.allPerm p addr n := by
  unfold FastMem.fastAllPerm
  rw [fastAllMeta_eq_slowAllMeta, slowAllMeta_eq_allPerm hs]

theorem FastMem.fastCanMap_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastCanMap addr n = fm.toMem.canMap addr n :=
  fm.fastAllPerm_eq hs (fun p => !p.mapped) addr n

theorem FastMem.fastAllUnmapped_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastAllUnmapped addr n = fm.toMem.canMap addr n :=
  fm.fastCanMap_eq hs addr n

theorem FastMem.fastAllMapped_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastAllMapped addr n = fm.toMem.allPerm (·.mapped) addr n :=
  fm.fastAllPerm_eq hs (·.mapped) addr n

theorem FastMem.fastAllNonFrozen_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (n : Nat) :
    fm.fastAllNonFrozen addr n = fm.toMem.allPerm (fun p => !p.frozen) addr n :=
  fm.fastAllPerm_eq hs (fun p => !p.frozen) addr n

theorem FastMem.fastAllRw_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastAllRw addr n = fm.toMem.allPerm (· == some Perm.rw) addr n :=
  fm.fastAllPerm_eq hs (· == some Perm.rw) addr n

theorem FastMem.fastAllRx_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastAllRx addr n = fm.toMem.allPerm (· == some Perm.rx) addr n :=
  fm.fastAllPerm_eq hs (· == some Perm.rx) addr n

theorem FastMem.fastAllAnon_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastAllAnon addr n = fm.toMem.allAnon addr n := by
  unfold FastMem.fastAllAnon
  rw [fastAllMeta_eq_slowAllMeta, slowAllMeta_eq_allAnon hs]

theorem FastMem.fastCountPerm_eq {fm : FastMem} (hs : fm.PermSound) (p : Option Perm → Bool)
    (addr : BitVec 64) (n : Nat) :
    fm.fastCountPerm p addr n = fm.toMem.countPerm p addr n := by
  unfold FastMem.fastCountPerm
  rw [fastCountMeta_eq_slowCountMeta, slowCountMeta_eq_countPerm hs p]

theorem FastMem.fastCountRw_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastCountRw addr n = fm.toMem.countRw addr n :=
  fm.fastCountPerm_eq hs (· == some Perm.rw) addr n

/-! ## 10. `NoLazyFree` Invariant & Fast Permission Checks (`fastCanRead`, `fastCanWrite`, `fastCanExec`) -/

/-- Invariant asserting that no byte in `fm` is marked `lazyFree` (permitting `O(#VMA boundaries)`
    `fastCanRead` without per-byte `metaReadable` scans). -/
@[expose] def FastMem.NoLazyFree (fm : FastMem) : Prop :=
  ∀ a, fm.toMem.isLazyFree a = false

theorem FastMem.noLazyFree_init_empty (baseRegs : List FastRegion) (stackBase : BitVec 64)
    (stackLen : Nat) :
    (FastMem.init baseRegs stackBase stackLen .none).NoLazyFree := by
  intro a
  rw [← FastMem.isLazyFree_eq]
  simp only [FastMem.isLazyFree, FastMem.lookup, DirtyMap.get?_none]
  induction baseRegs with
  | nil =>
    simp only [FastRegion.lookup, fallbackStack]
    split <;> rfl
  | cons r rest ih =>
    simp only [FastRegion.lookup]
    by_cases hi : (a - r.start).toNat < r.len
    · simp only [hi, ↓reduceIte, fallbackStack, FastRegion.vmetaAt, cellIsLazyFree]
    · simp only [hi, ↓reduceIte]
      exact ih

theorem FastMem.noLazyFree_empty : FastMem.empty.NoLazyFree :=
  FastMem.noLazyFree_init_empty [] 0#64 0

theorem FastMem.noLazyFree_withBaseDirty_none (fm : FastMem) :
    (fm.withBaseDirty .none).NoLazyFree := by
  rw [FastMem.withBaseDirty_eq_init]
  exact FastMem.noLazyFree_init_empty _ _ _

private theorem isLazyFree_write8 {m : Memory} (hn : ∀ a, m.isLazyFree a = false)
    (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).isLazyFree a = false := by
  simp only [Mem.isLazyFree, Mem.write8]
  by_cases h : a = addr
  · simp only [h, ↓reduceIte]
    rcases m.cells addr with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rfl
  · simp only [h, ↓reduceIte]; exact hn a

theorem FastMem.noLazyFree_write8 {fm : FastMem} (hn : fm.NoLazyFree) (addr : BitVec 64)
    (val : BitVec 8) :
    (fm.write8 addr val).NoLazyFree := by
  intro a
  rw [FastMem.toMem_write8]
  exact isLazyFree_write8 hn addr val a

theorem FastMem.noLazyFree_write16 {fm : FastMem} (hn : fm.NoLazyFree) (addr : BitVec 64)
    (v : BitVec 16) :
    (fm.write16 addr v).NoLazyFree :=
  noLazyFree_write8 (noLazyFree_write8 hn _ _) _ _

theorem FastMem.noLazyFree_write32 {fm : FastMem} (hn : fm.NoLazyFree) (addr : BitVec 64)
    (v : BitVec 32) :
    (fm.write32 addr v).NoLazyFree :=
  noLazyFree_write8 (noLazyFree_write8 (noLazyFree_write8 (noLazyFree_write8 hn _ _) _ _) _ _) _ _

theorem FastMem.noLazyFree_write64 {fm : FastMem} (hn : fm.NoLazyFree) (addr : BitVec 64)
    (v : BitVec 64) :
    (fm.write64 addr v).NoLazyFree := by
  intro a
  rw [FastMem.toMem_write64]
  unfold Mem.write64
  exact isLazyFree_write8 (isLazyFree_write8 (isLazyFree_write8 (isLazyFree_write8
    (isLazyFree_write8 (isLazyFree_write8 (isLazyFree_write8 (isLazyFree_write8 hn _ _) _ _) _ _)
    _ _) _ _) _ _) _ _) _ _ a

theorem FastMem.noLazyFree_write128 {fm : FastMem} (hn : fm.NoLazyFree) (addr : BitVec 64)
    (v : BitVec 128) :
    (fm.write128 addr v).NoLazyFree :=
  noLazyFree_write64 (noLazyFree_write64 hn _ _) _ _

private theorem isLazyFree_writeBytes {m : Memory} (hn : ∀ a, m.isLazyFree a = false)
    (addr : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes addr bs).isLazyFree a = false := by
  induction bs generalizing m addr with
  | nil => exact hn a
  | cons b bs ih =>
    simp only [Mem.writeBytes]
    exact ih (isLazyFree_write8 hn addr b) (addr + 1#64)

theorem FastMem.noLazyFree_writeBytesTree {fm : FastMem} (hn : fm.NoLazyFree) (addr : BitVec 64)
    (bs : List (BitVec 8)) (tree : ByteTree) (hmatch : tree.Matches bs) :
    (fm.writeBytesTree addr bs tree hmatch).NoLazyFree := by
  intro a
  rw [FastMem.toMem_writeBytesTree]
  exact isLazyFree_writeBytes hn addr bs a

theorem FastMem.noLazyFree_writeBytes {fm : FastMem} (hn : fm.NoLazyFree) (addr : BitVec 64)
    (bs : List (BitVec 8)) :
    (fm.writeBytes addr bs).NoLazyFree := by
  intro a
  rw [FastMem.toMem_writeBytes]
  exact isLazyFree_writeBytes hn addr bs a

theorem FastMem.noLazyFree_vmaOp_writeBlock {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) (bs : List (BitVec 8)) (tree : ByteTree)
    (hmatch : tree.Matches bs ∧ bs.length = len) :
    (FastMem.vmaOp fm (.writeBlock base len bs tree hmatch) .none).NoLazyFree := by
  intro a
  rw [← FastMem.isLazyFree_eq]
  simp only [FastMem.isLazyFree, FastMem.lookup, DirtyMap.get?_none, applyWriteBlockCell]
  have hna : cellIsLazyFree (fm.lookup a) = false := by
    change fm.isLazyFree a = false
    rw [fm.isLazyFree_eq]
    exact hn a
  split
  · cases tree.get? (a - base).toNat with
    | none => exact hna
    | some bv =>
      rcases fm.lookup a with _ | ⟨_ | ⟨p, v⟩, b0⟩ <;> rfl
  · exact hna

theorem FastMem.noLazyFree_pushVmaOp_iff (fm : FastMem) (op : VmaLayer) :
    (fm.pushVmaOp op).NoLazyFree ↔ (FastMem.vmaOp fm op .none).NoLazyFree := by
  simp only [FastMem.NoLazyFree, fm.toMem_pushVmaOp]

theorem FastMem.noLazyFree_vmaOp_mapZero {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) (perm : Perm) (anon : Bool) :
    (FastMem.vmaOp fm (.mapZero base len perm anon) .none).NoLazyFree := by
  intro a
  rw [FastMem.toMem_vmaOp_mapZero]
  have hna := hn a
  by_cases hc : ((a - base).toNat < len && !(fm.toMem.perm a).mapped) = true
  · simp only [Mem.isLazyFree, hc, ↓reduceIte]
  · simp only [Mem.isLazyFree, hc]
    exact hna

theorem FastMem.noLazyFree_vmaOp_unmapNonFrozen {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) :
    (FastMem.vmaOp fm (.unmapNonFrozen base len) .none).NoLazyFree := by
  intro a
  rw [FastMem.toMem_vmaOp_unmapNonFrozen]
  have hna := hn a
  by_cases hc : ((a - base).toNat < len && !(fm.toMem.perm a).frozen) = true
  · simp only [Mem.isLazyFree, Mem.unmapNonFrozen, hc, ↓reduceIte]
  · simp only [Mem.isLazyFree, Mem.unmapNonFrozen, hc]
    exact hna

theorem FastMem.noLazyFree_vmaOp_setPermNonFrozen {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) (perm : Perm) :
    (FastMem.vmaOp fm (.setPermNonFrozen base len perm) .none).NoLazyFree := by
  intro a
  rw [FastMem.toMem_vmaOp_setPermNonFrozen]
  have hna := hn a
  by_cases hc : ((a - base).toNat < len && (fm.toMem.perm a).mapped && !(fm.toMem.perm a).frozen) = true
  · simp only [Mem.isLazyFree, Mem.setPermNonFrozen, hc, ↓reduceIte]
    exact hna
  · simp only [Mem.isLazyFree, Mem.setPermNonFrozen, hc]
    exact hna

theorem FastMem.noLazyFree_vmaOp_zeroNonFrozen {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) :
    (FastMem.vmaOp fm (.zeroNonFrozen base len) .none).NoLazyFree := by
  intro a
  rw [FastMem.toMem_vmaOp_zeroNonFrozen]
  have hna := hn a
  by_cases hc : ((a - base).toNat < len && (fm.toMem.perm a).mapped && !(fm.toMem.perm a).frozen) = true
  · simp only [Mem.isLazyFree, Mem.zeroNonFrozen, hc, ↓reduceIte]
    cases fm.toMem.perm a <;> rfl
  · simp only [Mem.isLazyFree, Mem.zeroNonFrozen, hc]
    exact hna

theorem FastMem.noLazyFree_vmaOp_remapRw {fm : FastMem} (hn : fm.NoLazyFree)
    (oldBase : BitVec 64) (oldSize : Nat) (newBase : BitVec 64) (newSize : Nat) :
    (FastMem.vmaOp fm (.remapRw oldBase oldSize newBase newSize) .none).NoLazyFree := by
  intro a
  rw [FastMem.toMem_vmaOp_remapRw]
  have hna := hn a
  by_cases hfr : (fm.toMem.perm a).frozen = true
  · simp only [Mem.isLazyFree, Mem.remapRw, hfr, ↓reduceIte]
    exact hna
  · by_cases hnew : (a - newBase).toNat < newSize
    · by_cases hold : (a - newBase).toNat < oldSize
      · simp only [Mem.isLazyFree, Mem.remapRw, hfr, hnew, hold, Bool.false_eq_true, ↓reduceIte]
        exact hn (oldBase + BitVec.ofNat 64 (a - newBase).toNat)
      · simp only [Mem.isLazyFree, Mem.remapRw, hfr, hnew, hold, Bool.false_eq_true, ↓reduceIte]
    · by_cases hold : (a - oldBase).toNat < oldSize
      · simp only [Mem.isLazyFree, Mem.remapRw, hfr, hnew, hold, Bool.false_eq_true, ↓reduceIte]
      · simp only [Mem.isLazyFree, Mem.remapRw, hfr, hnew, hold, Bool.false_eq_true, ↓reduceIte]
        exact hna

theorem FastMem.noLazyFree_mapZero {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) (perm : Perm := Perm.rw) (anon : Bool := true) :
    (fm.mapZero base len perm anon).NoLazyFree :=
  (fm.noLazyFree_pushVmaOp_iff _).mpr (FastMem.noLazyFree_vmaOp_mapZero hn base len perm anon)

theorem FastMem.noLazyFree_unmapNonFrozen {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) :
    (fm.unmapNonFrozen base len).NoLazyFree :=
  (fm.noLazyFree_pushVmaOp_iff _).mpr (FastMem.noLazyFree_vmaOp_unmapNonFrozen hn base len)

theorem FastMem.noLazyFree_setPermNonFrozen {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) (perm : Perm) :
    (fm.setPermNonFrozen base len perm).NoLazyFree :=
  (fm.noLazyFree_pushVmaOp_iff _).mpr (FastMem.noLazyFree_vmaOp_setPermNonFrozen hn base len perm)

theorem FastMem.noLazyFree_zeroNonFrozen {fm : FastMem} (hn : fm.NoLazyFree)
    (base : BitVec 64) (len : Nat) :
    (fm.zeroNonFrozen base len).NoLazyFree :=
  (fm.noLazyFree_pushVmaOp_iff _).mpr (FastMem.noLazyFree_vmaOp_zeroNonFrozen hn base len)

theorem FastMem.noLazyFree_remapRw {fm : FastMem} (hn : fm.NoLazyFree)
    (oldBase : BitVec 64) (oldSize : Nat) (newBase : BitVec 64) (newSize : Nat) :
    (fm.remapRw oldBase oldSize newBase newSize).NoLazyFree :=
  (fm.noLazyFree_pushVmaOp_iff _).mpr
    (FastMem.noLazyFree_vmaOp_remapRw hn oldBase oldSize newBase newSize)

private theorem metaReadable_eq_true_of_noLazyFree {m : Memory}
    (hn : ∀ a, m.isLazyFree a = false) (a : BitVec 64) :
    m.metaReadable a = true := by
  have ha := hn a
  rcases hmc : m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩
  · simp only [Mem.metaReadable, hmc]
  · simp only [Mem.metaReadable, hmc]
  · simp only [Mem.isLazyFree, hmc] at ha
    simp only [Mem.metaReadable, hmc, VmMeta.readable, ha, Bool.not_false]

theorem FastMem.allMetaReadable_eq_true {fm : FastMem} (hn : fm.NoLazyFree)
    (addr : BitVec 64) (n : Nat) :
    fm.toMem.allMetaReadable addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allMetaReadable, metaReadable_eq_true_of_noLazyFree hn addr, ih (addr + 1#64),
      Bool.and_self]

/-- `O(#VMA boundaries)` readability check assuming `NoLazyFree`. -/
@[expose] def FastMem.fastCanRead (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (·.r) addr n

/-- `O(#VMA boundaries)` readability check using `noLazy` flag to skip `allMetaReadable` when true. -/
@[expose] def FastMem.fastCanReadOpt (fm : FastMem) (noLazy : Bool) (addr : BitVec 64)
    (n : Nat) : Bool :=
  fm.fastAllPerm (·.r) addr n && (if noLazy then true else fm.allMetaReadable addr n)

/-- `O(#VMA boundaries)` writability check matching `AsmCore.Mem.canWrite`. -/
@[expose] def FastMem.fastCanWrite (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (fun p => p.w && !p.x) addr n

/-- `O(#VMA boundaries)` executability check matching `AsmCore.Mem.canExec`. -/
@[expose] def FastMem.fastCanExec (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (·.x) addr n

/-- `O(#VMA boundaries)` frozen-executability check (`x = true` and `w = false`). -/
@[expose] def FastMem.fastCanExecFrozen (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.fastAllPerm (fun p => p.x && !p.w) addr n

/-- Fast frozen-executable 32-bit instruction-word fetch using `O(#VMA boundaries)` permission
    checking and `FastMem.read32`. -/
@[expose] def FastMem.fastRead32Exec? (fm : FastMem) (a : BitVec 64) : Option (BitVec 32) :=
  if fm.fastCanExecFrozen a 4 then some (fm.read32 a) else none

theorem FastMem.fastCanRead_eq {fm : FastMem} (hs : fm.PermSound) (hn : fm.NoLazyFree)
    (addr : BitVec 64) (n : Nat) :
    fm.fastCanRead addr n = fm.toMem.canRead addr n := by
  simp only [FastMem.fastCanRead, Mem.canRead, fm.fastAllPerm_eq hs (·.r) addr n,
    fm.allMetaReadable_eq_true hn addr n, Bool.and_true]

theorem FastMem.fastCanReadOpt_eq {fm : FastMem} (hs : fm.PermSound)
    {noLazy : Bool} (hn : noLazy = true → fm.NoLazyFree) (addr : BitVec 64) (n : Nat) :
    fm.fastCanReadOpt noLazy addr n = fm.toMem.canRead addr n := by
  cases noLazy with
  | false =>
    simp only [FastMem.fastCanReadOpt, Mem.canRead, Bool.false_eq_true, ↓reduceIte,
      fm.fastAllPerm_eq hs (·.r) addr n, fm.allMetaReadable_eq addr n]
  | true =>
    simp only [FastMem.fastCanReadOpt, ↓reduceIte, Bool.and_true]
    exact fm.fastCanRead_eq hs (hn rfl) addr n

theorem FastMem.fastCanWrite_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastCanWrite addr n = fm.toMem.canWrite addr n :=
  fm.fastAllPerm_eq hs (fun p => p.w && !p.x) addr n

theorem FastMem.fastCanExec_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64) (n : Nat) :
    fm.fastCanExec addr n = fm.toMem.canExec addr n :=
  fm.fastAllPerm_eq hs (·.x) addr n

theorem FastMem.fastCanExecFrozen_eq {fm : FastMem} (hs : fm.PermSound) (addr : BitVec 64)
    (n : Nat) :
    fm.fastCanExecFrozen addr n = fm.toMem.allPerm (fun p => p.x && !p.w) addr n :=
  fm.fastAllPerm_eq hs (fun p => p.x && !p.w) addr n

theorem FastMem.fastRead32Exec?_eq {fm : FastMem} (hs : fm.PermSound) (a : BitVec 64) :
    fm.fastRead32Exec? a = fm.read32Exec? a := by
  simp only [FastMem.fastRead32Exec?, FastMem.read32Exec?, fm.fastCanExecFrozen_eq hs,
    fm.canExecFrozen_eq]

/-! ## 11. `Mem.KeepsFrozen` Preservation & Frozen Code-Word Stability -/

theorem keepsFrozen_refl (m : Memory) : m.KeepsFrozen m :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsFrozen_trans {m₁ m₂ m₃ : Memory} (h₁₂ : m₁.KeepsFrozen m₂)
    (h₂₃ : m₂.KeepsFrozen m₃) :
    m₁.KeepsFrozen m₃ := by
  intro a hf
  have h1 := h₁₂ a hf
  have hf2 : m₂.Frozen a := by unfold Mem.Frozen at hf ⊢; rw [h1.2.1]; exact hf
  have h2 := h₂₃ a hf2
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem keepsFrozen_cells_eq {m m' : Memory} (hkf : m.KeepsFrozen m') {a : BitVec 64}
    (hf : m.Frozen a) :
    m'.cells a = m.cells a := by
  obtain ⟨hr, hp, hv⟩ := hkf a hf
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩
  · simp [Mem.Frozen, Mem.perm, h1] at hf
  · simp [Mem.Frozen, Mem.perm, h1] at hf
  · rcases h2 : m'.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩
    · simp [Mem.perm, h1, h2] at hp
    · simp [Mem.perm, h1, h2] at hp
    · simp only [Mem.read8, Mem.perm, Mem.vmMeta, h1, h2, Option.some.injEq] at hr hp hv
      subst hr; subst hp; subst hv; rfl

private theorem perm_not_frozen_of_canWrite_one {m : Memory} {addr : BitVec 64}
    (hcw : m.canWrite addr 1 = true) : ¬ m.Frozen addr := by
  intro hf
  simp only [Mem.canWrite, Mem.allPerm, Bool.and_true] at hcw
  unfold Mem.Frozen at hf
  cases hp : m.perm addr with
  | none => rw [hp] at hf; cases hf
  | some p =>
    rw [hp] at hcw hf
    simp only [Option.frozen, Perm.frozen] at hf
    cases p.w <;> simp_all

theorem keepsFrozen_write8_of_canWrite {m : Memory} {addr : BitVec 64} (val : BitVec 8)
    (hcw : m.canWrite addr 1 = true) : m.KeepsFrozen (m.write8 addr val) := by
  intro a hf
  have hne : a ≠ addr := fun he => by subst he; exact perm_not_frozen_of_canWrite_one hcw hf
  simp [Mem.write8, Mem.read8, Mem.perm, Mem.vmMeta, hne]

private theorem canWrite_split {m : Memory} {addr : BitVec 64} {a b : Nat}
    (hcw : m.canWrite addr (a + b) = true) :
    m.canWrite addr a = true ∧ m.canWrite (addr + BitVec.ofNat 64 a) b = true := by
  induction a generalizing addr with
  | zero =>
    refine ⟨rfl, ?_⟩
    simpa using hcw
  | succ a ih =>
    rw [Nat.succ_add] at hcw
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw ⊢
    have hrec := ih hcw.2
    have hadd : addr + 1#64 + BitVec.ofNat 64 a = addr + BitVec.ofNat 64 (a + 1) := by
      have h := bv64_add_ofNat_add addr 1 a
      rwa [Nat.add_comm 1 a] at h
    rw [hadd] at hrec
    exact ⟨⟨hcw.1, hrec.1⟩, hrec.2⟩

private theorem canWrite_mono {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (hcw : m.canWrite addr n = true) :
    m.canWrite addr k = true := by
  have hsum : k + (n - k) = n := by omega
  rw [← hsum] at hcw
  exact (canWrite_split hcw).1

private theorem perm_write8 (m : Memory) (a0 a : BitVec 64) (v : BitVec 8) :
    (m.write8 a0 v).perm a = m.perm a := by
  by_cases h : a = a0
  · subst h
    simp only [Mem.perm, Mem.write8, ↓reduceIte]
    rcases m.cells a with _ | ⟨_ | ⟨p, vm⟩, b⟩ <;> rfl
  · simp [Mem.perm, Mem.write8, h]

private theorem perm_write64 (m : Memory) (a0 a : BitVec 64) (v : BitVec 64) :
    (m.write64 a0 v).perm a = m.perm a := by
  simp [Mem.write64, perm_write8]

private theorem canWrite_congr_perm {m₁ m₂ : Memory} (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (addr : BitVec 64) (n : Nat) :
    m₁.canWrite addr n = m₂.canWrite addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.canWrite, Mem.allPerm, hperm]
    congr 1
    exact ih (addr + 1#64)

private theorem canWrite_write8_preserves {m : Memory} {a0 a : BitVec 64} (v : BitVec 8) {n : Nat}
    (hcw : m.canWrite a n = true) : (m.write8 a0 v).canWrite a n = true := by
  rwa [canWrite_congr_perm (perm_write8 m a0 · v)]

private theorem keepsFrozen_write8_step {m mPrev : Memory} {a : BitVec 64} (v : BitVec 8)
    (hk : m.KeepsFrozen mPrev) (hcw : mPrev.canWrite a 1 = true) :
    m.KeepsFrozen (mPrev.write8 a v) :=
  keepsFrozen_trans hk (keepsFrozen_write8_of_canWrite v hcw)

private theorem canWrite_byte_at {m : Memory} {addr : BitVec 64} {n : Nat}
    (hcw : m.canWrite addr n = true) (k : Nat) (hk : k < n) :
    m.canWrite (addr + BitVec.ofNat 64 k) 1 = true := by
  induction n generalizing addr k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simpa using (canWrite_split (show m.canWrite addr (1 + n) = true from by rwa [Nat.add_comm])).1
    | succ k =>
      have hrest : m.canWrite (addr + 1#64) n = true :=
        (canWrite_split (show m.canWrite addr (1 + n) = true from by rwa [Nat.add_comm])).2
      have hrec := ih hrest k (by omega)
      have hadd : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by
        have h := bv64_add_ofNat_add addr 1 k
        rwa [Nat.add_comm 1 k] at h
      rwa [hadd] at hrec

theorem keepsFrozen_write16_of_canWrite {m : Memory} {addr : BitVec 64} (v : BitVec 16)
    (hcw : m.canWrite addr 2 = true) : m.KeepsFrozen (m.write16 addr v) := by
  have hk0 := keepsFrozen_write8_of_canWrite (v.extractLsb' 0 8) (canWrite_byte_at hcw 0 (by omega))
  have h1' : (m.write8 (addr + 0#64) (v.extractLsb' 0 8)).canWrite (addr + 1#64) 1 = true :=
    canWrite_write8_preserves (v.extractLsb' 0 8) (canWrite_byte_at hcw 1 (by omega))
  unfold Mem.write16
  exact keepsFrozen_write8_step _ hk0 h1'

theorem keepsFrozen_write32_of_canWrite {m : Memory} {addr : BitVec 64} (v : BitVec 32)
    (hcw : m.canWrite addr 4 = true) : m.KeepsFrozen (m.write32 addr v) := by
  have hk0 := keepsFrozen_write8_of_canWrite (v.extractLsb' 0 8) (canWrite_byte_at hcw 0 (by omega))
  have hk1 := keepsFrozen_write8_step (v.extractLsb' 8 8) hk0
    (canWrite_write8_preserves _ (canWrite_byte_at hcw 1 (by omega)))
  have hk2 := keepsFrozen_write8_step (v.extractLsb' 16 8) hk1
    (canWrite_write8_preserves _ (canWrite_write8_preserves _ (canWrite_byte_at hcw 2 (by omega))))
  have hk3 := keepsFrozen_write8_step (v.extractLsb' 24 8) hk2
    (canWrite_write8_preserves _ (canWrite_write8_preserves _
      (canWrite_write8_preserves _ (canWrite_byte_at hcw 3 (by omega)))))
  unfold Mem.write32
  exact hk3

theorem keepsFrozen_write64_of_canWrite {m : Memory} {addr : BitVec 64} (v : BitVec 64)
    (hcw : m.canWrite addr 8 = true) : m.KeepsFrozen (m.write64 addr v) := by
  have hk0 := keepsFrozen_write8_of_canWrite (v.extractLsb' 0 8) (canWrite_byte_at hcw 0 (by omega))
  have hk1 := keepsFrozen_write8_step (v.extractLsb' 8 8) hk0
    (canWrite_write8_preserves _ (canWrite_byte_at hcw 1 (by omega)))
  have hk2 := keepsFrozen_write8_step (v.extractLsb' 16 8) hk1
    (canWrite_write8_preserves _ (canWrite_write8_preserves _ (canWrite_byte_at hcw 2 (by omega))))
  have hk3 := keepsFrozen_write8_step (v.extractLsb' 24 8) hk2
    (canWrite_write8_preserves _ (canWrite_write8_preserves _
      (canWrite_write8_preserves _ (canWrite_byte_at hcw 3 (by omega)))))
  have hk4 := keepsFrozen_write8_step (v.extractLsb' 32 8) hk3
    (canWrite_write8_preserves _ (canWrite_write8_preserves _ (canWrite_write8_preserves _
      (canWrite_write8_preserves _ (canWrite_byte_at hcw 4 (by omega))))))
  have hk5 := keepsFrozen_write8_step (v.extractLsb' 40 8) hk4
    (canWrite_write8_preserves _ (canWrite_write8_preserves _ (canWrite_write8_preserves _
      (canWrite_write8_preserves _ (canWrite_write8_preserves _
        (canWrite_byte_at hcw 5 (by omega)))))))
  have hk6 := keepsFrozen_write8_step (v.extractLsb' 48 8) hk5
    (canWrite_write8_preserves _ (canWrite_write8_preserves _ (canWrite_write8_preserves _
      (canWrite_write8_preserves _ (canWrite_write8_preserves _ (canWrite_write8_preserves _
        (canWrite_byte_at hcw 6 (by omega))))))))
  have hk7 := keepsFrozen_write8_step (v.extractLsb' 56 8) hk6
    (canWrite_write8_preserves _ (canWrite_write8_preserves _ (canWrite_write8_preserves _
      (canWrite_write8_preserves _ (canWrite_write8_preserves _ (canWrite_write8_preserves _
        (canWrite_write8_preserves _ (canWrite_byte_at hcw 7 (by omega)))))))))
  unfold Mem.write64
  exact hk7

theorem keepsFrozen_write128_of_canWrite {m : Memory} {addr : BitVec 64} (v : BitVec 128)
    (hcw : m.canWrite addr 16 = true) : m.KeepsFrozen (m.write128 addr v) := by
  have h08 : m.canWrite addr 8 = true := canWrite_mono (by omega) hcw
  have h88 : m.canWrite (addr + 8#64) 8 = true :=
    (canWrite_split (show m.canWrite addr (8 + 8) = true from hcw)).2
  have hk0 := keepsFrozen_write64_of_canWrite (v.extractLsb' 0 64) h08
  have h88' : (m.write64 addr (v.extractLsb' 0 64)).canWrite (addr + 8#64) 8 = true := by
    rwa [canWrite_congr_perm (perm_write64 m addr · (v.extractLsb' 0 64))]
  unfold Mem.write128
  exact keepsFrozen_trans hk0 (keepsFrozen_write64_of_canWrite (v.extractLsb' 64 64) h88')

theorem keepsFrozen_writeBytes_of_canWrite {m : Memory} {addr : BitVec 64} (bs : List (BitVec 8))
    (hcw : m.canWrite addr bs.length = true) : m.KeepsFrozen (m.writeBytes addr bs) := by
  induction bs generalizing m addr with
  | nil => exact keepsFrozen_refl m
  | cons b bs ih =>
    simp only [List.length_cons, Mem.writeBytes] at hcw ⊢
    have h1 : m.canWrite addr 1 = true := canWrite_mono (by omega) hcw
    have hrest : m.canWrite (addr + 1#64) bs.length = true :=
      (canWrite_split (show m.canWrite addr (1 + bs.length) = true from by
        rwa [Nat.add_comm 1 bs.length])).2
    exact keepsFrozen_trans (keepsFrozen_write8_of_canWrite b h1)
      (ih (canWrite_write8_preserves b hrest))

private theorem keepsFrozen_of_cells_eq {m m' : Memory}
    (h : ∀ a, m.Frozen a → m'.cells a = m.cells a) : m.KeepsFrozen m' := fun a hf => by
  have hc := h a hf
  exact ⟨by simp [Mem.read8, hc], by simp [Mem.perm, hc], by simp [Mem.vmMeta, hc]⟩

theorem keepsFrozen_mapZero (m : Memory) (base : BitVec 64) (len : Nat) :
    m.KeepsFrozen (m.mapZero base len) := keepsFrozen_of_cells_eq fun a hf => by
  unfold Mem.Frozen at hf
  have hmp : (m.perm a).mapped = true := by
    cases hp : m.perm a with
    | none => rw [hp] at hf; cases hf
    | some _ => rfl
  simp only [Mem.mapZero, hmp, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem keepsFrozen_unmapNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    m.KeepsFrozen (m.unmapNonFrozen base len) := keepsFrozen_of_cells_eq fun a hf => by
  unfold Mem.Frozen at hf
  simp only [Mem.unmapNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem keepsFrozen_setPermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm) :
    m.KeepsFrozen (m.setPermNonFrozen base len p) := keepsFrozen_of_cells_eq fun a hf => by
  unfold Mem.Frozen at hf
  simp only [Mem.setPermNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem keepsFrozen_zeroNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    m.KeepsFrozen (m.zeroNonFrozen base len) := keepsFrozen_of_cells_eq fun a hf => by
  unfold Mem.Frozen at hf
  simp only [Mem.zeroNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem keepsFrozen_madvFreeNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    m.KeepsFrozen (m.madvFreeNonFrozen base len) := keepsFrozen_of_cells_eq fun a hf => by
  unfold Mem.Frozen at hf
  simp only [Mem.madvFreeNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte]

theorem keepsFrozen_remapRw (m : Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    m.KeepsFrozen (m.remapRw oldBase oldSize newBase newSize) := keepsFrozen_of_cells_eq fun a hf => by
  unfold Mem.Frozen at hf
  simp only [Mem.remapRw, hf, ↓reduceIte]

theorem FastMem.keepsFrozen_write8_of_canWrite {fm : FastMem} {addr : BitVec 64} (v : BitVec 8)
    (hcw : fm.toMem.canWrite addr 1 = true) :
    fm.toMem.KeepsFrozen (fm.write8 addr v).toMem := by
  rw [FastMem.toMem_write8]; exact FastExec.keepsFrozen_write8_of_canWrite v hcw

theorem FastMem.keepsFrozen_write16_of_canWrite {fm : FastMem} {addr : BitVec 64} (v : BitVec 16)
    (hcw : fm.toMem.canWrite addr 2 = true) :
    fm.toMem.KeepsFrozen (fm.write16 addr v).toMem := by
  rw [FastMem.toMem_write16]; exact FastExec.keepsFrozen_write16_of_canWrite v hcw

theorem FastMem.keepsFrozen_write32_of_canWrite {fm : FastMem} {addr : BitVec 64} (v : BitVec 32)
    (hcw : fm.toMem.canWrite addr 4 = true) :
    fm.toMem.KeepsFrozen (fm.write32 addr v).toMem := by
  rw [FastMem.toMem_write32]; exact FastExec.keepsFrozen_write32_of_canWrite v hcw

theorem FastMem.keepsFrozen_write64_of_canWrite {fm : FastMem} {addr : BitVec 64} (v : BitVec 64)
    (hcw : fm.toMem.canWrite addr 8 = true) :
    fm.toMem.KeepsFrozen (fm.write64 addr v).toMem := by
  rw [FastMem.toMem_write64]; exact FastExec.keepsFrozen_write64_of_canWrite v hcw

theorem FastMem.keepsFrozen_write128_of_canWrite {fm : FastMem} {addr : BitVec 64} (v : BitVec 128)
    (hcw : fm.toMem.canWrite addr 16 = true) :
    fm.toMem.KeepsFrozen (fm.write128 addr v).toMem := by
  rw [FastMem.toMem_write128]; exact FastExec.keepsFrozen_write128_of_canWrite v hcw

theorem FastMem.keepsFrozen_writeBytesTree_of_canWrite {fm : FastMem} {addr : BitVec 64}
    (bs : List (BitVec 8)) (tree : ByteTree) (hmatch : tree.Matches bs)
    (hcw : fm.toMem.canWrite addr bs.length = true) :
    fm.toMem.KeepsFrozen (fm.writeBytesTree addr bs tree hmatch).toMem := by
  rw [FastMem.toMem_writeBytesTree]; exact FastExec.keepsFrozen_writeBytes_of_canWrite bs hcw

theorem FastMem.keepsFrozen_writeBytes_of_canWrite {fm : FastMem} {addr : BitVec 64}
    (bs : List (BitVec 8)) (hcw : fm.toMem.canWrite addr bs.length = true) :
    fm.toMem.KeepsFrozen (fm.writeBytes addr bs).toMem := by
  rw [FastMem.toMem_writeBytes]; exact FastExec.keepsFrozen_writeBytes_of_canWrite bs hcw

theorem FastMem.keepsFrozen_vmaOp (fm : FastMem) (op : VmaLayer) :
    fm.toMem.KeepsFrozen (FastMem.vmaOp fm op .none).toMem := by
  cases op with
  | mapZero base len perm anon =>
    rw [FastMem.toMem_vmaOp_mapZero]
    refine keepsFrozen_of_cells_eq fun a hf => ?_
    unfold Mem.Frozen at hf
    have hmp : (fm.toMem.perm a).mapped = true := by
      cases hp : fm.toMem.perm a with
      | none => rw [hp] at hf; cases hf
      | some _ => rfl
    simp only [hmp, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | unmapNonFrozen base len =>
    rw [FastMem.toMem_vmaOp_unmapNonFrozen]; exact FastExec.keepsFrozen_unmapNonFrozen fm.toMem base len
  | setPermNonFrozen base len perm =>
    rw [FastMem.toMem_vmaOp_setPermNonFrozen]; exact FastExec.keepsFrozen_setPermNonFrozen fm.toMem base len perm
  | zeroNonFrozen base len =>
    rw [FastMem.toMem_vmaOp_zeroNonFrozen]; exact FastExec.keepsFrozen_zeroNonFrozen fm.toMem base len
  | madvFreeNonFrozen base len =>
    rw [FastMem.toMem_vmaOp_madvFreeNonFrozen]; exact FastExec.keepsFrozen_madvFreeNonFrozen fm.toMem base len
  | remapRw ob ol nb nl =>
    rw [FastMem.toMem_vmaOp_remapRw]; exact FastExec.keepsFrozen_remapRw fm.toMem ob ol nb nl
  | writeBlock base len bs tree hmatch =>
    refine keepsFrozen_of_cells_eq fun a hf => ?_
    unfold Mem.Frozen at hf
    rw [← fm.perm_eq, FastMem.perm] at hf
    simp only [FastMem.toMem, FastMem.lookup, DirtyMap.get?_none, applyWriteBlockCell, hf,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem FastMem.keepsFrozen_pushVmaOp (fm : FastMem) (op : VmaLayer) :
    fm.toMem.KeepsFrozen (fm.pushVmaOp op).toMem := by
  rw [FastMem.toMem_pushVmaOp]; exact FastMem.keepsFrozen_vmaOp fm op

theorem FastMem.keepsFrozen_mapZero (fm : FastMem) (base : BitVec 64) (len : Nat)
    (perm : Perm := Perm.rw) (anon : Bool := true) :
    fm.toMem.KeepsFrozen (fm.mapZero base len perm anon).toMem :=
  fm.keepsFrozen_pushVmaOp (.mapZero base len perm anon)

theorem FastMem.keepsFrozen_unmapNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    fm.toMem.KeepsFrozen (fm.unmapNonFrozen base len).toMem :=
  fm.keepsFrozen_pushVmaOp (.unmapNonFrozen base len)

theorem FastMem.keepsFrozen_setPermNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat)
    (perm : Perm) :
    fm.toMem.KeepsFrozen (fm.setPermNonFrozen base len perm).toMem :=
  fm.keepsFrozen_pushVmaOp (.setPermNonFrozen base len perm)

theorem FastMem.keepsFrozen_zeroNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    fm.toMem.KeepsFrozen (fm.zeroNonFrozen base len).toMem :=
  fm.keepsFrozen_pushVmaOp (.zeroNonFrozen base len)

theorem FastMem.keepsFrozen_madvFreeNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) :
    fm.toMem.KeepsFrozen (fm.madvFreeNonFrozen base len).toMem :=
  fm.keepsFrozen_pushVmaOp (.madvFreeNonFrozen base len)

theorem FastMem.keepsFrozen_remapRw (fm : FastMem) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    fm.toMem.KeepsFrozen (fm.remapRw oldBase oldSize newBase newSize).toMem :=
  fm.keepsFrozen_pushVmaOp (.remapRw oldBase oldSize newBase newSize)

private theorem allPerm_execFrozen_props {m : Memory} {a : BitVec 64} {n : Nat}
    (h : m.allPerm (fun p => p.x && !p.w) a n = true) :
    m.canExec a n = true ∧ ∀ k < n, m.Frozen (a + BitVec.ofNat 64 k) := by
  induction n generalizing a with
  | zero => exact ⟨rfl, fun _ hk => by omega⟩
  | succ n ih =>
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    have ⟨hExecRest, hFrRest⟩ := ih h.2
    have h0 : (m.perm a).x = true ∧ (m.perm a).frozen = true := by
      cases hp : m.perm a with
      | none => rw [hp] at h; cases h.1.1
      | some p =>
        rw [hp] at h
        refine ⟨h.1.1, ?_⟩
        simp only [Option.frozen, Perm.frozen, h.1.1, h.1.2, Bool.or_true, Bool.and_self]
    refine ⟨?_, ?_⟩
    · simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true]
      exact ⟨h0.1, hExecRest⟩
    · intro k hk
      cases k with
      | zero => simpa [Mem.Frozen] using h0.2
      | succ k' =>
        have hadd : a + 1#64 + BitVec.ofNat 64 k' = a + BitVec.ofNat 64 (k' + 1) := by
          have h1 := bv64_add_ofNat_add a 1 k'
          rwa [Nat.add_comm 1 k'] at h1
        rw [← hadd]
        exact hFrRest k' (by omega)

theorem FastMem.read32Exec?_eq_some {fm : FastMem} {a : BitVec 64} {w : BitVec 32}
    (h : fm.read32Exec? a = some w) :
    fm.toMem.canExec a 4 = true ∧
    (∀ k < 4, fm.toMem.Frozen (a + BitVec.ofNat 64 k)) ∧
    w = fm.toMem.read32 a := by
  unfold FastMem.read32Exec? at h
  split at h
  · rename_i hex
    injection h with hw; subst hw
    rw [fm.canExecFrozen_eq] at hex
    have ⟨hExec, hFr⟩ := allPerm_execFrozen_props hex
    exact ⟨hExec, hFr, fm.read32_eq a⟩
  · cases h

theorem FastMem.fastRead32Exec?_eq_some {fm : FastMem} (hs : fm.PermSound)
    {a : BitVec 64} {w : BitVec 32} (h : fm.fastRead32Exec? a = some w) :
    fm.toMem.canExec a 4 = true ∧
    (∀ k < 4, fm.toMem.Frozen (a + BitVec.ofNat 64 k)) ∧
    w = fm.toMem.read32 a := by
  rw [fm.fastRead32Exec?_eq hs] at h
  exact fm.read32Exec?_eq_some h

theorem keepsFrozen_read32_of_execFrozen {m m' : Memory} (hkf : m.KeepsFrozen m')
    {a : BitVec 64} (hex : m.allPerm (fun p => p.x && !p.w) a 4 = true) :
    m'.canExec a 4 = true ∧
    (∀ k < 4, m'.Frozen (a + BitVec.ofNat 64 k)) ∧
    m'.read32 a = m.read32 a := by
  have ⟨hExec, hFr⟩ := allPerm_execFrozen_props hex
  have hk0 := hkf (a + 0#64) (hFr 0 (by omega))
  have hk1 := hkf (a + 1#64) (hFr 1 (by omega))
  have hk2 := hkf (a + 2#64) (hFr 2 (by omega))
  have hk3 := hkf (a + 3#64) (hFr 3 (by omega))
  have ha0 : a + 0#64 = a := BitVec.add_zero a
  have ha12 : a + 1#64 + 1#64 = a + 2#64 := by rw [BitVec.add_assoc]; rfl
  have ha23 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [Mem.canExec, Mem.allPerm, ha12, ha23] at hExec ⊢
    rw [ha0] at hk0
    rw [hk0.2.1, hk1.2.1, hk2.2.1, hk3.2.1]
    exact hExec
  · intro k hk
    have hfk := hFr k hk
    have hkk := hkf (a + BitVec.ofNat 64 k) hfk
    unfold Mem.Frozen at hfk ⊢
    rw [hkk.2.1]; exact hfk
  · simp only [Mem.read32, hk0.1, hk1.1, hk2.1, hk3.1]

theorem FastMem.write8?_eq_some {fm fm' : FastMem} {addr : BitVec 64} {val : BitVec 8}
    (h : fm.write8? addr val = some fm') :
    fm.toMem.canWrite addr 1 = true ∧
    fm'.toMem = fm.toMem.write8 addr val ∧
    fm.toMem.KeepsFrozen fm'.toMem := by
  rw [fm.write8?_eq] at h
  split at h
  · rename_i hcw
    injection h with heq; subst heq
    exact ⟨hcw, fm.toMem_write8 addr val, fm.keepsFrozen_write8_of_canWrite val hcw⟩
  · cases h

theorem FastMem.write16?_eq_some {fm fm' : FastMem} {addr : BitVec 64} {val : BitVec 16}
    (h : fm.write16? addr val = some fm') :
    fm.toMem.canWrite addr 2 = true ∧
    fm'.toMem = fm.toMem.write16 addr val ∧
    fm.toMem.KeepsFrozen fm'.toMem := by
  rw [fm.write16?_eq] at h
  split at h
  · rename_i hcw
    injection h with heq; subst heq
    exact ⟨hcw, fm.toMem_write16 addr val, fm.keepsFrozen_write16_of_canWrite val hcw⟩
  · cases h

theorem FastMem.write32?_eq_some {fm fm' : FastMem} {addr : BitVec 64} {val : BitVec 32}
    (h : fm.write32? addr val = some fm') :
    fm.toMem.canWrite addr 4 = true ∧
    fm'.toMem = fm.toMem.write32 addr val ∧
    fm.toMem.KeepsFrozen fm'.toMem := by
  rw [fm.write32?_eq] at h
  split at h
  · rename_i hcw
    injection h with heq; subst heq
    exact ⟨hcw, fm.toMem_write32 addr val, fm.keepsFrozen_write32_of_canWrite val hcw⟩
  · cases h

theorem FastMem.write64?_eq_some {fm fm' : FastMem} {addr : BitVec 64} {val : BitVec 64}
    (h : fm.write64? addr val = some fm') :
    fm.toMem.canWrite addr 8 = true ∧
    fm'.toMem = fm.toMem.write64 addr val ∧
    fm.toMem.KeepsFrozen fm'.toMem := by
  rw [fm.write64?_eq] at h
  split at h
  · rename_i hcw
    injection h with heq; subst heq
    exact ⟨hcw, fm.toMem_write64 addr val, fm.keepsFrozen_write64_of_canWrite val hcw⟩
  · cases h

theorem FastMem.write128?_eq_some {fm fm' : FastMem} {addr : BitVec 64} {val : BitVec 128}
    (h : fm.write128? addr val = some fm') :
    fm.toMem.canWrite addr 16 = true ∧
    fm'.toMem = fm.toMem.write128 addr val ∧
    fm.toMem.KeepsFrozen fm'.toMem := by
  rw [fm.write128?_eq] at h
  split at h
  · rename_i hcw
    injection h with heq; subst heq
    exact ⟨hcw, fm.toMem_write128 addr val, fm.keepsFrozen_write128_of_canWrite val hcw⟩
  · cases h

theorem FastMem.writeBytes?_eq_some {fm fm' : FastMem} {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : fm.writeBytes? addr bs = some fm') :
    fm.toMem.canWrite addr bs.length = true ∧
    fm'.toMem = fm.toMem.writeBytes addr bs ∧
    fm.toMem.KeepsFrozen fm'.toMem := by
  rw [fm.writeBytes?_eq] at h
  split at h
  · rename_i hcw
    injection h with heq; subst heq
    exact ⟨hcw, fm.toMem_writeBytes addr bs, fm.keepsFrozen_writeBytes_of_canWrite bs hcw⟩
  · cases h

/-! ## 12. `Agrees` Soundness Wrappers -/

theorem FastMem.write8_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (addr : BitVec 64) (val : BitVec 8) :
    (fm.write8 addr val).Agrees (m.write8 addr val) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_write8, h]

theorem FastMem.write16_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (addr : BitVec 64) (val : BitVec 16) :
    (fm.write16 addr val).Agrees (m.write16 addr val) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_write16, h]

theorem FastMem.write32_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (addr : BitVec 64) (val : BitVec 32) :
    (fm.write32 addr val).Agrees (m.write32 addr val) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_write32, h]

theorem FastMem.write64_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (addr : BitVec 64) (val : BitVec 64) :
    (fm.write64 addr val).Agrees (m.write64 addr val) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_write64, h]

theorem FastMem.write128_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (addr : BitVec 64) (val : BitVec 128) :
    (fm.write128 addr val).Agrees (m.write128 addr val) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_write128, h]

theorem FastMem.writeBytes_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    (fm.writeBytes addr bs).Agrees (m.writeBytes addr bs) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_writeBytes, h]

theorem FastMem.mapZeroRw_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) :
    (fm.mapZero base len Perm.rw true).Agrees (m.mapZero base len) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_mapZeroRw, h]

theorem FastMem.unmapNonFrozen_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) :
    (fm.unmapNonFrozen base len).Agrees (m.unmapNonFrozen base len) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_unmapNonFrozen, h]

theorem FastMem.setPermNonFrozen_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) (perm : Perm) :
    (fm.setPermNonFrozen base len perm).Agrees (m.setPermNonFrozen base len perm) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_setPermNonFrozen, h]

theorem FastMem.zeroNonFrozen_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) :
    (fm.zeroNonFrozen base len).Agrees (m.zeroNonFrozen base len) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_zeroNonFrozen, h]

theorem FastMem.madvFreeNonFrozen_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) :
    (fm.madvFreeNonFrozen base len).Agrees (m.madvFreeNonFrozen base len) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_madvFreeNonFrozen, h]

theorem FastMem.remapRw_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (oldBase : BitVec 64) (oldSize : Nat) (newBase : BitVec 64) (newSize : Nat) :
    (fm.remapRw oldBase oldSize newBase newSize).Agrees
      (m.remapRw oldBase oldSize newBase newSize) := by
  rw [FastMem.agrees_iff_toMem_eq] at h ⊢
  rw [FastMem.toMem_remapRw, h]

end ProofLib.Core.FastExec

end
