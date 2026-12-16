/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.FastExec.Data
public import AsmCore.Memory
public import AsmCore.Syscalls.Mm.Mmap

/-!
# ISA-Agnostic Byte-Granular Provenance, Relocatable `mmap`, & $O(1)$ Tag Overlay

- **Layer / Role**: ISA-agnostic fast-execution foundation (`ProofLibFastExecCore`, `Role::Proof`,
  importing only `ProofLib.Core.FastExec.Data` and `AsmCore.*` — zero ISA-specific or `Iris`
  dependencies).
- **Purpose & Key Exports**:
  1. **Shadow `mmap` Address Space, Region Table, & Pigeonhole Placement Existence**:
     - Disjoint shadow-address constants (`SHADOW_MMAP_BASE`, `SHADOW_MMAP_STRIDE`,
       `MAX_MMAP_REGIONS`, `MAX_MMAP_LEN`, `shadowBaseOfId`) and arithmetic/disjointness lemmas.
     - Relocatable region metadata (`MmapRegion`, `lookupMmapRegion`, `deactivateMmapRegion`,
       `setMmapRegionPerm`, `noActiveMmaps`, `activeMmapCount`, `activeMmapTotalLen`), resolved
       addresses (`ResolvedAddr`, `resolveShadowAddr`), and placement invariants (`MmapsWellFormed`,
       `MmapPlacementOk`, `InActiveMmap`).
     - Pigeonhole non-OOM existence (`exists_validMmapAddr_of_pigeonhole`) producing a page-aligned
       `AsmCore.ValidMmapAddr` witness disjoint from all active regions and static bounds.
  2. **Byte-Granular Register & Vector Provenance Tags**:
     - `ByteTag`, `ByteTag8`, `RegTag`, and `VRegTag` tracking concrete values, unknown/uninitialized
       bytes, and relocatable `mmap` pointer bytes (`ρ id + off`), with strictness helpers and
       canonicalization.
     - Agreement relations (`ByteTag.agrees`, `ByteTag8.agrees`, `RegTag.agrees`, `VRegTag.agrees`)
       and soundness theorems for pointer arithmetic (`addOff`, `subOff`, `add`, `sub`), low-12-bit
       page-invariant operations (`andLow12`, `andAlignLow12`, `andImm`, `orLow12`, `xorLow12`),
       32-bit truncation and lo32/hi32 split-recombine (`trunc32`, `lo32`, `hi32`, `shl32`,
       `combineLoHi32`), tagged pointer resolution (`resolveTaggedPtr`), and placement-map
       extension (`idsLt`).
  3. **$O(1)$-Range-Stamp Memory Tag Overlay (`PartialMemTags`)**:
     - Layered `MemTagLayer` (`uninitRange`, `clearRange`, `snapshot`) + sparse `DirtyMap ByteTag`
       top layer supporting $O(1)$ multi-megabyte range stamps (`markUninitRange`, `clearRange`) and
       $O(1)$ point updates (`set`), with zero allocation on concrete-only paths.
     - Multi-byte accessors (`get1`/`get2`/`get4`/`get8`/`get16`, `getReg1`/`getReg2`/`getReg4`/
       `getReg8`, `set2`/`set4`/`set8`/`set16`, `isRangeAllConc`), exact lookup laws, and
       1/2/4/8/16-byte memory read/write agreement round-trip theorems against `AsmCore.Mem`.
-/

set_option autoImplicit false

universe u

public section

namespace ProofLib.Core.FastExec

open AsmCore

/-! ## 1. Shadow `mmap` Constants, Region Table, Address Resolution, & Pigeonhole Existence -/

/-- Base shadow virtual address for relocatable anonymous `mmap` regions (`2 ^ 49`, strictly above
    48-bit user VA limits). -/
@[expose] def SHADOW_MMAP_BASE : Nat := 2 ^ 49

/-- Stride between consecutive shadow `mmap` region slots (`2 ^ 29 = 512 MiB`, strictly larger than
    `MAX_MMAP_LEN = 256 MiB`, leaving a `256 MiB` guard gap between adjacent regions). -/
@[expose] def SHADOW_MMAP_STRIDE : Nat := 2 ^ 29

/-- Maximum number of tracked relocatable `mmap` region IDs (`1024`). -/
@[expose] def MAX_MMAP_REGIONS : Nat := 1024

/-- Maximum length of a single relocatable `mmap` region (`2 ^ 28 = 256 MiB`). -/
@[expose] def MAX_MMAP_LEN : Nat := 2 ^ 28

/-- Canonical shadow base address assigned to relocatable `mmap` region `id`. -/
@[expose] def shadowBaseOfId (id : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE)

theorem shadowBaseOfId_toNat {id : Nat} (hid : id < MAX_MMAP_REGIONS) :
    (shadowBaseOfId id).toNat = SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE := by
  unfold shadowBaseOfId SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE
  unfold MAX_MMAP_REGIONS at hid
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

theorem shadowBaseOfId_ge_base {id : Nat} (hid : id < MAX_MMAP_REGIONS) :
    SHADOW_MMAP_BASE ≤ (shadowBaseOfId id).toNat := by
  rw [shadowBaseOfId_toNat hid]
  exact Nat.le_add_right _ _

theorem shadowBaseOfId_ge_userVaLimit {userVaLimit id : Nat}
    (hlim : userVaLimit ≤ SHADOW_MMAP_BASE) (hid : id < MAX_MMAP_REGIONS) :
    userVaLimit ≤ (shadowBaseOfId id).toNat :=
  Nat.le_trans hlim (shadowBaseOfId_ge_base hid)

theorem shadowBaseOfId_mod_page {id : Nat} (hid : id < MAX_MMAP_REGIONS) :
    (shadowBaseOfId id).toNat % PAGE_SIZE = 0 := by
  rw [shadowBaseOfId_toNat hid]
  unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE PAGE_SIZE
  omega

theorem shadowBaseOfId_add_toNat {id off : Nat}
    (hid : id < MAX_MMAP_REGIONS) (hoff : off ≤ MAX_MMAP_LEN) :
    (shadowBaseOfId id + BitVec.ofNat 64 off).toNat = (shadowBaseOfId id).toNat + off := by
  rw [BitVec.toNat_add, shadowBaseOfId_toNat hid, BitVec.toNat_ofNat]
  unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE
  unfold MAX_MMAP_REGIONS at hid
  unfold MAX_MMAP_LEN at hoff
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem shadowBaseOfId_add_bv_toNat {id : Nat} {off : BitVec 64}
    (hid : id < MAX_MMAP_REGIONS) (hoff : off.toNat ≤ MAX_MMAP_LEN) :
    (shadowBaseOfId id + off).toNat = (shadowBaseOfId id).toNat + off.toNat := by
  rw [BitVec.toNat_add, shadowBaseOfId_toNat hid]
  unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE
  unfold MAX_MMAP_REGIONS at hid
  unfold MAX_MMAP_LEN at hoff
  rw [Nat.mod_eq_of_lt (by omega)]

theorem shadowBaseOfId_disjoint {id1 id2 off1 off2 : Nat}
    (h1 : id1 < MAX_MMAP_REGIONS) (h2 : id2 < MAX_MMAP_REGIONS)
    (ho1 : off1 ≤ MAX_MMAP_LEN) (ho2 : off2 ≤ MAX_MMAP_LEN)
    (hne : id1 ≠ id2) :
    (shadowBaseOfId id1).toNat + off1 ≠ (shadowBaseOfId id2).toNat + off2 := by
  rw [shadowBaseOfId_toNat h1, shadowBaseOfId_toNat h2]
  unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE
  unfold MAX_MMAP_LEN at ho1 ho2
  intro heq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : (id1 + 1) * 2 ^ 29 ≤ id2 * 2 ^ 29 := Nat.mul_le_mul_right _ hlt
    omega
  · have hmul : (id2 + 1) * 2 ^ 29 ≤ id1 * 2 ^ 29 := Nat.mul_le_mul_right _ hgt
    omega

theorem shadowBaseOfId_add_ne {id1 id2 off1 off2 : Nat}
    (h1 : id1 < MAX_MMAP_REGIONS) (h2 : id2 < MAX_MMAP_REGIONS)
    (ho1 : off1 ≤ MAX_MMAP_LEN) (ho2 : off2 ≤ MAX_MMAP_LEN)
    (hne : id1 ≠ id2) :
    shadowBaseOfId id1 + BitVec.ofNat 64 off1 ≠ shadowBaseOfId id2 + BitVec.ofNat 64 off2 := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [shadowBaseOfId_add_toNat h1 ho1, shadowBaseOfId_add_toNat h2 ho2] at hnat
  exact shadowBaseOfId_disjoint h1 h2 ho1 ho2 hne hnat

theorem shadowBaseOfId_add_ge_userVaLimit {userVaLimit id off : Nat}
    (hlim : userVaLimit ≤ SHADOW_MMAP_BASE)
    (hid : id < MAX_MMAP_REGIONS) (hoff : off ≤ MAX_MMAP_LEN) :
    userVaLimit ≤ (shadowBaseOfId id + BitVec.ofNat 64 off).toNat := by
  rw [shadowBaseOfId_add_toNat hid hoff]
  have hb := shadowBaseOfId_ge_userVaLimit hlim hid
  omega

/-- Metadata for a single tracked relocatable anonymous `mmap` region. -/
structure MmapRegion where
  id     : Nat
  len    : Nat
  active : Bool := true
  perm   : Perm := Perm.rw
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for MmapRegion
end

namespace MmapRegion

/-- Shadow base address of `r`. -/
@[expose, inline] def shadowBase (r : MmapRegion) : BitVec 64 :=
  shadowBaseOfId r.id

/-- Check whether byte range `[off, off + accessLen)` lies within active region `r`. -/
@[expose, inline] def containsOff (r : MmapRegion) (off : BitVec 64) (accessLen : Nat) : Bool :=
  r.active && decide (off.toNat + accessLen ≤ r.len)

/-- Check whether byte offset `off` lies within active region `r`. -/
@[expose, inline] def containsByte (r : MmapRegion) (off : Nat) : Bool :=
  r.active && decide (off < r.len)

/-- Well-formedness of a single `MmapRegion` entry. -/
@[expose] def Valid (r : MmapRegion) : Prop :=
  r.id < MAX_MMAP_REGIONS ∧ 0 < r.len ∧ r.len % PAGE_SIZE = 0 ∧ r.len ≤ MAX_MMAP_LEN

end MmapRegion

/-- Look up the first `MmapRegion` with identifier `id`. -/
@[expose] def lookupMmapRegion : List MmapRegion → Nat → Option MmapRegion
  | [], _ => none
  | r :: rest, id => if r.id == id then some r else lookupMmapRegion rest id

/-- Mark any `MmapRegion` matching `id` as inactive (`active := false`). -/
@[expose] def deactivateMmapRegion : List MmapRegion → Nat → List MmapRegion
  | [], _ => []
  | r :: rest, id =>
    if r.id == id then { r with active := false } :: deactivateMmapRegion rest id
    else r :: deactivateMmapRegion rest id

/-- Update the architectural protection bits `perm` of any `MmapRegion` matching `id`. -/
@[expose] def setMmapRegionPerm (p : Perm) : List MmapRegion → Nat → List MmapRegion
  | [], _ => []
  | r :: rest, id =>
    if r.id == id then { r with perm := p } :: setMmapRegionPerm p rest id
    else r :: setMmapRegionPerm p rest id

/-- True when no region in `mmaps` is currently active. -/
@[expose] def noActiveMmaps : List MmapRegion → Bool
  | [] => true
  | r :: rest => !r.active && noActiveMmaps rest

/-- Number of active regions in `mmaps`. -/
@[expose] def activeMmapCount : List MmapRegion → Nat
  | [] => 0
  | r :: rest => (if r.active then 1 else 0) + activeMmapCount rest

/-- Sum of lengths of all active regions in `mmaps`. -/
@[expose] def activeMmapTotalLen : List MmapRegion → Nat
  | [] => 0
  | r :: rest => (if r.active then r.len else 0) + activeMmapTotalLen rest

theorem lookupMmapRegion_mem {mmaps : List MmapRegion} {id : Nat} {r : MmapRegion}
    (h : lookupMmapRegion mmaps id = some r) : r ∈ mmaps ∧ r.id = id := by
  induction mmaps with
  | nil => simp [lookupMmapRegion] at h
  | cons hd tl ih =>
    unfold lookupMmapRegion at h
    cases heq : (hd.id == id)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hmem, hid⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hid⟩
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, beq_iff_eq.mp heq⟩

theorem lookupMmapRegion_of_mem_pairwise {mmaps : List MmapRegion}
    (hpw : List.Pairwise (fun r1 r2 => r1.id ≠ r2.id) mmaps)
    {r : MmapRegion} (hmem : r ∈ mmaps) :
    lookupMmapRegion mmaps r.id = some r := by
  induction mmaps with
  | nil => nomatch hmem
  | cons hd tl ih =>
    obtain ⟨hneq, htl⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [lookupMmapRegion]
    · have hne : hd.id ≠ r.id := hneq r hmem'
      simp only [lookupMmapRegion, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      exact ih htl hmem'

theorem noActiveMmaps_iff (mmaps : List MmapRegion) :
    noActiveMmaps mmaps = true ↔ ∀ r ∈ mmaps, r.active = false := by
  induction mmaps with
  | nil => simp [noActiveMmaps]
  | cons hd tl ih =>
    simp only [noActiveMmaps, Bool.and_eq_true, Bool.not_eq_true', List.mem_cons, forall_eq_or_imp]
    rw [ih]

theorem activeMmapCount_le_length (mmaps : List MmapRegion) :
    activeMmapCount mmaps ≤ mmaps.length := by
  induction mmaps with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [activeMmapCount, List.length_cons]
    cases hd.active <;> simp <;> omega

theorem activeMmapTotalLen_le_mul {mmaps : List MmapRegion} {bound : Nat}
    (h : ∀ r ∈ mmaps, r.active = true → r.len ≤ bound) :
    activeMmapTotalLen mmaps ≤ activeMmapCount mmaps * bound := by
  induction mmaps with
  | nil => simp [activeMmapTotalLen, activeMmapCount]
  | cons hd tl ih =>
    have ihtl := ih fun r hr hact => h r (List.mem_cons_of_mem _ hr) hact
    simp only [activeMmapTotalLen, activeMmapCount]
    cases hact : hd.active
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ihtl
    · simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
      have hhd := h hd List.mem_cons_self hact
      omega

theorem mem_deactivateMmapRegion_iff {mmaps : List MmapRegion} {id : Nat} {r' : MmapRegion} :
    r' ∈ deactivateMmapRegion mmaps id ↔
      ∃ r ∈ mmaps, r' = if r.id == id then { r with active := false } else r := by
  induction mmaps with
  | nil => simp [deactivateMmapRegion]
  | cons hd tl ih =>
    simp only [deactivateMmapRegion]
    cases heq : (hd.id == id)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨r, hr, hreq⟩)
        · exact ⟨hd, Or.inl rfl, by rw [heq]; simpa using h⟩
        · exact ⟨r, Or.inr hr, hreq⟩
      · rintro ⟨r, rfl | hr, hreq⟩
        · left; simpa [heq] using hreq
        · right; exact ⟨r, hr, hreq⟩
    · simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨r, hr, hreq⟩)
        · exact ⟨hd, Or.inl rfl, by rw [heq]; simpa using h⟩
        · exact ⟨r, Or.inr hr, hreq⟩
      · rintro ⟨r, rfl | hr, hreq⟩
        · left; simpa [heq] using hreq
        · right; exact ⟨r, hr, hreq⟩

theorem mem_setMmapRegionPerm_iff {p : Perm} {mmaps : List MmapRegion} {id : Nat} {r' : MmapRegion} :
    r' ∈ setMmapRegionPerm p mmaps id ↔
      ∃ r ∈ mmaps, r' = if r.id == id then { r with perm := p } else r := by
  induction mmaps with
  | nil => simp [setMmapRegionPerm]
  | cons hd tl ih =>
    simp only [setMmapRegionPerm]
    cases heq : (hd.id == id)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨r, hr, hreq⟩)
        · exact ⟨hd, Or.inl rfl, by rw [heq]; simpa using h⟩
        · exact ⟨r, Or.inr hr, hreq⟩
      · rintro ⟨r, rfl | hr, hreq⟩
        · left; simpa [heq] using hreq
        · right; exact ⟨r, hr, hreq⟩
    · simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨r, hr, hreq⟩)
        · exact ⟨hd, Or.inl rfl, by rw [heq]; simpa using h⟩
        · exact ⟨r, Or.inr hr, hreq⟩
      · rintro ⟨r, rfl | hr, hreq⟩
        · left; simpa [heq] using hreq
        · right; exact ⟨r, hr, hreq⟩

/-- Result of resolving a virtual address against static user space or an active relocatable
    `mmap` region. -/
inductive ResolvedAddr where
  | static (addr : BitVec 64)
  | rel (id : Nat) (off : BitVec 64) (shadowAddr : BitVec 64)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for ResolvedAddr
end

namespace ResolvedAddr

/-- Concrete shadow address corresponding to `ra`. -/
@[expose] def shadowEa : ResolvedAddr → BitVec 64
  | .static a => a
  | .rel _ _ sa => sa

/-- Actual target virtual address under dynamic placement map `ρ`. -/
@[expose] def realEa (ρ : Nat → BitVec 64) : ResolvedAddr → BitVec 64
  | .static a => a
  | .rel id off _ => ρ id + off

/-- True when `ra` targets a static (non-relocatable) address. -/
@[expose] def isStatic : ResolvedAddr → Bool
  | .static _ => true
  | .rel _ _ _ => false

/-- Helper checking whether an optional looked-up `MmapRegion` contains `[off, off + len)`. -/
@[expose] def optRegionContainsOff (off : BitVec 64) (len : Nat) : Option MmapRegion → Bool
  | none => false
  | some r => r.containsOff off len

/-- Check whether an access of `len` bytes at `ra` stays within `userVaLimit` (for static
    addresses) or within its active `MmapRegion` (for relocatable addresses). -/
@[expose] def inBounds (userVaLimit : Nat) (mmaps : List MmapRegion) (len : Nat) :
    ResolvedAddr → Bool
  | .static a => decide (a.toNat < userVaLimit ∧ a.toNat + len ≤ userVaLimit)
  | .rel id off _ => optRegionContainsOff off len (lookupMmapRegion mmaps id)

end ResolvedAddr

/-- Helper constructing `some (.rel id off shadowAddr)` when `rOpt` is an active region covering
    `[offNat, offNat + len)`. -/
@[expose] def resolveShadowOptRegion (id offNat len : Nat) (shadowAddr : BitVec 64) :
    Option MmapRegion → Option ResolvedAddr
  | none => none
  | some r =>
    if r.active && decide (offNat + len ≤ r.len) then
      some (.rel id (BitVec.ofNat 64 offNat) shadowAddr)
    else none

/-- Resolve a concrete shadow address `shadowAddr` for an access of `len` bytes into either a static
    address in `[0, userVaLimit)` or an active relocatable `mmap` region above `SHADOW_MMAP_BASE`. -/
@[expose] def resolveShadowAddr (userVaLimit : Nat) (mmaps : List MmapRegion)
    (shadowAddr : BitVec 64) (len : Nat) : Option ResolvedAddr :=
  if shadowAddr.toNat < userVaLimit && decide (shadowAddr.toNat + len ≤ userVaLimit) then
    some (.static shadowAddr)
  else if SHADOW_MMAP_BASE ≤ shadowAddr.toNat then
    let delta := shadowAddr.toNat - SHADOW_MMAP_BASE
    let id := delta / SHADOW_MMAP_STRIDE
    let offNat := delta % SHADOW_MMAP_STRIDE
    if id < MAX_MMAP_REGIONS then
      resolveShadowOptRegion id offNat len shadowAddr (lookupMmapRegion mmaps id)
    else none
  else none

theorem resolveShadowAddr_shadowEa {userVaLimit len : Nat} {mmaps : List MmapRegion}
    {shadowAddr : BitVec 64} {ra : ResolvedAddr}
    (h : resolveShadowAddr userVaLimit mmaps shadowAddr len = some ra) :
    ra.shadowEa = shadowAddr := by
  unfold resolveShadowAddr at h
  split at h
  · injection h with h; subst h; rfl
  · split at h
    · dsimp only at h
      split at h
      · cases hlu : lookupMmapRegion mmaps
            ((shadowAddr.toNat - SHADOW_MMAP_BASE) / SHADOW_MMAP_STRIDE) with
        | none => simp [hlu, resolveShadowOptRegion] at h
        | some r =>
          simp only [hlu, resolveShadowOptRegion] at h
          split at h
          · injection h with h; subst h; rfl
          · contradiction
      · contradiction
    · contradiction

theorem resolveShadowAddr_static {userVaLimit len : Nat} {mmaps : List MmapRegion}
    {addr : BitVec 64}
    (hlt : addr.toNat < userVaLimit) (hbound : addr.toNat + len ≤ userVaLimit) :
    resolveShadowAddr userVaLimit mmaps addr len = some (.static addr) := by
  unfold resolveShadowAddr
  simp [hlt, hbound]

theorem resolveShadowAddr_rel {userVaLimit len : Nat} {mmaps : List MmapRegion}
    {r : MmapRegion} {off : BitVec 64}
    (hlim : userVaLimit ≤ SHADOW_MMAP_BASE)
    (hlu : lookupMmapRegion mmaps r.id = some r)
    (hact : r.active = true)
    (hid : r.id < MAX_MMAP_REGIONS)
    (hlen : r.len ≤ MAX_MMAP_LEN)
    (hoff : off.toNat + len ≤ r.len) :
    resolveShadowAddr userVaLimit mmaps (shadowBaseOfId r.id + off) len =
      some (.rel r.id off (shadowBaseOfId r.id + off)) := by
  have hoff_le : off.toNat ≤ MAX_MMAP_LEN := by omega
  have hsa : (shadowBaseOfId r.id + off).toNat =
      SHADOW_MMAP_BASE + r.id * SHADOW_MMAP_STRIDE + off.toNat := by
    rw [shadowBaseOfId_add_bv_toNat hid hoff_le, shadowBaseOfId_toNat hid]
  have hge_base : SHADOW_MMAP_BASE ≤ (shadowBaseOfId r.id + off).toNat := by omega
  have hnot_lt : ¬ ((shadowBaseOfId r.id + off).toNat < userVaLimit) := by omega
  have hdelta : (shadowBaseOfId r.id + off).toNat - SHADOW_MMAP_BASE =
      r.id * SHADOW_MMAP_STRIDE + off.toNat := by omega
  have hoff_lt_stride : off.toNat < SHADOW_MMAP_STRIDE := by
    unfold MAX_MMAP_LEN at hoff_le; unfold SHADOW_MMAP_STRIDE; omega
  have hstride_pos : 0 < SHADOW_MMAP_STRIDE := by unfold SHADOW_MMAP_STRIDE; omega
  have hdiv : (r.id * SHADOW_MMAP_STRIDE + off.toNat) / SHADOW_MMAP_STRIDE = r.id := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hstride_pos, Nat.div_eq_of_lt hoff_lt_stride,
      Nat.zero_add]
  have hmod : (r.id * SHADOW_MMAP_STRIDE + off.toNat) % SHADOW_MMAP_STRIDE = off.toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt_stride]
  have hbv_off : BitVec.ofNat 64 off.toNat = off := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off.isLt]
  unfold resolveShadowAddr
  simp only [hnot_lt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hge_base,
    hdelta, hdiv, hmod, hid, hlu, resolveShadowOptRegion, hact, hoff, decide_true, Bool.and_self,
    hbv_off]

/-- Predicate stating that `mmaps` has valid entries with pairwise distinct IDs. -/
@[expose] def MmapsWellFormed (mmaps : List MmapRegion) : Prop :=
  (∀ r ∈ mmaps, r.Valid) ∧ List.Pairwise (fun r1 r2 => r1.id ≠ r2.id) mmaps

/-- Address `a` falls inside active region `r` under placement map `ρ`. -/
@[expose] def InActiveMmap (ρ : Nat → BitVec 64) (r : MmapRegion) (a : BitVec 64) : Prop :=
  r.active = true ∧ (ρ r.id).toNat ≤ a.toNat ∧ a.toNat < (ρ r.id).toNat + r.len

/-- Placement invariant for dynamic relocatable `mmap` regions: the pigeonhole search window
    `[staticLoEnd, staticHiStart)` lies inside `[MMAP_MIN_ADDR, userVaLimit]`, and every active
    region `r` has positive page-aligned length `≤ MAX_MMAP_LEN`, page-aligned placement `ρ r.id`,
    lies inside `[MMAP_MIN_ADDR, userVaLimit]`, and is pairwise disjoint from every other active
    region. -/
@[expose] def MmapPlacementOk (userVaLimit staticLoEnd staticHiStart : Nat)
    (mmaps : List MmapRegion) (ρ : Nat → BitVec 64) : Prop :=
  MMAP_MIN_ADDR ≤ staticLoEnd ∧
  staticLoEnd ≤ staticHiStart ∧
  staticHiStart ≤ userVaLimit ∧
  userVaLimit ≤ 2 ^ 64 ∧
  (∀ r ∈ mmaps, r.active = true →
    0 < r.len ∧
    r.len % PAGE_SIZE = 0 ∧
    r.len ≤ MAX_MMAP_LEN ∧
    (ρ r.id).toNat % PAGE_SIZE = 0 ∧
    MMAP_MIN_ADDR ≤ (ρ r.id).toNat ∧
    (ρ r.id).toNat + r.len ≤ userVaLimit) ∧
  (∀ r1 ∈ mmaps, ∀ r2 ∈ mmaps,
    r1.active = true → r2.active = true → r1.id ≠ r2.id →
    (ρ r1.id).toNat + r1.len ≤ (ρ r2.id).toNat ∨
    (ρ r2.id).toNat + r2.len ≤ (ρ r1.id).toNat)

namespace MmapPlacementOk

theorem empty {userVaLimit staticLoEnd staticHiStart : Nat}
    (hmin : MMAP_MIN_ADDR ≤ staticLoEnd)
    (hlo : staticLoEnd ≤ staticHiStart)
    (hhi : staticHiStart ≤ userVaLimit)
    (hlim : userVaLimit ≤ 2 ^ 64)
    (ρ : Nat → BitVec 64) :
    MmapPlacementOk userVaLimit staticLoEnd staticHiStart [] ρ :=
  ⟨hmin, hlo, hhi, hlim, (fun _ hm _ => nomatch hm), (fun _ hm _ _ _ _ _ => nomatch hm)⟩

end MmapPlacementOk

/-! ### Pigeonhole `ValidMmapAddr` Existence -/

private def activeMmapIntervals (ρ : Nat → BitVec 64) : List MmapRegion → List (Nat × Nat)
  | [] => []
  | r :: rest =>
    if r.active then ((ρ r.id).toNat, r.len) :: activeMmapIntervals ρ rest
    else activeMmapIntervals ρ rest

private theorem activeMmapIntervals_length (ρ : Nat → BitVec 64) :
    ∀ mmaps : List MmapRegion, (activeMmapIntervals ρ mmaps).length = activeMmapCount mmaps
  | [] => rfl
  | r :: rest => by
    simp only [activeMmapIntervals, activeMmapCount]
    cases r.active
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact activeMmapIntervals_length ρ rest
    · simp only [↓reduceIte, List.length_cons, activeMmapIntervals_length ρ rest]
      omega

private theorem activeMmapIntervals_sum (ρ : Nat → BitVec 64) :
    ∀ mmaps : List MmapRegion,
      ((activeMmapIntervals ρ mmaps).map Prod.snd).sum = activeMmapTotalLen mmaps
  | [] => rfl
  | r :: rest => by
    simp only [activeMmapIntervals, activeMmapTotalLen]
    cases r.active
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact activeMmapIntervals_sum ρ rest
    · simp only [↓reduceIte, List.map_cons, List.sum_cons, activeMmapIntervals_sum ρ rest]

private theorem mem_activeMmapIntervals_iff (ρ : Nat → BitVec 64) (e : Nat × Nat) :
    ∀ mmaps : List MmapRegion,
      e ∈ activeMmapIntervals ρ mmaps ↔
        ∃ r ∈ mmaps, r.active = true ∧ e = ((ρ r.id).toNat, r.len)
  | [] => by simp [activeMmapIntervals]
  | r :: rest => by
    simp only [activeMmapIntervals]
    cases hact : r.active
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_activeMmapIntervals_iff ρ e rest]
      constructor
      · rintro ⟨r', hr', hact', he⟩
        exact ⟨r', List.mem_cons_of_mem _ hr', hact', he⟩
      · rintro ⟨r', hr', hact', he⟩
        rcases List.mem_cons.mp hr' with rfl | hrest
        · rw [hact] at hact'; contradiction
        · exact ⟨r', hrest, hact', he⟩
    · simp only [↓reduceIte, List.mem_cons, mem_activeMmapIntervals_iff ρ e rest]
      constructor
      · rintro (rfl | ⟨r', hr', hact', he⟩)
        · exact ⟨r, Or.inl rfl, hact, rfl⟩
        · exact ⟨r', Or.inr hr', hact', he⟩
      · rintro ⟨r', rfl | hrest, hact', he⟩
        · exact Or.inl he
        · exact Or.inr ⟨r', hrest, hact', he⟩

private def insertInterval (e : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [e]
  | x :: xs => if e.1 ≤ x.1 then e :: x :: xs else x :: insertInterval e xs

private def sortIntervals : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertInterval x (sortIntervals xs)

private theorem insertInterval_length (e : Nat × Nat) :
    ∀ l : List (Nat × Nat), (insertInterval e l).length = l.length + 1
  | [] => rfl
  | x :: xs => by
    unfold insertInterval
    split
    · rfl
    · simp only [List.length_cons, insertInterval_length e xs]

private theorem sortIntervals_length :
    ∀ l : List (Nat × Nat), (sortIntervals l).length = l.length
  | [] => rfl
  | x :: xs => by
    simp only [sortIntervals, insertInterval_length, sortIntervals_length xs, List.length_cons]

private theorem insertInterval_sum (e : Nat × Nat) :
    ∀ l : List (Nat × Nat),
      ((insertInterval e l).map Prod.snd).sum = e.2 + (l.map Prod.snd).sum
  | [] => by simp [insertInterval]
  | x :: xs => by
    unfold insertInterval
    split
    · simp [List.map_cons, List.sum_cons]
    · simp only [List.map_cons, List.sum_cons, insertInterval_sum e xs]
      omega

private theorem sortIntervals_sum :
    ∀ l : List (Nat × Nat), ((sortIntervals l).map Prod.snd).sum = (l.map Prod.snd).sum
  | [] => rfl
  | x :: xs => by
    simp only [sortIntervals, insertInterval_sum, sortIntervals_sum xs, List.map_cons, List.sum_cons]

private theorem mem_insertInterval_iff (e y : Nat × Nat) :
    ∀ l : List (Nat × Nat), y ∈ insertInterval e l ↔ y = e ∨ y ∈ l
  | [] => by simp [insertInterval]
  | x :: xs => by
    unfold insertInterval
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertInterval_iff e y xs]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

private theorem mem_sortIntervals_iff (y : Nat × Nat) :
    ∀ l : List (Nat × Nat), y ∈ sortIntervals l ↔ y ∈ l
  | [] => by simp [sortIntervals]
  | x :: xs => by
    simp only [sortIntervals, mem_insertInterval_iff, mem_sortIntervals_iff y xs, List.mem_cons]

private theorem pairwise_insertInterval (e : Nat × Nat) :
    ∀ {l : List (Nat × Nat)}, List.Pairwise (fun a b => a.1 ≤ b.1) l →
      List.Pairwise (fun a b => a.1 ≤ b.1) (insertInterval e l)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, hpw => by
    obtain ⟨hx_le, hxs⟩ := List.pairwise_cons.mp hpw
    unfold insertInterval
    split
    · next hle =>
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hys
        · exact hle
        · exact Nat.le_trans hle (hx_le y hys), hpw⟩
    · next hgt =>
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, pairwise_insertInterval e hxs⟩
      rcases (mem_insertInterval_iff e y xs).mp hy with rfl | hys
      · omega
      · exact hx_le y hys

private theorem pairwise_sortIntervals :
    ∀ l : List (Nat × Nat), List.Pairwise (fun a b => a.1 ≤ b.1) (sortIntervals l)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertInterval x (pairwise_sortIntervals xs)

private theorem find_gap_in_sorted {size R : Nat} (hsize_pos : 0 < size) :
    ∀ (l : List (Nat × Nat)) (cur : Nat),
      List.Pairwise (fun a b => a.1 ≤ b.1) l →
      cur % PAGE_SIZE = 0 →
      cur + l.length * (size + (PAGE_SIZE - 1)) + (l.map Prod.snd).sum + size ≤ R →
      ∃ w : Nat,
        cur ≤ w ∧ w % PAGE_SIZE = 0 ∧ w + size ≤ R ∧
        ∀ e ∈ l, ∀ x : Nat, w ≤ x → x < w + size → x < e.1 ∨ e.1 + e.2 ≤ x
  | [], cur, _, hmod, hbud =>
    ⟨cur, Nat.le_refl _, hmod, by simpa using hbud, fun _ hm => nomatch hm⟩
  | (a, len) :: rest, cur, hpw, hmod, hbud => by
    obtain ⟨ha_le, hrest_pw⟩ := List.pairwise_cons.mp hpw
    by_cases hfit : cur + size ≤ a
    · refine ⟨cur, Nat.le_refl _, hmod, ?_, fun e he x hxlo hxhi => ?_⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons] at hbud
        omega
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact Or.inl (by omega)
        · have := ha_le e hmem
          exact Or.inl (by omega)
    · let endAligned := ((a + len + (PAGE_SIZE - 1)) / PAGE_SIZE) * PAGE_SIZE
      let nextCur := if cur ≤ endAligned then endAligned else cur
      have hps : PAGE_SIZE = 4096 := rfl
      have hnext_ge_cur : cur ≤ nextCur := by dsimp only [nextCur]; split <;> omega
      have hnext_ge_end : a + len ≤ nextCur := by
        have hdiv : a + len ≤ endAligned := by
          dsimp only [endAligned]
          unfold PAGE_SIZE
          have hdm := Nat.div_add_mod (a + len + 4095) 4096
          have hml := Nat.mod_lt (a + len + 4095) (by decide : 0 < 4096)
          omega
        dsimp only [nextCur]
        split <;> omega
      have hnext_mod : nextCur % PAGE_SIZE = 0 := by
        dsimp only [nextCur]
        split
        · exact Nat.mul_mod_left _ _
        · exact hmod
      have hnext_le : nextCur ≤ cur + (size + (PAGE_SIZE - 1)) + len := by
        dsimp only [nextCur, endAligned]
        have h1 : ((a + len + (PAGE_SIZE - 1)) / PAGE_SIZE) * PAGE_SIZE ≤
            a + len + (PAGE_SIZE - 1) := Nat.div_mul_le_self _ _
        split <;> omega
      have hbud_next :
          nextCur + rest.length * (size + (PAGE_SIZE - 1)) + (rest.map Prod.snd).sum + size ≤ R := by
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at hbud
        omega
      obtain ⟨w, hw_ge, hw_mod, hw_lim, hw_out⟩ :=
        find_gap_in_sorted hsize_pos rest nextCur hrest_pw hnext_mod hbud_next
      refine ⟨w, Nat.le_trans hnext_ge_cur hw_ge, hw_mod, hw_lim, fun e he x hxlo hxhi => ?_⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · exact Or.inr (by omega)
      · exact hw_out e hmem x hxlo hxhi

private theorem allPerm_unmapped_shift (m : Memory) (base : BitVec 64) (curOff rem : Nat)
    (h : ∀ k < rem, (m.perm (base + BitVec.ofNat 64 (curOff + k))).mapped = false) :
    m.allPerm (fun p => !p.mapped) (base + BitVec.ofNat 64 curOff) rem = true := by
  induction rem generalizing curOff with
  | zero => rfl
  | succ r ih =>
    simp only [Mem.allPerm]
    have h0 := h 0 (Nat.zero_lt_succ r)
    rw [Nat.add_zero] at h0
    have hstep : (base + BitVec.ofNat 64 curOff) + 1#64 = base + BitVec.ofNat 64 (curOff + 1) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [h0, Bool.not_false, Bool.true_and, hstep]
    apply ih (curOff + 1)
    intro k hk
    have h1 : (curOff + 1) + k = curOff + (k + 1) := by omega
    rw [h1]
    exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem pageAlignUp_ge (n : Nat) : n ≤ pageAlignUp n := by
  unfold pageAlignUp PAGE_SIZE
  omega

private theorem pageAlignUp_mod (n : Nat) : pageAlignUp n % PAGE_SIZE = 0 := by
  unfold pageAlignUp
  exact Nat.mul_mod_left _ _

theorem pageAlignUp_eq_self {n : Nat} (h : n % PAGE_SIZE = 0) : pageAlignUp n = n := by
  unfold pageAlignUp PAGE_SIZE at *
  omega

/-- Construct an `AsmCore.ValidMmapAddr` witness from a page-aligned unmapped window
    `[w, w + size) ⊆ [MMAP_MIN_ADDR, userVaLimit]`. -/
theorem validMmapAddr_of_page_window {userVaLimit : Nat} (hlim_le : userVaLimit ≤ 2 ^ 64)
    {m : Memory} {w size : Nat}
    (hw_min : MMAP_MIN_ADDR ≤ w)
    (hw_mod : w % PAGE_SIZE = 0)
    (hw_lim : w + size ≤ userVaLimit)
    (hw_unmap : ∀ off < size, m.perm (BitVec.ofNat 64 (w + off)) = none)
    (hpos : 0 < size)
    (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr userVaLimit m base size := by
  have hw_lt64 : w < 2 ^ 64 := by omega
  let base := BitVec.ofNat 64 w
  have hbase_nat : base.toNat = w := by
    dsimp only [base]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt64]
  refine ⟨base, hpos, halign, by omega, by rw [hbase_nat]; exact hw_mod, by omega, ?_⟩
  unfold Mem.canMap
  have h0 : base + BitVec.ofNat 64 0 = base := by simp
  rw [← h0]
  apply allPerm_unmapped_shift m base 0 size
  intro k hk
  rw [Nat.zero_add]
  have hbv : base + BitVec.ofNat 64 k = BitVec.ofNat 64 (w + k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hbv, hw_unmap k hk]
  rfl

/-- Pigeonhole non-OOM existence theorem for dynamic `mmap` placement:
    given a placement invariant `MmapPlacementOk` on `[staticLoEnd, staticHiStart)`, a memory `m`
    that is unmapped on all addresses in `[staticLoEnd, staticHiStart)` outside active regions in
    `mmaps`, and a page-aligned request `newLen > 0` whose worst-case pigeonhole slack fits inside
    `staticHiStart`, there exists a concrete base address `base : BitVec 64` satisfying
    `AsmCore.ValidMmapAddr userVaLimit m base newLen` that lies in `[staticLoEnd, staticHiStart)`
    and is interval-disjoint from every active region in `mmaps`. -/
theorem exists_validMmapAddr_of_pigeonhole
    {userVaLimit staticLoEnd staticHiStart newLen : Nat}
    {mmaps : List MmapRegion} {ρ : Nat → BitVec 64} {m : Memory}
    (hplace : MmapPlacementOk userVaLimit staticLoEnd staticHiStart mmaps ρ)
    (hunmap : ∀ a : BitVec 64,
      staticLoEnd ≤ a.toNat → a.toNat < staticHiStart →
      (∀ r ∈ mmaps, ¬ InActiveMmap ρ r a) → m.perm a = none)
    (hpos : 0 < newLen)
    (halign : newLen % PAGE_SIZE = 0)
    (hfit : pageAlignUp staticLoEnd +
      activeMmapCount mmaps * (newLen + (PAGE_SIZE - 1)) +
      activeMmapTotalLen mmaps + newLen ≤ staticHiStart) :
    ∃ base : BitVec 64,
      ValidMmapAddr userVaLimit m base newLen ∧
      staticLoEnd ≤ base.toNat ∧
      base.toNat + newLen ≤ staticHiStart ∧
      (∀ r ∈ mmaps, r.active = true →
        base.toNat + newLen ≤ (ρ r.id).toNat ∨
        (ρ r.id).toNat + r.len ≤ base.toNat) := by
  obtain ⟨hmin, _, hhi, hlim, hactBounds, _⟩ := hplace
  let raw := activeMmapIntervals ρ mmaps
  let sorted := sortIntervals raw
  have hbud :
      pageAlignUp staticLoEnd + sorted.length * (newLen + (PAGE_SIZE - 1)) +
        (sorted.map Prod.snd).sum + newLen ≤ staticHiStart := by
    rw [sortIntervals_length, sortIntervals_sum, activeMmapIntervals_length, activeMmapIntervals_sum]
    exact hfit
  obtain ⟨w, hw_ge, hw_mod, hw_lim, hw_out⟩ :=
    find_gap_in_sorted (R := staticHiStart) hpos sorted (pageAlignUp staticLoEnd)
      (pairwise_sortIntervals raw) (pageAlignUp_mod staticLoEnd) hbud
  have hw_ge_lo : staticLoEnd ≤ w := Nat.le_trans (pageAlignUp_ge staticLoEnd) hw_ge
  have hw_lt64 : w < 2 ^ 64 := by omega
  let base := BitVec.ofNat 64 w
  have hbase_nat : base.toNat = w := by
    dsimp only [base]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt64]
  have hvalid : ValidMmapAddr userVaLimit m base newLen := by
    refine ⟨hpos, halign, by omega, by rw [hbase_nat]; exact hw_mod, by omega, ?_⟩
    unfold Mem.canMap
    have h0 : base + BitVec.ofNat 64 0 = base := by simp
    rw [← h0]
    apply allPerm_unmapped_shift m base 0 newLen
    intro k hk
    rw [Nat.zero_add]
    have hbv_nat : (base + BitVec.ofNat 64 k).toNat = w + k := by
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hperm : m.perm (base + BitVec.ofNat 64 k) = none := by
      apply hunmap (base + BitVec.ofNat 64 k) (by omega) (by omega)
      intro r hr hin
      have hmem_raw : ((ρ r.id).toNat, r.len) ∈ raw :=
        (mem_activeMmapIntervals_iff ρ _ mmaps).mpr ⟨r, hr, hin.1, rfl⟩
      have hmem_sorted : ((ρ r.id).toNat, r.len) ∈ sorted :=
        (mem_sortIntervals_iff _ raw).mpr hmem_raw
      have hout := hw_out ((ρ r.id).toNat, r.len) hmem_sorted (w + k) (by omega) (by omega)
      have ⟨_, hlo_in, hhi_in⟩ := hin
      omega
    rw [hperm]; rfl
  refine ⟨base, hvalid, by omega, by omega, fun r hr hact => ?_⟩
  have hmem_raw : ((ρ r.id).toNat, r.len) ∈ raw :=
    (mem_activeMmapIntervals_iff ρ _ mmaps).mpr ⟨r, hr, hact, rfl⟩
  have hmem_sorted : ((ρ r.id).toNat, r.len) ∈ sorted :=
    (mem_sortIntervals_iff _ raw).mpr hmem_raw
  have hr_pos : 0 < r.len := (hactBounds r hr hact).1
  rw [hbase_nat]
  by_cases hleft : w + newLen ≤ (ρ r.id).toNat
  · exact Or.inl hleft
  · by_cases hright : (ρ r.id).toNat + r.len ≤ w
    · exact Or.inr hright
    · exfalso
      let x := max w (ρ r.id).toNat
      have hx_lo : w ≤ x := Nat.le_max_left _ _
      have hx_hi : x < w + newLen := by dsimp only [x]; omega
      have hout := hw_out ((ρ r.id).toNat, r.len) hmem_sorted x hx_lo hx_hi
      dsimp only [x] at hout
      omega

/-- Convenience corollary of `exists_validMmapAddr_of_pigeonhole` using `mmaps.length` and
    `MAX_MMAP_LEN` as upper bounds on active region count and total length. -/
theorem exists_validMmapAddr_of_pigeonhole_len
    {userVaLimit staticLoEnd staticHiStart newLen : Nat}
    {mmaps : List MmapRegion} {ρ : Nat → BitVec 64} {m : Memory}
    (hplace : MmapPlacementOk userVaLimit staticLoEnd staticHiStart mmaps ρ)
    (hunmap : ∀ a : BitVec 64,
      staticLoEnd ≤ a.toNat → a.toNat < staticHiStart →
      (∀ r ∈ mmaps, ¬ InActiveMmap ρ r a) → m.perm a = none)
    (hpos : 0 < newLen)
    (halign : newLen % PAGE_SIZE = 0)
    (hfit : pageAlignUp staticLoEnd +
      mmaps.length * (newLen + (PAGE_SIZE - 1) + MAX_MMAP_LEN) + newLen ≤ staticHiStart) :
    ∃ base : BitVec 64,
      ValidMmapAddr userVaLimit m base newLen ∧
      staticLoEnd ≤ base.toNat ∧
      base.toNat + newLen ≤ staticHiStart ∧
      (∀ r ∈ mmaps, r.active = true →
        base.toNat + newLen ≤ (ρ r.id).toNat ∨
        (ρ r.id).toNat + r.len ≤ base.toNat) := by
  have hcnt := activeMmapCount_le_length mmaps
  have htot : activeMmapTotalLen mmaps ≤ activeMmapCount mmaps * MAX_MMAP_LEN :=
    activeMmapTotalLen_le_mul fun r hr hact => (hplace.2.2.2.2.1 r hr hact).2.2.1
  have hmul1 : activeMmapCount mmaps * (newLen + (PAGE_SIZE - 1)) ≤
      mmaps.length * (newLen + (PAGE_SIZE - 1)) := Nat.mul_le_mul_right _ hcnt
  have hmul2 : activeMmapCount mmaps * MAX_MMAP_LEN ≤ mmaps.length * MAX_MMAP_LEN :=
    Nat.mul_le_mul_right _ hcnt
  have hdist : mmaps.length * (newLen + (PAGE_SIZE - 1) + MAX_MMAP_LEN) =
      mmaps.length * (newLen + (PAGE_SIZE - 1)) + mmaps.length * MAX_MMAP_LEN :=
    Nat.mul_add _ _ _
  exact exists_validMmapAddr_of_pigeonhole hplace hunmap hpos halign (by omega)

namespace MmapPlacementOk

theorem realAdd_toNat_of_lt {userVaLimit staticLoEnd staticHiStart : Nat}
    {mmaps : List MmapRegion} {ρ : Nat → BitVec 64}
    (h : MmapPlacementOk userVaLimit staticLoEnd staticHiStart mmaps ρ)
    {r : MmapRegion} (hr : r ∈ mmaps) (hact : r.active = true)
    {off : Nat} (hoff : off < r.len) :
    (ρ r.id + BitVec.ofNat 64 off).toNat = (ρ r.id).toNat + off := by
  obtain ⟨_, _, hhi, hlim, hactBounds, _⟩ := h
  obtain ⟨_, _, hle_max, _, _, hend⟩ := hactBounds r hr hact
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold MAX_MMAP_LEN at hle_max
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem realAdd_bv_toNat_of_lt {userVaLimit staticLoEnd staticHiStart : Nat}
    {mmaps : List MmapRegion} {ρ : Nat → BitVec 64}
    (h : MmapPlacementOk userVaLimit staticLoEnd staticHiStart mmaps ρ)
    {r : MmapRegion} (hr : r ∈ mmaps) (hact : r.active = true)
    {off : BitVec 64} (hoff : off.toNat < r.len) :
    (ρ r.id + off).toNat = (ρ r.id).toNat + off.toNat := by
  obtain ⟨_, _, hhi, hlim, hactBounds, _⟩ := h
  obtain ⟨_, _, _, _, _, hend⟩ := hactBounds r hr hact
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem deactivate {userVaLimit staticLoEnd staticHiStart : Nat}
    {mmaps : List MmapRegion} {ρ : Nat → BitVec 64}
    (h : MmapPlacementOk userVaLimit staticLoEnd staticHiStart mmaps ρ)
    (id : Nat) :
    MmapPlacementOk userVaLimit staticLoEnd staticHiStart (deactivateMmapRegion mmaps id) ρ := by
  obtain ⟨hmin, hlo, hhi, hlim, hactBounds, hdisj⟩ := h
  refine ⟨hmin, hlo, hhi, hlim, ?_, ?_⟩
  · intro r' hr' hact'
    obtain ⟨r, hr, hreq⟩ := mem_deactivateMmapRegion_iff.mp hr'
    cases heq : (r.id == id)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hreq
      subst hreq
      exact hactBounds _ hr hact'
    · simp only [heq, ↓reduceIte] at hreq
      subst hreq
      simp at hact'
  · intro r1' hr1' r2' hr2' hact1' hact2' hne'
    obtain ⟨r1, hr1, hr1eq⟩ := mem_deactivateMmapRegion_iff.mp hr1'
    obtain ⟨r2, hr2, hr2eq⟩ := mem_deactivateMmapRegion_iff.mp hr2'
    cases heq1 : (r1.id == id)
    · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at hr1eq
      subst hr1eq
      cases heq2 : (r2.id == id)
      · simp only [heq2, Bool.false_eq_true, ↓reduceIte] at hr2eq
        subst hr2eq
        exact hdisj _ hr1 _ hr2 hact1' hact2' hne'
      · simp only [heq2, ↓reduceIte] at hr2eq
        subst hr2eq
        simp at hact2'
    · simp only [heq1, ↓reduceIte] at hr1eq
      subst hr1eq
      simp at hact1'

theorem setPerm {userVaLimit staticLoEnd staticHiStart : Nat}
    {mmaps : List MmapRegion} {ρ : Nat → BitVec 64}
    (h : MmapPlacementOk userVaLimit staticLoEnd staticHiStart mmaps ρ)
    (p : Perm) (id : Nat) :
    MmapPlacementOk userVaLimit staticLoEnd staticHiStart (setMmapRegionPerm p mmaps id) ρ := by
  obtain ⟨hmin, hlo, hhi, hlim, hactBounds, hdisj⟩ := h
  refine ⟨hmin, hlo, hhi, hlim, ?_, ?_⟩
  · intro r' hr' hact'
    obtain ⟨r, hr, hreq⟩ := mem_setMmapRegionPerm_iff.mp hr'
    cases heq : (r.id == id)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hreq
      subst hreq
      exact hactBounds _ hr hact'
    · simp only [heq, ↓reduceIte] at hreq
      subst hreq
      exact hactBounds r hr hact'
  · intro r1' hr1' r2' hr2' hact1' hact2' hne'
    obtain ⟨r1, hr1, hr1eq⟩ := mem_setMmapRegionPerm_iff.mp hr1'
    obtain ⟨r2, hr2, hr2eq⟩ := mem_setMmapRegionPerm_iff.mp hr2'
    have h1_id : r1'.id = r1.id := by cases h1 : (r1.id == id) <;> simp [h1] at hr1eq <;> simp [hr1eq]
    have h1_len : r1'.len = r1.len := by cases h1 : (r1.id == id) <;> simp [h1] at hr1eq <;> simp [hr1eq]
    have h1_act : r1'.active = r1.active := by cases h1 : (r1.id == id) <;> simp [h1] at hr1eq <;> simp [hr1eq]
    have h2_id : r2'.id = r2.id := by cases h2 : (r2.id == id) <;> simp [h2] at hr2eq <;> simp [hr2eq]
    have h2_len : r2'.len = r2.len := by cases h2 : (r2.id == id) <;> simp [h2] at hr2eq <;> simp [hr2eq]
    have h2_act : r2'.active = r2.active := by cases h2 : (r2.id == id) <;> simp [h2] at hr2eq <;> simp [hr2eq]
    rw [h1_id, h1_len, h2_id, h2_len]
    exact hdisj r1 hr1 r2 hr2 (h1_act ▸ hact1') (h2_act ▸ hact2') (by omega)

theorem alloc {userVaLimit staticLoEnd staticHiStart newId newLen : Nat}
    {mmaps : List MmapRegion} {ρ : Nat → BitVec 64} {base : BitVec 64} {perm : Perm}
    (h : MmapPlacementOk userVaLimit staticLoEnd staticHiStart mmaps ρ)
    (hfresh : ∀ r ∈ mmaps, r.id ≠ newId)
    (hpos : 0 < newLen)
    (halign : newLen % PAGE_SIZE = 0)
    (hle_max : newLen ≤ MAX_MMAP_LEN)
    (hbase_mod : base.toNat % PAGE_SIZE = 0)
    (hbase_lo : MMAP_MIN_ADDR ≤ base.toNat)
    (hbase_hi : base.toNat + newLen ≤ userVaLimit)
    (hdisj_new : ∀ r ∈ mmaps, r.active = true →
      base.toNat + newLen ≤ (ρ r.id).toNat ∨ (ρ r.id).toNat + r.len ≤ base.toNat) :
    MmapPlacementOk userVaLimit staticLoEnd staticHiStart
      ({ id := newId, len := newLen, active := true, perm := perm } :: mmaps)
      (fun k => if k == newId then base else ρ k) := by
  obtain ⟨hmin, hlo, hhi, hlim, hactBounds, hdisj⟩ := h
  refine ⟨hmin, hlo, hhi, hlim, ?_, ?_⟩
  · intro r hr hact
    rcases List.mem_cons.mp hr with rfl | hmem
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨hpos, halign, hle_max, hbase_mod, hbase_lo, hbase_hi⟩
    · have hne : (r.id == newId) = false := beq_eq_false_iff_ne.mpr (hfresh r hmem)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hactBounds r hmem hact
  · intro r1 hr1 r2 hr2 hact1 hact2 hne
    rcases List.mem_cons.mp hr1 with rfl | hm1 <;> rcases List.mem_cons.mp hr2 with rfl | hm2
    · exact absurd rfl hne
    · have hne2 : (r2.id == newId) = false := beq_eq_false_iff_ne.mpr (hfresh r2 hm2)
      simp only [beq_self_eq_true, ↓reduceIte, hne2, Bool.false_eq_true]
      exact hdisj_new r2 hm2 hact2
    · have hne1 : (r1.id == newId) = false := beq_eq_false_iff_ne.mpr (hfresh r1 hm1)
      simp only [beq_self_eq_true, ↓reduceIte, hne1, Bool.false_eq_true]
      exact (hdisj_new r1 hm1 hact1).symm
    · have hne1 : (r1.id == newId) = false := beq_eq_false_iff_ne.mpr (hfresh r1 hm1)
      have hne2 : (r2.id == newId) = false := beq_eq_false_iff_ne.mpr (hfresh r2 hm2)
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      exact hdisj r1 hm1 r2 hm2 hact1 hact2 hne

end MmapPlacementOk

/-! ## 2. Byte-Granular Provenance Tags (`ByteTag`, `ByteTag8`, `RegTag`, `VRegTag`) -/

/-- Per-byte provenance tag:
    - `.conc`: actual byte equals the concrete shadow byte.
    - `.unknown`: actual byte is unconstrained (e.g., uninitialized buffer or clobbered scratch).
    - `.relByte id byteIdx off`: byte `byteIdx` (`< 8`) of relocatable pointer `(ρ id + off)` in the
      actual state and `(shadowBaseOfId id + off)` in the shadow state. -/
inductive ByteTag where
  | conc
  | unknown
  | relByte (id : Nat) (byteIdx : Nat) (off : BitVec 64)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for ByteTag
end

namespace ByteTag

/-- True iff the tag is `.conc`. -/
@[expose, inline] def isConc : ByteTag → Bool
  | .conc => true
  | _ => false

/-- True iff the tag is `.unknown`. -/
@[expose, inline] def isUnknown : ByteTag → Bool
  | .unknown => true
  | _ => false

/-- Kernel-reducible check that `t` equals `.relByte id idx off`. -/
@[expose, inline] def isRelByte (id idx : Nat) (off : BitVec 64) : ByteTag → Bool
  | .relByte id' idx' off' => (id' == id) && (idx' == idx) && (off' == off)
  | _ => false

/-- Strictness combinator forcing `t` (including relocatable-byte payloads) to WHNF before `k`. -/
@[expose, inline] def force {α : Type u} : ByteTag → (ByteTag → α) → α
  | .conc, k => k .conc
  | .unknown, k => k .unknown
  | .relByte id idx off, k =>
    forceNat id fun id' => forceNat idx fun idx' => forceBv64 off fun off' =>
      k (.relByte id' idx' off')

@[simp] theorem force_eq {α : Type u} (t : ByteTag) (k : ByteTag → α) : t.force k = k t := by
  cases t <;> simp [force]

/-- Expected actual byte value under placement `ρ` and shadow byte `concreteByte` (`none` for
    `.unknown` or out-of-range `byteIdx ≥ 8`). -/
@[expose] def eval? (ρ : Nat → BitVec 64) (concreteByte : BitVec 8) :
    ByteTag → Option (BitVec 8)
  | .conc => some concreteByte
  | .unknown => none
  | .relByte id byteIdx off =>
    if byteIdx < 8 then some ((ρ id + off).extractLsb' (8 * byteIdx) 8) else none

/-- Every relocatable region identifier referenced by `t` is strictly less than `n`. -/
@[expose] def idsLt (n : Nat) : ByteTag → Prop
  | .conc => True
  | .unknown => True
  | .relByte id _ _ => id < n

/-- Byte-level agreement between shadow byte `concreteVal` and actual byte `actualVal` under
    placement map `ρ`. -/
@[expose] def agrees (ρ : Nat → BitVec 64) (concreteVal actualVal : BitVec 8) : ByteTag → Prop
  | .conc => actualVal = concreteVal
  | .unknown => True
  | .relByte id byteIdx off =>
    byteIdx < 8 ∧
    concreteVal = (shadowBaseOfId id + off).extractLsb' (8 * byteIdx) 8 ∧
    actualVal = (ρ id + off).extractLsb' (8 * byteIdx) 8

theorem isConc_iff (t : ByteTag) : t.isConc = true ↔ t = .conc := by
  cases t <;> simp [isConc]

theorem isUnknown_iff (t : ByteTag) : t.isUnknown = true ↔ t = .unknown := by
  cases t <;> simp [isUnknown]

theorem isRelByte_iff (id idx : Nat) (off : BitVec 64) (t : ByteTag) :
    t.isRelByte id idx off = true ↔ t = .relByte id idx off := by
  cases t with
  | conc | unknown => simp [isRelByte]
  | relByte id' idx' off' =>
    simp only [isRelByte, Bool.and_eq_true, beq_iff_eq, relByte.injEq]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem idsLt_mono {n1 n2 : Nat} {t : ByteTag} (hle : n1 ≤ n2) (h : t.idsLt n1) :
    t.idsLt n2 := by
  cases t with
  | conc | unknown => trivial
  | relByte id idx off => exact Nat.lt_of_lt_of_le h hle

theorem agrees_of_env_eq {ρ1 ρ2 : Nat → BitVec 64} {n : Nat} {c a : BitVec 8} {t : ByteTag}
    (hids : t.idsLt n) (henv : ∀ id < n, ρ2 id = ρ1 id) (h : t.agrees ρ1 c a) :
    t.agrees ρ2 c a := by
  cases t with
  | conc => exact h
  | unknown => trivial
  | relByte id idx off =>
    obtain ⟨hidx, hc, ha⟩ := h
    exact ⟨hidx, hc, by rw [henv id hids]; exact ha⟩

theorem eval?_sound {ρ : Nat → BitVec 64} {c a b : BitVec 8} {t : ByteTag}
    (h : t.agrees ρ c a) (heval : t.eval? ρ c = some b) : a = b := by
  cases t with
  | conc =>
    simp only [eval?, Option.some.injEq] at heval
    exact h.trans heval
  | unknown => simp [eval?] at heval
  | relByte id idx off =>
    obtain ⟨hidx, _, ha⟩ := h
    simp only [eval?, hidx, ↓reduceIte, Option.some.injEq] at heval
    exact ha.trans heval

end ByteTag

/-- 8-byte little-endian provenance tag bundle for a 64-bit word. -/
structure ByteTag8 where
  b0 : ByteTag
  b1 : ByteTag
  b2 : ByteTag
  b3 : ByteTag
  b4 : ByteTag
  b5 : ByteTag
  b6 : ByteTag
  b7 : ByteTag
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for ByteTag8
end

/-! ### Private `BitVec` Byte-Extraction & Low-12-Bit Alignment Lemmas -/

private theorem bv64_eq_of_bytes {x y : BitVec 64}
    (h : ∀ j < 8, x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 8 := by omega
  have hk : i % 8 < 8 := by omega
  have hbyte := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) hj)
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and] at hbyte
  have hmul : 8 * (i / 8) + i % 8 = i := by omega
  rwa [hmul] at hbyte

private theorem bv128_eq_of_lo_hi {x y : BitVec 128}
    (hlo : x.extractLsb' 0 64 = y.extractLsb' 0 64)
    (hhi : x.extractLsb' 64 64 = y.extractLsb' 64 64) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi128
  by_cases hi : i < 64
  · have h := congrArg (fun w : BitVec 64 => w.getLsbD i) hlo
    simpa [BitVec.getLsbD_extractLsb', hi] using h
  · have hsub : i - 64 < 64 := by omega
    have h := congrArg (fun w : BitVec 64 => w.getLsbD (i - 64)) hhi
    simp only [BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and] at h
    have hadd : 64 + (i - 64) = i := by omega
    rwa [hadd] at h

private theorem extractLsb'_bv128_lo (x : BitVec 128) {j : Nat} (hj : j < 8) :
    (x.extractLsb' 0 64).extractLsb' (8 * j) 8 = x.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  have hlt : 8 * j + i < 64 := by omega
  simp [hlt]

private theorem extractLsb'_bv128_hi (x : BitVec 128) {j : Nat} (hj : j < 8) :
    (x.extractLsb' 64 64).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (j + 8)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hlt : 8 * j + i < 64 := by omega
  have hidx : 64 + (8 * j + i) = 8 * (j + 8) + i := by omega
  simp [hlt, hidx]

private theorem extractLsb'_trunc32 (x : BitVec 64) {j : Nat} (hj : j < 8) :
    (x &&& 0xffffffff#64).extractLsb' (8 * j) 8 =
      if j < 4 then x.extractLsb' (8 * j) 8 else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmask : (0xffffffff#64 : BitVec 64) = (BitVec.allOnes 32).setWidth 64 := by decide
  by_cases hj4 : j < 4
  · simp only [hj4, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_and]
    have hbit : (0xffffffff#64).getLsbD (8 * j + i) = true := by
      have hk : 8 * j + i < 32 := by omega
      have h64 : 8 * j + i < 64 := by omega
      rw [hmask, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hk, h64]
    simp [hbit]
  · simp only [hj4, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_and, BitVec.getLsbD_zero]
    have hbit : (0xffffffff#64).getLsbD (8 * j + i) = false := by
      have hk : ¬ (8 * j + i < 32) := by omega
      rw [hmask, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hk]
    simp [hbit]

private theorem zeroExtend_truncate32_eq_and (x : BitVec 64) :
    (x.truncate 32).zeroExtend 64 = x &&& 0xffffffff#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmask : (0xffffffff#64 : BitVec 64) = (BitVec.allOnes 32).setWidth 64 := by decide
  change (BitVec.setWidth 64 (BitVec.setWidth 32 x)).getLsbD i = (x &&& 0xffffffff#64).getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hmask,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp only [hi, decide_true, Bool.true_and]
  cases decide (i < 32) <;> simp

private theorem extractLsb'_shr32 (x : BitVec 64) {j : Nat} (hj : j < 8) :
    (x >>> 32).extractLsb' (8 * j) 8 =
      if j < 4 then x.extractLsb' (8 * (j + 4)) 8 else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hj4 : j < 4
  · simp only [hj4, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight]
    have hidx : 32 + (8 * j + i) = 8 * (j + 4) + i := by omega
    rw [hidx]
  · simp only [hj4, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    exact BitVec.getLsbD_of_ge x _ (by omega)

private theorem extractLsb'_shl32 (x : BitVec 64) {j : Nat} (hj : j < 8) :
    (x <<< 32).extractLsb' (8 * j) 8 =
      if j < 4 then 0#8 else x.extractLsb' (8 * (j - 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hj4 : j < 4
  · simp only [hj4, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    have hlt : 8 * j + i < 32 := by omega
    simp [hlt]
  · simp only [hj4, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_shiftLeft]
    have hge : ¬ (8 * j + i < 32) := by omega
    have hlt64 : 8 * j + i < 64 := by omega
    have hsub : 8 * j + i - 32 = 8 * (j - 4) + i := by omega
    simp [hge, hlt64, hsub]

private theorem extractLsb'_combineLoHi32 (lo hi : BitVec 64) {j : Nat} (hj : j < 8) :
    ((lo &&& 0xffffffff#64) ||| (hi <<< 32)).extractLsb' (8 * j) 8 =
      if j < 4 then lo.extractLsb' (8 * j) 8 else hi.extractLsb' (8 * (j - 4)) 8 := by
  rw [BitVec.extractLsb'_or, extractLsb'_trunc32 lo hj, extractLsb'_shl32 hi hj]
  by_cases hj4 : j < 4 <;> simp [hj4]

private theorem bv64_add_pageAligned_low12 {base off : BitVec 64}
    (hbase : base.toNat % PAGE_SIZE = 0) {i : Nat} (hi : i < 12) :
    (base + off).getLsbD i = off.getLsbD i := by
  have hmod : (base + off).toNat % 2 ^ 12 = off.toNat % 2 ^ 12 := by
    rw [BitVec.toNat_add]
    unfold PAGE_SIZE at hbase
    have h1 : (base.toNat + off.toNat) % 2 ^ 64 % 2 ^ 12 = (base.toNat + off.toNat) % 2 ^ 12 := by
      have hdvd : 2 ^ 12 ∣ 2 ^ 64 := ⟨2 ^ 52, by decide⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    rw [h1]
    omega
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
  have h1 : ((base + off).toNat % 2 ^ 12).testBit i = (base + off).toNat.testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi]
  have h2 : (off.toNat % 2 ^ 12).testBit i = off.toNat.testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi]
  rw [← h1, ← h2, hmod]

private theorem bv64_add_pageAligned_hi52 {base off off' : BitVec 64}
    (hbase : base.toNat % PAGE_SIZE = 0)
    (hhi : ∀ i, 12 ≤ i → i < 64 → off'.getLsbD i = off.getLsbD i)
    {i : Nat} (hi_lo : 12 ≤ i) (hi_hi : i < 64) :
    (base + off').getLsbD i = (base + off).getLsbD i := by
  have hdiv_eq : off'.toNat / 2 ^ 12 = off.toNat / 2 ^ 12 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hk : k + 12 < 64
    · rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
      exact hhi (k + 12) (by omega) hk
    · have h1 := Nat.testBit_lt_two_pow (show off'.toNat < 2 ^ (k + 12) from
        Nat.lt_of_lt_of_le off'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 := Nat.testBit_lt_two_pow (show off.toNat < 2 ^ (k + 12) from
        Nat.lt_of_lt_of_le off.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h2]
  have hsum_div : (base + off').toNat / 2 ^ 12 = (base + off).toNat / 2 ^ 12 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    unfold PAGE_SIZE at hbase
    have h4096 : (2 ^ 12 : Nat) = 4096 := by decide
    rw [h4096] at hdiv_eq ⊢
    have hmod_div : ∀ q r : Nat, r < 4096 → (q * 4096 + r) % 2 ^ 64 / 4096 = q % 2 ^ 52 := by
      intro q r hr
      have h264 : (2 ^ 64 : Nat) = 2 ^ 52 * 4096 := by decide
      have hsplit : q * 4096 + r = (q / 2 ^ 52) * (2 ^ 52 * 4096) + ((q % 2 ^ 52) * 4096 + r) := by
        have := Nat.div_add_mod q (2 ^ 52)
        calc q * 4096 + r
            = (2 ^ 52 * (q / 2 ^ 52) + q % 2 ^ 52) * 4096 + r := by rw [this]
          _ = (q / 2 ^ 52) * (2 ^ 52 * 4096) + ((q % 2 ^ 52) * 4096 + r) := by omega
      have hlt : (q % 2 ^ 52) * 4096 + r < 2 ^ 52 * 4096 := by
        have hq := Nat.mod_lt q (show 0 < 2 ^ 52 by decide)
        omega
      rw [h264, hsplit, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      omega
    have h1 : base.toNat + off'.toNat = (base.toNat / 4096 + off'.toNat / 4096) * 4096 + off'.toNat % 4096 := by
      omega
    have h2 : base.toNat + off.toNat = (base.toNat / 4096 + off.toNat / 4096) * 4096 + off.toNat % 4096 := by
      omega
    rw [h1, h2, hmod_div _ _ (Nat.mod_lt _ (by decide)), hmod_div _ _ (Nat.mod_lt _ (by decide)), hdiv_eq]
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
  have h1 : ((base + off').toNat / 2 ^ 12).testBit (i - 12) = (base + off').toNat.testBit i := by
    rw [Nat.testBit_div_two_pow]; congr 1; omega
  have h2 : ((base + off).toNat / 2 ^ 12).testBit (i - 12) = (base + off).toNat.testBit i := by
    rw [Nat.testBit_div_two_pow]; congr 1; omega
  rw [← h1, ← h2, hsum_div]

private theorem mask_hi52_zero {imm : BitVec 64} (h : imm &&& ~~~0xfff#64 = 0#64)
    {i : Nat} (hi_lo : 12 ≤ i) (hi_hi : i < 64) : imm.getLsbD i = false := by
  have hbit := congrArg (fun x : BitVec 64 => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi_hi, decide_true,
    Bool.true_and] at hbit
  have hfff : (0xfff#64 : BitVec 64) = (BitVec.allOnes 12).setWidth 64 := by decide
  have hf : (0xfff#64 : BitVec 64).getLsbD i = false := by
    rw [hfff, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    have hnot : ¬ (i < 12) := by omega
    simp [hnot]
  rw [hf] at hbit
  simpa using hbit

private theorem bv64_add_pageAligned_andLow12 {base off mask : BitVec 64}
    (hbase : base.toNat % PAGE_SIZE = 0)
    (hmask : mask &&& ~~~0xfff#64 = 0#64) :
    (base + off) &&& mask = off &&& mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [BitVec.getLsbD_and]
  by_cases hi : i < 12
  · rw [bv64_add_pageAligned_low12 hbase hi]
  · rw [mask_hi52_zero hmask (by omega) hi64]
    simp

private theorem bv64_add_pageAligned_andAlignLow12 {base off mask : BitVec 64}
    (hbase : base.toNat % PAGE_SIZE = 0)
    (hmask : (~~~mask) &&& ~~~0xfff#64 = 0#64) :
    (base + off) &&& mask = base + (off &&& mask) := by
  have hm_hi : ∀ i, 12 ≤ i → i < 64 → mask.getLsbD i = true := by
    intro i hlo hhi
    have hnot := mask_hi52_zero hmask hlo hhi
    simp only [BitVec.getLsbD_not, hhi, decide_true, Bool.true_and, Bool.not_eq_false'] at hnot
    exact hnot
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  by_cases hi : i < 12
  · rw [BitVec.getLsbD_and, bv64_add_pageAligned_low12 hbase hi,
      bv64_add_pageAligned_low12 hbase hi, BitVec.getLsbD_and]
  · rw [BitVec.getLsbD_and, hm_hi i (by omega) hi64, Bool.and_true]
    symm
    apply bv64_add_pageAligned_hi52 hbase (fun k hk1 hk2 => by
      rw [BitVec.getLsbD_and, hm_hi k hk1 hk2, Bool.and_true]) (by omega) hi64

private theorem bv64_add_pageAligned_orLow12 {base off imm : BitVec 64}
    (hbase : base.toNat % PAGE_SIZE = 0)
    (himm : imm &&& ~~~0xfff#64 = 0#64) :
    (base + off) ||| imm = base + (off ||| imm) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  by_cases hi : i < 12
  · rw [BitVec.getLsbD_or, bv64_add_pageAligned_low12 hbase hi,
      bv64_add_pageAligned_low12 hbase hi, BitVec.getLsbD_or]
  · rw [BitVec.getLsbD_or, mask_hi52_zero himm (by omega) hi64, Bool.or_false]
    symm
    apply bv64_add_pageAligned_hi52 hbase (fun k hk1 hk2 => by
      rw [BitVec.getLsbD_or, mask_hi52_zero himm hk1 hk2, Bool.or_false]) (by omega) hi64

private theorem bv64_add_pageAligned_xorLow12 {base off imm : BitVec 64}
    (hbase : base.toNat % PAGE_SIZE = 0)
    (himm : imm &&& ~~~0xfff#64 = 0#64) :
    (base + off) ^^^ imm = base + (off ^^^ imm) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  by_cases hi : i < 12
  · rw [BitVec.getLsbD_xor, bv64_add_pageAligned_low12 hbase hi,
      bv64_add_pageAligned_low12 hbase hi, BitVec.getLsbD_xor]
  · rw [BitVec.getLsbD_xor, mask_hi52_zero himm (by omega) hi64, Bool.xor_false]
    symm
    apply bv64_add_pageAligned_hi52 hbase (fun k hk1 hk2 => by
      rw [BitVec.getLsbD_xor, mask_hi52_zero himm hk1 hk2, Bool.xor_false]) (by omega) hi64

namespace ByteTag8

/-- All 8 bytes concrete (`.conc`). -/
@[expose] def conc : ByteTag8 :=
  ⟨.conc, .conc, .conc, .conc, .conc, .conc, .conc, .conc⟩

/-- All 8 bytes unknown (`.unknown`). -/
@[expose] def unknown : ByteTag8 :=
  ⟨.unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown⟩

/-- Byte tags of a 64-bit relocatable pointer `(ρ id + off)`. -/
@[expose] def ofRelPtr (id : Nat) (off : BitVec 64) : ByteTag8 :=
  ⟨.relByte id 0 off, .relByte id 1 off, .relByte id 2 off, .relByte id 3 off,
   .relByte id 4 off, .relByte id 5 off, .relByte id 6 off, .relByte id 7 off⟩

/-- Read byte tag at lane `j ∈ [0, 7]` (clamping `j ≥ 7` to `b7`). -/
@[expose] def get (bs : ByteTag8) : Nat → ByteTag
  | 0 => bs.b0
  | 1 => bs.b1
  | 2 => bs.b2
  | 3 => bs.b3
  | 4 => bs.b4
  | 5 => bs.b5
  | 6 => bs.b6
  | _ => bs.b7

/-- Update byte tag at lane `j ∈ [0, 7]` (clamping `j ≥ 7` to `b7`). -/
@[expose] def set (bs : ByteTag8) : Nat → ByteTag → ByteTag8
  | 0, t => { bs with b0 := t }
  | 1, t => { bs with b1 := t }
  | 2, t => { bs with b2 := t }
  | 3, t => { bs with b3 := t }
  | 4, t => { bs with b4 := t }
  | 5, t => { bs with b5 := t }
  | 6, t => { bs with b6 := t }
  | _, t => { bs with b7 := t }

/-- Keep low 4 bytes and set high 4 bytes to `.conc` (matching 32-bit zero-extending writes). -/
@[expose] def trunc32 (bs : ByteTag8) : ByteTag8 :=
  ⟨bs.b0, bs.b1, bs.b2, bs.b3, .conc, .conc, .conc, .conc⟩

/-- Extract high 4 bytes into lanes `0..3` and set lanes `4..7` to `.conc` (matching `x >>> 32`). -/
@[expose] def hi32 (bs : ByteTag8) : ByteTag8 :=
  ⟨bs.b4, bs.b5, bs.b6, bs.b7, .conc, .conc, .conc, .conc⟩

/-- Shift low 4 bytes into lanes `4..7` and set lanes `0..3` to `.conc` (matching `x <<< 32`). -/
@[expose] def shl32 (bs : ByteTag8) : ByteTag8 :=
  ⟨.conc, .conc, .conc, .conc, bs.b0, bs.b1, bs.b2, bs.b3⟩

/-- Combine low 4 bytes of `lo` with low 4 bytes of `hi` in lanes `4..7`
    (matching `(lo &&& 0xffffffff#64) ||| (hi <<< 32)`). -/
@[expose] def combineLoHi32 (lo hi : ByteTag8) : ByteTag8 :=
  ⟨lo.b0, lo.b1, lo.b2, lo.b3, hi.b0, hi.b1, hi.b2, hi.b3⟩

/-- Keep bytes `< n` and set remaining upper bytes to `.conc` (zero-extending sub-word loads). -/
@[expose] def zeroExtend (bs : ByteTag8) : Nat → ByteTag8
  | 0 => conc
  | 1 => ⟨bs.b0, .conc, .conc, .conc, .conc, .conc, .conc, .conc⟩
  | 2 => ⟨bs.b0, bs.b1, .conc, .conc, .conc, .conc, .conc, .conc⟩
  | 3 => ⟨bs.b0, bs.b1, bs.b2, .conc, .conc, .conc, .conc, .conc⟩
  | 4 => ⟨bs.b0, bs.b1, bs.b2, bs.b3, .conc, .conc, .conc, .conc⟩
  | 5 => ⟨bs.b0, bs.b1, bs.b2, bs.b3, bs.b4, .conc, .conc, .conc⟩
  | 6 => ⟨bs.b0, bs.b1, bs.b2, bs.b3, bs.b4, bs.b5, .conc, .conc⟩
  | 7 => ⟨bs.b0, bs.b1, bs.b2, bs.b3, bs.b4, bs.b5, bs.b6, .conc⟩
  | _ => bs

/-- True iff all 8 byte tags are `.conc`. -/
@[expose, inline] def isAllConc (bs : ByteTag8) : Bool :=
  bs.b0.isConc && bs.b1.isConc && bs.b2.isConc && bs.b3.isConc &&
  bs.b4.isConc && bs.b5.isConc && bs.b6.isConc && bs.b7.isConc

/-- True iff all 8 byte tags are `.unknown`. -/
@[expose, inline] def isAllUnknown (bs : ByteTag8) : Bool :=
  bs.b0.isUnknown && bs.b1.isUnknown && bs.b2.isUnknown && bs.b3.isUnknown &&
  bs.b4.isUnknown && bs.b5.isUnknown && bs.b6.isUnknown && bs.b7.isUnknown

/-- Helper for `asRelPtr?` avoiding inline `match` and derived `DecidableEq` inside `@[expose] def`
    so pointer reconstruction reduces in the Lean kernel across `module` boundaries. -/
@[expose] def asRelPtrAux (bs : ByteTag8) : ByteTag → Option (Nat × BitVec 64)
  | .relByte id 0 off =>
    if bs.b1.isRelByte id 1 off && bs.b2.isRelByte id 2 off &&
       bs.b3.isRelByte id 3 off && bs.b4.isRelByte id 4 off &&
       bs.b5.isRelByte id 5 off && bs.b6.isRelByte id 6 off &&
       bs.b7.isRelByte id 7 off
    then some (id, off) else none
  | _ => none

/-- Recognize whether `bs` equals `ByteTag8.ofRelPtr id off` for a unique `(id, off)`. -/
@[expose] def asRelPtr? (bs : ByteTag8) : Option (Nat × BitVec 64) :=
  bs.asRelPtrAux bs.b0

/-- Expected actual value of byte `i` of a 64-bit word tagged with `bs` under placement `ρ` and
    shadow word `concreteVal` (`none` when byte `i` is `.unknown` or `i ≥ 8`). -/
@[expose] def byteVal (ρ : Nat → BitVec 64) (concreteVal : BitVec 64) (i : Nat)
    (bs : ByteTag8) : Option (BitVec 8) :=
  if i < 8 then (bs.get i).eval? ρ (concreteVal.extractLsb' (8 * i) 8) else none

/-- Strictness combinator forcing all 8 byte tags to WHNF before `k`. -/
@[expose, inline] def force {α : Type u} (bs : ByteTag8) (k : ByteTag8 → α) : α :=
  bs.b0.force fun c0 => bs.b1.force fun c1 => bs.b2.force fun c2 => bs.b3.force fun c3 =>
  bs.b4.force fun c4 => bs.b5.force fun c5 => bs.b6.force fun c6 => bs.b7.force fun c7 =>
    k ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

@[simp] theorem force_eq {α : Type u} (bs : ByteTag8) (k : ByteTag8 → α) : bs.force k = k bs := by
  rcases bs with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp [force]

/-- Every relocatable region identifier referenced in `bs` is strictly less than `n`. -/
@[expose] def idsLt (n : Nat) (bs : ByteTag8) : Prop :=
  ∀ j < 8, (bs.get j).idsLt n

/-- Byte-wise agreement between shadow 64-bit word `concreteVal` and actual 64-bit word `actualVal`
    under placement map `ρ`. -/
@[expose] def agrees (ρ : Nat → BitVec 64) (concreteVal actualVal : BitVec 64)
    (bs : ByteTag8) : Prop :=
  ∀ j < 8, (bs.get j).agrees ρ
    (concreteVal.extractLsb' (8 * j) 8)
    (actualVal.extractLsb' (8 * j) 8)

@[simp] theorem get_conc (j : Nat) : conc.get j = .conc := by
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

@[simp] theorem get_unknown (j : Nat) : unknown.get j = .unknown := by
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

theorem get_ofRelPtr (id : Nat) (off : BitVec 64) {j : Nat} (hj : j < 8) :
    (ofRelPtr id off).get j = .relByte id j off := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get_set_same (bs : ByteTag8) {j : Nat} (hj : j < 8) (t : ByteTag) :
    (bs.set j t).get j = t := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get_set_ne (bs : ByteTag8) {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j)
    (t : ByteTag) :
    (bs.set j t).get i = bs.get i := by
  match i, hi, j, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _
  | 4, _, 4, _ | 5, _, 5, _ | 6, _, 6, _ | 7, _, 7, _ => exact absurd rfl hne
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _ | 4, _, 6, _ | 4, _, 7, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 6, _ | 5, _, 7, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 7, _
  | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 5, _ | 7, _, 6, _ => rfl

theorem get_set (bs : ByteTag8) {i j : Nat} (hi : i < 8) (hj : j < 8) (t : ByteTag) :
    (bs.set j t).get i = if i = j then t else bs.get i := by
  by_cases h : i = j
  · subst h; simp [get_set_same bs hi]
  · simp [h, get_set_ne bs hi hj h]

theorem get_trunc32 (bs : ByteTag8) {j : Nat} (hj : j < 8) :
    bs.trunc32.get j = if j < 4 then bs.get j else .conc := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get_hi32 (bs : ByteTag8) {j : Nat} (hj : j < 8) :
    bs.hi32.get j = if j < 4 then bs.get (j + 4) else .conc := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get_shl32 (bs : ByteTag8) {j : Nat} (hj : j < 8) :
    bs.shl32.get j = if j < 4 then .conc else bs.get (j - 4) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get_combineLoHi32 (lo hi : ByteTag8) {j : Nat} (hj : j < 8) :
    (combineLoHi32 lo hi).get j = if j < 4 then lo.get j else hi.get (j - 4) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem combineLoHi32_trunc32_hi32 (bs : ByteTag8) :
    combineLoHi32 bs.trunc32 bs.hi32 = bs := by
  rcases bs with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  rfl

theorem isAllConc_iff (bs : ByteTag8) : bs.isAllConc = true ↔ bs = conc := by
  rcases bs with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [isAllConc, conc, Bool.and_eq_true, ByteTag.isConc_iff, mk.injEq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

theorem isAllUnknown_iff (bs : ByteTag8) : bs.isAllUnknown = true ↔ bs = unknown := by
  rcases bs with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [isAllUnknown, unknown, Bool.and_eq_true, ByteTag.isUnknown_iff, mk.injEq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

theorem asRelPtr?_iff (bs : ByteTag8) (id : Nat) (off : BitVec 64) :
    bs.asRelPtr? = some (id, off) ↔ bs = ofRelPtr id off := by
  rcases bs with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  constructor
  · intro h
    unfold asRelPtr? at h
    cases b0 with
    | conc | unknown => simp [asRelPtrAux] at h
    | relByte id' idx' off' =>
      cases idx' with
      | zero =>
        simp only [asRelPtrAux] at h
        split at h
        · next heq =>
          injection h with hpair
          injection hpair with hid hoff
          subst hid; subst hoff
          simp only [Bool.and_eq_true, ByteTag.isRelByte_iff] at heq
          obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := heq
          simp [ofRelPtr, h1, h2, h3, h4, h5, h6, h7]
        · contradiction
      | succ _ => simp [asRelPtrAux] at h
  · intro h
    cases h
    simp [asRelPtr?, asRelPtrAux, ByteTag.isRelByte]

theorem agrees_conc_iff (ρ : Nat → BitVec 64) (c a : BitVec 64) :
    conc.agrees ρ c a ↔ a = c := by
  constructor
  · intro h
    apply bv64_eq_of_bytes
    intro j hj
    simpa [agrees, ByteTag.agrees] using h j hj
  · rintro rfl j hj
    simp [ByteTag.agrees]

theorem agrees_unknown (ρ : Nat → BitVec 64) (c a : BitVec 64) :
    unknown.agrees ρ c a := by
  intro j _
  simp [ByteTag.agrees]

theorem agrees_ofRelPtr_iff (ρ : Nat → BitVec 64) (id : Nat) (off c a : BitVec 64) :
    (ofRelPtr id off).agrees ρ c a ↔ c = shadowBaseOfId id + off ∧ a = ρ id + off := by
  constructor
  · intro h
    constructor <;> apply bv64_eq_of_bytes <;> intro j hj
    · have hj' := h j hj
      rw [get_ofRelPtr id off hj] at hj'
      exact hj'.2.1
    · have hj' := h j hj
      rw [get_ofRelPtr id off hj] at hj'
      exact hj'.2.2
  · rintro ⟨rfl, rfl⟩ j hj
    rw [get_ofRelPtr id off hj]
    exact ⟨hj, rfl, rfl⟩

theorem agrees_trunc32 {ρ : Nat → BitVec 64} {c a : BitVec 64} {bs : ByteTag8}
    (h : bs.agrees ρ c a) :
    bs.trunc32.agrees ρ (c &&& 0xffffffff#64) (a &&& 0xffffffff#64) := by
  intro j hj
  rw [get_trunc32 bs hj, extractLsb'_trunc32 c hj, extractLsb'_trunc32 a hj]
  split
  · exact h j hj
  · rfl

theorem agrees_hi32 {ρ : Nat → BitVec 64} {c a : BitVec 64} {bs : ByteTag8}
    (h : bs.agrees ρ c a) :
    bs.hi32.agrees ρ (c >>> 32) (a >>> 32) := by
  intro j hj
  rw [get_hi32 bs hj, extractLsb'_shr32 c hj, extractLsb'_shr32 a hj]
  split
  · next hj4 => exact h (j + 4) (by omega)
  · rfl

theorem agrees_shl32 {ρ : Nat → BitVec 64} {c a : BitVec 64} {bs : ByteTag8}
    (h : bs.agrees ρ c a) :
    bs.shl32.agrees ρ (c <<< 32) (a <<< 32) := by
  intro j hj
  rw [get_shl32 bs hj, extractLsb'_shl32 c hj, extractLsb'_shl32 a hj]
  split
  · rfl
  · next hj4 => exact h (j - 4) (by omega)

theorem agrees_combineLoHi32 {ρ : Nat → BitVec 64} {cLo aLo cHi aHi : BitVec 64}
    {lo hi : ByteTag8}
    (hlo : lo.agrees ρ cLo aLo) (hhi : hi.agrees ρ cHi aHi) :
    (combineLoHi32 lo hi).agrees ρ
      ((cLo &&& 0xffffffff#64) ||| (cHi <<< 32))
      ((aLo &&& 0xffffffff#64) ||| (aHi <<< 32)) := by
  intro j hj
  rw [get_combineLoHi32 lo hi hj, extractLsb'_combineLoHi32 cLo cHi hj,
    extractLsb'_combineLoHi32 aLo aHi hj]
  split
  · exact hlo j hj
  · next hj4 => exact hhi (j - 4) (by omega)

theorem byteVal_sound {ρ : Nat → BitVec 64} {c a : BitVec 64} {i : Nat} {b : BitVec 8}
    {bs : ByteTag8}
    (h : bs.agrees ρ c a) (hval : bs.byteVal ρ c i = some b) :
    a.extractLsb' (8 * i) 8 = b := by
  unfold byteVal at hval
  split at hval
  · next hi => exact ByteTag.eval?_sound (h i hi) hval
  · contradiction

theorem idsLt_mono {n1 n2 : Nat} {bs : ByteTag8} (hle : n1 ≤ n2) (h : bs.idsLt n1) :
    bs.idsLt n2 :=
  fun j hj => ByteTag.idsLt_mono hle (h j hj)

theorem agrees_of_env_eq {ρ1 ρ2 : Nat → BitVec 64} {n : Nat} {c a : BitVec 64} {bs : ByteTag8}
    (hids : bs.idsLt n) (henv : ∀ id < n, ρ2 id = ρ1 id) (h : bs.agrees ρ1 c a) :
    bs.agrees ρ2 c a :=
  fun j hj => ByteTag.agrees_of_env_eq (hids j hj) henv (h j hj)

end ByteTag8

/-- 64-bit general-purpose register provenance tag:
    - `.conc`: concrete value matching the shadow register.
    - `.unknown`: unconstrained register value.
    - `.relPtr id off`: relocatable pointer `(ρ id + off)` in the actual state and
      `(shadowBaseOfId id + off)` in the shadow state.
    - `.negRelPtr id off`: negated relocatable pointer `(off - ρ id)` in the actual state and
      `(off - shadowBaseOfId id)` in the shadow state (arising from `MVN`/`NEG` in pointer
      difference lowering).
    - `.bytes bt`: mixed byte-granular provenance. -/
inductive RegTag where
  | conc
  | unknown
  | relPtr (id : Nat) (off : BitVec 64)
  | negRelPtr (id : Nat) (off : BitVec 64)
  | bytes (bt : ByteTag8)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for RegTag
end

namespace RegTag

/-- True iff `t = .conc`. -/
@[expose, inline] def isConc : RegTag → Bool
  | .conc => true
  | _ => false

/-- True iff `t = .unknown`. -/
@[expose, inline] def isUnknown : RegTag → Bool
  | .unknown => true
  | _ => false

/-- Strictness combinator forcing `t` to WHNF before `k`. -/
@[expose, inline] def force {α : Type u} : RegTag → (RegTag → α) → α
  | .conc, k => k .conc
  | .unknown, k => k .unknown
  | .relPtr id off, k => forceNat id fun id' => forceBv64 off fun off' => k (.relPtr id' off')
  | .negRelPtr id off, k =>
    forceNat id fun id' => forceBv64 off fun off' => k (.negRelPtr id' off')
  | .bytes bt, k => bt.force fun bt' => k (.bytes bt')

@[simp] theorem force_eq {α : Type u} (t : RegTag) (k : RegTag → α) : t.force k = k t := by
  cases t <;> simp [force]

/-- Expand any `RegTag` to an 8-byte `ByteTag8` representation (exact except for `.negRelPtr`,
    which soundly over-approximates as `ByteTag8.unknown`). -/
@[expose] def toByteTag8 : RegTag → ByteTag8
  | .conc => ByteTag8.conc
  | .unknown => ByteTag8.unknown
  | .relPtr id off => ByteTag8.ofRelPtr id off
  | .negRelPtr _ _ => ByteTag8.unknown
  | .bytes bt => bt

/-- Extract the provenance tag of byte `j ∈ [0, 7]`. -/
@[expose, inline] def byteTag (t : RegTag) (j : Nat) : ByteTag :=
  t.toByteTag8.get j

/-- Helper for `ofByteTag8` avoiding inline `match` inside `@[expose] def`. -/
@[expose] def ofByteTag8Aux (bs : ByteTag8) : Option (Nat × BitVec 64) → RegTag
  | some (id, off) => .relPtr id off
  | none => .bytes bs

/-- Canonicalize an 8-byte tag bundle into a compact `RegTag` (reconstructing `.conc`, `.unknown`,
    and intact `.relPtr id off` pointers). -/
@[expose] def ofByteTag8 (bs : ByteTag8) : RegTag :=
  if bs.isAllConc then .conc
  else if bs.isAllUnknown then .unknown
  else ofByteTag8Aux bs bs.asRelPtr?

/-- 32-bit zero-extending truncation tag transfer (low 32 bits preserved, high 32 bits `.conc`). -/
@[expose] def trunc32 : RegTag → RegTag
  | .conc => .conc
  | .unknown => .bytes ByteTag8.unknown.trunc32
  | .relPtr id off => .bytes (ByteTag8.ofRelPtr id off).trunc32
  | .negRelPtr _ _ => .bytes ByteTag8.unknown.trunc32
  | .bytes bt => ofByteTag8 bt.trunc32

/-- Alias for `trunc32` when splitting a 64-bit value into its low 32 bits. -/
@[expose, inline] def lo32 (t : RegTag) : RegTag :=
  t.trunc32

/-- High 32 bits right-shifted to lanes `0..3`, with lanes `4..7` set to `.conc` (`x >>> 32`). -/
@[expose] def hi32 : RegTag → RegTag
  | .conc => .conc
  | .unknown => .bytes ByteTag8.unknown.hi32
  | .relPtr id off => .bytes (ByteTag8.ofRelPtr id off).hi32
  | .negRelPtr _ _ => .bytes ByteTag8.unknown.hi32
  | .bytes bt => ofByteTag8 bt.hi32

/-- Low 32 bits left-shifted to lanes `4..7`, with lanes `0..3` set to `.conc` (`x <<< 32`). -/
@[expose] def shl32 : RegTag → RegTag
  | .conc => .conc
  | .unknown => .bytes ByteTag8.unknown.shl32
  | .relPtr id off => .bytes (ByteTag8.ofRelPtr id off).shl32
  | .negRelPtr _ _ => .bytes ByteTag8.unknown.shl32
  | .bytes bt => ofByteTag8 bt.shl32

/-- Recombine low 32 bits of `lo` and low 32 bits of `hi` shifted left by 32 into a 64-bit tag
    (automatically recovering `.relPtr id off` when reassembling a split pointer). -/
@[expose] def combineLoHi32 (lo hi : RegTag) : RegTag :=
  ofByteTag8 (ByteTag8.combineLoHi32 lo.toByteTag8 hi.toByteTag8)

/-- Bitwise NOT (`MVN`) tag transfer: maps `.relPtr id off` ↔ `.negRelPtr id (~~~off)`. -/
@[expose] def bitNot : RegTag → RegTag
  | .conc => .conc
  | .relPtr id off => .negRelPtr id (~~~off)
  | .negRelPtr id off => .relPtr id (~~~off)
  | _ => .unknown

/-- Two's-complement unary negation (`NEG`) tag transfer: maps `.relPtr id off` ↔ `.negRelPtr id (-off)`. -/
@[expose] def neg : RegTag → RegTag
  | .conc => .conc
  | .relPtr id off => .negRelPtr id (-off)
  | .negRelPtr id off => .relPtr id (-off)
  | _ => .unknown

/-- Add a concrete 64-bit offset `delta` to a register tag. -/
@[expose] def addOff (delta : BitVec 64) : RegTag → RegTag
  | .conc => .conc
  | .relPtr id off => .relPtr id (off + delta)
  | .negRelPtr id off => .negRelPtr id (off + delta)
  | _ => .unknown

/-- Subtract a concrete 64-bit offset `delta` from a register tag. -/
@[expose] def subOff (delta : BitVec 64) : RegTag → RegTag
  | .conc => .conc
  | .relPtr id off => .relPtr id (off - delta)
  | .negRelPtr id off => .negRelPtr id (off - delta)
  | _ => .unknown

/-- Binary addition transfer given operand tags `(t1, t2)` and concrete shadow values `(v1, v2)`.
    Adding a `.negRelPtr` and `.relPtr` from the same region cancels `ρ id` and yields `.conc`. -/
@[expose] def add (v1 v2 : BitVec 64) : RegTag → RegTag → RegTag
  | .conc, .conc => .conc
  | .relPtr id off, .conc => .relPtr id (off + v2)
  | .conc, .relPtr id off => .relPtr id (off + v1)
  | .negRelPtr id off, .conc => .negRelPtr id (off + v2)
  | .conc, .negRelPtr id off => .negRelPtr id (off + v1)
  | .negRelPtr id1 _, .relPtr id2 _ => if id1 == id2 then .conc else .unknown
  | .relPtr id1 _, .negRelPtr id2 _ => if id1 == id2 then .conc else .unknown
  | _, _ => .unknown

/-- Binary subtraction transfer given operand tags `(t1, t2)` and concrete shadow value `v2`
    (subtracting two pointers or two negated pointers from the same region cancels `ρ id` and
    yields `.conc`). -/
@[expose] def sub (v2 : BitVec 64) : RegTag → RegTag → RegTag
  | .conc, .conc => .conc
  | .relPtr id off, .conc => .relPtr id (off - v2)
  | .negRelPtr id off, .conc => .negRelPtr id (off - v2)
  | .relPtr id1 _, .relPtr id2 _ => if id1 == id2 then .conc else .unknown
  | .negRelPtr id1 _, .negRelPtr id2 _ => if id1 == id2 then .conc else .unknown
  | _, _ => .unknown

/-- Bitwise AND with a concrete immediate mask `mask`:
    - When `mask` selects only bits inside `0..11` (`mask &&& ~~~0xfff#64 == 0#64`), page-aligned
      `relPtr` bases contribute `0` in bits `0..11`, so the result is `.conc`.
    - When `mask` keeps all bits `12..63` (`(~~~mask) &&& ~~~0xfff#64 == 0#64`), e.g. aligning a
      pointer down within a page (`~~~15#64`, `~~~4095#64`), `relPtr id off` becomes
      `.relPtr id (off &&& mask)`. -/
@[expose] def andImm (mask : BitVec 64) : RegTag → RegTag
  | .conc => .conc
  | .relPtr id off =>
    if mask &&& ~~~0xfff#64 == 0#64 then .conc
    else if (~~~mask) &&& ~~~0xfff#64 == 0#64 then .relPtr id (off &&& mask)
    else .unknown
  | _ => .unknown

/-- Bitwise OR with a low-12-bit concrete immediate `imm` (`imm &&& ~~~0xfff#64 == 0#64`). -/
@[expose] def orLow12 (imm : BitVec 64) : RegTag → RegTag
  | .conc => .conc
  | .relPtr id off =>
    if imm &&& ~~~0xfff#64 == 0#64 then .relPtr id (off ||| imm) else .unknown
  | _ => .unknown

/-- Bitwise XOR with a low-12-bit concrete immediate `imm` (`imm &&& ~~~0xfff#64 == 0#64`). -/
@[expose] def xorLow12 (imm : BitVec 64) : RegTag → RegTag
  | .conc => .conc
  | .relPtr id off =>
    if imm &&& ~~~0xfff#64 == 0#64 then .relPtr id (off ^^^ imm) else .unknown
  | _ => .unknown

/-- Every relocatable region identifier referenced by `t` is strictly less than `n`. -/
@[expose] def idsLt (n : Nat) : RegTag → Prop
  | .conc => True
  | .unknown => True
  | .relPtr id _ => id < n
  | .negRelPtr id _ => id < n
  | .bytes bt => bt.idsLt n

/-- Register-level agreement between shadow 64-bit value `concreteVal` and actual 64-bit value
    `actualVal` under placement map `ρ`. -/
@[expose] def agrees (ρ : Nat → BitVec 64) (concreteVal actualVal : BitVec 64) : RegTag → Prop
  | .conc => actualVal = concreteVal
  | .unknown => True
  | .relPtr id off => concreteVal = shadowBaseOfId id + off ∧ actualVal = ρ id + off
  | .negRelPtr id off => actualVal = off - ρ id ∧ concreteVal = off - shadowBaseOfId id
  | .bytes bt => bt.agrees ρ concreteVal actualVal

theorem agrees_toByteTag8 {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    t.toByteTag8.agrees ρ c a := by
  cases t with
  | conc => exact (ByteTag8.agrees_conc_iff ρ c a).mpr h
  | unknown => exact ByteTag8.agrees_unknown ρ c a
  | relPtr id off => exact (ByteTag8.agrees_ofRelPtr_iff ρ id off c a).mpr h
  | negRelPtr _ _ => exact ByteTag8.agrees_unknown ρ c a
  | bytes _ => exact h

theorem agrees_toByteTag8_iff (ρ : Nat → BitVec 64) (c a : BitVec 64) {t : RegTag}
    (hnot : ∀ id off, t ≠ .negRelPtr id off) :
    t.toByteTag8.agrees ρ c a ↔ t.agrees ρ c a := by
  cases t with
  | conc => exact ByteTag8.agrees_conc_iff ρ c a
  | unknown =>
    exact ⟨fun _ => trivial, fun _ => ByteTag8.agrees_unknown ρ c a⟩
  | relPtr id off => exact ByteTag8.agrees_ofRelPtr_iff ρ id off c a
  | negRelPtr id off => exact absurd rfl (hnot id off)
  | bytes _ => exact Iff.rfl

theorem agrees_ofByteTag8_iff (ρ : Nat → BitVec 64) (c a : BitVec 64) (bs : ByteTag8) :
    (ofByteTag8 bs).agrees ρ c a ↔ bs.agrees ρ c a := by
  unfold ofByteTag8
  by_cases hc : bs.isAllConc = true
  · have hbs : bs = ByteTag8.conc := (ByteTag8.isAllConc_iff bs).mp hc
    subst hbs
    simp only [hc, ↓reduceIte]
    exact (ByteTag8.agrees_conc_iff ρ c a).symm
  · simp only [hc]
    by_cases hu : bs.isAllUnknown = true
    · have hbs : bs = ByteTag8.unknown := (ByteTag8.isAllUnknown_iff bs).mp hu
      subst hbs
      simp only [hu, ↓reduceIte]
      exact ⟨fun _ => ByteTag8.agrees_unknown ρ c a, fun _ => trivial⟩
    · simp only [hu]
      cases hr : bs.asRelPtr? with
      | none => rfl
      | some p =>
        rcases p with ⟨id, off⟩
        have hbs : bs = ByteTag8.ofRelPtr id off := (ByteTag8.asRelPtr?_iff bs id off).mp hr
        subst hbs
        simp only [ofByteTag8Aux]
        exact (ByteTag8.agrees_ofRelPtr_iff ρ id off c a).symm

theorem agrees_byteTag {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) {j : Nat} (hj : j < 8) :
    (t.byteTag j).agrees ρ (c.extractLsb' (8 * j) 8) (a.extractLsb' (8 * j) 8) :=
  (agrees_toByteTag8 h) j hj

theorem agrees_trunc32 {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    t.trunc32.agrees ρ (c &&& 0xffffffff#64) (a &&& 0xffffffff#64) := by
  cases t with
  | conc =>
    simp only [agrees] at h
    simp [trunc32, agrees, h]
  | unknown | negRelPtr _ _ =>
    exact ByteTag8.agrees_trunc32 (ByteTag8.agrees_unknown ρ c a)
  | relPtr id off =>
    exact ByteTag8.agrees_trunc32 ((ByteTag8.agrees_ofRelPtr_iff ρ id off c a).mpr h)
  | bytes _ =>
    exact (agrees_ofByteTag8_iff ρ _ _ _).mpr (ByteTag8.agrees_trunc32 h)

theorem agrees_trunc32_zeroExtend {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    t.trunc32.agrees ρ ((c.truncate 32).zeroExtend 64) ((a.truncate 32).zeroExtend 64) := by
  rw [zeroExtend_truncate32_eq_and, zeroExtend_truncate32_eq_and]
  exact agrees_trunc32 h

theorem agrees_lo32 {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    t.lo32.agrees ρ (c &&& 0xffffffff#64) (a &&& 0xffffffff#64) :=
  agrees_trunc32 h

theorem agrees_hi32 {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    t.hi32.agrees ρ (c >>> 32) (a >>> 32) := by
  cases t with
  | conc =>
    simp only [agrees] at h
    simp [hi32, agrees, h]
  | unknown | negRelPtr _ _ =>
    exact ByteTag8.agrees_hi32 (ByteTag8.agrees_unknown ρ c a)
  | relPtr id off =>
    exact ByteTag8.agrees_hi32 ((ByteTag8.agrees_ofRelPtr_iff ρ id off c a).mpr h)
  | bytes _ =>
    exact (agrees_ofByteTag8_iff ρ _ _ _).mpr (ByteTag8.agrees_hi32 h)

theorem agrees_shl32 {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    t.shl32.agrees ρ (c <<< 32) (a <<< 32) := by
  cases t with
  | conc =>
    simp only [agrees] at h
    simp [shl32, agrees, h]
  | unknown | negRelPtr _ _ =>
    exact ByteTag8.agrees_shl32 (ByteTag8.agrees_unknown ρ c a)
  | relPtr id off =>
    exact ByteTag8.agrees_shl32 ((ByteTag8.agrees_ofRelPtr_iff ρ id off c a).mpr h)
  | bytes _ =>
    exact (agrees_ofByteTag8_iff ρ _ _ _).mpr (ByteTag8.agrees_shl32 h)

theorem agrees_combineLoHi32 {ρ : Nat → BitVec 64} {cLo aLo cHi aHi : BitVec 64}
    {lo hi : RegTag}
    (hlo : lo.agrees ρ cLo aLo) (hhi : hi.agrees ρ cHi aHi) :
    (combineLoHi32 lo hi).agrees ρ
      ((cLo &&& 0xffffffff#64) ||| (cHi <<< 32))
      ((aLo &&& 0xffffffff#64) ||| (aHi <<< 32)) := by
  unfold combineLoHi32
  rw [agrees_ofByteTag8_iff]
  exact ByteTag8.agrees_combineLoHi32 (agrees_toByteTag8 hlo) (agrees_toByteTag8 hhi)

theorem combineLoHi32_relPtr (id : Nat) (off : BitVec 64) :
    combineLoHi32 (RegTag.relPtr id off).lo32 (RegTag.relPtr id off).hi32 = .relPtr id off := by
  unfold combineLoHi32 lo32 trunc32 hi32 toByteTag8
  rw [ByteTag8.combineLoHi32_trunc32_hi32]
  unfold ofByteTag8
  have h1 : (ByteTag8.ofRelPtr id off).isAllConc = false := by
    simp [ByteTag8.ofRelPtr, ByteTag8.isAllConc, ByteTag.isConc]
  have h2 : (ByteTag8.ofRelPtr id off).isAllUnknown = false := by
    simp [ByteTag8.ofRelPtr, ByteTag8.isAllUnknown, ByteTag.isUnknown]
  have h3 : (ByteTag8.ofRelPtr id off).asRelPtr? = some (id, off) :=
    (ByteTag8.asRelPtr?_iff _ id off).mpr rfl
  simp [h1, h2, h3, ofByteTag8Aux]

/-- Algebraic identity for bitwise NOT on a relocatable pointer (`MVN`):
    `~~~(b + off) = (~~~off) - b`. -/
theorem bv64_not_add (b off : BitVec 64) : ~~~(b + off) = (~~~off) - b := by
  rw [BitVec.add_comm, BitVec.not_add_eq_not_neg]

/-- Algebraic identity for bitwise NOT on a negated relocatable pointer:
    `~~~(off - b) = b + ~~~off`. -/
theorem bv64_not_sub (b off : BitVec 64) : ~~~(off - b) = b + ~~~off := by
  rw [BitVec.not_sub_eq_not_add, BitVec.add_comm]

/-- Algebraic identity for unary negation on a relocatable pointer (`NEG`):
    `-(b + off) = (-off) - b`. -/
theorem bv64_neg_add (b off : BitVec 64) : -(b + off) = (-off) - b := by
  rw [BitVec.add_comm, BitVec.neg_add]

/-- Algebraic identity for unary negation on a negated relocatable pointer:
    `-(off - b) = b + (-off)`. -/
theorem bv64_neg_sub (b off : BitVec 64) : -(off - b) = b + (-off) := by
  rw [BitVec.neg_sub, BitVec.add_comm]

/-- Soundness of bitwise NOT (`MVN`) on `.relPtr id off`, producing `.negRelPtr id (~~~off)`. -/
theorem agrees_not_relPtr {ρ : Nat → BitVec 64} {id : Nat} {off c a : BitVec 64}
    (h : (RegTag.relPtr id off).agrees ρ c a) :
    (RegTag.negRelPtr id (~~~off)).agrees ρ (~~~c) (~~~a) := by
  obtain ⟨hc, ha⟩ := h
  exact ⟨by rw [ha, bv64_not_add], by rw [hc, bv64_not_add]⟩

/-- Soundness of unary negation (`NEG`) on `.relPtr id off`, producing `.negRelPtr id (-off)`. -/
theorem agrees_neg_relPtr {ρ : Nat → BitVec 64} {id : Nat} {off c a : BitVec 64}
    (h : (RegTag.relPtr id off).agrees ρ c a) :
    (RegTag.negRelPtr id (-off)).agrees ρ (-c) (-a) := by
  obtain ⟨hc, ha⟩ := h
  exact ⟨by rw [ha, bv64_neg_add], by rw [hc, bv64_neg_add]⟩

/-- Exact cancellation of `.negRelPtr id off1 + .relPtr id off2` to `.conc` (`off1 + off2`). -/
theorem agrees_add_negRelPtr_relPtr {ρ : Nat → BitVec 64} {id : Nat}
    {off1 off2 c1 a1 c2 a2 : BitVec 64}
    (h1 : (RegTag.negRelPtr id off1).agrees ρ c1 a1)
    (h2 : (RegTag.relPtr id off2).agrees ρ c2 a2) :
    RegTag.conc.agrees ρ (c1 + c2) (a1 + a2) := by
  obtain ⟨ha1, hc1⟩ := h1
  obtain ⟨hc2, ha2⟩ := h2
  simp only [agrees, hc1, ha1, hc2, ha2]
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- Symmetric cancellation of `.relPtr id off1 + .negRelPtr id off2` to `.conc` (`off1 + off2`). -/
theorem agrees_add_relPtr_negRelPtr {ρ : Nat → BitVec 64} {id : Nat}
    {off1 off2 c1 a1 c2 a2 : BitVec 64}
    (h1 : (RegTag.relPtr id off1).agrees ρ c1 a1)
    (h2 : (RegTag.negRelPtr id off2).agrees ρ c2 a2) :
    RegTag.conc.agrees ρ (c1 + c2) (a1 + a2) := by
  have h := agrees_add_negRelPtr_relPtr h2 h1
  simp only [agrees] at h ⊢
  rw [BitVec.add_comm a1 a2, BitVec.add_comm c1 c2]
  exact h

theorem agrees_bitNot {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    t.bitNot.agrees ρ (~~~c) (~~~a) := by
  cases t with
  | conc => simp only [agrees] at h; simp [bitNot, agrees, h]
  | unknown | bytes _ => trivial
  | relPtr id off => exact agrees_not_relPtr h
  | negRelPtr id off =>
    obtain ⟨ha, hc⟩ := h
    exact ⟨by rw [hc, bv64_not_sub], by rw [ha, bv64_not_sub]⟩

theorem agrees_neg {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    t.neg.agrees ρ (-c) (-a) := by
  cases t with
  | conc => simp only [agrees] at h; simp [neg, agrees, h]
  | unknown | bytes _ => trivial
  | relPtr id off => exact agrees_neg_relPtr h
  | negRelPtr id off =>
    obtain ⟨ha, hc⟩ := h
    exact ⟨by rw [hc, bv64_neg_sub], by rw [ha, bv64_neg_sub]⟩

theorem agrees_addOff {ρ : Nat → BitVec 64} {c a delta : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    (t.addOff delta).agrees ρ (c + delta) (a + delta) := by
  cases t with
  | conc => simp only [agrees] at h; simp [addOff, agrees, h]
  | unknown => trivial
  | relPtr id off =>
    obtain ⟨hc, ha⟩ := h
    exact ⟨by rw [hc, BitVec.add_assoc], by rw [ha, BitVec.add_assoc]⟩
  | negRelPtr id off =>
    obtain ⟨ha, hc⟩ := h
    exact ⟨by rw [ha, BitVec.sub_add_comm], by rw [hc, BitVec.sub_add_comm]⟩
  | bytes _ => trivial

theorem agrees_subOff {ρ : Nat → BitVec 64} {c a delta : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    (t.subOff delta).agrees ρ (c - delta) (a - delta) := by
  cases t with
  | conc => simp only [agrees] at h; simp [subOff, agrees, h]
  | unknown => trivial
  | relPtr id off =>
    obtain ⟨hc, ha⟩ := h
    refine ⟨?_, ?_⟩
    · rw [hc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · rw [ha, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  | negRelPtr id off =>
    obtain ⟨ha, hc⟩ := h
    refine ⟨?_, ?_⟩
    · rw [ha, BitVec.sub_sub, BitVec.add_comm (ρ id), ← BitVec.sub_sub]
    · rw [hc, BitVec.sub_sub, BitVec.add_comm (shadowBaseOfId id), ← BitVec.sub_sub]
  | bytes _ => trivial

theorem agrees_add {ρ : Nat → BitVec 64} {c1 a1 c2 a2 : BitVec 64} {t1 t2 : RegTag}
    (h1 : t1.agrees ρ c1 a1) (h2 : t2.agrees ρ c2 a2) :
    (add c1 c2 t1 t2).agrees ρ (c1 + c2) (a1 + a2) := by
  cases t1 with
  | conc =>
    simp only [agrees] at h1
    cases t2 with
    | conc => simp only [agrees] at h2; simp [add, agrees, h1, h2]
    | relPtr id off =>
      obtain ⟨hc2, ha2⟩ := h2
      refine ⟨?_, ?_⟩
      · rw [hc2, BitVec.add_comm c1, BitVec.add_assoc]
      · rw [ha2, h1, BitVec.add_comm c1, BitVec.add_assoc]
    | negRelPtr id off =>
      obtain ⟨ha2, hc2⟩ := h2
      refine ⟨?_, ?_⟩
      · rw [ha2, h1, BitVec.add_comm c1, BitVec.sub_add_comm]
      · rw [hc2, BitVec.add_comm c1, BitVec.sub_add_comm]
    | unknown | bytes _ => trivial
  | relPtr id1 off1 =>
    cases t2 with
    | conc =>
      obtain ⟨hc1, ha1⟩ := h1
      simp only [agrees] at h2
      exact ⟨by rw [hc1, BitVec.add_assoc], by rw [ha1, h2, BitVec.add_assoc]⟩
    | negRelPtr id2 off2 =>
      unfold add
      cases hid : (id1 == id2)
      · simp [hid, agrees]
      · simp only [hid, ↓reduceIte]
        have hid_eq : id1 = id2 := beq_iff_eq.mp hid
        subst hid_eq
        exact agrees_add_relPtr_negRelPtr h1 h2
    | unknown | relPtr _ _ | bytes _ => trivial
  | negRelPtr id1 off1 =>
    cases t2 with
    | conc =>
      obtain ⟨ha1, hc1⟩ := h1
      simp only [agrees] at h2
      exact ⟨by rw [ha1, h2, BitVec.sub_add_comm], by rw [hc1, BitVec.sub_add_comm]⟩
    | relPtr id2 off2 =>
      unfold add
      cases hid : (id1 == id2)
      · simp [hid, agrees]
      · simp only [hid, ↓reduceIte]
        have hid_eq : id1 = id2 := beq_iff_eq.mp hid
        subst hid_eq
        exact agrees_add_negRelPtr_relPtr h1 h2
    | unknown | negRelPtr _ _ | bytes _ => trivial
  | unknown | bytes _ =>
    cases t2 <;> trivial

private theorem bv64_add_sub_add_cancel (b x y : BitVec 64) : (b + x) - (b + y) = x - y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.add_comm b x, BitVec.add_assoc x b, ← BitVec.add_assoc b (-b),
    BitVec.add_right_neg, BitVec.zero_add, BitVec.add_neg_eq_sub]

private theorem bv64_sub_sub_sub_cancel (b x y : BitVec 64) : (x - b) - (y - b) = x - y := by
  rw [BitVec.sub_eq_add_neg (x - b), BitVec.neg_sub, BitVec.add_comm (-y) b,
    ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_neg_eq_sub]

theorem agrees_sub {ρ : Nat → BitVec 64} {c1 a1 c2 a2 : BitVec 64} {t1 t2 : RegTag}
    (h1 : t1.agrees ρ c1 a1) (h2 : t2.agrees ρ c2 a2) :
    (sub c2 t1 t2).agrees ρ (c1 - c2) (a1 - a2) := by
  cases t1 with
  | conc =>
    cases t2 with
    | conc => simp only [agrees] at h1 h2; simp [sub, agrees, h1, h2]
    | unknown | relPtr _ _ | negRelPtr _ _ | bytes _ => trivial
  | relPtr id1 off1 =>
    cases t2 with
    | conc =>
      obtain ⟨hc1, ha1⟩ := h1
      simp only [agrees] at h2
      refine ⟨?_, ?_⟩
      · rw [hc1, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      · rw [ha1, h2, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    | relPtr id2 off2 =>
      unfold sub
      cases hid : (id1 == id2)
      · simp [hid, agrees]
      · simp only [hid, ↓reduceIte, agrees]
        have hid_eq : id1 = id2 := beq_iff_eq.mp hid
        subst hid_eq
        obtain ⟨hc1, ha1⟩ := h1
        obtain ⟨hc2, ha2⟩ := h2
        rw [hc1, ha1, hc2, ha2, bv64_add_sub_add_cancel, bv64_add_sub_add_cancel]
    | unknown | negRelPtr _ _ | bytes _ => trivial
  | negRelPtr id1 off1 =>
    cases t2 with
    | conc =>
      obtain ⟨ha1, hc1⟩ := h1
      simp only [agrees] at h2
      refine ⟨?_, ?_⟩
      · rw [ha1, h2, BitVec.sub_sub, BitVec.add_comm (ρ id1), ← BitVec.sub_sub]
      · rw [hc1, BitVec.sub_sub, BitVec.add_comm (shadowBaseOfId id1), ← BitVec.sub_sub]
    | negRelPtr id2 off2 =>
      unfold sub
      cases hid : (id1 == id2)
      · simp [hid, agrees]
      · simp only [hid, ↓reduceIte, agrees]
        have hid_eq : id1 = id2 := beq_iff_eq.mp hid
        subst hid_eq
        obtain ⟨ha1, hc1⟩ := h1
        obtain ⟨ha2, hc2⟩ := h2
        rw [hc1, ha1, hc2, ha2, bv64_sub_sub_sub_cancel, bv64_sub_sub_sub_cancel]
    | unknown | relPtr _ _ | bytes _ => trivial
  | unknown | bytes _ =>
    cases t2 <;> trivial

theorem agrees_andImm {ρ : Nat → BitVec 64} {c a mask : BitVec 64} {t : RegTag}
    (halign : ∀ id off, t = .relPtr id off →
      (shadowBaseOfId id).toNat % PAGE_SIZE = 0 ∧ (ρ id).toNat % PAGE_SIZE = 0)
    (h : t.agrees ρ c a) :
    (t.andImm mask).agrees ρ (c &&& mask) (a &&& mask) := by
  cases t with
  | conc => simp only [agrees] at h; simp [andImm, agrees, h]
  | unknown | negRelPtr _ _ | bytes _ => trivial
  | relPtr id off =>
    obtain ⟨hsh_mod, hreal_mod⟩ := halign id off rfl
    obtain ⟨hc, ha⟩ := h
    unfold andImm
    cases hm1 : (mask &&& ~~~0xfff#64 == 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hm2 : ((~~~mask) &&& ~~~0xfff#64 == 0#64)
      · simp [agrees]
      · simp only [↓reduceIte, agrees]
        have hm2' : (~~~mask) &&& ~~~0xfff#64 = 0#64 := eq_of_beq hm2
        rw [hc, ha]
        exact ⟨bv64_add_pageAligned_andAlignLow12 hsh_mod hm2',
          bv64_add_pageAligned_andAlignLow12 hreal_mod hm2'⟩
    · simp only [↓reduceIte, agrees]
      have hm1' : mask &&& ~~~0xfff#64 = 0#64 := eq_of_beq hm1
      rw [hc, ha, bv64_add_pageAligned_andLow12 hsh_mod hm1',
        bv64_add_pageAligned_andLow12 hreal_mod hm1']

theorem agrees_orLow12 {ρ : Nat → BitVec 64} {c a imm : BitVec 64} {t : RegTag}
    (halign : ∀ id off, t = .relPtr id off →
      (shadowBaseOfId id).toNat % PAGE_SIZE = 0 ∧ (ρ id).toNat % PAGE_SIZE = 0)
    (h : t.agrees ρ c a) :
    (t.orLow12 imm).agrees ρ (c ||| imm) (a ||| imm) := by
  cases t with
  | conc => simp only [agrees] at h; simp [orLow12, agrees, h]
  | unknown | negRelPtr _ _ | bytes _ => trivial
  | relPtr id off =>
    obtain ⟨hsh_mod, hreal_mod⟩ := halign id off rfl
    obtain ⟨hc, ha⟩ := h
    unfold orLow12
    cases hm : (imm &&& ~~~0xfff#64 == 0#64)
    · simp [agrees]
    · simp only [↓reduceIte, agrees]
      have hm' : imm &&& ~~~0xfff#64 = 0#64 := eq_of_beq hm
      rw [hc, ha]
      exact ⟨bv64_add_pageAligned_orLow12 hsh_mod hm',
        bv64_add_pageAligned_orLow12 hreal_mod hm'⟩

theorem agrees_xorLow12 {ρ : Nat → BitVec 64} {c a imm : BitVec 64} {t : RegTag}
    (halign : ∀ id off, t = .relPtr id off →
      (shadowBaseOfId id).toNat % PAGE_SIZE = 0 ∧ (ρ id).toNat % PAGE_SIZE = 0)
    (h : t.agrees ρ c a) :
    (t.xorLow12 imm).agrees ρ (c ^^^ imm) (a ^^^ imm) := by
  cases t with
  | conc => simp only [agrees] at h; simp [xorLow12, agrees, h]
  | unknown | negRelPtr _ _ | bytes _ => trivial
  | relPtr id off =>
    obtain ⟨hsh_mod, hreal_mod⟩ := halign id off rfl
    obtain ⟨hc, ha⟩ := h
    unfold xorLow12
    cases hm : (imm &&& ~~~0xfff#64 == 0#64)
    · simp [agrees]
    · simp only [↓reduceIte, agrees]
      have hm' : imm &&& ~~~0xfff#64 = 0#64 := eq_of_beq hm
      rw [hc, ha]
      exact ⟨bv64_add_pageAligned_xorLow12 hsh_mod hm',
        bv64_add_pageAligned_xorLow12 hreal_mod hm'⟩

theorem idsLt_mono {n1 n2 : Nat} {t : RegTag} (hle : n1 ≤ n2) (h : t.idsLt n1) :
    t.idsLt n2 := by
  cases t with
  | conc | unknown => trivial
  | relPtr id off => exact Nat.lt_of_lt_of_le h hle
  | negRelPtr id off => exact Nat.lt_of_lt_of_le h hle
  | bytes bt => exact ByteTag8.idsLt_mono hle h

theorem agrees_of_env_eq {ρ1 ρ2 : Nat → BitVec 64} {n : Nat} {c a : BitVec 64} {t : RegTag}
    (hids : t.idsLt n) (henv : ∀ id < n, ρ2 id = ρ1 id) (h : t.agrees ρ1 c a) :
    t.agrees ρ2 c a := by
  cases t with
  | conc => exact h
  | unknown => trivial
  | relPtr id off =>
    obtain ⟨hc, ha⟩ := h
    exact ⟨hc, by rw [henv id hids]; exact ha⟩
  | negRelPtr id off =>
    obtain ⟨ha, hc⟩ := h
    exact ⟨by rw [henv id hids]; exact ha, hc⟩
  | bytes bt => exact ByteTag8.agrees_of_env_eq hids henv h

end RegTag

/-- Helper for `resolveTaggedPtr` avoiding inline `match` inside `@[expose] def`. -/
@[expose] def resolveTaggedRelOpt (id : Nat) (off shadowVal : BitVec 64) (len : Nat) :
    Option MmapRegion → Option ResolvedAddr
  | none => none
  | some r =>
    if r.containsOff off len && (shadowVal == shadowBaseOfId id + off) then
      some (.rel id off shadowVal)
    else none

/-- Resolve a pointer value `shadowVal` paired with its `RegTag` for an access of `len` bytes. -/
@[expose] def resolveTaggedPtr (userVaLimit : Nat) (mmaps : List MmapRegion)
    (shadowVal : BitVec 64) (len : Nat) : RegTag → Option ResolvedAddr
  | .conc =>
    if shadowVal.toNat < userVaLimit && decide (shadowVal.toNat + len ≤ userVaLimit) then
      some (.static shadowVal)
    else none
  | .relPtr id off =>
    resolveTaggedRelOpt id off shadowVal len (lookupMmapRegion mmaps id)
  | .unknown => none
  | .negRelPtr _ _ => none
  | .bytes _ => none

theorem resolveTaggedPtr_sound {userVaLimit len : Nat} {mmaps : List MmapRegion}
    {ρ : Nat → BitVec 64} {shadowVal actualVal : BitVec 64} {tag : RegTag} {ra : ResolvedAddr}
    (hres : resolveTaggedPtr userVaLimit mmaps shadowVal len tag = some ra)
    (hag : tag.agrees ρ shadowVal actualVal) :
    ra.shadowEa = shadowVal ∧ ra.realEa ρ = actualVal ∧
      ra.inBounds userVaLimit mmaps len = true := by
  cases tag with
  | conc =>
    simp only [resolveTaggedPtr] at hres
    split at hres
    · next hcond =>
      injection hres with hra; subst hra
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨rfl, hag.symm, ?_⟩
      simpa [ResolvedAddr.inBounds] using hcond
    · contradiction
  | unknown | negRelPtr _ _ | bytes _ => simp [resolveTaggedPtr] at hres
  | relPtr id off =>
    simp only [resolveTaggedPtr] at hres
    cases hlu : lookupMmapRegion mmaps id with
    | none => simp [hlu, resolveTaggedRelOpt] at hres
    | some r =>
      simp only [hlu, resolveTaggedRelOpt] at hres
      split at hres
      · next hcond =>
        injection hres with hra; subst hra
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hc, ha⟩ := hag
        refine ⟨rfl, ha.symm, ?_⟩
        simp only [ResolvedAddr.inBounds, hlu, ResolvedAddr.optRegionContainsOff, hcond.1]
      · contradiction

/-- 128-bit SIMD/vector register provenance tag:
    - `.conc`: all 16 bytes match the concrete shadow vector.
    - `.unknown`: all 16 bytes unconstrained.
    - `.hiUnknown`: low 64 bits concrete, high 64 bits unconstrained (common ABI callee-save rule).
    - `.bytes lo hi`: byte-granular provenance across low and high 64-bit halves. -/
inductive VRegTag where
  | conc
  | unknown
  | hiUnknown
  | bytes (lo hi : ByteTag8)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for VRegTag
end

namespace VRegTag

/-- True iff `t = .conc`. -/
@[expose, inline] def isConc : VRegTag → Bool
  | .conc => true
  | _ => false

/-- True iff all low 64-bit bytes are `.conc`. -/
@[expose] def isLo64Conc : VRegTag → Bool
  | .conc => true
  | .hiUnknown => true
  | .unknown => false
  | .bytes lo _ => lo.isAllConc

/-- Low 8-byte provenance bundle of `t`. -/
@[expose] def lo8 : VRegTag → ByteTag8
  | .conc => ByteTag8.conc
  | .hiUnknown => ByteTag8.conc
  | .unknown => ByteTag8.unknown
  | .bytes lo _ => lo

/-- High 8-byte provenance bundle of `t`. -/
@[expose] def hi8 : VRegTag → ByteTag8
  | .conc => ByteTag8.conc
  | .unknown => ByteTag8.unknown
  | .hiUnknown => ByteTag8.unknown
  | .bytes _ hi => hi

/-- Canonicalize a `(lo, hi)` pair of `ByteTag8`s into a `VRegTag`. -/
@[expose] def ofByteTag8s (lo hi : ByteTag8) : VRegTag :=
  if lo.isAllConc then
    if hi.isAllConc then .conc
    else if hi.isAllUnknown then .hiUnknown
    else .bytes lo hi
  else if lo.isAllUnknown && hi.isAllUnknown then .unknown
  else .bytes lo hi

/-- Read byte provenance tag at lane `j ∈ [0, 15]`. -/
@[expose] def getByte (t : VRegTag) (j : Nat) : ByteTag :=
  if j < 8 then t.lo8.get j else t.hi8.get (j - 8)

/-- Update byte provenance tag at lane `j ∈ [0, 15]`. -/
@[expose] def setByte (t : VRegTag) (j : Nat) (b : ByteTag) : VRegTag :=
  if j < 8 then ofByteTag8s (t.lo8.set j b) t.hi8
  else ofByteTag8s t.lo8 (t.hi8.set (j - 8) b)

/-- Mark the upper 64 bits of `t` as `.unknown` while preserving the lower 64 bits. -/
@[expose] def poisonHi64 : VRegTag → VRegTag
  | .conc => .hiUnknown
  | .hiUnknown => .hiUnknown
  | .unknown => .unknown
  | .bytes lo _ => ofByteTag8s lo ByteTag8.unknown

/-- Zero-extending lift of a 64-bit `RegTag` into a 128-bit `VRegTag` (upper 64 bits `.conc`). -/
@[expose] def ofLo64 (t : RegTag) : VRegTag :=
  ofByteTag8s t.toByteTag8 ByteTag8.conc

/-- Extract canonical `RegTag` for the low 64 bits. -/
@[expose] def toLoRegTag (t : VRegTag) : RegTag :=
  RegTag.ofByteTag8 t.lo8

/-- Extract canonical `RegTag` for the high 64 bits. -/
@[expose] def toHiRegTag (t : VRegTag) : RegTag :=
  RegTag.ofByteTag8 t.hi8

/-- Strictness combinator forcing `t` to WHNF before `k`. -/
@[expose, inline] def force {α : Type u} : VRegTag → (VRegTag → α) → α
  | .conc, k => k .conc
  | .unknown, k => k .unknown
  | .hiUnknown, k => k .hiUnknown
  | .bytes lo hi, k => lo.force fun lo' => hi.force fun hi' => k (.bytes lo' hi')

@[simp] theorem force_eq {α : Type u} (t : VRegTag) (k : VRegTag → α) : t.force k = k t := by
  cases t with
  | conc | unknown | hiUnknown => rfl
  | bytes lo hi => simp [force]

/-- Every relocatable region identifier referenced by `t` is strictly less than `n`. -/
@[expose] def idsLt (n : Nat) (t : VRegTag) : Prop :=
  t.lo8.idsLt n ∧ t.hi8.idsLt n

/-- 128-bit vector register agreement between shadow value `concreteVal` and actual value
    `actualVal` under placement map `ρ`. -/
@[expose] def agrees (ρ : Nat → BitVec 64) (concreteVal actualVal : BitVec 128) :
    VRegTag → Prop
  | .conc => actualVal = concreteVal
  | .unknown => True
  | .hiUnknown => actualVal.extractLsb' 0 64 = concreteVal.extractLsb' 0 64
  | .bytes lo hi =>
    lo.agrees ρ (concreteVal.extractLsb' 0 64) (actualVal.extractLsb' 0 64) ∧
    hi.agrees ρ (concreteVal.extractLsb' 64 64) (actualVal.extractLsb' 64 64)

theorem agrees_iff_halves (ρ : Nat → BitVec 64) (c a : BitVec 128) (t : VRegTag) :
    t.agrees ρ c a ↔
      t.lo8.agrees ρ (c.extractLsb' 0 64) (a.extractLsb' 0 64) ∧
      t.hi8.agrees ρ (c.extractLsb' 64 64) (a.extractLsb' 64 64) := by
  cases t with
  | conc =>
    simp only [agrees, lo8, hi8, ByteTag8.agrees_conc_iff]
    exact ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨hlo, hhi⟩ => bv128_eq_of_lo_hi hlo hhi⟩
  | unknown =>
    exact ⟨fun _ => ⟨ByteTag8.agrees_unknown _ _ _, ByteTag8.agrees_unknown _ _ _⟩, fun _ => trivial⟩
  | hiUnknown =>
    simp only [agrees, lo8, hi8, ByteTag8.agrees_conc_iff]
    exact ⟨fun h => ⟨h, ByteTag8.agrees_unknown _ _ _⟩, fun ⟨h, _⟩ => h⟩
  | bytes lo hi => exact Iff.rfl

theorem agrees_iff_bytes (ρ : Nat → BitVec 64) (c a : BitVec 128) (t : VRegTag) :
    t.agrees ρ c a ↔
      ∀ j < 16, (t.getByte j).agrees ρ (c.extractLsb' (8 * j) 8) (a.extractLsb' (8 * j) 8) := by
  rw [agrees_iff_halves]
  constructor
  · rintro ⟨hlo, hhi⟩ j hj
    unfold getByte
    by_cases hj8 : j < 8
    · simp only [hj8, ↓reduceIte]
      have h := hlo j hj8
      rwa [extractLsb'_bv128_lo c hj8, extractLsb'_bv128_lo a hj8] at h
    · simp only [hj8, ↓reduceIte]
      have hj' : j - 8 < 8 := by omega
      have h := hhi (j - 8) hj'
      rw [extractLsb'_bv128_hi c hj', extractLsb'_bv128_hi a hj'] at h
      have hsub : j - 8 + 8 = j := by omega
      rwa [hsub] at h
  · intro h
    constructor
    · intro j hj
      rw [extractLsb'_bv128_lo c hj, extractLsb'_bv128_lo a hj]
      have hj16 : j < 16 := by omega
      simpa [getByte, hj] using h j hj16
    · intro j hj
      rw [extractLsb'_bv128_hi c hj, extractLsb'_bv128_hi a hj]
      have hj16 : j + 8 < 16 := by omega
      have hnot8 : ¬ (j + 8 < 8) := by omega
      have hsub : j + 8 - 8 = j := by omega
      simpa [getByte, hnot8, hsub] using h (j + 8) hj16

theorem lo8_ofByteTag8s (lo hi : ByteTag8) : (ofByteTag8s lo hi).lo8 = lo := by
  unfold ofByteTag8s
  cases hlc : lo.isAllConc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hu : (lo.isAllUnknown && hi.isAllUnknown)
    · rfl
    · simp only [Bool.and_eq_true] at hu
      exact ((ByteTag8.isAllUnknown_iff lo).mp hu.1).symm
  · have hlo := (ByteTag8.isAllConc_iff lo).mp hlc
    subst hlo
    simp only [↓reduceIte]
    split
    · rfl
    · split <;> rfl

theorem hi8_ofByteTag8s (lo hi : ByteTag8) : (ofByteTag8s lo hi).hi8 = hi := by
  unfold ofByteTag8s
  cases hlc : lo.isAllConc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hu : (lo.isAllUnknown && hi.isAllUnknown)
    · rfl
    · simp only [Bool.and_eq_true] at hu
      exact ((ByteTag8.isAllUnknown_iff hi).mp hu.2).symm
  · simp only [↓reduceIte]
    cases hhc : hi.isAllConc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hhu : hi.isAllUnknown
      · rfl
      · exact ((ByteTag8.isAllUnknown_iff hi).mp hhu).symm
    · exact ((ByteTag8.isAllConc_iff hi).mp hhc).symm

theorem agrees_ofByteTag8s_iff (ρ : Nat → BitVec 64) (c a : BitVec 128) (lo hi : ByteTag8) :
    (ofByteTag8s lo hi).agrees ρ c a ↔
      lo.agrees ρ (c.extractLsb' 0 64) (a.extractLsb' 0 64) ∧
      hi.agrees ρ (c.extractLsb' 64 64) (a.extractLsb' 64 64) := by
  rw [agrees_iff_halves, lo8_ofByteTag8s, hi8_ofByteTag8s]

theorem getByte_setByte_same (t : VRegTag) {j : Nat} (hj : j < 16) (b : ByteTag) :
    (t.setByte j b).getByte j = b := by
  unfold setByte getByte
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte, lo8_ofByteTag8s]
    exact ByteTag8.get_set_same t.lo8 hj8 b
  · simp only [hj8, ↓reduceIte, hi8_ofByteTag8s]
    exact ByteTag8.get_set_same t.hi8 (by omega) b

theorem getByte_setByte_ne (t : VRegTag) {i j : Nat} (hi : i < 16) (hj : j < 16)
    (hne : i ≠ j) (b : ByteTag) :
    (t.setByte j b).getByte i = t.getByte i := by
  unfold setByte getByte
  by_cases hj8 : j < 8 <;> by_cases hi8 : i < 8
  · simp only [hj8, hi8, ↓reduceIte, lo8_ofByteTag8s]
    exact ByteTag8.get_set_ne t.lo8 hi8 hj8 hne b
  · simp only [hj8, hi8, ↓reduceIte, hi8_ofByteTag8s]
  · simp only [hj8, hi8, ↓reduceIte, lo8_ofByteTag8s]
  · simp only [hj8, hi8, ↓reduceIte, hi8_ofByteTag8s]
    exact ByteTag8.get_set_ne t.hi8 (by omega) (by omega) (by omega) b

theorem agrees_poisonHi64 {ρ : Nat → BitVec 64} {c a a' : BitVec 128} {t : VRegTag}
    (h : t.agrees ρ c a) (hlo : a'.extractLsb' 0 64 = a.extractLsb' 0 64) :
    t.poisonHi64.agrees ρ c a' := by
  rw [agrees_iff_halves] at h ⊢
  cases t with
  | conc =>
    simp only [poisonHi64, lo8, hi8, hlo]
    exact ⟨h.1, ByteTag8.agrees_unknown _ _ _⟩
  | hiUnknown =>
    simp only [poisonHi64, lo8, hi8, hlo]
    exact ⟨h.1, ByteTag8.agrees_unknown _ _ _⟩
  | unknown =>
    exact ⟨ByteTag8.agrees_unknown _ _ _, ByteTag8.agrees_unknown _ _ _⟩
  | bytes lo hi =>
    simp only [poisonHi64, lo8_ofByteTag8s, hi8_ofByteTag8s, hlo]
    exact ⟨h.1, ByteTag8.agrees_unknown _ _ _⟩

theorem agrees_ofLo64 {ρ : Nat → BitVec 64} {c a : BitVec 64} {t : RegTag}
    (h : t.agrees ρ c a) :
    (ofLo64 t).agrees ρ (0#64 ++ c) (0#64 ++ a) := by
  rw [ofLo64, agrees_ofByteTag8s_iff, BitVec.extractLsb'_append_eq_right,
    BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_left]
  exact ⟨RegTag.agrees_toByteTag8 h, (ByteTag8.agrees_conc_iff ρ _ _).mpr rfl⟩

theorem agrees_toLoRegTag {ρ : Nat → BitVec 64} {c a : BitVec 128} {t : VRegTag}
    (h : t.agrees ρ c a) :
    t.toLoRegTag.agrees ρ (c.extractLsb' 0 64) (a.extractLsb' 0 64) := by
  unfold toLoRegTag
  rw [RegTag.agrees_ofByteTag8_iff]
  exact ((agrees_iff_halves ρ c a t).mp h).1

theorem agrees_toHiRegTag {ρ : Nat → BitVec 64} {c a : BitVec 128} {t : VRegTag}
    (h : t.agrees ρ c a) :
    t.toHiRegTag.agrees ρ (c.extractLsb' 64 64) (a.extractLsb' 64 64) := by
  unfold toHiRegTag
  rw [RegTag.agrees_ofByteTag8_iff]
  exact ((agrees_iff_halves ρ c a t).mp h).2

theorem idsLt_mono {n1 n2 : Nat} {t : VRegTag} (hle : n1 ≤ n2) (h : t.idsLt n1) :
    t.idsLt n2 :=
  ⟨ByteTag8.idsLt_mono hle h.1, ByteTag8.idsLt_mono hle h.2⟩

theorem agrees_of_env_eq {ρ1 ρ2 : Nat → BitVec 64} {n : Nat} {c a : BitVec 128} {t : VRegTag}
    (hids : t.idsLt n) (henv : ∀ id < n, ρ2 id = ρ1 id) (h : t.agrees ρ1 c a) :
    t.agrees ρ2 c a := by
  rw [agrees_iff_halves] at h ⊢
  exact ⟨ByteTag8.agrees_of_env_eq hids.1 henv h.1, ByteTag8.agrees_of_env_eq hids.2 henv h.2⟩

end VRegTag

/-- Default all-concrete 32-register tag bank (`R32 RegTag`). -/
@[expose] def initRegTags : R32 RegTag := R32.const .conc

/-- Default all-concrete 32-vector-register tag bank (`R32 VRegTag`). -/
@[expose] def initVRegTags : R32 VRegTag := R32.const .conc

/-! ## 3. $O(1)$-Range-Stamp Memory Tag Overlay (`PartialMemTags`) & Round-Trip Soundness -/

/-- Decidable address-interval membership check `(a - base).toNat < len` (matching `AsmCore.Mem`). -/
@[expose, inline] def inAddrRange (base : BitVec 64) (len : Nat) (a : BitVec 64) : Bool :=
  decide ((a - base).toNat < len)

theorem inAddrRange_iff (base a : BitVec 64) (len : Nat) :
    inAddrRange base len a = true ↔ (a - base).toNat < len := by
  simp [inAddrRange]

@[simp] theorem inAddrRange_zero (base a : BitVec 64) :
    inAddrRange base 0 a = false := by
  simp [inAddrRange]

theorem inAddrRange_iff_bounds {base a : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len ≤ 2 ^ 64) :
    inAddrRange base len a = true ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  rw [inAddrRange_iff, BitVec.toNat_sub]
  have ha := a.isLt
  have hb := base.isLt
  by_cases hle : base.toNat ≤ a.toNat
  · have hmod : (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 = a.toNat - base.toNat := by
      have heq : 2 ^ 64 - base.toNat + a.toNat = (a.toNat - base.toNat) + 1 * 2 ^ 64 := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · have hmod : (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - base.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega

theorem inAddrRange_add_ofNat {base : BitVec 64} {len i : Nat}
    (hlen : len ≤ 2 ^ 64) (hi : i < len) :
    inAddrRange base len (base + BitVec.ofNat 64 i) = true := by
  rw [inAddrRange_iff]
  have hsub : (base + BitVec.ofNat 64 i) - base = BitVec.ofNat 64 i := by bv_omega
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- Single layered range/snapshot update in `PartialMemTags`.
    - `uninitRange base len`: stamps `[base, base + len)` with `.unknown` in $O(1)$.
    - `clearRange base len`: stamps `[base, base + len)` with `.conc` in $O(1)$.
    - `snapshot dm`: preserves prior point overrides from `top` underneath newer range stamps. -/
inductive MemTagLayer where
  | uninitRange (base : BitVec 64) (len : Nat)
  | clearRange (base : BitVec 64) (len : Nat)
  | snapshot (dm : DirtyMap ByteTag)

/-- $O(1)$-range-stamp + sparse byte-override memory tag overlay.
    Absent bytes default to `.conc`.
    - Point updates (`set`) avoid `DirtyMap` allocations when writing `.conc` over an
      already-`.conc` address, and multi-byte aligned `get*`/`set*` operations use single
      `getLeaf8?`/`setLeaf8` fast paths when `layers` is empty or covered by a leading
      `.clearRange`.
    - Range stamps (`markUninitRange`, `clearRange`) operate in $O(1)$ independent of `len`:
      when `layers` is empty, `clearRange` checks occupied pages sparsely ($O(\#\text{occupied
      pages})$) and erases in-place without creating `.snapshot` layers whenever possible.
    - Lookups (`get`) inspect `top` first, then walk `layers` newest-to-oldest, defaulting to
      `.conc`. -/
structure PartialMemTags where
  top    : DirtyMap ByteTag := DirtyMap.empty
  layers : List MemTagLayer := []

namespace PartialMemTags

/-! ### Sparse `DirtyMap` Page-Range & Leaf Helpers -/

/-- True iff `base.toNat + len ≤ 2 ^ 64` (address interval `[base, base + len)` does not wrap). -/
@[expose, inline] def noWrap64 (base : BitVec 64) (len : Nat) : Bool :=
  (base.toNat + len).ble 18446744073709551616

/-- True iff any page key `p` in bucket `bkt` satisfies `loPage ≤ p < hiPage`. -/
@[expose] def bucketHasPageInRange {α : Type} (loPage hiPage : Nat) :
    List (Nat × Page4096 α) → Bool
  | [] => false
  | (p, _) :: rest =>
    if loPage.ble p && p.blt hiPage then true else bucketHasPageInRange loPage hiPage rest

/-- Filter out all pages `p` with `loPage ≤ p < hiPage` from a `DirtyMap` bucket. -/
@[expose] def bucketErasePageRange {α : Type} (loPage hiPage : Nat) :
    List (Nat × Page4096 α) → List (Nat × Page4096 α)
  | [] => []
  | (p, pg) :: rest =>
    if loPage.ble p && p.blt hiPage then bucketErasePageRange loPage hiPage rest
    else (p, pg) :: bucketErasePageRange loPage hiPage rest

/-- True iff `pred` holds for at least one child of a sparse `Oct1` node (`O(1)` on `.none`). -/
@[expose] def oct1Any {α : Type} (pred : α → Bool) : Oct1 α → Bool
  | .none => false
  | .branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    pred c0 || pred c1 || pred c2 || pred c3 || pred c4 || pred c5 || pred c6 || pred c7

/-- True iff an `Oct1` node is `.none` ($O(1)$). -/
@[expose, inline] def oct1IsNone {α : Type} : Oct1 α → Bool
  | .none => true
  | .branch _ _ _ _ _ _ _ _ => false

/-- Collapse an `Oct1 α` node back to `.none` when all 8 children satisfy `isEmptyChild`. -/
@[expose, inline] def oct1MkOrNone {α : Type} (isEmptyChild : α → Bool)
    (c0 c1 c2 c3 c4 c5 c6 c7 : α) : Oct1 α :=
  if isEmptyChild c0 && isEmptyChild c1 && isEmptyChild c2 && isEmptyChild c3 &&
     isEmptyChild c4 && isEmptyChild c5 && isEmptyChild c6 && isEmptyChild c7 then
    .none
  else
    .branch c0 c1 c2 c3 c4 c5 c6 c7

/-- Map `f` over all non-empty children of `Oct1 α`, forcing updated children and collapsing back
    to `.none` when all children become empty. -/
@[expose] def oct1MapCollapse {α : Type} (isEmptyChild : α → Bool) (f : α → α)
    (forceChild : α → (α → Oct1 α) → Oct1 α) : Oct1 α → Oct1 α
  | .none => .none
  | .branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    forceChild (f c0) fun r0 =>
    forceChild (f c1) fun r1 =>
    forceChild (f c2) fun r2 =>
    forceChild (f c3) fun r3 =>
    forceChild (f c4) fun r4 =>
    forceChild (f c5) fun r5 =>
    forceChild (f c6) fun r6 =>
    forceChild (f c7) fun r7 =>
      oct1MkOrNone isEmptyChild r0 r1 r2 r3 r4 r5 r6 r7

/-- True iff `dm` contains any materialized 4 KiB page `p` with `loPage ≤ p < hiPage`.
    Skips `.none` subtrees in $O(1)$, visiting only occupied buckets ($O(\#\text{occupied
    pages})$). -/
@[expose] def dmHasPageInRange {α : Type} (loPage hiPage : Nat) (dm : DirtyMap α) : Bool :=
  oct1Any (oct1Any (oct1Any (bucketHasPageInRange loPage hiPage))) dm

/-- Erase every 4 KiB page `p` with `loPage ≤ p < hiPage` from `dm`, collapsing empty subtrees
    back to `.none` so `DirtyMap.isEmpty` stays accurate. -/
@[expose] def dmEraseFullPages {α : Type} (loPage hiPage : Nat) (dm : DirtyMap α) : DirtyMap α :=
  oct1MapCollapse oct1IsNone
    (oct1MapCollapse oct1IsNone
      (oct1MapCollapse List.isEmpty (bucketErasePageRange loPage hiPage) forceList)
      forceOct1)
    forceOct1
    dm

/-- Erase `a` from `dm` only when `dm.get? a` is `some _`, avoiding all radix-node allocations
    when `a` is absent (including absent slots on materialized pages). -/
@[expose, inline] def dmEraseIfPresent {α : Type} (dm : DirtyMap α) (a : BitVec 64) : DirtyMap α :=
  Option.casesOn (motive := fun _ => DirtyMap α) (dm.get? a) dm fun _ => dm.erase a

/-- Erase `n` consecutive byte addresses starting at `a` from `dm` without allocating nodes for
    absent bytes. -/
@[expose] def dmEraseBytes {α : Type} (dm : DirtyMap α) (a : BitVec 64) : Nat → DirtyMap α
  | 0 => dm
  | n + 1 =>
    (dmEraseIfPresent dm a).force fun dm' =>
      forceBv64 (a + 1#64) fun a' =>
        dmEraseBytes dm' a' n

/-- Erase the entire 8-byte aligned leaf covering `a` from `dm` only when materialized, avoiding
    all allocations for absent leaves. -/
@[expose, inline] def dmEraseLeaf8IfPresent {α : Type} (dm : DirtyMap α) (a : BitVec 64) :
    DirtyMap α :=
  Option.casesOn (motive := fun _ => DirtyMap α) (dm.getLeaf8? a) dm fun _ => dm.setLeaf8 a .none

/-- Erase `n` consecutive 8-byte aligned leaves starting at `a` from `dm` without allocating nodes
    for absent leaves. -/
@[expose] def dmEraseLeaf8s {α : Type} (dm : DirtyMap α) (a : BitVec 64) : Nat → DirtyMap α
  | 0 => dm
  | n + 1 =>
    (dmEraseLeaf8IfPresent dm a).force fun dm' =>
      forceBv64 (a + 8#64) fun a' =>
        dmEraseLeaf8s dm' a' n

/-- Erase `[base, base + len)` from `dm` using 8-byte leaf erasures on aligned interior leaves
    and byte-level erasures on unaligned prefix/suffix bytes (structurally recursive with zero
    `Acc`). -/
@[expose] def dmEraseRange {α : Type} (dm : DirtyMap α) (base : BitVec 64) (len : Nat) :
    DirtyMap α :=
  if len == 0 then dm
  else
    forceNat (base.toNat &&& 7) fun remAlign =>
    forceNat (if remAlign == 0 then 0
              else if len.ble (8 - remAlign) then len else 8 - remAlign) fun pre =>
      (dmEraseBytes dm base pre).force fun dm1 =>
      forceNat (len - pre) fun rem1 =>
        if rem1 == 0 then dm1
        else
          forceBv64 (base + BitVec.ofNat 64 pre) fun midAddr =>
          forceNat (rem1 >>> 3) fun nLeaves =>
          (dmEraseLeaf8s dm1 midAddr nLeaves).force fun dm2 =>
          forceNat (rem1 &&& 7) fun suf =>
            if suf == 0 then dm2
            else
              forceBv64 (midAddr + BitVec.ofNat 64 (nLeaves <<< 3)) fun sufAddr =>
                dmEraseBytes dm2 sufAddr suf

/-- Write `v` to `n` consecutive byte addresses starting at `a` in `dm`. -/
@[expose] def dmSetBytes {α : Type} (dm : DirtyMap α) (a : BitVec 64) (v : α) :
    Nat → DirtyMap α
  | 0 => dm
  | n + 1 =>
    (dm.set a v).force fun dm' =>
      forceBv64 (a + 1#64) fun a' =>
        dmSetBytes dm' a' v n

/-- Write `leaf` to `n` consecutive 8-byte aligned leaves starting at `a` in `dm`. -/
@[expose] def dmSetLeaf8s {α : Type} (dm : DirtyMap α) (leaf : Oct1 (Option α)) (a : BitVec 64) :
    Nat → DirtyMap α
  | 0 => dm
  | n + 1 =>
    (dm.setLeaf8 a leaf).force fun dm' =>
      forceBv64 (a + 8#64) fun a' =>
        dmSetLeaf8s dm' leaf a' n

/-- Fast aligned 8-byte leaf range writer: writes `some t` across `[base, base + len)` in `dm`
    using single-shot `setLeaf8` calls for every 8-byte aligned interior chunk and `dm.set` for
    unaligned prefix/suffix bytes (structurally recursive with zero `Acc`). -/
@[expose] def dmSetRangeTag (dm : DirtyMap ByteTag) (base : BitVec 64) (len : Nat) (t : ByteTag) :
    DirtyMap ByteTag :=
  if len == 0 then dm
  else
    forceNat (base.toNat &&& 7) fun remAlign =>
    forceNat (if remAlign == 0 then 0
              else if len.ble (8 - remAlign) then len else 8 - remAlign) fun pre =>
      (dmSetBytes dm base t pre).force fun dm1 =>
      forceNat (len - pre) fun rem1 =>
        if rem1 == 0 then dm1
        else
          forceBv64 (base + BitVec.ofNat 64 pre) fun midAddr =>
          forceNat (rem1 >>> 3) fun nLeaves =>
          let leaf : Oct1 (Option ByteTag) :=
            .branch (some t) (some t) (some t) (some t) (some t) (some t) (some t) (some t)
          (dmSetLeaf8s dm1 leaf midAddr nLeaves).force fun dm2 =>
          forceNat (rem1 &&& 7) fun suf =>
            if suf == 0 then dm2
            else
              forceBv64 (midAddr + BitVec.ofNat 64 (nLeaves <<< 3)) fun sufAddr =>
                dmSetBytes dm2 sufAddr t suf

/-- Convert an optional `ByteTag` slot to a `ByteTag` (defaulting `none` to `.conc`). -/
@[expose, inline] def optByteTagToTag : Option ByteTag → ByteTag
  | none => .conc
  | some t => t

/-- Convert a `ByteTag` to an `Option ByteTag` leaf slot (`.conc` stored as `none`). -/
@[expose, inline] def byteTagToOpt : ByteTag → Option ByteTag
  | .conc => none
  | t => some t

/-- True iff all 8 byte slots of `leaf` are `some _` (so every slot shadows `layers`). -/
@[expose, inline] def leaf8AllSome : Oct1 (Option ByteTag) → Bool
  | .none => false
  | .branch b0 b1 b2 b3 b4 b5 b6 b7 =>
    b0.isSome && b1.isSome && b2.isSome && b3.isSome &&
    b4.isSome && b5.isSome && b6.isSome && b7.isSome

/-- Extract all 8 byte tags from an `Oct1 (Option ByteTag)` leaf in a single pattern match. -/
@[expose] def leaf8ToByteTag8 : Oct1 (Option ByteTag) → ByteTag8
  | .none => ByteTag8.conc
  | .branch b0 b1 b2 b3 b4 b5 b6 b7 =>
    ⟨optByteTagToTag b0, optByteTagToTag b1, optByteTagToTag b2, optByteTagToTag b3,
     optByteTagToTag b4, optByteTagToTag b5, optByteTagToTag b6, optByteTagToTag b7⟩

/-- Pack a `ByteTag8` into an `Oct1 (Option ByteTag)` leaf for single-shot `DirtyMap.setLeaf8`
    when underlying `layers` default to `.conc` (storing `.conc` as `none`). -/
@[expose] def byteTag8ToLeaf8 (bs : ByteTag8) : Oct1 (Option ByteTag) :=
  .branch (byteTagToOpt bs.b0) (byteTagToOpt bs.b1) (byteTagToOpt bs.b2) (byteTagToOpt bs.b3)
    (byteTagToOpt bs.b4) (byteTagToOpt bs.b5) (byteTagToOpt bs.b6) (byteTagToOpt bs.b7)

/-- Pack a `ByteTag8` into an all-`some` `Oct1 (Option ByteTag)` leaf so every slot shadows
    underlying `layers` in a single `DirtyMap.setLeaf8` write. -/
@[expose] def byteTag8ToSomeLeaf8 (bs : ByteTag8) : Oct1 (Option ByteTag) :=
  .branch (some bs.b0) (some bs.b1) (some bs.b2) (some bs.b3)
    (some bs.b4) (some bs.b5) (some bs.b6) (some bs.b7)

/-- Update 2 contiguous slots at `off..off+1` (`off ≤ 6`) in an `Oct1 α` leaf. -/
@[expose] def oct1Set2 {α : Type} (d : α) (t : Oct1 α) (off : Nat) (v0 v1 : α) : Oct1 α :=
  match t, off with
  | .none, 0 => .branch v0 v1 d d d d d d
  | .none, 2 => .branch d d v0 v1 d d d d
  | .none, 4 => .branch d d d d v0 v1 d d
  | .none, 6 => .branch d d d d d d v0 v1
  | .branch _ _ c2 c3 c4 c5 c6 c7, 0 => .branch v0 v1 c2 c3 c4 c5 c6 c7
  | .branch c0 c1 _ _ c4 c5 c6 c7, 2 => .branch c0 c1 v0 v1 c4 c5 c6 c7
  | .branch c0 c1 c2 c3 _ _ c6 c7, 4 => .branch c0 c1 c2 c3 v0 v1 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 _ _, 6 => .branch c0 c1 c2 c3 c4 c5 v0 v1
  | t, off => Oct1.set d (Oct1.set d t off v0) (off + 1) v1

/-- Update 4 contiguous slots at `off..off+3` (`off ≤ 4`) in an `Oct1 α` leaf. -/
@[expose] def oct1Set4 {α : Type} (d : α) (t : Oct1 α) (off : Nat) (v0 v1 v2 v3 : α) : Oct1 α :=
  match t, off with
  | .none, 0 => .branch v0 v1 v2 v3 d d d d
  | .none, 4 => .branch d d d d v0 v1 v2 v3
  | .branch _ _ _ _ c4 c5 c6 c7, 0 => .branch v0 v1 v2 v3 c4 c5 c6 c7
  | .branch c0 c1 c2 c3 _ _ _ _, 4 => .branch c0 c1 c2 c3 v0 v1 v2 v3
  | t, off =>
    Oct1.set d (Oct1.set d (Oct1.set d (Oct1.set d t off v0) (off + 1) v1) (off + 2) v2)
      (off + 3) v3

/-- True iff some leading `.clearRange b l` layer (preceded only by other `.clearRange` layers)
    has a non-wrapping interval `[b, b + l)` containing `[a, a + n)`. -/
@[expose] def layersClearRangeCovers (a : BitVec 64) (n : Nat) : List MemTagLayer → Bool
  | .clearRange b l :: rest =>
    if noWrap64 b l && b.toNat.ble a.toNat && (a.toNat + n).ble (b.toNat + l) then true
    else layersClearRangeCovers a n rest
  | _ => false

/-- True iff any `.snapshot` or `.uninitRange` layer in `ls` may produce a non-`.conc` tag on
    some 4 KiB page `p` with `loPage ≤ p < hiPage`. `.clearRange` layers only produce `.conc` and
    are skipped. -/
@[expose] def layersHasPageInRange (loPage hiPage : Nat) : List MemTagLayer → Bool
  | [] => false
  | .snapshot dm :: rest =>
    dmHasPageInRange loPage hiPage dm || layersHasPageInRange loPage hiPage rest
  | .uninitRange b l :: rest =>
    if l == 0 then layersHasPageInRange loPage hiPage rest
    else if !noWrap64 b l then true
    else
      forceNat (b.toNat >>> 12) fun bLo =>
      forceNat (((b.toNat + l - 1) >>> 12) + 1) fun bHi =>
        (bLo.blt hiPage && loPage.blt bHi) || layersHasPageInRange loPage hiPage rest
  | .clearRange _ _ :: rest =>
    layersHasPageInRange loPage hiPage rest

/-- Worker for `layersAllConcRange` with pre-forced `[aNat, aEnd)` bounds. -/
@[expose] def layersAllConcRangeNat (aNat aEnd : Nat) : List MemTagLayer → Bool
  | [] => true
  | .clearRange b l :: rest =>
    if noWrap64 b l && b.toNat.ble aNat && aEnd.ble (b.toNat + l) then true
    else layersAllConcRangeNat aNat aEnd rest
  | .uninitRange b l :: rest =>
    if l == 0 then layersAllConcRangeNat aNat aEnd rest
    else if noWrap64 b l && (aEnd.ble b.toNat || (b.toNat + l).ble aNat) then
      layersAllConcRangeNat aNat aEnd rest
    else false
  | .snapshot _ :: _ => false

/-- True iff every byte in non-wrapping `[a, a + n)` is guaranteed to evaluate to `.conc` under
    `getLayers · ls`, using only $O(1)$-per-layer range checks (never touching `.snapshot`
    `DirtyMap`s). -/
@[expose, inline] def layersAllConcRange (a : BitVec 64) (n : Nat) (ls : List MemTagLayer) : Bool :=
  match ls with
  | [] => true
  | _ =>
    forceNat a.toNat fun aNat =>
    forceNat (aNat + n) fun aEnd =>
      layersAllConcRangeNat aNat aEnd ls

/-- Empty memory tag overlay (every byte defaults to `.conc`). -/
@[expose] def empty : PartialMemTags :=
  ⟨DirtyMap.empty, []⟩

/-- True iff no sparse byte overrides and no range layers are present ($O(1)$). -/
@[expose, inline] def isEmpty (mt : PartialMemTags) : Bool :=
  mt.top.isEmpty && mt.layers.isEmpty

/-- Strictness combinator forcing `top` and the `layers` spine to WHNF before `k`. -/
@[expose, inline] def force {α : Type} (mt : PartialMemTags) (k : PartialMemTags → α) : α :=
  mt.top.force fun t' => forceListSpine mt.layers fun ls' => k ⟨t', ls'⟩

@[simp] theorem force_eq {α : Type} (mt : PartialMemTags) (k : PartialMemTags → α) :
    mt.force k = k mt := by
  rcases mt with ⟨t, ls⟩
  simp [force]

@[simp] theorem isEmpty_empty : empty.isEmpty = true := rfl

/-- Scan `layers` newest-to-oldest for byte address `a`, defaulting to `.conc`. -/
@[expose] def getLayers (a : BitVec 64) : List MemTagLayer → ByteTag
  | [] => .conc
  | .uninitRange base len :: rest =>
    if inAddrRange base len a then .unknown else getLayers a rest
  | .clearRange base len :: rest =>
    if inAddrRange base len a then .conc else getLayers a rest
  | .snapshot dm :: rest =>
    Option.casesOn (motive := fun _ => ByteTag) (dm.get? a)
      (getLayers a rest)
      (fun t => t)

/-- Resolve a top-layer `Option ByteTag` slot against `ls`, invoking `getLayers` only on `none`. -/
@[expose, inline] def optByteTagOrLayer (o : Option ByteTag) (a : BitVec 64)
    (ls : List MemTagLayer) : ByteTag :=
  Option.casesOn (motive := fun _ => ByteTag) o (getLayers a ls) (fun t => t)

/-- Extract 8 byte tags from an `Oct1 (Option ByteTag)` leaf, falling back to `getLayers` only
    for `none` slots without re-probing `mt.top`. -/
@[expose] def leaf8ToByteTag8WithLayers (a : BitVec 64) (ls : List MemTagLayer) :
    Oct1 (Option ByteTag) → ByteTag8
  | .none =>
    ⟨getLayers (a + 0#64) ls, getLayers (a + 1#64) ls, getLayers (a + 2#64) ls,
     getLayers (a + 3#64) ls, getLayers (a + 4#64) ls, getLayers (a + 5#64) ls,
     getLayers (a + 6#64) ls, getLayers (a + 7#64) ls⟩
  | .branch b0 b1 b2 b3 b4 b5 b6 b7 =>
    ⟨optByteTagOrLayer b0 (a + 0#64) ls, optByteTagOrLayer b1 (a + 1#64) ls,
     optByteTagOrLayer b2 (a + 2#64) ls, optByteTagOrLayer b3 (a + 3#64) ls,
     optByteTagOrLayer b4 (a + 4#64) ls, optByteTagOrLayer b5 (a + 5#64) ls,
     optByteTagOrLayer b6 (a + 6#64) ls, optByteTagOrLayer b7 (a + 7#64) ls⟩

/-- Look up the byte provenance tag at shadow address `a` ($O(1)$ when `isEmpty`). -/
@[expose] def get (mt : PartialMemTags) (a : BitVec 64) : ByteTag :=
  Option.casesOn (motive := fun _ => ByteTag) (mt.top.get? a)
    (getLayers a mt.layers)
    (fun t => t)

/-- Update the byte provenance tag at shadow address `a` in $O(1)$, avoiding `DirtyMap`
    allocations when writing `.conc` over an address whose underlying layer tag is `.conc`. -/
@[expose] def set (mt : PartialMemTags) (a : BitVec 64) (t : ByteTag) : PartialMemTags :=
  if t.isConc then
    if mt.layers.isEmpty then
      if mt.top.isEmpty then mt
      else ⟨dmEraseIfPresent mt.top a, []⟩
    else if (getLayers a mt.layers).isConc then
      if mt.top.isEmpty then mt
      else ⟨dmEraseIfPresent mt.top a, mt.layers⟩
    else
      ⟨mt.top.set a .conc, mt.layers⟩
  else
    ⟨mt.top.set a t, mt.layers⟩

/-- Stamp `[base, base + len)` with `.unknown`: writes directly into `top` via aligned 8-byte
    leaves for small non-wrapping ranges (`len ≤ 4096`) to avoid pushing `.snapshot`/`.uninitRange`
    layers, and pushes an $O(1)$ `.uninitRange` layer for larger ranges. -/
@[expose] def markUninitRange (mt : PartialMemTags) (base : BitVec 64) (len : Nat) :
    PartialMemTags :=
  if len == 0 then mt
  else if len.ble 4096 && noWrap64 base len then
    ⟨dmSetRangeTag mt.top base len .unknown, mt.layers⟩
  else
    let ls := if mt.top.isEmpty then mt.layers else .snapshot mt.top :: mt.layers
    ⟨DirtyMap.empty, .uninitRange base len :: ls⟩

/-- Stamp `[base, base + len)` with `.conc` without creating `.snapshot` layers whenever the range
    is disjoint from occupied pages and layers, small (`≤ 4096` bytes), or page-aligned (with empty
    `layers`). -/
@[expose] def clearRange (mt : PartialMemTags) (base : BitVec 64) (len : Nat) :
    PartialMemTags :=
  if len == 0 || mt.isEmpty then mt
  else if noWrap64 base len then
    forceNat (base.toNat >>> 12) fun loPage =>
    forceNat (((base.toNat + len - 1) >>> 12) + 1) fun hiPage =>
      if mt.layers.isEmpty then
        if !dmHasPageInRange loPage hiPage mt.top then
          mt
        else if (base.toNat &&& 4095) == 0 && (len &&& 4095) == 0 then
          ⟨dmEraseFullPages loPage hiPage mt.top, []⟩
        else if len.ble 4096 then
          ⟨dmEraseRange mt.top base len, []⟩
        else
          ⟨DirtyMap.empty, .clearRange base len :: .snapshot mt.top :: []⟩
      else if !dmHasPageInRange loPage hiPage mt.top &&
              !layersHasPageInRange loPage hiPage mt.layers then
        mt
      else if len.ble 4096 then
        ⟨dmSetRangeTag mt.top base len .conc, mt.layers⟩
      else
        let ls := if mt.top.isEmpty then mt.layers else .snapshot mt.top :: mt.layers
        ⟨DirtyMap.empty, .clearRange base len :: ls⟩
  else if mt.layers.isEmpty then
    if len.ble 4096 then
      ⟨dmEraseRange mt.top base len, []⟩
    else
      ⟨DirtyMap.empty, .clearRange base len :: .snapshot mt.top :: []⟩
  else
    let ls := if mt.top.isEmpty then mt.layers else .snapshot mt.top :: mt.layers
    ⟨DirtyMap.empty, .clearRange base len :: ls⟩

/-- Stamp a list of `(base, len)` ranges with `.unknown` in $O(\text{ranges.length})$. -/
@[expose] def markUninitRanges (mt : PartialMemTags) : List (BitVec 64 × Nat) → PartialMemTags
  | [] => mt
  | (base, len) :: rest => (mt.markUninitRange base len).markUninitRanges rest

/-- Stamp a list of `(base, len)` ranges with `.conc` in $O(\text{ranges.length})$. -/
@[expose] def clearRanges (mt : PartialMemTags) : List (BitVec 64 × Nat) → PartialMemTags
  | [] => mt
  | (base, len) :: rest => (mt.clearRange base len).clearRanges rest

/-- Check whether all `n` bytes starting at `a` have tag `.conc` by byte-by-byte scan. -/
@[expose] def isRangeAllConcLoop (mt : PartialMemTags) (a : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => (mt.get a).isConc && mt.isRangeAllConcLoop (a + 1#64) n

/-- Check whether all `n` bytes starting at `a` have tag `.conc`, using $O(1)$ /
    $O(\#\text{occupied pages})$ fast paths when `mt` is empty, `layers` default to `.conc` on
    `[a, a + n)`, or both `top` and `layers` are disjoint from the range's pages. -/
@[expose] def isRangeAllConc (mt : PartialMemTags) (a : BitVec 64) (n : Nat) : Bool :=
  if n == 0 || mt.isEmpty then true
  else if noWrap64 a n then
    if layersAllConcRange a n mt.layers then
      if mt.top.isEmpty then true
      else
        forceNat (a.toNat >>> 12) fun loPage =>
        forceNat (((a.toNat + n - 1) >>> 12) + 1) fun hiPage =>
          if !dmHasPageInRange loPage hiPage mt.top then true
          else mt.isRangeAllConcLoop a n
    else
      forceNat (a.toNat >>> 12) fun loPage =>
      forceNat (((a.toNat + n - 1) >>> 12) + 1) fun hiPage =>
        if !dmHasPageInRange loPage hiPage mt.top &&
           !layersHasPageInRange loPage hiPage mt.layers then true
        else mt.isRangeAllConcLoop a n
  else
    mt.isRangeAllConcLoop a n

/-- Read 1 byte tag into a zero-extended `ByteTag8` (bytes `1..7` `.conc`). -/
@[expose] def get1 (mt : PartialMemTags) (a : BitVec 64) : ByteTag8 :=
  if mt.isEmpty then ByteTag8.conc
  else ⟨mt.get a, .conc, .conc, .conc, .conc, .conc, .conc, .conc⟩

/-- Read 2 byte tags into a zero-extended `ByteTag8` (bytes `2..7` `.conc`), using a single
    `getLeaf8?` lookup whenever both bytes lie in one 8-byte leaf (skipping `layers` completely
    when both slots are `some _` in `top` or `layers` default to `.conc` across `[a, a + 2)`). -/
@[expose] def get2 (mt : PartialMemTags) (a : BitVec 64) : ByteTag8 :=
  if mt.isEmpty then ByteTag8.conc
  else
    forceNat (a.toNat &&& 7) fun off =>
      if off.ble 6 then
        Option.casesOn (motive := fun _ => ByteTag8) (mt.top.getLeaf8? a)
          (if layersAllConcRange a 2 mt.layers then
             ByteTag8.conc
           else
             ⟨getLayers (a + 0#64) mt.layers, getLayers (a + 1#64) mt.layers,
              .conc, .conc, .conc, .conc, .conc, .conc⟩)
          (fun leaf =>
            let o0 := Oct1.get none leaf off
            let o1 := Oct1.get none leaf (off + 1)
            if (o0.isSome && o1.isSome) || layersAllConcRange a 2 mt.layers then
              ⟨optByteTagToTag o0, optByteTagToTag o1,
               .conc, .conc, .conc, .conc, .conc, .conc⟩
            else
              ⟨optByteTagOrLayer o0 (a + 0#64) mt.layers,
               optByteTagOrLayer o1 (a + 1#64) mt.layers,
               .conc, .conc, .conc, .conc, .conc, .conc⟩)
      else
        ⟨mt.get (a + 0#64), mt.get (a + 1#64), .conc, .conc, .conc, .conc, .conc, .conc⟩

/-- Read 4 byte tags into a zero-extended `ByteTag8` (bytes `4..7` `.conc`), using a single
    `getLeaf8?` lookup whenever all 4 bytes lie in one 8-byte leaf (skipping `layers` completely
    when all 4 slots are `some _` in `top` or `layers` default to `.conc` across `[a, a + 4)`). -/
@[expose] def get4 (mt : PartialMemTags) (a : BitVec 64) : ByteTag8 :=
  if mt.isEmpty then ByteTag8.conc
  else
    forceNat (a.toNat &&& 7) fun off =>
      if off.ble 4 then
        Option.casesOn (motive := fun _ => ByteTag8) (mt.top.getLeaf8? a)
          (if layersAllConcRange a 4 mt.layers then
             ByteTag8.conc
           else
             ⟨getLayers (a + 0#64) mt.layers, getLayers (a + 1#64) mt.layers,
              getLayers (a + 2#64) mt.layers, getLayers (a + 3#64) mt.layers,
              .conc, .conc, .conc, .conc⟩)
          (fun leaf =>
            let o0 := Oct1.get none leaf off
            let o1 := Oct1.get none leaf (off + 1)
            let o2 := Oct1.get none leaf (off + 2)
            let o3 := Oct1.get none leaf (off + 3)
            if (o0.isSome && o1.isSome && o2.isSome && o3.isSome) ||
               layersAllConcRange a 4 mt.layers then
              ⟨optByteTagToTag o0, optByteTagToTag o1,
               optByteTagToTag o2, optByteTagToTag o3,
               .conc, .conc, .conc, .conc⟩
            else
              ⟨optByteTagOrLayer o0 (a + 0#64) mt.layers,
               optByteTagOrLayer o1 (a + 1#64) mt.layers,
               optByteTagOrLayer o2 (a + 2#64) mt.layers,
               optByteTagOrLayer o3 (a + 3#64) mt.layers,
               .conc, .conc, .conc, .conc⟩)
      else
        ⟨mt.get (a + 0#64), mt.get (a + 1#64), mt.get (a + 2#64), mt.get (a + 3#64),
         .conc, .conc, .conc, .conc⟩

/-- Read 8 contiguous byte tags starting at `a` into a `ByteTag8`, using a single `getLeaf8?`
    lookup on 8-byte aligned addresses (returning immediately when `leaf8AllSome leaf` or when
    `layers` default to `.conc` across `[a, a + 8)`, regardless of whether `layers` is empty). -/
@[expose] def get8 (mt : PartialMemTags) (a : BitVec 64) : ByteTag8 :=
  if mt.isEmpty then ByteTag8.conc
  else if (a.toNat &&& 7) == 0 then
    Option.casesOn (motive := fun _ => ByteTag8) (mt.top.getLeaf8? a)
      (if layersAllConcRange a 8 mt.layers then
         ByteTag8.conc
       else
         ⟨getLayers (a + 0#64) mt.layers, getLayers (a + 1#64) mt.layers,
          getLayers (a + 2#64) mt.layers, getLayers (a + 3#64) mt.layers,
          getLayers (a + 4#64) mt.layers, getLayers (a + 5#64) mt.layers,
          getLayers (a + 6#64) mt.layers, getLayers (a + 7#64) mt.layers⟩)
      (fun leaf =>
        if leaf8AllSome leaf || layersAllConcRange a 8 mt.layers then
          leaf8ToByteTag8 leaf
        else
          leaf8ToByteTag8WithLayers a mt.layers leaf)
  else
    ⟨mt.get (a + 0#64), mt.get (a + 1#64), mt.get (a + 2#64), mt.get (a + 3#64),
     mt.get (a + 4#64), mt.get (a + 5#64), mt.get (a + 6#64), mt.get (a + 7#64)⟩

/-- Read 16 contiguous byte tags starting at `a` into a canonical `VRegTag`. -/
@[expose] def get16 (mt : PartialMemTags) (a : BitVec 64) : VRegTag :=
  if mt.isEmpty then .conc
  else VRegTag.ofByteTag8s (mt.get8 a) (mt.get8 (a + 8#64))

/-- Read a canonical 64-bit `RegTag` for a zero-extended 1-byte load at `a`. -/
@[expose, inline] def getReg1 (mt : PartialMemTags) (a : BitVec 64) : RegTag :=
  if mt.isEmpty then .conc else RegTag.ofByteTag8 (mt.get1 a)

/-- Read a canonical 64-bit `RegTag` for a zero-extended 2-byte load at `a`. -/
@[expose, inline] def getReg2 (mt : PartialMemTags) (a : BitVec 64) : RegTag :=
  if mt.isEmpty then .conc else RegTag.ofByteTag8 (mt.get2 a)

/-- Read a canonical 64-bit `RegTag` for a zero-extended 4-byte load at `a`. -/
@[expose, inline] def getReg4 (mt : PartialMemTags) (a : BitVec 64) : RegTag :=
  if mt.isEmpty then .conc else RegTag.ofByteTag8 (mt.get4 a)

/-- Read a canonical 64-bit `RegTag` for an 8-byte load at `a` (reconstructing `.relPtr`). -/
@[expose, inline] def getReg8 (mt : PartialMemTags) (a : BitVec 64) : RegTag :=
  if mt.isEmpty then .conc else RegTag.ofByteTag8 (mt.get8 a)

/-- Byte-by-byte fallback for `set2`. -/
@[expose, inline] def set2Slow (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) :
    PartialMemTags :=
  ((mt.set (a + 0#64) bs.b0).set (a + 1#64) bs.b1)

/-- Write the low 2 byte tags of `bs` at `[a, a + 2)`, using a single-leaf update whenever both
    bytes lie in one 8-byte leaf (avoiding all `layers` walks even when `layers` is non-empty). -/
@[expose] def set2 (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) : PartialMemTags :=
  if mt.isEmpty && bs.b0.isConc && bs.b1.isConc then mt
  else
    forceNat (a.toNat &&& 7) fun off =>
      if off.ble 6 then
        if layersAllConcRange a 2 mt.layers then
          Option.casesOn (motive := fun _ => PartialMemTags) (mt.top.getLeaf8? a)
            (if bs.b0.isConc && bs.b1.isConc then mt
             else
               ⟨mt.top.setLeaf8 a
                 (oct1Set2 none .none off (byteTagToOpt bs.b0) (byteTagToOpt bs.b1)), mt.layers⟩)
            (fun leaf =>
              ⟨mt.top.setLeaf8 a
                (oct1Set2 none leaf off (byteTagToOpt bs.b0) (byteTagToOpt bs.b1)), mt.layers⟩)
        else
          let oldLeaf := Option.casesOn (motive := fun _ => Oct1 (Option ByteTag))
            (mt.top.getLeaf8? a) .none fun l => l
          ⟨mt.top.setLeaf8 a
            (oct1Set2 none oldLeaf off (some bs.b0) (some bs.b1)), mt.layers⟩
      else
        mt.set2Slow a bs

/-- Byte-by-byte fallback for `set4`. -/
@[expose, inline] def set4Slow (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) :
    PartialMemTags :=
  ((((mt.set (a + 0#64) bs.b0).set (a + 1#64) bs.b1).set (a + 2#64) bs.b2).set
    (a + 3#64) bs.b3)

/-- Write the low 4 byte tags of `bs` at `[a, a + 4)`, using a single-leaf update whenever all 4
    bytes lie in one 8-byte leaf (avoiding all `layers` walks even when `layers` is non-empty). -/
@[expose] def set4 (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) : PartialMemTags :=
  if mt.isEmpty && bs.b0.isConc && bs.b1.isConc && bs.b2.isConc && bs.b3.isConc then mt
  else
    forceNat (a.toNat &&& 7) fun off =>
      if off.ble 4 then
        if layersAllConcRange a 4 mt.layers then
          Option.casesOn (motive := fun _ => PartialMemTags) (mt.top.getLeaf8? a)
            (if bs.b0.isConc && bs.b1.isConc && bs.b2.isConc && bs.b3.isConc then mt
             else
               ⟨mt.top.setLeaf8 a
                 (oct1Set4 none .none off
                   (byteTagToOpt bs.b0) (byteTagToOpt bs.b1)
                   (byteTagToOpt bs.b2) (byteTagToOpt bs.b3)), mt.layers⟩)
            (fun leaf =>
              ⟨mt.top.setLeaf8 a
                (oct1Set4 none leaf off
                  (byteTagToOpt bs.b0) (byteTagToOpt bs.b1)
                  (byteTagToOpt bs.b2) (byteTagToOpt bs.b3)), mt.layers⟩)
        else
          let oldLeaf := Option.casesOn (motive := fun _ => Oct1 (Option ByteTag))
            (mt.top.getLeaf8? a) .none fun l => l
          ⟨mt.top.setLeaf8 a
            (oct1Set4 none oldLeaf off
              (some bs.b0) (some bs.b1) (some bs.b2) (some bs.b3)), mt.layers⟩
      else
        mt.set4Slow a bs

/-- Byte-by-byte fallback for `set8`. -/
@[expose, inline] def set8Slow (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) :
    PartialMemTags :=
  ((((((((mt.set (a + 0#64) bs.b0).set (a + 1#64) bs.b1).set (a + 2#64) bs.b2).set
    (a + 3#64) bs.b3).set (a + 4#64) bs.b4).set (a + 5#64) bs.b5).set
    (a + 6#64) bs.b6).set (a + 7#64) bs.b7)

/-- Write all 8 byte tags of `bs` at `[a, a + 8)`, using a single `setLeaf8` fast path on 8-byte
    aligned addresses both when `layers` default to `.conc` (erasing on `bs.isAllConc`) and when
    `layers` is non-empty (writing an all-`some` leaf so subsequent `get8` hits `leaf8AllSome`). -/
@[expose] def set8 (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) : PartialMemTags :=
  if mt.isEmpty && bs.isAllConc then mt
  else if (a.toNat &&& 7) == 0 then
    if layersAllConcRange a 8 mt.layers then
      if bs.isAllConc then
        Option.casesOn (motive := fun _ => PartialMemTags) (mt.top.getLeaf8? a)
          mt fun _ => ⟨mt.top.setLeaf8 a .none, mt.layers⟩
      else
        ⟨mt.top.setLeaf8 a (byteTag8ToLeaf8 bs), mt.layers⟩
    else
      ⟨mt.top.setLeaf8 a (byteTag8ToSomeLeaf8 bs), mt.layers⟩
  else
    mt.set8Slow a bs

/-- Write all 16 byte tags of `vt` at `[a, a + 16)`. -/
@[expose] def set16 (mt : PartialMemTags) (a : BitVec 64) (vt : VRegTag) : PartialMemTags :=
  if mt.isEmpty && vt.isConc then mt
  else (mt.set8 a vt.lo8).set8 (a + 8#64) vt.hi8

/-- Every relocatable region identifier referenced at any address in `mt` is `< n`. -/
@[expose] def idsLt (n : Nat) (mt : PartialMemTags) : Prop :=
  ∀ a : BitVec 64, (mt.get a).idsLt n

/-! ### Internal Soundness Lemmas for Sparse Helpers -/

private theorem noWrap64_iff (base : BitVec 64) (len : Nat) :
    noWrap64 base len = true ↔ base.toNat + len ≤ 2 ^ 64 := by
  unfold noWrap64
  simp [Nat.ble_eq]

private theorem pageInRange_iff (loPage hiPage p : Nat) :
    (loPage.ble p && p.blt hiPage) = true ↔ loPage ≤ p ∧ p < hiPage := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

private theorem dmGet?_eq_bucket {α : Type} (dm : DirtyMap α) (a : BitVec 64) :
    dm.get? a =
      Option.casesOn (motive := fun _ => Option α)
        (assocGet? (dm.bucket (a.toNat >>> 12)) (a.toNat >>> 12))
        none fun pg => pg.get? (a.toNat &&& 0xfff) := by
  cases dm <;> rfl

private theorem oct1Any_false_get {α : Type} (d : α) (pred : α → Bool) (hd : pred d = false)
    (t : Oct1 α) (h : oct1Any pred t = false) (k : Nat) :
    pred (Oct1.get d t k) = false := by
  cases t with
  | none => exact hd
  | branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    simp only [oct1Any, Bool.or_eq_false_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | _ + 7 => exact h7

private theorem oct1IsNone_eq_true {α : Type} : ∀ (t : Oct1 α), oct1IsNone t = true → t = .none
  | .none, _ => rfl
  | .branch _ _ _ _ _ _ _ _, h => by cases h

private theorem oct1MapCollapse_get {α : Type} (d : α) (isEmptyChild : α → Bool)
    (hempty : ∀ x, isEmptyChild x = true → x = d)
    (f : α → α) (hf_d : f d = d)
    (forceChild : α → (α → Oct1 α) → Oct1 α)
    (hforce : ∀ x g, forceChild x g = g x)
    (t : Oct1 α) (k : Nat) :
    Oct1.get d (oct1MapCollapse isEmptyChild f forceChild t) k = f (Oct1.get d t k) := by
  cases t with
  | none => exact hf_d.symm
  | branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    simp only [oct1MapCollapse, hforce, oct1MkOrNone]
    split
    · next hall =>
      simp only [Bool.and_eq_true] at hall
      rcases hall with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      simp only [Oct1.get_none]
      match k with
      | 0 => exact (hempty _ h0).symm
      | 1 => exact (hempty _ h1).symm
      | 2 => exact (hempty _ h2).symm
      | 3 => exact (hempty _ h3).symm
      | 4 => exact (hempty _ h4).symm
      | 5 => exact (hempty _ h5).symm
      | 6 => exact (hempty _ h6).symm
      | _ + 7 => exact (hempty _ h7).symm
    · match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

private theorem assocGet?_eq_none_of_bucketHasPageInRange_false {α : Type}
    (loPage hiPage : Nat) (bkt : List (Nat × Page4096 α))
    (h : bucketHasPageInRange loPage hiPage bkt = false)
    {page : Nat} (hlo : loPage ≤ page) (hhi : page < hiPage) :
    assocGet? bkt page = none := by
  induction bkt with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨p, pg⟩
    unfold bucketHasPageInRange at h
    by_cases hin : (loPage.ble p && p.blt hiPage) = true
    · simp [hin] at h
    · simp only [hin, Bool.false_eq_true, ↓reduceIte] at h
      have hne : page ≠ p := by
        intro heq; subst heq
        exact hin ((pageInRange_iff loPage hiPage page).mpr ⟨hlo, hhi⟩)
      have hbeq : (page == p) = false := beq_false_of_ne hne
      simp only [assocGet?, hbeq, Bool.cond_false]
      exact ih h

private theorem assocGet?_bucketErasePageRange {α : Type}
    (loPage hiPage : Nat) (bkt : List (Nat × Page4096 α)) (page : Nat) :
    assocGet? (bucketErasePageRange loPage hiPage bkt) page =
      if loPage ≤ page ∧ page < hiPage then none else assocGet? bkt page := by
  induction bkt with
  | nil =>
    simp only [bucketErasePageRange, assocGet?]
    split <;> rfl
  | cons entry rest ih =>
    rcases entry with ⟨p, pg⟩
    unfold bucketErasePageRange
    by_cases hin : (loPage.ble p && p.blt hiPage) = true
    · simp only [hin, ↓reduceIte, ih]
      have hpin := (pageInRange_iff loPage hiPage p).mp hin
      by_cases hq : page = p
      · subst hq; simp [hpin]
      · have hbeq : (page == p) = false := beq_false_of_ne hq
        simp only [assocGet?, hbeq, Bool.cond_false]
    · simp only [hin, Bool.false_eq_true, ↓reduceIte, assocGet?, ih]
      by_cases hq : page = p
      · subst hq
        have hnot : ¬ (loPage ≤ page ∧ page < hiPage) := fun hr =>
          hin ((pageInRange_iff loPage hiPage page).mpr hr)
        simp [hnot]
      · have hbeq : (page == p) = false := beq_false_of_ne hq
        simp only [hbeq, Bool.cond_false]

private theorem dmGet?_eq_none_of_dmHasPageInRange_false {α : Type}
    (loPage hiPage : Nat) (dm : DirtyMap α)
    (h : dmHasPageInRange loPage hiPage dm = false)
    {a : BitVec 64} (hlo : loPage ≤ (a.toNat >>> 12)) (hhi : (a.toNat >>> 12) < hiPage) :
    dm.get? a = none := by
  have h1 := oct1Any_false_get Oct1.none _ rfl dm h (((a.toNat >>> 12) >>> 6) &&& 7)
  have h2 := oct1Any_false_get Oct1.none _ rfl _ h1 (((a.toNat >>> 12) >>> 3) &&& 7)
  have h3 := oct1Any_false_get [] _ rfl _ h2 ((a.toNat >>> 12) &&& 7)
  rw [dmGet?_eq_bucket]
  have hassoc : assocGet? (dm.bucket (a.toNat >>> 12)) (a.toNat >>> 12) = none :=
    assocGet?_eq_none_of_bucketHasPageInRange_false loPage hiPage _ h3 hlo hhi
  rw [hassoc]

private theorem dmBucket_dmEraseFullPages {α : Type} (loPage hiPage : Nat) (dm : DirtyMap α)
    (page : Nat) :
    (dmEraseFullPages loPage hiPage dm).bucket page =
      bucketErasePageRange loPage hiPage (dm.bucket page) := by
  unfold DirtyMap.bucket dmEraseFullPages; dsimp only
  rw [oct1MapCollapse_get .none oct1IsNone oct1IsNone_eq_true _ rfl forceOct1 forceOct1_eq]
  rw [oct1MapCollapse_get .none oct1IsNone oct1IsNone_eq_true _ rfl forceOct1 forceOct1_eq]
  rw [oct1MapCollapse_get [] List.isEmpty (fun xs h => List.isEmpty_iff.mp h) _ rfl forceList
    forceList_eq]

private theorem dmGet?_dmEraseFullPages {α : Type} (loPage hiPage : Nat) (dm : DirtyMap α)
    (a : BitVec 64) :
    (dmEraseFullPages loPage hiPage dm).get? a =
      if loPage ≤ (a.toNat >>> 12) ∧ (a.toNat >>> 12) < hiPage then none else dm.get? a := by
  rw [dmGet?_eq_bucket, dmGet?_eq_bucket, dmBucket_dmEraseFullPages,
    assocGet?_bucketErasePageRange]
  split <;> rfl

private theorem get?_dmEraseIfPresent {α : Type} (dm : DirtyMap α) (a a' : BitVec 64) :
    (dmEraseIfPresent dm a).get? a' = if a' = a then none else dm.get? a' := by
  unfold dmEraseIfPresent
  cases h : dm.get? a with
  | none =>
    split
    · next heq => subst heq; exact h
    · rfl
  | some _ => exact DirtyMap.get?_erase dm a a'

private theorem bv64_sub_add_one_toNat {a' base : BitVec 64} (hne : a' ≠ base) :
    (a' - (base + 1#64)).toNat = (a' - base).toNat - 1 := by
  have hsub : a' - (base + 1#64) = (a' - base) - 1#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-base), ← BitVec.add_assoc,
      ← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg]
  rw [hsub, BitVec.toNat_sub]
  have hd_ne : (a' - base).toNat ≠ 0 := by
    intro h0
    have hbv : a' - base = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    have heq := congrArg (· + base) hbv
    rw [BitVec.sub_add_cancel, BitVec.zero_add] at heq
    exact hne heq
  have hd_lt := (a' - base).isLt
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1]
  have heq : 2 ^ 64 - 1 + (a' - base).toNat = ((a' - base).toNat - 1) + 1 * 2 ^ 64 := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem get?_dmEraseBytes {α : Type} (dm : DirtyMap α) (base : BitVec 64) :
    ∀ (n : Nat) (a' : BitVec 64),
      (dmEraseBytes dm base n).get? a' = if inAddrRange base n a' then none else dm.get? a'
  | 0, a' => by simp [dmEraseBytes]
  | n + 1, a' => by
    unfold dmEraseBytes
    simp only [DirtyMap.force_eq, forceBv64_eq]
    rw [get?_dmEraseBytes (dmEraseIfPresent dm base) (base + 1#64) n a', get?_dmEraseIfPresent]
    by_cases heq : a' = base
    · subst heq
      have hin : inAddrRange a' (n + 1) a' = true := by
        rw [inAddrRange_iff]; simp
      simp only [hin, ↓reduceIte]
      split <;> rfl
    · have hiff : inAddrRange (base + 1#64) n a' = inAddrRange base (n + 1) a' := by
        apply Bool.eq_iff_iff.mpr
        rw [inAddrRange_iff, inAddrRange_iff, bv64_sub_add_one_toNat heq]
        have hd_ne : (a' - base).toNat ≠ 0 := by
          intro h0
          have hbv : a' - base = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
          have h := congrArg (· + base) hbv
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at h
          exact heq h
        omega
      rw [hiff]
      simp [heq]

private theorem bv64_sub_add_ofNat_toNat {a base : BitVec 64} {k : Nat}
    (hk : k ≤ (a - base).toNat) :
    (a - (base + BitVec.ofNat 64 k)).toNat = (a - base).toNat - k := by
  have hd_lt := (a - base).isLt
  have hsub : a - (base + BitVec.ofNat 64 k) = (a - base) - BitVec.ofNat 64 k := by bv_omega
  have hk_toNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsub, BitVec.toNat_sub, hk_toNat]
  have heq : 2 ^ 64 - k + (a - base).toNat = ((a - base).toNat - k) + 1 * 2 ^ 64 := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem inAddrRange_split (base a : BitVec 64) (n1 n2 : Nat) :
    (inAddrRange base n1 a || inAddrRange (base + BitVec.ofNat 64 n1) n2 a) =
      inAddrRange base (n1 + n2) a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, inAddrRange_iff]
  by_cases h1 : (a - base).toNat < n1
  · constructor
    · intro _; omega
    · intro _; exact Or.inl h1
  · have hge : n1 ≤ (a - base).toNat := by omega
    rw [bv64_sub_add_ofNat_toNat hge]
    omega

private theorem get?_dmSetBytes {α : Type} (dm : DirtyMap α) (base : BitVec 64) (v : α) :
    ∀ (n : Nat) (a' : BitVec 64),
      (dmSetBytes dm base v n).get? a' = if inAddrRange base n a' then some v else dm.get? a'
  | 0, a' => by simp [dmSetBytes]
  | n + 1, a' => by
    unfold dmSetBytes
    simp only [DirtyMap.force_eq, forceBv64_eq]
    rw [get?_dmSetBytes (dm.set base v) (base + 1#64) v n a', DirtyMap.get?_set]
    by_cases heq : a' = base
    · subst heq
      have hin : inAddrRange a' (n + 1) a' = true := by
        rw [inAddrRange_iff]; simp
      simp only [hin, ↓reduceIte]
      split <;> rfl
    · have hiff : inAddrRange (base + 1#64) n a' = inAddrRange base (n + 1) a' := by
        apply Bool.eq_iff_iff.mpr
        rw [inAddrRange_iff, inAddrRange_iff, bv64_sub_add_one_toNat heq]
        have hd_ne : (a' - base).toNat ≠ 0 := by
          intro h0
          have hbv : a' - base = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
          have h := congrArg (· + base) hbv
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at h
          exact heq h
        omega
      rw [hiff]
      simp [heq]

private theorem div8_eq_iff_inAddrRange8 {a a' : BitVec 64} (halign : (a.toNat &&& 7) = 0) :
    (a'.toNat >>> 3 = a.toNat >>> 3) ↔ inAddrRange a 8 a' = true := by
  have hmod_a : a.toNat % 8 = 0 := by
    have h := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
    change a.toNat &&& 7 = a.toNat % 8 at h
    omega
  have ha := a.isLt
  have ha' := a'.isLt
  rw [inAddrRange_iff, BitVec.toNat_sub]
  simp only [Nat.shiftRight_eq_div_pow]
  by_cases hle : a.toNat ≤ a'.toNat
  · have hmod : (2 ^ 64 - a.toNat + a'.toNat) % 2 ^ 64 = a'.toNat - a.toNat := by
      have heq : 2 ^ 64 - a.toNat + a'.toNat = (a'.toNat - a.toNat) + 1 * 2 ^ 64 := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · have hmod : (2 ^ 64 - a.toNat + a'.toNat) % 2 ^ 64 = 2 ^ 64 - a.toNat + a'.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega

private theorem add8_aligned {a : BitVec 64} (halign : (a.toNat &&& 7) = 0) :
    ((a + 8#64).toNat &&& 7) = 0 := by
  have hmod_a : a.toNat % 8 = 0 := by
    have h := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
    change a.toNat &&& 7 = a.toNat % 8 at h
    omega
  have hmod' : (a + 8#64).toNat &&& 7 = (a + 8#64).toNat % 8 :=
    Nat.and_two_pow_sub_one_eq_mod (a + 8#64).toNat 3
  rw [hmod', BitVec.toNat_add]
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [h8]
  have ha := a.isLt
  by_cases hlt : a.toNat + 8 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsub : a.toNat + 8 = (a.toNat + 8 - 2 ^ 64) + 1 * 2 ^ 64 := by omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem get?_dmEraseLeaf8IfPresent {α : Type} (dm : DirtyMap α) (a a' : BitVec 64) :
    (dmEraseLeaf8IfPresent dm a).get? a' =
      if a'.toNat >>> 3 = a.toNat >>> 3 then none else dm.get? a' := by
  unfold dmEraseLeaf8IfPresent
  cases h : dm.getLeaf8? a with
  | none =>
    split
    · next hdiv => exact DirtyMap.getLeaf8?_none dm hdiv h
    · rfl
  | some _ =>
    rw [DirtyMap.get?_setLeaf8]
    simp only [Oct1.get_none]

private theorem get?_dmEraseLeaf8s {α : Type} :
    ∀ (n : Nat) (dm : DirtyMap α) (base : BitVec 64),
      (base.toNat &&& 7) = 0 → ∀ (a' : BitVec 64),
        (dmEraseLeaf8s dm base n).get? a' =
          if inAddrRange base (8 * n) a' then none else dm.get? a'
  | 0, dm, base, _, a' => by simp [dmEraseLeaf8s]
  | n + 1, dm, base, halign, a' => by
    unfold dmEraseLeaf8s
    simp only [DirtyMap.force_eq, forceBv64_eq]
    rw [get?_dmEraseLeaf8s n (dmEraseLeaf8IfPresent dm base) (base + 8#64)
          (add8_aligned halign) a',
        get?_dmEraseLeaf8IfPresent]
    have h8 := div8_eq_iff_inAddrRange8 (a' := a') halign
    have hsplit := inAddrRange_split base a' 8 (8 * n)
    have hmul : 8 + 8 * n = 8 * (n + 1) := by omega
    rw [hmul] at hsplit
    have hbv8 : BitVec.ofNat 64 8 = 8#64 := rfl
    rw [hbv8] at hsplit
    by_cases hin8 : inAddrRange base 8 a' = true
    · have hdiv : a'.toNat >>> 3 = base.toNat >>> 3 := h8.mpr hin8
      have hinAll : inAddrRange base (8 * (n + 1)) a' = true := by
        rw [← hsplit, hin8]; rfl
      simp only [hdiv, hinAll, ↓reduceIte]
      split <;> rfl
    · have hndiv : a'.toNat >>> 3 ≠ base.toNat >>> 3 := fun hd => hin8 (h8.mp hd)
      have hin8f : inAddrRange base 8 a' = false := Bool.eq_false_iff.mpr hin8
      rw [hin8f, Bool.false_or] at hsplit
      simp only [hndiv, ↓reduceIte, hsplit]

private theorem get?_dmSetLeaf8s {α : Type} (leaf : Oct1 (Option α)) :
    ∀ (n : Nat) (dm : DirtyMap α) (base : BitVec 64),
      (base.toNat &&& 7) = 0 → ∀ (a' : BitVec 64),
        (dmSetLeaf8s dm leaf base n).get? a' =
          if inAddrRange base (8 * n) a' then Oct1.get none leaf (a'.toNat &&& 7) else dm.get? a'
  | 0, dm, base, _, a' => by simp [dmSetLeaf8s]
  | n + 1, dm, base, halign, a' => by
    unfold dmSetLeaf8s
    simp only [DirtyMap.force_eq, forceBv64_eq]
    rw [get?_dmSetLeaf8s leaf n (dm.setLeaf8 base leaf) (base + 8#64)
          (add8_aligned halign) a',
        DirtyMap.get?_setLeaf8]
    have h8 := div8_eq_iff_inAddrRange8 (a' := a') halign
    have hsplit := inAddrRange_split base a' 8 (8 * n)
    have hmul : 8 + 8 * n = 8 * (n + 1) := by omega
    rw [hmul] at hsplit
    have hbv8 : BitVec.ofNat 64 8 = 8#64 := rfl
    rw [hbv8] at hsplit
    by_cases hin8 : inAddrRange base 8 a' = true
    · have hdiv : a'.toNat >>> 3 = base.toNat >>> 3 := h8.mpr hin8
      have hinAll : inAddrRange base (8 * (n + 1)) a' = true := by
        rw [← hsplit, hin8]; rfl
      simp only [hdiv, hinAll, ↓reduceIte]
      split <;> rfl
    · have hndiv : a'.toNat >>> 3 ≠ base.toNat >>> 3 := fun hd => hin8 (h8.mp hd)
      have hin8f : inAddrRange base 8 a' = false := Bool.eq_false_iff.mpr hin8
      rw [hin8f, Bool.false_or] at hsplit
      simp only [hndiv, ↓reduceIte, hsplit]

private theorem add_pre_aligned {base : BitVec 64} {len : Nat}
    (hrem : len - (if (base.toNat &&& 7) == 0 then 0
                   else if len.ble (8 - (base.toNat &&& 7)) then len
                   else 8 - (base.toNat &&& 7)) ≠ 0) :
    ((base + BitVec.ofNat 64
        (if (base.toNat &&& 7) == 0 then 0
         else if len.ble (8 - (base.toNat &&& 7)) then len
         else 8 - (base.toNat &&& 7))).toNat &&& 7) = 0 := by
  have hmod_b : base.toNat &&& 7 = base.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod base.toNat 3
  have hb := base.isLt
  by_cases h0 : (base.toNat &&& 7) = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, BitVec.add_zero]
  · have hbeq : ((base.toNat &&& 7) == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
    by_cases hle : len.ble (8 - (base.toNat &&& 7)) = true
    · simp only [hle, ↓reduceIte, Nat.sub_self, ne_eq, not_true_eq_false] at hrem
    · simp only [hle, Bool.false_eq_true, ↓reduceIte]
      have hmod' := Nat.and_two_pow_sub_one_eq_mod
        (base + BitVec.ofNat 64 (8 - (base.toNat &&& 7))).toNat 3
      change _ &&& 7 = _ % 8 at hmod'
      have hpre_toNat :
          (BitVec.ofNat 64 (8 - (base.toNat &&& 7))).toNat = 8 - (base.toNat &&& 7) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hmod', BitVec.toNat_add, hpre_toNat]
      by_cases hlt : base.toNat + (8 - (base.toNat &&& 7)) < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hsub : base.toNat + (8 - (base.toNat &&& 7)) =
            (base.toNat + (8 - (base.toNat &&& 7)) - 2 ^ 64) + 1 * 2 ^ 64 := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega

private theorem get?_dmEraseRange {α : Type} (dm : DirtyMap α) (base : BitVec 64) (len : Nat)
    (a : BitVec 64) :
    (dmEraseRange dm base len).get? a = if inAddrRange base len a then none else dm.get? a := by
  unfold dmEraseRange
  by_cases h0 : (len == 0) = true
  · have hlen0 : len = 0 := beq_iff_eq.mp h0
    subst hlen0
    simp
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, forceNat_eq, DirtyMap.force_eq, forceBv64_eq]
    let pre := if (base.toNat &&& 7) == 0 then 0
               else if len.ble (8 - (base.toNat &&& 7)) then len
               else 8 - (base.toNat &&& 7)
    change (if ((len - pre) == 0) = true then dmEraseBytes dm base pre
            else
              if (((len - pre) &&& 7) == 0) = true then
                dmEraseLeaf8s (dmEraseBytes dm base pre) (base + BitVec.ofNat 64 pre) ((len - pre) >>> 3)
              else
                dmEraseBytes
                  (dmEraseLeaf8s (dmEraseBytes dm base pre) (base + BitVec.ofNat 64 pre) ((len - pre) >>> 3))
                  ((base + BitVec.ofNat 64 pre) + BitVec.ofNat 64 (((len - pre) >>> 3) <<< 3))
                  ((len - pre) &&& 7)).get? a =
      if inAddrRange base len a = true then none else dm.get? a
    have hpre_le : pre ≤ len := by
      dsimp only [pre]
      split
      · exact Nat.zero_le len
      · cases hle : len.ble (8 - (base.toNat &&& 7))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hgt : ¬ (len ≤ 8 - (base.toNat &&& 7)) := by
            intro h; have := Nat.ble_eq.mpr h; rw [hle] at this; cases this
          omega
        · simp
    by_cases hrem0 : ((len - pre) == 0) = true
    · have hrem_eq : len - pre = 0 := beq_iff_eq.mp hrem0
      have hpre_eq : pre = len := by omega
      simp only [hrem0, ↓reduceIte]
      rw [hpre_eq, get?_dmEraseBytes]
    · have hrem_ne : len - pre ≠ 0 := fun h => hrem0 (beq_iff_eq.mpr h)
      have halign : ((base + BitVec.ofNat 64 pre).toNat &&& 7) = 0 := add_pre_aligned hrem_ne
      simp only [hrem0, Bool.false_eq_true, ↓reduceIte]
      let midAddr := base + BitVec.ofNat 64 pre
      let nLeaves := (len - pre) >>> 3
      let suf := (len - pre) &&& 7
      have hdecomp : 8 * nLeaves + suf = len - pre := by
        dsimp only [nLeaves, suf]
        rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 3]
        omega
      have hshl : nLeaves <<< 3 = 8 * nLeaves := by
        rw [Nat.shiftLeft_eq]; omega
      have hsplit1 : (inAddrRange base pre a || inAddrRange midAddr (len - pre) a) =
          inAddrRange base len a := by
        have hs := inAddrRange_split base a pre (len - pre)
        have hadd : pre + (len - pre) = len := by omega
        rw [hadd] at hs
        exact hs
      have hsplit2 :
          (inAddrRange midAddr (8 * nLeaves) a ||
            inAddrRange (midAddr + BitVec.ofNat 64 (8 * nLeaves)) suf a) =
          inAddrRange midAddr (len - pre) a := by
        have hs := inAddrRange_split midAddr a (8 * nLeaves) suf
        rw [hdecomp] at hs
        exact hs
      by_cases hsuf0 : (suf == 0) = true
      · have hsuf_eq : suf = 0 := beq_iff_eq.mp hsuf0
        have hmul : 8 * nLeaves = len - pre := by omega
        change (if (suf == 0) = true then dmEraseLeaf8s (dmEraseBytes dm base pre) midAddr nLeaves
                else dmEraseBytes (dmEraseLeaf8s (dmEraseBytes dm base pre) midAddr nLeaves)
                  (midAddr + BitVec.ofNat 64 (nLeaves <<< 3)) suf).get? a = _
        simp only [hsuf0, ↓reduceIte]
        rw [get?_dmEraseLeaf8s nLeaves _ midAddr halign a, get?_dmEraseBytes, hmul]
        cases hp : inAddrRange base pre a <;> cases hm : inAddrRange midAddr (len - pre) a <;>
          simp [← hsplit1, hp, hm]
      · change (if (suf == 0) = true then dmEraseLeaf8s (dmEraseBytes dm base pre) midAddr nLeaves
                else dmEraseBytes (dmEraseLeaf8s (dmEraseBytes dm base pre) midAddr nLeaves)
                  (midAddr + BitVec.ofNat 64 (nLeaves <<< 3)) suf).get? a = _
        simp only [hsuf0, Bool.false_eq_true, ↓reduceIte, hshl]
        rw [get?_dmEraseBytes, get?_dmEraseLeaf8s nLeaves _ midAddr halign a, get?_dmEraseBytes]
        cases hp : inAddrRange base pre a <;>
          cases hm : inAddrRange midAddr (8 * nLeaves) a <;>
          cases hs : inAddrRange (midAddr + BitVec.ofNat 64 (8 * nLeaves)) suf a <;>
          simp [← hsplit1, ← hsplit2, hp, hm, hs]

/-- Exact lookup specification for `dmSetRangeTag`: sets every byte `a` with
    `(a - base).toNat < len` to `some t` and preserves `dm.get? a` outside. -/
theorem dmSetRangeTag_get? (dm : DirtyMap ByteTag) (base : BitVec 64) (len : Nat) (t : ByteTag)
    (a : BitVec 64) :
    (dmSetRangeTag dm base len t).get? a =
      if (a - base).toNat < len then some t else dm.get? a := by
  have hleaf_get : ∀ k : Nat,
      Oct1.get none
        (Oct1.branch (some t) (some t) (some t) (some t) (some t) (some t) (some t) (some t)) k =
      some t := by
    intro k
    match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  suffices h : (dmSetRangeTag dm base len t).get? a =
      if inAddrRange base len a then some t else dm.get? a by
    rw [h]
    by_cases hlt : (a - base).toNat < len
    · have hin : inAddrRange base len a = true := (inAddrRange_iff base a len).mpr hlt
      simp only [hin, hlt, ↓reduceIte]
    · have hin : inAddrRange base len a = false := by
        cases hv : inAddrRange base len a
        · rfl
        · exact absurd ((inAddrRange_iff base a len).mp hv) hlt
      simp only [hin, hlt, Bool.false_eq_true, ↓reduceIte]
  unfold dmSetRangeTag
  by_cases h0 : (len == 0) = true
  · have hlen0 : len = 0 := beq_iff_eq.mp h0
    subst hlen0
    simp
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, forceNat_eq, DirtyMap.force_eq, forceBv64_eq]
    let pre := if (base.toNat &&& 7) == 0 then 0
               else if len.ble (8 - (base.toNat &&& 7)) then len
               else 8 - (base.toNat &&& 7)
    let leaf : Oct1 (Option ByteTag) :=
      .branch (some t) (some t) (some t) (some t) (some t) (some t) (some t) (some t)
    change (if ((len - pre) == 0) = true then dmSetBytes dm base t pre
            else
              if (((len - pre) &&& 7) == 0) = true then
                dmSetLeaf8s (dmSetBytes dm base t pre) leaf (base + BitVec.ofNat 64 pre) ((len - pre) >>> 3)
              else
                dmSetBytes
                  (dmSetLeaf8s (dmSetBytes dm base t pre) leaf (base + BitVec.ofNat 64 pre) ((len - pre) >>> 3))
                  ((base + BitVec.ofNat 64 pre) + BitVec.ofNat 64 (((len - pre) >>> 3) <<< 3))
                  t ((len - pre) &&& 7)).get? a =
      if inAddrRange base len a = true then some t else dm.get? a
    have hpre_le : pre ≤ len := by
      dsimp only [pre]
      split
      · exact Nat.zero_le len
      · cases hle : len.ble (8 - (base.toNat &&& 7))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hgt : ¬ (len ≤ 8 - (base.toNat &&& 7)) := by
            intro h; have := Nat.ble_eq.mpr h; rw [hle] at this; cases this
          omega
        · simp
    by_cases hrem0 : ((len - pre) == 0) = true
    · have hrem_eq : len - pre = 0 := beq_iff_eq.mp hrem0
      have hpre_eq : pre = len := by omega
      simp only [hrem0, ↓reduceIte]
      rw [hpre_eq, get?_dmSetBytes]
    · have hrem_ne : len - pre ≠ 0 := fun h => hrem0 (beq_iff_eq.mpr h)
      have halign : ((base + BitVec.ofNat 64 pre).toNat &&& 7) = 0 := add_pre_aligned hrem_ne
      simp only [hrem0, Bool.false_eq_true, ↓reduceIte]
      let midAddr := base + BitVec.ofNat 64 pre
      let nLeaves := (len - pre) >>> 3
      let suf := (len - pre) &&& 7
      have hdecomp : 8 * nLeaves + suf = len - pre := by
        dsimp only [nLeaves, suf]
        rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 3]
        omega
      have hshl : nLeaves <<< 3 = 8 * nLeaves := by
        rw [Nat.shiftLeft_eq]; omega
      have hsplit1 : (inAddrRange base pre a || inAddrRange midAddr (len - pre) a) =
          inAddrRange base len a := by
        have hs := inAddrRange_split base a pre (len - pre)
        have hadd : pre + (len - pre) = len := by omega
        rw [hadd] at hs
        exact hs
      have hsplit2 :
          (inAddrRange midAddr (8 * nLeaves) a ||
            inAddrRange (midAddr + BitVec.ofNat 64 (8 * nLeaves)) suf a) =
          inAddrRange midAddr (len - pre) a := by
        have hs := inAddrRange_split midAddr a (8 * nLeaves) suf
        rw [hdecomp] at hs
        exact hs
      by_cases hsuf0 : (suf == 0) = true
      · have hsuf_eq : suf = 0 := beq_iff_eq.mp hsuf0
        have hmul : 8 * nLeaves = len - pre := by omega
        change (if (suf == 0) = true then dmSetLeaf8s (dmSetBytes dm base t pre) leaf midAddr nLeaves
                else dmSetBytes (dmSetLeaf8s (dmSetBytes dm base t pre) leaf midAddr nLeaves)
                  (midAddr + BitVec.ofNat 64 (nLeaves <<< 3)) t suf).get? a = _
        simp only [hsuf0, ↓reduceIte]
        rw [get?_dmSetLeaf8s leaf nLeaves _ midAddr halign a, get?_dmSetBytes, hmul, hleaf_get]
        cases hp : inAddrRange base pre a <;> cases hm : inAddrRange midAddr (len - pre) a <;>
          simp [← hsplit1, hp, hm]
      · change (if (suf == 0) = true then dmSetLeaf8s (dmSetBytes dm base t pre) leaf midAddr nLeaves
                else dmSetBytes (dmSetLeaf8s (dmSetBytes dm base t pre) leaf midAddr nLeaves)
                  (midAddr + BitVec.ofNat 64 (nLeaves <<< 3)) t suf).get? a = _
        simp only [hsuf0, Bool.false_eq_true, ↓reduceIte, hshl]
        rw [get?_dmSetBytes, get?_dmSetLeaf8s leaf nLeaves _ midAddr halign a, get?_dmSetBytes,
          hleaf_get]
        cases hp : inAddrRange base pre a <;>
          cases hm : inAddrRange midAddr (8 * nLeaves) a <;>
          cases hs : inAddrRange (midAddr + BitVec.ofNat 64 (8 * nLeaves)) suf a <;>
          simp [← hsplit1, ← hsplit2, hp, hm, hs]

private theorem page_in_range_of_inAddrRange {base a : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len ≤ 2 ^ 64)
    (hin : inAddrRange base len a = true) :
    (base.toNat >>> 12) ≤ (a.toNat >>> 12) ∧
      (a.toNat >>> 12) < (((base.toNat + len - 1) >>> 12) + 1) := by
  have ⟨hlo, hhi⟩ := (inAddrRange_iff_bounds hwrap).mp hin
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem page_in_range_iff_inAddrRange_aligned {base a : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len ≤ 2 ^ 64) (hlen : len ≠ 0)
    (hb : (base.toNat &&& 4095) = 0) (hl : (len &&& 4095) = 0) :
    ((base.toNat >>> 12) ≤ (a.toNat >>> 12) ∧
      (a.toNat >>> 12) < (((base.toNat + len - 1) >>> 12) + 1)) ↔
    inAddrRange base len a = true := by
  rw [inAddrRange_iff_bounds hwrap]
  have hb' : base.toNat % 4096 = 0 := by
    have := Nat.and_two_pow_sub_one_eq_mod base.toNat 12
    change base.toNat &&& 4095 = base.toNat % 4096 at this
    omega
  have hl' : len % 4096 = 0 := by
    have := Nat.and_two_pow_sub_one_eq_mod len 12
    change len &&& 4095 = len % 4096 at this
    omega
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem layersClearRangeCovers_sound {a : BitVec 64} {n : Nat}
    (hwrap : a.toNat + n ≤ 2 ^ 64) :
    ∀ {ls : List MemTagLayer}, layersClearRangeCovers a n ls = true →
      ∀ k < n, getLayers (a + BitVec.ofNat 64 k) ls = .conc
  | [], h => by cases h
  | .uninitRange _ _ :: _, h => by cases h
  | .snapshot _ :: _, h => by cases h
  | .clearRange b l :: rest, h => by
    unfold layersClearRangeCovers at h
    split at h
    · next hcov =>
      simp only [Bool.and_eq_true, noWrap64_iff, Nat.ble_eq] at hcov
      rcases hcov with ⟨⟨hbwrap, hba⟩, han⟩
      intro k hk
      simp only [getLayers]
      have hin : inAddrRange b l (a + BitVec.ofNat 64 k) = true := by
        rw [inAddrRange_iff_bounds hbwrap]
        have ha := a.isLt
        have htoNat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        omega
      simp [hin]
    · intro k hk
      simp only [getLayers]
      split
      · rfl
      · exact layersClearRangeCovers_sound hwrap h k hk

private theorem getLayers_eq_conc_of_empty_or_clear {a : BitVec 64} {n : Nat}
    (hwrap : a.toNat + n ≤ 2 ^ 64) {ls : List MemTagLayer}
    (h : (ls.isEmpty || layersClearRangeCovers a n ls) = true) {k : Nat} (hk : k < n) :
    getLayers (a + BitVec.ofNat 64 k) ls = .conc := by
  simp only [Bool.or_eq_true, List.isEmpty_iff] at h
  rcases h with rfl | hcov
  · rfl
  · exact layersClearRangeCovers_sound hwrap hcov k hk

/-- If `layersHasPageInRange loPage hiPage ls = false`, then every address `a` whose 4 KiB page
    lies in `[loPage, hiPage)` evaluates to `.conc` under `getLayers a ls`. -/
theorem getLayers_eq_conc_of_layersHasPageInRange_false
    (loPage hiPage : Nat) (ls : List MemTagLayer)
    (h : layersHasPageInRange loPage hiPage ls = false)
    {a : BitVec 64} (hlo : loPage ≤ (a.toNat >>> 12)) (hhi : (a.toNat >>> 12) < hiPage) :
    getLayers a ls = .conc := by
  induction ls with
  | nil => rfl
  | cons layer rest ih =>
    cases layer with
    | snapshot dm =>
      simp only [layersHasPageInRange, Bool.or_eq_false_iff] at h
      unfold getLayers
      rw [dmGet?_eq_none_of_dmHasPageInRange_false loPage hiPage dm h.1 hlo hhi]
      exact ih h.2
    | uninitRange b l =>
      unfold layersHasPageInRange at h
      by_cases hl0 : (l == 0) = true
      · have hl : l = 0 := beq_iff_eq.mp hl0
        subst hl
        simp only [beq_self_eq_true, ↓reduceIte] at h
        simp only [getLayers, inAddrRange_zero, Bool.false_eq_true, ↓reduceIte]
        exact ih h
      · simp only [hl0, Bool.false_eq_true, ↓reduceIte] at h
        cases hwrap : noWrap64 b l
        · simp [hwrap] at h
        · simp only [hwrap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, forceNat_eq,
            Bool.or_eq_false_iff] at h
          have hwrap' : b.toNat + l ≤ 2 ^ 64 := (noWrap64_iff b l).mp hwrap
          have hout : inAddrRange b l a = false := by
            cases hin : inAddrRange b l a
            · rfl
            · exfalso
              have ⟨hblo, hbhi⟩ := page_in_range_of_inAddrRange hwrap' hin
              have hlt1 : (b.toNat >>> 12).blt hiPage = true := Nat.blt_eq.mpr (by omega)
              have hlt2 : loPage.blt (((b.toNat + l - 1) >>> 12) + 1) = true :=
                Nat.blt_eq.mpr (by omega)
              have hboth : ((b.toNat >>> 12).blt hiPage &&
                  loPage.blt (((b.toNat + l - 1) >>> 12) + 1)) = true := by
                simp [hlt1, hlt2]
              rw [hboth] at h
              cases h.1
          simp only [getLayers, hout, Bool.false_eq_true, ↓reduceIte]
          exact ih h.2
    | clearRange b l =>
      simp only [layersHasPageInRange] at h
      simp only [getLayers]
      split
      · rfl
      · exact ih h

private theorem layersAllConcRangeNat_sound {a : BitVec 64} {n : Nat}
    (hwrap : a.toNat + n ≤ 2 ^ 64) :
    ∀ {ls : List MemTagLayer}, layersAllConcRangeNat a.toNat (a.toNat + n) ls = true →
      ∀ k < n, getLayers (a + BitVec.ofNat 64 k) ls = .conc
  | [], _ => fun _ _ => rfl
  | .snapshot _ :: _, h => by cases h
  | .clearRange b l :: rest, h => by
    unfold layersAllConcRangeNat at h
    split at h
    · next hcov =>
      simp only [Bool.and_eq_true, noWrap64_iff, Nat.ble_eq] at hcov
      rcases hcov with ⟨⟨hbwrap, hba⟩, han⟩
      intro k hk
      simp only [getLayers]
      have hin : inAddrRange b l (a + BitVec.ofNat 64 k) = true := by
        rw [inAddrRange_iff_bounds hbwrap]
        have ha := a.isLt
        have htoNat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        omega
      simp [hin]
    · intro k hk
      simp only [getLayers]
      split
      · rfl
      · exact layersAllConcRangeNat_sound hwrap h k hk
  | .uninitRange b l :: rest, h => by
    unfold layersAllConcRangeNat at h
    by_cases hl0 : (l == 0) = true
    · have hl : l = 0 := beq_iff_eq.mp hl0
      subst hl
      simp only [beq_self_eq_true, ↓reduceIte] at h
      intro k hk
      simp only [getLayers, inAddrRange_zero, Bool.false_eq_true, ↓reduceIte]
      exact layersAllConcRangeNat_sound hwrap h k hk
    · simp only [hl0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next hdisj =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, noWrap64_iff, Nat.ble_eq] at hdisj
        rcases hdisj with ⟨hbwrap, hsep⟩
        intro k hk
        have hout : inAddrRange b l (a + BitVec.ofNat 64 k) = false := by
          cases hin : inAddrRange b l (a + BitVec.ofNat 64 k)
          · rfl
          · exfalso
            have ⟨hlo, hhi⟩ := (inAddrRange_iff_bounds hbwrap).mp hin
            have ha := a.isLt
            have htoNat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            omega
        simp only [getLayers, hout, Bool.false_eq_true, ↓reduceIte]
        exact layersAllConcRangeNat_sound hwrap h k hk
      · cases h

private theorem layersAllConcRange_sound {a : BitVec 64} {n : Nat}
    (hwrap : a.toNat + n ≤ 2 ^ 64) {ls : List MemTagLayer}
    (h : layersAllConcRange a n ls = true) {k : Nat} (hk : k < n) :
    getLayers (a + BitVec.ofNat 64 k) ls = .conc := by
  cases ls with
  | nil => rfl
  | cons hd tl =>
    unfold layersAllConcRange at h
    simp only [forceNat_eq] at h
    exact layersAllConcRangeNat_sound hwrap h k hk

private theorem optByteTagToTag_byteTagToOpt (t : ByteTag) :
    optByteTagToTag (byteTagToOpt t) = t := by
  cases t <;> rfl

private theorem opt_casesOn_eq_optByteTagToTag_of_isSome {o : Option ByteTag}
    (h : o.isSome = true) (d : ByteTag) :
    Option.casesOn (motive := fun _ => ByteTag) o d (fun t => t) = optByteTagToTag o := by
  cases o with
  | none => cases h
  | some _ => rfl

private theorem oct1_get_isSome_of_leaf8AllSome {leaf : Oct1 (Option ByteTag)}
    (h : leaf8AllSome leaf = true) {j : Nat} (hj : j < 8) :
    (Oct1.get none leaf j).isSome = true := by
  cases leaf with
  | none => cases h
  | branch b0 b1 b2 b3 b4 b5 b6 b7 =>
    simp only [leaf8AllSome, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | 6, _ => exact h6
    | 7, _ => exact h7

private theorem get_leaf8ToByteTag8 (leaf : Oct1 (Option ByteTag)) {j : Nat} (hj : j < 8) :
    (leaf8ToByteTag8 leaf).get j = optByteTagToTag (Oct1.get none leaf j) := by
  cases leaf <;> match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem get_leaf8ToByteTag8WithLayers (a : BitVec 64) (ls : List MemTagLayer)
    (leaf : Oct1 (Option ByteTag)) {j : Nat} (hj : j < 8) :
    (leaf8ToByteTag8WithLayers a ls leaf).get j =
      optByteTagOrLayer (Oct1.get none leaf j) (a + BitVec.ofNat 64 j) ls := by
  cases leaf <;> match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem oct1_get_byteTag8ToLeaf8 (bs : ByteTag8) {j : Nat} (hj : j < 8) :
    Oct1.get none (byteTag8ToLeaf8 bs) j = byteTagToOpt (bs.get j) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem oct1_get_byteTag8ToSomeLeaf8 (bs : ByteTag8) {j : Nat} (hj : j < 8) :
    Oct1.get none (byteTag8ToSomeLeaf8 bs) j = some (bs.get j) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem oct1_get_oct1Set2 {α : Type} (d : α) (t : Oct1 α) {off k : Nat}
    (hoff : off ≤ 6) (hk : k < 8) (v0 v1 : α) :
    Oct1.get d (oct1Set2 d t off v0 v1) k =
      if k = off + 1 then v1
      else if k = off then v0
      else Oct1.get d t k := by
  match off, hoff with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    cases t <;> match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem oct1_get_oct1Set4 {α : Type} (d : α) (t : Oct1 α) {off k : Nat}
    (hoff : off ≤ 4) (hk : k < 8) (v0 v1 v2 v3 : α) :
    Oct1.get d (oct1Set4 d t off v0 v1 v2 v3) k =
      if k = off + 3 then v3
      else if k = off + 2 then v2
      else if k = off + 1 then v1
      else if k = off then v0
      else Oct1.get d t k := by
  match off, hoff with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    cases t <;> match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem div8_add_small {a : BitVec 64} {i : Nat} (hi : (a.toNat &&& 7) + i < 8) :
    (a + BitVec.ofNat 64 i).toNat >>> 3 = a.toNat >>> 3 ∧
      ((a + BitVec.ofNat 64 i).toNat &&& 7) = (a.toNat &&& 7) + i := by
  have ha := a.isLt
  have hmod : a.toNat &&& 7 = a.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  have htoNat : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  constructor
  · rw [htoNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
  · rw [htoNat, Nat.and_two_pow_sub_one_eq_mod _ 3]; omega

private theorem eq_add_small_iff_and7 {a a' : BitVec 64} {i : Nat}
    (hi : (a.toNat &&& 7) + i < 8) (hdiv : a'.toNat >>> 3 = a.toNat >>> 3) :
    a' = a + BitVec.ofNat 64 i ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + i := by
  have ⟨hdiv_i, hand_i⟩ := div8_add_small hi
  constructor
  · intro heq; rw [heq, hand_i]
  · intro hand
    apply BitVec.eq_of_toNat_eq
    have h1 : a'.toNat &&& 7 = a'.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod a'.toNat 3
    have h2 : (a + BitVec.ofNat 64 i).toNat &&& 7 = (a + BitVec.ofNat 64 i).toNat % 8 :=
      Nat.and_two_pow_sub_one_eq_mod _ 3
    have hd : a'.toNat >>> 3 = (a + BitVec.ofNat 64 i).toNat >>> 3 := hdiv.trans hdiv_i.symm
    simp only [Nat.shiftRight_eq_div_pow] at hd
    omega

private theorem noWrap_of_and7_add_le {a : BitVec 64} {n : Nat} (hle : (a.toNat &&& 7) + n ≤ 8) :
    a.toNat + n ≤ 2 ^ 64 := by
  have ha := a.isLt
  have hmod : a.toNat &&& 7 = a.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  omega

private theorem div8_eq_iff_add_lt8 {a a' : BitVec 64} (halign : (a.toNat &&& 7) = 0) :
    (a'.toNat >>> 3 = a.toNat >>> 3) ↔
      ∃ k < 8, a' = a + BitVec.ofNat 64 k ∧ (a'.toNat &&& 7) = k := by
  have hmod_a : a.toNat % 8 = 0 := by
    have h := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
    change a.toNat &&& 7 = a.toNat % 8 at h
    omega
  have hmod_a' : a'.toNat &&& 7 = a'.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod a'.toNat 3
  have ha := a.isLt
  have ha' := a'.isLt
  constructor
  · intro hdiv
    simp only [Nat.shiftRight_eq_div_pow] at hdiv
    refine ⟨a'.toNat % 8, by omega, ?_, hmod_a'⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rintro ⟨k, hk, rfl, _⟩
    simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem ByteTag8.ext_get {x y : ByteTag8} (h : ∀ j < 8, x.get j = y.get j) : x = y := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [ByteTag8.get] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

/-! ### Exact Pointwise Lookup Laws -/

@[simp] theorem get_empty (a : BitVec 64) : empty.get a = .conc := rfl

theorem get_of_isEmpty {mt : PartialMemTags} (h : mt.isEmpty = true) (a : BitVec 64) :
    mt.get a = .conc := by
  rcases mt with ⟨top, layers⟩
  simp only [isEmpty, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨htop, rfl⟩ := h
  unfold get
  rw [DirtyMap.get?_of_isEmpty htop a]
  rfl

theorem get_set (mt : PartialMemTags) (a a' : BitVec 64) (t : ByteTag) :
    (mt.set a t).get a' = if a' = a then t else mt.get a' := by
  unfold set
  by_cases htc : t.isConc = true
  · have ht : t = .conc := (ByteTag.isConc_iff t).mp htc
    subst ht
    simp only [htc, ↓reduceIte]
    by_cases hls : mt.layers.isEmpty = true
    · have hls_eq : mt.layers = [] := List.isEmpty_iff.mp hls
      simp only [hls, ↓reduceIte]
      by_cases htop : mt.top.isEmpty = true
      · simp only [htop, ↓reduceIte]
        have hemp : mt.isEmpty = true := by simp [isEmpty, htop, hls]
        rw [get_of_isEmpty hemp a']
        split <;> rfl
      · simp only [htop, Bool.false_eq_true, ↓reduceIte]
        unfold get
        rw [get?_dmEraseIfPresent, hls_eq]
        split <;> rfl
    · simp only [hls, Bool.false_eq_true, ↓reduceIte]
      by_cases hgl : (getLayers a mt.layers).isConc = true
      · have hgl_eq : getLayers a mt.layers = .conc := (ByteTag.isConc_iff _).mp hgl
        simp only [hgl, ↓reduceIte]
        by_cases htop : mt.top.isEmpty = true
        · simp only [htop, ↓reduceIte]
          split
          · next heq =>
            subst heq
            unfold get
            rw [DirtyMap.get?_of_isEmpty htop a']
            exact hgl_eq
          · rfl
        · simp only [htop, Bool.false_eq_true, ↓reduceIte]
          unfold get
          rw [get?_dmEraseIfPresent]
          split
          · next heq => subst heq; exact hgl_eq
          · rfl
      · simp only [hgl, Bool.false_eq_true, ↓reduceIte]
        unfold get
        rw [DirtyMap.get?_set]
        split <;> rfl
  · simp only [htc, Bool.false_eq_true, ↓reduceIte]
    unfold get
    rw [DirtyMap.get?_set]
    split <;> rfl

@[simp] theorem get_set_eq (mt : PartialMemTags) (a : BitVec 64) (t : ByteTag) :
    (mt.set a t).get a = t := by
  rw [get_set]; simp

theorem get_set_ne (mt : PartialMemTags) {a a' : BitVec 64} (hne : a' ≠ a) (t : ByteTag) :
    (mt.set a t).get a' = mt.get a' := by
  rw [get_set, ite_eq_right (fun h => absurd h hne)]

theorem get_markUninitRange (mt : PartialMemTags) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (mt.markUninitRange base len).get a = if inAddrRange base len a then .unknown else mt.get a := by
  unfold markUninitRange
  by_cases h0 : (len == 0) = true
  · have hlen0 : len = 0 := beq_iff_eq.mp h0
    subst hlen0
    simp []
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsmall : (len.ble 4096 && noWrap64 base len) = true
    · simp only [hsmall, ↓reduceIte]
      unfold get
      rw [dmSetRangeTag_get?]
      cases hin : inAddrRange base len a
      · have hnot : ¬ ((a - base).toNat < len) := by
          intro hlt; have := (inAddrRange_iff base a len).mpr hlt; rw [hin] at this; cases this
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      · have hlt := (inAddrRange_iff base a len).mp hin
        simp only [hlt, ↓reduceIte]
    · simp only [hsmall, Bool.false_eq_true, ↓reduceIte]
      unfold get
      rw [DirtyMap.get?_empty]
      simp only [getLayers]
      cases hin : inAddrRange base len a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases htop : mt.top.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte, getLayers]
        · simp only [↓reduceIte, DirtyMap.get?_of_isEmpty htop a]
      · simp only [↓reduceIte]

theorem get_markUninitRange_bounds (mt : PartialMemTags) {base : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len ≤ 2 ^ 64) (a : BitVec 64) :
    (mt.markUninitRange base len).get a =
      if base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len then .unknown else mt.get a := by
  rw [get_markUninitRange]
  cases hin : inAddrRange base len a
  · have hnot : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len) := by
      intro h; have := (inAddrRange_iff_bounds hwrap).mpr h; rw [hin] at this; contradiction
    simp [hnot]
  · have hyes := (inAddrRange_iff_bounds hwrap).mp hin
    simp [hyes]

theorem get_clearRange (mt : PartialMemTags) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (mt.clearRange base len).get a = if inAddrRange base len a then .conc else mt.get a := by
  unfold clearRange
  by_cases hskip : (len == 0 || mt.isEmpty) = true
  · simp only [hskip, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq] at hskip
    rcases hskip with rfl | hemp
    · simp
    · rw [get_of_isEmpty hemp a]
      split <;> rfl
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hlen : len ≠ 0 := by
      intro h0; subst h0; simp at hskip
    by_cases hwrap : noWrap64 base len = true
    · have hwrap' : base.toNat + len ≤ 2 ^ 64 := (noWrap64_iff base len).mp hwrap
      simp only [hwrap, ↓reduceIte, forceNat_eq]
      by_cases hls : mt.layers.isEmpty = true
      · have hls_eq : mt.layers = [] := List.isEmpty_iff.mp hls
        simp only [hls, ↓reduceIte]
        by_cases hhas : dmHasPageInRange (base.toNat >>> 12) (((base.toNat + len - 1) >>> 12) + 1) mt.top = false
        · simp only [hhas, Bool.not_false, ↓reduceIte]
          cases hin : inAddrRange base len a
          · simp
          · simp only [↓reduceIte]
            have ⟨hlo, hhi⟩ := page_in_range_of_inAddrRange hwrap' hin
            unfold get
            rw [dmGet?_eq_none_of_dmHasPageInRange_false _ _ mt.top hhas hlo hhi, hls_eq]
            rfl
        · have hhas' : dmHasPageInRange (base.toNat >>> 12) (((base.toNat + len - 1) >>> 12) + 1) mt.top = true := by
            cases hv : dmHasPageInRange (base.toNat >>> 12) (((base.toNat + len - 1) >>> 12) + 1) mt.top
            · exact absurd hv hhas
            · rfl
          simp only [hhas', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases halign : ((base.toNat &&& 4095) == 0 && (len &&& 4095) == 0) = true
          · simp only [halign, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at halign
            unfold get
            rw [dmGet?_dmEraseFullPages, hls_eq]
            have hiff := page_in_range_iff_inAddrRange_aligned (a := a) hwrap' hlen halign.1 halign.2
            cases hin : inAddrRange base len a
            · have hnot : ¬ ((base.toNat >>> 12) ≤ (a.toNat >>> 12) ∧
                  (a.toNat >>> 12) < (((base.toNat + len - 1) >>> 12) + 1)) := by
                intro hr; have := hiff.mp hr; rw [hin] at this; cases this
              simp [hnot]
            · have hyes := hiff.mpr hin
              simp [hyes, getLayers]
          · simp only [halign, Bool.false_eq_true, ↓reduceIte]
            by_cases hsmall : len.ble 4096 = true
            · simp only [hsmall, ↓reduceIte]
              unfold get
              rw [get?_dmEraseRange, hls_eq]
              cases hin : inAddrRange base len a <;> simp [getLayers]
            · simp only [hsmall, Bool.false_eq_true, ↓reduceIte]
              unfold get
              rw [DirtyMap.get?_empty, hls_eq]
              simp only [getLayers]
      · simp only [hls, Bool.false_eq_true, ↓reduceIte]
        by_cases hdisj : (!dmHasPageInRange (base.toNat >>> 12) (((base.toNat + len - 1) >>> 12) + 1) mt.top &&
            !layersHasPageInRange (base.toNat >>> 12) (((base.toNat + len - 1) >>> 12) + 1) mt.layers) = true
        · simp only [hdisj, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdisj
          cases hin : inAddrRange base len a
          · simp
          · simp only [↓reduceIte]
            have ⟨hlo, hhi⟩ := page_in_range_of_inAddrRange hwrap' hin
            unfold get
            rw [dmGet?_eq_none_of_dmHasPageInRange_false _ _ mt.top hdisj.1 hlo hhi,
              getLayers_eq_conc_of_layersHasPageInRange_false _ _ mt.layers hdisj.2 hlo hhi]
        · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
          by_cases hsmall : len.ble 4096 = true
          · simp only [hsmall, ↓reduceIte]
            unfold get
            rw [dmSetRangeTag_get?]
            cases hin : inAddrRange base len a
            · have hnot : ¬ ((a - base).toNat < len) := by
                intro hlt; have := (inAddrRange_iff base a len).mpr hlt; rw [hin] at this; cases this
              simp only [hnot, Bool.false_eq_true, ↓reduceIte]
            · have hlt := (inAddrRange_iff base a len).mp hin
              simp only [hlt, ↓reduceIte]
          · simp only [hsmall, Bool.false_eq_true, ↓reduceIte]
            unfold get
            rw [DirtyMap.get?_empty]
            simp only [getLayers]
            cases hin : inAddrRange base len a
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases htop : mt.top.isEmpty
              · simp only [Bool.false_eq_true, ↓reduceIte, getLayers]
              · simp only [↓reduceIte, DirtyMap.get?_of_isEmpty htop a]
            · simp only [↓reduceIte]
    · simp only [hwrap, Bool.false_eq_true, ↓reduceIte]
      by_cases hls : mt.layers.isEmpty = true
      · have hls_eq : mt.layers = [] := List.isEmpty_iff.mp hls
        simp only [hls, ↓reduceIte]
        by_cases hsmall : len.ble 4096 = true
        · simp only [hsmall, ↓reduceIte]
          unfold get
          rw [get?_dmEraseRange, hls_eq]
          cases hin : inAddrRange base len a <;> simp [getLayers]
        · simp only [hsmall, Bool.false_eq_true, ↓reduceIte]
          unfold get
          rw [DirtyMap.get?_empty, hls_eq]
          simp only [getLayers]
      · simp only [hls, Bool.false_eq_true, ↓reduceIte]
        unfold get
        rw [DirtyMap.get?_empty]
        simp only [getLayers]
        cases hin : inAddrRange base len a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases htop : mt.top.isEmpty
          · simp only [Bool.false_eq_true, ↓reduceIte, getLayers]
          · simp only [↓reduceIte, DirtyMap.get?_of_isEmpty htop a]
        · simp only [↓reduceIte]

theorem get_clearRange_bounds (mt : PartialMemTags) {base : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len ≤ 2 ^ 64) (a : BitVec 64) :
    (mt.clearRange base len).get a =
      if base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len then .conc else mt.get a := by
  rw [get_clearRange]
  cases hin : inAddrRange base len a
  · have hnot : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len) := by
      intro h; have := (inAddrRange_iff_bounds hwrap).mpr h; rw [hin] at this; contradiction
    simp [hnot]
  · have hyes := (inAddrRange_iff_bounds hwrap).mp hin
    simp [hyes]

theorem get_markUninitRanges (mt : PartialMemTags) (ranges : List (BitVec 64 × Nat)) (a : BitVec 64) :
    (mt.markUninitRanges ranges).get a =
      if ranges.any (fun r => inAddrRange r.1 r.2 a) then .unknown else mt.get a := by
  induction ranges generalizing mt with
  | nil => simp [markUninitRanges]
  | cons r rest ih =>
    rcases r with ⟨base, len⟩
    simp only [markUninitRanges, ih, get_markUninitRange, List.any_cons]
    by_cases h1 : rest.any (fun r => inAddrRange r.1 r.2 a) = true <;>
      by_cases h2 : inAddrRange base len a = true <;> simp [h1, h2]

theorem get_clearRanges (mt : PartialMemTags) (ranges : List (BitVec 64 × Nat)) (a : BitVec 64) :
    (mt.clearRanges ranges).get a =
      if ranges.any (fun r => inAddrRange r.1 r.2 a) then .conc else mt.get a := by
  induction ranges generalizing mt with
  | nil => simp [clearRanges]
  | cons r rest ih =>
    rcases r with ⟨base, len⟩
    simp only [clearRanges, ih, get_clearRange, List.any_cons]
    by_cases h1 : rest.any (fun r => inAddrRange r.1 r.2 a) = true <;>
      by_cases h2 : inAddrRange base len a = true <;> simp [h1, h2]

private theorem isRangeAllConcLoop_sound {mt : PartialMemTags} {a : BitVec 64} :
    ∀ {n : Nat}, mt.isRangeAllConcLoop a n = true →
      ∀ k < n, mt.get (a + BitVec.ofNat 64 k) = .conc
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    unfold isRangeAllConcLoop at h
    simp only [Bool.and_eq_true, ByteTag.isConc_iff] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hstep : a + BitVec.ofNat 64 (k' + 1) = (a + 1#64) + BitVec.ofNat 64 k' := by
        bv_omega
      rw [hstep]
      exact isRangeAllConcLoop_sound h.2 k' (Nat.lt_of_succ_lt_succ hk)

theorem isRangeAllConc_sound {mt : PartialMemTags} {a : BitVec 64} {n : Nat}
    (h : mt.isRangeAllConc a n = true) :
    ∀ k < n, mt.get (a + BitVec.ofNat 64 k) = .conc := by
  unfold isRangeAllConc at h
  by_cases hskip : (n == 0 || mt.isEmpty) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at hskip
    rcases hskip with rfl | hemp
    · intro k hk; omega
    · intro k _; exact get_of_isEmpty hemp _
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
    have hn : n ≠ 0 := by intro h0; subst h0; simp at hskip
    by_cases hwrap : noWrap64 a n = true
    · have hwrap' : a.toNat + n ≤ 2 ^ 64 := (noWrap64_iff a n).mp hwrap
      simp only [hwrap, ↓reduceIte] at h
      by_cases hlok : layersAllConcRange a n mt.layers = true
      · simp only [hlok, ↓reduceIte] at h
        by_cases htop : mt.top.isEmpty = true
        · intro k hk
          unfold get
          rw [DirtyMap.get?_of_isEmpty htop,
            layersAllConcRange_sound hwrap' hlok hk]
        · simp only [htop, Bool.false_eq_true, ↓reduceIte, forceNat_eq] at h
          by_cases hhas : dmHasPageInRange (a.toNat >>> 12) (((a.toNat + n - 1) >>> 12) + 1) mt.top = false
          · intro k hk
            unfold get
            have ha := a.isLt
            have htoNat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hlo : (a.toNat >>> 12) ≤ ((a + BitVec.ofNat 64 k).toNat >>> 12) := by
              rw [htoNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
            have hhi : ((a + BitVec.ofNat 64 k).toNat >>> 12) < (((a.toNat + n - 1) >>> 12) + 1) := by
              rw [htoNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
            rw [dmGet?_eq_none_of_dmHasPageInRange_false _ _ mt.top hhas hlo hhi,
              layersAllConcRange_sound hwrap' hlok hk]
          · have hhas' : dmHasPageInRange (a.toNat >>> 12) (((a.toNat + n - 1) >>> 12) + 1) mt.top = true := by
              cases hv : dmHasPageInRange (a.toNat >>> 12) (((a.toNat + n - 1) >>> 12) + 1) mt.top
              · exact absurd hv hhas
              · rfl
            simp only [hhas', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            exact isRangeAllConcLoop_sound h
      · simp only [hlok, Bool.false_eq_true, ↓reduceIte, forceNat_eq] at h
        by_cases hdisj : (!dmHasPageInRange (a.toNat >>> 12) (((a.toNat + n - 1) >>> 12) + 1) mt.top &&
            !layersHasPageInRange (a.toNat >>> 12) (((a.toNat + n - 1) >>> 12) + 1) mt.layers) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdisj
          intro k hk
          unfold get
          have ha := a.isLt
          have htoNat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hlo : (a.toNat >>> 12) ≤ ((a + BitVec.ofNat 64 k).toNat >>> 12) := by
            rw [htoNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
          have hhi : ((a + BitVec.ofNat 64 k).toNat >>> 12) < (((a.toNat + n - 1) >>> 12) + 1) := by
            rw [htoNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
          rw [dmGet?_eq_none_of_dmHasPageInRange_false _ _ mt.top hdisj.1 hlo hhi,
            getLayers_eq_conc_of_layersHasPageInRange_false _ _ mt.layers hdisj.2 hlo hhi]
        · simp only [hdisj, Bool.false_eq_true, ↓reduceIte] at h
          exact isRangeAllConcLoop_sound h
    · simp only [hwrap, Bool.false_eq_true, ↓reduceIte] at h
      exact isRangeAllConcLoop_sound h

/-! ### Multi-Byte `get*` / `set*` Exact Characterizations -/

theorem get_get1 (mt : PartialMemTags) (a : BitVec 64) {j : Nat} (hj : j < 8) :
    (mt.get1 a).get j = if j = 0 then mt.get a else .conc := by
  unfold get1
  split
  · next hemp =>
    rw [ByteTag8.get_conc, get_of_isEmpty hemp a]
    split <;> rfl
  · match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get_get2 (mt : PartialMemTags) (a : BitVec 64) {j : Nat} (hj : j < 8) :
    (mt.get2 a).get j = if j < 2 then mt.get (a + BitVec.ofNat 64 j) else .conc := by
  unfold get2
  split
  · next hemp =>
    rw [ByteTag8.get_conc]
    split
    · exact (get_of_isEmpty hemp _).symm
    · rfl
  · simp only [forceNat_eq]
    split
    · next hoff_ble =>
      have hoff : (a.toNat &&& 7) ≤ 6 := Nat.ble_eq.mp hoff_ble
      have hwrap := noWrap_of_and7_add_le (a := a) (n := 2) (by omega)
      cases hleaf : mt.top.getLeaf8? a with
      | none =>
        split
        · next hlok =>
          rw [ByteTag8.get_conc]
          split
          · next hj2 =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (by omega),
              layersAllConcRange_sound hwrap hlok hj2]
          · rfl
        · match j, hj with
          | 0, _ =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (i := 0) (by omega)]
            rfl
          | 1, _ =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (i := 1) (by omega)]
            rfl
          | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      | some leaf =>
        dsimp only
        split
        · next hfast =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hfast
          match j, hj with
          | 0, _ =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 0) (by omega), Nat.add_zero]
            simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, ByteTag8.get]
            rcases hfast with ⟨hs0, _⟩ | hlok
            · exact (opt_casesOn_eq_optByteTagToTag_of_isSome hs0 _).symm
            · rw [layersAllConcRange_sound hwrap hlok (k := 0) (by omega)]
              cases Oct1.get none leaf (a.toNat &&& 7) <;> rfl
          | 1, _ =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 1) (by omega)]
            simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, ByteTag8.get]
            rcases hfast with ⟨_, hs1⟩ | hlok
            · exact (opt_casesOn_eq_optByteTagToTag_of_isSome hs1 _).symm
            · rw [layersAllConcRange_sound hwrap hlok (k := 1) (by omega)]
              cases Oct1.get none leaf ((a.toNat &&& 7) + 1) <;> rfl
          | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        · match j, hj with
          | 0, _ =>
            unfold get optByteTagOrLayer
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 0) (by omega), Nat.add_zero]
            rfl
          | 1, _ =>
            unfold get optByteTagOrLayer
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 1) (by omega)]
            rfl
          | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get_get4 (mt : PartialMemTags) (a : BitVec 64) {j : Nat} (hj : j < 8) :
    (mt.get4 a).get j = if j < 4 then mt.get (a + BitVec.ofNat 64 j) else .conc := by
  unfold get4
  split
  · next hemp =>
    rw [ByteTag8.get_conc]
    split
    · exact (get_of_isEmpty hemp _).symm
    · rfl
  · simp only [forceNat_eq]
    split
    · next hoff_ble =>
      have hoff : (a.toNat &&& 7) ≤ 4 := Nat.ble_eq.mp hoff_ble
      have hwrap := noWrap_of_and7_add_le (a := a) (n := 4) (by omega)
      cases hleaf : mt.top.getLeaf8? a with
      | none =>
        split
        · next hlok =>
          rw [ByteTag8.get_conc]
          split
          · next hj4 =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (by omega),
              layersAllConcRange_sound hwrap hlok hj4]
          · rfl
        · match j, hj with
          | 0, _ =>
            unfold get; rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (i := 0) (by omega)]; rfl
          | 1, _ =>
            unfold get; rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (i := 1) (by omega)]; rfl
          | 2, _ =>
            unfold get; rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (i := 2) (by omega)]; rfl
          | 3, _ =>
            unfold get; rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (i := 3) (by omega)]; rfl
          | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      | some leaf =>
        dsimp only
        split
        · next hfast =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hfast
          match j, hj with
          | 0, _ =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 0) (by omega), Nat.add_zero]
            simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, ByteTag8.get]
            rcases hfast with ⟨⟨⟨hs0, _⟩, _⟩, _⟩ | hlok
            · exact (opt_casesOn_eq_optByteTagToTag_of_isSome hs0 _).symm
            · rw [layersAllConcRange_sound hwrap hlok (k := 0) (by omega)]
              cases Oct1.get none leaf (a.toNat &&& 7) <;> rfl
          | 1, _ =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 1) (by omega)]
            simp only [show (1 : Nat) < 4 by omega, ↓reduceIte, ByteTag8.get]
            rcases hfast with ⟨⟨⟨_, hs1⟩, _⟩, _⟩ | hlok
            · exact (opt_casesOn_eq_optByteTagToTag_of_isSome hs1 _).symm
            · rw [layersAllConcRange_sound hwrap hlok (k := 1) (by omega)]
              cases Oct1.get none leaf ((a.toNat &&& 7) + 1) <;> rfl
          | 2, _ =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 2) (by omega)]
            simp only [show (2 : Nat) < 4 by omega, ↓reduceIte, ByteTag8.get]
            rcases hfast with ⟨⟨_, hs2⟩, _⟩ | hlok
            · exact (opt_casesOn_eq_optByteTagToTag_of_isSome hs2 _).symm
            · rw [layersAllConcRange_sound hwrap hlok (k := 2) (by omega)]
              cases Oct1.get none leaf ((a.toNat &&& 7) + 2) <;> rfl
          | 3, _ =>
            unfold get
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 3) (by omega)]
            simp only [show (3 : Nat) < 4 by omega, ↓reduceIte, ByteTag8.get]
            rcases hfast with ⟨_, hs3⟩ | hlok
            · exact (opt_casesOn_eq_optByteTagToTag_of_isSome hs3 _).symm
            · rw [layersAllConcRange_sound hwrap hlok (k := 3) (by omega)]
              cases Oct1.get none leaf ((a.toNat &&& 7) + 3) <;> rfl
          | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        · match j, hj with
          | 0, _ =>
            unfold get optByteTagOrLayer
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 0) (by omega), Nat.add_zero]; rfl
          | 1, _ =>
            unfold get optByteTagOrLayer
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 1) (by omega)]; rfl
          | 2, _ =>
            unfold get optByteTagOrLayer
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 2) (by omega)]; rfl
          | 3, _ =>
            unfold get optByteTagOrLayer
            rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := 3) (by omega)]; rfl
          | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get_get8 (mt : PartialMemTags) (a : BitVec 64) {j : Nat} (hj : j < 8) :
    (mt.get8 a).get j = mt.get (a + BitVec.ofNat 64 j) := by
  unfold get8
  split
  · next hemp =>
    rw [ByteTag8.get_conc, get_of_isEmpty hemp]
  · split
    · next halign_beq =>
      have halign : (a.toNat &&& 7) = 0 := beq_iff_eq.mp halign_beq
      have hwrap := noWrap_of_and7_add_le (a := a) (n := 8) (by omega)
      cases hleaf : mt.top.getLeaf8? a with
      | none =>
        split
        · next hlok =>
          rw [ByteTag8.get_conc]
          unfold get
          rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (by omega),
            layersAllConcRange_sound hwrap hlok hj]
        · unfold get
          rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (by omega)]
          match j, hj with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      | some leaf =>
        dsimp only
        split
        · next hfast =>
          rw [get_leaf8ToByteTag8 leaf hj]
          unfold get
          rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := j) (by omega), halign, Nat.zero_add]
          simp only [Bool.or_eq_true] at hfast
          rcases hfast with hall | hlok
          · exact (opt_casesOn_eq_optByteTagToTag_of_isSome
              (oct1_get_isSome_of_leaf8AllSome hall hj) _).symm
          · rw [layersAllConcRange_sound hwrap hlok hj]
            cases Oct1.get none leaf j <;> rfl
        · rw [get_leaf8ToByteTag8WithLayers a mt.layers leaf hj]
          unfold get optByteTagOrLayer
          rw [DirtyMap.getLeaf8?_add_eq mt.top hleaf (i := j) (by omega), halign, Nat.zero_add]
    · match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem bv64_add8_add (a : BitVec 64) {k : Nat} (hk : k < 8) :
    (a + 8#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (8 + k) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem getByte_get16 (mt : PartialMemTags) (a : BitVec 64) {j : Nat} (hj : j < 16) :
    (mt.get16 a).getByte j = mt.get (a + BitVec.ofNat 64 j) := by
  unfold get16
  split
  · next hemp =>
    rw [get_of_isEmpty hemp]
    unfold VRegTag.getByte
    split <;> exact ByteTag8.get_conc _
  · unfold VRegTag.getByte
    rw [VRegTag.lo8_ofByteTag8s, VRegTag.hi8_ofByteTag8s]
    by_cases hj8 : j < 8
    · simp only [hj8, ↓reduceIte]
      exact get_get8 mt a hj8
    · simp only [hj8, ↓reduceIte]
      rw [get_get8 mt (a + 8#64) (by omega), bv64_add8_add a (by omega)]
      have hsub : 8 + (j - 8) = j := by omega
      rw [hsub]

private theorem bv64_add_ofNat_inj {a : BitVec 64} {i j : Nat}
    (hi : i < 16) (hj : j < 16) (h : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j) :
    i = j := by
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h2
  exact h2

private theorem get_set2Slow (mt : PartialMemTags) (a a' : BitVec 64) (bs : ByteTag8) :
    (mt.set2Slow a bs).get a' =
      if a' = a + 1#64 then bs.b1
      else if a' = a + 0#64 then bs.b0
      else mt.get a' := by
  simp only [set2Slow, get_set]

private theorem get?_oldLeaf_eq {α : Type} (dm : DirtyMap α) {a a' : BitVec 64}
    (hdiv : a'.toNat >>> 3 = a.toNat >>> 3) :
    Oct1.get none
      (Option.casesOn (motive := fun _ => Oct1 (Option α)) (dm.getLeaf8? a) .none fun l => l)
      (a'.toNat &&& 7) = dm.get? a' := by
  cases hleaf : dm.getLeaf8? a with
  | none => exact (DirtyMap.getLeaf8?_none dm hdiv hleaf).symm
  | some leaf => exact (DirtyMap.getLeaf8?_eq dm hdiv hleaf).symm

private theorem get_set2_leaf_conc (mt : PartialMemTags) {a a' : BitVec 64} (bs : ByteTag8)
    (hoff : (a.toNat &&& 7) ≤ 6) (hlok : layersAllConcRange a 2 mt.layers = true)
    (oldLeaf : Oct1 (Option ByteTag))
    (hold : a'.toNat >>> 3 = a.toNat >>> 3 → Oct1.get none oldLeaf (a'.toNat &&& 7) = mt.top.get? a') :
    (PartialMemTags.mk
      (mt.top.setLeaf8 a
        (oct1Set2 none oldLeaf (a.toNat &&& 7) (byteTagToOpt bs.b0) (byteTagToOpt bs.b1)))
      mt.layers).get a' =
      if a' = a + 1#64 then bs.b1
      else if a' = a + 0#64 then bs.b0
      else mt.get a' := by
  have hwrap := noWrap_of_and7_add_le (a := a) (n := 2) (by omega)
  have hk_lt : (a'.toNat &&& 7) < 8 := by rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
  unfold get
  by_cases hdiv : a'.toNat >>> 3 = a.toNat >>> 3
  · simp only [DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte, oct1_get_oct1Set2 none oldLeaf hoff hk_lt]
    have heq1 : a' = a + 1#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + 1 :=
      eq_add_small_iff_and7 (i := 1) (by omega) hdiv
    have heq0 : a' = a + 0#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) := by
      simpa using eq_add_small_iff_and7 (i := 0) (by omega) hdiv
    by_cases h1 : (a'.toNat &&& 7) = (a.toNat &&& 7) + 1
    · have ha1 : a' = a + 1#64 := heq1.mpr h1
      simp only [h1, ↓reduceIte]
      simp only [ha1, ↓reduceIte]
      rw [layersAllConcRange_sound hwrap hlok (k := 1) (by omega)]
      cases bs.b1 <;> rfl
    · have hna1 : a' ≠ a + 1#64 := fun h => h1 (heq1.mp h)
      simp only [h1, hna1, ↓reduceIte]
      by_cases h0 : (a'.toNat &&& 7) = (a.toNat &&& 7)
      · have ha0 : a' = a + 0#64 := heq0.mpr h0
        simp only [h0, ↓reduceIte]
        simp only [ha0, ↓reduceIte]
        have hgl0 := layersAllConcRange_sound hwrap hlok (k := 0) (by omega)
        rw [show a + 0#64 = a + BitVec.ofNat 64 0 from rfl, hgl0]
        cases bs.b0 <;> rfl
      · have hna0 : a' ≠ a + 0#64 := fun h => h0 (heq0.mp h)
        simp only [h0, hna0, ↓reduceIte, hold hdiv]
  · rw [DirtyMap.get?_setLeaf8, ite_eq_right (fun h => absurd h hdiv)]
    have hne1 : a' ≠ a + 1#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 1) (by omega)).1)
    have hne0 : a' ≠ a + 0#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 0) (by omega)).1)
    simp only [hne1, hne0, ↓reduceIte]

theorem get_set2 (mt : PartialMemTags) (a a' : BitVec 64) (bs : ByteTag8) :
    (mt.set2 a bs).get a' =
      if a' = a + 1#64 then bs.b1
      else if a' = a + 0#64 then bs.b0
      else mt.get a' := by
  unfold set2
  split
  · next hfast =>
    simp only [Bool.and_eq_true, ByteTag.isConc_iff] at hfast
    obtain ⟨⟨hemp, hb0⟩, hb1⟩ := hfast
    rw [get_of_isEmpty hemp a', hb0, hb1]
    split
    · rfl
    · split <;> rfl
  · simp only [forceNat_eq]
    split
    · next hoff_ble =>
      have hoff : (a.toNat &&& 7) ≤ 6 := Nat.ble_eq.mp hoff_ble
      have hwrap := noWrap_of_and7_add_le (a := a) (n := 2) (by omega)
      split
      · next hlok =>
        cases hleaf : mt.top.getLeaf8? a with
        | none =>
          split
          · next hconc =>
            simp only [Bool.and_eq_true, ByteTag.isConc_iff] at hconc
            obtain ⟨hb0, hb1⟩ := hconc
            rw [hb0, hb1]
            split
            · next heq =>
              subst heq; unfold get
              rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (i := 1) (by omega),
                layersAllConcRange_sound hwrap hlok (k := 1) (by omega)]
            · split
              · next heq =>
                subst heq; unfold get
                rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (i := 0) (by omega),
                  layersAllConcRange_sound hwrap hlok (k := 0) (by omega)]
              · rfl
          · exact get_set2_leaf_conc mt bs hoff hlok .none
              (fun hdiv => (DirtyMap.getLeaf8?_none mt.top hdiv hleaf).symm)
        | some leaf =>
          exact get_set2_leaf_conc mt bs hoff hlok leaf
            (fun hdiv => (DirtyMap.getLeaf8?_eq mt.top hdiv hleaf).symm)
      · have hk_lt : (a'.toNat &&& 7) < 8 := by rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
        unfold get
        by_cases hdiv : a'.toNat >>> 3 = a.toNat >>> 3
        · simp only [DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte, oct1_get_oct1Set2 none _ hoff hk_lt]
          have heq1 : a' = a + 1#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + 1 :=
            eq_add_small_iff_and7 (i := 1) (by omega) hdiv
          have heq0 : a' = a + 0#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) := by
            simpa using eq_add_small_iff_and7 (i := 0) (by omega) hdiv
          by_cases h1 : (a'.toNat &&& 7) = (a.toNat &&& 7) + 1
          · simp only [h1, ↓reduceIte]
            simp only [heq1.mpr h1, ↓reduceIte]
          · have hna1 : a' ≠ a + 1#64 := fun h => h1 (heq1.mp h)
            simp only [h1, hna1, ↓reduceIte]
            by_cases h0 : (a'.toNat &&& 7) = (a.toNat &&& 7)
            · simp only [h0, ↓reduceIte]
              simp only [heq0.mpr h0, ↓reduceIte]
            · have hna0 : a' ≠ a + 0#64 := fun h => h0 (heq0.mp h)
              simp only [h0, hna0, ↓reduceIte, get?_oldLeaf_eq mt.top hdiv]
        · rw [DirtyMap.get?_setLeaf8, ite_eq_right (fun h => absurd h hdiv)]
          have hne1 : a' ≠ a + 1#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 1) (by omega)).1)
          have hne0 : a' ≠ a + 0#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 0) (by omega)).1)
          simp only [hne1, hne0, ↓reduceIte]
    · exact get_set2Slow mt a a' bs

theorem get_set2_at (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) {i : Nat} (hi : i < 2) :
    (mt.set2 a bs).get (a + BitVec.ofNat 64 i) = bs.get i := by
  rw [get_set2]
  match i, hi with
  | 0, _ =>
    have hne : a + 0#64 ≠ a + 1#64 := fun h => by
      have := bv64_add_ofNat_inj (by omega) (by omega) h; omega
    simp [ByteTag8.get]
  | 1, _ => simp [ByteTag8.get]

theorem get_set2_out (mt : PartialMemTags) {a a' : BitVec 64} (bs : ByteTag8)
    (hout : ∀ i < 2, a' ≠ a + BitVec.ofNat 64 i) :
    (mt.set2 a bs).get a' = mt.get a' := by
  have h0 : a' ≠ a := by simpa using hout 0 (by omega)
  simp [get_set2, hout 1 (by omega), h0]

private theorem get_set4Slow (mt : PartialMemTags) (a a' : BitVec 64) (bs : ByteTag8) :
    (mt.set4Slow a bs).get a' =
      if a' = a + 3#64 then bs.b3
      else if a' = a + 2#64 then bs.b2
      else if a' = a + 1#64 then bs.b1
      else if a' = a + 0#64 then bs.b0
      else mt.get a' := by
  simp only [set4Slow, get_set]

private theorem get_set4_leaf_conc (mt : PartialMemTags) {a a' : BitVec 64} (bs : ByteTag8)
    (hoff : (a.toNat &&& 7) ≤ 4) (hlok : layersAllConcRange a 4 mt.layers = true)
    (oldLeaf : Oct1 (Option ByteTag))
    (hold : a'.toNat >>> 3 = a.toNat >>> 3 → Oct1.get none oldLeaf (a'.toNat &&& 7) = mt.top.get? a') :
    (PartialMemTags.mk
      (mt.top.setLeaf8 a
        (oct1Set4 none oldLeaf (a.toNat &&& 7)
          (byteTagToOpt bs.b0) (byteTagToOpt bs.b1)
          (byteTagToOpt bs.b2) (byteTagToOpt bs.b3)))
      mt.layers).get a' =
      if a' = a + 3#64 then bs.b3
      else if a' = a + 2#64 then bs.b2
      else if a' = a + 1#64 then bs.b1
      else if a' = a + 0#64 then bs.b0
      else mt.get a' := by
  have hwrap := noWrap_of_and7_add_le (a := a) (n := 4) (by omega)
  have hk_lt : (a'.toNat &&& 7) < 8 := by rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
  unfold get
  by_cases hdiv : a'.toNat >>> 3 = a.toNat >>> 3
  · simp only [DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte, oct1_get_oct1Set4 none oldLeaf hoff hk_lt]
    have heq3 : a' = a + 3#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + 3 :=
      eq_add_small_iff_and7 (i := 3) (by omega) hdiv
    have heq2 : a' = a + 2#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + 2 :=
      eq_add_small_iff_and7 (i := 2) (by omega) hdiv
    have heq1 : a' = a + 1#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + 1 :=
      eq_add_small_iff_and7 (i := 1) (by omega) hdiv
    have heq0 : a' = a + 0#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) := by
      simpa using eq_add_small_iff_and7 (i := 0) (by omega) hdiv
    by_cases h3 : (a'.toNat &&& 7) = (a.toNat &&& 7) + 3
    · have ha3 : a' = a + 3#64 := heq3.mpr h3
      simp only [h3, ↓reduceIte]
      simp only [ha3, ↓reduceIte]
      rw [layersAllConcRange_sound hwrap hlok (k := 3) (by omega)]
      cases bs.b3 <;> rfl
    · have hna3 : a' ≠ a + 3#64 := fun h => h3 (heq3.mp h)
      simp only [h3, hna3, ↓reduceIte]
      by_cases h2 : (a'.toNat &&& 7) = (a.toNat &&& 7) + 2
      · have ha2 : a' = a + 2#64 := heq2.mpr h2
        simp only [h2, ↓reduceIte]
        simp only [ha2, ↓reduceIte]
        rw [layersAllConcRange_sound hwrap hlok (k := 2) (by omega)]
        cases bs.b2 <;> rfl
      · have hna2 : a' ≠ a + 2#64 := fun h => h2 (heq2.mp h)
        simp only [h2, hna2, ↓reduceIte]
        by_cases h1 : (a'.toNat &&& 7) = (a.toNat &&& 7) + 1
        · have ha1 : a' = a + 1#64 := heq1.mpr h1
          simp only [h1, ↓reduceIte]
          simp only [ha1, ↓reduceIte]
          rw [layersAllConcRange_sound hwrap hlok (k := 1) (by omega)]
          cases bs.b1 <;> rfl
        · have hna1 : a' ≠ a + 1#64 := fun h => h1 (heq1.mp h)
          simp only [h1, hna1, ↓reduceIte]
          by_cases h0 : (a'.toNat &&& 7) = (a.toNat &&& 7)
          · have ha0 : a' = a + 0#64 := heq0.mpr h0
            simp only [h0, ↓reduceIte]
            simp only [ha0, ↓reduceIte]
            have hgl0 := layersAllConcRange_sound hwrap hlok (k := 0) (by omega)
            rw [show a + 0#64 = a + BitVec.ofNat 64 0 from rfl, hgl0]
            cases bs.b0 <;> rfl
          · have hna0 : a' ≠ a + 0#64 := fun h => h0 (heq0.mp h)
            simp only [h0, hna0, ↓reduceIte, hold hdiv]
  · rw [DirtyMap.get?_setLeaf8, ite_eq_right (fun h => absurd h hdiv)]
    have hne3 : a' ≠ a + 3#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 3) (by omega)).1)
    have hne2 : a' ≠ a + 2#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 2) (by omega)).1)
    have hne1 : a' ≠ a + 1#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 1) (by omega)).1)
    have hne0 : a' ≠ a + 0#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 0) (by omega)).1)
    simp only [hne3, hne2, hne1, hne0, ↓reduceIte]

theorem get_set4 (mt : PartialMemTags) (a a' : BitVec 64) (bs : ByteTag8) :
    (mt.set4 a bs).get a' =
      if a' = a + 3#64 then bs.b3
      else if a' = a + 2#64 then bs.b2
      else if a' = a + 1#64 then bs.b1
      else if a' = a + 0#64 then bs.b0
      else mt.get a' := by
  unfold set4
  split
  · next hfast =>
    simp only [Bool.and_eq_true, ByteTag.isConc_iff] at hfast
    obtain ⟨⟨⟨⟨hemp, hb0⟩, hb1⟩, hb2⟩, hb3⟩ := hfast
    rw [get_of_isEmpty hemp a', hb0, hb1, hb2, hb3]
    repeat (split; rfl)
    rfl
  · simp only [forceNat_eq]
    split
    · next hoff_ble =>
      have hoff : (a.toNat &&& 7) ≤ 4 := Nat.ble_eq.mp hoff_ble
      have hwrap := noWrap_of_and7_add_le (a := a) (n := 4) (by omega)
      split
      · next hlok =>
        cases hleaf : mt.top.getLeaf8? a with
        | none =>
          split
          · next hconc =>
            simp only [Bool.and_eq_true, ByteTag.isConc_iff] at hconc
            obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hconc
            rw [hb0, hb1, hb2, hb3]
            have hget : ∀ k < 4, mt.get (a + BitVec.ofNat 64 k) = .conc := fun k hk => by
              unfold get
              rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (by omega),
                layersAllConcRange_sound hwrap hlok hk]
            split; · next heq => subst heq; exact hget 3 (by omega)
            split; · next heq => subst heq; exact hget 2 (by omega)
            split; · next heq => subst heq; exact hget 1 (by omega)
            split; · next heq => subst heq; exact hget 0 (by omega)
            rfl
          · exact get_set4_leaf_conc mt bs hoff hlok .none
              (fun hdiv => (DirtyMap.getLeaf8?_none mt.top hdiv hleaf).symm)
        | some leaf =>
          exact get_set4_leaf_conc mt bs hoff hlok leaf
            (fun hdiv => (DirtyMap.getLeaf8?_eq mt.top hdiv hleaf).symm)
      · have hk_lt : (a'.toNat &&& 7) < 8 := by rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
        unfold get
        by_cases hdiv : a'.toNat >>> 3 = a.toNat >>> 3
        · simp only [DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte, oct1_get_oct1Set4 none _ hoff hk_lt]
          have heq3 : a' = a + 3#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + 3 :=
            eq_add_small_iff_and7 (i := 3) (by omega) hdiv
          have heq2 : a' = a + 2#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + 2 :=
            eq_add_small_iff_and7 (i := 2) (by omega) hdiv
          have heq1 : a' = a + 1#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) + 1 :=
            eq_add_small_iff_and7 (i := 1) (by omega) hdiv
          have heq0 : a' = a + 0#64 ↔ (a'.toNat &&& 7) = (a.toNat &&& 7) := by
            simpa using eq_add_small_iff_and7 (i := 0) (by omega) hdiv
          by_cases h3 : (a'.toNat &&& 7) = (a.toNat &&& 7) + 3
          · simp only [h3, ↓reduceIte]
            simp only [heq3.mpr h3, ↓reduceIte]
          · have hna3 : a' ≠ a + 3#64 := fun h => h3 (heq3.mp h)
            simp only [h3, hna3, ↓reduceIte]
            by_cases h2 : (a'.toNat &&& 7) = (a.toNat &&& 7) + 2
            · simp only [h2, ↓reduceIte]
              simp only [heq2.mpr h2, ↓reduceIte]
            · have hna2 : a' ≠ a + 2#64 := fun h => h2 (heq2.mp h)
              simp only [h2, hna2, ↓reduceIte]
              by_cases h1 : (a'.toNat &&& 7) = (a.toNat &&& 7) + 1
              · simp only [h1, ↓reduceIte]
                simp only [heq1.mpr h1, ↓reduceIte]
              · have hna1 : a' ≠ a + 1#64 := fun h => h1 (heq1.mp h)
                simp only [h1, hna1, ↓reduceIte]
                by_cases h0 : (a'.toNat &&& 7) = (a.toNat &&& 7)
                · simp only [h0, ↓reduceIte]
                  simp only [heq0.mpr h0, ↓reduceIte]
                · have hna0 : a' ≠ a + 0#64 := fun h => h0 (heq0.mp h)
                  simp only [h0, hna0, ↓reduceIte, get?_oldLeaf_eq mt.top hdiv]
        · rw [DirtyMap.get?_setLeaf8, ite_eq_right (fun h => absurd h hdiv)]
          have hne3 : a' ≠ a + 3#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 3) (by omega)).1)
          have hne2 : a' ≠ a + 2#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 2) (by omega)).1)
          have hne1 : a' ≠ a + 1#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 1) (by omega)).1)
          have hne0 : a' ≠ a + 0#64 := fun h => hdiv (by rw [h]; exact (div8_add_small (i := 0) (by omega)).1)
          simp only [hne3, hne2, hne1, hne0, ↓reduceIte]
    · exact get_set4Slow mt a a' bs

theorem get_set4_at (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) {i : Nat} (hi : i < 4) :
    (mt.set4 a bs).get (a + BitVec.ofNat 64 i) = bs.get i := by
  rw [get_set4]
  match i, hi with
  | 0, _ =>
    have h1 : a + 0#64 ≠ a + 3#64 := fun h => absurd (bv64_add_ofNat_inj (by omega) (by omega) h) (by omega)
    have h2 : a + 0#64 ≠ a + 2#64 := fun h => absurd (bv64_add_ofNat_inj (by omega) (by omega) h) (by omega)
    have h3 : a + 0#64 ≠ a + 1#64 := fun h => absurd (bv64_add_ofNat_inj (by omega) (by omega) h) (by omega)
    simp [ByteTag8.get]
  | 1, _ =>
    have h1 : a + 1#64 ≠ a + 3#64 := fun h => absurd (bv64_add_ofNat_inj (by omega) (by omega) h) (by omega)
    have h2 : a + 1#64 ≠ a + 2#64 := fun h => absurd (bv64_add_ofNat_inj (by omega) (by omega) h) (by omega)
    simp [h1, h2, ByteTag8.get]
  | 2, _ =>
    have h1 : a + 2#64 ≠ a + 3#64 := fun h => absurd (bv64_add_ofNat_inj (by omega) (by omega) h) (by omega)
    simp [h1, ByteTag8.get]
  | 3, _ => simp [ByteTag8.get]

theorem get_set4_out (mt : PartialMemTags) {a a' : BitVec 64} (bs : ByteTag8)
    (hout : ∀ i < 4, a' ≠ a + BitVec.ofNat 64 i) :
    (mt.set4 a bs).get a' = mt.get a' := by
  have h0 : a' ≠ a := by simpa using hout 0 (by omega)
  simp [get_set4, hout 3 (by omega), hout 2 (by omega), hout 1 (by omega), h0]

private theorem get_set8Slow (mt : PartialMemTags) (a a' : BitVec 64) (bs : ByteTag8) :
    (mt.set8Slow a bs).get a' =
      if a' = a + 7#64 then bs.b7
      else if a' = a + 6#64 then bs.b6
      else if a' = a + 5#64 then bs.b5
      else if a' = a + 4#64 then bs.b4
      else if a' = a + 3#64 then bs.b3
      else if a' = a + 2#64 then bs.b2
      else if a' = a + 1#64 then bs.b1
      else if a' = a + 0#64 then bs.b0
      else mt.get a' := by
  simp only [set8Slow, get_set]

private theorem set8_ite_at (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8)
    {k : Nat} (hk : k < 8) :
    (if a + BitVec.ofNat 64 k = a + 7#64 then bs.b7
     else if a + BitVec.ofNat 64 k = a + 6#64 then bs.b6
     else if a + BitVec.ofNat 64 k = a + 5#64 then bs.b5
     else if a + BitVec.ofNat 64 k = a + 4#64 then bs.b4
     else if a + BitVec.ofNat 64 k = a + 3#64 then bs.b3
     else if a + BitVec.ofNat 64 k = a + 2#64 then bs.b2
     else if a + BitVec.ofNat 64 k = a + 1#64 then bs.b1
     else if a + BitVec.ofNat 64 k = a + 0#64 then bs.b0
     else mt.get (a + BitVec.ofNat 64 k)) = bs.get k := by
  have hne : ∀ {p q : Nat}, p < 8 → q < 8 → p ≠ q →
      a + BitVec.ofNat 64 p ≠ a + BitVec.ofNat 64 q :=
    fun hp hq hpq h => hpq (bv64_add_ofNat_inj (by omega) (by omega) h)
  match k, hk with
  | 0, _ => simp [ByteTag8.get]
  | 1, _ =>
    simp [hne (by omega) (by omega) (show 1 ≠ 7 by omega),
      hne (by omega) (by omega) (show 1 ≠ 6 by omega),
      hne (by omega) (by omega) (show 1 ≠ 5 by omega),
      hne (by omega) (by omega) (show 1 ≠ 4 by omega),
      hne (by omega) (by omega) (show 1 ≠ 3 by omega),
      hne (by omega) (by omega) (show 1 ≠ 2 by omega), ByteTag8.get]
  | 2, _ =>
    simp [hne (by omega) (by omega) (show 2 ≠ 7 by omega),
      hne (by omega) (by omega) (show 2 ≠ 6 by omega),
      hne (by omega) (by omega) (show 2 ≠ 5 by omega),
      hne (by omega) (by omega) (show 2 ≠ 4 by omega),
      hne (by omega) (by omega) (show 2 ≠ 3 by omega), ByteTag8.get]
  | 3, _ =>
    simp [hne (by omega) (by omega) (show 3 ≠ 7 by omega),
      hne (by omega) (by omega) (show 3 ≠ 6 by omega),
      hne (by omega) (by omega) (show 3 ≠ 5 by omega),
      hne (by omega) (by omega) (show 3 ≠ 4 by omega), ByteTag8.get]
  | 4, _ =>
    simp [hne (by omega) (by omega) (show 4 ≠ 7 by omega),
      hne (by omega) (by omega) (show 4 ≠ 6 by omega),
      hne (by omega) (by omega) (show 4 ≠ 5 by omega), ByteTag8.get]
  | 5, _ =>
    simp [hne (by omega) (by omega) (show 5 ≠ 7 by omega),
      hne (by omega) (by omega) (show 5 ≠ 6 by omega), ByteTag8.get]
  | 6, _ =>
    simp [hne (by omega) (by omega) (show 6 ≠ 7 by omega), ByteTag8.get]
  | 7, _ => simp [ByteTag8.get]

private theorem set8_ite_out (mt : PartialMemTags) {a a' : BitVec 64} (bs : ByteTag8)
    (hout : ∀ k < 8, a' ≠ a + BitVec.ofNat 64 k) :
    (if a' = a + 7#64 then bs.b7
     else if a' = a + 6#64 then bs.b6
     else if a' = a + 5#64 then bs.b5
     else if a' = a + 4#64 then bs.b4
     else if a' = a + 3#64 then bs.b3
     else if a' = a + 2#64 then bs.b2
     else if a' = a + 1#64 then bs.b1
     else if a' = a + 0#64 then bs.b0
     else mt.get a') = mt.get a' := by
  have h0 : a' ≠ a := by simpa using hout 0 (by omega)
  simp [hout 7 (by omega), hout 6 (by omega), hout 5 (by omega), hout 4 (by omega),
    hout 3 (by omega), hout 2 (by omega), hout 1 (by omega), h0]

theorem get_set8 (mt : PartialMemTags) (a a' : BitVec 64) (bs : ByteTag8) :
    (mt.set8 a bs).get a' =
      if a' = a + 7#64 then bs.b7
      else if a' = a + 6#64 then bs.b6
      else if a' = a + 5#64 then bs.b5
      else if a' = a + 4#64 then bs.b4
      else if a' = a + 3#64 then bs.b3
      else if a' = a + 2#64 then bs.b2
      else if a' = a + 1#64 then bs.b1
      else if a' = a + 0#64 then bs.b0
      else mt.get a' := by
  unfold set8
  split
  · next hfast =>
    simp only [Bool.and_eq_true, ByteTag8.isAllConc_iff] at hfast
    obtain ⟨hemp, rfl⟩ := hfast
    rw [get_of_isEmpty hemp a']
    simp only [ByteTag8.conc]
    repeat (split; rfl)
    rfl
  · split
    · next halign_beq =>
      have halign : (a.toNat &&& 7) = 0 := beq_iff_eq.mp halign_beq
      have hwrap := noWrap_of_and7_add_le (a := a) (n := 8) (by omega)
      by_cases hdiv : a'.toNat >>> 3 = a.toNat >>> 3
      · obtain ⟨k, hk, rfl, hmod⟩ := (div8_eq_iff_add_lt8 halign).mp hdiv
        rw [set8_ite_at mt a bs hk]
        split
        · next hlok =>
          by_cases hall : bs.isAllConc = true
          · have hbs := (ByteTag8.isAllConc_iff bs).mp hall
            subst hbs
            simp only [hall, ↓reduceIte, ByteTag8.get_conc]
            cases hleaf : mt.top.getLeaf8? a with
            | none =>
              unfold get
              rw [DirtyMap.getLeaf8?_add_none mt.top hleaf (by omega),
                layersAllConcRange_sound hwrap hlok hk]
            | some _ =>
              unfold get
              simp only [DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte, Oct1.get_none]
              exact layersAllConcRange_sound hwrap hlok hk
          · simp only [hall, Bool.false_eq_true, ↓reduceIte]
            unfold get
            simp only [DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte, hmod,
              oct1_get_byteTag8ToLeaf8 bs hk,
              layersAllConcRange_sound hwrap hlok hk]
            cases bs.get k <;> rfl
        · unfold get
          simp only [DirtyMap.get?_setLeaf8, hdiv, ↓reduceIte, hmod,
            oct1_get_byteTag8ToSomeLeaf8 bs hk]
      · have hout : ∀ k < 8, a' ≠ a + BitVec.ofNat 64 k := by
          intro k hk heq
          apply hdiv
          rw [div8_eq_iff_add_lt8 halign]
          refine ⟨k, hk, heq, ?_⟩
          have hmod_a : a.toNat % 8 = 0 := by
            have h := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
            change a.toNat &&& 7 = a.toNat % 8 at h
            omega
          have ha := a.isLt
          rw [heq, Nat.and_two_pow_sub_one_eq_mod _ 3, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [set8_ite_out mt bs hout]
        split
        · by_cases hall : bs.isAllConc = true
          · simp only [hall, ↓reduceIte]
            cases mt.top.getLeaf8? a with
            | none => rfl
            | some _ =>
              unfold get
              rw [DirtyMap.get?_setLeaf8, ite_eq_right (fun h => absurd h hdiv)]
          · simp only [hall, Bool.false_eq_true, ↓reduceIte]
            unfold get
            rw [DirtyMap.get?_setLeaf8, ite_eq_right (fun h => absurd h hdiv)]
        · unfold get
          rw [DirtyMap.get?_setLeaf8, ite_eq_right (fun h => absurd h hdiv)]
    · exact get_set8Slow mt a a' bs

theorem get_set8_at (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) {i : Nat} (hi : i < 8) :
    (mt.set8 a bs).get (a + BitVec.ofNat 64 i) = bs.get i := by
  rw [get_set8]
  exact set8_ite_at mt a bs hi

theorem get_set8_out (mt : PartialMemTags) {a a' : BitVec 64} (bs : ByteTag8)
    (hout : ∀ i < 8, a' ≠ a + BitVec.ofNat 64 i) :
    (mt.set8 a bs).get a' = mt.get a' := by
  rw [get_set8]
  exact set8_ite_out mt bs hout

theorem get_set16_at (mt : PartialMemTags) (a : BitVec 64) (vt : VRegTag) {i : Nat} (hi : i < 16) :
    (mt.set16 a vt).get (a + BitVec.ofNat 64 i) = vt.getByte i := by
  unfold set16
  split
  · next hfast =>
    simp only [Bool.and_eq_true] at hfast
    obtain ⟨hemp, hvc⟩ := hfast
    have hv : vt = .conc := by cases vt <;> simp [VRegTag.isConc] at hvc <;> rfl
    subst hv
    rw [get_of_isEmpty hemp]
    unfold VRegTag.getByte
    split <;> exact (ByteTag8.get_conc _).symm
  · unfold VRegTag.getByte
    by_cases hi8 : i < 8
    · simp only [hi8, ↓reduceIte]
      rw [get_set8_out _ _ (fun k hk => by
        rw [bv64_add8_add a hk]
        intro h
        have := bv64_add_ofNat_inj (by omega) (by omega) h
        omega)]
      exact get_set8_at mt a vt.lo8 hi8
    · simp only [hi8, ↓reduceIte]
      have hshift : a + BitVec.ofNat 64 i = (a + 8#64) + BitVec.ofNat 64 (i - 8) := by
        rw [bv64_add8_add a (by omega)]
        have hadd : 8 + (i - 8) = i := by omega
        rw [hadd]
      rw [hshift]
      exact get_set8_at (mt.set8 a vt.lo8) (a + 8#64) vt.hi8 (by omega)

theorem get_set16_out (mt : PartialMemTags) {a a' : BitVec 64} (vt : VRegTag)
    (hout : ∀ i < 16, a' ≠ a + BitVec.ofNat 64 i) :
    (mt.set16 a vt).get a' = mt.get a' := by
  unfold set16
  split
  · rfl
  · rw [get_set8_out _ _ (fun k hk => by
      rw [bv64_add8_add a hk]
      exact hout (8 + k) (by omega))]
    exact get_set8_out mt vt.lo8 (fun k hk => hout k (by omega))

/-! ### Pure Tag Round-Trip Theorems (`get*` after `set*`) -/

theorem get2_set2 (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) :
    (mt.set2 a bs).get2 a = bs.zeroExtend 2 := by
  apply ByteTag8.ext_get
  intro j hj
  rw [get_get2 _ _ hj]
  match j, hj with
  | 0, _ => exact get_set2_at mt a bs (by omega)
  | 1, _ => exact get_set2_at mt a bs (by omega)
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get4_set4 (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) :
    (mt.set4 a bs).get4 a = bs.trunc32 := by
  apply ByteTag8.ext_get
  intro j hj
  rw [get_get4 _ _ hj]
  match j, hj with
  | 0, _ => exact get_set4_at mt a bs (by omega)
  | 1, _ => exact get_set4_at mt a bs (by omega)
  | 2, _ => exact get_set4_at mt a bs (by omega)
  | 3, _ => exact get_set4_at mt a bs (by omega)
  | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem get8_set8 (mt : PartialMemTags) (a : BitVec 64) (bs : ByteTag8) :
    (mt.set8 a bs).get8 a = bs := by
  apply ByteTag8.ext_get
  intro j hj
  rw [get_get8 _ _ hj, get_set8_at mt a bs hj]

theorem getReg8_set8_relPtr (mt : PartialMemTags) (a : BitVec 64) (id : Nat) (off : BitVec 64) :
    (mt.set8 a (ByteTag8.ofRelPtr id off)).getReg8 a = .relPtr id off := by
  unfold getReg8
  split
  · next hemp =>
    have h0 := get_set8_at mt a (ByteTag8.ofRelPtr id off) (i := 0) (by omega)
    rw [get_of_isEmpty hemp] at h0
    simp [ByteTag8.ofRelPtr, ByteTag8.get] at h0
  · rw [get8_set8]
    unfold RegTag.ofByteTag8
    have h1 : (ByteTag8.ofRelPtr id off).isAllConc = false := by
      simp [ByteTag8.ofRelPtr, ByteTag8.isAllConc, ByteTag.isConc]
    have h2 : (ByteTag8.ofRelPtr id off).isAllUnknown = false := by
      simp [ByteTag8.ofRelPtr, ByteTag8.isAllUnknown, ByteTag.isUnknown]
    have h3 : (ByteTag8.ofRelPtr id off).asRelPtr? = some (id, off) :=
      (ByteTag8.asRelPtr?_iff _ id off).mpr rfl
    simp [h1, h2, h3, RegTag.ofByteTag8Aux]

theorem get16_set16 (mt : PartialMemTags) (a : BitVec 64) (vt : VRegTag) :
    (mt.set16 a vt).get16 a = VRegTag.ofByteTag8s vt.lo8 vt.hi8 := by
  have hlo : (mt.set16 a vt).get8 a = vt.lo8 := by
    have h : ∀ j < 8, ((mt.set16 a vt).get8 a).get j = vt.lo8.get j := fun j hj => by
      rw [get_get8 _ _ hj, get_set16_at mt a vt (by omega)]
      simp [VRegTag.getByte, hj]
    rcases h8 : (mt.set16 a vt).get8 a with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    rcases hlo' : vt.lo8 with ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
    rw [h8, hlo'] at h
    congr 1
    · exact h 0 (by omega)
    · exact h 1 (by omega)
    · exact h 2 (by omega)
    · exact h 3 (by omega)
    · exact h 4 (by omega)
    · exact h 5 (by omega)
    · exact h 6 (by omega)
    · exact h 7 (by omega)
  have hhi : (mt.set16 a vt).get8 (a + 8#64) = vt.hi8 := by
    have h : ∀ j < 8, ((mt.set16 a vt).get8 (a + 8#64)).get j = vt.hi8.get j := fun j hj => by
      rw [get_get8 _ _ hj, bv64_add8_add a hj, get_set16_at mt a vt (by omega)]
      have hnot8 : ¬ (8 + j < 8) := by omega
      have hsub : 8 + j - 8 = j := by omega
      simp [VRegTag.getByte, hnot8, hsub]
    rcases h8 : (mt.set16 a vt).get8 (a + 8#64) with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    rcases hhi' : vt.hi8 with ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
    rw [h8, hhi'] at h
    congr 1
    · exact h 0 (by omega)
    · exact h 1 (by omega)
    · exact h 2 (by omega)
    · exact h 3 (by omega)
    · exact h 4 (by omega)
    · exact h 5 (by omega)
    · exact h 6 (by omega)
    · exact h 7 (by omega)
  unfold get16
  split
  · next hemp =>
    have hlc : vt.lo8 = ByteTag8.conc := by
      rw [← hlo]; unfold get8; simp [hemp]
    have hhc : vt.hi8 = ByteTag8.conc := by
      rw [← hhi]; unfold get8; simp [hemp]
    rw [hlc, hhc]
    rfl
  · rw [hlo, hhi]

/-! ### `idsLt` Preservation for `PartialMemTags` -/

theorem idsLt_empty (n : Nat) : empty.idsLt n :=
  fun _ => trivial

theorem idsLt_mono {n1 n2 : Nat} {mt : PartialMemTags} (hle : n1 ≤ n2) (h : mt.idsLt n1) :
    mt.idsLt n2 :=
  fun a => ByteTag.idsLt_mono hle (h a)

theorem idsLt_set {n : Nat} {mt : PartialMemTags} {a : BitVec 64} {t : ByteTag}
    (hmt : mt.idsLt n) (ht : t.idsLt n) :
    (mt.set a t).idsLt n := by
  intro a'
  rw [get_set]
  split
  · exact ht
  · exact hmt a'

theorem idsLt_markUninitRange {n : Nat} {mt : PartialMemTags} (base : BitVec 64) (len : Nat)
    (hmt : mt.idsLt n) :
    (mt.markUninitRange base len).idsLt n := by
  intro a
  rw [get_markUninitRange]
  split
  · trivial
  · exact hmt a

theorem idsLt_clearRange {n : Nat} {mt : PartialMemTags} (base : BitVec 64) (len : Nat)
    (hmt : mt.idsLt n) :
    (mt.clearRange base len).idsLt n := by
  intro a
  rw [get_clearRange]
  split
  · trivial
  · exact hmt a

theorem idsLt_set2 {n : Nat} {mt : PartialMemTags} {a : BitVec 64} {bs : ByteTag8}
    (hmt : mt.idsLt n) (hbs : bs.idsLt n) :
    (mt.set2 a bs).idsLt n := by
  intro a'
  rw [get_set2]
  split
  · exact hbs 1 (by omega)
  · split
    · exact hbs 0 (by omega)
    · exact hmt a'

theorem idsLt_set4 {n : Nat} {mt : PartialMemTags} {a : BitVec 64} {bs : ByteTag8}
    (hmt : mt.idsLt n) (hbs : bs.idsLt n) :
    (mt.set4 a bs).idsLt n := by
  intro a'
  rw [get_set4]
  split
  · exact hbs 3 (by omega)
  · split
    · exact hbs 2 (by omega)
    · split
      · exact hbs 1 (by omega)
      · split
        · exact hbs 0 (by omega)
        · exact hmt a'

theorem idsLt_set8 {n : Nat} {mt : PartialMemTags} {a : BitVec 64} {bs : ByteTag8}
    (hmt : mt.idsLt n) (hbs : bs.idsLt n) :
    (mt.set8 a bs).idsLt n := by
  intro a'
  rw [get_set8]
  split; · exact hbs 7 (by omega)
  split; · exact hbs 6 (by omega)
  split; · exact hbs 5 (by omega)
  split; · exact hbs 4 (by omega)
  split; · exact hbs 3 (by omega)
  split; · exact hbs 2 (by omega)
  split; · exact hbs 1 (by omega)
  split; · exact hbs 0 (by omega)
  exact hmt a'

theorem idsLt_set16 {n : Nat} {mt : PartialMemTags} {a : BitVec 64} {vt : VRegTag}
    (hmt : mt.idsLt n) (hvt : vt.idsLt n) :
    (mt.set16 a vt).idsLt n := by
  unfold set16
  split
  · exact hmt
  · exact idsLt_set8 (idsLt_set8 hmt hvt.1) hvt.2

/-! ### 1/2/4/8/16-Byte Memory Read & Write Soundness against `AsmCore.Mem` -/

private theorem mem_read8_write8 {V : Type} [VmMeta V] (m : Mem V) (addr a : BitVec 64)
    (v : BitVec 8) :
    (m.write8 addr v).read8 a = if a = addr then v else m.read8 a := by
  by_cases h : a = addr
  · subst h; simp [Mem.write8, Mem.read8]
  · simp [Mem.write8, Mem.read8, h]

private theorem extractLsb'_zeroExtend_bv8 (b0 : BitVec 8) {j : Nat} (hj : j < 8) :
    (b0.zeroExtend 64).extractLsb' (8 * j) 8 = if j = 0 then b0 else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hj0 : j = 0
  · subst hj0
    change (BitVec.extractLsb' (8 * 0) 8 (BitVec.setWidth 64 b0)).getLsbD i =
      (if (0 : Nat) = 0 then b0 else 0#8).getLsbD i
    simp [hi, show i < 64 by omega]
  · change (BitVec.extractLsb' (8 * j) 8 (BitVec.setWidth 64 b0)).getLsbD i =
      (if j = 0 then b0 else 0#8).getLsbD i
    simp only [hj0, ↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge b0 _ (by omega)]
    simp

private theorem extractLsb'_zeroExtend_bv16 (b0 b1 : BitVec 8) {j : Nat} (hj : j < 8) :
    ((b1 ++ b0).zeroExtend 64).extractLsb' (8 * j) 8 =
      match j with | 0 => b0 | 1 => b1 | _ => 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.extractLsb' (8 * j) 8 (BitVec.setWidth 64 (b1 ++ b0))).getLsbD i = _
  match j, hj with
  | 0, _ =>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      Nat.mul_zero, Nat.zero_add]
    rw [BitVec.getLsbD_append]
    simp [hi, show i < 64 by omega]
  | 1, _ =>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      show 8 * 1 + i < 64 by omega, Nat.mul_one]
    rw [BitVec.getLsbD_append]
    simp [show ¬ (8 + i < 8) by omega]
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge (b1 ++ b0) _ (by omega)]
    simp

private theorem extractLsb'_zeroExtend_bv32 (b0 b1 b2 b3 : BitVec 8) {j : Nat} (hj : j < 8) :
    ((b3 ++ b2 ++ b1 ++ b0).zeroExtend 64).extractLsb' (8 * j) 8 =
      match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi8
  change (BitVec.extractLsb' (8 * j) 8 (BitVec.setWidth 64 (b3 ++ b2 ++ b1 ++ b0))).getLsbD i = _
  match j, hj with
  | 0, _ =>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi8, decide_true, Bool.true_and,
      Nat.mul_zero, Nat.zero_add]
    rw [BitVec.getLsbD_append]; simp [hi8, show i < 64 by omega]
  | 1, _ =>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi8, decide_true, Bool.true_and,
      show 8 * 1 + i < 64 by omega, Nat.mul_one]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [hi8]
  | 2, _ =>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi8, decide_true, Bool.true_and,
      show 8 * 2 + i < 64 by omega]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 2 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 2 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [show 8 * 2 + i - 8 - 8 = i by omega, hi8]
  | 3, _ =>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi8, decide_true, Bool.true_and,
      show 8 * 3 + i < 64 by omega]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 3 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 3 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 3 + i - 8 - 8 < 8) by omega, ↓reduceIte]
    simp [show 8 * 3 + i - 8 - 8 - 8 = i by omega]
  | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getLsbD_extractLsb', hi8, decide_true, Bool.true_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge (b3 ++ b2 ++ b1 ++ b0) _ (by omega)]
    simp

private theorem extractLsb'_bv64_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) {j : Nat} (hj : j < 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * j) 8 =
      match j with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi8
  simp only [BitVec.getLsbD_extractLsb', hi8, decide_true, Bool.true_and]
  match j, hj with
  | 0, _ =>
    rw [BitVec.getLsbD_append]; simp [hi8]
  | 1, _ =>
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 1 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [hi8]
  | 2, _ =>
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 2 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 2 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [show 8 * 2 + i - 8 - 8 = i by omega, hi8]
  | 3, _ =>
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 3 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 3 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 3 + i - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [show 8 * 3 + i - 8 - 8 - 8 = i by omega, hi8]
  | 4, _ =>
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 4 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 4 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 4 + i - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 4 + i - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [show 8 * 4 + i - 8 - 8 - 8 - 8 = i by omega, hi8]
  | 5, _ =>
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 5 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 5 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 5 + i - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 5 + i - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 5 + i - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [show 8 * 5 + i - 8 - 8 - 8 - 8 - 8 = i by omega, hi8]
  | 6, _ =>
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 6 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 6 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 6 + i - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 6 + i - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 6 + i - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 6 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [show 8 * 6 + i - 8 - 8 - 8 - 8 - 8 - 8 = i by omega, hi8]
  | 7, _ =>
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 7 + i < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 7 + i - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 7 + i - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 7 + i - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 7 + i - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 7 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (8 * 7 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
    simp [show 8 * 7 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]

private theorem extractLsb'_bv128_append_lo (lo hi : BitVec 64) :
    (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo :=
  BitVec.extractLsb'_append_eq_right

private theorem extractLsb'_bv128_append_hi (lo hi : BitVec 64) :
    (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi :=
  BitVec.extractLsb'_append_eq_left

/-- 1-byte zero-extended load soundness: pointwise byte agreement at `(sa, ra)` implies `get1`
    agrees on `read8.zeroExtend 64`. -/
theorem read1_agrees {V : Type} {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64}
    (h0 : (mt.get sa).agrees ρ (shadowMem.read8 sa) (actualMem.read8 ra)) :
    (mt.get1 sa).agrees ρ ((shadowMem.read8 sa).zeroExtend 64) ((actualMem.read8 ra).zeroExtend 64) := by
  intro j hj
  rw [get_get1 mt sa hj, extractLsb'_zeroExtend_bv8 _ hj, extractLsb'_zeroExtend_bv8 _ hj]
  split
  · exact h0
  · rfl

/-- 2-byte zero-extended load soundness: pointwise byte agreement on `[0, 2)` implies `get2`
    agrees on `read16.zeroExtend 64`. -/
theorem read2_agrees {V : Type} {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64}
    (h : ∀ i < 2, (mt.get (sa + BitVec.ofNat 64 i)).agrees ρ
      (shadowMem.read8 (sa + BitVec.ofNat 64 i))
      (actualMem.read8 (ra + BitVec.ofNat 64 i))) :
    (mt.get2 sa).agrees ρ
      ((shadowMem.read16 sa).zeroExtend 64) ((actualMem.read16 ra).zeroExtend 64) := by
  intro j hj
  unfold Mem.read16
  rw [get_get2 mt sa hj, extractLsb'_zeroExtend_bv16 _ _ hj, extractLsb'_zeroExtend_bv16 _ _ hj]
  match j, hj with
  | 0, _ => exact h 0 (by omega)
  | 1, _ => exact h 1 (by omega)
  | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- 4-byte zero-extended load soundness: pointwise byte agreement on `[0, 4)` implies `get4`
    agrees on `read32.zeroExtend 64`. -/
theorem read4_agrees {V : Type} {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64}
    (h : ∀ i < 4, (mt.get (sa + BitVec.ofNat 64 i)).agrees ρ
      (shadowMem.read8 (sa + BitVec.ofNat 64 i))
      (actualMem.read8 (ra + BitVec.ofNat 64 i))) :
    (mt.get4 sa).agrees ρ
      ((shadowMem.read32 sa).zeroExtend 64) ((actualMem.read32 ra).zeroExtend 64) := by
  intro j hj
  unfold Mem.read32
  rw [get_get4 mt sa hj, extractLsb'_zeroExtend_bv32 _ _ _ _ hj,
    extractLsb'_zeroExtend_bv32 _ _ _ _ hj]
  match j, hj with
  | 0, _ => exact h 0 (by omega)
  | 1, _ => exact h 1 (by omega)
  | 2, _ => exact h 2 (by omega)
  | 3, _ => exact h 3 (by omega)
  | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- 8-byte load soundness: pointwise byte agreement on `[0, 8)` implies `get8` agrees on `read64`. -/
theorem read8_agrees {V : Type} {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64}
    (h : ∀ i < 8, (mt.get (sa + BitVec.ofNat 64 i)).agrees ρ
      (shadowMem.read8 (sa + BitVec.ofNat 64 i))
      (actualMem.read8 (ra + BitVec.ofNat 64 i))) :
    (mt.get8 sa).agrees ρ (shadowMem.read64 sa) (actualMem.read64 ra) := by
  intro j hj
  unfold Mem.read64
  rw [get_get8 mt sa hj, extractLsb'_bv64_bytes _ _ _ _ _ _ _ _ hj,
    extractLsb'_bv64_bytes _ _ _ _ _ _ _ _ hj]
  match j, hj with
  | 0, _ => exact h 0 (by omega)
  | 1, _ => exact h 1 (by omega)
  | 2, _ => exact h 2 (by omega)
  | 3, _ => exact h 3 (by omega)
  | 4, _ => exact h 4 (by omega)
  | 5, _ => exact h 5 (by omega)
  | 6, _ => exact h 6 (by omega)
  | 7, _ => exact h 7 (by omega)

/-- Canonical `RegTag` 8-byte load soundness (`getReg8` against `read64`). -/
theorem readReg8_agrees {V : Type} {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64}
    (h : ∀ i < 8, (mt.get (sa + BitVec.ofNat 64 i)).agrees ρ
      (shadowMem.read8 (sa + BitVec.ofNat 64 i))
      (actualMem.read8 (ra + BitVec.ofNat 64 i))) :
    (mt.getReg8 sa).agrees ρ (shadowMem.read64 sa) (actualMem.read64 ra) := by
  have h8 := read8_agrees h
  unfold getReg8
  split
  · next hemp =>
    have hconc : mt.get8 sa = ByteTag8.conc := by unfold get8; simp [hemp]
    rw [hconc, ByteTag8.agrees_conc_iff] at h8
    exact h8
  · exact (RegTag.agrees_ofByteTag8_iff ρ _ _ _).mpr h8

/-- 16-byte SIMD load soundness: pointwise byte agreement on `[0, 16)` implies `get16` agrees on
    `read128`. -/
theorem read16_agrees {V : Type} {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64}
    (h : ∀ i < 16, (mt.get (sa + BitVec.ofNat 64 i)).agrees ρ
      (shadowMem.read8 (sa + BitVec.ofNat 64 i))
      (actualMem.read8 (ra + BitVec.ofNat 64 i))) :
    (mt.get16 sa).agrees ρ (shadowMem.read128 sa) (actualMem.read128 ra) := by
  have hlo : (mt.get8 sa).agrees ρ (shadowMem.read64 sa) (actualMem.read64 ra) :=
    read8_agrees fun i hi => h i (by omega)
  have hhi : (mt.get8 (sa + 8#64)).agrees ρ (shadowMem.read64 (sa + 8#64)) (actualMem.read64 (ra + 8#64)) :=
    read8_agrees fun i hi => by
      rw [bv64_add8_add sa hi, bv64_add8_add ra hi]
      exact h (8 + i) (by omega)
  unfold Mem.read128
  unfold get16
  split
  · next hemp =>
    have h1 : mt.get8 sa = ByteTag8.conc := by unfold get8; simp [hemp]
    have h2 : mt.get8 (sa + 8#64) = ByteTag8.conc := by unfold get8; simp [hemp]
    rw [h1, ByteTag8.agrees_conc_iff] at hlo
    rw [h2, ByteTag8.agrees_conc_iff] at hhi
    simp [VRegTag.agrees, hlo, hhi]
  · rw [VRegTag.agrees_ofByteTag8s_iff, extractLsb'_bv128_append_lo, extractLsb'_bv128_append_lo,
      extractLsb'_bv128_append_hi, extractLsb'_bv128_append_hi]
    exact ⟨hlo, hhi⟩

/-- 1-byte store soundness at the written address `(sa, ra)`. -/
theorem write1_agrees_at {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64} {sv av : BitVec 8} {t : ByteTag}
    (ht : t.agrees ρ sv av) :
    ((mt.set sa t).get sa).agrees ρ
      ((shadowMem.write8 sa sv).read8 sa) ((actualMem.write8 ra av).read8 ra) := by
  simp only [get_set_eq, mem_read8_write8, ↓reduceIte]
  exact ht

/-- 1-byte store preservation outside the written address. -/
theorem write1_agrees_out {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra sa' ra' : BitVec 64} {sv av : BitVec 8} {t : ByteTag}
    (hsa : sa' ≠ sa) (hra : ra' ≠ ra)
    (hold : (mt.get sa').agrees ρ (shadowMem.read8 sa') (actualMem.read8 ra')) :
    ((mt.set sa t).get sa').agrees ρ
      ((shadowMem.write8 sa sv).read8 sa') ((actualMem.write8 ra av).read8 ra') := by
  simp only [get_set_ne mt hsa, mem_read8_write8, hsa, hra, ↓reduceIte]
  exact hold

private theorem mem_read8_write16_at {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64)
    (v : BitVec 16) {i : Nat} (hi : i < 2) :
    (m.write16 addr v).read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write16
  match i, hi with
  | 0, _ =>
    have hne : addr + 0#64 ≠ addr + 1#64 := fun h => absurd (bv64_add_ofNat_inj (by omega) (by omega) h) (by omega)
    simp [mem_read8_write8]
  | 1, _ => simp [mem_read8_write8]

private theorem mem_read8_write16_out {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64}
    (v : BitVec 16) (hout : ∀ i < 2, a ≠ addr + BitVec.ofNat 64 i) :
    (m.write16 addr v).read8 a = m.read8 a := by
  unfold Mem.write16
  have h0 : a ≠ addr := by simpa using hout 0 (by omega)
  simp [mem_read8_write8, hout 1 (by omega), h0]

private theorem mem_read8_write32_at {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64)
    (v : BitVec 32) {i : Nat} (hi : i < 4) :
    (m.write32 addr v).read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write32
  have hne : ∀ {p q : Nat}, p < 4 → q < 4 → p ≠ q → addr + BitVec.ofNat 64 p ≠ addr + BitVec.ofNat 64 q :=
    fun hp hq hpq h => hpq (bv64_add_ofNat_inj (by omega) (by omega) h)
  match i, hi with
  | 0, _ =>
    simp [mem_read8_write8, 
      
      ]
  | 1, _ =>
    simp [mem_read8_write8, hne (by omega) (by omega) (show 1 ≠ 3 by omega),
      hne (by omega) (by omega) (show 1 ≠ 2 by omega)]
  | 2, _ =>
    simp [mem_read8_write8, hne (by omega) (by omega) (show 2 ≠ 3 by omega)]
  | 3, _ => simp [mem_read8_write8]

private theorem mem_read8_write32_out {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64}
    (v : BitVec 32) (hout : ∀ i < 4, a ≠ addr + BitVec.ofNat 64 i) :
    (m.write32 addr v).read8 a = m.read8 a := by
  unfold Mem.write32
  have h0 : a ≠ addr := by simpa using hout 0 (by omega)
  simp [mem_read8_write8, hout 3 (by omega), hout 2 (by omega), hout 1 (by omega), h0]

private theorem mem_read8_write64_at {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64)
    (v : BitVec 64) {i : Nat} (hi : i < 8) :
    (m.write64 addr v).read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  have hne : ∀ {p q : Nat}, p < 8 → q < 8 → p ≠ q → addr + BitVec.ofNat 64 p ≠ addr + BitVec.ofNat 64 q :=
    fun hp hq hpq h => hpq (bv64_add_ofNat_inj (by omega) (by omega) h)
  match i, hi with
  | 0, _ =>
    simp [mem_read8_write8,
      
      
      
      
      
      
      ]
  | 1, _ =>
    simp [mem_read8_write8,
      hne (by omega) (by omega) (show 1 ≠ 7 by omega),
      hne (by omega) (by omega) (show 1 ≠ 6 by omega),
      hne (by omega) (by omega) (show 1 ≠ 5 by omega),
      hne (by omega) (by omega) (show 1 ≠ 4 by omega),
      hne (by omega) (by omega) (show 1 ≠ 3 by omega),
      hne (by omega) (by omega) (show 1 ≠ 2 by omega)]
  | 2, _ =>
    simp [mem_read8_write8,
      hne (by omega) (by omega) (show 2 ≠ 7 by omega),
      hne (by omega) (by omega) (show 2 ≠ 6 by omega),
      hne (by omega) (by omega) (show 2 ≠ 5 by omega),
      hne (by omega) (by omega) (show 2 ≠ 4 by omega),
      hne (by omega) (by omega) (show 2 ≠ 3 by omega)]
  | 3, _ =>
    simp [mem_read8_write8,
      hne (by omega) (by omega) (show 3 ≠ 7 by omega),
      hne (by omega) (by omega) (show 3 ≠ 6 by omega),
      hne (by omega) (by omega) (show 3 ≠ 5 by omega),
      hne (by omega) (by omega) (show 3 ≠ 4 by omega)]
  | 4, _ =>
    simp [mem_read8_write8,
      hne (by omega) (by omega) (show 4 ≠ 7 by omega),
      hne (by omega) (by omega) (show 4 ≠ 6 by omega),
      hne (by omega) (by omega) (show 4 ≠ 5 by omega)]
  | 5, _ =>
    simp [mem_read8_write8,
      hne (by omega) (by omega) (show 5 ≠ 7 by omega),
      hne (by omega) (by omega) (show 5 ≠ 6 by omega)]
  | 6, _ =>
    simp [mem_read8_write8, hne (by omega) (by omega) (show 6 ≠ 7 by omega)]
  | 7, _ => simp [mem_read8_write8]

private theorem mem_read8_write64_out {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64}
    (v : BitVec 64) (hout : ∀ i < 8, a ≠ addr + BitVec.ofNat 64 i) :
    (m.write64 addr v).read8 a = m.read8 a := by
  unfold Mem.write64
  have h0 : a ≠ addr := by simpa using hout 0 (by omega)
  simp [mem_read8_write8, hout 7 (by omega), hout 6 (by omega), hout 5 (by omega),
    hout 4 (by omega), hout 3 (by omega), hout 2 (by omega), hout 1 (by omega), h0]

private theorem extractLsb'_truncate_small {w : Nat} (x : BitVec 64) {i : Nat} (hi : 8 * i + 8 ≤ w) :
    (x.truncate w).extractLsb' (8 * i) 8 = x.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (BitVec.extractLsb' (8 * i) 8 (BitVec.setWidth w x)).getLsbD k =
    (BitVec.extractLsb' (8 * i) 8 x).getLsbD k
  simp [hk, show 8 * i + k < w by omega]

/-- 2-byte store soundness inside `[0, 2)`. -/
theorem write2_agrees_at {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64} {sv av : BitVec 64} {bs : ByteTag8}
    (hbs : bs.agrees ρ sv av) {i : Nat} (hi : i < 2) :
    ((mt.set2 sa bs).get (sa + BitVec.ofNat 64 i)).agrees ρ
      ((shadowMem.write16 sa (sv.truncate 16)).read8 (sa + BitVec.ofNat 64 i))
      ((actualMem.write16 ra (av.truncate 16)).read8 (ra + BitVec.ofNat 64 i)) := by
  rw [get_set2_at mt sa bs hi, mem_read8_write16_at _ _ _ hi, mem_read8_write16_at _ _ _ hi,
    extractLsb'_truncate_small sv (by omega), extractLsb'_truncate_small av (by omega)]
  exact hbs i (by omega)

/-- 2-byte store preservation outside `[0, 2)`. -/
theorem write2_agrees_out {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra sa' ra' : BitVec 64} {sv av : BitVec 16} {bs : ByteTag8}
    (hsa : ∀ i < 2, sa' ≠ sa + BitVec.ofNat 64 i)
    (hra : ∀ i < 2, ra' ≠ ra + BitVec.ofNat 64 i)
    (hold : (mt.get sa').agrees ρ (shadowMem.read8 sa') (actualMem.read8 ra')) :
    ((mt.set2 sa bs).get sa').agrees ρ
      ((shadowMem.write16 sa sv).read8 sa') ((actualMem.write16 ra av).read8 ra') := by
  rw [get_set2_out mt bs hsa, mem_read8_write16_out _ _ hsa, mem_read8_write16_out _ _ hra]
  exact hold

/-- 4-byte store soundness inside `[0, 4)`. -/
theorem write4_agrees_at {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64} {sv av : BitVec 64} {bs : ByteTag8}
    (hbs : bs.agrees ρ sv av) {i : Nat} (hi : i < 4) :
    ((mt.set4 sa bs).get (sa + BitVec.ofNat 64 i)).agrees ρ
      ((shadowMem.write32 sa (sv.truncate 32)).read8 (sa + BitVec.ofNat 64 i))
      ((actualMem.write32 ra (av.truncate 32)).read8 (ra + BitVec.ofNat 64 i)) := by
  rw [get_set4_at mt sa bs hi, mem_read8_write32_at _ _ _ hi, mem_read8_write32_at _ _ _ hi,
    extractLsb'_truncate_small sv (by omega), extractLsb'_truncate_small av (by omega)]
  exact hbs i (by omega)

/-- 4-byte store preservation outside `[0, 4)`. -/
theorem write4_agrees_out {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra sa' ra' : BitVec 64} {sv av : BitVec 32} {bs : ByteTag8}
    (hsa : ∀ i < 4, sa' ≠ sa + BitVec.ofNat 64 i)
    (hra : ∀ i < 4, ra' ≠ ra + BitVec.ofNat 64 i)
    (hold : (mt.get sa').agrees ρ (shadowMem.read8 sa') (actualMem.read8 ra')) :
    ((mt.set4 sa bs).get sa').agrees ρ
      ((shadowMem.write32 sa sv).read8 sa') ((actualMem.write32 ra av).read8 ra') := by
  rw [get_set4_out mt bs hsa, mem_read8_write32_out _ _ hsa, mem_read8_write32_out _ _ hra]
  exact hold

/-- 8-byte store soundness inside `[0, 8)`. -/
theorem write8_agrees_at {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64} {sv av : BitVec 64} {bs : ByteTag8}
    (hbs : bs.agrees ρ sv av) {i : Nat} (hi : i < 8) :
    ((mt.set8 sa bs).get (sa + BitVec.ofNat 64 i)).agrees ρ
      ((shadowMem.write64 sa sv).read8 (sa + BitVec.ofNat 64 i))
      ((actualMem.write64 ra av).read8 (ra + BitVec.ofNat 64 i)) := by
  rw [get_set8_at mt sa bs hi, mem_read8_write64_at _ _ _ hi, mem_read8_write64_at _ _ _ hi]
  exact hbs i hi

/-- 8-byte store preservation outside `[0, 8)`. -/
theorem write8_agrees_out {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra sa' ra' : BitVec 64} {sv av : BitVec 64} {bs : ByteTag8}
    (hsa : ∀ i < 8, sa' ≠ sa + BitVec.ofNat 64 i)
    (hra : ∀ i < 8, ra' ≠ ra + BitVec.ofNat 64 i)
    (hold : (mt.get sa').agrees ρ (shadowMem.read8 sa') (actualMem.read8 ra')) :
    ((mt.set8 sa bs).get sa').agrees ρ
      ((shadowMem.write64 sa sv).read8 sa') ((actualMem.write64 ra av).read8 ra') := by
  rw [get_set8_out mt bs hsa, mem_read8_write64_out _ _ hsa, mem_read8_write64_out _ _ hra]
  exact hold

/-- 16-byte SIMD store soundness inside `[0, 16)`. -/
theorem write16_agrees_at {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra : BitVec 64} {sv av : BitVec 128} {vt : VRegTag}
    (hvt : vt.agrees ρ sv av) {i : Nat} (hi : i < 16) :
    ((mt.set16 sa vt).get (sa + BitVec.ofNat 64 i)).agrees ρ
      ((shadowMem.write128 sa sv).read8 (sa + BitVec.ofNat 64 i))
      ((actualMem.write128 ra av).read8 (ra + BitVec.ofNat 64 i)) := by
  rw [get_set16_at mt sa vt hi]
  have hbytes := (VRegTag.agrees_iff_bytes ρ sv av vt).mp hvt i hi
  unfold Mem.write128
  by_cases hi8 : i < 8
  · have hout_hi : ∀ (addr : BitVec 64) (k : Nat), k < 8 →
        addr + BitVec.ofNat 64 i ≠ (addr + 8#64) + BitVec.ofNat 64 k := by
      intro addr k hk
      rw [bv64_add8_add addr hk]
      intro h; have := bv64_add_ofNat_inj (by omega) (by omega) h; omega
    rw [mem_read8_write64_out _ _ (hout_hi sa), mem_read8_write64_out _ _ (hout_hi ra),
      mem_read8_write64_at _ _ _ hi8, mem_read8_write64_at _ _ _ hi8,
      extractLsb'_bv128_lo sv hi8, extractLsb'_bv128_lo av hi8]
    exact hbytes
  · have hshift : ∀ addr : BitVec 64,
        addr + BitVec.ofNat 64 i = (addr + 8#64) + BitVec.ofNat 64 (i - 8) := by
      intro addr
      rw [bv64_add8_add addr (by omega)]
      have hadd : 8 + (i - 8) = i := by omega
      rw [hadd]
    rw [hshift sa, hshift ra, mem_read8_write64_at _ _ _ (by omega),
      mem_read8_write64_at _ _ _ (by omega),
      extractLsb'_bv128_hi sv (by omega), extractLsb'_bv128_hi av (by omega)]
    have hadd : i - 8 + 8 = i := by omega
    rwa [hadd]

/-- 16-byte SIMD store preservation outside `[0, 16)`. -/
theorem write16_agrees_out {V : Type} [VmMeta V] {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem actualMem : Mem V} {sa ra sa' ra' : BitVec 64} {sv av : BitVec 128} {vt : VRegTag}
    (hsa : ∀ i < 16, sa' ≠ sa + BitVec.ofNat 64 i)
    (hra : ∀ i < 16, ra' ≠ ra + BitVec.ofNat 64 i)
    (hold : (mt.get sa').agrees ρ (shadowMem.read8 sa') (actualMem.read8 ra')) :
    ((mt.set16 sa vt).get sa').agrees ρ
      ((shadowMem.write128 sa sv).read8 sa') ((actualMem.write128 ra av).read8 ra') := by
  rw [get_set16_out mt vt hsa]
  unfold Mem.write128
  rw [mem_read8_write64_out _ _ (fun k hk => by rw [bv64_add8_add sa hk]; exact hsa (8 + k) (by omega)),
    mem_read8_write64_out _ _ (fun k hk => hsa k (by omega)),
    mem_read8_write64_out _ _ (fun k hk => by rw [bv64_add8_add ra hk]; exact hra (8 + k) (by omega)),
    mem_read8_write64_out _ _ (fun k hk => hra k (by omega))]
  exact hold

/-- `markUninitRange` preserves byte agreement at `a` even when `shadowMem'` and `actualMem'`
    differ arbitrarily inside `[base, base + len)`, as long as they match outside. -/
theorem markUninitRange_agrees {V : Type} {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem shadowMem' actualMem actualMem' : Mem V} {base sa ra : BitVec 64} {len : Nat}
    (hout : inAddrRange base len sa = false →
      shadowMem'.read8 sa = shadowMem.read8 sa ∧
      actualMem'.read8 ra = actualMem.read8 ra ∧
      (mt.get sa).agrees ρ (shadowMem.read8 sa) (actualMem.read8 ra)) :
    ((mt.markUninitRange base len).get sa).agrees ρ
      (shadowMem'.read8 sa) (actualMem'.read8 ra) := by
  rw [get_markUninitRange]
  cases hin : inAddrRange base len sa
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hs, ha, hag⟩ := hout hin
    rwa [hs, ha]
  · simp [ByteTag.agrees]

/-- `clearRange` establishes `.conc` agreement inside `[base, base + len)` whenever shadow and
    actual bytes match there, while preserving existing agreement outside. -/
theorem clearRange_agrees {V : Type} {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {shadowMem shadowMem' actualMem actualMem' : Mem V} {base sa ra : BitVec 64} {len : Nat}
    (hin_eq : inAddrRange base len sa = true → actualMem'.read8 ra = shadowMem'.read8 sa)
    (hout : inAddrRange base len sa = false →
      shadowMem'.read8 sa = shadowMem.read8 sa ∧
      actualMem'.read8 ra = actualMem.read8 ra ∧
      (mt.get sa).agrees ρ (shadowMem.read8 sa) (actualMem.read8 ra)) :
    ((mt.clearRange base len).get sa).agrees ρ
      (shadowMem'.read8 sa) (actualMem'.read8 ra) := by
  rw [get_clearRange]
  cases hin : inAddrRange base len sa
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hs, ha, hag⟩ := hout hin
    rwa [hs, ha]
  · simp only [↓reduceIte, ByteTag.agrees]
    exact hin_eq hin

end PartialMemTags

end ProofLib.Core.FastExec
