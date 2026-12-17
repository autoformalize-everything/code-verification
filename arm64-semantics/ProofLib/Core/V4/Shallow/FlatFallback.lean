/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.Shallow.ShallowState
public import ProofLib.IPM.Core

/-!
# ProofLib V4 Flat Byte-Map Fallback (`ProofLib.Core.V4.Shallow.FlatFallback`)

- **Layer / Role**: ISA-agnostic flat byte-map fallback bridge (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design**:
  1. **Flat byte-map primitives (`FlatMap`, `FlatSlab`)**: total address-to-byte maps
     `BitVec 64 → BitVec 8` paired with non-wrapping slab extents (`FlatSlab`), byte-slice
     reads/writes (`readBytes`, `writeByte`, `writeBytes`, `writeRange`), and direct separation-logic
     interpretation into any `[AtomSep.IPM.IpmLogic Prop_]` via `L.ptsTo s.base .full s.toBytes`.
  2. **Slab splitting, coalescing, and carving**: exact separation-logic equalities for
     `FlatSlab.splitAt`, `FlatSlab.merge`, `FlatSlab.carve`, `FlatSlab.absorb`, and
     `FlatSlab.extend`.
  3. **Allocator primitive bridges into `Origins`**: `interp_malloc_carve`, `interp_free_absorb`,
     `interp_brk_extend`, `interp_mmap_origin`, `interp_munmap_origin`, and `interp_mmap_slab`.
  4. **Scoped `Origins` ↔ `FlatSlab` fallback**: `interp_origin_to_flat` temporarily drops a live
     `.mut` origin into a `FlatSlab` with a universal restoration wand, and `interp_flat_to_origin`
     restores an updated `FlatSlab` back into `interp (st.writeOrigin oid s'.toBytes)` while all
     other `OriginId`s remain framed by `rfl`.
-/

namespace ProofLib.V4.Shallow

open AtomSep.IPM

private theorem bv_add_ofNat_assoc (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv_add_one_add_ofNat (base : BitVec 64) (a : Nat) :
    (base + 1#64) + BitVec.ofNat 64 a = base + BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv_add_ofNat_toNat {base : BitVec 64} {k : Nat} (hlt : base.toNat + k < 2 ^ 64) :
    (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv_add_ofNat_ne_self {base : BitVec 64} {k : Nat}
    (hpos : 0 < k) (hlt : k < 2 ^ 64) : base ≠ base + BitVec.ofNat 64 k := by
  intro heq; have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; have hb := base.isLt; omega

public section

/-- Non-wrapping sub-extent bound after advancing `base` by `off` bytes. -/
theorem bv_add_ofNat_noWrap {base : BitVec 64} {off len : Nat}
    (hnw : base.toNat + (off + len) ≤ 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases hlen : len = 0
  · subst hlen; have hlt := (base + BitVec.ofNat 64 off).isLt; omega
  · rw [bv_add_ofNat_toNat (by omega)]; omega

/-! ## 1. Flat Byte-Map Primitives (`FlatMap` & `FlatSlab`) -/

/-- Total 64-bit flat byte memory map. -/
abbrev FlatMap := BitVec 64 → BitVec 8

namespace FlatMap

/-- Read `n` contiguous bytes from `m` starting at `base`. -/
@[expose] def readBytes (m : FlatMap) (base : BitVec 64) : Nat → Bytes
  | 0 => []
  | n + 1 => m base :: m.readBytes (base + 1#64) n

/-- Point-update a single byte at `addr` in `m`. -/
@[expose] def writeByte (m : FlatMap) (addr : BitVec 64) (b : BitVec 8) : FlatMap :=
  fun a => if a == addr then b else m a

/-- Write a list of contiguous bytes into `m` starting at `base`. -/
@[expose] def writeBytes (m : FlatMap) (base : BitVec 64) : Bytes → FlatMap
  | [] => m
  | b :: rest => (m.writeByte base b).writeBytes (base + 1#64) rest

theorem readBytes_zero (m : FlatMap) (base : BitVec 64) : m.readBytes base 0 = [] := rfl

theorem readBytes_length (m : FlatMap) (base : BitVec 64) :
    ∀ n : Nat, (m.readBytes base n).length = n
  | 0 => rfl
  | n + 1 => by simp only [readBytes, List.length_cons, readBytes_length m (base + 1#64) n]

theorem readBytes_append (m : FlatMap) (base : BitVec 64) :
    ∀ (a b : Nat),
      m.readBytes base (a + b) =
        m.readBytes base a ++ m.readBytes (base + BitVec.ofNat 64 a) b
  | 0, _ => by simp [readBytes]
  | a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [readBytes, List.cons_append]
      rw [readBytes_append m (base + 1#64) a b, bv_add_one_add_ofNat]

theorem readBytes_congr {m₁ m₂ : FlatMap} {base : BitVec 64} :
    ∀ {n : Nat},
      (∀ k, k < n → m₁ (base + BitVec.ofNat 64 k) = m₂ (base + BitVec.ofNat 64 k)) →
      m₁.readBytes base n = m₂.readBytes base n
  | 0, _ => rfl
  | _ + 1, h => by
      simp only [readBytes]
      rw [show m₁ base = m₂ base by simpa using h 0 (by omega)]
      congr 1
      apply readBytes_congr
      intro k hk; rw [bv_add_one_add_ofNat]; exact h (k + 1) (by omega)

theorem readBytes_getElem (m : FlatMap) (base : BitVec 64) :
    ∀ {n i : Nat} (hi : i < n),
      (m.readBytes base n)[i]'(by rw [readBytes_length]; exact hi) =
        m (base + BitVec.ofNat 64 i)
  | 0, _, hi => by omega
  | _ + 1, 0, _ => by simp [readBytes]
  | _ + 1, i + 1, hi => by
      simp only [readBytes, List.getElem_cons_succ]
      rw [readBytes_getElem m (base + 1#64) (by omega), bv_add_one_add_ofNat]

theorem readBytes_of_bytes_eq {m : FlatMap} {base : BitVec 64} :
    ∀ {bs : Bytes},
      (∀ (i : Nat) (hi : i < bs.length), m (base + BitVec.ofNat 64 i) = bs[i]) →
      m.readBytes base bs.length = bs
  | [], _ => rfl
  | b :: rest, h => by
      simp only [List.length_cons, readBytes]
      have h0 : m base = b := by
        have h' := h 0 (by simp)
        rw [show base + BitVec.ofNat 64 0 = base by simp] at h'
        exact h'
      rw [h0]; congr 1
      apply readBytes_of_bytes_eq
      intro i hi; rw [bv_add_one_add_ofNat]
      exact h (i + 1) (by simp; omega)

theorem readBytes_take (m : FlatMap) (base : BitVec 64) {k n : Nat} (hle : k ≤ n) :
    (m.readBytes base n).take k = m.readBytes base k := by
  have hsplit : m.readBytes base n =
      m.readBytes base k ++ m.readBytes (base + BitVec.ofNat 64 k) (n - k) := by
    rw [← readBytes_append, show k + (n - k) = n by omega]
  rw [hsplit, List.take_append_of_le_length (by rw [readBytes_length]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [readBytes_length]; exact Nat.le_refl _)]

theorem readBytes_drop (m : FlatMap) (base : BitVec 64) {k n : Nat} (hle : k ≤ n) :
    (m.readBytes base n).drop k = m.readBytes (base + BitVec.ofNat 64 k) (n - k) := by
  have hsplit : m.readBytes base n =
      m.readBytes base k ++ m.readBytes (base + BitVec.ofNat 64 k) (n - k) := by
    rw [← readBytes_append, show k + (n - k) = n by omega]
  rw [hsplit, List.drop_append_of_le_length (by rw [readBytes_length]; exact Nat.le_refl _)]
  simp [readBytes_length]

theorem writeBytes_nil (m : FlatMap) (base : BitVec 64) : m.writeBytes base [] = m := rfl

theorem writeBytes_append (m : FlatMap) (base : BitVec 64) :
    ∀ (bs₁ bs₂ : Bytes),
      m.writeBytes base (bs₁ ++ bs₂) =
        (m.writeBytes base bs₁).writeBytes (base + BitVec.ofNat 64 bs₁.length) bs₂
  | [], _ => by simp [writeBytes]
  | b :: rest, bs₂ => by
      simp only [List.cons_append, writeBytes, List.length_cons]
      rw [writeBytes_append (m.writeByte base b) (base + 1#64) rest bs₂, bv_add_one_add_ofNat]

theorem writeBytes_apply_outside (m : FlatMap) (base addr : BitVec 64) :
    ∀ (bs : Bytes),
      (∀ i, i < bs.length → addr ≠ base + BitVec.ofNat 64 i) →
      (m.writeBytes base bs) addr = m addr
  | [], _ => rfl
  | b :: rest, h => by
      simp only [writeBytes]
      rw [writeBytes_apply_outside (m.writeByte base b) (base + 1#64) addr rest]
      · have hne : addr ≠ base := by simpa using h 0 (by simp)
        simp [writeByte, beq_iff_eq, hne]
      · intro i hi; rw [bv_add_one_add_ofNat]; exact h (i + 1) (by simp; omega)

theorem writeBytes_apply_inside (m : FlatMap) (base : BitVec 64) :
    ∀ (bs : Bytes), bs.length ≤ 2 ^ 64 → ∀ {i : Nat} (hi : i < bs.length),
      (m.writeBytes base bs) (base + BitVec.ofNat 64 i) = bs[i]
  | [], _, _, hi => by simp at hi
  | b :: rest, hlen, 0, _ => by
      simp only [writeBytes, BitVec.add_zero, List.getElem_cons_zero]
      rw [writeBytes_apply_outside (m.writeByte base b) (base + 1#64) base rest]
      · simp [writeByte]
      · intro j hj; rw [bv_add_one_add_ofNat]
        simp only [List.length_cons] at hlen
        exact bv_add_ofNat_ne_self (by omega) (by omega)
  | b :: rest, hlen, i + 1, hi => by
      simp only [writeBytes, List.getElem_cons_succ]
      rw [← bv_add_one_add_ofNat base i]
      simp only [List.length_cons] at hlen hi
      exact writeBytes_apply_inside (m.writeByte base b) (base + 1#64) rest (by omega)
        (i := i) (by omega)

theorem readBytes_writeByte_outside (m : FlatMap) (base addr : BitVec 64)
    (b : BitVec 8) (n : Nat) (hnw : base.toNat + n ≤ 2 ^ 64)
    (hout : addr.toNat < base.toNat ∨ base.toNat + n ≤ addr.toNat) :
    (m.writeByte addr b).readBytes base n = m.readBytes base n := by
  apply readBytes_congr; intro k hk
  have hne : base + BitVec.ofNat 64 k ≠ addr := by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [bv_add_ofNat_toNat (by omega)] at hto; omega
  simp [writeByte, beq_iff_eq, hne]

theorem readBytes_writeBytes_eq (m : FlatMap) (base : BitVec 64) (bs : Bytes)
    (hlen : bs.length ≤ 2 ^ 64) :
    (m.writeBytes base bs).readBytes base bs.length = bs :=
  readBytes_of_bytes_eq (fun _ hi => writeBytes_apply_inside m base bs hlen hi)

theorem readBytes_writeBytes_disjoint (m : FlatMap)
    (rBase wBase : BitVec 64) (rLen : Nat) (wBs : Bytes)
    (hrnw : rBase.toNat + rLen ≤ 2 ^ 64) (hwnw : wBase.toNat + wBs.length ≤ 2 ^ 64)
    (hdisj : rBase.toNat + rLen ≤ wBase.toNat ∨ wBase.toNat + wBs.length ≤ rBase.toNat) :
    (m.writeBytes wBase wBs).readBytes rBase rLen = m.readBytes rBase rLen := by
  apply readBytes_congr; intro i hi
  apply writeBytes_apply_outside; intro j hj heq
  have hto := congrArg BitVec.toNat heq
  rw [bv_add_ofNat_toNat (by omega), bv_add_ofNat_toNat (by omega)] at hto; omega

end FlatMap

/-- A contiguous non-wrapping byte slab backed by a flat byte map. -/
structure FlatSlab where
  base : BitVec 64
  len : Nat
  noWrap : base.toNat + len ≤ 2 ^ 64
  mem : FlatMap

namespace FlatSlab

/-- The address extent covered by a `FlatSlab`. -/
@[expose] def extent (s : FlatSlab) : Extent := ⟨s.base, s.len⟩

theorem extent_noWrap (s : FlatSlab) : s.extent.NoWrap := s.noWrap

/-- Extract the slab's byte sequence from its flat byte map. -/
@[expose] def toBytes (s : FlatSlab) : Bytes := s.mem.readBytes s.base s.len

theorem toBytes_length (s : FlatSlab) : s.toBytes.length = s.len :=
  FlatMap.readBytes_length s.mem s.base s.len

/-- Construct a `FlatSlab` initialized with byte list `bs` at `base`. -/
@[expose] def ofBytes (base : BitVec 64) (bs : Bytes)
    (hnw : base.toNat + bs.length ≤ 2 ^ 64) : FlatSlab :=
  ⟨base, bs.length, hnw, FlatMap.writeBytes (fun _ => 0#8) base bs⟩

theorem ofBytes_toBytes (base : BitVec 64) (bs : Bytes)
    (hnw : base.toNat + bs.length ≤ 2 ^ 64) :
    (FlatSlab.ofBytes base bs hnw).toBytes = bs :=
  FlatMap.readBytes_writeBytes_eq (fun _ => 0#8) base bs (by omega)

/-- Separation-logic interpretation of a `FlatSlab` as full byte ownership. -/
@[expose] def interp {Prop_ : Type} [L : IpmLogic Prop_] (s : FlatSlab) : Prop_ :=
  L.ptsTo s.base .full s.toBytes

/-- Write a contiguous byte slice `bs` at offset `off` inside `s`. -/
@[expose] def writeRange (s : FlatSlab) (off : Nat) (bs : Bytes) : FlatSlab :=
  ⟨s.base, s.len, s.noWrap, s.mem.writeBytes (s.base + BitVec.ofNat 64 off) bs⟩

theorem toBytes_writeRange (s : FlatSlab) (off : Nat) (bs : Bytes)
    (hbound : off + bs.length ≤ s.len) :
    (s.writeRange off bs).toBytes = spliceBytes s.toBytes off bs.length bs := by
  have hnw := s.noWrap
  have hwnw := bv_add_ofNat_noWrap (base := s.base) (off := off) (len := bs.length) (by omega)
  let m' := s.mem.writeBytes (s.base + BitVec.ofNat 64 off) bs
  have hsplit : m'.readBytes s.base s.len =
      m'.readBytes s.base off ++
        (m'.readBytes (s.base + BitVec.ofNat 64 off) bs.length ++
          m'.readBytes (s.base + BitVec.ofNat 64 (off + bs.length))
            (s.len - (off + bs.length))) := by
    rw [← bv_add_ofNat_assoc, ← FlatMap.readBytes_append, ← FlatMap.readBytes_append,
        show off + (bs.length + (s.len - (off + bs.length))) = s.len by omega]
  have hpre : m'.readBytes s.base off = s.mem.readBytes s.base off := by
    cases bs with
    | nil => rfl
    | cons b rest =>
        have hbaseTo := bv_add_ofNat_toNat (base := s.base) (k := off) (by simp at hbound; omega)
        exact FlatMap.readBytes_writeBytes_disjoint s.mem s.base (s.base + BitVec.ofNat 64 off)
          off (b :: rest) (by omega) hwnw (Or.inl (by omega))
  have hmid : m'.readBytes (s.base + BitVec.ofNat 64 off) bs.length = bs :=
    FlatMap.readBytes_writeBytes_eq s.mem (s.base + BitVec.ofNat 64 off) bs (by omega)
  have hsuf :
      m'.readBytes (s.base + BitVec.ofNat 64 (off + bs.length)) (s.len - (off + bs.length)) =
        s.mem.readBytes (s.base + BitVec.ofNat 64 (off + bs.length))
          (s.len - (off + bs.length)) := by
    by_cases hTail : s.len - (off + bs.length) = 0
    · rw [hTail]; rfl
    · have htailNw := bv_add_ofNat_noWrap (base := s.base)
        (off := off + bs.length) (len := s.len - (off + bs.length)) (by omega)
      have h1 := bv_add_ofNat_toNat (base := s.base) (k := off) (by omega)
      have h2 := bv_add_ofNat_toNat (base := s.base) (k := off + bs.length) (by omega)
      exact FlatMap.readBytes_writeBytes_disjoint s.mem
        (s.base + BitVec.ofNat 64 (off + bs.length)) (s.base + BitVec.ofNat 64 off)
        (s.len - (off + bs.length)) bs htailNw hwnw (Or.inr (by omega))
  change m'.readBytes s.base s.len =
    (s.mem.readBytes s.base s.len).take off ++ bs ++
      (s.mem.readBytes s.base s.len).drop (off + bs.length)
  rw [hsplit, hpre, hmid, hsuf, FlatMap.readBytes_take s.mem s.base (by omega),
      FlatMap.readBytes_drop s.mem s.base (by omega), List.append_assoc]

theorem writeRange_base (s : FlatSlab) (off : Nat) (bs : Bytes) :
    (s.writeRange off bs).base = s.base := rfl

theorem writeRange_len (s : FlatSlab) (off : Nat) (bs : Bytes) :
    (s.writeRange off bs).len = s.len := rfl

/-- Read `len` contiguous bytes starting at byte offset `off` inside `s`. -/
@[expose] def readRange (s : FlatSlab) (off len : Nat) : Bytes :=
  s.mem.readBytes (s.base + BitVec.ofNat 64 off) len

/-- Typed little-endian load of width `w` at byte offset `off` inside `s`. -/
@[expose] def loadVal (s : FlatSlab) (w : ProofLib.V4.MemW) (off : Nat) : ProofLib.V4.Val :=
  ProofLib.V4.Val.decodeLE w (s.readRange off w.bytes)

/-- Typed little-endian store of width `w` at byte offset `off` inside `s`. -/
@[expose] def storeVal (s : FlatSlab) (w : ProofLib.V4.MemW) (off : Nat) (v : ProofLib.V4.Val) :
    FlatSlab :=
  s.writeRange off (ProofLib.V4.Val.encodeLE w v)

theorem storeVal_base (s : FlatSlab) (w : ProofLib.V4.MemW) (off : Nat) (v : ProofLib.V4.Val) :
    (s.storeVal w off v).base = s.base := rfl

theorem storeVal_len (s : FlatSlab) (w : ProofLib.V4.MemW) (off : Nat) (v : ProofLib.V4.Val) :
    (s.storeVal w off v).len = s.len := rfl

theorem readRange_length (s : FlatSlab) (off len : Nat) :
    (s.readRange off len).length = len :=
  FlatMap.readBytes_length s.mem (s.base + BitVec.ofNat 64 off) len

theorem readRange_eq_slice (s : FlatSlab) (off len : Nat) (h : off + len ≤ s.len) :
    s.readRange off len = (s.toBytes.drop off).take len := by
  unfold readRange toBytes
  rw [FlatMap.readBytes_drop s.mem s.base (by omega),
      FlatMap.readBytes_take s.mem (s.base + BitVec.ofNat 64 off) (by omega)]

theorem readRange_writeRange_eq (s : FlatSlab) (off : Nat) (bs : Bytes)
    (hbound : off + bs.length ≤ s.len) :
    (s.writeRange off bs).readRange off bs.length = bs := by
  have hnw := s.noWrap
  exact FlatMap.readBytes_writeBytes_eq s.mem (s.base + BitVec.ofNat 64 off) bs (by omega)

theorem readRange_writeRange_disjoint (s : FlatSlab) {off₁ len₁ off₂ : Nat} {bs : Bytes}
    (h1 : off₁ + len₁ ≤ s.len) (h2 : off₂ + bs.length ≤ s.len)
    (hdisj : off₁ + len₁ ≤ off₂ ∨ off₂ + bs.length ≤ off₁) :
    (s.writeRange off₂ bs).readRange off₁ len₁ = s.readRange off₁ len₁ := by
  have hnw := s.noWrap
  by_cases hlen1 : len₁ = 0
  · subst hlen1; rfl
  · by_cases hlen2 : bs.length = 0
    · cases bs with
      | nil => rfl
      | cons _ _ => simp at hlen2
    · have hrnw := bv_add_ofNat_noWrap (base := s.base) (off := off₁) (len := len₁) (by omega)
      have hwnw := bv_add_ofNat_noWrap (base := s.base) (off := off₂) (len := bs.length) (by omega)
      have h1to := bv_add_ofNat_toNat (base := s.base) (k := off₁) (by omega)
      have h2to := bv_add_ofNat_toNat (base := s.base) (k := off₂) (by omega)
      exact FlatMap.readBytes_writeBytes_disjoint s.mem
        (s.base + BitVec.ofNat 64 off₁) (s.base + BitVec.ofNat 64 off₂) len₁ bs
        hrnw hwnw (by omega)

/-- Focus on readable byte sub-range `[off, off + n)` of `s.interp`, returning a restoration wand
    back to `s.interp`. -/
theorem focus_read {Prop_ : Type} [L : IpmLogic Prop_]
    (s : FlatSlab) (off n : Nat) (hbound : off + n ≤ s.len) :
    L.Entails (s.interp (L := L))
      (L.sepConj (L.ptsTo (s.base + BitVec.ofNat 64 off) .full (s.readRange off n))
        (L.sepImp (L.ptsTo (s.base + BitVec.ofNat 64 off) .full (s.readRange off n))
          (s.interp (L := L)))) := by
  have hfocus := EnvsEntails.ptsTo_focus_ro_wandG (L := L) (base := s.base) (dq := .full)
    (bs := s.toBytes) (off := off) (len := n) (by rw [toBytes_length]; exact hbound)
  rw [← readRange_eq_slice s off n hbound] at hfocus
  exact hfocus

/-- Focus on writable byte sub-range `[off, off + n)` of `s.interp`, returning `L.ptsTo` at
    `s.base + off` together with a universal restoration wand reassembling
    `(s.writeRange off bs').interp` for any `bs'` of length `n`. -/
theorem focus_range {Prop_ : Type} [L : IpmLogic Prop_]
    (s : FlatSlab) (off n : Nat) (hbound : off + n ≤ s.len) :
    L.Entails (s.interp (L := L))
      (L.sepConj (L.ptsTo (s.base + BitVec.ofNat 64 off) .full (s.readRange off n))
        (L.sepForallT fun bs' : Bytes =>
          L.sepImp (L.pure (bs'.length = n))
            (L.sepImp (L.ptsTo (s.base + BitVec.ofNat 64 off) .full bs')
              ((s.writeRange off bs').interp (L := L))))) := by
  have hfocus := EnvsEntails.ptsTo_focus_wandG (L := L) (base := s.base) (bs := s.toBytes)
    (off := off) (len := n) (endOff := off + n) rfl (by rw [toBytes_length]; exact hbound)
  rw [← readRange_eq_slice s off n hbound] at hfocus
  refine L.entails_trans hfocus ?_
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepForallT_intro; intro bs'
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hlen => ?_
  apply L.sepImp_intro
  have hstep :
      L.Entails
        (L.sepForallT fun newBs : Bytes =>
          L.sepImp (L.pure (newBs.length = n))
            (L.sepImp (L.ptsTo (s.base + BitVec.ofNat 64 off) .full newBs)
              (L.ptsTo s.base .full (spliceBytes s.toBytes off n newBs))))
        (L.sepImp (L.ptsTo (s.base + BitVec.ofNat 64 off) .full bs')
          ((s.writeRange off bs').interp (L := L))) := by
    refine L.entails_trans (L.sepForallT_elim _ bs') ?_
    refine L.entails_trans (L.pure_sepConj_intro_left hlen (L.entails_refl _)) ?_
    rw [L.sepConj_comm]
    refine L.entails_trans (IpmLogic.sepImp_mp _ _) ?_
    unfold interp
    rw [writeRange_base, toBytes_writeRange s off bs' (by omega), hlen]
    exact L.entails_refl _
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ hstep) (IpmLogic.sepImp_mp _ _)

/-- Direct update of `[off, off + n)` inside `s.interp` yielding `(s.writeRange off bs').interp`. -/
theorem focus_range_apply {Prop_ : Type} [L : IpmLogic Prop_]
    (s : FlatSlab) (off n : Nat) (bs' : Bytes) (hbound : off + n ≤ s.len) (hlen : bs'.length = n)
    (hstep : L.Entails (L.ptsTo (s.base + BitVec.ofNat 64 off) .full (s.readRange off n))
      (L.ptsTo (s.base + BitVec.ofNat 64 off) .full bs')) :
    L.Entails (s.interp (L := L)) ((s.writeRange off bs').interp (L := L)) := by
  refine L.entails_trans (focus_range (L := L) s off n hbound) ?_
  have hinst :
      L.Entails
        (L.sepForallT fun newBs : Bytes =>
          L.sepImp (L.pure (newBs.length = n))
            (L.sepImp (L.ptsTo (s.base + BitVec.ofNat 64 off) .full newBs)
              ((s.writeRange off newBs).interp (L := L))))
        (L.sepImp (L.ptsTo (s.base + BitVec.ofNat 64 off) .full bs')
          ((s.writeRange off bs').interp (L := L))) := by
    refine L.entails_trans (L.sepForallT_elim _ bs') ?_
    refine L.entails_trans (L.pure_sepConj_intro_left hlen (L.entails_refl _)) ?_
    rw [L.sepConj_comm]
    exact IpmLogic.sepImp_mp _ _
  exact L.entails_trans (L.sepConj_mono hstep hinst) (IpmLogic.sepImp_mp_symm _ _)

/-! ## 2. Slab Splitting, Coalescing, and Carving -/

/-- Split a `FlatSlab` at byte offset `off ≤ s.len` into prefix and suffix slabs. -/
@[expose] def splitAt (s : FlatSlab) (off : Nat) (h : off ≤ s.len) : FlatSlab × FlatSlab :=
  (⟨s.base, off, by have := s.noWrap; omega, s.mem⟩,
   ⟨s.base + BitVec.ofNat 64 off, s.len - off,
    bv_add_ofNat_noWrap (by have := s.noWrap; omega), s.mem⟩)

theorem toBytes_splitAt (s : FlatSlab) (off : Nat) (h : off ≤ s.len) :
    s.toBytes = (s.splitAt off h).1.toBytes ++ (s.splitAt off h).2.toBytes := by
  unfold toBytes splitAt
  rw [← FlatMap.readBytes_append, show off + (s.len - off) = s.len by omega]

theorem interp_splitAt_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (s : FlatSlab) (off : Nat) (h : off ≤ s.len) :
    s.interp (L := L) =
      L.sepConj ((s.splitAt off h).1.interp (L := L)) ((s.splitAt off h).2.interp (L := L)) := by
  have hnw := s.noWrap; unfold interp
  rw [toBytes_splitAt s off h, L.ptsTo_append (by simp only [toBytes_length, splitAt]; omega)]
  simp only [toBytes_length, splitAt]

/-- Coalesce two adjacent `FlatSlab`s into a single contiguous `FlatSlab`. -/
@[expose] def merge (s₁ s₂ : FlatSlab)
    (_hadj : s₁.base + BitVec.ofNat 64 s₁.len = s₂.base)
    (hnw : s₁.base.toNat + (s₁.len + s₂.len) ≤ 2 ^ 64) : FlatSlab :=
  ⟨s₁.base, s₁.len + s₂.len, hnw,
    fun a => if a.toNat < s₁.base.toNat + s₁.len then s₁.mem a else s₂.mem a⟩

theorem toBytes_merge (s₁ s₂ : FlatSlab)
    (hadj : s₁.base + BitVec.ofNat 64 s₁.len = s₂.base)
    (hnw : s₁.base.toNat + (s₁.len + s₂.len) ≤ 2 ^ 64) :
    (s₁.merge s₂ hadj hnw).toBytes = s₁.toBytes ++ s₂.toBytes := by
  unfold toBytes merge; rw [FlatMap.readBytes_append, hadj]; congr 1
  · apply FlatMap.readBytes_congr; intro k hk
    have hto := bv_add_ofNat_toNat (base := s₁.base) (k := k) (by omega)
    dsimp only; split <;> first | rfl | omega
  · apply FlatMap.readBytes_congr; intro k hk
    have hs2Base : s₂.base.toNat = s₁.base.toNat + s₁.len := by
      rw [← hadj, bv_add_ofNat_toNat (by omega)]
    have hto := bv_add_ofNat_toNat (base := s₂.base) (k := k) (by omega)
    dsimp only; split <;> first | omega | rfl

theorem interp_merge_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (s₁ s₂ : FlatSlab) (hadj : s₁.base + BitVec.ofNat 64 s₁.len = s₂.base)
    (hnw : s₁.base.toNat + (s₁.len + s₂.len) ≤ 2 ^ 64) :
    L.sepConj (s₁.interp (L := L)) (s₂.interp (L := L)) =
      (s₁.merge s₂ hadj hnw).interp (L := L) := by
  unfold interp
  rw [toBytes_merge s₁ s₂ hadj hnw, L.ptsTo_append (by simp only [toBytes_length]; omega)]
  simp only [toBytes_length, hadj, merge]

/-- Carve `[off, off + len)` out of `s`, returning `(prefix, carved, suffix)`. -/
@[expose] def carve (s : FlatSlab) (off len : Nat) (h : off + len ≤ s.len) :
    FlatSlab × FlatSlab × FlatSlab :=
  (⟨s.base, off, by have := s.noWrap; omega, s.mem⟩,
   ⟨s.base + BitVec.ofNat 64 off, len,
    bv_add_ofNat_noWrap (by have := s.noWrap; omega), s.mem⟩,
   ⟨s.base + BitVec.ofNat 64 (off + len), s.len - (off + len),
    bv_add_ofNat_noWrap (by have := s.noWrap; omega), s.mem⟩)

theorem toBytes_carve (s : FlatSlab) (off len : Nat) (h : off + len ≤ s.len) :
    s.toBytes =
      (s.carve off len h).1.toBytes ++
        ((s.carve off len h).2.1.toBytes ++ (s.carve off len h).2.2.toBytes) := by
  unfold toBytes carve; dsimp only
  have h1 : s.mem.readBytes s.base s.len =
      s.mem.readBytes s.base off ++ s.mem.readBytes (s.base + BitVec.ofNat 64 off) (s.len - off) := by
    rw [← FlatMap.readBytes_append, show off + (s.len - off) = s.len by omega]
  have h2 : s.mem.readBytes (s.base + BitVec.ofNat 64 off) (s.len - off) =
      s.mem.readBytes (s.base + BitVec.ofNat 64 off) len ++
        s.mem.readBytes (s.base + BitVec.ofNat 64 (off + len)) (s.len - (off + len)) := by
    rw [← bv_add_ofNat_assoc, ← FlatMap.readBytes_append,
        show len + (s.len - (off + len)) = s.len - off by omega]
  rw [h1, h2]

theorem interp_carve_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (s : FlatSlab) (off len : Nat) (h : off + len ≤ s.len) :
    s.interp (L := L) =
      L.sepConj ((s.carve off len h).1.interp (L := L))
        (L.sepConj ((s.carve off len h).2.1.interp (L := L))
          ((s.carve off len h).2.2.interp (L := L))) := by
  have hnw := s.noWrap; unfold interp
  rw [toBytes_carve s off len h,
      L.ptsTo_append (by simp only [List.length_append, toBytes_length, carve]; omega)]
  simp only [toBytes_length, carve]
  rw [L.ptsTo_append (by simp only [toBytes_length]; omega)]
  simp only [toBytes_length, bv_add_ofNat_assoc]

/-- Coalesce a prefix slab, raw middle bytes, and suffix slab into one contiguous `FlatSlab`. -/
@[expose] def absorb (pre : FlatSlab) (midBs : Bytes) (suf : FlatSlab)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + midBs.length) = suf.base)
    (hnw : pre.base.toNat + (pre.len + midBs.length + suf.len) ≤ 2 ^ 64) : FlatSlab :=
  (pre.merge
    (FlatSlab.ofBytes (pre.base + BitVec.ofNat 64 pre.len) midBs (bv_add_ofNat_noWrap (by omega)))
    rfl (by dsimp only [ofBytes]; omega)).merge suf hsuf (by dsimp only [merge, ofBytes]; omega)

theorem toBytes_absorb (pre : FlatSlab) (midBs : Bytes) (suf : FlatSlab)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + midBs.length) = suf.base)
    (hnw : pre.base.toNat + (pre.len + midBs.length + suf.len) ≤ 2 ^ 64) :
    (pre.absorb midBs suf hsuf hnw).toBytes = pre.toBytes ++ midBs ++ suf.toBytes := by
  let mid := FlatSlab.ofBytes (pre.base + BitVec.ofNat 64 pre.len) midBs
    (bv_add_ofNat_noWrap (by omega))
  let preMid := pre.merge mid rfl (by dsimp only [mid, ofBytes]; omega)
  have h1 := toBytes_merge preMid suf hsuf (by dsimp only [preMid, mid, merge, ofBytes]; omega)
  have h2 := toBytes_merge pre mid rfl (by dsimp only [mid, ofBytes]; omega)
  exact h1.trans (by rw [h2, ofBytes_toBytes])

theorem interp_absorb_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (pre : FlatSlab) (midBs : Bytes) (suf : FlatSlab)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + midBs.length) = suf.base)
    (hnw : pre.base.toNat + (pre.len + midBs.length + suf.len) ≤ 2 ^ 64) :
    L.sepConj (pre.interp (L := L))
      (L.sepConj (L.ptsTo (pre.base + BitVec.ofNat 64 pre.len) .full midBs)
        (suf.interp (L := L))) =
      (pre.absorb midBs suf hsuf hnw).interp (L := L) := by
  let mid := FlatSlab.ofBytes (pre.base + BitVec.ofNat 64 pre.len) midBs
    (bv_add_ofNat_noWrap (by omega))
  let preMid := pre.merge mid rfl (by dsimp only [mid, ofBytes]; omega)
  have hmidEq : L.ptsTo (pre.base + BitVec.ofNat 64 pre.len) .full midBs = mid.interp (L := L) := by
    unfold interp; rw [ofBytes_toBytes]; rfl
  have h1 := interp_merge_eq (L := L) pre mid rfl (by dsimp only [mid, ofBytes]; omega)
  have h2 := interp_merge_eq (L := L) preMid suf hsuf
    (by dsimp only [preMid, mid, merge, ofBytes]; omega)
  rw [hmidEq, ← L.sepConj_assoc, h1]; exact h2

/-- Extend a `FlatSlab` with adjacent newly mapped bytes `extraBs` at `s.base + s.len`. -/
@[expose] def extend (s : FlatSlab) (extraBs : Bytes)
    (hnw : s.base.toNat + (s.len + extraBs.length) ≤ 2 ^ 64) : FlatSlab :=
  s.merge
    (FlatSlab.ofBytes (s.base + BitVec.ofNat 64 s.len) extraBs (bv_add_ofNat_noWrap hnw))
    rfl hnw

theorem toBytes_extend (s : FlatSlab) (extraBs : Bytes)
    (hnw : s.base.toNat + (s.len + extraBs.length) ≤ 2 ^ 64) :
    (s.extend extraBs hnw).toBytes = s.toBytes ++ extraBs := by
  let tail := FlatSlab.ofBytes (s.base + BitVec.ofNat 64 s.len) extraBs (bv_add_ofNat_noWrap hnw)
  exact (toBytes_merge s tail rfl hnw).trans (by rw [ofBytes_toBytes])

end FlatSlab

/-- Shallow user-state wrapper interpreting a `FlatSlab` via `FlatSlab.interp`. -/
@[expose] def flatSlabShallowState {Prop_ : Type} [L : IpmLogic Prop_] :
    ShallowState FlatSlab Prop_ where
  interpState := fun s => s.interp (L := L)

theorem flatSlabShallowState_interpState {Prop_ : Type} [L : IpmLogic Prop_] (s : FlatSlab) :
    (flatSlabShallowState (L := L)).interpState s = s.interp (L := L) := rfl

theorem interpWorld_flatSlab_eq {Prop_ : Type} [L : IpmLogic Prop_] (m : MemState) (s : FlatSlab) :
    interpWorld (L := L) (flatSlabShallowState (L := L)) ⟨m, s⟩ =
      L.sepConj (interp (L := L) m) (s.interp (L := L)) := rfl

/-! ## 3. Allocator Primitive Bridges into `Origins` (`malloc`, `free`, `brk`, `mmap`/`munmap`) -/

section
variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Exact equality for carving `[off, off + n)` out of a `FlatSlab` and allocating it as a fresh
    `.mut` origin in `st`. -/
theorem interp_malloc_carve_eq (st : MemState) (s : FlatSlab) (off n : Nat) (h : off + n ≤ s.len) :
    let c := s.carve off n h
    let o : Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
    L.sepConj (interp (L := L) st) (s.interp (L := L)) =
      L.sepConj (interp (L := L) (st.alloc o c.2.1.toBytes).1)
        (L.sepConj (c.1.interp (L := L)) (c.2.2.interp (L := L))) := by
  dsimp only; rw [FlatSlab.interp_carve_eq s off n h, interp_alloc_eq]
  change L.sepConj (interp (L := L) st)
      (L.sepConj ((s.carve off n h).1.interp (L := L))
        (L.sepConj ((s.carve off n h).2.1.interp (L := L)) ((s.carve off n h).2.2.interp (L := L)))) =
    L.sepConj (L.sepConj (interp (L := L) st) ((s.carve off n h).2.1.interp (L := L)))
      (L.sepConj ((s.carve off n h).1.interp (L := L)) ((s.carve off n h).2.2.interp (L := L)))
  rw [L.sepConj_left_comm ((s.carve off n h).1.interp (L := L)), ← L.sepConj_assoc]

/-- Carving `[off, off + n)` out of a `FlatSlab` alongside `interp st` allocates a fresh `.mut`
    origin in `st` and leaves `prefix.interp ∗ suffix.interp`. -/
theorem interp_malloc_carve (st : MemState) (s : FlatSlab) (off n : Nat) (h : off + n ≤ s.len) :
    let c := s.carve off n h
    let o : Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
    L.Entails (L.sepConj (interp (L := L) st) (s.interp (L := L)))
      (L.sepConj (interp (L := L) (st.alloc o c.2.1.toBytes).1)
        (L.sepConj (c.1.interp (L := L)) (c.2.2.interp (L := L)))) :=
  L.entails_of_eq (interp_malloc_carve_eq st s off n h)

/-- `interp_malloc_carve` preserves `MemState.WellSized`. -/
theorem wellSized_malloc_carve {st : MemState} (hws : st.WellSized)
    (s : FlatSlab) (off n : Nat) (h : off + n ≤ s.len) :
    let c := s.carve off n h
    let o : Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
    (st.alloc o c.2.1.toBytes).1.WellSized :=
  wellSized_alloc hws (FlatSlab.toBytes_length (s.carve off n h).2.1)

/-- Exact equality for freeing a live `.mut` origin `oid` whose extent sits between `pre` and `suf`
    and coalescing it back into a single `FlatSlab` while tombstoning `oid`. -/
theorem interp_free_absorb_eq {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : st.WellSized)
    (pre suf : FlatSlab) (hbase : o.ext.base = pre.base + BitVec.ofNat 64 pre.len)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + o.ext.len) = suf.base)
    (hnw : pre.base.toNat + (pre.len + o.ext.len + suf.len) ≤ 2 ^ 64) :
    let hlen : (st.bytes oid).length = o.ext.len := hws oid o ho
    let merged := pre.absorb (st.bytes oid) suf (by rw [hlen]; exact hsuf) (by omega)
    L.sepConj (interp (L := L) st) (L.sepConj (pre.interp (L := L)) (suf.interp (L := L))) =
      L.sepConj (interp (L := L) (st.free oid)) (merged.interp (L := L)) := by
  dsimp only; have hlen : (st.bytes oid).length = o.ext.len := hws oid o ho
  rw [interp_free_eq ho, hmut, hbase]
  change L.sepConj
      (L.sepConj (L.ptsTo (pre.base + BitVec.ofNat 64 pre.len) .full (st.bytes oid))
        (interp (L := L) (st.free oid)))
      (L.sepConj (pre.interp (L := L)) (suf.interp (L := L))) =
    L.sepConj (interp (L := L) (st.free oid))
      ((pre.absorb (st.bytes oid) suf (by rw [hlen]; exact hsuf) (by omega)).interp (L := L))
  rw [← FlatSlab.interp_absorb_eq,
      L.sepConj_comm (L.ptsTo (pre.base + BitVec.ofNat 64 pre.len) .full (st.bytes oid)),
      L.sepConj_assoc,
      L.sepConj_left_comm (L.ptsTo (pre.base + BitVec.ofNat 64 pre.len) .full (st.bytes oid))]

/-- Freeing a live `.mut` origin `oid` whose extent matches `[pre.base + pre.len, suf.base)`
    alongside `pre.interp ∗ suf.interp` tombstones `oid` and coalesces it into a single `FlatSlab`. -/
theorem interp_free_absorb {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : st.WellSized)
    (pre suf : FlatSlab) (hbase : o.ext.base = pre.base + BitVec.ofNat 64 pre.len)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + o.ext.len) = suf.base)
    (hnw : pre.base.toNat + (pre.len + o.ext.len + suf.len) ≤ 2 ^ 64) :
    let hlen : (st.bytes oid).length = o.ext.len := hws oid o ho
    let merged := pre.absorb (st.bytes oid) suf (by rw [hlen]; exact hsuf) (by omega)
    L.Entails
      (L.sepConj (interp (L := L) st) (L.sepConj (pre.interp (L := L)) (suf.interp (L := L))))
      (L.sepConj (interp (L := L) (st.free oid)) (merged.interp (L := L))) :=
  L.entails_of_eq (interp_free_absorb_eq ho hmut hws pre suf hbase hsuf hnw)

/-- Exact equality for extending a `FlatSlab` with newly mapped adjacent bytes (e.g., `brk`). -/
theorem interp_brk_extend_eq (s : FlatSlab) (extraBs : Bytes)
    (hnw : s.base.toNat + (s.len + extraBs.length) ≤ 2 ^ 64) :
    L.sepConj (s.interp (L := L)) (L.ptsTo (s.base + BitVec.ofNat 64 s.len) .full extraBs) =
      (s.extend extraBs hnw).interp (L := L) := by
  let tail := FlatSlab.ofBytes (s.base + BitVec.ofNat 64 s.len) extraBs (bv_add_ofNat_noWrap hnw)
  have hmid : L.ptsTo (s.base + BitVec.ofNat 64 s.len) .full extraBs = tail.interp (L := L) := by
    unfold FlatSlab.interp; rw [FlatSlab.ofBytes_toBytes]; rfl
  rw [hmid]; exact FlatSlab.interp_merge_eq s tail rfl hnw

/-- Extending a `FlatSlab` with adjacent newly mapped bytes yields a single extended `FlatSlab`. -/
theorem interp_brk_extend (s : FlatSlab) (extraBs : Bytes)
    (hnw : s.base.toNat + (s.len + extraBs.length) ≤ 2 ^ 64) :
    L.Entails
      (L.sepConj (s.interp (L := L)) (L.ptsTo (s.base + BitVec.ofNat 64 s.len) .full extraBs))
      ((s.extend extraBs hnw).interp (L := L)) :=
  L.entails_of_eq (interp_brk_extend_eq s extraBs hnw)

/-- Exact equality absorbing a newly mapped byte region into `Origins` as a fresh origin. -/
theorem interp_mmap_origin_eq (st : MemState) (kind : Kind) (addr : BitVec 64) (bs : Bytes) :
    L.sepConj (interp (L := L) st) (L.ptsTo addr kind.dq bs) =
      interp (L := L) (st.alloc ⟨kind, ⟨addr, bs.length⟩⟩ bs).1 :=
  (interp_alloc_eq st ⟨kind, ⟨addr, bs.length⟩⟩ bs).symm

/-- Absorbs a newly mapped byte region `L.ptsTo addr kind.dq bs` directly into `Origins` via
    `st.alloc` (`.mut` gives `.full`, `.immut q` gives `q`). -/
theorem interp_mmap_origin (st : MemState) (kind : Kind) (addr : BitVec 64) (bs : Bytes) :
    L.Entails (L.sepConj (interp (L := L) st) (L.ptsTo addr kind.dq bs))
      (interp (L := L) (st.alloc ⟨kind, ⟨addr, bs.length⟩⟩ bs).1) :=
  L.entails_of_eq (interp_mmap_origin_eq st kind addr bs)

/-- `interp_mmap_origin` preserves `MemState.WellSized`. -/
theorem wellSized_mmap_origin {st : MemState} (hws : st.WellSized)
    (kind : Kind) (addr : BitVec 64) (bs : Bytes) :
    (st.alloc ⟨kind, ⟨addr, bs.length⟩⟩ bs).1.WellSized :=
  wellSized_alloc hws rfl

/-- Exact equality extracting a live origin out of `Origins` (tombstoning `oid`) into raw `ptsTo`. -/
theorem interp_munmap_origin_eq {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) :
    interp (L := L) st =
      L.sepConj (interp (L := L) (st.free oid)) (L.ptsTo o.ext.base o.kind.dq (st.bytes oid)) := by
  rw [interp_free_eq ho, L.sepConj_comm]

/-- Extracts a live origin `oid` out of `Origins`, tombstoning `oid` and returning raw
    `L.ptsTo o.ext.base o.kind.dq (st.bytes oid)`. -/
theorem interp_munmap_origin {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) :
    L.Entails (interp (L := L) st)
      (L.sepConj (interp (L := L) (st.free oid)) (L.ptsTo o.ext.base o.kind.dq (st.bytes oid))) :=
  L.entails_of_eq (interp_munmap_origin_eq ho)

/-- Exact equality converting raw `L.ptsTo addr .full bs` into a `FlatSlab`. -/
theorem interp_mmap_slab_eq (addr : BitVec 64) (bs : Bytes)
    (hnw : addr.toNat + bs.length ≤ 2 ^ 64) :
    L.ptsTo addr .full bs = (FlatSlab.ofBytes addr bs hnw).interp (L := L) := by
  unfold FlatSlab.interp; rw [FlatSlab.ofBytes_toBytes]; rfl

/-- Converts raw `L.ptsTo addr .full bs` into `(FlatSlab.ofBytes addr bs hnw).interp`. -/
theorem interp_mmap_slab (addr : BitVec 64) (bs : Bytes)
    (hnw : addr.toNat + bs.length ≤ 2 ^ 64) :
    L.Entails (L.ptsTo addr .full bs) ((FlatSlab.ofBytes addr bs hnw).interp (L := L)) :=
  L.entails_of_eq (interp_mmap_slab_eq addr bs hnw)

/-- Converts a `FlatSlab` back into raw `L.ptsTo s.base .full s.toBytes`. -/
theorem interp_munmap_slab (s : FlatSlab) :
    L.Entails (s.interp (L := L)) (L.ptsTo s.base .full s.toBytes) :=
  L.entails_refl _

/-! ## 4. Scoped `Origins` ↔ `FlatSlab` Temporary Fallback -/

/-- Exact equality restoring an updated `FlatSlab` at `o.ext.base` into `interp (st.writeOrigin
    oid s'.toBytes)`, while all other `OriginId`s remain framed by `rfl`. -/
theorem interp_flat_to_origin_eq {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (s' : FlatSlab) (hbase : s'.base = o.ext.base) :
    L.sepConj (interp (L := L) (st.free oid)) (s'.interp (L := L)) =
      interp (L := L) (st.writeOrigin oid s'.toBytes) := by
  rw [interp_writeOrigin_eq ho s'.toBytes, hmut, ← hbase, L.sepConj_comm]; rfl

/-- Restores an updated `FlatSlab` back into `interp (st.writeOrigin oid s'.toBytes)`, leaving all
    other `OriginId`s untouched and framed by `rfl`. -/
theorem interp_flat_to_origin {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (s' : FlatSlab) (hbase : s'.base = o.ext.base) :
    L.Entails (L.sepConj (interp (L := L) (st.free oid)) (s'.interp (L := L)))
      (interp (L := L) (st.writeOrigin oid s'.toBytes)) :=
  L.entails_of_eq (interp_flat_to_origin_eq ho hmut s' hbase)

/-- Temporarily drop a live `.mut` origin `oid` in `interp st` down to a `FlatSlab` together with
    a universal restoration wand returning `interp (st.writeOrigin oid s'.toBytes)` for any
    updated slab `s'` of matching base and length. -/
theorem interp_origin_to_flat {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnw : o.ext.base.toNat + (st.bytes oid).length ≤ 2 ^ 64) :
    L.Entails (interp (L := L) st)
      (L.sepConj ((FlatSlab.ofBytes o.ext.base (st.bytes oid) hnw).interp (L := L))
        (L.sepForallT fun s' : FlatSlab =>
          L.sepImp (L.pure (s'.base = o.ext.base))
            (L.sepImp (L.pure (s'.len = o.ext.len))
              (L.sepImp (s'.interp (L := L))
                (interp (L := L) (st.writeOrigin oid s'.toBytes)))))) := by
  rw [interp_free_eq ho, hmut]
  change L.Entails
    (L.sepConj (L.ptsTo o.ext.base .full (st.bytes oid)) (interp (L := L) (st.free oid))) _
  rw [interp_mmap_slab_eq o.ext.base (st.bytes oid) hnw]
  apply L.sepConj_mono_right; apply L.sepForallT_intro; intro s'
  apply L.sepImp_intro; rw [L.sepConj_comm]; apply L.pure_sepConj_elim_left; intro hbase
  apply L.sepImp_intro; rw [L.sepConj_comm]; apply L.pure_sepConj_elim_left; intro _hlen
  apply L.sepImp_intro; exact interp_flat_to_origin ho hmut s' hbase

/-- Apply the restoration wand produced by `interp_origin_to_flat` to an updated `FlatSlab` `s'`
    with matching base and length. -/
theorem interp_flat_to_origin_wand {st : MemState} {oid : OriginId} {o : Origin}
    (s' : FlatSlab) (hbase : s'.base = o.ext.base) (hlen : s'.len = o.ext.len) :
    L.Entails
      (L.sepConj (s'.interp (L := L))
        (L.sepForallT fun s'' : FlatSlab =>
          L.sepImp (L.pure (s''.base = o.ext.base))
            (L.sepImp (L.pure (s''.len = o.ext.len))
              (L.sepImp (s''.interp (L := L))
                (interp (L := L) (st.writeOrigin oid s''.toBytes))))))
      (interp (L := L) (st.writeOrigin oid s'.toBytes)) := by
  apply L.entails_trans (L.sepConj_mono_right _ (L.sepForallT_elim _ s'))
  have h1 := L.entails_trans (L.pure_sepConj_intro_left (P := L.sepImp (L.pure (s'.base = o.ext.base))
      (L.sepImp (L.pure (s'.len = o.ext.len))
        (L.sepImp (s'.interp (L := L)) (interp (L := L) (st.writeOrigin oid s'.toBytes)))))
      hbase (L.entails_refl _)) (L.sepImp_mp_symm _ _)
  have h2 := L.entails_trans (L.pure_sepConj_intro_left (P := L.sepImp (L.pure (s'.len = o.ext.len))
      (L.sepImp (s'.interp (L := L)) (interp (L := L) (st.writeOrigin oid s'.toBytes))))
      hlen (L.entails_refl _)) (L.sepImp_mp_symm _ _)
  exact L.entails_trans (L.sepConj_mono_right _ (L.entails_trans h1 h2)) (L.sepImp_mp_symm _ _)

/-- Restoring a length-preserving `FlatSlab` into `st` preserves `MemState.WellSized`. -/
theorem wellSized_flat_to_origin {st : MemState} (hws : st.WellSized)
    {oid : OriginId} {o : Origin} (ho : st.origins[oid]? = some (some o))
    (s' : FlatSlab) (hlen : s'.len = o.ext.len) :
    (st.writeOrigin oid s'.toBytes).WellSized := by
  apply wellSized_writeOrigin hws; intro o' ho'
  rw [ho] at ho'; cases ho'; rw [FlatSlab.toBytes_length, hlen]

end

end

end ProofLib.V4.Shallow
