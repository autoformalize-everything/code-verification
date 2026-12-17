/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure SipHash-1-3 Streaming Model (`SipHashPure`)

ISA-free pure functional model of `core::hash::sip::Hasher<Sip13Rounds>` and
`std::hash::random::RandomState::hash_one` on byte slices and UTF-8 strings
(`&str` / `&String`, which append the `0xff` delimiter byte per `<str as Hash>::hash`).

Depends only on `ProofLib.Pure` (zero separation-logic or ISA imports).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

open Arm64 AtomSep.Pure

/-! ## 1. SipHash-1-3 Lanes & Compression Round -/

/-- Four 64-bit internal state lanes `(v0, v1, v2, v3)` of SipHash-1-3. -/
structure SipLanes where
  v0 : BitVec 64
  v1 : BitVec 64
  v2 : BitVec 64
  v3 : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Initial SipHash state lanes derived from the 128-bit key `(k0, k1)`. -/
@[expose] def SipLanes.init (k0 k1 : BitVec 64) : SipLanes where
  v0 := k0 ^^^ 0x736f6d6570736575#64
  v1 := k1 ^^^ 0x646f72616e646f6d#64
  v2 := k0 ^^^ 0x6c7967656e657261#64
  v3 := k1 ^^^ 0x7465646279746573#64

/-- One SipHash ARX compression round (`SipRound`). -/
@[expose] def sipRound (s : SipLanes) : SipLanes :=
  let v0 := s.v0 + s.v1
  let v1 := s.v1.rotateLeft 13 ^^^ v0
  let v0 := v0.rotateLeft 32
  let v2 := s.v2 + s.v3
  let v3 := s.v3.rotateLeft 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := v3.rotateLeft 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := v1.rotateLeft 17 ^^^ v2
  let v2 := v2.rotateLeft 32
  { v0, v1, v2, v3 }

/-- Absorb a single 64-bit message word `m` using SipHash-1-3's `c = 1` compression round. -/
@[expose] def SipLanes.compressBlock (s : SipLanes) (m : BitVec 64) : SipLanes :=
  let s1 := sipRound { s with v3 := s.v3 ^^^ m }
  { s1 with v0 := s1.v0 ^^^ m }

/-! ## 2. Byte-Block Packing & Streaming State -/

/-- Pack `n ∈ {0..7}` little-endian bytes from the prefix of `bs` into a 64-bit word. -/
@[expose] def packShortLE (bs : List (BitVec 8)) (n : Nat) : BitVec 64 :=
  if n = 0 then 0#64
  else if n = 1 then (bs[0]?.getD 0#8).setWidth 64
  else if n = 2 then (word16OfBytesLE bs 0).setWidth 64
  else if n = 3 then
    (((bs[2]?.getD 0#8).setWidth 64) <<< 16) ||| (word16OfBytesLE bs 0).setWidth 64
  else if n = 4 then (word32OfBytesLE bs 0).setWidth 64
  else if n = 5 then
    (((bs[4]?.getD 0#8).setWidth 64) <<< 32) ||| (word32OfBytesLE bs 0).setWidth 64
  else if n = 6 then
    (((word16OfBytesLE bs 4).setWidth 64) <<< 32) ||| (word32OfBytesLE bs 0).setWidth 64
  else
    (((bs[6]?.getD 0#8).setWidth 64) <<< 48) |||
      ((((word16OfBytesLE bs 4).setWidth 64) <<< 32) ||| (word32OfBytesLE bs 0).setWidth 64)

/-- Absorb `count` consecutive 8-byte little-endian words from `bs` starting at byte offset `off`. -/
@[expose] def compressBlocks (lanes : SipLanes) (bs : List (BitVec 8)) (off : Nat) : Nat → SipLanes
  | 0 => lanes
  | k + 1 => compressBlocks (lanes.compressBlock (word64OfBytesLE bs off)) bs (off + 8) k

@[simp] theorem compressBlocks_zero (lanes : SipLanes) (bs : List (BitVec 8)) (off : Nat) :
    compressBlocks lanes bs off 0 = lanes := rfl

@[simp] theorem compressBlocks_succ (lanes : SipLanes) (bs : List (BitVec 8)) (off k : Nat) :
    compressBlocks lanes bs off (k + 1) =
      compressBlocks (lanes.compressBlock (word64OfBytesLE bs off)) bs (off + 8) k := rfl

/-- Architectural streaming state of `core::hash::sip::Hasher<Sip13Rounds>`. -/
structure SipState13 where
  lanes : SipLanes
  k0 : BitVec 64
  k1 : BitVec 64
  length : BitVec 64
  tail : BitVec 64
  ntail : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Fresh `SipState13` initialized with keys `(k0, k1)`. -/
@[expose] def SipState13.init (k0 k1 : BitVec 64) : SipState13 where
  lanes := SipLanes.init k0 k1
  k0 := k0
  k1 := k1
  length := 0#64
  tail := 0#64
  ntail := 0

/-- Pure byte-slice absorption matching `core::hash::sip::Hasher::<Sip13Rounds>::write`. -/
@[expose] def sipWrite (st : SipState13) (bs : List (BitVec 8)) : SipState13 :=
  let len' := st.length + BitVec.ofNat 64 bs.length
  if st.ntail = 0 then
    let nblocks := bs.length / 8
    let left := bs.length % 8
    let lanes' := compressBlocks st.lanes bs 0 nblocks
    let tail' := packShortLE (bs.drop (8 * nblocks)) left
    { st with lanes := lanes', length := len', tail := tail', ntail := left }
  else
    let needed := 8 - st.ntail
    let fill := min needed bs.length
    let word := st.tail ||| ((packShortLE bs fill) <<< ((st.ntail % 8) * 8))
    if bs.length < needed then
      { st with length := len', tail := word, ntail := st.ntail + bs.length }
    else
      let rem := bs.length - needed
      let nblocks := rem / 8
      let left := rem % 8
      let lanes1 := st.lanes.compressBlock word
      let lanes2 := compressBlocks lanes1 bs needed nblocks
      let tail' := packShortLE (bs.drop (needed + 8 * nblocks)) left
      { st with lanes := lanes2, length := len', tail := tail', ntail := left }

/-- Finalize a `SipState13` into its 64-bit SipHash-1-3 digest (`Hasher::finish`). -/
@[expose] def sipFinish (st : SipState13) : BitVec 64 :=
  let b := (st.length <<< 56) ||| st.tail
  let s1 := st.lanes.compressBlock b
  let s2 : SipLanes := { s1 with v2 := s1.v2 ^^^ 0xff#64 }
  let s3 := sipRound (sipRound (sipRound s2))
  s3.v0 ^^^ s3.v1 ^^^ s3.v2 ^^^ s3.v3

/-- One-shot SipHash-1-3 digest of raw bytes `bs` under keys `(k0, k1)`. -/
@[expose] def sipHash13Bytes (k0 k1 : BitVec 64) (bs : List (BitVec 8)) : BitVec 64 :=
  sipFinish (sipWrite (SipState13.init k0 k1) bs)

/-- One-shot SipHash-1-3 digest of a UTF-8 string's bytes `bs` matching Rust `<str as Hash>::hash`
    (`write(bs)` followed by the `0xff` delimiter byte `write([0xff])`). -/
@[expose] def sipHash13Str (k0 k1 : BitVec 64) (bs : List (BitVec 8)) : BitVec 64 :=
  sipFinish (sipWrite (sipWrite (SipState13.init k0 k1) bs) [0xff#8])

/-! ## 3. Core Pure Properties of `sipWrite` & `sipHash13Str` -/

theorem sipWrite_ntail_lt (st : SipState13) (bs : List (BitVec 8)) (hnt : st.ntail < 8) :
    (sipWrite st bs).ntail < 8 := by
  dsimp only [sipWrite]
  split
  · exact Nat.mod_lt _ (by decide)
  · split
    · dsimp only; omega
    · exact Nat.mod_lt _ (by decide)

theorem sipWrite_nil (st : SipState13) (hnt : st.ntail < 8)
    (hzero : st.ntail = 0 → st.tail = 0#64) :
    sipWrite st [] = st := by
  rcases st with ⟨lanes, k0, k1, length, tail, ntail⟩
  dsimp only [sipWrite] at hnt hzero ⊢
  have hlen : length + BitVec.ofNat 64 0 = length := by bv_omega
  split
  · rename_i h0
    have htail : tail = 0#64 := hzero h0
    simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, compressBlocks_zero,
      List.drop_nil, packShortLE, ite_true, hlen, h0, htail]
  · rename_i hne
    have hlt : 0 < 8 - ntail := by omega
    simp only [List.length_nil, hlt, ite_true, Nat.min_zero, packShortLE,
      BitVec.zero_shiftLeft, BitVec.or_zero, Nat.add_zero, hlen]

private theorem shl_byte_getLsbD (b : BitVec 8) (k : Nat) (_hk : k < 8) {i : Nat} (hi : i < 64) :
    ((b.setWidth 64) <<< (8 * k)).getLsbD i =
      if i / 8 = k then b.getLsbD (i % 8) else false := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hq : i / 8 = k
  · have hge : ¬ (i < 8 * k) := by omega
    have hsub : i - 8 * k = i % 8 := by omega
    simp [hi, hq, hge, hsub, show i % 8 < 64 by omega]
  · by_cases hlt : i < 8 * k
    · simp [hq, hlt]
    · have hge8 : 8 ≤ i - 8 * k := by omega
      simp [hq, hlt, BitVec.getLsbD_of_ge b _ hge8]

private theorem word16OfBytesLE_setWidth64_getLsbD (bs : List (BitVec 8)) (off : Nat)
    {i : Nat} (hi : i < 64) :
    ((word16OfBytesLE bs off).setWidth 64).getLsbD i =
      if i / 8 < 2 then (bs[off + i / 8]?.getD 0#8).getLsbD (i % 8) else false := by
  simp only [word16OfBytesLE, List.getD_eq_getElem?_getD,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h0 : i / 8 = 0
  · rw [ite_eq_left (show i < 8 by omega), ite_eq_left (show i / 8 < 2 by omega), h0, Nat.add_zero,
        show i % 8 = i by omega]
  · by_cases h1 : i / 8 = 1
    · rw [ite_eq_right (show ¬ (i < 8) by omega), ite_eq_left (show i / 8 < 2 by omega), h1,
          show i - 8 = i % 8 by omega]
    · have hge : 8 ≤ i - 8 := by omega
      rw [ite_eq_right (show ¬ (i < 8) by omega), ite_eq_right (show ¬ (i / 8 < 2) by omega),
          BitVec.getLsbD_of_ge _ _ hge]

private theorem word32OfBytesLE_setWidth64_getLsbD (bs : List (BitVec 8)) (off : Nat)
    {i : Nat} (hi : i < 64) :
    ((word32OfBytesLE bs off).setWidth 64).getLsbD i =
      if i / 8 < 4 then (bs[off + i / 8]?.getD 0#8).getLsbD (i % 8) else false := by
  simp only [word32OfBytesLE, List.getD_eq_getElem?_getD,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h0 : i / 8 = 0
  · rw [ite_eq_left (show i < 8 by omega), ite_eq_left (show i / 8 < 4 by omega), h0, Nat.add_zero,
        show i % 8 = i by omega]
  · by_cases h1 : i / 8 = 1
    · rw [ite_eq_right (show ¬ (i < 8) by omega), ite_eq_left (show i - 8 < 8 by omega),
          ite_eq_left (show i / 8 < 4 by omega), h1, show i - 8 = i % 8 by omega]
    · by_cases h2 : i / 8 = 2
      · rw [ite_eq_right (show ¬ (i < 8) by omega), ite_eq_right (show ¬ (i - 8 < 8) by omega),
            ite_eq_left (show i - 8 - 8 < 8 by omega), ite_eq_left (show i / 8 < 4 by omega), h2,
            show i - 8 - 8 = i % 8 by omega]
      · by_cases h3 : i / 8 = 3
        · rw [ite_eq_right (show ¬ (i < 8) by omega), ite_eq_right (show ¬ (i - 8 < 8) by omega),
              ite_eq_right (show ¬ (i - 8 - 8 < 8) by omega), ite_eq_left (show i / 8 < 4 by omega), h3,
              show i - 8 - 8 - 8 = i % 8 by omega]
        · have hge : 8 ≤ i - 8 - 8 - 8 := by omega
          rw [ite_eq_right (show ¬ (i < 8) by omega), ite_eq_right (show ¬ (i - 8 < 8) by omega),
              ite_eq_right (show ¬ (i - 8 - 8 < 8) by omega), ite_eq_right (show ¬ (i / 8 < 4) by omega),
              BitVec.getLsbD_of_ge _ _ hge]

private theorem word64OfBytesLE_getLsbD (bs : List (BitVec 8)) (off i : Nat) (hi : i < 64) :
    (word64OfBytesLE bs off).getLsbD i = (bs[off + i / 8]?.getD 0#8).getLsbD (i % 8) := by
  simp only [word64OfBytesLE, BitVec.getLsbD_append]
  have hw32 (o j : Nat) (hj : j < 32) :
      (word32OfBytesLE bs o).getLsbD j = (bs[o + j / 8]?.getD 0#8).getLsbD (j % 8) := by
    have h := word32OfBytesLE_setWidth64_getLsbD bs o (show j < 64 by omega)
    rw [BitVec.getLsbD_setWidth] at h
    simpa [show j < 64 by omega, show j / 8 < 4 by omega] using h
  by_cases hlt32 : i < 32
  · rw [ite_eq_left hlt32]; exact hw32 off i hlt32
  · rw [ite_eq_right hlt32, hw32 (off + 4) (i - 32) (by omega),
        show off + 4 + (i - 32) / 8 = off + i / 8 by omega, show (i - 32) % 8 = i % 8 by omega]

private theorem packShortLE_getLsbD (bs : List (BitVec 8)) (n : Nat) (hn : n < 8)
    (i : Nat) (hi : i < 64) :
    (packShortLE bs n).getLsbD i =
      if i / 8 < n then (bs[i / 8]?.getD 0#8).getLsbD (i % 8) else false := by
  have h16_shl (off : Nat) :
      (((word16OfBytesLE bs off).setWidth 64) <<< 32).getLsbD i =
        if 4 ≤ i / 8 ∧ i / 8 < 6 then (bs[off + (i / 8 - 4)]?.getD 0#8).getLsbD (i % 8)
        else false := by
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt32 : i < 32
    · simp [hlt32, show ¬ (4 ≤ i / 8 ∧ i / 8 < 6) by omega]
    · rw [word16OfBytesLE_setWidth64_getLsbD bs off (by omega)]
      by_cases hlt6 : i / 8 < 6
      · have hge4 : 4 ≤ i / 8 := by omega
        have hidx : (i - 32) / 8 = i / 8 - 4 := by omega
        have hmod : (i - 32) % 8 = i % 8 := by omega
        simp [hi, hlt32, hge4, hlt6, hidx, hmod, show i / 8 - 4 < 2 by omega]
      · have hnlt2 : ¬ ((i - 32) / 8 < 2) := by omega
        simp [hlt32, hlt6, hnlt2]
  have h0_eq : ∀ b : BitVec 8, (b.setWidth 64).getLsbD i =
      if i / 8 = 0 then b.getLsbD (i % 8) else false := by
    intro b; simpa using shl_byte_getLsbD b 0 (by decide) hi
  have h2_eq : ∀ b : BitVec 8, ((b.setWidth 64) <<< 16).getLsbD i =
      if i / 8 = 2 then b.getLsbD (i % 8) else false := fun b =>
    shl_byte_getLsbD b 2 (by decide) hi
  have h4_eq : ∀ b : BitVec 8, ((b.setWidth 64) <<< 32).getLsbD i =
      if i / 8 = 4 then b.getLsbD (i % 8) else false := fun b =>
    shl_byte_getLsbD b 4 (by decide) hi
  have h6_eq : ∀ b : BitVec 8, ((b.setWidth 64) <<< 48).getLsbD i =
      if i / 8 = 6 then b.getLsbD (i % 8) else false := fun b =>
    shl_byte_getLsbD b 6 (by decide) hi
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [packShortLE]
  · simp only [packShortLE, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, h0_eq]
    by_cases h0 : i / 8 = 0
    · simp [h0]
    · simp [h0, show ¬ (i / 8 < 1) by omega]
  · simp only [packShortLE, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      ite_false, ite_true, word16OfBytesLE_setWidth64_getLsbD bs 0 hi, Nat.zero_add]
  · simp only [packShortLE, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, ite_false, ite_true, BitVec.getLsbD_or,
      h2_eq, word16OfBytesLE_setWidth64_getLsbD bs 0 hi, Nat.zero_add]
    by_cases h2 : i / 8 = 2
    · simp [h2]
    · by_cases hlt2 : i / 8 < 2
      · simp [h2, hlt2, show i / 8 < 3 by omega]
      · simp [h2, hlt2, show ¬ (i / 8 < 3) by omega]
  · simp only [packShortLE, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
      show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ite_false, ite_true,
      word32OfBytesLE_setWidth64_getLsbD bs 0 hi, Nat.zero_add]
  · simp only [packShortLE, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide,
      show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide,
      ite_false, ite_true, BitVec.getLsbD_or, h4_eq,
      word32OfBytesLE_setWidth64_getLsbD bs 0 hi, Nat.zero_add]
    by_cases h4 : i / 8 = 4
    · simp [h4]
    · by_cases hlt4 : i / 8 < 4
      · simp [h4, hlt4, show i / 8 < 5 by omega]
      · simp [h4, hlt4, show ¬ (i / 8 < 5) by omega]
  · simp only [packShortLE, show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide,
      show (6 : Nat) ≠ 2 by decide, show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide,
      show (6 : Nat) ≠ 5 by decide, ite_false, ite_true, BitVec.getLsbD_or, h16_shl 4,
      word32OfBytesLE_setWidth64_getLsbD bs 0 hi, Nat.zero_add]
    by_cases hlt4 : i / 8 < 4
    · simp [hlt4, show ¬ (4 ≤ i / 8) by omega, show i / 8 < 6 by omega]
    · by_cases hlt6 : i / 8 < 6
      · have hge4 : 4 ≤ i / 8 := by omega
        have hidx : 4 + (i / 8 - 4) = i / 8 := by omega
        simp [hlt4, hlt6, hge4, hidx]
      · simp [hlt4, hlt6]
  · simp only [packShortLE, show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide,
      show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide,
      show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 6 by decide, ite_false,
      BitVec.getLsbD_or, h6_eq, h16_shl 4,
      word32OfBytesLE_setWidth64_getLsbD bs 0 hi, Nat.zero_add]
    by_cases h6 : i / 8 = 6
    · simp [h6]
    · by_cases hlt4 : i / 8 < 4
      · simp [h6, hlt4, show ¬ (4 ≤ i / 8) by omega, show i / 8 < 7 by omega]
      · by_cases hlt6 : i / 8 < 6
        · have hge4 : 4 ≤ i / 8 := by omega
          have hidx : 4 + (i / 8 - 4) = i / 8 := by omega
          simp [h6, hlt4, hlt6, hge4, hidx, show i / 8 < 7 by omega]
        · simp [h6, hlt4, hlt6, show ¬ (i / 8 < 7) by omega]

private theorem compressBlocks_append_right (lanes : SipLanes) (bs xs : List (BitVec 8)) :
    ∀ (k off : Nat), off + 8 * k ≤ bs.length →
      compressBlocks lanes (bs ++ xs) off k = compressBlocks lanes bs off k
  | 0, _, _ => rfl
  | k + 1, off, hle => by
    simp only [compressBlocks_succ]
    have hw : word64OfBytesLE (bs ++ xs) off = word64OfBytesLE bs off := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [word64OfBytesLE_getLsbD (bs ++ xs) off i hi, word64OfBytesLE_getLsbD bs off i hi,
          List.getElem?_append_left (by omega)]
    rw [hw]
    exact compressBlocks_append_right _ bs xs k (off + 8) (by omega)

private theorem compressBlocks_add (lanes : SipLanes) (bs : List (BitVec 8)) (off a b : Nat) :
    compressBlocks lanes bs off (a + b) =
      compressBlocks (compressBlocks lanes bs off a) bs (off + 8 * a) b := by
  induction a generalizing lanes off with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, compressBlocks_succ, compressBlocks_succ, ih]
    congr 1; omega

/-- Appending the `0xff` string delimiter via a second `sipWrite` matches hashing `bs ++ [0xff#8]`
    in a single `sipWrite` call. -/
theorem sipHash13Str_eq_bytes_append_ff (k0 k1 : BitVec 64) (bs : List (BitVec 8)) :
    sipHash13Str k0 k1 bs = sipHash13Bytes k0 k1 (bs ++ [0xff#8]) := by
  dsimp only [sipHash13Str, sipHash13Bytes]
  congr 1
  dsimp only [sipWrite, SipState13.init]
  simp only [ite_true, List.length_append, List.length_singleton]
  have hlen_eq :
      0#64 + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 1 =
        0#64 + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  have hcb_prefix :
      compressBlocks (SipLanes.init k0 k1) (bs ++ [0xff#8]) 0 (bs.length / 8) =
        compressBlocks (SipLanes.init k0 k1) bs 0 (bs.length / 8) :=
    compressBlocks_append_right _ bs [0xff#8] (bs.length / 8) 0 (by omega)
  by_cases hmod0 : bs.length % 8 = 0
  · simp only [hmod0, ite_true]
    have hdiv : (bs.length + 1) / 8 = bs.length / 8 := by omega
    have hrem : (bs.length + 1) % 8 = 1 := by omega
    have hdrop : (bs ++ [0xff#8]).drop (8 * (bs.length / 8)) = [0xff#8] := by
      rw [List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append]
    simp only [hdiv, hrem, hcb_prefix, hdrop, hlen_eq,
      show (1 : Nat) / 8 = 0 by decide, show (1 : Nat) % 8 = 1 by decide,
      Nat.mul_zero, List.drop_zero, compressBlocks_zero]
  · simp only [hmod0, ite_false]
    by_cases hmod7 : bs.length % 8 = 7
    · have hnotlt : ¬ (1 < 8 - bs.length % 8) := by omega
      have hdiv : (bs.length + 1) / 8 = bs.length / 8 + 1 := by omega
      have hrem : (bs.length + 1) % 8 = 0 := by omega
      have hmin : min (8 - bs.length % 8) 1 = 1 := by omega
      have hrem0 : 1 - (8 - bs.length % 8) = 0 := by omega
      simp only [hnotlt, ite_false, hdiv, hrem, hmin, hrem0, hlen_eq,
        Nat.zero_div, Nat.zero_mod, compressBlocks_zero]
      have hp0 (xs : List (BitVec 8)) : packShortLE xs 0 = 0#64 := rfl
      rw [hp0, hp0, compressBlocks_add, hcb_prefix, compressBlocks_succ, compressBlocks_zero, Nat.zero_add]
      simp only [SipState13.mk.injEq, and_true]
      refine congrArg (SipLanes.compressBlock _) ?_
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          packShortLE_getLsbD _ (bs.length % 8) (by omega) i hi,
          packShortLE_getLsbD _ 1 (by decide) (i - bs.length % 8 % 8 * 8) (by omega),
          word64OfBytesLE_getLsbD _ (8 * (bs.length / 8)) i hi]
      have hsh : bs.length % 8 % 8 * 8 = 56 := by omega
      rw [hsh]
      by_cases hi56 : i < 56
      · have hq : i / 8 < bs.length % 8 := by omega
        have hlt_bs : 8 * (bs.length / 8) + i / 8 < bs.length := by omega
        simp [hi, hq, hi56, List.getElem?_append_left hlt_bs]
      · have hq : ¬ (i / 8 < bs.length % 8) := by omega
        have hq' : (i - 56) / 8 = 0 := by omega
        have hmod' : (i - 56) % 8 = i % 8 := by omega
        have heq_idx : 8 * (bs.length / 8) + i / 8 = bs.length := by omega
        simp [hi, hq, hi56, hq', hmod', heq_idx]
    · have hlt : 1 < 8 - bs.length % 8 := by omega
      have hdiv : (bs.length + 1) / 8 = bs.length / 8 := by omega
      have hrem : (bs.length + 1) % 8 = bs.length % 8 + 1 := by omega
      have hmin : min (8 - bs.length % 8) 1 = 1 := by omega
      simp only [hlt, ite_true, hdiv, hrem, hmin, hcb_prefix, hlen_eq,
        SipState13.mk.injEq, true_and, and_true]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          packShortLE_getLsbD _ (bs.length % 8) (by omega) i hi,
          packShortLE_getLsbD _ 1 (by decide) (i - bs.length % 8 % 8 * 8) (by omega),
          packShortLE_getLsbD _ (bs.length % 8 + 1) (by omega) i hi]
      have hsh : bs.length % 8 % 8 * 8 = 8 * (bs.length % 8) := by
        rw [Nat.mod_eq_of_lt (by omega : bs.length % 8 < 8), Nat.mul_comm]
      rw [hsh]
      by_cases h1 : i / 8 < bs.length % 8
      · have h2 : i / 8 < bs.length % 8 + 1 := by omega
        have h3 : i < 8 * (bs.length % 8) := by omega
        have hlt_bs : 8 * (bs.length / 8) + i / 8 < bs.length := by omega
        simp [hi, h1, h2, h3, List.getElem?_append_left hlt_bs]
      · by_cases h2 : i / 8 = bs.length % 8
        · have h3 : ¬ (i < 8 * (bs.length % 8)) := by omega
          have h4 : (i - 8 * (bs.length % 8)) / 8 = 0 := by omega
          have h5 : (i - 8 * (bs.length % 8)) % 8 = i % 8 := by omega
          have h6 : i / 8 < bs.length % 8 + 1 := by omega
          have heq_idx : 8 * (bs.length / 8) + i / 8 = bs.length := by omega
          simp [hi, h1, h6, h3, h4, h5, heq_idx]
        · have h3 : ¬ (i / 8 < bs.length % 8 + 1) := by omega
          have h4 : ¬ ((i - 8 * (bs.length % 8)) / 8 < 1) := by omega
          simp [hi, h1, h3, h4]

/-! ## 4. Hardware Rotation, `EXTR`, & ARX Round Bridges -/

private theorem rotateRight_eq_rotateLeft_64 (x : BitVec 64) (r l : Nat)
    (hr : r < 64) (hl : l < 64) (hsubr : 64 - r = l) (hsubl : 64 - l = r) :
    x.rotateRight r = x.rotateLeft l := by
  rw [BitVec.rotateRight_eq_rotateRightAux_of_lt hr, BitVec.rotateLeft_eq_rotateLeftAux_of_lt hl]
  unfold BitVec.rotateRightAux BitVec.rotateLeftAux
  rw [hsubr, hsubl, BitVec.or_comm]

private theorem extr_eq_rotateLeft_64 (x : BitVec 64) (r l : Nat)
    (hl : l < 64) (hrl : r + l = 64) :
    BitVec.setWidth 64 ((x ++ x) >>> r) = x.rotateLeft l := by
  rw [BitVec.rotateLeft_eq_rotateLeftAux_of_lt hl]; unfold BitVec.rotateLeftAux
  rw [show 64 - l = r by omega]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hlt : i < l
  · simp [hlt, show r + i < 64 by omega]
  · simp [hlt, show ¬ (r + i < 64) by omega, show r + i - 64 = i - l by omega,
      BitVec.getLsbD_of_ge x (r + i) (by omega)]

private theorem ror47_eq (x : BitVec 64) : x.rotateRight 47 = x.rotateLeft 17 :=
  rotateRight_eq_rotateLeft_64 x 47 17 (by decide) (by decide) rfl rfl
private theorem ror32_eq (x : BitVec 64) : x.rotateRight 32 = x.rotateLeft 32 :=
  rotateRight_eq_rotateLeft_64 x 32 32 (by decide) (by decide) rfl rfl
private theorem extr32_eq (x : BitVec 64) : BitVec.setWidth 64 ((x ++ x) >>> 32) = x.rotateLeft 32 :=
  extr_eq_rotateLeft_64 x 32 32 (by decide) rfl
private theorem extr43_eq (x : BitVec 64) : BitVec.setWidth 64 ((x ++ x) >>> 43) = x.rotateLeft 21 :=
  extr_eq_rotateLeft_64 x 43 21 (by decide) rfl
private theorem eor_ror51 (a b : BitVec 64) : a ^^^ b.rotateRight 51 = b.rotateLeft 13 ^^^ a := by
  rw [rotateRight_eq_rotateLeft_64 b 51 13 (by decide) (by decide) rfl rfl, BitVec.xor_comm]
private theorem eor_ror48 (a b : BitVec 64) : a ^^^ b.rotateRight 48 = b.rotateLeft 16 ^^^ a := by
  rw [rotateRight_eq_rotateLeft_64 b 48 16 (by decide) (by decide) rfl rfl, BitVec.xor_comm]
private theorem eor_ror47 (a b : BitVec 64) : a ^^^ b.rotateRight 47 = b.rotateLeft 17 ^^^ a := by
  rw [ror47_eq, BitVec.xor_comm]
private theorem eor_ror43 (a b : BitVec 64) : a ^^^ b.rotateRight 43 = b.rotateLeft 21 ^^^ a := by
  rw [rotateRight_eq_rotateLeft_64 b 43 21 (by decide) (by decide) rfl rfl, BitVec.xor_comm]

private theorem xor_lanes_fold (dv0 r1 w2 r2 r3 : BitVec 64) :
    ((dv0 ^^^ (r1 ^^^ w2)) ^^^ r2) ^^^ (r3 ^^^ dv0) = ((r3 ^^^ r1) ^^^ r2) ^^^ w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]; grind

/-- Hardware AArch64 instruction order for `SipLanes.compressBlock` inside `Sip13Rounds::write`. -/
theorem sip_hw_write_block_eq (lanes : SipLanes) (m : BitVec 64) :
    let u0 := lanes.v1 + lanes.v0
    let u1 := u0 ^^^ lanes.v1.rotateRight 51
    let u0r := BitVec.setWidth 64 ((u0 ++ u0) >>> 32)
    let v3m := lanes.v3 ^^^ m
    let u2 := lanes.v2 + v3m
    let u3 := u2 ^^^ v3m.rotateRight 48
    let w2 := u2 + u1
    let v1' := w2 ^^^ u1.rotateRight 47
    let v2' := BitVec.setWidth 64 ((w2 ++ w2) >>> 32)
    let w0 := u3 + u0r
    let v3' := w0 ^^^ u3.rotateRight 43
    let v0' := w0 ^^^ m
    ({ v0 := v0', v1 := v1', v2 := v2', v3 := v3' } : SipLanes) = lanes.compressBlock m := by
  dsimp only [SipLanes.compressBlock, sipRound]
  simp only [eor_ror51, eor_ror48, eor_ror47, eor_ror43, extr32_eq]
  rw [BitVec.add_comm lanes.v1 lanes.v0,
      BitVec.add_comm ((lanes.v3 ^^^ m).rotateLeft 16 ^^^ (lanes.v2 + (lanes.v3 ^^^ m)))]

/-- Hardware AArch64 finalization absorption + `v2 ^= 0xff` step inside `RandomState::hash_one`. -/
theorem sip_hw_fin_r0_lanes {lanes s2 : SipLanes} {len tail : BitVec 64}
    (hs2 : (let s1 := lanes.compressBlock ((len <<< 56) ||| tail);
            { s1 with v2 := s1.v2 ^^^ 0xff#64 }) = s2) :
    let b' := tail ||| (len <<< 56)
    let v3m := b' ^^^ lanes.v3
    let u0 := lanes.v1 + lanes.v0
    let u2 := v3m + lanes.v2
    let u1 := u0 ^^^ lanes.v1.rotateRight 51
    let u3 := u2 ^^^ v3m.rotateRight 48
    let u0r := BitVec.setWidth 64 ((u0 ++ u0) >>> 32)
    let w2 := u2 + u1
    let w0 := u3 + u0r
    let s1_v2 := BitVec.setWidth 64 ((w2 ++ w2) >>> 32)
    w0 ^^^ b' = s2.v0 ∧ w2 ^^^ u1.rotateRight 47 = s2.v1 ∧
    s1_v2 ^^^ 0xff#64 = s2.v2 ∧ w0 ^^^ u3.rotateRight 43 = s2.v3 := by
  subst hs2; dsimp only [SipLanes.compressBlock, sipRound]
  simp only [eor_ror51, eor_ror48, eor_ror47, eor_ror43, extr32_eq]
  rw [BitVec.or_comm tail (len <<< 56)]; generalize (len <<< 56) ||| tail = b
  rw [BitVec.xor_comm b lanes.v3, BitVec.add_comm lanes.v1 lanes.v0,
      BitVec.add_comm (lanes.v3 ^^^ b) lanes.v2,
      BitVec.add_comm ((lanes.v3 ^^^ b).rotateLeft 16 ^^^ (lanes.v2 + (lanes.v3 ^^^ b)))]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Hardware AArch64 finalization round 1 (`d1 = sipRound s2`). -/
theorem sip_hw_fin_r1_lanes {s2 d1 : SipLanes} (hd1 : sipRound s2 = d1) :
    let u0 := s2.v0 + s2.v1
    let u2 := s2.v3 + s2.v2
    let u1 := u0 ^^^ s2.v1.rotateRight 51
    let u0r := BitVec.setWidth 64 ((u0 ++ u0) >>> 32)
    let u3 := u2 ^^^ s2.v3.rotateRight 48
    let w2 := u1 + u2
    let w0 := u3 + u0r
    w0 = d1.v0 ∧ w2 ^^^ u1.rotateRight 47 = d1.v1 ∧
    BitVec.setWidth 64 ((w2 ++ w2) >>> 32) = d1.v2 ∧ d1.v0 ^^^ u3.rotateRight 43 = d1.v3 := by
  subst hd1; dsimp only [sipRound]
  simp only [eor_ror51, eor_ror48, eor_ror47, eor_ror43, extr32_eq]
  rw [BitVec.add_comm s2.v3 s2.v2,
      BitVec.add_comm (s2.v1.rotateLeft 13 ^^^ (s2.v0 + s2.v1)) (s2.v2 + s2.v3),
      BitVec.add_comm (s2.v3.rotateLeft 16 ^^^ (s2.v2 + s2.v3))]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Hardware AArch64 finalization round 2 (`d2 = sipRound d1`). -/
theorem sip_hw_fin_r2_lanes {d1 d2 : SipLanes} (hd2 : sipRound d1 = d2) :
    let u0 := d1.v1 + d1.v0
    let u2 := d1.v3 + d1.v2
    let u1 := u0 ^^^ d1.v1.rotateRight 51
    let u0r := BitVec.setWidth 64 ((u0 ++ u0) >>> 32)
    let u3 := u2 ^^^ d1.v3.rotateRight 48
    let w2 := u1 + u2
    let w0 := u3 + u0r
    w0 = d2.v0 ∧ w2 ^^^ u1.rotateRight 47 = d2.v1 ∧
    BitVec.setWidth 64 ((w2 ++ w2) >>> 32) = d2.v2 ∧ d2.v0 ^^^ u3.rotateRight 43 = d2.v3 := by
  have h := sip_hw_fin_r1_lanes hd2
  simpa only [BitVec.add_comm d1.v1 d1.v0] using h

/-- Hardware AArch64 finalization round 3 + XOR fold (`v0 ^^^ v1 ^^^ v2 ^^^ v3`, cancelling `v0`). -/
theorem sip_hw_fin_r3_xor_eq (s : SipLanes) :
    let u0 := s.v1 + s.v0
    let u2 := s.v3 + s.v2
    let u1 := u0 ^^^ s.v1.rotateRight 51
    let u3 := u2 ^^^ s.v3.rotateRight 48
    let r3 := BitVec.setWidth 64 ((u3 ++ u3) >>> 43)
    let x := r3 ^^^ u1.rotateRight 47
    let w2 := u1 + u2
    let y := x ^^^ w2.rotateRight 32
    y ^^^ w2 = let d := sipRound s; d.v0 ^^^ d.v1 ^^^ d.v2 ^^^ d.v3 := by
  dsimp only [sipRound]; rw [xor_lanes_fold]
  simp only [eor_ror51, eor_ror48, extr43_eq, ror47_eq, ror32_eq]
  rw [BitVec.add_comm s.v1 s.v0, BitVec.add_comm s.v3 s.v2,
      BitVec.add_comm (s.v1.rotateLeft 13 ^^^ (s.v0 + s.v1)) (s.v2 + s.v3)]

/-- Reading an 8-byte slice at `off` yields the same 64-bit little-endian word as indexing at `off`. -/
theorem sip_word64OfBytesLE_readSlice_eight (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (readSlice bs off 8) 0 = word64OfBytesLE bs off := by
  rw [readSlice]; simp only [word64OfBytesLE, word32OfBytesLE]
  have hg (j : Nat) (hj : j < 8) : ((bs.drop off).take 8).getD j 0#8 = bs.getD (off + j) 0#8 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hj, List.getElem?_drop]
  simp only [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
    hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
  simp [Nat.add_assoc]

/-- Shift count produced by `UBFIZ X11, X9, #3, #3` for `nt < 8`. -/
theorem sip_ubfiz_shift_eq (nt : Nat) (hnt : nt < 8) :
    (((BitVec.ofNat 64 nt &&& BitVec.ofNat 64 (Nat.shiftLeft 1 3 - 1)) <<< 3).toNat % 64) =
      (nt % 8) * 8 :=
  (show ∀ j : Fin 8,
    (((BitVec.ofNat 64 j.val &&& BitVec.ofNat 64 (Nat.shiftLeft 1 3 - 1)) <<< 3).toNat % 64) =
      (j.val % 8) * 8 by decide) ⟨nt, hnt⟩

/-- Masking a 64-bit length with `0xfffffffffffffff8` computes `8 * (rem / 8)`. -/
theorem sip_and_mask_align8 (rem : Nat) (hrem : rem < 2 ^ 64) :
    (BitVec.ofNat 64 rem) &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * (rem / 8)) := by
  have hsh : ∀ x : BitVec 64, x &&& 0xfffffffffffffff8#64 = (x >>> 3) <<< 3 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm := (show ∀ j : Fin 64,
      (0xfffffffffffffff8#64 : BitVec 64).getLsbD j.val = !decide (j.val < 3) by decide) ⟨i, hi⟩
    by_cases h3 : i < 3
    · simp [BitVec.getLsbD_and, hm, h3]
    · simp [hm, h3, hi, show 3 + (i - 3) = i by omega]
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  have hdiv : 8 * (rem / 8) ≤ rem := Nat.mul_div_le rem 8
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt (by omega : 8 * (rem / 8) < 2 ^ 64)]
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change ((rem / 8) * 8) % 2 ^ 64 = 8 * (rem / 8)
  rw [Nat.mul_comm (rem / 8) 8, Nat.mod_eq_of_lt (by omega)]

/-- Masking a 64-bit length with `0x7` computes `rem % 8`. -/
theorem sip_and_mask_mod8 (rem : Nat) (hrem : rem < 2 ^ 64) :
    (BitVec.ofNat 64 rem) &&& 0x7#64 = BitVec.ofNat 64 (rem % 8) := by
  apply BitVec.eq_of_toNat_eq
  have hlt8 : rem % 8 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [BitVec.toNat_and, show (0x7#64 : BitVec 64).toNat = 7 from rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt hlt8]
  exact Nat.and_two_pow_sub_one_eq_mod rem 3

end VerifiedLibraries.RustStd.Pure
