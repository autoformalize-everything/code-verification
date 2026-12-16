/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Data.Vector.Basic

/-!
# Byte-level AES-256-CBC with PKCS#7 padding

Defines byte-level AES-256-CBC encryption and decryption with strict PKCS#7 padding and unpadding,
and proves round-trip correctness (`cbcDecRaw_correct`) when the block-cipher inverse `D k`
inverts `E k`.
-/

public section

namespace ByteSpecs

/-! ## AES-256-CBC encryption and decryption with PKCS#7 padding -/

abbrev Block := BitVec 128

abbrev AesKey := BitVec 256

/-- CBC encryption of blocks under block function `f` from initial chaining value `prev`. -/
@[expose] def cbcEncrypt (f : Block → Block) (prev : Block) :
    {n : ℕ} → List.Vector Block n → List.Vector Block n
  | 0, _ => List.Vector.nil
  | _ + 1, P =>
    let c := f (P.head ^^^ prev)
    c ::ᵥ cbcEncrypt f c P.tail

abbrev Plain (ℓ : ℕ) := List.Vector (BitVec 8) ℓ

@[expose] def nBlocks (ℓ : ℕ) : ℕ := ℓ / 16 + 1

@[expose] def padLen (ℓ : ℕ) : ℕ := 16 - ℓ % 16

@[expose] def pkcs7Bytes {ℓ : ℕ} (m : Plain ℓ) : List (BitVec 8) :=
  m.toList ++ List.replicate (padLen ℓ) (BitVec.ofNat 8 (padLen ℓ))

/-- Packs up to 16 bytes into a little-endian 128-bit block (byte `j` at bits `8*j .. 8*j + 7`). -/
@[expose] def bytesToBlock (bs : List (BitVec 8)) : Block :=
  bs.foldr (fun b acc => (acc <<< 8) ||| b.zeroExtend 128) 0

/-- Splits `pkcs7Bytes m` into `nBlocks ℓ` 16-byte blocks. -/
@[expose] def pkcs7Blocks {ℓ : ℕ} (m : Plain ℓ) : List.Vector Block (nBlocks ℓ) :=
  List.Vector.ofFn fun i => bytesToBlock (((pkcs7Bytes m).drop (16 * i.val)).take 16)

/-- Unpacks a 128-bit block into 16 little-endian bytes; inverse of `bytesToBlock`. -/
@[expose] def blockToBytesLE (b : Block) : List (BitVec 8) :=
  List.ofFn fun j : Fin 16 => b.extractLsb' (8 * j.val) 8

/-- Splits `bs` into 16-byte blocks, dropping any trailing partial chunk. -/
@[expose] def chunks16 (bs : List (BitVec 8)) : List Block :=
  List.ofFn fun i : Fin (bs.length / 16) => bytesToBlock ((bs.drop (16 * i.val)).take 16)

/-- CBC decryption of blocks under inverse block function `g` from initial chaining value `prev`. -/
@[expose] def cbcDecryptBlocks (g : Block → Block) (prev : Block) : List Block → List Block
  | [] => []
  | c :: cs => (g c ^^^ prev) :: cbcDecryptBlocks g c cs

/-- Strict PKCS#7 unpadding: rejects unless the final byte `n` satisfies `1 ≤ n ≤ 16` and the
trailing `n` bytes all equal `n`. -/
@[expose] def pkcs7Unpad (bs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  match bs.getLast? with
  | none => none
  | some last =>
    let n := last.toNat
    if n = 0 ∨ 16 < n ∨ bs.length < n then none
    else if (bs.drop (bs.length - n)).all (· == last) then some (bs.take (bs.length - n))
    else none

/-- AES-256-CBC decryption with strict PKCS#7 unpadding, returning `none` if `ct` is empty, not
block-aligned, or has invalid padding. -/
@[expose] def cbcDecRaw (D : AesKey → Block → Block) (k : AesKey) (iv : Block)
    (ct : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if ct = [] ∨ ct.length % 16 ≠ 0 then none
  else pkcs7Unpad ((cbcDecryptBlocks (D k) iv (chunks16 ct)).flatMap blockToBytesLE)

/-! ## Round-trip correctness -/

private theorem bytesToBlock_getElem (bs : List (BitVec 8)) (i : ℕ) (hi : i < 128) :
    (bytesToBlock bs)[i] = if h : i / 8 < bs.length then bs[i / 8][i % 8] else false := by
  induction bs generalizing i with
  | nil => simp [bytesToBlock]
  | cons b bs ih =>
    change (bytesToBlock bs <<< 8 ||| b.zeroExtend 128)[i] = _
    simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.zeroExtend_eq_setWidth,
      BitVec.getElem_setWidth, List.length_cons]
    by_cases h8 : i < 8
    · simp [h8, show i / 8 = 0 by omega, show i % 8 = i by omega]
    · simp [h8, show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega,
        ih (i - 8) (by omega), BitVec.getLsbD_of_ge b i (by omega)]

theorem bytesToBlock_blockToBytesLE (b : Block) : bytesToBlock (blockToBytesLE b) = b := by
  ext i hi
  rw [bytesToBlock_getElem _ i hi]
  have hlt : i / 8 < 16 := by omega
  simp only [blockToBytesLE, List.length_ofFn, hlt, ↓reduceDIte, List.getElem_ofFn,
    BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (show 8 * (i / 8) + i % 8 < 128 by omega)]
  congr 1; omega

theorem blockToBytesLE_bytesToBlock (bs : List (BitVec 8)) (h : bs.length = 16) :
    blockToBytesLE (bytesToBlock bs) = bs := by
  refine List.ext_getElem (by simp [blockToBytesLE, h]) fun j _ h2 => ?_
  simp only [blockToBytesLE, List.getElem_ofFn]
  ext k hk
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega),
    bytesToBlock_getElem bs (8 * j + k) (by omega)]
  simp [show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega, h2]

theorem length_flatMap_blockToBytesLE (cs : List Block) :
    (cs.flatMap blockToBytesLE).length = 16 * cs.length := by
  induction cs with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, blockToBytesLE, ih]; omega

private theorem drop_take_flatMap_blockToBytesLE : ∀ (cs : List Block) (i : ℕ) (hi : i < cs.length),
    ((cs.flatMap blockToBytesLE).drop (16 * i)).take 16 = blockToBytesLE cs[i]
  | [], _, hi => by simp at hi
  | c :: _, 0, _ => by simp [List.flatMap_cons, blockToBytesLE]
  | c :: cs, i + 1, hi => by
    simp only [List.flatMap_cons, List.getElem_cons_succ, List.drop_append]
    have hl : (blockToBytesLE c).length = 16 := by simp [blockToBytesLE]
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 16 * (i + 1) - (blockToBytesLE c).length = 16 * i by omega]
    exact drop_take_flatMap_blockToBytesLE cs i (by simpa using hi)

theorem chunks16_flatMap (cs : List Block) : chunks16 (cs.flatMap blockToBytesLE) = cs := by
  refine List.ext_getElem
    (by simp only [chunks16, List.length_ofFn, length_flatMap_blockToBytesLE]; omega) fun i _ h2 => ?_
  simp only [chunks16, List.getElem_ofFn, drop_take_flatMap_blockToBytesLE cs i h2,
    bytesToBlock_blockToBytesLE]

theorem flatMap_ofFn_chunks16 : ∀ (k : ℕ) (bs : List (BitVec 8)), bs.length = 16 * k →
    (List.ofFn fun i : Fin k => bytesToBlock ((bs.drop (16 * i.val)).take 16)).flatMap blockToBytesLE = bs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, bs, h => by
    rw [List.ofFn_succ, List.flatMap_cons]
    simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero, Fin.val_succ,
      blockToBytesLE_bytesToBlock (bs.take 16) (by rw [List.length_take, h]; omega)]
    have hrest : (fun i : Fin k => bytesToBlock ((bs.drop (16 * (i.val + 1))).take 16)) =
        fun i : Fin k => bytesToBlock (((bs.drop 16).drop (16 * i.val)).take 16) := by
      funext i; rw [List.drop_drop, show 16 * (i.val + 1) = 16 + 16 * i.val by omega]
    rw [hrest, flatMap_ofFn_chunks16 k (bs.drop 16) (by simp [h]; omega), List.take_append_drop]

private theorem cbcDecryptBlocks_cbcEncrypt {f g : Block → Block} (hfg : ∀ x, g (f x) = x) :
    ∀ {n : ℕ} (prev : Block) (P : List.Vector Block n),
      cbcDecryptBlocks g prev (cbcEncrypt f prev P).toList = P.toList
  | 0, _, ⟨[], _⟩ => rfl
  | _ + 1, prev, ⟨p :: ps, hlen⟩ => by
    have hxor : (p ^^^ prev) ^^^ prev = p := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    simp only [cbcEncrypt, cbcDecryptBlocks, List.Vector.toList_cons]
    have h1 : g (f (List.Vector.head ⟨p :: ps, hlen⟩ ^^^ prev)) ^^^ prev = p := by
      change g (f (p ^^^ prev)) ^^^ prev = p; rw [hfg, hxor]
    exact congrArg₂ List.cons h1 (cbcDecryptBlocks_cbcEncrypt hfg (f (p ^^^ prev)) ⟨ps, by simpa using hlen⟩)

private theorem pkcs7Unpad_pkcs7Bytes {ℓ : ℕ} (m : Plain ℓ) : pkcs7Unpad (pkcs7Bytes m) = some m.toList := by
  unfold pkcs7Unpad pkcs7Bytes
  have hp1 : 1 ≤ padLen ℓ := by unfold padLen; omega
  have hp16 : padLen ℓ ≤ 16 := by unfold padLen; omega
  have hlast : (m.toList ++ List.replicate (padLen ℓ) (BitVec.ofNat 8 (padLen ℓ))).getLast? =
      some (BitVec.ofNat 8 (padLen ℓ)) := by
    rw [show padLen ℓ = (padLen ℓ - 1) + 1 by omega, List.replicate_succ',
      ← List.append_assoc, List.getLast?_concat]
  have htoNat : (BitVec.ofNat 8 (padLen ℓ)).toNat = padLen ℓ := by rw [BitVec.toNat_ofNat]; omega
  have hlen : (m.toList ++ List.replicate (padLen ℓ) (BitVec.ofNat 8 (padLen ℓ))).length =
      m.toList.length + padLen ℓ := by simp
  have hall : (List.replicate (padLen ℓ) (BitVec.ofNat 8 (padLen ℓ))).all
      (· == BitVec.ofNat 8 (padLen ℓ)) = true := by simp
  rw [hlast]; dsimp only
  simp only [htoNat, hlen, show ¬(padLen ℓ = 0 ∨ 16 < padLen ℓ ∨ m.toList.length + padLen ℓ < padLen ℓ) by omega,
    ↓reduceIte, show m.toList.length + padLen ℓ - padLen ℓ = m.toList.length by omega,
    List.drop_left, List.take_left, hall]

/-- If `D k` inverts `E k`, `cbcDecRaw` recovers `m.toList` from the serialized CBC-PKCS#7
encryption of `m` under `(k, iv)`. -/
theorem cbcDecRaw_correct {E D : AesKey → Block → Block} (hD : ∀ k x, D k (E k x) = x)
    (k : AesKey) (iv : Block) {ℓ : ℕ} (m : Plain ℓ) :
    cbcDecRaw D k iv ((cbcEncrypt (E k) iv (pkcs7Blocks m)).toList.flatMap blockToBytesLE) = some m.toList := by
  have hlen : ((cbcEncrypt (E k) iv (pkcs7Blocks m)).toList.flatMap blockToBytesLE).length = 16 * nBlocks ℓ := by
    rw [length_flatMap_blockToBytesLE, List.Vector.toList_length]
  have hne : ¬ ((cbcEncrypt (E k) iv (pkcs7Blocks m)).toList.flatMap blockToBytesLE = [] ∨
      ((cbcEncrypt (E k) iv (pkcs7Blocks m)).toList.flatMap blockToBytesLE).length % 16 ≠ 0) := by
    rintro (h | h)
    · have := congrArg List.length h; rw [hlen] at this; simp [nBlocks] at this
    · rw [hlen] at h; simp at h
  have hpk : (pkcs7Blocks m).toList.flatMap blockToBytesLE = pkcs7Bytes m := by
    rw [pkcs7Blocks, List.Vector.toList_ofFn]
    exact flatMap_ofFn_chunks16 (nBlocks ℓ) (pkcs7Bytes m)
      (by simp [pkcs7Bytes, m.toList_length, padLen, nBlocks]; omega)
  simp only [cbcDecRaw, hne, ↓reduceIte]
  rw [chunks16_flatMap, cbcDecryptBlocks_cbcEncrypt (hD k), hpk, pkcs7Unpad_pkcs7Bytes]

end ByteSpecs
