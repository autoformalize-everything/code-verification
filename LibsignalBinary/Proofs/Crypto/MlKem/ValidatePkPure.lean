/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase

/-!
# Pure NEON Roundtrip & FIPS 203 Equivalence for `validate_pk_bytes` (`ValidatePkPure`)

Proves the pure NEON 12-bit deserialization/re-serialization chunk bridges and FIPS 203
roundtrip equivalence for `mlkem768::incremental::validate_pk_bytes` (`LibsignalBinary`):
1. One 24-byte (`16`-coefficient) iteration of NEON `deserialize_12` + conditional `-3329`
   reduction equals `byteDecodeRaw 12` reduced modulo `mlkemQ = 3329`.
2. One 32-byte (`16`-coefficient) iteration of NEON `serialize_12` on `[0, 3329)` coefficients
   equals the corresponding 24-byte slice of `byteEncode 12`.
3. Re-serializing `reducePolyModQ ekSlice` equals `ekSlice` iff every decoded 12-bit
   coefficient is `< 3329`, matching `mlkem768Incremental.validPkBytes hdr ek`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure

open Arm64 (setSimdLane leBytes16 leBytes32 word32OfBytesLE word64OfBytesLE)
open CryptoGames.MLKEM (
  mlkemQ Poly Poly16 byteDecodeRaw byteEncode mlkem768ValidPk mlkem768Incremental
)
open CryptoGames.SHA3 (sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane64 pack8x16 pack16x8 dup8x16 fin8_cases
  lane16_pack8x16 lane16_dup8x16 ext_lane16 PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdUshl8h simdUshlElem16 simdCmhs8h simdCmltZero8h
  simdTbl16b simdExt16b simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s
  simdSli4s simdSli2d lane16_and lane16_simdAdd8h lane16_simdUshl8h
  lane16_simdCmhs8h lane16_simdCmltZero8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncode_length getElem_bitsToBytes_of_and_one
  byteEncodeChunk byteEncodeChunkVec byteEncode_chunk_slice_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh (
  unpack16 unpack32 neonSerialize12Mix neonSerialize12Mix_unmasked
  neonSerialize12Half neonSerialize12Bytes neonSerialize12Bytes_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  byteDecodeRaw_byteEncode_getD
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup4x32 mask32_getLsbD)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  decodeCoeff16 getLsbD_decodeCoeff16 decodeCoeff16_chunk_toNat_eq_byteDecodeRaw
)

/-! ## 1. `.rodata` Constant, Modulo-`3329` Reduction, & Word-Byte Helpers -/

/-- Shuffle index table `cst16_off3bc0Atom` (`[0,1,1,2,3,4,4,5,6,7,7,8,9,10,10,11]`). -/
@[expose] def cst3bc0Vec : BitVec 128 := 0x0b0a0a09080707060504040302010100#128

/-- 256-coefficient polynomial decoded by `byteDecodeRaw 12` and reduced modulo `mlkemQ`. -/
@[expose] def reducePolyModQ (ekSlice : List (BitVec 8)) : Poly :=
  (byteDecodeRaw 12 ekSlice).map (fun c => c % mlkemQ)

/-- 16-bit lane representation of `reducePolyModQ ekSlice`. -/
@[expose] def reducePoly16ModQ (ekSlice : List (BitVec 8)) : Poly16 :=
  (reducePolyModQ ekSlice).map (fun c => BitVec.ofNat 16 c)

@[simp] theorem reducePolyModQ_size (ekSlice : List (BitVec 8)) :
    (reducePolyModQ ekSlice).size = 256 := by simp [reducePolyModQ, byteDecodeRaw]

@[simp] theorem reducePoly16ModQ_size (ekSlice : List (BitVec 8)) :
    (reducePoly16ModQ ekSlice).size = 256 := by simp [reducePoly16ModQ]

theorem reducePolyModQ_getD_eq (ekSlice : List (BitVec 8)) {idx : Nat} (hidx : idx < 256) :
    (reducePolyModQ ekSlice).getD idx 0 = (byteDecodeRaw 12 ekSlice).getD idx 0 % mlkemQ := by
  have hs : (byteDecodeRaw 12 ekSlice).size = 256 := by simp [byteDecodeRaw]
  simp [reducePolyModQ, Array.getD, hs, hidx]

theorem reducePolyModQ_getD_lt_mlkemQ (ekSlice : List (BitVec 8)) {idx : Nat} (hidx : idx < 256) :
    (reducePolyModQ ekSlice).getD idx 0 < mlkemQ :=
  (reducePolyModQ_getD_eq ekSlice hidx) ▸ Nat.mod_lt _ (by decide)

theorem reducePoly16ModQ_getD_eq (ekSlice : List (BitVec 8)) {idx : Nat} (hidx : idx < 256) :
    (reducePoly16ModQ ekSlice).getD idx 0#16 = BitVec.ofNat 16 ((reducePolyModQ ekSlice).getD idx 0) := by
  simp [reducePoly16ModQ, Array.getD, reducePolyModQ_size ekSlice, hidx]

theorem lane16_polyVec128_reducePoly16ModQ_lt (ekSlice : List (BitVec 8))
    (vIdx : Fin 32) (j : Fin 8) :
    (lane16 (PolyVec128 (reducePoly16ModQ ekSlice) vIdx) j).toNat < 3329 := by
  rw [lane16_polyVec128, reducePoly16ModQ_getD_eq ekSlice (by omega), BitVec.toNat_ofNat]
  have hlt : (reducePolyModQ ekSlice).getD (8 * vIdx.val + j.val) 0 < 3329 :=
    reducePolyModQ_getD_lt_mlkemQ ekSlice (by omega)
  omega

private theorem word32OfBytesLE_byte (xs : List (BitVec 8)) (off j : Nat) (hj : j < 4) :
    ((word32OfBytesLE xs off) >>> (8 * j)).truncate 8 = xs.getD (off + j) 0#8 := by
  rcases j with _ | _ | _ | _ | j <;> try omega
  all_goals (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [word32OfBytesLE, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
    repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
    exact congrArg (xs.getD _ 0#8).getLsbD (by omega))

private theorem word64OfBytesLE_byte (xs : List (BitVec 8)) (off j : Nat) (hj : j < 8) :
    ((word64OfBytesLE xs off) >>> (8 * j)).truncate 8 = xs.getD (off + j) 0#8 := by
  by_cases hj4 : j < 4
  · rw [← word32OfBytesLE_byte xs off j hj4]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [word64OfBytesLE, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
      show 8 * j + k < 32 by omega, ↓reduceIte]
  · rw [show off + j = (off + 4) + (j - 4) by omega,
        ← word32OfBytesLE_byte xs (off + 4) (j - 4) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [word64OfBytesLE, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
      show ¬ (8 * j + k < 32) by omega, ↓reduceIte]
    exact congrArg (word32OfBytesLE xs (off + 4)).getLsbD (by omega)

private theorem word32OfBytesLE_congr {xs ys : List (BitVec 8)} {ox oy : Nat}
    (h : ∀ j < 4, xs.getD (ox + j) 0#8 = ys.getD (oy + j) 0#8) :
    word32OfBytesLE xs ox = word32OfBytesLE ys oy := by
  dsimp only [word32OfBytesLE]
  rw [show xs.getD ox 0#8 = ys.getD oy 0#8 from by simpa using h 0 (by decide),
      h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem word64OfBytesLE_congr {xs ys : List (BitVec 8)} {ox oy : Nat}
    (h : ∀ j < 8, xs.getD (ox + j) 0#8 = ys.getD (oy + j) 0#8) :
    word64OfBytesLE xs ox = word64OfBytesLE ys oy := by
  dsimp only [word64OfBytesLE]
  rw [word32OfBytesLE_congr (ox := ox + 4) (oy := oy + 4)
        (fun j hj => by simpa [Nat.add_assoc] using h (4 + j) (by omega)),
      word32OfBytesLE_congr (fun j hj => h j (by omega))]

/-! ## 2. NEON `deserialize_12` + Conditional `-3329` Reduction (`deserModQHalfVec`) -/

/-- One 12-byte (8-lane) half of the NEON `deserialize_12` + conditional `-3329` body. -/
@[expose] def deserModQHalfVec (w64 : BitVec 64) (w32 : BitVec 32) : BitVec 128 :=
  let raw := setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)
  let shuf := simdTbl16b raw cst3bc0Vec
  let dec := simdUshl8h shuf (dup4x32 0xfffc0000#32) &&& dup8x16 0x0fff#16
  let cmp := simdCmhs8h dec (dup8x16 0x0d01#16)
  simdAdd8h (cmp &&& dup8x16 0xf2ff#16) dec

private theorem lane8_setSimdLane_12 (w64 : BitVec 64) (w32 : BitVec 32) (j : Fin 16) :
    lane8 (setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)) j =
      if j.val < 8 then (w64 >>> (8 * j.val)).truncate 8
      else if j.val < 12 then (w32 >>> (8 * (j.val - 8))).truncate 8
      else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  dsimp only [setSimdLane, lane8]
  rw [show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl, BitVec.getLsbD_extractLsb']
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, mask32_getLsbD, hk, decide_true, Bool.true_and]
  have h128 : 8 * j.val + k < 128 := by omega
  by_cases hj8 : j.val < 8
  · simp [hj8, BitVec.getLsbD_ushiftRight, hk, show 8 * j.val + k < 64 by omega, h128]
  · have hge64 : ¬ (8 * j.val + k < 64) := by omega
    by_cases hj12 : j.val < 12
    · have hidx : 8 * j.val + k - 64 = 8 * (j.val - 8) + k := by omega
      simp [hj8, hj12, hk, h128, hge64, hidx,
        show 8 * (j.val - 8) + k < 32 by omega,
        show 8 * (j.val - 8) + k < 128 by omega,
        BitVec.getLsbD_of_ge w64 (8 * j.val + k) (by omega)]
    · simp [hj8, hj12, h128, hge64, show ¬ (8 * j.val + k - 64 < 32) by omega,
        BitVec.getLsbD_of_ge w64 (8 * j.val + k) (by omega)]

private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (idx : Fin 16) :
    lane8 (pack16x8 f) idx = f idx := by
  rcases idx with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;>
    try omega
  all_goals (
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    unfold pack16x8 lane8
    rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
    exact congrArg (f _).getLsbD (by omega))

private theorem lane16_pair_lane8 (v : BitVec 128) (m : Fin 8) :
    lane16 v m = (lane8 v ⟨2 * m.val + 1, by omega⟩) ++ (lane8 v ⟨2 * m.val, by omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold lane16 lane8
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases hk8 : k < 8
  · simp only [hk, hk8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
    exact congrArg v.getLsbD (by omega)
  · simp only [hk, hk8, ↓reduceIte, BitVec.getLsbD_extractLsb',
      show k - 8 < 8 by omega, decide_true, Bool.true_and]
    exact congrArg v.getLsbD (by omega)

private theorem condSub3329_eq_mod (x : BitVec 16) (hx : x.toNat < 4096) :
    ((if (0x0d01#16).toNat ≤ x.toNat then 0xffff#16 else 0#16) &&& 0xf2ff#16) + x =
      BitVec.ofNat 16 (x.toNat % mlkemQ) := by
  change ((if 3329 ≤ x.toNat then 0xffff#16 else 0#16) &&& 0xf2ff#16) + x =
    BitVec.ofNat 16 (x.toNat % 3329)
  by_cases hge : 3329 ≤ x.toNat <;>
    (simp only [hge, ↓reduceIte, show (0xffff#16 &&& 0xf2ff#16) = 0xf2ff#16 from rfl,
      show (0#16 &&& 0xf2ff#16) = 0#16 from rfl, BitVec.zero_add]
     apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem decodeCoeff16_12_lt_4096 (bs12 : List (BitVec 8)) (i : Nat) (hi : i < 8)
    (hlen : bs12.length = 12) : (decodeCoeff16 12 bs12 i).toNat < 4096 := by
  by_contra hge
  have hpos : (decodeCoeff16 12 bs12 i).toNat ≠ 0 := by omega
  have hlog12 : 12 ≤ Nat.log2 (decodeCoeff16 12 bs12 i).toNat := (Nat.le_log2 hpos).mpr (by omega)
  have htb := Nat.testBit_log2 hpos
  rw [BitVec.testBit_toNat, getLsbD_decodeCoeff16 12 bs12 i _ (by decide) (by omega)] at htb
  simp [show ¬ (Nat.log2 (decodeCoeff16 12 bs12 i).toNat < 12) by omega] at htb

private theorem deserModQHalfVec_eq_decodeCoeff16 (bs12 : List (BitVec 8))
    (hlen : bs12.length = 12) :
    deserModQHalfVec (word64OfBytesLE bs12 0) (word32OfBytesLE bs12 8) =
      pack8x16 (fun i => BitVec.ofNat 16 ((decodeCoeff16 12 bs12 i.val).toNat % mlkemQ)) := by
  have hdup : ∀ q : Fin 8,
      ((lane16 (dup4x32 0xfffc0000#32) q).truncate 8).toInt =
        if q.val % 2 = 0 then (0 : Int) else -4 := by decide
  have htbl : ∀ q : Fin 16,
      (lane8 cst3bc0Vec q).toNat = (3 * (q.val / 2)) / 2 + q.val % 2 := by decide
  have hdec : ∀ i : Fin 8,
      lane16 (simdUshl8h (simdTbl16b
        (setSimdLane ((word64OfBytesLE bs12 0).zeroExtend 128) 32 2
          ((word32OfBytesLE bs12 8).zeroExtend 128)) cst3bc0Vec)
        (dup4x32 0xfffc0000#32) &&& dup8x16 0x0fff#16) i =
        decodeCoeff16 12 bs12 i.val := by
    intro i
    rw [lane16_and, lane16_dup8x16, lane16_simdUshl8h]
    unfold simdTbl16b
    rw [lane16_pair_lane8 (pack16x8 _) i, lane8_pack16x8, lane8_pack16x8]
    dsimp only [simdUshlElem16]
    rw [hdup i, htbl, htbl]
    induction i using fin8_cases <;> (
      dsimp only [Fin.val_zero, Fin.val_one]
      simp (config := { decide := true }) only [↓reduceDIte, ↓reduceIte]
      rw [lane8_setSimdLane_12, lane8_setSimdLane_12]
      simp (config := { decide := true }) only [↓reduceIte]
      repeat rw [word64OfBytesLE_byte bs12 0 _ (by decide)]
      repeat rw [word32OfBytesLE_byte bs12 8 _ (by decide)]
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      rw [getLsbD_decodeCoeff16 12 bs12 _ r (by decide) (by omega)]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_append]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
        try omega
      all_goals simp)
  apply ext_lane16
  intro i
  rw [lane16_pack8x16]
  unfold deserModQHalfVec
  dsimp only
  rw [lane16_simdAdd8h, lane16_and, lane16_dup8x16, lane16_simdCmhs8h, lane16_dup8x16, hdec i]
  exact condSub3329_eq_mod _ (decodeCoeff16_12_lt_4096 bs12 i.val i.isLt hlen)

private theorem deserModQHalfVec_chunk_half (ekSlice : List (BitVec 8))
    (c h : Nat) (hc : c < 16) (hh : h < 2) (hlen : ekSlice.length = 384) :
    let off := 24 * c + 12 * h
    let s0 := AtomSep.Pure.readSlice ekSlice off 8
    let s1 := AtomSep.Pure.readSlice ekSlice (off + 8) 4
    deserModQHalfVec (word64OfBytesLE s0 0) (word32OfBytesLE s1 0) =
      PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + h, by omega⟩ := by
  dsimp only
  let ch12 := (ekSlice.drop (24 * c + 12 * h)).take 12
  have hch12 : ch12.length = 12 := by simp [ch12, hlen]; omega
  have hw0 : word64OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c + 12 * h) 8) 0 =
      word64OfBytesLE ch12 0 :=
    word64OfBytesLE_congr fun j hj => by
      simp [ch12, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show j < 12 by omega]
  have hw1 : word32OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c + 12 * h + 8) 4) 0 =
      word32OfBytesLE ch12 8 :=
    word32OfBytesLE_congr fun j hj => by
      simp [ch12, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show 8 + j < 12 by omega, Nat.add_assoc]
  rw [hw0, hw1, deserModQHalfVec_eq_decodeCoeff16 ch12 hch12]
  apply ext_lane16
  intro j
  rw [lane16_pack8x16, lane16_polyVec128]
  dsimp only
  rw [show 8 * (2 * c + h) + j.val = 16 * c + (8 * h + j.val) by omega,
      reducePoly16ModQ_getD_eq ekSlice (by omega),
      reducePolyModQ_getD_eq ekSlice (by omega),
      ← decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 ekSlice c (8 * h + j.val)
          (by decide) (by omega) (by omega) (by omega)]
  have hdec : decodeCoeff16 12 ch12 j.val =
      decodeCoeff16 12 ((ekSlice.drop (2 * 12 * c)).take (2 * 12)) (8 * h + j.val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    rw [getLsbD_decodeCoeff16 12 ch12 j.val r (by decide) (by omega),
        getLsbD_decodeCoeff16 12 _ (8 * h + j.val) r (by decide) (by simp [hlen]; omega)]
    by_cases hr12 : r < 12
    · simp only [hr12, decide_true, Bool.true_and]
      have hdiv : ((8 * h + j.val) * 12 + r) / 8 = 12 * h + (j.val * 12 + r) / 8 := by omega
      have hmod : ((8 * h + j.val) * 12 + r) % 8 = (j.val * 12 + r) % 8 := by omega
      have hk12 : (j.val * 12 + r) / 8 < 12 := by omega
      rw [hdiv, hmod]
      simp [ch12, List.getD_eq_getElem?_getD, hk12, show 12 * h + (j.val * 12 + r) / 8 < 24 by omega,
        show 2 * 12 * c + (12 * h + (j.val * 12 + r) / 8) =
          24 * c + 12 * h + (j.val * 12 + r) / 8 by omega]
    · simp [hr12]
  rw [hdec]

/-- One 24-byte chunk `c < 16` of `deserModQHalfVec` produces `(PolyVec128 ... (2*c), (2*c+1))`. -/
theorem deserModQ_chunk_eq_polyVec128 (ekSlice : List (BitVec 8)) (c : Nat)
    (hc : c < 16) (hlen : ekSlice.length = 384) :
    let p16 := reducePoly16ModQ ekSlice
    let s0 := AtomSep.Pure.readSlice ekSlice (24 * c) 8
    let s1 := AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4
    let s2 := AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8
    let s3 := AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4
    deserModQHalfVec (word64OfBytesLE s0 0) (word32OfBytesLE s1 0) =
      PolyVec128 p16 ⟨2 * c, by omega⟩ ∧
    deserModQHalfVec (word64OfBytesLE s2 0) (word32OfBytesLE s3 0) =
      PolyVec128 p16 ⟨2 * c + 1, by omega⟩ :=
  ⟨by simpa using deserModQHalfVec_chunk_half ekSlice c 0 hc (by decide) hlen,
   by simpa using deserModQHalfVec_chunk_half ekSlice c 1 hc (by decide) hlen⟩

/-! ## 3. NEON `serialize_12` on `[0, 3329)` Lanes (`ser12VecPipe`, `ser12StoreBytes_eq_slice`) -/

/-- Full pure NEON `serialize_12` vector pipeline. -/
@[expose] def ser12VecPipe (v : BitVec 128) : BitVec 128 :=
  let c := simdAdd8h (simdCmltZero8h v &&& dup8x16 0x0d01#16) v
  let mixt := simdSli4s (simdTrn1_8h c c) (simdTrn2_8h c c) 12
  simdSli2d (simdTrn1_4s mixt mixt) (simdTrn2_4s mixt mixt) 24

private theorem ser12VecPipe_eq_mix (v : BitVec 128)
    (h : ∀ j : Fin 8, (lane16 v j).toNat < 3329) :
    ser12VecPipe v = neonSerialize12Mix v := by
  have hc : simdAdd8h (simdCmltZero8h v &&& dup8x16 0x0d01#16) v = v := by
    apply ext_lane16
    intro j
    rw [lane16_simdAdd8h, lane16_and, lane16_simdCmltZero8h, lane16_dup8x16]
    have hj := h j
    have hnn : ¬ ((lane16 v j).toInt < 0) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp [show 2 * (lane16 v j).toNat < 65536 by omega]
    simp [hnn]
  unfold ser12VecPipe
  dsimp only
  rw [hc]
  exact neonSerialize12Mix_unmasked v (fun j => by have := h j; omega)

private theorem truncate32_eq_lane64_0_truncate32 (u : BitVec 128) :
    u.truncate 32 = (lane64 u 0).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane64, BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]

/-- The 8 writes of one `serialize_12` iteration equal the `c`-th 24-byte slice of `byteEncode 12`. -/
theorem ser12StoreBytes_eq_slice (ekSlice : List (BitVec 8)) (c : Nat)
    (hc : c < 16) (_hlen : ekSlice.length = 384) :
    let p16 := reducePoly16ModQ ekSlice
    let m0 := ser12VecPipe (PolyVec128 p16 ⟨2 * c, by omega⟩)
    let m0Hi := simdExt16b m0 m0 8
    let m1 := ser12VecPipe (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)
    let m1Hi := simdExt16b m1 m1 8
    leBytes32 (m0.truncate 32) ++ leBytes16 (lane16 m0 2) ++
      leBytes32 (m0Hi.truncate 32) ++ leBytes16 (lane16 m0Hi 2) ++
      leBytes32 (m1.truncate 32) ++ leBytes16 (lane16 m1 2) ++
      leBytes32 (m1Hi.truncate 32) ++ leBytes16 (lane16 m1Hi 2) =
      AtomSep.Pure.readSlice (byteEncode 12 (reducePolyModQ ekSlice)) (24 * c) 24 := by
  dsimp only
  set v0 := PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩
  set v1 := PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩
  rw [ser12VecPipe_eq_mix v0 (lane16_polyVec128_reducePoly16ModQ_lt ekSlice _),
      ser12VecPipe_eq_mix v1 (lane16_polyVec128_reducePoly16ModQ_lt ekSlice _)]
  simp only [truncate32_eq_lane64_0_truncate32, List.append_assoc]
  change neonSerialize12Bytes v0 v1 = _
  rw [neonSerialize12Bytes_eq v0 v1]
  unfold AtomSep.Pure.readSlice
  rw [show 24 * c = 2 * 12 * c by omega, show (24 : Nat) = 2 * 12 from rfl,
      byteEncode_chunk_slice_eq 12 (by decide) (reducePolyModQ ekSlice) c hc]
  unfold byteEncodeChunkVec byteEncodeChunk
  congr 2
  funext ⟨idx, hidx⟩
  have hj16 : idx / 12 < 16 := by omega
  by_cases hj8 : idx / 12 < 8
  · simp only [hj8, ↓reduceDIte, v0, lane16_polyVec128,
      show 8 * (2 * c) + idx / 12 = 16 * c + idx / 12 by omega,
      reducePoly16ModQ_getD_eq ekSlice (idx := 16 * c + idx / 12) (by omega)]
  · simp only [hj8, show idx / 12 - 8 < 8 by omega, ↓reduceDIte, v1, lane16_polyVec128,
      show 8 * (2 * c + 1) + (idx / 12 - 8) = 16 * c + idx / 12 by omega,
      reducePoly16ModQ_getD_eq ekSlice (idx := 16 * c + idx / 12) (by omega)]

/-! ## 4. Modulo-`3329` Roundtrip & Equivalence with `mlkem768Incremental.validPkBytes` -/

private theorem getElem_byteEncode (d : Nat) (f : Poly) (k b : Nat)
    (hk : k < 32 * d) (hb : b < 8) :
    ((byteEncode d f).getD k 0#8)[b] =
      Nat.testBit (f.getD ((8 * k + b) / d) 0) ((8 * k + b) % d) := by
  unfold byteEncode
  have hk' : k < (Array.ofFn (n := 256 * d) fun ⟨idx, _⟩ =>
      let coeff := f.getD (idx / d) 0
      (coeff >>> (idx % d)) &&& 1).size / 8 := by
    rw [Array.size_ofFn]; omega
  rw [getElem_bitsToBytes_of_and_one _
    (fun idx => f.getD (idx / d) 0 >>> (idx % d))
    (fun idx hidx => by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some,
        Array.getElem_ofFn])
    k b hk' hb, Nat.testBit_shiftRight, Nat.add_zero]

section IrreducibleDecodeRaw
attribute [local irreducible] byteDecodeRaw byteEncode Array.ofFn

private theorem byteEncode12_byteDecodeRaw12 {ekSlice : List (BitVec 8)}
    (hlen : ekSlice.length = 384) :
    byteEncode 12 (byteDecodeRaw 12 ekSlice) = ekSlice := by
  apply List.ext_getElem ((byteEncode_length 12 _).trans hlen.symm)
  intro k hk1 hk2
  have hk384 : k < 384 := hlen ▸ hk2
  ext b hb
  have hgetL : (byteEncode 12 (byteDecodeRaw 12 ekSlice)).getD k 0#8 =
      (byteEncode 12 (byteDecodeRaw 12 ekSlice))[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
  have hgetR : ekSlice.getD k 0#8 = ekSlice[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
  rw [← hgetL, getElem_byteEncode 12 _ k b hk384 hb, ← BitVec.getLsbD_eq_getElem hb, ← hgetR]
  let m := 8 * k + b
  let j := m / 12
  let r := m % 12
  let c := j / 16
  let i := j % 16
  have hj256 : j < 256 := Nat.div_lt_of_lt_mul (by omega)
  have hr12 : r < 12 := Nat.mod_lt m (by decide)
  have hi16 : i < 16 := Nat.mod_lt j (by decide)
  have hji : 16 * c + i = j := Nat.div_add_mod j 16
  have hdec := decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 ekSlice c i
    (by decide) hi16 (by omega) (by rw [hlen]; omega)
  rw [hji] at hdec
  have hm_eq : 8 * (24 * c) + (i * 12 + r) = 8 * k + b := by
    have h1 : 12 * j + r = m := Nat.div_add_mod m 12
    change 8 * (24 * c) + (i * 12 + r) = m
    omega
  rw [← hdec, BitVec.testBit_toNat,
      getLsbD_decodeCoeff16 12 _ i r (by decide) (by simp [hlen]; omega)]
  simp only [hr12, decide_true, Bool.true_and]
  have hsum : 2 * 12 * c + (i * 12 + r) / 8 = k := by
    have hd := congrArg (· / 8) hm_eq
    rw [Nat.mul_add_div (by decide : 0 < 8), Nat.mul_add_div (by decide : 0 < 8),
        Nat.div_eq_of_lt hb, Nat.add_zero] at hd
    simpa [Nat.mul_assoc] using hd
  have hrem : (i * 12 + r) % 8 = b := by
    have hr8 := congrArg (· % 8) hm_eq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hr8
    exact hr8
  rw [hrem]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop,
    show (i * 12 + r) / 8 < 24 by omega, hsum]

/-- Re-serializing `reducePolyModQ ekSlice` equals `ekSlice` iff all 256 coeffs `< 3329`. -/
theorem byteEncode12_reducePolyModQ_eq_iff {ekSlice : List (BitVec 8)}
    (hlen : ekSlice.length = 384) :
    decide (byteEncode 12 (reducePolyModQ ekSlice) = ekSlice) =
      (List.range 256).all (fun j => decide ((byteDecodeRaw 12 ekSlice).getD j 0 < mlkemQ)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · intro heq j hj
    have hrt := byteDecodeRaw_byteEncode_getD 12 (by decide) (reducePolyModQ ekSlice) j hj
    rw [heq] at hrt
    have hlt := reducePolyModQ_getD_lt_mlkemQ ekSlice hj
    have hmod : (reducePolyModQ ekSlice).getD j 0 % 2 ^ 12 = (reducePolyModQ ekSlice).getD j 0 :=
      Nat.mod_eq_of_lt (by change _ < 3329 at hlt; omega)
    omega
  · intro hall
    have hred : reducePolyModQ ekSlice = byteDecodeRaw 12 ekSlice := by
      have hs : (byteDecodeRaw 12 ekSlice).size = 256 := by simp [byteDecodeRaw]
      apply Array.ext (by simp [reducePolyModQ])
      intro j hj1 hj2
      have hlt := hall j (hs ▸ hj2)
      have hg : (byteDecodeRaw 12 ekSlice)[j] = (byteDecodeRaw 12 ekSlice).getD j 0 := by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj2, Option.getD_some]
      simp only [reducePolyModQ, Array.getElem_map]
      rw [hg]
      exact Nat.mod_eq_of_lt hlt
    rw [hred]
    exact byteEncode12_byteDecodeRaw12 hlen

end IrreducibleDecodeRaw

theorem ofNat64_eq_iff {n k : Nat} (hk0 : 0 < k) (hk : k < 2 ^ 64) (hbnd : n ≤ 2 ^ 64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 k ↔ n = k :=
  ⟨fun h => by have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega,
   fun h => h ▸ rfl⟩

theorem validPkBytes_false_of_hdr_ne {hdr ek : List (BitVec 8)} (hne : hdr.length ≠ 64) :
    mlkem768Incremental.validPkBytes hdr ek = false := by
  simp [CryptoVerification.LibsignalSpqrV1.MlKem.validPkBytes, hne]

theorem validPkBytes_false_of_ek_ne {hdr ek : List (BitVec 8)} (hne : ek.length ≠ 1152) :
    mlkem768Incremental.validPkBytes hdr ek = false := by
  simp [CryptoVerification.LibsignalSpqrV1.MlKem.validPkBytes, hne]

/-- Two 32-byte lists are equal iff their four 64-bit little-endian words match. -/
theorem eq32_iff_four_word64 {a b : List (BitVec 8)} (ha : a.length = 32) (hb : b.length = 32) :
    a = b ↔
      word64OfBytesLE a 0 = word64OfBytesLE b 0 ∧ word64OfBytesLE a 8 = word64OfBytesLE b 8 ∧
      word64OfBytesLE a 16 = word64OfBytesLE b 16 ∧ word64OfBytesLE a 24 = word64OfBytesLE b 24 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h0, h8, h16, h24⟩ => ?_⟩
  have hbyte : ∀ off j, j < 8 → word64OfBytesLE a off = word64OfBytesLE b off →
      a.getD (off + j) 0#8 = b.getD (off + j) 0#8 := fun off j hj hw => by
    have hex := congrArg (fun w : BitVec 64 => (w >>> (8 * j)).truncate 8) hw
    rwa [word64OfBytesLE_byte a off j hj, word64OfBytesLE_byte b off j hj] at hex
  apply List.ext_getElem (ha.trans hb.symm); intro idx hi1 hi2
  rw [show a[idx] = a.getD idx 0#8 by simp [List.getD_eq_getElem?_getD, hi1],
      show b[idx] = b.getD idx 0#8 by simp [List.getD_eq_getElem?_getD, hi2]]
  match hq : idx / 8 with
  | 0 => simpa [show 0 + idx = idx by omega] using hbyte 0 idx (by omega) h0
  | 1 => simpa [show 8 + (idx - 8) = idx by omega] using hbyte 8 (idx - 8) (by omega) h8
  | 2 => simpa [show 16 + (idx - 16) = idx by omega] using hbyte 16 (idx - 16) (by omega) h16
  | 3 => simpa [show 24 + (idx - 24) = idx by omega] using hbyte 24 (idx - 24) (by omega) h24
  | _ + 4 => omega

theorem validPkBytes_false_of_hash_ne {hdr ek : List (BitVec 8)}
    (hne : sha3_256List (ek ++ hdr.take 32) ≠ (hdr.drop 32).take 32) :
    mlkem768Incremental.validPkBytes hdr ek = false := by
  unfold CryptoVerification.LibsignalSpqrV1.MlKem.validPkBytes mlkem768Incremental mlkem768ValidPk
  by_cases hlen : (hdr.length != 64 || ek.length != 1152) = true <;>
    simp [hlen, beq_eq_false_iff_ne.mpr hne]

/-- Equivalence between `validPkBytes` (given length & hash checks) and 1184-byte `bcmp`. -/
theorem validPkBytes_eq_reencoded_decide {hdr ek : List (BitVec 8)}
    (hhdr : hdr.length = 64) (hek : ek.length = 1152)
    (hhash : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    mlkem768Incremental.validPkBytes hdr ek =
      decide (ek ++ hdr.take 32 =
        byteEncode 12 (reducePolyModQ ek0) ++ byteEncode 12 (reducePolyModQ ek1) ++
        byteEncode 12 (reducePolyModQ ek2) ++ hdr.take 32) := by
  dsimp only
  set ek0 := (ek.drop 0).take 384; set ek1 := (ek.drop 384).take 384; set ek2 := (ek.drop 768).take 384
  have h0 : ek0.length = 384 := by simp [ek0, hek]
  have h1 : ek1.length = 384 := by simp [ek1, hek]
  have h2 : ek2.length = 384 := by simp [ek2, hek]
  have hek_split : ek = ek0 ++ (ek1 ++ ek2) := by
    have s1 : ek = ek0 ++ ek.drop 384 := by simp [ek0]
    have s2 : ek.drop 384 = ek1 ++ ek2 := by
      simpa [ek1, ek2, List.drop_drop, List.take_of_length_le (show (ek.drop 768).length ≤ 384 by simp [hek])] using
        (List.take_append_drop 384 (ek.drop 384)).symm
    rw [s1, s2]
  unfold CryptoVerification.LibsignalSpqrV1.MlKem.validPkBytes mlkem768Incremental mlkem768ValidPk
  simp only [hhdr, hek, beq_self_eq_true, bne_self_eq_false, Bool.or_self, Bool.true_and,
    hhash, show List.range 3 = [0, 1, 2] from rfl, List.all_cons, List.all_nil, Bool.and_true]
  rw [show 384 * 0 = 0 from rfl, show 384 * 1 = 384 from rfl, show 384 * 2 = 768 from rfl]
  change ((List.range 256).all (fun j => decide ((byteDecodeRaw 12 ek0).getD j 0 < mlkemQ)) &&
      ((List.range 256).all (fun j => decide ((byteDecodeRaw 12 ek1).getD j 0 < mlkemQ)) &&
       (List.range 256).all (fun j => decide ((byteDecodeRaw 12 ek2).getD j 0 < mlkemQ)))) = _
  rw [← byteEncode12_reducePolyModQ_eq_iff h0, ← byteEncode12_reducePolyModQ_eq_iff h1,
      ← byteEncode12_reducePolyModQ_eq_iff h2]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.append_cancel_right_eq]
  conv_rhs => rw [hek_split, List.append_assoc]
  constructor
  · rintro ⟨h_a, h_b, h_c⟩; rw [h_a, h_b, h_c]
  · intro heq
    rcases List.append_inj heq (by rw [byteEncode_length, h0]) with ⟨ha, hbc⟩
    rcases List.append_inj hbc (by rw [byteEncode_length, h1]) with ⟨hb, hc⟩
    exact ⟨ha.symm, hb.symm, hc.symm⟩

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure
