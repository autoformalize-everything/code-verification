/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.SignalPqxdh.Model -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Crypto.X25519Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder

/-!
# Pure Algebraic Satisfaction Lemmas for `(x25519Ref, x25519PubFromSecretRef)` (`ConsumerBridges`)

Pure algebraic satisfaction lemmas (`WellFormedDh`, clamping idempotence, commutativity,
low-order / non-zero characterization, canonicality, and equal-basepoint congruence) for
`x25519Ref` and `x25519PubFromSecretRef`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges

open VerifiedLibraries.Common (
  p25519 edOrderL leBytesToNat natToLeBytes clampScalarBytes clampScalar
  EdPoint edZero edBasepoint edOnCurve edAdd edNeg edSmul
)
open CryptoGames.RFC7748 (
  x25519Basepoint decodeU255 x25519Ladder x25519 x25519Pubkey x25519Ref x25519PubFromSecretRef
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (
  lowOrderUs isCanonicalX25519 montToEdwards
  x25519_length x25519Pubkey_length
  x25519Ref_clampScalar_eq x25519PubFromSecretRef_clampScalar_eq
  low_order_noncanonical_and_twist_ok
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (
  leBytesToNat_cons leBytesToNat_natToLeBytes_of_lt edOrderL_pos
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards (
  edOrderL_lt_two_pow_256
  edOnCurve_edBasepoint edOnCurve_edNeg edOnCurve_edNatSmul
  edAdd_assoc edAdd_edZero edZero_edAdd edAdd_edNeg_self
  edNatSmul edNatSmul_zero edNatSmul_edZero edNatSmul_add edNatSmul_mul
  edNatSmul_mod_edOrderL_edBasepoint edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational (
  edToMontU edToMontU_lt
  montToEdwards_some_onCurve montToEdwards_some_edToMontU
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  clampScalar_lt_two_pow_255 edToMontU_edNeg_of_onCurve
  x25519Ladder_edToMontU x25519Pubkey_eq_edNatSmul
  x25519_comm x25519Ref_comm x25519_uCoord_congr
  x25519_eq_zero_iff_lowOrder x25519Pubkey_not_lowOrder x25519_pub_ne_zero
  isCanonicalX25519_x25519
  edToMontU_edSmul_edBasepoint_eq_iff
)

/-! ### 1. Little-Endian Codec Bridges (`leBytesToNat` & `decodeU255`) -/

theorem leBytesToNat_eq_nat_rec (bs : List (BitVec 8)) :
    leBytesToNat bs = List.rec 0 (fun x _ acc => x + 256 * acc) (bs.map BitVec.toNat) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [leBytesToNat_cons, List.map_cons]
    change leBytesToNat bs * 256 + b.toNat =
      b.toNat + 256 * List.rec 0 (fun x _ acc => x + 256 * acc) (bs.map BitVec.toNat)
    omega

theorem leBytesToNat_eq_foldr_toNat (bs : List (BitVec 8)) :
    leBytesToNat bs = (bs.map BitVec.toNat).foldr (fun x acc => x + 256 * acc) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [leBytesToNat_cons, List.map_cons, List.foldr_cons]
    omega

theorem decodeU255_mod_p_eq_nat_rec_of_length_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    decodeU255 bs % p25519 =
      (List.rec 0 (fun x _ acc => x + 256 * acc) (bs.map BitVec.toNat)) % (2 ^ 255) % p25519 := by
  unfold decodeU255
  rw [List.take_of_length_le (Nat.le_of_eq hbs), leBytesToNat_eq_nat_rec]

/-! ### 2. Scalar Clamping Idempotence & `SignalPqxdh.clampScalar25519` Byte-List Bridges -/

private theorem clamp_b0_idem_bv (b : BitVec 8) :
    (b &&& 0xf8#8) &&& 0xf8#8 = b &&& 0xf8#8 := by
  revert b; decide

private theorem clamp_b31_idem_bv (b : BitVec 8) :
    (((b &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 = (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

private theorem uint8_clamp_b0_toBitVec (b : UInt8) :
    (b &&& 0xF8).toBitVec = b.toBitVec &&& 0xf8#8 := by
  rcases b with ⟨bv⟩
  revert bv; decide

private theorem uint8_clamp_b31_toBitVec (b : UInt8) :
    ((b &&& 0x7F) ||| 0x40).toBitVec = (b.toBitVec &&& 0x7f#8) ||| 0x40#8 := by
  rcases b with ⟨bv⟩
  revert bv; decide

theorem clampScalarBytes_idem {s : List (BitVec 8)} (hs : s.length = 32) :
    clampScalarBytes (clampScalarBytes s) = clampScalarBytes s := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at hs; done)
  change [(b0 &&& 0xf8#8) &&& 0xf8#8, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
      b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30,
      (((b31 &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8] =
    [b0 &&& 0xf8#8, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
      b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30,
      (b31 &&& 0x7f#8) ||| 0x40#8]
  rw [clamp_b0_idem_bv, clamp_b31_idem_bv]

private theorem clampScalarBytes_length_of_eq32 {s : List (BitVec 8)} (hs : s.length = 32) :
    (clampScalarBytes s).length = 32 := by
  simp [clampScalarBytes, hs]

theorem clampScalar_clampScalarBytes {s : List (BitVec 8)} (hs : s.length = 32) :
    clampScalar (clampScalarBytes s) = clampScalar s := by
  have hcs : (clampScalarBytes s).length = 32 := clampScalarBytes_length_of_eq32 hs
  simp only [clampScalar, List.take_of_length_le (Nat.le_of_eq hcs),
    List.take_of_length_le (Nat.le_of_eq hs), clampScalarBytes_idem hs]

theorem x25519_clampScalarBytes {s : List (BitVec 8)} (hs : s.length = 32)
    (pk : List (BitVec 8)) :
    x25519 (clampScalarBytes s) pk = x25519 s pk := by
  simp only [x25519, clampScalar_clampScalarBytes hs]

theorem x25519Pubkey_clampScalarBytes {s : List (BitVec 8)} (hs : s.length = 32) :
    x25519Pubkey (clampScalarBytes s) = x25519Pubkey s :=
  x25519_clampScalarBytes hs x25519Basepoint

theorem x25519Ref_clampScalar (sec pub : List.Vector (BitVec 8) 32) :
    x25519Ref (CryptoGames.Ratchet.clampScalar sec) pub = x25519Ref sec pub :=
  x25519Ref_clampScalar_eq sec pub

theorem x25519PubFromSecretRef_clampScalar (sec : List.Vector (BitVec 8) 32) :
    x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar sec) = x25519PubFromSecretRef sec :=
  x25519PubFromSecretRef_clampScalar_eq sec

theorem signalPqxdh_clampScalar25519_map_toBitVec (sk : SignalPqxdh.Bytes) :
    (SignalPqxdh.clampScalar25519 sk).map UInt8.toBitVec =
      clampScalarBytes ((SignalPqxdh.fitBytesRef 32 sk).map UInt8.toBitVec) := by
  have hs : (SignalPqxdh.fitBytesRef 32 sk).length = 32 := SignalPqxdh.fitBytesRef_length 32 sk
  unfold SignalPqxdh.clampScalar25519
  generalize SignalPqxdh.fitBytesRef 32 sk = s at hs ⊢
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at hs; done)
  change [(b0 &&& 0xF8).toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec,
      b5.toBitVec, b6.toBitVec, b7.toBitVec, b8.toBitVec, b9.toBitVec, b10.toBitVec,
      b11.toBitVec, b12.toBitVec, b13.toBitVec, b14.toBitVec, b15.toBitVec, b16.toBitVec,
      b17.toBitVec, b18.toBitVec, b19.toBitVec, b20.toBitVec, b21.toBitVec, b22.toBitVec,
      b23.toBitVec, b24.toBitVec, b25.toBitVec, b26.toBitVec, b27.toBitVec, b28.toBitVec,
      b29.toBitVec, b30.toBitVec, ((b31 &&& 0x7F) ||| 0x40).toBitVec] =
    [b0.toBitVec &&& 0xf8#8, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec,
      b5.toBitVec, b6.toBitVec, b7.toBitVec, b8.toBitVec, b9.toBitVec, b10.toBitVec,
      b11.toBitVec, b12.toBitVec, b13.toBitVec, b14.toBitVec, b15.toBitVec, b16.toBitVec,
      b17.toBitVec, b18.toBitVec, b19.toBitVec, b20.toBitVec, b21.toBitVec, b22.toBitVec,
      b23.toBitVec, b24.toBitVec, b25.toBitVec, b26.toBitVec, b27.toBitVec, b28.toBitVec,
      b29.toBitVec, b30.toBitVec, (b31.toBitVec &&& 0x7f#8) ||| 0x40#8]
  rw [uint8_clamp_b0_toBitVec, uint8_clamp_b31_toBitVec]

theorem signalPqxdh_clampScalar25519_length (sk : SignalPqxdh.Bytes) :
    (SignalPqxdh.clampScalar25519 sk).length = 32 := by
  have h := congrArg List.length (signalPqxdh_clampScalar25519_map_toBitVec sk)
  have hs : ((SignalPqxdh.fitBytesRef 32 sk).map UInt8.toBitVec).length = 32 := by
    simp [SignalPqxdh.fitBytesRef_length]
  simpa [clampScalarBytes_length_of_eq32 hs] using h

theorem signalPqxdh_clampScalar25519_map_toBitVec_of_length_32 {sk : SignalPqxdh.Bytes}
    (hsk : sk.length = 32) :
    (SignalPqxdh.clampScalar25519 sk).map UInt8.toBitVec =
      clampScalarBytes (sk.map UInt8.toBitVec) := by
  have hfit : SignalPqxdh.fitBytesRef 32 sk = sk := by
    simp [SignalPqxdh.fitBytesRef, hsk]
  rw [signalPqxdh_clampScalar25519_map_toBitVec, hfit]

theorem clampScalarBytes_map_ofBitVec_eq_signalPqxdh {bs : List (BitVec 8)}
    (hbs : bs.length = 32) :
    (clampScalarBytes bs).map UInt8.ofBitVec =
      SignalPqxdh.clampScalar25519 (bs.map UInt8.ofBitVec) := by
  have hlen : (bs.map UInt8.ofBitVec).length = 32 := by simp [hbs]
  have hmap := signalPqxdh_clampScalar25519_map_toBitVec_of_length_32 hlen
  have hrt : (bs.map UInt8.ofBitVec).map UInt8.toBitVec = bs := by
    simp [List.map_map, Function.comp_def]
  rw [hrt] at hmap
  have hinj := congrArg (List.map UInt8.ofBitVec) hmap.symm
  simpa [List.map_map, Function.comp_def] using hinj

theorem x25519_signalPqxdh_clampScalar25519_fitBytesRef (sk : SignalPqxdh.Bytes)
    (pk : List (BitVec 8)) :
    x25519 ((SignalPqxdh.fitBytesRef 32 (SignalPqxdh.clampScalar25519 sk)).map UInt8.toBitVec) pk =
      x25519 ((SignalPqxdh.fitBytesRef 32 sk).map UInt8.toBitVec) pk := by
  have hcl_len : (SignalPqxdh.clampScalar25519 sk).length = 32 :=
    signalPqxdh_clampScalar25519_length sk
  have hfit_cl : SignalPqxdh.fitBytesRef 32 (SignalPqxdh.clampScalar25519 sk) =
      SignalPqxdh.clampScalar25519 sk := by
    simp [SignalPqxdh.fitBytesRef, hcl_len]
  have hs_len : ((SignalPqxdh.fitBytesRef 32 sk).map UInt8.toBitVec).length = 32 := by
    simp [SignalPqxdh.fitBytesRef_length]
  rw [hfit_cl, signalPqxdh_clampScalar25519_map_toBitVec, x25519_clampScalarBytes hs_len]

theorem x25519Pubkey_signalPqxdh_clampScalar25519_fitBytesRef (sk : SignalPqxdh.Bytes) :
    x25519Pubkey
        ((SignalPqxdh.fitBytesRef 32 (SignalPqxdh.clampScalar25519 sk)).map UInt8.toBitVec) =
      x25519Pubkey ((SignalPqxdh.fitBytesRef 32 sk).map UInt8.toBitVec) :=
  x25519_signalPqxdh_clampScalar25519_fitBytesRef sk x25519Basepoint

/-! ### 3. Output Lengths, DH Commutativity, & $u$-Coordinate Congruence -/

theorem x25519_out_length (s p : List (BitVec 8)) : (x25519 s p).length = 32 :=
  x25519_length s p

theorem x25519Pubkey_out_length (s : List (BitVec 8)) : (x25519Pubkey s).length = 32 :=
  x25519Pubkey_length s

theorem x25519_dh_comm (a b : List (BitVec 8)) :
    x25519 a (x25519Pubkey b) = x25519 b (x25519Pubkey a) :=
  x25519_comm a b

theorem x25519Ref_dh_comm (a b : List.Vector (BitVec 8) 32) :
    x25519Ref a (x25519PubFromSecretRef b) = x25519Ref b (x25519PubFromSecretRef a) :=
  x25519Ref_comm a b

theorem x25519_congr_of_decodeU255_mod_eq (s : List (BitVec 8)) {p1 p2 : List (BitVec 8)}
    (hu : decodeU255 p1 % p25519 = decodeU255 p2 % p25519) :
    x25519 s p1 = x25519 s p2 :=
  x25519_uCoord_congr s p1 p2 hu

/-! ### 4. Low-Order / All-Zero Shared-Secret Characterization & Non-Degeneracy -/

export LibsignalBinary.UntrustedSpecs.Crypto.X25519 (isLowOrderX25519)

theorem isLowOrderX25519_eq_nat_rec (bs : List (BitVec 8)) :
    isLowOrderX25519 bs =
      ((bs.map BitVec.toNat).length == 32 &&
        lowOrderUs.contains
          ((List.rec 0 (fun x _ acc => x + 256 * acc) (bs.map BitVec.toNat)) %
            (2 ^ 255) % p25519)) := by
  unfold isLowOrderX25519
  rw [List.length_map]
  by_cases hbs : bs.length = 32
  · simp [hbs, decodeU255_mod_p_eq_nat_rec_of_length_32 hbs]
  · have hbeq : (bs.length == 32) = false := beq_eq_false_iff_ne.mpr hbs
    simp [hbeq]

theorem x25519_eq_zero_iff_isLowOrderX25519 (s : List (BitVec 8)) {pk : List (BitVec 8)}
    (hpk : pk.length = 32) :
    x25519 s pk = List.replicate 32 0#8 ↔ isLowOrderX25519 pk = true := by
  rw [x25519_eq_zero_iff_lowOrder]
  unfold isLowOrderX25519
  simp [hpk]

theorem x25519_zero_iff {a1 a2 pk : List (BitVec 8)}
    (_ha1 : a1.length = 32) (_ha2 : a2.length = 32) (_hpk : pk.length = 32) :
    x25519 a1 pk = List.replicate 32 0#8 ↔ x25519 a2 pk = List.replicate 32 0#8 := by
  rw [x25519_eq_zero_iff_lowOrder, x25519_eq_zero_iff_lowOrder]

theorem x25519_zero_iff_any (a1 a2 pk : List (BitVec 8)) :
    x25519 a1 pk = List.replicate 32 0#8 ↔ x25519 a2 pk = List.replicate 32 0#8 := by
  rw [x25519_eq_zero_iff_lowOrder, x25519_eq_zero_iff_lowOrder]

theorem isLowOrderX25519_x25519Pubkey (s : List (BitVec 8)) :
    isLowOrderX25519 (x25519Pubkey s) = false := by
  unfold isLowOrderX25519
  rw [Bool.and_eq_false_iff]
  right
  rw [List.contains_eq_mem, decide_eq_false_iff_not]
  exact x25519Pubkey_not_lowOrder s

theorem isLowOrderX25519_x25519PubFromSecretRef (sk : List.Vector (BitVec 8) 32) :
    isLowOrderX25519 (x25519PubFromSecretRef sk).toList = false :=
  isLowOrderX25519_x25519Pubkey sk.toList

theorem x25519_base_ne_zero (a b : List (BitVec 8)) :
    x25519 a (x25519Pubkey b) ≠ List.replicate 32 0#8 :=
  x25519_pub_ne_zero a b

theorem x25519Ref_base_ne_zero (a b : List.Vector (BitVec 8) 32) :
    (x25519Ref a (x25519PubFromSecretRef b)).toList ≠ List.replicate 32 0#8 :=
  x25519_pub_ne_zero a.toList b.toList

theorem leBytesToNat_x25519Pubkey_lt_p25519 (s : List (BitVec 8)) :
    leBytesToNat (x25519Pubkey s) < p25519 := by
  rw [x25519Pubkey_eq_edNatSmul s]
  have hlt_p : edToMontU (edNatSmul (clampScalar s) edBasepoint) < p25519 := edToMontU_lt _
  have hlt_256 : edToMontU (edNatSmul (clampScalar s) edBasepoint) < 256 ^ 32 :=
    Nat.lt_trans hlt_p (by unfold p25519; decide +kernel)
  rwa [leBytesToNat_natToLeBytes_of_lt hlt_256]

/-! ### 5. Canonicality (`canon_base` & `canon_x25519`) -/

theorem x25519Pubkey_isCanonical (s : List (BitVec 8)) :
    isCanonicalX25519 (x25519Pubkey s) = true := by
  unfold x25519Pubkey
  exact isCanonicalX25519_x25519 low_order_noncanonical_and_twist_ok.2.2.1

theorem x25519_preserves_isCanonical {a pk : List (BitVec 8)}
    (_ha : a.length = 32) (hpk : isCanonicalX25519 pk = true) :
    isCanonicalX25519 (x25519 a pk) = true :=
  isCanonicalX25519_x25519 hpk

/-! ### 6. Equal-Basepoint Congruence on Canonical & Curve Keys (`x25519_congr_of_base_eq`) -/

private def foldHalf (r : Nat) : Nat :=
  if r ≤ (edOrderL - 1) / 2 then r else edOrderL - r

private theorem foldHalf_le {r : Nat} (hr : r < edOrderL) :
    foldHalf r ≤ (edOrderL - 1) / 2 := by
  have hhalf : 2 * ((edOrderL - 1) / 2) = edOrderL - 1 := by
    unfold edOrderL; decide +kernel
  unfold foldHalf
  split <;> omega

private theorem edNatSmul_mod_ord_of_ord_zero {Q : EdPoint}
    (hQ : edOnCurve Q = true) (hord : edNatSmul edOrderL Q = edZero) (n : Nat) :
    edNatSmul n Q = edNatSmul (n % edOrderL) Q := by
  have hmul : edNatSmul (edOrderL * (n / edOrderL)) Q = edZero := by
    rw [Nat.mul_comm, edNatSmul_mul (n / edOrderL) edOrderL hQ, hord, edNatSmul_edZero]
  have hdiv : n = n % edOrderL + edOrderL * (n / edOrderL) := by
    have := Nat.div_add_mod n edOrderL
    omega
  conv => lhs; rw [hdiv]
  rw [edNatSmul_add (n % edOrderL) (edOrderL * (n / edOrderL)) hQ,
      hmul, edAdd_edZero (edOnCurve_edNatSmul _ hQ)]

private theorem edToMontU_edNatSmul_foldHalf {Q : EdPoint}
    (hQ : edOnCurve Q = true) (hord : edNatSmul edOrderL Q = edZero)
    {r : Nat} (hr : r < edOrderL) :
    edToMontU (edNatSmul r Q) = edToMontU (edNatSmul (foldHalf r) Q) := by
  unfold foldHalf
  split
  · rfl
  · have hsum : edAdd (edNatSmul r Q) (edNatSmul (edOrderL - r) Q) = edZero := by
      rw [← edNatSmul_add r (edOrderL - r) hQ, show r + (edOrderL - r) = edOrderL by omega, hord]
    have hr_on : edOnCurve (edNatSmul r Q) = true := edOnCurve_edNatSmul r hQ
    have hsub_on : edOnCurve (edNatSmul (edOrderL - r) Q) = true :=
      edOnCurve_edNatSmul (edOrderL - r) hQ
    have hneg_on : edOnCurve (edNeg (edNatSmul (edOrderL - r) Q)) = true :=
      edOnCurve_edNeg hsub_on
    have heq_neg : edNatSmul r Q = edNeg (edNatSmul (edOrderL - r) Q) := by
      have h1 := congrArg (fun X => edAdd X (edNeg (edNatSmul (edOrderL - r) Q))) hsum
      rw [edAdd_assoc hr_on hsub_on hneg_on,
          edAdd_edNeg_self hsub_on, edAdd_edZero hr_on,
          edZero_edAdd hneg_on] at h1
      exact h1
    rw [heq_neg, edToMontU_edNeg_of_onCurve hsub_on]

private theorem foldHalf_clampScalar_mod_eq_of_pubkey_eq {a1 a2 : List (BitVec 8)}
    (hpk : x25519Pubkey a1 = x25519Pubkey a2) :
    foldHalf (clampScalar a1 % edOrderL) = foldHalf (clampScalar a2 % edOrderL) := by
  have hordB : edNatSmul edOrderL edBasepoint = edZero := by
    rw [← edNatSmul_mod_edOrderL_edBasepoint edOrderL, Nat.mod_self, edNatSmul_zero]
  have hu_eq : edToMontU (edNatSmul (clampScalar a1) edBasepoint) =
      edToMontU (edNatSmul (clampScalar a2) edBasepoint) := by
    rw [x25519Pubkey_eq_edNatSmul a1, x25519Pubkey_eq_edNatSmul a2] at hpk
    have h1_lt : edToMontU (edNatSmul (clampScalar a1) edBasepoint) < 256 ^ 32 :=
      Nat.lt_trans (edToMontU_lt _) (by unfold p25519; decide +kernel)
    have h2_lt : edToMontU (edNatSmul (clampScalar a2) edBasepoint) < 256 ^ 32 :=
      Nat.lt_trans (edToMontU_lt _) (by unfold p25519; decide +kernel)
    have hinj := congrArg leBytesToNat hpk
    rwa [leBytesToNat_natToLeBytes_of_lt h1_lt, leBytesToNat_natToLeBytes_of_lt h2_lt] at hinj
  have hr1_lt : clampScalar a1 % edOrderL < edOrderL := Nat.mod_lt _ edOrderL_pos
  have hr2_lt : clampScalar a2 % edOrderL < edOrderL := Nat.mod_lt _ edOrderL_pos
  have hf1_le := foldHalf_le hr1_lt
  have hf2_le := foldHalf_le hr2_lt
  have hf1_lt256 : foldHalf (clampScalar a1 % edOrderL) < 2 ^ 256 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hf1_le (by have := edOrderL_pos; omega)) edOrderL_lt_two_pow_256
  have hf2_lt256 : foldHalf (clampScalar a2 % edOrderL) < 2 ^ 256 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hf2_le (by have := edOrderL_pos; omega)) edOrderL_lt_two_pow_256
  rw [edNatSmul_mod_ord_of_ord_zero edOnCurve_edBasepoint hordB (clampScalar a1),
      edNatSmul_mod_ord_of_ord_zero edOnCurve_edBasepoint hordB (clampScalar a2),
      edToMontU_edNatSmul_foldHalf edOnCurve_edBasepoint hordB hr1_lt,
      edToMontU_edNatSmul_foldHalf edOnCurve_edBasepoint hordB hr2_lt,
      ← edSmul_eq_edNatSmul hf1_lt256 edOnCurve_edBasepoint,
      ← edSmul_eq_edNatSmul hf2_lt256 edOnCurve_edBasepoint] at hu_eq
  exact (edToMontU_edSmul_edBasepoint_eq_iff hf1_le hf2_le).mp hu_eq

private theorem match_edPoint_eq_true (m : Option VerifiedLibraries.Common.EdPoint)
    (f : VerifiedLibraries.Common.EdPoint → Bool)
    (h : (match m with | none => false | some P => f P) = true) :
    ∃ P, m = some P ∧ f P = true := by
  cases m with
  | none => cases h
  | some P => exact ⟨P, rfl, h⟩

/-- Equal derived public keys imply equal Diffie–Hellman outputs on every canonical public key `pk`
    (`WellFormedDh.x25519_congr_of_base_eq`, canonical branch). -/
theorem x25519_congr_of_pubkey_eq_of_canonical {a1 a2 pk : List (BitVec 8)}
    (_ha1 : a1.length = 32 := by rfl) (_ha2 : a2.length = 32 := by rfl)
    (hcan : isCanonicalX25519 pk = true)
    (hpk : x25519Pubkey a1 = x25519Pubkey a2) :
    x25519 a1 pk = x25519 a2 pk := by
  have hfold := foldHalf_clampScalar_mod_eq_of_pubkey_eq hpk
  unfold isCanonicalX25519 at hcan
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcan
  rcases hcan with ⟨⟨_, _⟩, hmont_cond⟩
  obtain ⟨P, hmont, hmont_cond⟩ := match_edPoint_eq_true _ _ hmont_cond
  rw [beq_iff_eq] at hmont_cond
  have hP_on : edOnCurve P = true := montToEdwards_some_onCurve hmont
  have huP : edToMontU P = decodeU255 pk % p25519 := montToEdwards_some_edToMontU hmont
  have hP_ord : edNatSmul edOrderL P = edZero :=
    (edSmul_eq_edNatSmul edOrderL_lt_two_pow_256 hP_on).symm.trans hmont_cond
  have hladder_mod : ∀ k u, x25519Ladder k (u % p25519) = x25519Ladder k u := by
    intro k u; simp [x25519Ladder]
  have hx_eq : ∀ s : List (BitVec 8),
      x25519 s pk =
        natToLeBytes 32 (edToMontU (edNatSmul (foldHalf (clampScalar s % edOrderL)) P)) := by
    intro s
    unfold x25519
    rw [← hladder_mod (clampScalar s) (decodeU255 pk), ← huP,
        x25519Ladder_edToMontU (clampScalar_lt_two_pow_255 s) hP_on,
        edNatSmul_mod_ord_of_ord_zero hP_on hP_ord (clampScalar s),
        edToMontU_edNatSmul_foldHalf hP_on hP_ord (Nat.mod_lt _ edOrderL_pos)]
  rw [hx_eq a1, hx_eq a2, hfold]

theorem x25519_congr_of_pubkey_eq_pubkey (a1 a2 b : List (BitVec 8))
    (hpk : x25519Pubkey a1 = x25519Pubkey a2) :
    x25519 a1 (x25519Pubkey b) = x25519 a2 (x25519Pubkey b) := by
  rw [x25519_comm a1 b, hpk, ← x25519_comm a2 b]

end LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
