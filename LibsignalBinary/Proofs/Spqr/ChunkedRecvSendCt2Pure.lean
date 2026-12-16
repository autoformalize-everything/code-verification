/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` Pure Inversion, SIMD & Budget Helpers (`ChunkedRecvSendCt2Pure`)

Pure specification inversion (`send_ct2_ok_inv`), 16-bit / 64-bit / 128-bit NEON byte-order
identities (`u16OfPairLE`, `rev16_128`, `leBytes64_rev64_eq_toBEBytes8`), and `MMAP_THRESHOLD`-safe
heap cost bounds (`maxAllocPhysBound`) for `Ct1SentEkReceived::send_ct2` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure

open Arm64
open AtomSep (
  SepProp Dfrac ptsTo ptsToU16 ptsTo_append
  word128OfBytesLE_append_leBytes128_sixteen
)
open AtomSep.Pure (leBytes128_length leBytes128_word128OfBytesLE word128OfBytesLE_leBytes128)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator MlKem spqrAuthApi
  swapAdjacentPairs flipEndiannessOfEncapsulationStateBytes issue1275NeedsFlip
  bytesToVector?
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1SentEkReceived Ct2Sent)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (optAllocSlotsCost except_bind_ok)

/-! ## 1. Pure `send_ct2` Specification Inversion -/

theorem swapAdjacentPairs_length : ∀ xs : List (BitVec 8),
    (swapAdjacentPairs xs).length = xs.length
  | b0 :: b1 :: rest => by
    simp only [swapAdjacentPairs, List.length_cons, swapAdjacentPairs_length rest]
  | [] => rfl
  | [_] => rfl

theorem swapAdjacentPairs_append_even : ∀ (xs ys : List (BitVec 8)),
    xs.length % 2 = 0 →
    swapAdjacentPairs (xs ++ ys) = swapAdjacentPairs xs ++ swapAdjacentPairs ys
  | b0 :: b1 :: rest, ys, hev => by
    have hrest : rest.length % 2 = 0 := by
      simp only [List.length_cons] at hev
      omega
    simp only [List.cons_append, swapAdjacentPairs, swapAdjacentPairs_append_even rest ys hrest]
  | [], _, _ => rfl
  | [_], _, hev => by simp at hev

theorem flipEndiannessOfEncapsulationStateBytes_length (es : List (BitVec 8)) :
    (flipEndiannessOfEncapsulationStateBytes es).length = es.length := by
  unfold flipEndiannessOfEncapsulationStateBytes
  rw [List.length_append, swapAdjacentPairs_length, List.length_take, List.length_drop]
  omega

/-- Pure structure unpacking `self.send_ct2 K = .ok res`. -/
structure SendCt2OkInv {F : ShaCompress} (K : MlKem)
    (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8)) where
  esVec : List.Vector (BitVec 8) 2080
  ekVec : List.Vector (BitVec 8) 1152
  es_len : self.es.length = 2080
  ek_len : self.ek.length = 1152
  esVec_eq :
    esVec.toList =
      if issue1275NeedsFlip ((self.es.drop 1536).take 512) then
        flipEndiannessOfEncapsulationStateBytes self.es
      else
        self.es
  ekVec_eq : ekVec.toList = self.ek
  macKey_lt : self.auth.macKey.length < 2 ^ 32
  macData_lt :
    (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++
      (self.ct1 ++ (K.encaps2 esVec ekVec).toList)).length < 2 ^ 32
  res_eq :
    res = ({ epoch := self.epoch, auth := self.auth },
      (K.encaps2 esVec ekVec).toList,
      (hmacWith F self.auth.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++
          (self.ct1 ++ (K.encaps2 esVec ekVec).toList))).take 32)

theorem send_ct2_ok_inv {F : ShaCompress} {K : MlKem}
    {self : Ct1SentEkReceived (spqrAuthApi F)}
    {res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8)}
    (h : self.send_ct2 K = .ok res) :
    Nonempty (SendCt2OkInv K self res) := by
  unfold Ct1SentEkReceived.send_ct2 at h
  rcases except_bind_ok h with ⟨ct2, henc, h1⟩
  rcases except_bind_ok h1 with ⟨mac, hmac, hret⟩
  injection hret with hres
  unfold CryptoVerification.LibsignalSpqrV1.encaps2 at henc
  rcases except_bind_ok henc with ⟨maybeFix, hfix, henc2⟩
  unfold CryptoVerification.LibsignalSpqrV1.potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275 at hfix
  have hes_len : self.es.length = 2080 := by
    by_cases hne : (self.es.length != 2080) = true
    · simp [CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE, hne] at hfix
    · simp only [bne_iff_ne, ne_eq, not_not] at hne
      exact hne
  have hne_false : (self.es.length != CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE) = false := by
    simp [CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE, hes_len]
  rw [hne_false] at hfix
  dsimp only [ite_false] at hfix
  have hsub : 2080 - 32 - 1536 = 512 := rfl
  rw [hsub] at hfix
  set needsFlip := issue1275NeedsFlip ((self.es.drop 1536).take 512)
  have hmaybe :
      maybeFix.getD self.es =
        if needsFlip then flipEndiannessOfEncapsulationStateBytes self.es else self.es := by
    cases hnf : needsFlip
    · simp [hnf] at hfix
      subst hfix; rfl
    · simp only [hnf, ↓reduceIte] at hfix
      rcases except_bind_ok hfix with ⟨fixed, hfl, hok⟩
      injection hok with hm
      subst hm
      unfold CryptoVerification.LibsignalSpqrV1.flip_endianness_of_encapsulation_state at hfl
      simp [hes_len] at hfl
      subst hfl; rfl
  dsimp only at henc2
  have hes'_len : (maybeFix.getD self.es).length = 2080 := by
    rw [hmaybe]
    split
    · rw [flipEndiannessOfEncapsulationStateBytes_length]; exact hes_len
    · exact hes_len
  have hb_es :
      bytesToVector? CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE (maybeFix.getD self.es) =
        some ⟨maybeFix.getD self.es, hes'_len⟩ := by
    simp [bytesToVector?, CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE, hes'_len]
  rw [hb_es] at henc2
  by_cases hek_len : self.ek.length = 1152
  · have hb_ek :
        bytesToVector? CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE self.ek =
          some ⟨self.ek, hek_len⟩ := by
      simp [bytesToVector?, CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hek_len]
    rw [hb_ek] at henc2
    injection henc2 with hct2
    subst hct2
    unfold spqrAuthApi Authenticator.macCt at hmac
    dsimp only [liftM, monadLift, MonadLift.monadLift, Except.mapError] at hmac
    split at hmac
    · rename_i hbounds
      injection hmac with hmac_eq
      subst hmac_eq
      exact ⟨{
        esVec := ⟨maybeFix.getD self.es, hes'_len⟩
        ekVec := ⟨self.ek, hek_len⟩
        es_len := hes_len
        ek_len := hek_len
        esVec_eq := hmaybe
        ekVec_eq := rfl
        macKey_lt := hbounds.1
        macData_lt := hbounds.2
        res_eq := hres.symm
      }⟩
    · cases hmac
  · have hb_ek :
        bytesToVector? CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE self.ek = none := by
      simp [bytesToVector?, CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hek_len]
    rw [hb_ek] at henc2
    cases henc2

/-! ## 2. 16-Bit Little-Endian & 32-Bit Signed/Unsigned Comparison Lemmas -/

@[expose] def u16OfPairLE (b0 b1 : BitVec 8) : BitVec 16 :=
  (b1.zeroExtend 16 <<< 8) ||| b0.zeroExtend 16

theorem leBytes16_u16OfPairLE (b0 b1 : BitVec 8) :
    leBytes16 (u16OfPairLE b0 b1) = [b0, b1] := by
  have h0 : (u16OfPairLE b0 b1).extractLsb' 0 8 = b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi16 : i < 16 := by omega
    simp [u16OfPairLE, hi, hi16]
  have h1 : (u16OfPairLE b0 b1).extractLsb' 8 8 = b1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt16 : 8 + i < 16 := by omega
    have hge8 : ¬ (8 + i < 8) := by omega
    have hsub : 8 + i - 8 = i := by omega
    simp [u16OfPairLE, hi, hlt16, hge8, hsub]
  dsimp only [leBytes16]
  change [(u16OfPairLE b0 b1).extractLsb' 0 8, (u16OfPairLE b0 b1).extractLsb' 8 8] = [b0, b1]
  rw [h0, h1]

theorem ptsTo_cons_cons_eq_u16 (p : BitVec 64) (b0 b1 : BitVec 8) (rest : List (BitVec 8))
    (hbnd : 2 + rest.length ≤ 2 ^ 64) :
    ptsTo p .full (b0 :: b1 :: rest) =
      (ptsToU16 p .full (u16OfPairLE b0 b1) ∗ ptsTo (p + 2#64) .full rest) := by
  have hsplit : (b0 :: b1 :: rest) = leBytes16 (u16OfPairLE b0 b1) ++ rest := by
    rw [leBytes16_u16OfPairLE]; rfl
  conv_lhs => rw [hsplit]
  rw [ptsTo_append (by simpa [leBytes16] using hbnd)]
  rfl

theorem slt32_zext16_iff (a b : BitVec 16) :
    BitVec.slt (a.zeroExtend 32) (b.zeroExtend 32) ↔ a.toNat < b.toNat := by
  have ha : (a.zeroExtend 32).toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : a.toNat < 65536 := a.isLt
    have hz : (a.zeroExtend 32).toNat = a.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hlt31 : 2 * a.toNat < 2 ^ 32 := by omega
    simp only [hz, hlt31, ↓reduceIte]
  have hb : (b.zeroExtend 32).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : b.toNat < 65536 := b.isLt
    have hz : (b.zeroExtend 32).toNat = b.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hlt31 : 2 * b.toNat < 2 ^ 32 := by omega
    simp only [hz, hlt31, ↓reduceIte]
  unfold BitVec.slt
  rw [decide_eq_true_eq, ha, hb]
  omega

theorem sle32_zext16_iff (a b : BitVec 16) :
    BitVec.sle (a.zeroExtend 32) (b.zeroExtend 32) ↔ a.toNat ≤ b.toNat := by
  rw [BitVec.sle_eq_not_slt, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, slt32_zext16_iff]
  omega

theorem eq32_zext16_iff (a b : BitVec 16) :
    a.zeroExtend 32 = b.zeroExtend 32 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    have ha := a.isLt; have hb := b.isLt
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  · rintro rfl; rfl

/-! ## 3. NEON `rev16`, `rev64`, and 64-Byte `ptsTo` Splitting -/

@[expose] def rev16_128 (v : BitVec 128) : BitVec 128 :=
  rev16_64 (v.extractLsb' 64 64) ++ rev16_64 (v.truncate 64)

theorem leBytes64_rev16_64 (v : BitVec 64) :
    leBytes64 (rev16_64 v) = swapAdjacentPairs (leBytes64 v) := by
  have hbyte : ∀ (k src : Nat), k < 8 → src < 8 →
      (if k % 2 = 0 then k + 1 else k - 1) = src →
      (rev16_64 v).extractLsb' (8 * k) 8 = v.extractLsb' (8 * src) 8 := by
    intro k src hk hsrc heq
    subst heq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { decide := true }) only [rev16_64, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']; rfl)
  change [(rev16_64 v).extractLsb' 0 8, (rev16_64 v).extractLsb' 8 8,
          (rev16_64 v).extractLsb' 16 8, (rev16_64 v).extractLsb' 24 8,
          (rev16_64 v).extractLsb' 32 8, (rev16_64 v).extractLsb' 40 8,
          (rev16_64 v).extractLsb' 48 8, (rev16_64 v).extractLsb' 56 8] =
         [v.extractLsb' 8 8, v.extractLsb' 0 8,
          v.extractLsb' 24 8, v.extractLsb' 16 8,
          v.extractLsb' 40 8, v.extractLsb' 32 8,
          v.extractLsb' 56 8, v.extractLsb' 48 8]
  refine congrArg₂ List.cons (hbyte 0 1 (by omega) (by omega) rfl) ?_
  refine congrArg₂ List.cons (hbyte 1 0 (by omega) (by omega) rfl) ?_
  refine congrArg₂ List.cons (hbyte 2 3 (by omega) (by omega) rfl) ?_
  refine congrArg₂ List.cons (hbyte 3 2 (by omega) (by omega) rfl) ?_
  refine congrArg₂ List.cons (hbyte 4 5 (by omega) (by omega) rfl) ?_
  refine congrArg₂ List.cons (hbyte 5 4 (by omega) (by omega) rfl) ?_
  refine congrArg₂ List.cons (hbyte 6 7 (by omega) (by omega) rfl) ?_
  exact congrArg₂ List.cons (hbyte 7 6 (by omega) (by omega) rfl) rfl

private theorem leBytes64_even (u : BitVec 64) : (leBytes64 u).length % 2 = 0 := by
  simp [leBytes64]

theorem leBytes128_rev16_128 (v : BitVec 128) :
    leBytes128 (rev16_128 v) = swapAdjacentPairs (leBytes128 v) := by
  unfold rev16_128
  rw [AtomSep.array_leBytes128_append64]
  conv_rhs => unfold leBytes128
  have htr : v.truncate 64 = v.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr, swapAdjacentPairs_append_even _ _ (leBytes64_even _), leBytes64_rev16_64, leBytes64_rev16_64]

theorem bytes_64_eq {bs : List (BitVec 8)} (h : bs.length = 64) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          (leBytes128 (word128OfBytesLE bs 32) ++
           leBytes128 (word128OfBytesLE bs 48))) := by
  rw [leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega)]
  have h3 : (bs.drop 32).take 16 ++ (bs.drop 48).take 16 = (bs.drop 32).take 32 := by
    rw [show bs.drop 48 = (bs.drop 32).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h2 : (bs.drop 16).take 16 ++ (bs.drop 32).take 32 = (bs.drop 16).take 48 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 48 = bs.take 64 := by
    rw [List.drop_zero, ← List.take_add]
  rw [h3, h2, h1, List.take_of_length_le (by omega)]

theorem ptsTo_64_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 64) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48))) := by
  conv_lhs => rw [bytes_64_eq h]
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [leBytes128_length, BitVec.add_assoc]
  rfl

private theorem join_four_16 (p : BitVec 64) (a0 a1 a2 a3 : List (BitVec 8))
    (h0 : a0.length = 16) (h1 : a1.length = 16) (h2 : a2.length = 16) (h3 : a3.length = 16) :
    (ptsTo p .full a0 ∗ ptsTo (p + 16#64) .full a1 ∗
     ptsTo (p + 32#64) .full a2 ∗ ptsTo (p + 48#64) .full a3) =
    ptsTo p .full (a0 ++ (a1 ++ (a2 ++ a3))) := by
  symm
  rw [ptsTo_append (by simp only [List.length_append, h0, h1, h2, h3]; decide),
      ptsTo_append (by simp only [List.length_append, h1, h2, h3]; decide),
      ptsTo_append (by simp only [h2, h3]; decide)]
  rw [h0, h1, h2]
  simp only [BitVec.add_assoc]
  rfl

theorem join_swap64 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 64) :
    (ptsTo p .full (leBytes128 (rev16_128 (word128OfBytesLE bs 0))) ∗
     ptsTo (p + 16#64) .full (leBytes128 (rev16_128 (word128OfBytesLE bs 16))) ∗
     ptsTo (p + 32#64) .full (leBytes128 (rev16_128 (word128OfBytesLE bs 32))) ∗
     ptsTo (p + 48#64) .full (leBytes128 (rev16_128 (word128OfBytesLE bs 48)))) =
    ptsTo p .full (swapAdjacentPairs bs) := by
  rw [leBytes128_rev16_128, leBytes128_rev16_128, leBytes128_rev16_128, leBytes128_rev16_128]
  rw [join_four_16 p _ _ _ _
    (by rw [swapAdjacentPairs_length, leBytes128_length])
    (by rw [swapAdjacentPairs_length, leBytes128_length])
    (by rw [swapAdjacentPairs_length, leBytes128_length])
    (by rw [swapAdjacentPairs_length, leBytes128_length])]
  congr 1
  symm
  conv_lhs => rw [bytes_64_eq h]
  rw [swapAdjacentPairs_append_even _ _ (by rw [leBytes128_length]),
      swapAdjacentPairs_append_even _ _ (by rw [leBytes128_length]),
      swapAdjacentPairs_append_even _ _ (by rw [leBytes128_length])]

theorem leBytes64_rev64_eq_toBEBytes8 (x : BitVec 64) :
    leBytes64 (rev64 x) = toBEBytes 8 x := by
  have hbyte : ∀ k : Nat, k < 8 →
      (rev64 x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * (7 - k)) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { decide := true }) only [rev64, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']; rfl)
  change [(rev64 x).extractLsb' 0 8, (rev64 x).extractLsb' 8 8,
          (rev64 x).extractLsb' 16 8, (rev64 x).extractLsb' 24 8,
          (rev64 x).extractLsb' 32 8, (rev64 x).extractLsb' 40 8,
          (rev64 x).extractLsb' 48 8, (rev64 x).extractLsb' 56 8] =
         [x.extractLsb' 56 8, x.extractLsb' 48 8,
          x.extractLsb' 40 8, x.extractLsb' 32 8,
          x.extractLsb' 24 8, x.extractLsb' 16 8,
          x.extractLsb' 8 8, x.extractLsb' 0 8]
  refine congrArg₂ List.cons (hbyte 0 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 1 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 2 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 3 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 4 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 5 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 6 (by omega)) ?_
  exact congrArg₂ List.cons (hbyte 7 (by omega)) rfl

/-! ## 4. `MMAP_THRESHOLD`-Safe Monotonic Heap Cost Bounds -/

/-- Upper bound on `mallocPhysCost req` / `reallocPhysCost req` for any `req ≤ B`. -/
@[expose] def maxAllocPhysBound (B : Nat) : Nat :=
  Nat.max 1081344 (Arm64.Process.pageAlignUp (B + 20) + 16384)

theorem mallocPhysCost_le_maxAllocPhysBound {req B : Nat} (h : req ≤ B) :
    mallocPhysCost req ≤ maxAllocPhysBound B := by
  unfold mallocPhysCost maxAllocPhysBound
  by_cases hlt : req < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · simp only [hlt, ↓reduceIte]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

theorem reallocPhysCost_le_maxAllocPhysBound {req B : Nat} (h : req ≤ B) :
    reallocPhysCost req ≤ maxAllocPhysBound B :=
  mallocPhysCost_le_maxAllocPhysBound h

theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split <;> omega

theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost
  have := mallocSlotsCost_le_32 req
  omega

theorem optAllocSlotsCost_le_32 (req : Nat) : optAllocSlotsCost req ≤ 32 := by
  unfold optAllocSlotsCost
  split
  · omega
  · exact mallocSlotsCost_le_32 req

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure
