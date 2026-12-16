/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import

/-!
# Pure Streaming Equivalence for `libcrux_sha2::hacl` & `libcrux_hmac::hmac`

Pure byte/word bridges (`shaStateBytes`, `leBytes32_rev32_eq_toBEBytes_4`), `chunks64` splitting
lemmas, `haclPadTail` / `haclUpdateLastState`, and streaming equivalence to
`CryptoGames.HMAC.sha256With` and `CryptoGames.HMAC.hmacWith` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclPure

open Arm64 (leBytes32 rev32_64)
open AtomSep (Dfrac ptsTo ptsToU32)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256Pad sha256With hmacWith)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math
  (sha256CompressState chunks64_eq_map_range)

/-! ## 1. Little-Endian `ShaState` Byte Encoding & Big-Endian `rev32` Bridge -/

/-- 32-byte in-memory representation of a `ShaState` (`&mut [u32; 8]` on AArch64):
eight 4-byte little-endian words concatenated in order. -/
@[expose] def shaStateBytes (st : ShaState) : List (BitVec 8) :=
  st.toList.flatMap leBytes32

@[simp] theorem length_shaStateBytes (st : ShaState) :
    (shaStateBytes st).length = 32 := by
  rcases st with ⟨ws, hlen⟩
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hlen)
  rfl

theorem shaStateBytes_eq_append8 (st : ShaState) :
    shaStateBytes st =
      leBytes32 (st.toList.getD 0 0#32) ++ leBytes32 (st.toList.getD 1 0#32) ++
      leBytes32 (st.toList.getD 2 0#32) ++ leBytes32 (st.toList.getD 3 0#32) ++
      leBytes32 (st.toList.getD 4 0#32) ++ leBytes32 (st.toList.getD 5 0#32) ++
      leBytes32 (st.toList.getD 6 0#32) ++ leBytes32 (st.toList.getD 7 0#32) := by
  rcases st with ⟨ws, hlen⟩
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hlen)
  rfl

theorem ptsTo_shaStateBytes_eq_cells32 (stA : BitVec 64) (dq : Dfrac) (st : ShaState) :
    ptsTo stA dq (shaStateBytes st) =
      (ptsToU32 stA dq (st.toList.getD 0 0#32) ∗
       ptsToU32 (stA + 4#64) dq (st.toList.getD 1 0#32) ∗
       ptsToU32 (stA + 8#64) dq (st.toList.getD 2 0#32) ∗
       ptsToU32 (stA + 12#64) dq (st.toList.getD 3 0#32) ∗
       ptsToU32 (stA + 16#64) dq (st.toList.getD 4 0#32) ∗
       ptsToU32 (stA + 20#64) dq (st.toList.getD 5 0#32) ∗
       ptsToU32 (stA + 24#64) dq (st.toList.getD 6 0#32) ∗
       ptsToU32 (stA + 28#64) dq (st.toList.getD 7 0#32)) := by
  rw [shaStateBytes_eq_append8 st]
  simp only [List.append_assoc]
  iterate 7
    rw [AtomSep.ptsTo_append (by simp)]
    simp only [AtomSep.length_leBytes32, BitVec.add_assoc]
  rfl

theorem leBytes32_rev32_eq_toBEBytes_4 (w : BitVec 32) :
    leBytes32 ((rev32_64 (w.zeroExtend 64)).truncate 32) = toBEBytes 4 w := by
  have hz (k : Nat) (hk : k + 8 ≤ 64) : (w.zeroExtend 64).extractLsb' k 8 = w.extractLsb' k 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show k + i < 64 by omega]
  have htail {m : Nat} (p : BitVec m) (b3 b2 b1 b0 : BitVec 8) :
      (p ++ b3 ++ b2 ++ b1 ++ b0).truncate 32 = b3 ++ b2 ++ b1 ++ b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_append]
    by_cases h8 : i < 8; · simp [h8]
    by_cases h16 : i - 8 < 8; · simp [h8, h16]
    by_cases h24 : i - 8 - 8 < 8; · simp [h8, h16, h24]
    simp [h8, h16, h24, show i - 8 - 8 - 8 < 8 by omega]
  have hle (b3 b2 b1 b0 : BitVec 8) : leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
    unfold leBytes32
    rw [BitVec.extractLsb'_append_eq_right,
        BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 8), Nat.sub_self,
        BitVec.extractLsb'_append_eq_right,
        BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16), show 16 - 8 = 8 from rfl,
        BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 8), Nat.sub_self,
        BitVec.extractLsb'_append_eq_right,
        BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24), show 24 - 8 = 16 from rfl,
        BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16), show 16 - 8 = 8 from rfl,
        BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 8), Nat.sub_self,
        show b3.extractLsb' 0 8 = b3 by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]
  unfold rev32_64
  rw [hz 0 (by omega), hz 8 (by omega), hz 16 (by omega), hz 24 (by omega), htail, hle]; rfl

/-! ## 2. `chunks64` Splitting & Output-Length Lemmas -/

theorem chunks64_of_length_lt {bs : List (BitVec 8)} (h : bs.length < 64) :
    chunks64 bs = [] := by
  rw [chunks64_eq_map_range, Nat.div_eq_of_lt h, List.range_zero, List.map_nil]

theorem chunks64_cons_take_drop {bs : List (BitVec 8)} (h : 64 ≤ bs.length) :
    chunks64 bs = bs.take 64 :: chunks64 (bs.drop 64) := by
  rw [chunks64_eq_map_range, chunks64_eq_map_range, List.length_drop,
      show bs.length / 64 = (bs.length - 64) / 64 + 1 by omega,
      List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, List.drop_zero, Function.comp_def, List.drop_drop]
  congr 2; funext b; rw [show 64 + 64 * b = 64 * (b + 1) by omega]

theorem chunks64_append_of_dvd (xs ys : List (BitVec 8)) (hdvd : xs.length % 64 = 0) :
    chunks64 (xs ++ ys) = chunks64 xs ++ chunks64 ys := by
  have go : ∀ k (xs : List (BitVec 8)), xs.length ≤ k → xs.length % 64 = 0 →
      chunks64 (xs ++ ys) = chunks64 xs ++ chunks64 ys := by
    intro k; induction k with
    | zero =>
      intro xs hle _
      have hnil := List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
      subst hnil; simp [chunks64_of_length_lt]
    | succ k ih =>
      intro xs hle hd
      by_cases h64 : xs.length < 64
      · have hnil := List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
        subst hnil; simp [chunks64_of_length_lt]
      · have hge : 64 ≤ xs.length := by omega
        rw [chunks64_cons_take_drop (by rw [List.length_append]; omega),
            chunks64_cons_take_drop hge, List.take_append_of_le_length hge,
            List.drop_append_of_le_length hge, List.cons_append,
            ih (xs.drop 64) (by simp; omega) (by simp; omega)]
  exact go xs.length xs (Nat.le_refl _) hdvd

theorem chunks64_exact_one (bs : List (BitVec 8)) (h : bs.length = 64) :
    chunks64 bs = [bs] := by
  rw [chunks64_cons_take_drop (by omega), List.take_of_length_le (by omega),
      chunks64_of_length_lt (by simp [h])]

theorem chunks64_exact_two (bs : List (BitVec 8)) (h : bs.length = 128) :
    chunks64 bs = [bs.take 64, bs.drop 64] := by
  rw [chunks64_cons_take_drop (by omega), chunks64_exact_one (bs.drop 64) (by simp [h])]

theorem chunks64_take_succ_blocks (bs : List (BitVec 8)) (k : Nat)
    (h : 64 * (k + 1) ≤ bs.length) :
    chunks64 (bs.take (64 * (k + 1))) =
      bs.take 64 :: chunks64 ((bs.drop 64).take (64 * k)) := by
  have hlen : (bs.take (64 * (k + 1))).length = 64 * (k + 1) := List.length_take_of_le h
  rw [chunks64_cons_take_drop (by omega), List.take_take,
      show min 64 (64 * (k + 1)) = 64 by omega, List.drop_take,
      show 64 * (k + 1) - 64 = 64 * k by omega]

theorem sha256With_length (F : ShaState → List (BitVec 8) → ShaState) (m : List (BitVec 8)) :
    (sha256With F m).length = 32 := by
  unfold sha256With
  have hlen : ((chunks64 (sha256Pad m)).foldl F sha256IV).toList.length = 8 :=
    ((chunks64 (sha256Pad m)).foldl F sha256IV).2
  rcases h : ((chunks64 (sha256Pad m)).foldl F sha256IV).toList with
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (rw [h] at hlen; try (simp at hlen))
  simp [toBEBytes]

theorem hmacWith_length (F : ShaState → List (BitVec 8) → ShaState) (k m : List (BitVec 8)) :
    (hmacWith F k m).length = 32 :=
  sha256With_length F _

/-! ## 3. `sha256_update_last` Padding Tail & Streaming Equivalence -/

/-- The 64-byte (`rem.length < 56`) or 128-byte (`56 ≤ rem.length ≤ 64`) padded tail buffer
constructed on the stack by `libcrux_sha2::hacl::sha256_update_last`. -/
@[expose] def haclPadTail (totlen : Nat) (rem : List (BitVec 8)) : List (BitVec 8) :=
  let zlen := if rem.length < 56 then 55 - rem.length else 119 - rem.length
  rem ++ [0x80#8] ++ List.replicate zlen 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * totlen))

/-- Pure state transition of `sha256_update_last`: 1 compression call when `rem.length < 56`,
2 compression calls when `56 ≤ rem.length ≤ 64`. -/
@[expose] def haclUpdateLastState (F : ShaState → List (BitVec 8) → ShaState)
    (totlen : Nat) (rem : List (BitVec 8)) (st : ShaState) : ShaState :=
  let pad := haclPadTail totlen rem
  if rem.length < 56 then F st pad else F (F st (pad.take 64)) (pad.drop 64)

private theorem toBEBytes_8_length (w : BitVec 64) : (toBEBytes 8 w).length = 8 := by
  simp [toBEBytes]

theorem haclPadTail_length_lt56 (totlen : Nat) {rem : List (BitVec 8)} (h : rem.length < 56) :
    (haclPadTail totlen rem).length = 64 := by
  unfold haclPadTail
  simp only [h, ↓reduceIte, List.length_append, List.length_singleton, List.length_replicate,
    toBEBytes_8_length]
  omega

theorem haclPadTail_length_ge56 (totlen : Nat) {rem : List (BitVec 8)}
    (hlo : 56 ≤ rem.length) (hhi : rem.length ≤ 64) :
    (haclPadTail totlen rem).length = 128 := by
  unfold haclPadTail
  simp only [show ¬rem.length < 56 by omega, ↓reduceIte, List.length_append,
    List.length_singleton, List.length_replicate, toBEBytes_8_length]
  omega

theorem sha256Pad_append_eq_haclPadTail (pref rem : List (BitVec 8))
    (hpref : pref.length % 64 = 0) (hrem : rem.length ≤ 64) :
    sha256Pad (pref ++ rem) = pref ++ haclPadTail (pref.length + rem.length) rem := by
  unfold sha256Pad haclPadTail
  have hz : (119 - (pref.length + rem.length) % 64) % 64 =
      (if rem.length < 56 then 55 - rem.length else 119 - rem.length) := by split <;> omega
  rw [List.length_append, hz]
  dsimp only
  rw [show (128 : BitVec 8) = 0x80#8 from rfl, show (0 : BitVec 8) = 0#8 from rfl]
  simp only [List.append_assoc]

theorem foldl_chunks64_haclPadTail_eq (F : ShaState → List (BitVec 8) → ShaState)
    (totlen : Nat) (rem : List (BitVec 8)) (st : ShaState) (hrem : rem.length ≤ 64) :
    (chunks64 (haclPadTail totlen rem)).foldl F st = haclUpdateLastState F totlen rem st := by
  unfold haclUpdateLastState
  by_cases h56 : rem.length < 56
  · simp only [h56, ↓reduceIte, chunks64_exact_one _ (haclPadTail_length_lt56 totlen h56),
      List.foldl_cons, List.foldl_nil]
  · simp only [h56, ↓reduceIte, chunks64_exact_two _ (haclPadTail_length_ge56 totlen (by omega) hrem),
      List.foldl_cons, List.foldl_nil]

theorem haclStreaming_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (pref rem : List (BitVec 8)) (hpref : pref.length % 64 = 0) (hrem : rem.length ≤ 64) :
    (haclUpdateLastState F (pref.length + rem.length) rem
      ((chunks64 pref).foldl F sha256IV)).toList.flatMap (toBEBytes 4) =
      sha256With F (pref ++ rem) := by
  unfold sha256With
  rw [sha256Pad_append_eq_haclPadTail pref rem hpref hrem,
      chunks64_append_of_dvd pref _ hpref, List.foldl_append,
      foldl_chunks64_haclPadTail_eq F _ rem _ hrem]

theorem haclHash256Pure_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (msg : List (BitVec 8)) :
    let nbytes := 64 * (msg.length / 64)
    (haclUpdateLastState F msg.length (msg.drop nbytes)
      ((chunks64 (msg.take nbytes)).foldl F sha256IV)).toList.flatMap (toBEBytes 4) =
      sha256With F msg := by
  dsimp only
  let nbytes := 64 * (msg.length / 64)
  have hle : nbytes ≤ msg.length := Nat.mul_div_le msg.length 64
  have ht : (msg.take nbytes).length = nbytes := List.length_take_of_le hle
  have hd : (msg.drop nbytes).length = msg.length - nbytes := List.length_drop
  have hs := haclStreaming_eq_sha256With F (msg.take nbytes) (msg.drop nbytes)
    (by rw [ht]; omega) (by rw [hd]; omega)
  rwa [show (msg.take nbytes).length + (msg.drop nbytes).length = msg.length by omega,
       List.take_append_drop] at hs

theorem hmacInnerEmpty_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (ipad : List (BitVec 8)) (hipad : ipad.length = 64) :
    (haclUpdateLastState F 64 ipad sha256IV).toList.flatMap (toBEBytes 4) =
      sha256With F (ipad ++ []) := by
  have h := haclStreaming_eq_sha256With F [] ipad (by decide) (by omega)
  rw [chunks64_of_length_lt (by decide), List.foldl_nil, List.nil_append, List.length_nil,
      Nat.zero_add, hipad] at h
  rwa [List.append_nil]

theorem hmacInnerNonEmpty_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (ipad data : List (BitVec 8)) (hipad : ipad.length = 64) (hpos : 0 < data.length) :
    let nblk := 64 * ((data.length - 1) / 64)
    (haclUpdateLastState F (64 + data.length) (data.drop nblk)
      ((chunks64 (data.take nblk)).foldl F (F sha256IV ipad))).toList.flatMap (toBEBytes 4) =
      sha256With F (ipad ++ data) := by
  dsimp only
  let nblk := 64 * ((data.length - 1) / 64)
  have hlt : nblk < data.length := by have := Nat.mul_div_le (data.length - 1) 64; omega
  have hrem_le : (data.drop nblk).length ≤ 64 := by
    rw [List.length_drop]; have := Nat.div_mul_le_self (data.length - 1) 64; omega
  have ht : (data.take nblk).length = nblk := List.length_take_of_le (by omega)
  have hfold : (chunks64 (ipad ++ data.take nblk)).foldl F sha256IV =
      (chunks64 (data.take nblk)).foldl F (F sha256IV ipad) := by
    rw [chunks64_append_of_dvd ipad _ (by omega), List.foldl_append,
        chunks64_exact_one ipad hipad, List.foldl_cons, List.foldl_nil]
  have hs := haclStreaming_eq_sha256With F (ipad ++ data.take nblk) (data.drop nblk)
    (by rw [List.length_append, hipad, ht]; omega) hrem_le
  rwa [hfold, show (ipad ++ data.take nblk).length + (data.drop nblk).length = 64 + data.length by
        rw [List.length_append, hipad, ht, List.length_drop]; omega,
       List.append_assoc, List.take_append_drop] at hs

theorem hmacOuter_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (opad inner : List (BitVec 8)) (hopad : opad.length = 64) (hinner : inner.length = 32) :
    (haclUpdateLastState F 96 inner (F sha256IV opad)).toList.flatMap (toBEBytes 4) =
      sha256With F (opad ++ inner) := by
  have hs := haclStreaming_eq_sha256With F opad inner (by omega) (by omega)
  rwa [chunks64_exact_one opad hopad, List.foldl_cons, List.foldl_nil,
       show opad.length + inner.length = 96 by omega] at hs

/-! ## 4. Pure `libcrux_hmac::hmac` (`Algorithm::Sha256`) Streaming Model & Equivalence -/

@[expose] def libcruxHmacKeyBlock (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) : List (BitVec 8) :=
  if 64 < key.length then
    let nbytes := 64 * (key.length / 64)
    (haclUpdateLastState F key.length (key.drop nbytes)
      ((chunks64 (key.take nbytes)).foldl F sha256IV)).toList.flatMap (toBEBytes 4) ++
      List.replicate 32 0#8
  else
    key ++ List.replicate (64 - key.length) 0#8

@[expose] def libcruxHmacInnerPure (F : ShaState → List (BitVec 8) → ShaState)
    (ipad data : List (BitVec 8)) : List (BitVec 8) :=
  if data.isEmpty then
    (haclUpdateLastState F 64 ipad sha256IV).toList.flatMap (toBEBytes 4)
  else
    let nblk := 64 * ((data.length - 1) / 64)
    (haclUpdateLastState F (64 + data.length) (data.drop nblk)
      ((chunks64 (data.take nblk)).foldl F (F sha256IV ipad))).toList.flatMap (toBEBytes 4)

@[expose] def libcruxHmacPure (F : ShaState → List (BitVec 8) → ShaState)
    (key data : List (BitVec 8)) : List (BitVec 8) :=
  let k₀ := libcruxHmacKeyBlock F key
  let ipad := k₀.map (· ^^^ 0x36#8)
  let opad := k₀.map (· ^^^ 0x5c#8)
  let inner := libcruxHmacInnerPure F ipad data
  (haclUpdateLastState F 96 inner (F sha256IV opad)).toList.flatMap (toBEBytes 4)

theorem libcruxHmacKeyBlock_eq (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) :
    libcruxHmacKeyBlock F key =
      (let k' := if 64 < key.length then sha256With F key else key
       k' ++ List.replicate (64 - k'.length) 0) := by
  unfold libcruxHmacKeyBlock
  rw [show (0 : BitVec 8) = 0#8 from rfl]
  by_cases hgt : 64 < key.length
  · simp only [hgt, ↓reduceIte, haclHash256Pure_eq_sha256With, sha256With_length]
  · simp only [hgt, ↓reduceIte]

theorem libcruxHmacKeyBlock_length (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) :
    (libcruxHmacKeyBlock F key).length = 64 := by
  unfold libcruxHmacKeyBlock
  by_cases hgt : 64 < key.length
  · simp only [hgt, ↓reduceIte, List.length_append, List.length_replicate,
      haclHash256Pure_eq_sha256With, sha256With_length]
  · simp only [hgt, ↓reduceIte, List.length_append, List.length_replicate]; omega

theorem libcruxHmacInnerPure_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (ipad data : List (BitVec 8)) (hipad : ipad.length = 64) :
    libcruxHmacInnerPure F ipad data = sha256With F (ipad ++ data) := by
  unfold libcruxHmacInnerPure
  rcases data with _ | ⟨b, bs⟩
  · simp only [List.isEmpty_nil, ↓reduceIte]; exact hmacInnerEmpty_eq_sha256With F ipad hipad
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact hmacInnerNonEmpty_eq_sha256With F ipad (b :: bs) hipad (by simp)

theorem libcruxHmacPure_eq_hmacWith (key data : List (BitVec 8)) :
    libcruxHmacPure sha256CompressState key data =
      hmacWith sha256CompressState key data := by
  unfold libcruxHmacPure hmacWith; dsimp only
  have hk0 := libcruxHmacKeyBlock_length sha256CompressState key
  rw [libcruxHmacInnerPure_eq_sha256With sha256CompressState _ data (by rw [List.length_map, hk0]),
      hmacOuter_eq_sha256With sha256CompressState _ _ (by rw [List.length_map, hk0])
        (sha256With_length sha256CompressState _),
      libcruxHmacKeyBlock_eq sha256CompressState key]
  rfl

end LibsignalBinary.Proofs.Crypto.Sha2.HaclPure
