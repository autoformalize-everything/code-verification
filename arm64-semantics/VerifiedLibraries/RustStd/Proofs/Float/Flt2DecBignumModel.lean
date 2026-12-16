/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Pure `Big32x40` Model, `.rodata` Power Tables, & Byte-Slice Helpers
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignumModel`)

Shared base-`2^32` bignum representation (`bigOfNat`, `bigVal`, `Big32x40Own`, `Big32x40RawOwn`),
exact `.rodata` power-of-5/10 table proofs, `bigBufBytes` slice helpers, and pure limb arithmetic
lemmas used across `Big32x40::mul_pow2`, `Big32x40::mul_digits`, and `dragon::mul_pow10`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Canonical Symbol Names -/

abbrev big32x40MulPow2Sym : String :=
  "_RNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2"

abbrev big32x40MulDigitsSym : String :=
  "_RNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digits"

abbrev dragonMulPow10Sym : String :=
  "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10"

/-! ## 2. Pure Base-`2^32` Bignum Model & `Big32x40Own` -/

/-- Little-endian byte serialization of a list of 32-bit limbs. -/
@[expose] def u32ListBytes (ds : List (BitVec 32)) : List (BitVec 8) :=
  ds.flatMap Arm64.leBytes32

theorem u32ListBytes_nil : u32ListBytes [] = [] := rfl

theorem u32ListBytes_cons (d : BitVec 32) (ds : List (BitVec 32)) :
    u32ListBytes (d :: ds) = Arm64.leBytes32 d ++ u32ListBytes ds := rfl

theorem u32ListBytes_append (a b : List (BitVec 32)) :
    u32ListBytes (a ++ b) = u32ListBytes a ++ u32ListBytes b := by
  simp [u32ListBytes]

theorem u32ListBytes_length (ds : List (BitVec 32)) :
    (u32ListBytes ds).length = 4 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [u32ListBytes_cons, ih]
    omega

/-- Natural-number value of a little-endian base-`2^32` limb list. -/
@[expose] def bigVal : List (BitVec 32) → Nat
  | [] => 0
  | d :: ds => d.toNat + 2 ^ 32 * bigVal ds

theorem bigVal_nil : bigVal [] = 0 := rfl

theorem bigVal_cons (d : BitVec 32) (ds : List (BitVec 32)) :
    bigVal (d :: ds) = d.toNat + 2 ^ 32 * bigVal ds := rfl

theorem bigVal_append (a b : List (BitVec 32)) :
    bigVal (a ++ b) = bigVal a + 2 ^ (32 * a.length) * bigVal b := by
  induction a with
  | nil => simp [bigVal]
  | cons d ds ih =>
    simp only [List.cons_append, bigVal_cons, List.length_cons, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
    have hpow : 32 + 32 * ds.length = 32 * (ds.length + 1) := by omega
    rw [hpow, Nat.add_assoc]

theorem bigVal_replicate_zero (k : Nat) : bigVal (List.replicate k 0#32) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bigVal_cons, ih]

theorem bigVal_lt_pow (ds : List (BitVec 32)) :
    bigVal ds < 2 ^ (32 * ds.length) := by
  induction ds with
  | nil => simp [bigVal]
  | cons d ds ih =>
    simp only [bigVal_cons, List.length_cons]
    have hd : d.toNat < 2 ^ 32 := d.isLt
    have hpow : 2 ^ (32 * (ds.length + 1)) = 2 ^ 32 * 2 ^ (32 * ds.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    have hmul : 2 ^ 32 * (bigVal ds + 1) ≤ 2 ^ 32 * 2 ^ (32 * ds.length) :=
      Nat.mul_le_mul_left _ ih
    omega

/-- Canonical little-endian base-`2^32` limb list of a natural number `v` (no trailing zero limb). -/
@[expose] def bigOfNat (v : Nat) : List (BitVec 32) :=
  if h : v = 0 then []
  else BitVec.ofNat 32 v :: bigOfNat (v / 2 ^ 32)
termination_by v
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem bigOfNat_zero : bigOfNat 0 = [] := by
  unfold bigOfNat; rfl

theorem bigOfNat_pos {v : Nat} (hv : 0 < v) :
    bigOfNat v = BitVec.ofNat 32 v :: bigOfNat (v / 2 ^ 32) := by
  rw [bigOfNat]; simp [Nat.ne_of_gt hv]

theorem bigVal_bigOfNat (v : Nat) : bigVal (bigOfNat v) = v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases hv : v = 0
    · subst hv; simp [bigOfNat_zero, bigVal]
    · rw [bigOfNat_pos (Nat.pos_of_ne_zero hv), bigVal_cons]
      have hdiv : v / 2 ^ 32 < v := Nat.div_lt_self (Nat.pos_of_ne_zero hv) (by decide)
      rw [ih _ hdiv, BitVec.toNat_ofNat]
      have hdm := Nat.div_add_mod v (2 ^ 32)
      omega

/-- A limb list is canonical iff it has no trailing zero limb. -/
@[expose] def BigCanon (ds : List (BitVec 32)) : Prop :=
  ds.getLast? ≠ some 0#32

theorem bigCanon_nil : BigCanon [] := by simp [BigCanon]

theorem bigCanon_cons {d : BitVec 32} {ds : List (BitVec 32)}
    (h : ds = [] ∧ d ≠ 0#32 ∨ ds ≠ [] ∧ BigCanon ds) : BigCanon (d :: ds) := by
  unfold BigCanon at *
  rcases h with ⟨rfl, hd⟩ | ⟨hne, hc⟩
  · simpa using hd
  · rw [List.getLast?_cons_of_ne_nil hne]; exact hc

theorem bigCanon_bigOfNat (v : Nat) : BigCanon (bigOfNat v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases hv : v = 0
    · subst hv; simp [bigOfNat_zero, BigCanon]
    · rw [bigOfNat_pos (Nat.pos_of_ne_zero hv)]
      by_cases hq : v / 2 ^ 32 = 0
      · rw [hq, bigOfNat_zero]
        apply bigCanon_cons; left; refine ⟨rfl, ?_⟩
        intro heq
        have h1 : (BitVec.ofNat 32 v).toNat = 0 := by rw [heq]; rfl
        rw [BitVec.toNat_ofNat] at h1
        have hdm := Nat.div_add_mod v (2 ^ 32)
        omega
      · apply bigCanon_cons; right
        refine ⟨?_, ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hv) (by decide))⟩
        rw [bigOfNat_pos (Nat.pos_of_ne_zero hq)]; simp

theorem bigCanon_val_ge_pow {ds : List (BitVec 32)} (hc : BigCanon ds) (hne : ds ≠ []) :
    2 ^ (32 * (ds.length - 1)) ≤ bigVal ds := by
  induction ds with
  | nil => exact absurd rfl hne
  | cons d rest ih =>
    cases rest with
    | nil =>
      simp only [BigCanon, List.getLast?_singleton, ne_eq, Option.some.injEq] at hc
      have hpos : 0 < d.toNat := by
        cases h0 : d.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hc
        | succ _ => omega
      simp only [bigVal_cons, bigVal_nil, List.length_singleton, Nat.sub_self, Nat.mul_zero,
        Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
      omega
    | cons d2 rest2 =>
      have hc' : BigCanon (d2 :: rest2) := by
        unfold BigCanon at hc ⊢
        simpa [List.getLast?_cons_of_ne_nil] using hc
      have hih := ih hc' (List.cons_ne_nil _ _)
      have hih' : 2 ^ (32 * rest2.length) ≤ bigVal (d2 :: rest2) := by
        simpa only [List.length_cons, Nat.add_sub_cancel] using hih
      rw [bigVal_cons]
      have hlen : (d :: d2 :: rest2).length - 1 = rest2.length + 1 := by simp
      rw [hlen]
      have hpow : 2 ^ (32 * (rest2.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest2.length) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow]
      have hmul : 2 ^ 32 * 2 ^ (32 * rest2.length) ≤ 2 ^ 32 * bigVal (d2 :: rest2) :=
        Nat.mul_le_mul_left _ hih'
      omega

theorem bigCanon_eq_of_bigVal_eq {a b : List (BitVec 32)} (ha : BigCanon a) (hb : BigCanon b)
    (heq : bigVal a = bigVal b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons d bs =>
      have hge := bigCanon_val_ge_pow hb (List.cons_ne_nil _ _)
      have hpow : 0 < 2 ^ (32 * ((d :: bs).length - 1)) := Nat.two_pow_pos _
      rw [bigVal_nil] at heq; omega
  | cons d1 a1 ih =>
    cases b with
    | nil =>
      have hge := bigCanon_val_ge_pow ha (List.cons_ne_nil _ _)
      have hpow : 0 < 2 ^ (32 * ((d1 :: a1).length - 1)) := Nat.two_pow_pos _
      rw [bigVal_nil] at heq; omega
    | cons d2 b1 =>
      simp only [bigVal_cons] at heq
      have hd1 : d1.toNat < 2 ^ 32 := d1.isLt
      have hd2 : d2.toNat < 2 ^ 32 := d2.isLt
      have hdeq : d1 = d2 := BitVec.eq_of_toNat_eq (by omega)
      have hveq : bigVal a1 = bigVal b1 := by omega
      have ha1 : BigCanon a1 := by
        cases a1 with
        | nil => exact bigCanon_nil
        | cons _ _ => unfold BigCanon at ha ⊢; simpa [List.getLast?_cons_of_ne_nil] using ha
      have hb1 : BigCanon b1 := by
        cases b1 with
        | nil => exact bigCanon_nil
        | cons _ _ => unfold BigCanon at hb ⊢; simpa [List.getLast?_cons_of_ne_nil] using hb
      rw [hdeq, ih ha1 hb1 hveq]

theorem bigOfNat_eq_of_bigCanon {ds : List (BitVec 32)} (hc : BigCanon ds) :
    ds = bigOfNat (bigVal ds) :=
  bigCanon_eq_of_bigVal_eq hc (bigCanon_bigOfNat _) (bigVal_bigOfNat _).symm

theorem bigOfNat_length_le_iff {v k : Nat} :
    (bigOfNat v).length ≤ k ↔ v < 2 ^ (32 * k) := by
  constructor
  · intro hle
    have hlt := bigVal_lt_pow (bigOfNat v)
    rw [bigVal_bigOfNat] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 hle))
  · intro hlt
    by_cases hv : v = 0
    · subst hv; simp [bigOfNat_zero]
    · have hne : bigOfNat v ≠ [] := by rw [bigOfNat_pos (Nat.pos_of_ne_zero hv)]; simp
      have hge := bigCanon_val_ge_pow (bigCanon_bigOfNat v) hne
      rw [bigVal_bigOfNat] at hge
      by_cases hle : (bigOfNat v).length ≤ k
      · exact hle
      · have hle' : k ≤ (bigOfNat v).length - 1 := by omega
        have hpow : 2 ^ (32 * k) ≤ 2 ^ (32 * ((bigOfNat v).length - 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 hle')
        omega

/-- Ownership of a canonical zero-padded 168-byte (`0xa8`) `Big32x40` at `ptr` representing the exact
    natural number `v` (`v < 2 ^ 1280`): `size = (bigOfNat v).length` and limbs `[size..40)` are `0#32`. -/
@[expose] def Big32x40Own (ptr : BitVec 64) (v : Nat) : SepProp :=
  ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat v).length ≤ 40⌝ ∗
  ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
  ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length)

/-- Ownership of a zero-padded 168-byte (`0xa8`) `Big32x40` at `ptr` with explicit limb count
    `sz ≤ 40` (allowing leading zero limbs, as produced by `Big32x40::sub` in `dragon::format_shortest`). -/
@[expose] def Big32x40RawOwn (ptr : BitVec 64) (v sz : Nat) : SepProp :=
  ∃ₛ limbs : List (BitVec 32),
    ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = sz ∧ sz ≤ 40 ∧ bigVal limbs = v⌝ ∗
    ptsTo ptr .full (u32ListBytes (limbs ++ List.replicate (40 - sz) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 sz)

theorem big32x40Own_to_raw {ptr : BitVec 64} {v : Nat} :
    Big32x40Own ptr v ⊢ Big32x40RawOwn ptr v (bigOfNat v).length := by
  unfold Big32x40Own Big32x40RawOwn
  refine Entails.trans ?_
    (sepExists_intro (Φ := fun limbs : List (BitVec 32) =>
      ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = (bigOfNat v).length ∧ (bigOfNat v).length ≤ 40 ∧ bigVal limbs = v⌝ ∗
      ptsTo ptr .full (u32ListBytes (limbs ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
      ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length)) (bigOfNat v))
  apply pure_sepConj_elim_left; rintro ⟨hptr, hle⟩
  refine Entails.trans (by sep_perm :
    ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length) ⊢
    emp ∗
    ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
    ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length)) ?_
  exact sepConj_mono (pure_intro ⟨hptr, rfl, hle, bigVal_bigOfNat v⟩) Entails.rfl

theorem arr_eq_append_replicate_zero {arr limbs : List (BitVec 32)}
    (harr : arr.length = 40) (htake : arr.take limbs.length = limbs)
    (hzero : ∀ j, limbs.length ≤ j → (hj2 : j < 40) → arr[j]'(by omega) = 0#32) :
    arr = limbs ++ List.replicate (40 - limbs.length) 0#32 := by
  have hle : limbs.length ≤ 40 := by
    have := congrArg List.length htake
    simp only [List.length_take, harr] at this; omega
  apply List.ext_getElem
  · simp [harr, List.length_append, List.length_replicate]; omega
  · intro j hj1 hj2
    by_cases hlt : j < limbs.length
    · rw [List.getElem_append_left hlt]
      have h1 : (arr.take limbs.length)[j]'(by rw [htake]; exact hlt) = arr[j]'hj1 :=
        List.getElem_take
      rw [← h1]
      congr 1
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      exact hzero j (by omega) (by omega)

/-! ## 3. Exact `.rodata` Power-of-5 / Power-of-10 Table Verification -/

@[expose] def dragonPow10Limbs : List (BitVec 32) :=
  [1#32, 10#32, 100#32, 1000#32, 10000#32, 100000#32, 1000000#32, 10000000#32,
   100000000#32, 1000000000#32]

theorem dragonPow10_bytes_eq :
    rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.bytes = u32ListBytes dragonPow10Limbs := by
  decide +kernel

theorem dragonPow5To16_bytes_eq :
    rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.bytes = u32ListBytes (bigOfNat (5 ^ 16)) := by
  decide +kernel

theorem dragonPow5To32_bytes_eq :
    rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.bytes = u32ListBytes (bigOfNat (5 ^ 32)) := by
  decide +kernel

theorem dragonPow5To64_bytes_eq :
    rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.bytes = u32ListBytes (bigOfNat (5 ^ 64)) := by
  decide +kernel

theorem dragonPow5To128_bytes_eq :
    rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.bytes = u32ListBytes (bigOfNat (5 ^ 128)) := by
  decide +kernel

theorem dragonPow5To256_bytes_eq :
    rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.bytes = u32ListBytes (bigOfNat (5 ^ 256)) := by
  decide +kernel

theorem bigOfNat_pow5_lengths :
    (bigOfNat (5 ^ 16)).length = 2 ∧
    (bigOfNat (5 ^ 32)).length = 3 ∧
    (bigOfNat (5 ^ 64)).length = 5 ∧
    (bigOfNat (5 ^ 128)).length = 10 ∧
    (bigOfNat (5 ^ 256)).length = 19 := by
  decide +kernel

/-! ## 4. `Big32x40` Byte-Buffer Helpers -/

@[expose] def bigBufBytes (arr : List (BitVec 32)) (sz : BitVec 64) : List (BitVec 8) :=
  u32ListBytes arr ++ Arm64.leBytes64 sz

theorem bigBufBytes_length {arr : List (BitVec 32)} {sz : BitVec 64} (h : arr.length = 40) :
    (bigBufBytes arr sz).length = 168 := by
  simp [bigBufBytes, u32ListBytes_length, h]

theorem u32ListBytes_slice {arr : List (BitVec 32)} {i k : Nat} (hk : i + k ≤ arr.length) :
    AtomSep.Pure.readSlice (u32ListBytes arr) (4 * i) (4 * k) =
      u32ListBytes ((arr.drop i).take k) := by
  have h1 : arr = arr.take i ++ (arr.drop i).take k ++ arr.drop (i + k) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [h1, u32ListBytes_append, u32ListBytes_append]
  unfold AtomSep.Pure.readSlice
  have hlt1 : (u32ListBytes (arr.take i)).length = 4 * i := by
    rw [u32ListBytes_length, List.length_take]; omega
  have hlt2 : (u32ListBytes ((arr.drop i).take k)).length = 4 * k := by
    rw [u32ListBytes_length, List.length_take, List.length_drop]; omega
  rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem u32ListBytes_write {arr : List (BitVec 32)} {i : Nat} {repl : List (BitVec 32)}
    (hk : i + repl.length ≤ arr.length) :
    (u32ListBytes arr).take (4 * i) ++ u32ListBytes repl ++
        (u32ListBytes arr).drop (4 * i + 4 * repl.length) =
      u32ListBytes (arr.take i ++ repl ++ arr.drop (i + repl.length)) := by
  have h1 : arr = arr.take i ++ (arr.drop i).take repl.length ++ arr.drop (i + repl.length) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlt1 : (u32ListBytes (arr.take i)).length = 4 * i := by
    rw [u32ListBytes_length, List.length_take]; omega
  have hlt2 : (u32ListBytes ((arr.drop i).take repl.length)).length = 4 * repl.length := by
    rw [u32ListBytes_length, List.length_take, List.length_drop]; omega
  have htake : (u32ListBytes arr).take (4 * i) = u32ListBytes (arr.take i) := by
    conv => lhs; rw [h1, u32ListBytes_append, u32ListBytes_append, List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (u32ListBytes arr).drop (4 * i + 4 * repl.length) =
      u32ListBytes (arr.drop (i + repl.length)) := by
    conv => lhs; rw [h1, u32ListBytes_append, u32ListBytes_append]
    have hl : (u32ListBytes (arr.take i) ++ u32ListBytes ((arr.drop i).take repl.length)).length =
        4 * i + 4 * repl.length := by rw [List.length_append, hlt1, hlt2]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  rw [htake, hdrop, u32ListBytes_append, u32ListBytes_append]

@[expose] def pack4u32 (a0 a1 a2 a3 : BitVec 32) : BitVec 128 :=
  Arm64.word128OfBytesLE (u32ListBytes [a0, a1, a2, a3]) 0


/-! ## 4b. Shared Pure BitVec & Limb Arithmetic Lemmas -/

theorem bv64_ofNat_add {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by bv_omega

theorem bv64_ofNat_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by bv_omega

theorem bv64_ofNat_shl2 {a : Nat} :
    BitVec.ofNat 64 a <<< 2 = BitVec.ofNat 64 (4 * a) := by bv_omega

theorem bv64_ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by bv_omega

theorem bv64_ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by bv_omega


theorem bv32_zext64_trunc32 (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by bv_omega

theorem getElem_idx_eq {α : Type} {l : List α} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl


theorem bigVal_take_succ (ds : List (BitVec 32)) {i : Nat} (hi : i < ds.length) :
    bigVal (ds.take (i + 1)) = bigVal (ds.take i) + (ds[i]'hi).toNat * 2 ^ (32 * i) := by
  have htk : ds.take (i + 1) = ds.take i ++ [ds[i]'hi] := List.take_succ_eq_append_getElem hi
  rw [htk, bigVal_append, List.length_take, Nat.min_eq_left (by omega)]
  simp only [bigVal, Nat.mul_zero, Nat.add_zero]
  rw [Nat.mul_comm]

theorem bigVal_set (arr : List (BitVec 32)) {idx : Nat} (hidx : idx < arr.length) (val : BitVec 32) :
    bigVal (arr.set idx val) + (arr[idx]'hidx).toNat * 2 ^ (32 * idx) =
      bigVal arr + val.toNat * 2 ^ (32 * idx) := by
  have h1 : arr.set idx val = arr.take idx ++ val :: arr.drop (idx + 1) := by
    simp only [List.set_eq_take_append_cons_drop, hidx, ↓reduceIte]
  have h2 : arr = arr.take idx ++ (arr[idx]'hidx) :: arr.drop (idx + 1) := by
    have := List.take_append_drop idx arr
    rw [List.drop_eq_getElem_cons hidx] at this
    exact this.symm
  have htl : (arr.take idx).length = idx := by simp [List.length_take]; omega
  rw [h1, bigVal_append, htl, bigVal_cons]
  have hrhs : bigVal arr = bigVal (arr.take idx) + 2 ^ (32 * idx) * ((arr[idx]'hidx).toNat + 2 ^ 32 * bigVal (arr.drop (idx + 1))) := by
    conv => lhs; rw [h2]
    rw [bigVal_append, htl, bigVal_cons]
  rw [hrhs]
  have hmul : 2 ^ (32 * idx) * (val.toNat + 2 ^ 32 * bigVal (arr.drop (idx + 1))) =
      val.toNat * 2 ^ (32 * idx) + 2 ^ (32 * idx) * (2 ^ 32 * bigVal (arr.drop (idx + 1))) := by
    rw [Nat.mul_add, Nat.mul_comm (2 ^ (32 * idx)) val.toNat]
  have hmul2 : 2 ^ (32 * idx) * ((arr[idx]'hidx).toNat + 2 ^ 32 * bigVal (arr.drop (idx + 1))) =
      (arr[idx]'hidx).toNat * 2 ^ (32 * idx) + 2 ^ (32 * idx) * (2 ^ 32 * bigVal (arr.drop (idx + 1))) := by
    rw [Nat.mul_add, Nat.mul_comm (2 ^ (32 * idx)) (arr[idx]'hidx).toNat]
  rw [hmul, hmul2]; omega

theorem bigVal_eq_zero_of_all_zero {xs : List (BitVec 32)}
    (hz : ∀ j (hj : j < xs.length), xs[j]'hj = 0#32) : bigVal xs = 0 := by
  induction xs with
  | nil => rfl
  | cons d rest ih =>
    rw [bigVal_cons]
    have hd : d = 0#32 := hz 0 (by simp)
    have hr : bigVal rest = 0 := ih fun j hj => hz (j + 1) (by simp; omega)
    rw [hd, hr]; rfl

theorem bigVal_eq_take_of_zeros {arr : List (BitVec 32)} {sz : Nat} (hsz : sz ≤ arr.length)
    (hz : ∀ t (_ht1 : sz ≤ t) (ht2 : t < arr.length), arr[t]'ht2 = 0#32) :
    bigVal arr = bigVal (arr.take sz) := by
  have hsp : arr = arr.take sz ++ arr.drop sz := (List.take_append_drop sz arr).symm
  conv => lhs; rw [hsp]
  rw [bigVal_append]
  have hdz : bigVal (arr.drop sz) = 0 := bigVal_eq_zero_of_all_zero fun j hj => by
    rw [List.getElem_drop]; exact hz (sz + j) (by omega) (by simp at hj; omega)
  rw [hdz, Nat.mul_zero, Nat.add_zero]

theorem bigCanon_take_of_ge_pow {arr : List (BitVec 32)} {sz : Nat} (hsz1 : 1 ≤ sz)
    (hsz : sz ≤ arr.length)
    (hz : ∀ t (_ht1 : sz ≤ t) (ht2 : t < arr.length), arr[t]'ht2 = 0#32)
    (hge : 2 ^ (32 * (sz - 1)) ≤ bigVal arr) : BigCanon (arr.take sz) := by
  unfold BigCanon
  have hlen : (arr.take sz).length = sz := by simp [List.length_take]; omega
  have hne : arr.take sz ≠ [] := by intro h; simp [h] at hlen; omega
  rw [List.getLast?_eq_some_getLast hne]
  simp only [ne_eq, Option.some.injEq]
  intro h0
  rw [List.getLast_eq_getElem] at h0
  have hlast : arr[sz - 1]'(by omega) = 0#32 := by
    have hidx : (arr.take sz)[(arr.take sz).length - 1]'(by omega) = arr[sz - 1]'(by omega) := by
      rw [List.getElem_take]
      exact getElem_idx_eq (by omega) (by omega) (by omega)
    rw [← hidx]; exact h0
  have hz' : ∀ t (ht1 : sz - 1 ≤ t) (ht2 : t < arr.length), arr[t]'ht2 = 0#32 := by
    intro t ht1 ht2
    by_cases hteq : t = sz - 1
    · subst hteq; exact hlast
    · exact hz t (by omega) ht2
  have heq := bigVal_eq_take_of_zeros (sz := sz - 1) (by omega) hz'
  have hlt := bigVal_lt_pow (arr.take (sz - 1))
  rw [List.length_take, Nat.min_eq_left (by omega), ← heq] at hlt
  omega

theorem umaddl_step_arith (a b c d : BitVec 32) :
    let sum : BitVec 64 := (c.zeroExtend 64 + d.zeroExtend 64) + a.zeroExtend 64 * b.zeroExtend 64
    (sum.truncate 32).toNat + (sum >>> 32).toNat * 2 ^ 32 =
      a.toNat * b.toNat + c.toNat + d.toNat ∧
    (sum >>> 32).toNat < 2 ^ 32 := by
  dsimp only
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  have hprod_lt : a.toNat * b.toNat < 2 ^ 64 := by
    have : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsum_lt : (c.toNat + d.toNat) + a.toNat * b.toNat < 2 ^ 64 := by
    have : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have htoNat : ((c.zeroExtend 64 + d.zeroExtend 64) + a.zeroExtend 64 * b.zeroExtend 64).toNat =
      a.toNat * b.toNat + c.toNat + d.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show c.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show d.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show c.toNat + d.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hprod_lt,
        Nat.mod_eq_of_lt hsum_lt]
    omega
  constructor
  · rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, htoNat]
    have hdm := Nat.div_add_mod (a.toNat * b.toNat + c.toNat + d.toNat) (2 ^ 32)
    rw [Nat.mul_comm] at hdm; omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htoNat]
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hlt64 : a.toNat * b.toNat + c.toNat + d.toNat < 2 ^ 32 * 2 ^ 32 := by omega
    exact Nat.div_lt_of_lt_mul hlt64

theorem mul_small_step_arith (a b c : BitVec 32) :
    let sum : BitVec 64 := c.zeroExtend 64 + a.zeroExtend 64 * b.zeroExtend 64
    (sum.truncate 32).toNat + (sum >>> 32).toNat * 2 ^ 32 =
      a.toNat * b.toNat + c.toNat ∧
    (sum >>> 32).toNat < 2 ^ 32 := by
  have h := umaddl_step_arith a b c 0#32
  simpa using h

theorem ptsTo_u32_split {base : BitVec 64} {dq : Dfrac} {arr : List (BitVec 32)}
    {i : Nat} (hi : i < arr.length) (hbnd : base.toNat + 4 * arr.length ≤ 2 ^ 64) :
    ptsTo base dq (u32ListBytes arr) =
      ptsTo base dq (u32ListBytes (arr.take i)) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * i)) dq (Arm64.leBytes32 (arr[i]'hi)) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * (i + 1))) dq (u32ListBytes (arr.drop (i + 1))) := by
  have hsp : arr = arr.take i ++ (arr[i]'hi) :: arr.drop (i + 1) := by
    have := List.take_append_drop i arr
    rw [List.drop_eq_getElem_cons hi] at this
    exact this.symm
  have hlen_tk : (u32ListBytes (arr.take i)).length = 4 * i := by
    rw [u32ListBytes_length, List.length_take, Nat.min_eq_left (by omega)]
  have hlen_dr : (u32ListBytes (arr.drop (i + 1))).length = 4 * (arr.length - (i + 1)) := by
    rw [u32ListBytes_length, List.length_drop]
  conv => lhs; rw [hsp]
  rw [u32ListBytes_append, u32ListBytes_cons]
  rw [ptsTo_append (by rw [hlen_tk, List.length_append, hlen_dr]; simp [Arm64.leBytes32]; omega)]
  rw [hlen_tk]
  rw [ptsTo_append (by rw [hlen_dr]; simp [Arm64.leBytes32]; omega)]
  have haddr : base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (Arm64.leBytes32 (arr[i]'hi)).length =
      base + BitVec.ofNat 64 (4 * (i + 1)) := by
    have : (Arm64.leBytes32 (arr[i]'hi)).length = 4 := rfl
    rw [this]; bv_omega
  rw [haddr]


theorem bv64_ofNat_add1 (a : Nat) : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) :=
  bv64_ofNat_add

theorem bv64_ofNat_add4 (a : Nat) : BitVec.ofNat 64 a + 4#64 = BitVec.ofNat 64 (a + 4) :=
  bv64_ofNat_add


/-- After the `mul_small` loop processes all `sz` limbs of `v` (`1 ≤ sz ≤ 40`, `v > 0`, `m > 0`,
    `v * m < 2 ^ 1280`), either `carry = 0` and `arr.take sz = bigOfNat (v * m)`,
    or `carry ≠ 0`, `sz < 40`, and `(arr.set sz (carry.truncate 32)).take (sz + 1) = bigOfNat (v * m)`. -/
theorem mul_small_finish_canon {arr : List (BitVec 32)} {v m sz : Nat} {carry : BitVec 64}
    (harr : arr.length = 40) (hsz1 : 1 ≤ sz) (hsz40 : sz ≤ 40)
    (hv_ge : 2 ^ (32 * (sz - 1)) ≤ v) (hm_pos : 0 < m)
    (hval : bigVal (arr.take sz) + carry.toNat * 2 ^ (32 * sz) = v * m)
    (hc_lt : carry.toNat < 2 ^ 32) (hfit : v * m < 2 ^ 1280) :
    (carry = 0#64 → arr.take sz = bigOfNat (v * m)) ∧
    (carry ≠ 0#64 → sz < 40 ∧
      (arr.set sz (carry.truncate 32)).take (sz + 1) = bigOfNat (v * m)) := by
  constructor
  · intro hc0
    rw [hc0, BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero] at hval
    have hge : 2 ^ (32 * (sz - 1)) ≤ bigVal (arr.take sz) := by
      rw [hval]
      exact Nat.le_trans hv_ge (Nat.le_mul_of_pos_right v hm_pos)
    have hcanon : BigCanon (arr.take sz) := by
      unfold BigCanon
      have hlen : (arr.take sz).length = sz := by simp [List.length_take, harr]; omega
      have hne : arr.take sz ≠ [] := by intro h; simp [h] at hlen; omega
      rw [List.getLast?_eq_some_getLast hne]
      simp only [ne_eq, Option.some.injEq]
      intro h0
      have htk : arr.take sz = arr.take (sz - 1) ++ [0#32] := by
        have h1 := List.take_succ_eq_append_getElem (l := arr) (i := sz - 1) (by omega)
        have hs : sz - 1 + 1 = sz := by omega
        rw [hs] at h1
        rw [List.getLast_eq_getElem] at h0
        have hlast : arr[sz - 1]'(by omega) = 0#32 := by
          have hi : (arr.take sz)[(arr.take sz).length - 1]'(by omega) = arr[sz - 1]'(by omega) := by
            rw [List.getElem_take]; exact getElem_idx_eq (by omega) (by omega) (by omega)
          rw [← hi]; exact h0
        simpa [hlast] using h1
      have hlt := bigVal_lt_pow (arr.take (sz - 1))
      rw [List.length_take, Nat.min_eq_left (by omega)] at hlt
      rw [htk, bigVal_append, bigVal_cons, bigVal_nil, BitVec.toNat_zero,
          Nat.mul_zero, Nat.add_zero] at hge
      omega
    exact bigCanon_eq_of_bigVal_eq hcanon (bigCanon_bigOfNat _) (hval.trans (bigVal_bigOfNat _).symm)
  · intro hcnz
    have hc_pos : 0 < carry.toNat := by
      by_cases h0 : carry.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hcnz
      · omega
    have hsz_lt40 : sz < 40 := by
      by_cases hlt : sz < 40
      · exact hlt
      · have hsz_eq : sz = 40 := by omega
        rw [hsz_eq] at hval
        have h32 : 32 * 40 = 1280 := rfl
        rw [h32] at hval
        have h1 : 2 ^ (32 * 40) ≤ carry.toNat * 2 ^ (32 * 40) := Nat.le_mul_of_pos_left _ hc_pos
        rw [h32] at h1
        exact absurd (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hval)))
          (Nat.not_le_of_gt hfit)
    refine ⟨hsz_lt40, ?_⟩
    have htr_val : (carry.truncate 32).toNat = carry.toNat := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc_lt]
    have htr_ne0 : carry.truncate 32 ≠ 0#32 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [htr_val, BitVec.toNat_zero] at this; omega
    have htk : (arr.set sz (carry.truncate 32)).take (sz + 1) =
        arr.take sz ++ [carry.truncate 32] := by
      rw [List.take_succ_eq_append_getElem (by simp [harr]; omega)]
      simp only [List.getElem_set_self]
      congr 1
      apply List.ext_getElem
      · simp [List.length_take, harr]
      · intro j hj1 hj2
        simp only [List.getElem_take]
        have hj_lt : j < sz := by simp only [List.length_take, List.length_set, harr] at hj1; omega
        rw [List.getElem_set_ne (by omega)]
    have hcanon : BigCanon ((arr.set sz (carry.truncate 32)).take (sz + 1)) := by
      rw [htk]; unfold BigCanon; simp [htr_ne0]
    have hval' : bigVal ((arr.set sz (carry.truncate 32)).take (sz + 1)) = v * m := by
      rw [htk, bigVal_append, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero,
          List.length_take, Nat.min_eq_left (by omega), htr_val, Nat.mul_comm (2 ^ (32 * sz))]
      exact hval
    exact bigCanon_eq_of_bigVal_eq hcanon (bigCanon_bigOfNat _) (hval'.trans (bigVal_bigOfNat _).symm)


end VerifiedLibraries.RustStd

end
