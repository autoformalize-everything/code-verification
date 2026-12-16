/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR

/-!
# ProofLib V4 Core Pure Evaluation Laws & Algebraic Identities (`ProofLib.Core.V4.Core.Eval`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Purpose**: Complete total-evaluation laws, `LawfulBEq` instances, little-endian byte-codec
  round-trips, bitvector arithmetic/unary/shift/rotate identities, fixed-polarity carry/borrow
  bridges (`adc`/`sbb`), exploded-flag comparison fusion rules, cast & `bvInsertBits` /
  `insertLane128` bitfield algebra, `parity8`, `select`, and boolean operator laws for
  `ProofLib.V4.CorePureOp`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

open AsmCore

/-! ## 1. `LawfulBEq` Instances for Frozen V4 Core Enums -/

instance : LawfulBEq W where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq MemW where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Ty where
  eq_of_beq {a b} h := by
    cases a with
    | int w1 =>
        cases b with
        | int w2 =>
            have hw : (w1 == w2) = true := h
            rw [beq_iff_eq] at hw
            exact congrArg Ty.int hw
        | v128 => cases h
        | bool => cases h
    | v128 =>
        cases b with
        | v128 => rfl
        | _ => cases h
    | bool =>
        cases b with
        | bool => rfl
        | _ => cases h
  rfl {a} := by
    cases a with
    | int w => change (w == w) = true; exact beq_self_eq_true w
    | v128 => rfl
    | bool => rfl

instance : LawfulBEq RawEffect where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq RawTiming where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

/-! ## 2. Width, `Val` Extraction, & Little-Endian Byte-Codec Round-Trips -/

theorem MemW.bytes_mul_eight (w : MemW) : w.bytes * 8 = w.bits := by
  cases w <;> rfl

namespace Val

theorem as64_int (v : BitVec 64) : Val.as64 (.int .w64 v) = v := rfl
theorem as128_v128 (v : BitVec 128) : Val.as128 (.v128 v) = v := rfl
theorem asBool_bool (b : Bool) : Val.asBool (.bool b) = b := rfl

theorem eq_int_of_ty {v : Val} {w : W} (h : v.ty = .int w) :
    ∃ x : BitVec w.bits, v = .int w x := by
  cases v with
  | int w' x =>
      cases h
      exact ⟨x, rfl⟩
  | v128 _ => cases h
  | bool _ => cases h

theorem eq_v128_of_ty {v : Val} (h : v.ty = .v128) :
    ∃ x : BitVec 128, v = .v128 x := by
  cases v with
  | v128 x => exact ⟨x, rfl⟩
  | _ => cases h

theorem eq_bool_of_ty {v : Val} (h : v.ty = .bool) :
    ∃ b : Bool, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | _ => cases h

theorem int_asInt_of_ty {v : Val} {w : W} (h : v.ty = .int w) :
    Val.int w (v.asInt w) = v := by
  obtain ⟨x, rfl⟩ := eq_int_of_ty h
  simp [Val.asInt_int]

theorem v128_as128_of_ty {v : Val} (h : v.ty = .v128) :
    Val.v128 v.as128 = v := by
  obtain ⟨x, rfl⟩ := eq_v128_of_ty h
  rfl

theorem bool_asBool_of_ty {v : Val} (h : v.ty = .bool) :
    Val.bool v.asBool = v := by
  obtain ⟨b, rfl⟩ := eq_bool_of_ty h
  rfl

private theorem word16OfBytesLE_getLsbD (xs : List (BitVec 8)) (off i : Nat) (hi : i < 16) :
    (AsmCore.word16OfBytesLE xs off).getLsbD i =
      (xs.getD (off + i / 8) 0#8).getLsbD (i % 8) := by
  simp only [AsmCore.word16OfBytesLE, BitVec.getLsbD_append]
  by_cases h : i < 8
  · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · have hd : i / 8 = 1 := by omega
    have hm : i % 8 = i - 8 := by omega
    simp [h, hd, hm]

private theorem word32OfBytesLE_getLsbD (xs : List (BitVec 8)) (off i : Nat) (hi : i < 32) :
    (AsmCore.word32OfBytesLE xs off).getLsbD i =
      (xs.getD (off + i / 8) 0#8).getLsbD (i % 8) := by
  simp only [AsmCore.word32OfBytesLE, BitVec.getLsbD_append]
  by_cases h1 : i < 8
  · simp [h1, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]
  · by_cases h2 : i < 16
    · have hd : i / 8 = 1 := by omega
      have hm : i % 8 = i - 8 := by omega
      have hsub : i - 8 < 8 := by omega
      simp [h1, hsub, hd, hm]
    · by_cases h3 : i < 24
      · have hd : i / 8 = 2 := by omega
        have hm : i % 8 = i - 16 := by omega
        have hsub1 : ¬ (i - 8 < 8) := by omega
        have hsub2 : i - 16 < 8 := by omega
        have hsub3 : i - 8 - 8 = i - 16 := by omega
        simp [h1, hsub1, hsub3, hsub2, hd, hm]
      · have hd : i / 8 = 3 := by omega
        have hm : i % 8 = i - 24 := by omega
        have hsub1 : ¬ (i - 8 < 8) := by omega
        have hsub2 : ¬ (i - 8 - 8 < 8) := by omega
        have hsub3 : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h1, hsub1, hsub2, hsub3, hd, hm]

private theorem word64OfBytesLE_getLsbD (xs : List (BitVec 8)) (off i : Nat) (hi : i < 64) :
    (AsmCore.word64OfBytesLE xs off).getLsbD i =
      (xs.getD (off + i / 8) 0#8).getLsbD (i % 8) := by
  simp only [AsmCore.word64OfBytesLE, BitVec.getLsbD_append]
  by_cases h : i < 32
  · simp only [h, ↓reduceIte]
    exact word32OfBytesLE_getLsbD xs off i h
  · simp only [h, ↓reduceIte]
    rw [word32OfBytesLE_getLsbD xs (off + 4) (i - 32) (by omega)]
    have h1 : off + 4 + (i - 32) / 8 = off + i / 8 := by omega
    have h2 : (i - 32) % 8 = i % 8 := by omega
    rw [h1, h2]

private theorem word128OfBytesLE_getLsbD (xs : List (BitVec 8)) (off i : Nat) (hi : i < 128) :
    (AsmCore.word128OfBytesLE xs off).getLsbD i =
      (xs.getD (off + i / 8) 0#8).getLsbD (i % 8) := by
  simp only [AsmCore.word128OfBytesLE, BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp only [h, ↓reduceIte]
    exact word64OfBytesLE_getLsbD xs off i h
  · simp only [h, ↓reduceIte]
    rw [word64OfBytesLE_getLsbD xs (off + 8) (i - 64) (by omega)]
    have h1 : off + 8 + (i - 64) / 8 = off + i / 8 := by omega
    have h2 : (i - 64) % 8 = i % 8 := by omega
    rw [h1, h2]

private theorem leBytes16_getD (v : BitVec 16) (k : Nat) (hk : k < 2) :
    (AsmCore.leBytes16 v).getD k 0#8 = v.extractLsb' (k * 8) 8 := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => omega

private theorem leBytes32_getD (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (AsmCore.leBytes32 v).getD k 0#8 = v.extractLsb' (k * 8) 8 := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => omega

private theorem leBytes64_getD (v : BitVec 64) (k : Nat) (hk : k < 8) :
    (AsmCore.leBytes64 v).getD k 0#8 = v.extractLsb' (k * 8) 8 := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | k + 8 => omega

private theorem extractLsb'_extractLsb'_8 {n : Nat} (v : BitVec n)
    (off1 off2 : Nat) (h : off2 + 8 ≤ 64) :
    (v.extractLsb' off1 64).extractLsb' off2 8 = v.extractLsb' (off1 + off2) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show off2 + i < 64 by omega]
  congr 1; omega

private theorem leBytes128_getD (v : BitVec 128) (k : Nat) (hk : k < 16) :
    (AsmCore.leBytes128 v).getD k 0#8 = v.extractLsb' (k * 8) 8 := by
  unfold AsmCore.leBytes128
  have hLen : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := rfl
  by_cases h : k < 8
  · simp only [List.getD, List.getElem?_append_left (hLen ▸ h)]
    change (AsmCore.leBytes64 (v.extractLsb' 0 64)).getD k 0#8 = v.extractLsb' (k * 8) 8
    rw [leBytes64_getD _ k h, extractLsb'_extractLsb'_8 v 0 (k * 8) (by omega), Nat.zero_add]
  · have hge : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length ≤ k := by rw [hLen]; omega
    simp only [List.getD, List.getElem?_append_right hge, hLen]
    change (AsmCore.leBytes64 (v.extractLsb' 64 64)).getD (k - 8) 0#8 = v.extractLsb' (k * 8) 8
    rw [leBytes64_getD _ (k - 8) (by omega),
        extractLsb'_extractLsb'_8 v 64 ((k - 8) * 8) (by omega)]
    congr 1; omega

private theorem word16OfBytesLE_leBytes16 (v : BitVec 16) :
    AsmCore.word16OfBytesLE (AsmCore.leBytes16 v) 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word16OfBytesLE_getLsbD _ 0 i hi, Nat.zero_add, leBytes16_getD v (i / 8) (by omega),
      BitVec.getLsbD_extractLsb']
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  simp only [hm, decide_true, Bool.true_and]
  congr 1; omega

private theorem word32OfBytesLE_leBytes32 (v : BitVec 32) :
    AsmCore.word32OfBytesLE (AsmCore.leBytes32 v) 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word32OfBytesLE_getLsbD _ 0 i hi, Nat.zero_add, leBytes32_getD v (i / 8) (by omega),
      BitVec.getLsbD_extractLsb']
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  simp only [hm, decide_true, Bool.true_and]
  congr 1; omega

private theorem word64OfBytesLE_leBytes64 (v : BitVec 64) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes64 v) 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word64OfBytesLE_getLsbD _ 0 i hi, Nat.zero_add, leBytes64_getD v (i / 8) (by omega),
      BitVec.getLsbD_extractLsb']
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  simp only [hm, decide_true, Bool.true_and]
  congr 1; omega

private theorem word128OfBytesLE_leBytes128 (v : BitVec 128) :
    AsmCore.word128OfBytesLE (AsmCore.leBytes128 v) 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word128OfBytesLE_getLsbD _ 0 i hi, Nat.zero_add, leBytes128_getD v (i / 8) (by omega),
      BitVec.getLsbD_extractLsb']
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  simp only [hm, decide_true, Bool.true_and]
  congr 1; omega

/-- Decoding the little-endian byte encoding of a well-typed value recovers the original value. -/
theorem decodeLE_encodeLE (w : MemW) {v : Val} (hty : v.ty = w.toTy) :
    Val.decodeLE w (Val.encodeLE w v) = v := by
  cases w with
  | w8 =>
      obtain ⟨x, rfl⟩ := eq_int_of_ty hty
      simp [Val.decodeLE, Val.encodeLE, Val.asInt_int]
  | w16 =>
      obtain ⟨x, rfl⟩ := eq_int_of_ty hty
      simp only [Val.decodeLE, Val.encodeLE, Val.asInt_int, word16OfBytesLE_leBytes16]
  | w32 =>
      obtain ⟨x, rfl⟩ := eq_int_of_ty hty
      simp only [Val.decodeLE, Val.encodeLE, Val.asInt_int, word32OfBytesLE_leBytes32]
  | w64 =>
      obtain ⟨x, rfl⟩ := eq_int_of_ty hty
      simp only [Val.decodeLE, Val.encodeLE, Val.as64, word64OfBytesLE_leBytes64]
  | w128 =>
      obtain ⟨x, rfl⟩ := eq_v128_of_ty hty
      simp only [Val.decodeLE, Val.encodeLE, Val.as128, word128OfBytesLE_leBytes128]

private theorem encodeLE_decodeLE_byte {n : Nat} (xs : List (BitVec 8))
    (word : BitVec n)
    (hWord : ∀ i, i < n → word.getLsbD i = (xs.getD (i / 8) 0#8).getLsbD (i % 8))
    (k : Nat) (hk : k * 8 + 8 ≤ n) :
    word.extractLsb' (k * 8) 8 = xs.getD k 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [hWord (k * 8 + i) (by omega)]
  have h1 : (k * 8 + i) / 8 = k := by omega
  have h2 : (k * 8 + i) % 8 = i := by omega
  rw [h1, h2]

private theorem list_eq_of_getD {α : Type} (d : α) (xs ys : List α)
    (hLen : xs.length = ys.length)
    (hGet : ∀ k, k < xs.length → xs.getD k d = ys.getD k d) :
    xs = ys := by
  apply List.ext_getElem hLen
  intro k h1 h2
  have h := hGet k h1
  simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD] at h
  exact h

/-- Encoding a decoded `w.bytes`-length byte slice recovers the exact original byte list. -/
theorem encodeLE_decodeLE (w : MemW) {bs : List (BitVec 8)} (hLen : bs.length = w.bytes) :
    Val.encodeLE w (Val.decodeLE w bs) = bs := by
  apply list_eq_of_getD 0#8
  · rw [Val.encodeLE_length, hLen]
  · intro k hk
    rw [Val.encodeLE_length] at hk
    cases w with
    | w8 =>
        have hk0 : k = 0 := by simp [MemW.bytes] at hk; omega
        subst hk0
        simp [Val.encodeLE, Val.decodeLE, Val.asInt_int, List.getD]
    | w16 =>
        simp only [Val.encodeLE, Val.decodeLE, Val.asInt_int]
        change (AsmCore.leBytes16 (AsmCore.word16OfBytesLE bs 0)).getD k 0#8 = bs.getD k 0#8
        rw [leBytes16_getD _ k hk]
        exact encodeLE_decodeLE_byte bs _ (fun i hi => by
          simpa using word16OfBytesLE_getLsbD bs 0 i hi) k (by simp [MemW.bytes] at hk; omega)
    | w32 =>
        simp only [Val.encodeLE, Val.decodeLE, Val.asInt_int]
        change (AsmCore.leBytes32 (AsmCore.word32OfBytesLE bs 0)).getD k 0#8 = bs.getD k 0#8
        rw [leBytes32_getD _ k hk]
        exact encodeLE_decodeLE_byte bs _ (fun i hi => by
          simpa using word32OfBytesLE_getLsbD bs 0 i hi) k (by simp [MemW.bytes] at hk; omega)
    | w64 =>
        simp only [Val.encodeLE, Val.decodeLE, Val.as64]
        change (AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0)).getD k 0#8 = bs.getD k 0#8
        rw [leBytes64_getD _ k hk]
        exact encodeLE_decodeLE_byte bs _ (fun i hi => by
          simpa using word64OfBytesLE_getLsbD bs 0 i hi) k (by simp [MemW.bytes] at hk; omega)
    | w128 =>
        simp only [Val.encodeLE, Val.decodeLE, Val.as128]
        change (AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 0)).getD k 0#8 = bs.getD k 0#8
        rw [leBytes128_getD _ k hk]
        exact encodeLE_decodeLE_byte bs _ (fun i hi => by
          simpa using word128OfBytesLE_getLsbD bs 0 i hi) k (by simp [MemW.bytes] at hk; omega)

end Val

/-! ## 3. Complete `evalBinOp` Algebraic Laws -/

theorem evalBinOp_add_comm (w : W) (a b : BitVec w.bits) :
    evalBinOp .add w a b = evalBinOp .add w b a := BitVec.add_comm a b

theorem evalBinOp_mul_comm (w : W) (a b : BitVec w.bits) :
    evalBinOp .mul w a b = evalBinOp .mul w b a := BitVec.mul_comm a b

theorem evalBinOp_mulhU_comm (w : W) (a b : BitVec w.bits) :
    evalBinOp .mulhU w a b = evalBinOp .mulhU w b a := by
  simp only [evalBinOp, Nat.mul_comm]

theorem evalBinOp_mulhS_comm (w : W) (a b : BitVec w.bits) :
    evalBinOp .mulhS w a b = evalBinOp .mulhS w b a := by
  simp only [evalBinOp, Int.mul_comm]

theorem evalBinOp_and_comm (w : W) (a b : BitVec w.bits) :
    evalBinOp .and w a b = evalBinOp .and w b a := BitVec.and_comm a b

theorem evalBinOp_or_comm (w : W) (a b : BitVec w.bits) :
    evalBinOp .or w a b = evalBinOp .or w b a := BitVec.or_comm a b

theorem evalBinOp_xor_comm (w : W) (a b : BitVec w.bits) :
    evalBinOp .xor w a b = evalBinOp .xor w b a := BitVec.xor_comm a b

theorem evalBinOp_add_assoc (w : W) (a b c : BitVec w.bits) :
    evalBinOp .add w (evalBinOp .add w a b) c = evalBinOp .add w a (evalBinOp .add w b c) :=
  BitVec.add_assoc a b c

theorem evalBinOp_mul_assoc (w : W) (a b c : BitVec w.bits) :
    evalBinOp .mul w (evalBinOp .mul w a b) c = evalBinOp .mul w a (evalBinOp .mul w b c) :=
  BitVec.mul_assoc a b c

theorem evalBinOp_and_assoc (w : W) (a b c : BitVec w.bits) :
    evalBinOp .and w (evalBinOp .and w a b) c = evalBinOp .and w a (evalBinOp .and w b c) :=
  BitVec.and_assoc a b c

theorem evalBinOp_or_assoc (w : W) (a b c : BitVec w.bits) :
    evalBinOp .or w (evalBinOp .or w a b) c = evalBinOp .or w a (evalBinOp .or w b c) :=
  BitVec.or_assoc a b c

theorem evalBinOp_xor_assoc (w : W) (a b c : BitVec w.bits) :
    evalBinOp .xor w (evalBinOp .xor w a b) c = evalBinOp .xor w a (evalBinOp .xor w b c) :=
  BitVec.xor_assoc a b c

theorem evalBinOp_add_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .add w a (BitVec.ofNat w.bits 0) = a := by simp [evalBinOp]

theorem evalBinOp_sub_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .sub w a (BitVec.ofNat w.bits 0) = a := by simp [evalBinOp]

theorem evalBinOp_sub_self (w : W) (a : BitVec w.bits) :
    evalBinOp .sub w a a = BitVec.ofNat w.bits 0 := by simp [evalBinOp]

theorem evalBinOp_mul_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .mul w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 := by simp [evalBinOp]

theorem evalBinOp_mul_one (w : W) (a : BitVec w.bits) :
    evalBinOp .mul w a (BitVec.ofNat w.bits 1) = a := by simp [evalBinOp]

theorem evalBinOp_and_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .and w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 := by simp [evalBinOp]

theorem evalBinOp_and_allOnes (w : W) (a : BitVec w.bits) :
    evalBinOp .and w a (BitVec.allOnes w.bits) = a := by simp [evalBinOp]

theorem evalBinOp_and_self (w : W) (a : BitVec w.bits) :
    evalBinOp .and w a a = a := BitVec.and_self

theorem evalBinOp_or_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .or w a (BitVec.ofNat w.bits 0) = a := by simp [evalBinOp]

theorem evalBinOp_or_allOnes (w : W) (a : BitVec w.bits) :
    evalBinOp .or w a (BitVec.allOnes w.bits) = BitVec.allOnes w.bits := by simp [evalBinOp]

theorem evalBinOp_or_self (w : W) (a : BitVec w.bits) :
    evalBinOp .or w a a = a := BitVec.or_self

theorem evalBinOp_xor_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .xor w a (BitVec.ofNat w.bits 0) = a := by simp [evalBinOp]

theorem evalBinOp_xor_self (w : W) (a : BitVec w.bits) :
    evalBinOp .xor w a a = BitVec.ofNat w.bits 0 := by simp [evalBinOp]

theorem evalBinOp_udiv_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .udiv w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 := by
  simp [evalBinOp]

theorem evalBinOp_sdiv_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .sdiv w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 := by
  cases w <;> simp [evalBinOp]

theorem evalBinOp_urem_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .urem w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 := by
  simp [evalBinOp]

theorem evalBinOp_srem_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .srem w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 := by
  cases w <;> simp [evalBinOp]

theorem evalBinOp_shl_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .shl w a (BitVec.ofNat w.bits 0) = a := by simp [evalBinOp]

theorem evalBinOp_lshr_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .lshr w a (BitVec.ofNat w.bits 0) = a := by simp [evalBinOp]

theorem evalBinOp_ashr_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .ashr w a (BitVec.ofNat w.bits 0) = a := by
  simp [evalBinOp, BitVec.sshiftRight_zero]

theorem evalBinOp_rol_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .rol w a (BitVec.ofNat w.bits 0) = a := by
  simp only [evalBinOp, BitVec.toNat_ofNat, Nat.zero_mod]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft_of_le (W.bits_pos w)]
  simp [hi]

theorem evalBinOp_ror_zero (w : W) (a : BitVec w.bits) :
    evalBinOp .ror w a (BitVec.ofNat w.bits 0) = a := by
  simp only [evalBinOp, BitVec.toNat_ofNat, Nat.zero_mod]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight]
  simp [hi]

theorem evalBinOp_rol_ror (w : W) (a b : BitVec w.bits) :
    evalBinOp .ror w (evalBinOp .rol w a b) b = a := by
  simp only [evalBinOp]
  have hw : 0 < w.bits := W.bits_pos w
  have hr : b.toNat % w.bits < w.bits := Nat.mod_lt _ hw
  have hrm : b.toNat % w.bits % w.bits = b.toNat % w.bits := Nat.mod_eq_of_lt hr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight, hrm]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < w.bits - b.toNat % w.bits
  · have hge : ¬ (b.toNat % w.bits + i < b.toNat % w.bits) := by omega
    have h1 : b.toNat % w.bits + i < w.bits := by omega
    simp only [hlt, ↓reduceIte, BitVec.getLsbD_rotateLeft_of_le hr, hge, h1, decide_true, Bool.true_and]
    congr 1; omega
  · have h1 : i - (w.bits - b.toNat % w.bits) < b.toNat % w.bits := by omega
    simp only [hlt, ↓reduceIte, BitVec.getLsbD_rotateLeft_of_le hr, h1]
    congr 1; omega

theorem evalBinOp_ror_rol (w : W) (a b : BitVec w.bits) :
    evalBinOp .rol w (evalBinOp .ror w a b) b = a := by
  simp only [evalBinOp]
  have hw : 0 < w.bits := W.bits_pos w
  have hr : b.toNat % w.bits < w.bits := Nat.mod_lt _ hw
  have hrm : b.toNat % w.bits % w.bits = b.toNat % w.bits := Nat.mod_eq_of_lt hr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft_of_le hr]
  by_cases hlt : i < b.toNat % w.bits
  · have h1 : w.bits - b.toNat % w.bits + i < w.bits := by omega
    have h2 : ¬ (w.bits - b.toNat % w.bits + i < w.bits - b.toNat % w.bits) := by omega
    simp only [hlt, ↓reduceIte, BitVec.getLsbD_rotateRight, hrm, h1, h2, decide_true, Bool.true_and]
    congr 1; omega
  · have h2 : i - b.toNat % w.bits < w.bits - b.toNat % w.bits := by omega
    simp only [hlt, ↓reduceIte, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_rotateRight, hrm, h2]
    congr 1; omega

/-! ## 4. Complete `evalUnOp` & Bit-Level Helper Laws -/

theorem evalUnOp_neg_neg (w : W) (a : BitVec w.bits) :
    evalUnOp .neg w (evalUnOp .neg w a) = a := BitVec.neg_neg

theorem evalUnOp_not_not (w : W) (a : BitVec w.bits) :
    evalUnOp .not w (evalUnOp .not w a) = a := BitVec.not_not

theorem evalUnOp_not_and (w : W) (a b : BitVec w.bits) :
    evalUnOp .not w (evalBinOp .and w a b) =
      evalBinOp .or w (evalUnOp .not w a) (evalUnOp .not w b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [evalUnOp, evalBinOp, hi]

theorem evalUnOp_not_or (w : W) (a b : BitVec w.bits) :
    evalUnOp .not w (evalBinOp .or w a b) =
      evalBinOp .and w (evalUnOp .not w a) (evalUnOp .not w b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [evalUnOp, evalBinOp, hi]

theorem bvClz_le {n : Nat} (v : BitVec n) : bvClz v ≤ n := by
  unfold bvClz
  suffices ∀ k, k ≤ n → bvClz.go v k ≤ n from this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => exact Nat.le_refl n
  | succ k ih =>
      unfold bvClz.go
      split
      · omega
      · exact ih (by omega)

theorem bvClz_zero (n : Nat) : bvClz (BitVec.ofNat n 0) = n := by
  unfold bvClz
  suffices ∀ k, bvClz.go (BitVec.ofNat n 0) k = n from this n
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold bvClz.go
      simp [BitVec.getLsbD_ofNat, ih]

theorem bvCtz_le {n : Nat} (v : BitVec n) : bvCtz v ≤ n := by
  unfold bvCtz
  suffices ∀ fuel i, i + fuel = n → bvCtz.go v i fuel ≤ n from this n 0 (Nat.zero_add n)
  intro fuel
  induction fuel with
  | zero => intro i _; exact Nat.le_refl n
  | succ fuel ih =>
      intro i hi
      unfold bvCtz.go
      split
      · omega
      · exact ih (i + 1) (by omega)

theorem bvCtz_zero (n : Nat) : bvCtz (BitVec.ofNat n 0) = n := by
  unfold bvCtz
  suffices ∀ fuel i, bvCtz.go (BitVec.ofNat n 0) i fuel = n from this n 0
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
      intro i
      unfold bvCtz.go
      simp [BitVec.getLsbD_ofNat, ih]

private theorem foldl_popcnt_le {n : Nat} (v : BitVec n) (xs : List Nat) (acc : Nat) :
    xs.foldl (fun a i => if v.getLsbD i then a + 1 else a) acc ≤ acc + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h := ih (if v.getLsbD x then acc + 1 else acc)
      cases hc : v.getLsbD x <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

theorem bvPopcnt_le {n : Nat} (v : BitVec n) : bvPopcnt v ≤ n := by
  unfold bvPopcnt
  have h := foldl_popcnt_le v (List.range n) 0
  simp only [Nat.zero_add, List.length_range] at h
  exact h

theorem bvPopcnt_zero (n : Nat) : bvPopcnt (BitVec.ofNat n 0) = 0 := by
  unfold bvPopcnt
  suffices ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (fun a i => if (BitVec.ofNat n 0).getLsbD i then a + 1 else a) acc = acc by
    exact this (List.range n) 0
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x rest ih =>
      intro acc
      rw [List.foldl_cons]
      have h0 : (BitVec.ofNat n 0).getLsbD x = false := by simp
      rw [h0]
      exact ih acc

private theorem bvRbit_go_getLsbD {n : Nat} (v : BitVec n) (i : Nat) (hi : i ≤ n)
    (acc : BitVec n) (j : Nat) (hj : j < n) :
    (bvRbit.go v i acc).getLsbD j =
      if n - i ≤ j then acc.getLsbD j || v.getLsbD (n - 1 - j) else acc.getLsbD j := by
  induction i generalizing acc with
  | zero =>
      have hnot : ¬ (n - 0 ≤ j) := by omega
      simp only [bvRbit.go, hnot, ↓reduceIte]
  | succ k ih =>
      unfold bvRbit.go
      rw [ih (by omega)]
      cases hcond : v.getLsbD k with
      | true =>
          simp only [↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
          by_cases hjeq : j = n - 1 - k
          · subst hjeq
            have h1 : ¬ (n - k ≤ n - 1 - k) := by omega
            have h2 : n - (k + 1) ≤ n - 1 - k := by omega
            have h3 : n - 1 - (n - 1 - k) = k := by omega
            have h4 : ¬ (n - 1 - k < n - 1 - k) := by omega
            have h5 : (n - 1 - k) - (n - 1 - k) = 0 := Nat.sub_self _
            have h6 : 0 < n := by omega
            simp [h1, h2, h3, h4, h5, h6, hcond]
          · have hbit : ((!decide (j < n - 1 - k)) &&
                (decide (j - (n - 1 - k) < n) && Nat.testBit 1 (j - (n - 1 - k)))) = false := by
              by_cases hlt : j < n - 1 - k
              · simp [hlt]
              · have hpos : 0 < j - (n - 1 - k) := by omega
                have htb : Nat.testBit 1 (j - (n - 1 - k)) = false := by
                  cases hm : j - (n - 1 - k) with
                  | zero => omega
                  | succ m => simp [Nat.testBit_succ]
                simp [hlt, htb]
            simp only [hbit, Bool.or_false]
            by_cases hle : n - k ≤ j
            · have hle' : n - (k + 1) ≤ j := by omega
              simp only [hle, hle', ↓reduceIte]
            · have hle' : ¬ (n - (k + 1) ≤ j) := by omega
              simp only [hle, hle', ↓reduceIte]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hjeq : j = n - 1 - k
          · subst hjeq
            have h1 : ¬ (n - k ≤ n - 1 - k) := by omega
            have h2 : n - (k + 1) ≤ n - 1 - k := by omega
            have h3 : n - 1 - (n - 1 - k) = k := by omega
            simp only [h1, h2, h3, hcond, ↓reduceIte, Bool.or_false]
          · by_cases hle : n - k ≤ j
            · have hle' : n - (k + 1) ≤ j := by omega
              simp only [hle, hle', ↓reduceIte]
            · have hle' : ¬ (n - (k + 1) ≤ j) := by omega
              simp only [hle, hle', ↓reduceIte]

/-- Exact bit-level semantics of `bvRbit`. -/
theorem bvRbit_getLsbD {n : Nat} (v : BitVec n) {j : Nat} (hj : j < n) :
    (bvRbit v).getLsbD j = v.getLsbD (n - 1 - j) := by
  unfold bvRbit
  rw [bvRbit_go_getLsbD v n (Nat.le_refl n) (BitVec.ofNat n 0) j hj]
  simp [BitVec.getLsbD_ofNat]

theorem bvRbit_bvRbit {n : Nat} (v : BitVec n) : bvRbit (bvRbit v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bvRbit_getLsbD _ hj, bvRbit_getLsbD _ (by omega)]
  congr 1
  omega

theorem bvRbit_zero (n : Nat) : bvRbit (BitVec.ofNat n 0) = BitVec.ofNat n 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bvRbit_getLsbD _ hj]
  simp [BitVec.getLsbD_ofNat]

theorem bvBswap_w8 (v : BitVec 8) : bvBswap .w8 v = v := rfl

private theorem bvBswap_getLsbD (w : W) (v : BitVec w.bits) {i : Nat} (hi : i < w.bits) :
    (bvBswap w v).getLsbD i = v.getLsbD ((w.bytes - 1 - i / 8) * 8 + i % 8) := by
  cases w with
  | w8 =>
      simp only [W.bits] at hi
      have hdiv : i / 8 = 0 := by omega
      have hmod : i % 8 = i := by omega
      simp [bvBswap, W.bytes, hdiv, hmod]
  | w16 =>
      simp only [W.bits] at hi
      simp only [bvBswap, W.bytes, BitVec.getLsbD_append]
      by_cases h : i < 8
      · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        congr 1; omega
      · have hs : i - 8 < 8 := by omega
        simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', hs, decide_true, Bool.true_and]
        congr 1; omega
  | w32 =>
      simp only [W.bits] at hi
      simp only [bvBswap, W.bytes, BitVec.getLsbD_append]
      by_cases h1 : i < 8
      · simp only [h1, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        congr 1; omega
      · by_cases h2 : i < 16
        · have hs : i - 8 < 8 := by omega
          simp only [h1, hs, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
          congr 1; omega
        · by_cases h3 : i < 24
          · have hs1 : ¬ (i - 8 < 8) := by omega
            have hs2 : i - 8 - 8 < 8 := by omega
            simp only [h1, hs1, hs2, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
          · have hs1 : ¬ (i - 8 < 8) := by omega
            have hs2 : ¬ (i - 8 - 8 < 8) := by omega
            have hs3 : i - 8 - 8 - 8 < 8 := by omega
            simp only [h1, hs1, hs2, hs3, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
  | w64 =>
      simp only [bvBswap, W.bytes, BitVec.getLsbD_append]
      have step : ∀ (k : Nat), k < 8 → i / 8 = k →
          (v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
           v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8).getLsbD i =
          v.getLsbD ((8 - 1 - k) * 8 + i % 8) := by
        intro k hk hdiv
        simp only [BitVec.getLsbD_append]
        match k with
        | 0 =>
            have hlt : i < 8 := by omega
            simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
        | 1 =>
            have h0 : ¬ (i < 8) := by omega
            have h1 : i - 8 < 8 := by omega
            simp only [h0, h1, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
        | 2 =>
            have h0 : ¬ (i < 8) := by omega
            have h1 : ¬ (i - 8 < 8) := by omega
            have h2 : i - 8 - 8 < 8 := by omega
            simp only [h0, h1, h2, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
        | 3 =>
            have h0 : ¬ (i < 8) := by omega
            have h1 : ¬ (i - 8 < 8) := by omega
            have h2 : ¬ (i - 8 - 8 < 8) := by omega
            have h3 : i - 8 - 8 - 8 < 8 := by omega
            simp only [h0, h1, h2, h3, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
        | 4 =>
            have h0 : ¬ (i < 8) := by omega
            have h1 : ¬ (i - 8 < 8) := by omega
            have h2 : ¬ (i - 8 - 8 < 8) := by omega
            have h3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have h4 : i - 8 - 8 - 8 - 8 < 8 := by omega
            simp only [h0, h1, h2, h3, h4, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
        | 5 =>
            have h0 : ¬ (i < 8) := by omega
            have h1 : ¬ (i - 8 < 8) := by omega
            have h2 : ¬ (i - 8 - 8 < 8) := by omega
            have h3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have h4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
            have h5 : i - 8 - 8 - 8 - 8 - 8 < 8 := by omega
            simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
        | 6 =>
            have h0 : ¬ (i < 8) := by omega
            have h1 : ¬ (i - 8 < 8) := by omega
            have h2 : ¬ (i - 8 - 8 < 8) := by omega
            have h3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have h4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
            have h5 : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
            have h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
            simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
        | 7 =>
            have h0 : ¬ (i < 8) := by omega
            have h1 : ¬ (i - 8 < 8) := by omega
            have h2 : ¬ (i - 8 - 8 < 8) := by omega
            have h3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have h4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
            have h5 : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
            have h6 : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
            have h7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
            simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
        | k + 8 => omega
      have h := step (i / 8) (by simp [W.bits] at hi; omega) rfl
      simpa only [BitVec.getLsbD_append] using h

theorem bvBswap_bvBswap (w : W) (v : BitVec w.bits) :
    bvBswap w (bvBswap w v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (w.bytes - 1 - i / 8) * 8 + i % 8 < w.bits := by
    cases w <;> simp [W.bytes, W.bits] at hi ⊢ <;> omega
  rw [bvBswap_getLsbD w _ hi, bvBswap_getLsbD w _ h1]
  congr 1
  cases w <;> simp [W.bytes, W.bits] at hi ⊢ <;> omega

theorem evalUnOp_bswap_bswap (w : W) (v : BitVec w.bits) :
    evalUnOp .bswap w (evalUnOp .bswap w v) = v := bvBswap_bvBswap w v

theorem evalUnOp_rbit_rbit (w : W) (v : BitVec w.bits) :
    evalUnOp .rbit w (evalUnOp .rbit w v) = v := bvRbit_bvRbit v

/-! ## 5. Fixed-Polarity `adc`/`sbb`, ARM64 `sbcs` Bridges, & Exploded-Flag Comparison Fusion -/

theorem evalAdc_false (w : W) (a b : BitVec w.bits) :
    evalAdc w a b false = a + b := by simp [evalAdc]

theorem evalAdcCarry_false (w : W) (a b : BitVec w.bits) :
    evalAdcCarry w a b false = evalOvfPred .addU w a b := by simp [evalAdcCarry, evalOvfPred]

theorem evalAdcOvf_false (w : W) (a b : BitVec w.bits) :
    evalAdcOvf w a b false = evalOvfPred .addS w a b := by simp [evalAdcOvf, evalOvfPred]

theorem evalSbb_false (w : W) (a b : BitVec w.bits) :
    evalSbb w a b false = a - b := by simp [evalSbb]

theorem evalSbbBorrow_false (w : W) (a b : BitVec w.bits) :
    evalSbbBorrow w a b false = evalOvfPred .subU w a b := by simp [evalSbbBorrow, evalOvfPred]

theorem evalSbbOvf_false (w : W) (a b : BitVec w.bits) :
    evalSbbOvf w a b false = evalOvfPred .subS w a b := by simp [evalSbbOvf, evalOvfPred]

/-- Polarity bridge for unsigned carry-out of inverted-borrow subtract-with-carry (`SBCS`):
    `(!evalSbbBorrow w a b (!cFlag)) = evalAdcCarry w a (~~~b) cFlag`. -/
theorem evalSbbBorrow_not_carry (w : W) (a b : BitVec w.bits) (cFlag : Bool) :
    (!evalSbbBorrow w a b (!cFlag)) = evalAdcCarry w a (~~~b) cFlag := by
  unfold evalSbbBorrow evalAdcCarry
  have ha : a.toNat < 2 ^ w.bits := a.isLt
  have hb : b.toNat < 2 ^ w.bits := b.isLt
  have hnot : (~~~b).toNat = 2 ^ w.bits - 1 - b.toNat := BitVec.toNat_not
  rw [hnot]
  apply Bool.eq_iff_iff.mpr
  cases cFlag <;> cases w <;>
    simp only [W.bits, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at ha hb ⊢ <;>
    omega

/-- Polarity bridge for signed overflow of inverted-borrow subtract-with-carry (`SBCS`):
    `evalSbbOvf w a b (!cFlag) = evalAdcOvf w a (~~~b) cFlag`. -/
theorem evalSbbOvf_not_carry (w : W) (a b : BitVec w.bits) (cFlag : Bool) :
    evalSbbOvf w a b (!cFlag) = evalAdcOvf w a (~~~b) cFlag := by
  unfold evalSbbOvf evalAdcOvf
  have hnot : (~~~b).toInt = -b.toInt - 1 := by
    rw [BitVec.toInt_eq_toNat_cond (~~~b), BitVec.toInt_eq_toNat_cond b, BitVec.toNat_not]
    have hb : b.toNat < 2 ^ w.bits := b.isLt
    cases w <;> simp only [W.bits] at hb ⊢ <;> split <;> split <;> omega
  cases cFlag <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot] <;>
    exact decide_eq_decide.mpr (by omega)

/-- Logical negation of a scalar comparison predicate. -/
@[expose, reducible] def CmpPred.negate : CmpPred → CmpPred
  | .eq => .ne
  | .ne => .eq
  | .ult => .uge
  | .ule => .ugt
  | .ugt => .ule
  | .uge => .ult
  | .slt => .sge
  | .sle => .sgt
  | .sgt => .sle
  | .sge => .slt

/-- Operand-swapped counterpart of a scalar comparison predicate. -/
@[expose, reducible] def CmpPred.swap : CmpPred → CmpPred
  | .eq => .eq
  | .ne => .ne
  | .ult => .ugt
  | .ule => .uge
  | .ugt => .ult
  | .uge => .ule
  | .slt => .sgt
  | .sle => .sge
  | .sgt => .slt
  | .sge => .sle

theorem evalCmpPred_negate (p : CmpPred) (w : W) (a b : BitVec w.bits) :
    (!evalCmpPred p w a b) = evalCmpPred p.negate w a b := by
  cases p with
  | eq => rfl
  | ne => simp [evalCmpPred, bne]
  | ult | ule | ugt | uge | slt | sle | sgt | sge =>
      apply Bool.eq_iff_iff.mpr
      simp only [evalCmpPred, Bool.not_eq_true',
        BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
        decide_eq_false_iff_not, decide_eq_true_eq]
      omega

theorem evalCmpPred_swap (p : CmpPred) (w : W) (a b : BitVec w.bits) :
    evalCmpPred p w a b = evalCmpPred p.swap w b a := by
  cases p with
  | eq =>
      apply Bool.eq_iff_iff.mpr
      simp only [evalCmpPred, beq_iff_eq]
      exact eq_comm
  | ne =>
      apply Bool.eq_iff_iff.mpr
      simp only [evalCmpPred, bne_iff_ne]
      exact ne_comm
  | _ => rfl

/-- Exploded-flag fusion: `Z` flag (`a - b == 0`) equals `cmp .eq`. -/
theorem evalCmp_eq_of_sub_zero (w : W) (a b : BitVec w.bits) :
    ((a - b) == BitVec.ofNat w.bits 0) = evalCmpPred .eq w a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCmpPred, beq_iff_eq]
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    exact h1
  · intro h; subst h; simp

/-- Exploded-flag fusion: unsigned borrow (`evalOvfPred .subU`) equals `cmp .ult`. -/
theorem evalCmp_ult_of_subU (w : W) (a b : BitVec w.bits) :
    evalOvfPred .subU w a b = evalCmpPred .ult w a b := by
  simp [evalOvfPred, evalCmpPred, BitVec.ult]

/-- Exploded-flag fusion: negated unsigned borrow equals `cmp .uge`. -/
theorem evalCmp_uge_of_subU (w : W) (a b : BitVec w.bits) :
    (!evalOvfPred .subU w a b) = evalCmpPred .uge w a b := by
  rw [evalCmp_ult_of_subU, evalCmpPred_negate]

/-- Exploded-flag fusion: `C_borrow || Z` equals `cmp .ule`. -/
theorem evalCmp_ule_of_flags (w : W) (a b : BitVec w.bits) :
    (evalOvfPred .subU w a b || ((a - b) == BitVec.ofNat w.bits 0)) = evalCmpPred .ule w a b := by
  rw [evalCmp_ult_of_subU, evalCmp_eq_of_sub_zero]
  simp only [evalCmpPred, BitVec.ult, BitVec.ule]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_eq]
  omega

/-- Exploded-flag fusion: `!C_borrow && !Z` equals `cmp .ugt`. -/
theorem evalCmp_ugt_of_flags (w : W) (a b : BitVec w.bits) :
    (!evalOvfPred .subU w a b && !((a - b) == BitVec.ofNat w.bits 0)) = evalCmpPred .ugt w a b := by
  have h := congrArg (! ·) (evalCmp_ule_of_flags w a b)
  rw [Bool.not_or, evalCmpPred_negate] at h
  exact h

/-- Exploded-flag fusion: `N != V` (`(a - b).msb != evalOvfPred .subS`) equals `cmp .slt`. -/
theorem evalCmp_slt_of_flags (w : W) (a b : BitVec w.bits) :
    ((a - b).msb != evalOvfPred .subS w a b) = evalCmpPred .slt w a b := by
  have hmsb : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [hmsb]
  simp only [evalOvfPred, evalCmpPred, BitVec.slt]
  have ha : -2 ^ (w.bits - 1) ≤ a.toInt := BitVec.le_toInt a
  have ha' : a.toInt < 2 ^ (w.bits - 1) := BitVec.toInt_lt (x := a)
  have hb : -2 ^ (w.bits - 1) ≤ b.toInt := BitVec.le_toInt b
  have hb' : b.toInt < 2 ^ (w.bits - 1) := BitVec.toInt_lt (x := b)
  have hsub : (a - b).toInt =
      if a.toInt - b.toInt < -(2 ^ (w.bits - 1) : Nat) then
        a.toInt - b.toInt + (2 ^ w.bits : Nat)
      else if (2 ^ (w.bits - 1) : Nat) ≤ a.toInt - b.toInt then
        a.toInt - b.toInt - (2 ^ w.bits : Nat)
      else a.toInt - b.toInt := by
    rw [BitVec.toInt_sub (x := a) (y := b)]
    cases w <;> simp only [W.bits] at ha ha' hb hb' ⊢ <;>
      unfold Int.bmod <;> dsimp only <;> (repeat split) <;> omega
  rw [hsub]
  cases w <;> simp only [W.bits] at ha ha' hb hb' ⊢ <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq] <;>
    (repeat split) <;> omega

/-- Exploded-flag fusion: `N == V` equals `cmp .sge`. -/
theorem evalCmp_sge_of_flags (w : W) (a b : BitVec w.bits) :
    ((a - b).msb == evalOvfPred .subS w a b) = evalCmpPred .sge w a b := by
  have h := congrArg (! ·) (evalCmp_slt_of_flags w a b)
  simp only [bne, Bool.not_not] at h
  rw [evalCmpPred_negate] at h
  exact h

/-- Exploded-flag fusion: `(N != V) || Z` equals `cmp .sle`. -/
theorem evalCmp_sle_of_flags (w : W) (a b : BitVec w.bits) :
    (((a - b).msb != evalOvfPred .subS w a b) || ((a - b) == BitVec.ofNat w.bits 0)) =
      evalCmpPred .sle w a b := by
  rw [evalCmp_slt_of_flags, evalCmp_eq_of_sub_zero]
  simp only [evalCmpPred, BitVec.slt, BitVec.sle]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hInj : a = b ↔ a.toInt = b.toInt := by
    constructor
    · intro h; subst h; rfl
    · exact BitVec.eq_of_toInt_eq
  rw [hInj]
  omega

/-- Exploded-flag fusion: `(N == V) && !Z` equals `cmp .sgt`. -/
theorem evalCmp_sgt_of_flags (w : W) (a b : BitVec w.bits) :
    (((a - b).msb == evalOvfPred .subS w a b) && !((a - b) == BitVec.ofNat w.bits 0)) =
      evalCmpPred .sgt w a b := by
  have h := congrArg (! ·) (evalCmp_sle_of_flags w a b)
  rw [Bool.not_or, evalCmpPred_negate] at h
  simp only [bne, Bool.not_not] at h
  exact h

/-! ## 6. Casts, `bvInsertBits` / `insertLane128`, `parity8`, `select`, & Bool Op Laws -/

theorem zext_self (w : W) (x : BitVec w.bits) : x.zeroExtend w.bits = x := by
  simp

theorem sext_self (w : W) (x : BitVec w.bits) : x.signExtend w.bits = x := by
  simp

theorem trunc_self (w : W) (x : BitVec w.bits) : x.truncate w.bits = x := by
  simp

theorem trunc_zext_of_le {src dst : W} (h : src.bits ≤ dst.bits) (x : BitVec src.bits) :
    (x.zeroExtend dst.bits).truncate src.bits = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate_eq_setWidth, hi, Nat.lt_of_lt_of_le hi h]

theorem trunc_sext_of_le {src dst : W} (h : src.bits ≤ dst.bits) (x : BitVec src.bits) :
    (x.signExtend dst.bits).truncate src.bits = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, Nat.lt_of_lt_of_le hi h]

theorem zext_zext_of_le {w1 w2 w3 : W} (h12 : w1.bits ≤ w2.bits) (x : BitVec w1.bits) :
    (x.zeroExtend w2.bits).zeroExtend w3.bits = x.zeroExtend w3.bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hi1 : i < w1.bits
  · have hi2 : i < w2.bits := Nat.lt_of_lt_of_le hi1 h12
    simp [hi2]
  · have hf : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt hi1)
    simp [hf]

theorem trunc_trunc_of_le {w1 w2 w3 : W} (h32 : w3.bits ≤ w2.bits) (x : BitVec w1.bits) :
    (x.truncate w2.bits).truncate w3.bits = x.truncate w3.bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate_eq_setWidth, hi, Nat.lt_of_lt_of_le hi h32]

/-- Exact bit-level semantics of `bvInsertBits` for every in-range bit `i < n`. -/
theorem bvInsertBits_getLsbD {n : Nat} (lo width : Nat) (dst src : BitVec n)
    {i : Nat} (hi : i < n) :
    (bvInsertBits lo width dst src).getLsbD i =
      if lo ≤ i ∧ i < lo + width then src.getLsbD (i - lo) else dst.getLsbD i := by
  unfold bvInsertBits
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases hlo : i < lo
  · have hnot : ¬ (lo ≤ i ∧ i < lo + width) := by omega
    simp [hlo, hnot]
  · have hsub : i - lo < n := by omega
    have htb : Nat.testBit (2 ^ width - 1) (i - lo) = decide (i - lo < width) :=
      Nat.testBit_two_pow_sub_one width (i - lo)
    simp only [hlo, decide_true, hsub, htb, Bool.true_and]
    by_cases hlt : i - lo < width
    · have hin : lo ≤ i ∧ i < lo + width := by omega
      simp [hlt, hin]
    · have hout : ¬ (lo ≤ i ∧ i < lo + width) := by omega
      simp [hlt, hout]

theorem bvInsertBits_width_zero {n : Nat} (lo : Nat) (dst src : BitVec n) :
    bvInsertBits lo 0 dst src = dst := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvInsertBits_getLsbD _ _ _ _ hi]
  have hnot : ¬ (lo ≤ i ∧ i < lo + 0) := by omega
  simp only [hnot, ↓reduceIte]

theorem bvInsertBits_full {n : Nat} (dst src : BitVec n) :
    bvInsertBits 0 n dst src = src := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvInsertBits_getLsbD _ _ _ _ hi]
  simp [hi]

/-- Inserting into the exact same `[lo, lo + width)` slice overwrites the previous insertion. -/
theorem bvInsertBits_overwrite {n : Nat} (lo width : Nat) (dst src1 src2 : BitVec n) :
    bvInsertBits lo width (bvInsertBits lo width dst src1) src2 =
      bvInsertBits lo width dst src2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvInsertBits_getLsbD _ _ _ _ hi, bvInsertBits_getLsbD _ _ _ _ hi,
    bvInsertBits_getLsbD _ _ _ _ hi]
  split <;> rfl

/-- Inserting into disjoint bit ranges commutes. -/
theorem bvInsertBits_comm_disjoint {n : Nat} {lo1 w1 lo2 w2 : Nat}
    (hDisj : lo1 + w1 ≤ lo2 ∨ lo2 + w2 ≤ lo1) (dst src1 src2 : BitVec n) :
    bvInsertBits lo2 w2 (bvInsertBits lo1 w1 dst src1) src2 =
      bvInsertBits lo1 w1 (bvInsertBits lo2 w2 dst src2) src1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvInsertBits_getLsbD _ _ _ _ hi, bvInsertBits_getLsbD _ _ _ _ hi,
    bvInsertBits_getLsbD _ _ _ _ hi, bvInsertBits_getLsbD _ _ _ _ hi]
  by_cases h1 : lo1 ≤ i ∧ i < lo1 + w1
  · have h2 : ¬ (lo2 ≤ i ∧ i < lo2 + w2) := by omega
    simp [h1, h2]
  · by_cases h2 : lo2 ≤ i ∧ i < lo2 + w2
    · simp [h1, h2]
    · simp [h1, h2]

/-- Extracting `[lo, lo + width)` after `bvInsertBits lo width` recovers the low `width` bits of
    `src` (under `lo + width ≤ n`). -/
theorem extractLsb'_bvInsertBits {n : Nat} {lo width : Nat} (hBound : lo + width ≤ n)
    (dst src : BitVec n) :
    (bvInsertBits lo width dst src).extractLsb' lo width = src.extractLsb' 0 width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [bvInsertBits_getLsbD _ _ _ _ (by omega)]
  simp [show lo ≤ lo + i ∧ lo + i < lo + width by omega]

/-- Width-generic low-bit insert followed by truncation recovers `x` at any `w : W`. -/
theorem trunc_bvInsertBits_low_w (w : W) {k : Nat} (hk : k ≤ w.bits)
    (base : BitVec w.bits) (x : BitVec k) :
    (bvInsertBits 0 k base (x.zeroExtend w.bits)).truncate k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [bvInsertBits_getLsbD _ _ _ _ (Nat.lt_of_lt_of_le hi hk)]
  simp [hi, Nat.lt_of_lt_of_le hi hk]

private theorem foldl_popcnt_xor_mod2 {n : Nat} (a b : BitVec n) (xs : List Nat)
    (accAB accA accB : Nat)
    (hInv : accAB % 2 = (accA + accB) % 2) :
    (xs.foldl (fun acc i => if (a ^^^ b).getLsbD i then acc + 1 else acc) accAB) % 2 =
      ((xs.foldl (fun acc i => if a.getLsbD i then acc + 1 else acc) accA) +
       (xs.foldl (fun acc i => if b.getLsbD i then acc + 1 else acc) accB)) % 2 := by
  induction xs generalizing accAB accA accB with
  | nil => exact hInv
  | cons x rest ih =>
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
      apply ih
      rw [BitVec.getLsbD_xor]
      cases a.getLsbD x <;> cases b.getLsbD x <;> simp <;> omega

/-- Parity of XOR equals boolean equality of individual byte parities. -/
theorem parity8_xor (a b : BitVec 8) :
    (bvPopcnt (a ^^^ b) % 2 == 0) = ((bvPopcnt a % 2 == 0) == (bvPopcnt b % 2 == 0)) := by
  unfold bvPopcnt
  have h := foldl_popcnt_xor_mod2 a b (List.range 8) 0 0 0 rfl
  rw [h]
  generalize (List.range 8).foldl (fun acc i => if a.getLsbD i then acc + 1 else acc) 0 = na
  generalize (List.range 8).foldl (fun acc i => if b.getLsbD i then acc + 1 else acc) 0 = nb
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have h1 : na % 2 = 0 ∨ na % 2 = 1 := by omega
  have h2 : nb % 2 = 0 ∨ nb % 2 = 1 := by omega
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    simp [ha, hb, show (na + nb) % 2 = (na % 2 + nb % 2) % 2 by omega]

theorem evalCorePureOp_select_true
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (ty : Ty) {a b : Val} (ha : a.ty = ty) :
    evalCorePureOp symAddr allocaAddr tls (.select ty) [.bool true, a, b] = a := by
  simp [evalCorePureOp, argAt, ha]

theorem evalCorePureOp_select_false
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (ty : Ty) {a b : Val} (hb : b.ty = ty) :
    evalCorePureOp symAddr allocaAddr tls (.select ty) [.bool false, a, b] = b := by
  simp [evalCorePureOp, argAt, hb]

theorem evalCorePureOp_select_same
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (ty : Ty) (c : Bool) {a : Val} (ha : a.ty = ty) :
    evalCorePureOp symAddr allocaAddr tls (.select ty) [.bool c, a, a] = a := by
  cases c <;> simp [evalCorePureOp, argAt, ha]

theorem evalCorePureOp_select_not
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (ty : Ty) (c : Bool) (a b : Val) :
    evalCorePureOp symAddr allocaAddr tls (.select ty) [.bool (!c), a, b] =
      evalCorePureOp symAddr allocaAddr tls (.select ty) [.bool c, b, a] := by
  cases c <;> simp [evalCorePureOp, argAt]

theorem evalCorePureOp_select_int
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (w : W) (c : Bool) (a b : BitVec w.bits) :
    evalCorePureOp symAddr allocaAddr tls (.select (.int w)) [.bool c, .int w a, .int w b] =
      .int w (if c then a else b) := by
  cases c <;> simp [evalCorePureOp, argAt]

theorem evalCorePureOp_select_bool
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (c a b : Bool) :
    evalCorePureOp symAddr allocaAddr tls (.select .bool) [.bool c, .bool a, .bool b] =
      .bool (if c then a else b) := by
  cases c <;> simp [evalCorePureOp, argAt]

theorem evalCorePureOp_select_v128
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (c : Bool) (a b : BitVec 128) :
    evalCorePureOp symAddr allocaAddr tls (.select .v128) [.bool c, .v128 a, .v128 b] =
      .v128 (if c then a else b) := by
  cases c <;> simp [evalCorePureOp, argAt]

theorem argAt_zero (v : Val) (xs : List Val) : argAt (v :: xs) 0 = v := rfl
theorem argAt_succ (v : Val) (xs : List Val) (n : Nat) : argAt (v :: xs) (n + 1) = argAt xs n := rfl

theorem evalCorePureOp_boolNot_not
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (b : Bool) :
    evalCorePureOp symAddr allocaAddr tls .boolNot
      [evalCorePureOp symAddr allocaAddr tls .boolNot [.bool b]] = .bool b := by
  simp [evalCorePureOp, argAt]

theorem evalCorePureOp_boolAnd_comm
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (a b : Bool) :
    evalCorePureOp symAddr allocaAddr tls .boolAnd [.bool a, .bool b] =
      evalCorePureOp symAddr allocaAddr tls .boolAnd [.bool b, .bool a] := by
  cases a <;> cases b <;> rfl

theorem evalCorePureOp_boolOr_comm
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (a b : Bool) :
    evalCorePureOp symAddr allocaAddr tls .boolOr [.bool a, .bool b] =
      evalCorePureOp symAddr allocaAddr tls .boolOr [.bool b, .bool a] := by
  cases a <;> cases b <;> rfl

theorem evalCorePureOp_boolXor_comm
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (a b : Bool) :
    evalCorePureOp symAddr allocaAddr tls .boolXor [.bool a, .bool b] =
      evalCorePureOp symAddr allocaAddr tls .boolXor [.bool b, .bool a] := by
  cases a <;> cases b <;> rfl

theorem evalCorePureOp_boolXor_self
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (a : Bool) :
    evalCorePureOp symAddr allocaAddr tls .boolXor [.bool a, .bool a] = .bool false := by
  cases a <;> rfl

end ProofLib.V4
