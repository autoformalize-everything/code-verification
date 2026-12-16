/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.V5Helpers

/-!
# Pure Bitset, Pointer, & Invariant Helpers for `std::__1::__bitset_partition<uint16_t*>`

Imported **privately** by `VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.BitsetPartition`.
Provides:
1. Compositional `BufReaches` bind/monotonicity lemmas (`bufReaches_bind`, `bufReaches_mono`).
2. VA-bounded `uint16_t*` pointer arithmetic & comparison lemmas (`u16Ptr`).
3. 16-bit comparison, `bvClz`/`bvRbit`/`ctz64`/`hb64` bridge, and bit-clearing lemmas matching
   the V5 L2 IR ops of `stdBitsetPartitionU16_l2`.
4. Pure partition invariants (`BlockPartInv`, `LeftCleanInv`, `RightCleanInv`) and all step/finish
   transition theorems.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort

/-! ## 1. Compositional `BufReaches` Combinators -/

theorem bufReaches_bind {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop1 Stop2 : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop1 b vs rs m)
    (hRet : ∀ vals nrs m', Stop1 (.ret vals nrs) m' → Stop2 (.ret vals nrs) m')
    (hJump : ∀ nb nvs nrs m', Stop1 (.jump nb nvs nrs) m' →
      BufReaches pfn symAddr ab tls Stop2 nb nvs nrs m') :
    BufReaches pfn symAddr ab tls Stop2 b vs rs m := by
  induction h1 with
  | done b vs rs m h => exact hJump b vs rs m h
  | stepMid b vs rs m Mid hStep hR _ ih =>
    exact BufReaches.stepMid b vs rs m Mid hStep
      (fun vals nrs m' hm => hRet vals nrs m' (hR vals nrs m' hm))
      (fun nb nvs nrs m' hm => ih nb nvs nrs m' hm)

theorem bufReaches_mono {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop1 Stop2 : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop1 b vs rs m)
    (hImp : ∀ out m', Stop1 out m' → Stop2 out m') :
    BufReaches pfn symAddr ab tls Stop2 b vs rs m :=
  bufReaches_bind h1 (fun _ _ _ h => hImp _ _ h)
    (fun nb nvs nrs m' h => BufReaches.done nb nvs nrs m' (hImp _ _ h))

/-! ## 2. Final `BitsetStop` Postcondition Predicate -/

@[expose] def BitsetStop (first : BitVec 64) (xs : List (BitVec 16)) :
    StepOutcome → BufMem → Prop
  | .ret [.int .w64 r0, .int .w64 _r1] _, [.init base .full bytes] =>
      base = first ∧
      ∃ (ys : List (BitVec 16)) (k : Nat),
        bytes = u16ListBytes ys ∧
        ys.Perm xs ∧ k < ys.length ∧
        r0 = first + BitVec.ofNat 64 (2 * k) ∧
        (∀ i, i < k → ys[i]! ≤ ys[k]!) ∧
        (∀ j, k < j → j < ys.length → ys[k]! ≤ ys[j]!)
  | _, _ => False

/-! ## 3. VA-Bounded `uint16_t*` Pointer Arithmetic -/

@[expose, reducible] def u16Ptr (first : BitVec 64) (i : Nat) : BitVec 64 :=
  first + BitVec.ofNat 64 (2 * i)

theorem u16Ptr_zero (first : BitVec 64) : u16Ptr first 0 = first := by
  dsimp only [u16Ptr]; bv_omega

theorem u16Ptr_toNat {first : BitVec 64} {n i : Nat}
    (hVa : first.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) :
    (u16Ptr first i).toNat = first.toNat + 2 * i := by
  dsimp only [u16Ptr]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 2 * i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

theorem u16Ptr_add_two (first : BitVec 64) (i : Nat) :
    u16Ptr first i + 2#64 = u16Ptr first (i + 1) := by
  dsimp only [u16Ptr]; bv_omega

theorem u16Ptr_add_neg2 (first : BitVec 64) {i : Nat} (hi : 0 < i) :
    u16Ptr first i + 0xfffffffffffffffe#64 = u16Ptr first (i - 1) := by
  dsimp only [u16Ptr]
  have h : 2 * i = 2 * (i - 1) + 2 := by omega
  rw [h]; bv_omega

theorem u16Ptr_sub_two (first : BitVec 64) {i : Nat} (hi : 0 < i) :
    u16Ptr first i - 2#64 = u16Ptr first (i - 1) := by
  dsimp only [u16Ptr]
  have h : 2 * i = 2 * (i - 1) + 2 := by omega
  rw [h]; bv_omega

theorem u16Ptr_add_128 (first : BitVec 64) (i : Nat) :
    u16Ptr first i + 0x80#64 = u16Ptr first (i + 64) := by
  dsimp only [u16Ptr]; bv_omega

theorem u16Ptr_add_neg128 (first : BitVec 64) {i : Nat} (hi : 64 ≤ i) :
    u16Ptr first i + 0xffffffffffffff80#64 = u16Ptr first (i - 64) := by
  dsimp only [u16Ptr]
  have h : 2 * i = 2 * (i - 64) + 128 := by omega
  rw [h]; bv_omega

theorem u16Ptr_add_shl1 (first : BitVec 64) (i k : Nat) :
    u16Ptr first i + (BitVec.ofNat 64 k <<< 1) = u16Ptr first (i + k) := by
  dsimp only [u16Ptr]
  have hshl : BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [hshl]; bv_omega

theorem u16Ptr_sub_shl1 (first : BitVec 64) {i k : Nat} (hki : k ≤ i) :
    u16Ptr first i - (BitVec.ofNat 64 k <<< 1) = u16Ptr first (i - k) := by
  dsimp only [u16Ptr]
  have hshl : BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [hshl]
  have h : 2 * i = 2 * (i - k) + 2 * k := by omega
  rw [h]; bv_omega

theorem u16Ptr_ule_iff {first : BitVec 64} {n i j : Nat}
    (hVa : first.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (u16Ptr first i).ule (u16Ptr first j) = true ↔ i ≤ j := by
  rw [BitVec.ule_iff_le, BitVec.le_def, u16Ptr_toNat hVa hi, u16Ptr_toNat hVa hj]
  omega

theorem u16Ptr_ule_false_iff {first : BitVec 64} {n i j : Nat}
    (hVa : first.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (u16Ptr first i).ule (u16Ptr first j) = false ↔ j < i := by
  cases h : (u16Ptr first i).ule (u16Ptr first j) with
  | true =>
    have hle := (u16Ptr_ule_iff hVa hi hj).mp h
    simp; omega
  | false =>
    have hnot : ¬(i ≤ j) := fun hle => by
      have := (u16Ptr_ule_iff hVa hi hj).mpr hle
      rw [h] at this; exact Bool.noConfusion this
    simp; omega

theorem u16Ptr_eq_iff {first : BitVec 64} {n i j : Nat}
    (hVa : first.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (u16Ptr first i == u16Ptr first j) = true ↔ i = j := by
  rw [beq_iff_eq]
  constructor
  · intro heq
    have ht := congrArg BitVec.toNat heq
    rw [u16Ptr_toNat hVa hi, u16Ptr_toNat hVa hj] at ht
    omega
  · intro h; subst h; rfl

theorem u16Ptr_sub_ge (first : BitVec 64) {i j : Nat} (hij : i ≤ j) :
    u16Ptr first j - u16Ptr first i = BitVec.ofNat 64 (2 * (j - i)) := by
  dsimp only [u16Ptr]
  have h : 2 * j = 2 * i + 2 * (j - i) := by omega
  rw [h]; bv_omega

theorem u16Ptr_sub_succ (first : BitVec 64) (i : Nat) :
    u16Ptr first i - u16Ptr first (i + 1) = 0xfffffffffffffffe#64 := by
  dsimp only [u16Ptr]; bv_omega

theorem u16Ptr_sub_two_sub_succ (first : BitVec 64) (i : Nat) :
    (u16Ptr first i - 2#64) - u16Ptr first (i + 1) = 0xfffffffffffffffc#64 := by
  dsimp only [u16Ptr]; bv_omega

/-! ## 4. 16-Bit Comparison & Signed Distance Arithmetic -/

theorem bv64_zext16_trunc32 (v : BitVec 16) :
    (v.zeroExtend 64).truncate 32 = v.zeroExtend 32 := by
  bv_omega

theorem bv64_zext16_trunc16 (v : BitVec 16) :
    (v.zeroExtend 64).truncate 16 = v := by
  bv_omega

theorem bv32_zext16_ule_iff (a b : BitVec 16) :
    (a.zeroExtend 32).ule (b.zeroExtend 32) = true ↔ a ≤ b := by
  rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.le_def,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 16 := a.isLt
  have hb : b.toNat < 2 ^ 16 := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bv32_zext16_ule_false_iff (a b : BitVec 16) :
    (a.zeroExtend 32).ule (b.zeroExtend 32) = false ↔ b < a := by
  cases h : (a.zeroExtend 32).ule (b.zeroExtend 32) with
  | true =>
    have hle := (bv32_zext16_ule_iff a b).mp h
    rw [BitVec.le_def] at hle
    simp [BitVec.lt_def]; omega
  | false =>
    have hnot : ¬(a ≤ b) := fun hle => by
      have := (bv32_zext16_ule_iff a b).mpr hle
      rw [h] at this; exact Bool.noConfusion this
    rw [BitVec.le_def] at hnot
    simp [BitVec.lt_def]; omega

theorem bv32_zext16_ult_iff (a b : BitVec 16) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = true ↔ a < b := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.lt_def,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 16 := a.isLt
  have hb : b.toNat < 2 ^ 16 := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bv32_zext16_ult_false_iff (a b : BitVec 16) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = false ↔ b ≤ a := by
  cases h : (a.zeroExtend 32).ult (b.zeroExtend 32) with
  | true =>
    have hlt := (bv32_zext16_ult_iff a b).mp h
    rw [BitVec.lt_def] at hlt
    simp [BitVec.le_def]; omega
  | false =>
    have hnot : ¬(a < b) := fun hlt => by
      have := (bv32_zext16_ult_iff a b).mpr hlt
      rw [h] at this; exact Bool.noConfusion this
    rw [BitVec.lt_def] at hnot
    simp [BitVec.le_def]; omega

theorem bv16_lt_imp_le {a b : BitVec 16} (h : a < b) : a ≤ b := by
  rw [BitVec.lt_def] at h; rw [BitVec.le_def]; omega

theorem bv16_not_lt_of_le {a b : BitVec 16} (h : a ≤ b) : ¬(b < a) := by
  rw [BitVec.le_def] at h; rw [BitVec.lt_def]; omega

theorem bv16_le_refl (a : BitVec 16) : a ≤ a := by
  rw [BitVec.le_def]; omega

theorem bv64_two_mul_slt_253 {d : Nat} (hd : 2 * d < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * d)).slt 0xfd#64 = decide (d ≤ 126) := by
  have h1 : (BitVec.ofNat 64 (2 * d)).toInt = (2 * d : Int) := by
    rw [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  have h2 : (0xfd#64 : BitVec 64).toInt = 253 := by decide
  rw [BitVec.slt, h1, h2]
  by_cases h : d ≤ 126 <;> simp <;> omega

theorem bv64_two_mul_sle_252 {d : Nat} (hd : 2 * d < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * d)).sle 0xfc#64 = decide (d ≤ 126) := by
  have h1 : (BitVec.ofNat 64 (2 * d)).toInt = (2 * d : Int) := by
    rw [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  have h2 : (0xfc#64 : BitVec 64).toInt = 252 := by decide
  rw [BitVec.sle, h1, h2]
  by_cases h : d ≤ 126 <;> simp <;> omega

theorem bv64_halve_nonneg {d : Nat} (hd : d ≤ 127) :
    let v := BitVec.ofNat 64 d
    (v + (v >>> 63)).sshiftRight 1 = BitVec.ofNat 64 (d / 2) := by
  intro v
  have hv : v >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [v]
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [hv, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  have hmsb : v.msb = false := by
    dsimp only [v]
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, v, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show d / 2 < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow]

theorem bv64_ofNat_slt_1 {c : Nat} (hc : c ≤ 64) :
    (BitVec.ofNat 64 c).slt 1#64 = decide (c = 0) := by
  have h1 : (BitVec.ofNat 64 c).toInt = (c : Int) := by
    rw [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  have h2 : (1#64 : BitVec 64).toInt = 1 := by decide
  rw [BitVec.slt, h1, h2]
  by_cases h : c = 0 <;> simp <;> omega

theorem bv64_ofNat_sub_ofNat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h : a = (a - b) + b := by omega
  rw [h]; bv_omega

/-! ## 5. 64-Bit Bitset Operations (`bvClz`, `bvRbit`, `ctz64`, `hb64`) -/

theorem bvClz_64_eq_clz64 (x : BitVec 64) : bvClz x = clz64 x := by
  unfold bvClz clz64
  suffices h : ∀ k, bvClz.go x k = clz64.go x k from h 64
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold bvClz.go clz64.go
    simp only [ih]

theorem bvClz_bvRbit_64_eq_ctz64 (x : BitVec 64) : bvClz (bvRbit x) = ctz64 x := by
  unfold bvClz ctz64
  suffices h : ∀ k, k ≤ 64 → bvClz.go (bvRbit x) k = ctz64.go x k from h 64 (Nat.le_refl 64)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold bvClz.go ctz64.go
    have hbit : (bvRbit x).getLsbD k = x.getLsbD (63 - k) := by
      simpa using bvRbit_getLsbD x (show k < 64 by omega)
    rw [hbit, ih (by omega)]

theorem hb64_spec {x : BitVec 64} (hne : x ≠ 0#64) :
    hb64 x < 64 ∧ x.getLsbD (hb64 x) = true ∧
      ∀ i, hb64 x < i → i < 64 → x.getLsbD i = false := by
  have ⟨hlt, hset, hhi⟩ := clz64_spec hne
  exact ⟨by dsimp only [hb64]; omega, hset, hhi⟩

private theorem bv64_clz_xor_63_fin : ∀ c : Fin 64,
    BitVec.ofNat 64 c.val ^^^ 0x3f#64 = BitVec.ofNat 64 (63 - c.val) := by
  decide

theorem bv64_clz_xor_63 {x : BitVec 64} (hne : x ≠ 0#64) :
    BitVec.ofNat 64 (bvClz x) ^^^ 0x3f#64 = BitVec.ofNat 64 (hb64 x) := by
  rw [bvClz_64_eq_clz64]
  exact bv64_clz_xor_63_fin ⟨clz64 x, (clz64_spec hne).1⟩

theorem bv64_and_sub1_getLsbD {m : BitVec 64} (hne : m ≠ 0#64) (b : Nat) :
    ((m - 1#64) &&& m).getLsbD b = if b = ctz64 m then false else m.getLsbD b := by
  rw [BitVec.and_comm]
  by_cases hb : b < 64
  · rw [bv64_clear_lsb_getLsbD hne hb]
    by_cases heq : b = ctz64 m
    · subst heq; simp
    · simp [heq]
  · have hctz := (ctz64_spec hne).1
    have hne' : b ≠ ctz64 m := by omega
    simp [hne', BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ b)]

theorem bv64_and_sub1_toNat_lt {m : BitVec 64} (hne : m ≠ 0#64) :
    ((m - 1#64) &&& m).toNat < m.toNat := by
  rw [BitVec.and_comm]; exact bv64_clear_lsb_lt hne

theorem bv64_bic_neg1_shl_getLsbD {m : BitVec 64} (hne : m ≠ 0#64) (b : Nat) :
    (m &&& ~~~(0xffffffffffffffff#64 <<< ((BitVec.ofNat 64 (hb64 m)).toNat % 64))).getLsbD b =
      if b = hb64 m then false else m.getLsbD b := by
  have ⟨hk, _, hhi⟩ := hb64_spec hne
  have hmod : (BitVec.ofNat 64 (hb64 m)).toNat % 64 = hb64 m := by
    simp [BitVec.toNat_ofNat]; omega
  rw [hmod, BitVec.getLsbD_and]
  by_cases h64 : b < 64
  · rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    by_cases hlt : b < hb64 m
    · have hne' : b ≠ hb64 m := by omega
      simp [h64, hlt, hne']
    · by_cases heq : b = hb64 m
      · subst heq; simp [h64]
      · have hgt : hb64 m < b := by omega
        simp [heq, hhi b hgt h64]
  · have hne' : b ≠ hb64 m := by omega
    simp [hne', BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ b)]

theorem bv64_bic_neg1_shl_toNat_lt {m : BitVec 64} (hne : m ≠ 0#64) :
    (m &&& ~~~(0xffffffffffffffff#64 <<< ((BitVec.ofNat 64 (hb64 m)).toNat % 64))).toNat < m.toNat := by
  let m' := m &&& ~~~(0xffffffffffffffff#64 <<< ((BitVec.ofNat 64 (hb64 m)).toNat % 64))
  have hle : m'.toNat ≤ m.toNat := by
    dsimp only [m']; rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hne' : m' ≠ m := by
    intro heq
    have h1 := congrArg (fun x => x.getLsbD (hb64 m)) heq
    have h2 := bv64_bic_neg1_shl_getLsbD hne (hb64 m)
    simp only [↓reduceIte] at h2
    change m'.getLsbD (hb64 m) = false at h2
    rw [h2, (hb64_spec hne).2.1] at h1
    exact Bool.noConfusion h1
  have hnatne : m'.toNat ≠ m.toNat := fun h => hne' (BitVec.eq_of_toNat_eq h)
  exact Nat.lt_of_le_of_ne hle hnatne

theorem bv64_or_shl_bit_getLsbD (m : BitVec 64) {k : Nat} (hk : k < 64) (flag : Bool) (b : Nat) :
    (((if flag then 0#32 else 1#32).zeroExtend 64 <<< ((BitVec.ofNat 64 k).toNat % 64)) ||| m).getLsbD b =
      if b = k then (!flag || m.getLsbD k) else m.getLsbD b := by
  have hmod : (BitVec.ofNat 64 k).toNat % 64 = k := by
    simp [BitVec.toNat_ofNat]; omega
  rw [hmod, BitVec.getLsbD_or]
  cases flag with
  | true =>
    simp only [↓reduceIte, Bool.not_true, Bool.false_or]
    have hz : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
    rw [hz, BitVec.zero_shiftLeft, BitVec.getLsbD_zero, Bool.false_or]
    by_cases hbk : b = k <;> simp [hbk]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or]
    have ho : (1#32 : BitVec 32).zeroExtend 64 = 1#64 := rfl
    rw [ho, BitVec.getLsbD_shiftLeft]
    by_cases hbk : b = k
    · subst hbk; simp [hk]
    · simp only [hbk, ↓reduceIte]
      by_cases hb64 : b < 64
      · by_cases hlt : b < k
        · simp [hb64, hlt]
        · have hsub : b - k ≠ 0 := by omega
          simp [hb64, hlt, BitVec.getLsbD_one, hsub]
      · simp [hb64]

/-! ## 6. Partition Invariants & Pure Transition Lemmas -/

/-- Shared block-partition invariant across bulk (`B12`–`B24`) and tail (`B25`–`B44`) phases. -/
@[expose] def BlockPartInv (xs arr : List (BitVec 16)) (piv : BitVec 16)
    (lo hi lsz rsz : Nat) (lmask rmask : BitVec 64) : Prop :=
  arr.Perm xs ∧
  1 ≤ lo ∧ lo + lsz + rsz ≤ hi ∧ hi ≤ xs.length ∧ lsz ≤ 64 ∧ rsz ≤ 64 ∧
  (∀ h0 : 0 < arr.length, arr[0]'h0 = piv) ∧
  (∀ i, 1 ≤ i → i < lo → (hi' : i < arr.length) → arr[i]'hi' ≤ piv) ∧
  (∀ j, hi ≤ j → (hj : j < arr.length) → piv ≤ arr[j]'hj) ∧
  (∀ b, lsz ≤ b → lmask.getLsbD b = false) ∧
  (∀ b, b < lsz → (hidx : lo + b < arr.length) →
    (lmask.getLsbD b = false → arr[lo + b]'hidx ≤ piv) ∧
    (lmask.getLsbD b = true → piv ≤ arr[lo + b]'hidx)) ∧
  (∀ b, rsz ≤ b → rmask.getLsbD b = false) ∧
  (∀ b, b < rsz → (hidx : hi - 1 - b < arr.length) →
    (rmask.getLsbD b = false → piv ≤ arr[hi - 1 - b]'hidx) ∧
    (rmask.getLsbD b = true → arr[hi - 1 - b]'hidx ≤ piv))

theorem blockPartInv_of_empty {xs arr : List (BitVec 16)} {piv : BitVec 16} {lo hi : Nat}
    (hPerm : arr.Perm xs) (hLo1 : 1 ≤ lo) (hLoHi : lo ≤ hi) (hHi : hi ≤ xs.length)
    (hPiv0 : ∀ h0 : 0 < arr.length, arr[0]'h0 = piv)
    (hL : ∀ i, 1 ≤ i → i < lo → (hi' : i < arr.length) → arr[i]'hi' ≤ piv)
    (hR : ∀ j, hi ≤ j → (hj : j < arr.length) → piv ≤ arr[j]'hj) :
    BlockPartInv xs arr piv lo hi 0 0 0#64 0#64 :=
  ⟨hPerm, hLo1, by omega, hHi, by omega, by omega, hPiv0, hL, hR,
    fun _ _ => BitVec.getLsbD_zero, fun _ hb => by omega,
    fun _ _ => BitVec.getLsbD_zero, fun _ hb => by omega⟩

theorem blockPartInv_init {xs arr : List (BitVec 16)}
    (hPerm : arr.Perm xs) (h0 : 0 < arr.length) :
    BlockPartInv xs arr (arr[0]'h0) 1 xs.length 0 0 0#64 0#64 :=
  blockPartInv_of_empty hPerm (Nat.le_refl 1) (by have := hPerm.length_eq; omega)
    (Nat.le_refl _) (fun _ => rfl) (fun _ _ h => by omega)
    (fun _ _ hj => by have := hPerm.length_eq; omega)

theorem blockPartInv_to_bitsetPartInv {xs arr : List (BitVec 16)} {piv : BitVec 16} {lo : Nat}
    (hInv : BlockPartInv xs arr piv lo lo 0 0 0#64 0#64) :
    BitsetPartInv u16Lt xs arr piv lo lo := by
  rcases hInv with ⟨hPerm, hLo1, _, hHi, _, _, hPiv0, hL, hR, _, _, _, _⟩
  have hLen := hPerm.length_eq
  refine ⟨hPerm, hLo1, Nat.le_refl lo, by omega, hPiv0, ?_, ?_⟩
  · intro i hi h1 hlo
    exact (u16Lt_eq_false_iff_le _ _).mpr (hL i h1 hlo hi)
  · intro j hj hlo
    exact (u16Lt_eq_false_iff_le _ _).mpr (hR j hlo hj)

theorem blockPartInv_fill_left_step {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi k rsz : Nat} {lmask rmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi k rsz lmask rmask)
    (hk64 : k < 64) (hSum : lo + (k + 1) + rsz ≤ hi) :
    have hidx : lo + k < arr.length := by
      have := hInv.1.length_eq; have := hInv.2.2.2.1; omega
    let flag := ((arr[lo + k]'hidx).zeroExtend 32).ult (piv.zeroExtend 32)
    let lmask' := ((if flag then 0#32 else 1#32).zeroExtend 64 <<< ((BitVec.ofNat 64 k).toNat % 64)) ||| lmask
    BlockPartInv xs arr piv lo hi (k + 1) rsz lmask' rmask := by
  rcases hInv with ⟨hPerm, hLo1, _, hHi, _, hRsz64, hPiv0, hL, hR, hLHi, hLBit, hRHi, hRBit⟩
  have hLen := hPerm.length_eq
  have hidx : lo + k < arr.length := by omega
  dsimp only
  refine ⟨hPerm, hLo1, hSum, hHi, by omega, hRsz64, hPiv0, hL, hR, ?_, ?_, hRHi, hRBit⟩
  · intro b hb
    rw [bv64_or_shl_bit_getLsbD lmask hk64 _ b]
    have hne : b ≠ k := by omega
    simp only [hne, ↓reduceIte]
    exact hLHi b (by omega)
  · intro b hb hidxb
    rw [bv64_or_shl_bit_getLsbD lmask hk64 _ b]
    by_cases hbk : b = k
    · subst hbk
      simp only [↓reduceIte, hLHi b (Nat.le_refl b), Bool.or_false]
      cases hf : ((arr[lo + b]'hidx).zeroExtend 32).ult (piv.zeroExtend 32) with
      | true =>
        simp only [Bool.not_true]
        exact ⟨fun _ => bv16_lt_imp_le ((bv32_zext16_ult_iff _ _).mp hf), fun h => Bool.noConfusion h⟩
      | false =>
        simp only [Bool.not_false]
        exact ⟨fun h => Bool.noConfusion h, fun _ => (bv32_zext16_ult_false_iff _ _).mp hf⟩
    · simp only [hbk, ↓reduceIte]
      exact hLBit b (by omega) hidxb

theorem blockPartInv_fill_right_step {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz k : Nat} {lmask rmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz k lmask rmask)
    (hk64 : k < 64) (hSum : lo + lsz + (k + 1) ≤ hi) :
    have hidx : hi - 1 - k < arr.length := by
      have := hInv.1.length_eq; have := hInv.2.2.2.1; omega
    let flag := (piv.zeroExtend 32).ule ((arr[hi - 1 - k]'hidx).zeroExtend 32)
    let rmask' := ((if flag then 0#32 else 1#32).zeroExtend 64 <<< ((BitVec.ofNat 64 k).toNat % 64)) ||| rmask
    BlockPartInv xs arr piv lo hi lsz (k + 1) lmask rmask' := by
  rcases hInv with ⟨hPerm, hLo1, _, hHi, hLsz64, _, hPiv0, hL, hR, hLHi, hLBit, hRHi, hRBit⟩
  have hLen := hPerm.length_eq
  have hidx : hi - 1 - k < arr.length := by omega
  dsimp only
  refine ⟨hPerm, hLo1, hSum, hHi, hLsz64, by omega, hPiv0, hL, hR, hLHi, hLBit, ?_, ?_⟩
  · intro b hb
    rw [bv64_or_shl_bit_getLsbD rmask hk64 _ b]
    have hne : b ≠ k := by omega
    simp only [hne, ↓reduceIte]
    exact hRHi b (by omega)
  · intro b hb hidxb
    rw [bv64_or_shl_bit_getLsbD rmask hk64 _ b]
    by_cases hbk : b = k
    · subst hbk
      simp only [↓reduceIte, hRHi b (Nat.le_refl b), Bool.or_false]
      cases hf : (piv.zeroExtend 32).ule ((arr[hi - 1 - b]'hidx).zeroExtend 32) with
      | true =>
        simp only [Bool.not_true]
        exact ⟨fun _ => (bv32_zext16_ule_iff _ _).mp hf, fun h => Bool.noConfusion h⟩
      | false =>
        simp only [Bool.not_false]
        exact ⟨fun h => Bool.noConfusion h, fun _ => bv16_lt_imp_le ((bv32_zext16_ule_false_iff _ _).mp hf)⟩
    · simp only [hbk, ↓reduceIte]
      exact hRBit b (by omega) hidxb

theorem blockPartInv_swap_ctz {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz rsz : Nat} {lmask rmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz rsz lmask rmask)
    (hlNe : lmask ≠ 0#64) (hrNe : rmask ≠ 0#64) :
    let bl := ctz64 lmask
    let br := ctz64 rmask
    let il := lo + bl
    let ir := hi - 1 - br
    bl < lsz ∧ br < rsz ∧ il < arr.length ∧ ir < arr.length ∧ il < ir ∧
    BlockPartInv xs (listSwap arr il ir) piv lo hi lsz rsz
      ((lmask - 1#64) &&& lmask) ((rmask - 1#64) &&& rmask) := by
  rcases hInv with ⟨hPerm, hLo1, hSum, hHi, hLsz64, hRsz64, hPiv0, hL, hR, hLHi, hLBit, hRHi, hRBit⟩
  have hLen := hPerm.length_eq
  have hbl : ctz64 lmask < lsz := by
    by_cases h : ctz64 lmask < lsz; · exact h
    · exfalso; have := hLHi (ctz64 lmask) (by omega)
      rw [(ctz64_spec hlNe).2.1] at this; exact Bool.noConfusion this
  have hbr : ctz64 rmask < rsz := by
    by_cases h : ctz64 rmask < rsz; · exact h
    · exfalso; have := hRHi (ctz64 rmask) (by omega)
      rw [(ctz64_spec hrNe).2.1] at this; exact Bool.noConfusion this
  have hil : lo + ctz64 lmask < arr.length := by omega
  have hir : hi - 1 - ctz64 rmask < arr.length := by omega
  have hlt : lo + ctz64 lmask < hi - 1 - ctz64 rmask := by omega
  refine ⟨hbl, hbr, hil, hir, hlt, ?_⟩
  have hPivL : piv ≤ arr[lo + ctz64 lmask]'hil := (hLBit _ hbl hil).2 (ctz64_spec hlNe).2.1
  have hPivR : arr[hi - 1 - ctz64 rmask]'hir ≤ piv := (hRBit _ hbr hir).2 (ctz64_spec hrNe).2.1
  refine ⟨(listSwap_perm arr _ _).trans hPerm, hLo1, hSum, hHi, hLsz64, hRsz64, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [listSwap_getElem_other arr hil hir (by omega) (by omega) (by omega)]
    exact hPiv0 (by omega)
  · intro i hi1 hiLo hiLen
    have hi' : i < arr.length := by rwa [listSwap_length] at hiLen
    rw [listSwap_getElem_other arr hil hir hi' (by omega) (by omega)]
    exact hL i hi1 hiLo hi'
  · intro j hjHi hjLen
    have hj' : j < arr.length := by rwa [listSwap_length] at hjLen
    rw [listSwap_getElem_other arr hil hir hj' (by omega) (by omega)]
    exact hR j hjHi hj'
  · intro b hb
    rw [bv64_and_sub1_getLsbD hlNe b]
    have hne : b ≠ ctz64 lmask := by omega
    simp only [hne, ↓reduceIte]; exact hLHi b hb
  · intro b hb hidx
    have hidx' : lo + b < arr.length := by rwa [listSwap_length] at hidx
    rw [bv64_and_sub1_getLsbD hlNe b]
    by_cases hbeq : b = ctz64 lmask
    · subst hbeq
      simp only [↓reduceIte]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      rw [listSwap_getElem_left arr hil hir]; exact hPivR
    · simp only [hbeq, ↓reduceIte]
      rw [listSwap_getElem_other arr hil hir hidx' (by omega) (by omega)]
      exact hLBit b hb hidx'
  · intro b hb
    rw [bv64_and_sub1_getLsbD hrNe b]
    have hne : b ≠ ctz64 rmask := by omega
    simp only [hne, ↓reduceIte]; exact hRHi b hb
  · intro b hb hidx
    have hidx' : hi - 1 - b < arr.length := by rwa [listSwap_length] at hidx
    rw [bv64_and_sub1_getLsbD hrNe b]
    by_cases hbeq : b = ctz64 rmask
    · subst hbeq
      simp only [↓reduceIte]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      rw [listSwap_getElem_right arr hil hir]; exact hPivL
    · simp only [hbeq, ↓reduceIte]
      rw [listSwap_getElem_other arr hil hir hidx' (by omega) (by omega)]
      exact hRBit b hb hidx'

theorem blockPartInv_advance_left {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz rsz : Nat} {rmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz rsz 0#64 rmask) :
    BlockPartInv xs arr piv (lo + lsz) hi 0 rsz 0#64 rmask := by
  rcases hInv with ⟨hPerm, hLo1, hSum, hHi, _, hRsz64, hPiv0, hL, hR, _, hLBit, hRHi, hRBit⟩
  refine ⟨hPerm, by omega, by omega, hHi, by omega, hRsz64, hPiv0, ?_, hR,
    fun _ _ => BitVec.getLsbD_zero, fun _ hb => by omega, hRHi, hRBit⟩
  intro i hi1 hilt hiLen
  by_cases h : i < lo
  · exact hL i hi1 h hiLen
  · have hb : i - lo < lsz := by omega
    have hidx : lo + (i - lo) = i := by omega
    have hres := (hLBit (i - lo) hb (by omega)).1 BitVec.getLsbD_zero
    simpa [hidx] using hres

theorem blockPartInv_advance_right {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz rsz : Nat} {lmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz rsz lmask 0#64) :
    BlockPartInv xs arr piv lo (hi - rsz) lsz 0 lmask 0#64 := by
  rcases hInv with ⟨hPerm, hLo1, hSum, hHi, hLsz64, _, hPiv0, hL, hR, hLHi, hLBit, _, hRBit⟩
  refine ⟨hPerm, hLo1, by omega, by omega, hLsz64, by omega, hPiv0, hL, ?_, hLHi, hLBit,
    fun _ _ => BitVec.getLsbD_zero, fun _ hb => by omega⟩
  intro j hjge hjLen
  by_cases h : hi ≤ j
  · exact hR j h hjLen
  · have hb : hi - 1 - j < rsz := by omega
    have hidx : hi - 1 - (hi - 1 - j) = j := by omega
    have hres := (hRBit (hi - 1 - j) hb (by omega)).1 BitVec.getLsbD_zero
    simpa [hidx] using hres

/-! ### 6.1. Single-Sided Cleanup Invariants (`B45`–`B49` and `B53`–`B57`) -/

/-- Invariant for left-bitset cleanup (`B47`): `cur` sweeps downward while draining `lmask`. -/
@[expose] def LeftCleanInv (xs arr : List (BitVec 16)) (piv : BitVec 16)
    (lo cur : Nat) (lmask : BitVec 64) : Prop :=
  arr.Perm xs ∧
  1 ≤ lo ∧ lo ≤ cur + 1 ∧ cur < xs.length ∧ lmask ≠ 0#64 ∧
  (∀ h0 : 0 < arr.length, arr[0]'h0 = piv) ∧
  (∀ i, 1 ≤ i → i < lo → (hi' : i < arr.length) → arr[i]'hi' ≤ piv) ∧
  (∀ j, cur + 1 ≤ j → (hj : j < arr.length) → piv ≤ arr[j]'hj) ∧
  (∀ b, cur + 1 - lo ≤ b → lmask.getLsbD b = false) ∧
  (∀ b, b < cur + 1 - lo → (hidx : lo + b < arr.length) →
    (lmask.getLsbD b = false → arr[lo + b]'hidx ≤ piv) ∧
    (lmask.getLsbD b = true → piv ≤ arr[lo + b]'hidx))

theorem leftCleanInv_nonvacuous (v : BitVec 16) :
    LeftCleanInv [v, v] [v, v] v 1 1 1#64 := by
  refine ⟨List.Perm.refl _, by omega, by omega, by simp, by decide,
    fun _ => rfl, fun _ _ h => by omega, fun _ h hj => by simp at hj; omega,
    fun b hb => ?_, fun b hb _ => ?_⟩
  · have hpos : 1 ≤ b := by omega
    cases b with
    | zero => omega
    | succ k => simp [BitVec.getLsbD_one]
  · have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨fun _ => BitVec.le_refl v, fun _ => BitVec.le_refl v⟩

theorem leftCleanInv_of_block {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz : Nat} {lmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz 0 lmask 0#64)
    (hEq : lo + lsz = hi) (hlNe : lmask ≠ 0#64) :
    1 ≤ hi ∧ LeftCleanInv xs arr piv lo (hi - 1) lmask := by
  rcases hInv with ⟨hPerm, hLo1, _, hHi, _, _, hPiv0, hL, hR, hLHi, hLBit, _, _⟩
  have hLszPos : 0 < lsz := by
    by_cases h : lsz = 0
    · exfalso; subst h
      have := hLHi (ctz64 lmask) (Nat.zero_le _)
      rw [(ctz64_spec hlNe).2.1] at this; exact Bool.noConfusion this
    · omega
  have hCurEq : hi - 1 + 1 = hi := by omega
  have hDiffEq : hi - 1 + 1 - lo = lsz := by omega
  refine ⟨by omega, hPerm, hLo1, by omega, by omega, hlNe, hPiv0, hL, ?_, ?_, ?_⟩
  · intro j hj; exact hR j (by omega)
  · intro b hb; exact hLHi b (by omega)
  · intro b hb; exact hLBit b (by omega)

theorem leftCleanInv_step {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {lo cur : Nat} {lmask : BitVec 64}
    (hInv : LeftCleanInv xs arr piv lo cur lmask) :
    let b := hb64 lmask
    let arr' := if cur = lo + b then arr else listSwap arr (lo + b) cur
    let lmask' := lmask &&& ~~~(0xffffffffffffffff#64 <<< ((BitVec.ofNat 64 b).toNat % 64))
    b < cur + 1 - lo ∧ lo + b ≤ cur ∧ cur < arr.length ∧ lo + b < arr.length ∧
    lmask'.toNat < lmask.toNat ∧
    (lmask' = 0#64 → BitsetPartInv u16Lt xs arr' piv cur cur) ∧
    (lmask' ≠ 0#64 → 0 < cur ∧ LeftCleanInv xs arr' piv lo (cur - 1) lmask') := by
  rcases hInv with ⟨hPerm, hLo1, hLoCur, hCurLt, hlNe, hPiv0, hL, hR, hLHi, hLBit⟩
  have hLen := hPerm.length_eq
  have ⟨hbLt64, hbSet, hbAbove⟩ := hb64_spec hlNe
  have hbLt : hb64 lmask < cur + 1 - lo := by
    by_cases h : hb64 lmask < cur + 1 - lo; · exact h
    · exfalso; have := hLHi (hb64 lmask) (by omega)
      rw [hbSet] at this; exact Bool.noConfusion this
  have hCurArr : cur < arr.length := by omega
  have hLobArr : lo + hb64 lmask < arr.length := by omega
  have hDec := bv64_bic_neg1_shl_toNat_lt hlNe
  dsimp only
  let arr' := if cur = lo + hb64 lmask then arr else listSwap arr (lo + hb64 lmask) cur
  let lmask' := lmask &&& ~~~(0xffffffffffffffff#64 <<< ((BitVec.ofNat 64 (hb64 lmask)).toNat % 64))
  have hPerm' : arr'.Perm xs := by
    dsimp only [arr']; split
    · exact hPerm
    · exact (listSwap_perm arr _ _).trans hPerm
  have hLen' : arr'.length = arr.length := by
    dsimp only [arr']; split
    · rfl
    · exact listSwap_length arr _ _
  have hPiv0' : ∀ h0 : 0 < arr'.length, arr'[0]'h0 = piv := by
    intro h0; dsimp only [arr']; split
    · exact hPiv0 (by omega)
    · rw [listSwap_getElem_other arr hLobArr hCurArr (by omega) (by omega) (by omega)]
      exact hPiv0 (by omega)
  have hL' : ∀ i, 1 ≤ i → i < lo → (hi' : i < arr'.length) → arr'[i]'hi' ≤ piv := by
    intro i h1 hlo hi'; dsimp only [arr']; split
    · exact hL i h1 hlo (by omega)
    · rw [listSwap_getElem_other arr hLobArr hCurArr (by omega) (by omega) (by omega)]
      exact hL i h1 hlo (by omega)
  have hArrCurGe : piv ≤ arr'[cur]'(by omega) := by
    have hPivB : piv ≤ arr[lo + hb64 lmask]'hLobArr := (hLBit (hb64 lmask) hbLt hLobArr).2 hbSet
    dsimp only [arr']; split
    · rename_i heq; simpa [heq] using hPivB
    · rw [listSwap_getElem_right arr hLobArr hCurArr]; exact hPivB
  have hR' : ∀ j, cur ≤ j → (hj : j < arr'.length) → piv ≤ arr'[j]'hj := by
    intro j hjge hjLen
    by_cases hjc : j = cur
    · subst hjc; exact hArrCurGe
    · dsimp only [arr']; split
      · exact hR j (by omega) (by omega)
      · rw [listSwap_getElem_other arr hLobArr hCurArr (by omega) (by omega) (by omega)]
        exact hR j (by omega) (by omega)
  have hHiMask' : ∀ k, cur - lo ≤ k → lmask'.getLsbD k = false := by
    intro k hk
    dsimp only [lmask']; rw [bv64_bic_neg1_shl_getLsbD hlNe k]
    by_cases hkb : k = hb64 lmask
    · simp [hkb]
    · simp only [hkb, ↓reduceIte]
      by_cases hgt : hb64 lmask < k
      · by_cases hk64 : k < 64
        · exact hbAbove k hgt hk64
        · exact BitVec.getLsbD_of_ge _ _ (by omega)
      · omega
  have hBit' : ∀ k, k < cur - lo → (hidx : lo + k < arr'.length) →
      (lmask'.getLsbD k = false → arr'[lo + k]'hidx ≤ piv) ∧
      (lmask'.getLsbD k = true → piv ≤ arr'[lo + k]'hidx) := by
    intro k hk hidx
    dsimp only [lmask']; rw [bv64_bic_neg1_shl_getLsbD hlNe k]
    by_cases hkb : k = hb64 lmask
    · subst hkb; simp only [↓reduceIte]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      dsimp only [arr']; split
      · exfalso; omega
      · rw [listSwap_getElem_left arr hLobArr hCurArr]
        have hCurBit : lmask.getLsbD (cur - lo) = false := by
          by_cases h64 : cur - lo < 64
          · exact hbAbove (cur - lo) (by omega) h64
          · exact BitVec.getLsbD_of_ge _ _ (by omega)
        have hRes := (hLBit (cur - lo) (by omega) (by omega)).1 hCurBit
        have hEqIdx : lo + (cur - lo) = cur := by omega
        simpa [hEqIdx] using hRes
    · simp only [hkb, ↓reduceIte]
      have hEqElem : arr'[lo + k]'hidx = arr[lo + k]'(by omega) := by
        dsimp only [arr']; split
        · rfl
        · rw [listSwap_getElem_other arr hLobArr hCurArr (by omega) (by omega) (by omega)]
      rw [hEqElem]; exact hLBit k (by omega) (by omega)
  refine ⟨hbLt, by omega, hCurArr, hLobArr, hDec, ?_, ?_⟩
  · intro hZero
    have hAllL : ∀ i, 1 ≤ i → i < cur → (hi' : i < arr'.length) → arr'[i]'hi' ≤ piv := by
      intro i h1 hcur hi'
      by_cases h : i < lo
      · exact hL' i h1 h hi'
      · have hRes := (hBit' (i - lo) (by omega) (by omega)).1 (by dsimp only [lmask']; rw [hZero]; exact BitVec.getLsbD_zero)
        have hEqIdx : lo + (i - lo) = i := by omega
        simpa [hEqIdx] using hRes
    have hLoLeCur : lo ≤ cur := by omega
    refine ⟨hPerm', by omega, Nat.le_refl cur, by rw [hLen']; omega, hPiv0', ?_, ?_⟩
    · intro i hi h1 hcur; exact (u16Lt_eq_false_iff_le _ _).mpr (hAllL i h1 hcur hi)
    · intro j hj hcur; exact (u16Lt_eq_false_iff_le _ _).mpr (hR' j hcur hj)
  · intro hNe
    have hPosDiff : 0 < cur - lo := by
      by_cases h0 : cur - lo = 0
      · exfalso; have hctz := (ctz64_spec hNe).2.1
        have := hHiMask' (ctz64 lmask') (by omega)
        dsimp only [lmask'] at this
        rw [hctz] at this; exact Bool.noConfusion this
      · omega
    refine ⟨by omega, hPerm', hLo1, by omega, by omega, hNe, hPiv0', hL', ?_, ?_, ?_⟩
    · intro j hj; exact hR' j (by omega)
    · intro k hk; exact hHiMask' k (by omega)
    · intro k hk; exact hBit' k (by omega)

/-- Invariant for right-bitset cleanup (`B56`): `cur` sweeps upward while draining `rmask`. -/
@[expose] def RightCleanInv (xs arr : List (BitVec 16)) (piv : BitVec 16)
    (cur hi : Nat) (rmask : BitVec 64) : Prop :=
  arr.Perm xs ∧
  1 ≤ cur ∧ cur ≤ hi ∧ hi ≤ xs.length ∧ rmask ≠ 0#64 ∧
  (∀ h0 : 0 < arr.length, arr[0]'h0 = piv) ∧
  (∀ i, 1 ≤ i → i < cur → (hi' : i < arr.length) → arr[i]'hi' ≤ piv) ∧
  (∀ j, hi ≤ j → (hj : j < arr.length) → piv ≤ arr[j]'hj) ∧
  (∀ b, hi - cur ≤ b → rmask.getLsbD b = false) ∧
  (∀ b, b < hi - cur → (hidx : hi - 1 - b < arr.length) →
    (rmask.getLsbD b = false → piv ≤ arr[hi - 1 - b]'hidx) ∧
    (rmask.getLsbD b = true → arr[hi - 1 - b]'hidx ≤ piv))

theorem rightCleanInv_nonvacuous (v : BitVec 16) :
    RightCleanInv [v, v] [v, v] v 1 2 1#64 := by
  refine ⟨List.Perm.refl _, by omega, by omega, by simp, by decide,
    fun _ => rfl, fun _ _ h => by omega, fun _ h hj => by simp at hj; omega,
    fun b hb => ?_, fun b hb _ => ?_⟩
  · cases b with
    | zero => omega
    | succ k => simp [BitVec.getLsbD_one]
  · have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨fun _ => BitVec.le_refl v, fun _ => BitVec.le_refl v⟩

theorem rightCleanInv_of_block {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi rsz : Nat} {rmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi 0 rsz 0#64 rmask)
    (hEq : lo + rsz = hi) (hrNe : rmask ≠ 0#64) :
    1 ≤ hi ∧ RightCleanInv xs arr piv lo hi rmask := by
  rcases hInv with ⟨hPerm, hLo1, _, hHi, _, _, hPiv0, hL, hR, _, _, hRHi, hRBit⟩
  have hDiffEq : hi - lo = rsz := by omega
  refine ⟨by omega, hPerm, hLo1, by omega, hHi, hrNe, hPiv0, hL, hR, ?_, ?_⟩
  · intro b hb; exact hRHi b (by omega)
  · intro b hb; exact hRBit b (by omega)

theorem rightCleanInv_step {xs arr : List (BitVec 16)} {piv : BitVec 16}
    {cur hi : Nat} {rmask : BitVec 64}
    (hInv : RightCleanInv xs arr piv cur hi rmask) :
    let b := hb64 rmask
    let arr' := if cur = hi - 1 - b then arr else listSwap arr cur (hi - 1 - b)
    let rmask' := rmask &&& ~~~(0xffffffffffffffff#64 <<< ((BitVec.ofNat 64 b).toNat % 64))
    b < hi - cur ∧ cur ≤ hi - 1 - b ∧ cur < arr.length ∧ hi - 1 - b < arr.length ∧
    rmask'.toNat < rmask.toNat ∧
    (rmask' = 0#64 → BitsetPartInv u16Lt xs arr' piv (cur + 1) (cur + 1)) ∧
    (rmask' ≠ 0#64 → RightCleanInv xs arr' piv (cur + 1) hi rmask') := by
  rcases hInv with ⟨hPerm, hCur1, hCurHi, hHi, hrNe, hPiv0, hL, hR, hRHi, hRBit⟩
  have hLen := hPerm.length_eq
  have ⟨hbLt64, hbSet, hbAbove⟩ := hb64_spec hrNe
  have hbLt : hb64 rmask < hi - cur := by
    by_cases h : hb64 rmask < hi - cur; · exact h
    · exfalso; have := hRHi (hb64 rmask) (by omega)
      rw [hbSet] at this; exact Bool.noConfusion this
  have hCurArr : cur < arr.length := by omega
  have hHibArr : hi - 1 - hb64 rmask < arr.length := by omega
  have hDec := bv64_bic_neg1_shl_toNat_lt hrNe
  dsimp only
  let arr' := if cur = hi - 1 - hb64 rmask then arr else listSwap arr cur (hi - 1 - hb64 rmask)
  let rmask' := rmask &&& ~~~(0xffffffffffffffff#64 <<< ((BitVec.ofNat 64 (hb64 rmask)).toNat % 64))
  have hPerm' : arr'.Perm xs := by
    dsimp only [arr']; split
    · exact hPerm
    · exact (listSwap_perm arr _ _).trans hPerm
  have hLen' : arr'.length = arr.length := by
    dsimp only [arr']; split
    · rfl
    · exact listSwap_length arr _ _
  have hPiv0' : ∀ h0 : 0 < arr'.length, arr'[0]'h0 = piv := by
    intro h0; dsimp only [arr']; split
    · exact hPiv0 (by omega)
    · rw [listSwap_getElem_other arr hCurArr hHibArr (by omega) (by omega) (by omega)]
      exact hPiv0 (by omega)
  have hArrCurLe : arr'[cur]'(by omega) ≤ piv := by
    have hPivB : arr[hi - 1 - hb64 rmask]'hHibArr ≤ piv := (hRBit (hb64 rmask) hbLt hHibArr).2 hbSet
    dsimp only [arr']; split
    · rename_i heq; simpa [heq] using hPivB
    · rw [listSwap_getElem_left arr hCurArr hHibArr]; exact hPivB
  have hL' : ∀ i, 1 ≤ i → i < cur + 1 → (hi' : i < arr'.length) → arr'[i]'hi' ≤ piv := by
    intro i h1 hilt hi'
    by_cases hic : i = cur
    · subst hic; exact hArrCurLe
    · dsimp only [arr']; split
      · exact hL i h1 (by omega) (by omega)
      · rw [listSwap_getElem_other arr hCurArr hHibArr (by omega) (by omega) (by omega)]
        exact hL i h1 (by omega) (by omega)
  have hR' : ∀ j, hi ≤ j → (hj : j < arr'.length) → piv ≤ arr'[j]'hj := by
    intro j hjge hjLen; dsimp only [arr']; split
    · exact hR j hjge (by omega)
    · rw [listSwap_getElem_other arr hCurArr hHibArr (by omega) (by omega) (by omega)]
      exact hR j hjge (by omega)
  have hHiMask' : ∀ k, hi - (cur + 1) ≤ k → rmask'.getLsbD k = false := by
    intro k hk
    dsimp only [rmask']; rw [bv64_bic_neg1_shl_getLsbD hrNe k]
    by_cases hkb : k = hb64 rmask
    · simp [hkb]
    · simp only [hkb, ↓reduceIte]
      by_cases hgt : hb64 rmask < k
      · by_cases hk64 : k < 64
        · exact hbAbove k hgt hk64
        · exact BitVec.getLsbD_of_ge _ _ (by omega)
      · omega
  have hBit' : ∀ k, k < hi - (cur + 1) → (hidx : hi - 1 - k < arr'.length) →
      (rmask'.getLsbD k = false → piv ≤ arr'[hi - 1 - k]'hidx) ∧
      (rmask'.getLsbD k = true → arr'[hi - 1 - k]'hidx ≤ piv) := by
    intro k hk hidx
    dsimp only [rmask']; rw [bv64_bic_neg1_shl_getLsbD hrNe k]
    by_cases hkb : k = hb64 rmask
    · subst hkb; simp only [↓reduceIte]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      dsimp only [arr']; split
      · exfalso; omega
      · rw [listSwap_getElem_right arr hCurArr hHibArr]
        have hCurBit : rmask.getLsbD (hi - 1 - cur) = false := by
          by_cases h64 : hi - 1 - cur < 64
          · exact hbAbove (hi - 1 - cur) (by omega) h64
          · exact BitVec.getLsbD_of_ge _ _ (by omega)
        have hRes := (hRBit (hi - 1 - cur) (by omega) (by omega)).1 hCurBit
        have hEqIdx : hi - 1 - (hi - 1 - cur) = cur := by omega
        simpa [hEqIdx] using hRes
    · simp only [hkb, ↓reduceIte]
      have hEqElem : arr'[hi - 1 - k]'hidx = arr[hi - 1 - k]'(by omega) := by
        dsimp only [arr']; split
        · rfl
        · rw [listSwap_getElem_other arr hCurArr hHibArr (by omega) (by omega) (by omega)]
      rw [hEqElem]; exact hRBit k (by omega) (by omega)
  refine ⟨hbLt, by omega, hCurArr, hHibArr, hDec, ?_, ?_⟩
  · intro hZero
    have hAllR : ∀ j, cur + 1 ≤ j → (hj : j < arr'.length) → piv ≤ arr'[j]'hj := by
      intro j hjge hjLen
      by_cases h : hi ≤ j
      · exact hR' j h hjLen
      · have hRes := (hBit' (hi - 1 - j) (by omega) (by omega)).1 (by dsimp only [rmask']; rw [hZero]; exact BitVec.getLsbD_zero)
        have hEqIdx : hi - 1 - (hi - 1 - j) = j := by omega
        simpa [hEqIdx] using hRes
    refine ⟨hPerm', by omega, Nat.le_refl _, by rw [hLen']; omega, hPiv0', ?_, ?_⟩
    · intro i hi' h1 hilt; exact (u16Lt_eq_false_iff_le _ _).mpr (hL' i h1 hilt hi')
    · intro j hj hjge; exact (u16Lt_eq_false_iff_le _ _).mpr (hAllR j hjge hj)
  · intro hNe
    have hPosDiff : 0 < hi - (cur + 1) := by
      by_cases h0 : hi - (cur + 1) = 0
      · exfalso; have hctz := (ctz64_spec hNe).2.1
        have := hHiMask' (ctz64 rmask') (by omega)
        dsimp only [rmask'] at this
        rw [hctz] at this; exact Bool.noConfusion this
      · omega
    exact ⟨hPerm', by omega, by omega, hHi, hNe, hPiv0', hL', hR', hHiMask', hBit'⟩

/-- Connect `bitsetPartInv_finish_pivot` to the `stdBitsetPartitionU16Spec` postcondition. -/
theorem bitsetPartInv_finish_to_stop {first r1 : BitVec 64} {xs arr : List (BitVec 16)}
    {piv : BitVec 16} {lo : Nat} {nrs : RegEnv}
    (hInv : BitsetPartInv u16Lt xs arr piv lo lo) :
    let ys := listSwap arr 0 (lo - 1)
    BitsetStop first xs
      (.ret [.int .w64 (u16Ptr first (lo - 1)), .int .w64 r1] nrs)
      [.init first .full (u16ListBytes ys)] := by
  have ⟨hPerm, hkLt, hL, hR⟩ := bitsetPartInv_finish_pivot strictWeakOrder_u16 hInv
  refine ⟨rfl, listSwap arr 0 (lo - 1), lo - 1, rfl, hPerm, hkLt, rfl, ?_, ?_⟩
  · intro i hi
    have hiLen : i < (listSwap arr 0 (lo - 1)).length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hiLen, List.getElem?_eq_getElem hkLt]
    exact (u16Lt_eq_false_iff_le _ _).mp (hL hkLt i hiLen hi)
  · intro j hkj hjLen
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hkLt, List.getElem?_eq_getElem hjLen]
    exact (u16Lt_eq_false_iff_le _ _).mp (hR hkLt j hjLen hkj)

theorem listSwap_self_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    listSwap xs i i = xs := by
  rw [listSwap_eq_set_set xs hi hi]
  simp [List.set_getElem_self]

theorem list_set_self_of_eq {α : Type} (xs : List α) {i : Nat} {v : α}
    (hi : i < xs.length) (hv : xs[i] = v) :
    xs.set i v = xs := by
  subst hv; exact List.set_getElem_self hi

end VerifiedLibraries.Libcxx.Sort

end
