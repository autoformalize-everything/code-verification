/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# 128-Bit Division Contracts (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivContracts`)

Shared AAPCS64 contracts and 128-bit register-pair helpers for `compiler_builtins` 128-bit division:
- `u128OfPair`, `u128Lo`, `u128Hi`
- `u128DivRemSpec` (`compiler_builtins::int::specialized_div_rem::u128_div_rem`)
- `udivti3Spec` (`__udivti3`)
- `divti3Spec` (`__divti3`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep

/-- Pack a little-endian `(lo, hi)` pair of 64-bit registers into a `BitVec 128`. -/
@[expose] def u128OfPair (lo hi : BitVec 64) : BitVec 128 :=
  hi ++ lo

/-- Extract the low 64 bits of a `BitVec 128`. -/
@[expose] def u128Lo (x : BitVec 128) : BitVec 64 :=
  x.truncate 64

/-- Extract the high 64 bits of a `BitVec 128`. -/
@[expose] def u128Hi (x : BitVec 128) : BitVec 64 :=
  (x >>> 64).truncate 64

theorem u128OfPair_toNat (lo hi : BitVec 64) :
    (u128OfPair lo hi).toNat = lo.toNat + 2 ^ 64 * hi.toNat := by
  have hlo := lo.isLt
  have hhi := hi.isLt
  have heq : hi ++ lo = BitVec.ofNat 128 (lo.toNat + 2 ^ 64 * hi.toNat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h64 : i < 64
    · simp only [h64, ↓reduceIte, BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (lo.toNat + 2 ^ 64 * hi.toNat) / 2 ^ i =
          lo.toNat / 2 ^ i + 2 ^ (64 - i) * hi.toNat := by
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have heven : 2 ∣ 2 ^ (64 - i) := by
        have h1 : 64 - i = (64 - i - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      rcases heven with ⟨k, hk⟩
      rw [hdiv, hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      simp [hi_lt]
    · simp only [h64, ↓reduceIte]
      have hj : i - 64 < 64 := by omega
      simp only [BitVec.getLsbD_eq_getElem, hj, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ 64 * 2 ^ (i - 64) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
      simp [hi_lt]
  unfold u128OfPair
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem u128Lo_ofPair (lo hi : BitVec 64) : u128Lo (u128OfPair lo hi) = lo := by
  apply BitVec.eq_of_toNat_eq
  unfold u128Lo
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, u128OfPair_toNat]
  have hlo := lo.isLt
  omega

theorem u128Hi_ofPair (lo hi : BitVec 64) : u128Hi (u128OfPair lo hi) = hi := by
  apply BitVec.eq_of_toNat_eq
  unfold u128Hi
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      u128OfPair_toNat, Nat.shiftRight_eq_div_pow]
  have hlo := lo.isLt
  have hhi := hi.isLt
  have hdiv : (lo.toNat + 2 ^ 64 * hi.toNat) / 2 ^ 64 = hi.toNat := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [hdiv, Nat.mod_eq_of_lt hhi]

theorem u128OfPair_lo_hi (x : BitVec 128) : u128OfPair (u128Lo x) (u128Hi x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [u128OfPair_toNat]
  unfold u128Lo u128Hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hdiv : x.toNat / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have := Nat.div_add_mod x.toNat (2 ^ 64)
  omega

theorem u128OfPair_eq_zero_iff (lo hi : BitVec 64) :
    u128OfPair lo hi = 0#128 ↔ lo = 0#64 ∧ hi = 0#64 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [u128OfPair_toNat, BitVec.toNat_zero] at ht
    exact ⟨BitVec.eq_of_toNat_eq (by simpa using (by omega : lo.toNat = 0)),
           BitVec.eq_of_toNat_eq (by simpa using (by omega : hi.toNat = 0))⟩
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_toNat_eq
    rw [u128OfPair_toNat]
    simp

/-- Mangled Rust v0 symbol name for `compiler_builtins::int::specialized_div_rem::u128_div_rem`. -/
abbrev u128DivRemSym : String :=
  "_RNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_rem"

/-- Full 128-bit unsigned division-and-remainder contract for
    `compiler_builtins::int::specialized_div_rem::u128_div_rem(n : (x0, x1), d : (x2, x3), sret : x8)`:
    for every `d ≠ 0#128`, writes `(n / d, n % d)` as two little-endian `u128` pairs into the
    32-byte `sret` buffer at `rb.x8`. -/
@[expose] def u128DivRemSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜u128OfPair rb.x2 rb.x3 ≠ 0#128 ∧ rb.x8.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x8 32
  post := fun rb _ =>
    let n := u128OfPair rb.x0 rb.x1
    let d := u128OfPair rb.x2 rb.x3
    let q := n / d
    let r := n % d
    ptsToU64 rb.x8 .full (u128Lo q) ∗
    ptsToU64 (rb.x8 + 8#64) .full (u128Hi q) ∗
    ptsToU64 (rb.x8 + 16#64) .full (u128Lo r) ∗
    ptsToU64 (rb.x8 + 24#64) .full (u128Hi r)

#derive_abi_frames u128DivRemSpec

/-- Full 128-bit unsigned division contract for `__udivti3(n : (x0, x1), d : (x2, x3)) -> (x0, x1)`. -/
@[expose] def udivti3Spec : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜u128OfPair rb.x2 rb.x3 ≠ 0#128⌝
  post := fun rb rb' =>
    let q := u128OfPair rb.x0 rb.x1 / u128OfPair rb.x2 rb.x3
    ⌜rb'.x0 = u128Lo q ∧ rb'.x1 = u128Hi q⌝

#derive_abi_frames udivti3Spec

/-- Full 128-bit signed truncating division contract for
    `__divti3(n : (x0, x1), d : (x2, x3)) -> (x0, x1)`. -/
@[expose] def divti3Spec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜u128OfPair rb.x2 rb.x3 ≠ 0#128⌝
  post := fun rb rb' =>
    let q := BitVec.sdiv (u128OfPair rb.x0 rb.x1) (u128OfPair rb.x2 rb.x3)
    ⌜rb'.x0 = u128Lo q ∧ rb'.x1 = u128Hi q⌝

#derive_abi_frames divti3Spec

end VerifiedLibraries.RustStd

end
