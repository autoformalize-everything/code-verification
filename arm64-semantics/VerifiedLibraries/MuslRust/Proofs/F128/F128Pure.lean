/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.BV.BitOpsEval

/-!
# Pure IEEE 754 `binary128` (`long double`) Operations & Arithmetic Bridges (`F128Pure`)

Shared pure IEEE 754 `binary128` definitions (`f128Sign`, `f128Abs`, `f128Copysign`, `f128Exp`,
`f128Mant`, `f128IsNaN`, `f128IsZero`, `f128Classify`, `f128Lt`, `f128CmpLe`, `f128CmpGe`) and
fast pure-`Nat` / `AddWithCarry64` bridge lemmas (zero SAT/SMT) reused across `F128Cmp` and
`F128Conv`, plus the generic `abiCallOk_of_same_code` deduplication combinator for identical
reloc-free atoms.

- **Layer / Role**: Untrusted proof helper module (`Role::Proof`, `0` TCB).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

/-! ## 1. Pure IEEE 754 `binary128` Operations -/

/-- Sign bit of an IEEE 754 `binary128` word (`bit 127`). -/
@[expose] def f128Sign (x : BitVec 128) : Bool :=
  x.toNat ≥ 2 ^ 127

/-- Clear bit 127 (`|x|`). -/
@[expose] def f128Abs (x : BitVec 128) : BitVec 128 :=
  x &&& 0x7fffffffffffffffffffffffffffffff#128

/-- Combine magnitude of `x` with sign bit of `y`. -/
@[expose] def f128Copysign (x y : BitVec 128) : BitVec 128 :=
  f128Abs x ||| (y &&& 0x80000000000000000000000000000000#128)

/-- 15-bit biased exponent (`bits [126:112]`). -/
@[expose] def f128Exp (x : BitVec 128) : BitVec 15 :=
  x.extractLsb' 112 15

/-- 112-bit trailing significand (`bits [111:0]`). -/
@[expose] def f128Mant (x : BitVec 128) : BitVec 112 :=
  x.extractLsb' 0 112

/-- True iff `x` is a `binary128` NaN (`exp = 0x7fff ∧ mant ≠ 0`). -/
@[expose] def f128IsNaN (x : BitVec 128) : Bool :=
  f128Exp x == 0x7fff#15 && f128Mant x != 0#112

/-- True iff `x` is `+0.0L` or `-0.0L`. -/
@[expose] def f128IsZero (x : BitVec 128) : Bool :=
  f128Abs x == 0#128

/-- musl `__fpclassifyl` class code:
    `0 = FP_NAN`, `1 = FP_INFINITE`, `2 = FP_ZERO`, `3 = FP_SUBNORMAL`, `4 = FP_NORMAL`. -/
@[expose] def f128Classify (x : BitVec 128) : BitVec 64 :=
  if f128Exp x == 0#15 then
    if f128Mant x == 0#112 then 2#64 else 3#64
  else if f128Exp x == 0x7fff#15 then
    if f128Mant x == 0#112 then 1#64 else 0#64
  else
    4#64

/-- Strict IEEE 754 total-value `<` on non-NaN `binary128` numbers (`-0` and `+0` are equal). -/
@[expose] def f128Lt (a b : BitVec 128) : Bool :=
  if f128IsZero a && f128IsZero b then false
  else match f128Sign a, f128Sign b with
  | true, false  => true
  | false, true  => false
  | false, false => a < b
  | true, true   => b < a

/-- `compiler_builtins` `__eqtf2` / `__netf2` / `__lttf2` / `__letf2` result (`w0`):
    returns `1` on NaN (unordered), `0` if equal (including `±0`), `-1` if `a < b`, `1` if `a > b`. -/
@[expose] def f128CmpLe (a b : BitVec 128) : BitVec 32 :=
  if f128IsNaN a || f128IsNaN b then 1#32
  else if f128IsZero a && f128IsZero b then 0#32
  else if a == b then 0#32
  else if f128Lt a b then (-1#32)
  else 1#32

/-- `compiler_builtins` `__getf2` result (`w0`):
    returns `-1` on NaN (unordered), `0` if equal (including `±0`), `-1` if `a < b`, `1` if `a > b`. -/
@[expose] def f128CmpGe (a b : BitVec 128) : BitVec 32 :=
  if f128IsNaN a || f128IsNaN b then (-1#32)
  else f128CmpLe a b

/-! ## 2. Identical-Atom Deduplication -/

private theorem codeAtomRealizesWords_relocs_nil (a b : CodeAtom) (pl1 pl2 : LinkPlacement)
    (base : BitVec 64) (hRa : a.relocs = []) (hRb : b.relocs = []) :
    ∀ n off bs slice,
      codeAtomRealizesWords a pl1 base n off bs slice =
      codeAtomRealizesWords b pl2 base n off bs slice
  | 0, _, _, _ => rfl
  | 1, off, bs, slice => by
    unfold codeAtomRealizesWords
    simp only [hRa, hRb, relocSiteAt, List.find?_nil]
  | n + 2, off, bs, slice => by
    unfold codeAtomRealizesWords
    simp only [relaxableAdrpAddAt, relaxableGotPairAt, relaxableTlsIePairAt,
      relocSiteAt, hRa, hRb, List.find?_nil]
    rw [codeAtomRealizesWords_relocs_nil a b pl1 pl2 base hRa hRb (n + 1)]

/-- Reuse an `AbiCallOk` proof across two reloc-free `CodeAtom`s with identical bytes & align. -/
theorem abiCallOk_of_same_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {a b : CodeAtom} {spec : AbiSpec}
    (hAlign : a.align = b.align) (hBytes : a.bytes = b.bytes)
    (hRa : a.relocs = []) (hRb : b.relocs = [])
    (hOk : ∀ pl' : LinkPlacement, AbiCallOk onExit (pl'.atomAddr a.id) (CodeAtomLoaded a pl') spec) :
    AbiCallOk onExit (pl.atomAddr b.id) (CodeAtomLoaded b pl) spec := by
  let pl' : LinkPlacement :=
    { pl with atomAddr := fun id => if id == a.id then pl.atomAddr b.id else pl.atomAddr id }
  have hAddr : pl'.atomAddr a.id = pl.atomAddr b.id := by simp [pl']
  have hCode : CodeAtomLoaded a pl' = CodeAtomLoaded b pl := by
    unfold CodeAtomLoaded
    congr 1; funext slice
    have hReal : codeAtomRealizesSlice a pl' slice = codeAtomRealizesSlice b pl slice := by
      unfold codeAtomRealizesSlice
      simp only [hAlign, hBytes, hRa, hRb, hAddr]
      rw [codeAtomRealizesWords_relocs_nil a b pl' pl (pl.atomAddr b.id) hRa hRb]
    rw [hReal, hAddr]
  have h := hOk pl'
  rwa [hAddr, hCode] at h

/-! ## 3. Fast Pure `Nat`/Bitwise & `AddWithCarry64` Lemmas -/

theorem bf_bfm_ne_ubfm : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := by decide
theorem bf_ubfm_eq_ubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide

theorem nat_or_eq_add_of_and_zero : ∀ a b : Nat, a &&& b = 0 → a ||| b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha; simp
    · have hdiv : (a / 2) &&& (b / 2) = 0 := by
        have := congrArg (· / 2) h
        simpa [Nat.and_div_two] using this
      have hih := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (b / 2) hdiv
      have hmod : (a % 2) &&& (b % 2) = 0 := by
        have h0 := congrArg (· % 2 ^ 1) h
        rw [Nat.and_mod_two_pow] at h0
        simpa using h0
      have h1 : (a ||| b) / 2 = (a / 2) ||| (b / 2) := Nat.or_div_two
      have h2 : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
        simpa using (Nat.or_mod_two_pow (a := a) (b := b) (n := 1))
      have hbit : (a % 2) ||| (b % 2) = a % 2 + b % 2 := by
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
      omega

theorem toNat_or_eq_add_of_and_zero {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    (x ||| y).toNat = x.toNat + y.toNat := by
  have hz : x.toNat &&& y.toNat = 0 := by
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and] using this
  rw [BitVec.toNat_or, nat_or_eq_add_of_and_zero _ _ hz]

theorem toNat_and_two_pow_sub_one {w : Nat} (x : BitVec w) (n : Nat) (hn : n ≤ w) :
    (x &&& BitVec.ofNat w (2 ^ n - 1)).toNat = x.toNat % 2 ^ n := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) hn)),
      Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_lo64 (x : BitVec 128) :
    (x.extractLsb' 0 64).toNat = x.toNat % 2 ^ 64 := by
  simp [BitVec.extractLsb'_toNat]

theorem toNat_hi64 (x : BitVec 128) :
    (x.extractLsb' 64 64).toNat = x.toNat / 2 ^ 64 := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem toNat_and_mask63 (w : BitVec 64) :
    (w &&& 0x7fffffffffffffff#64).toNat = w.toNat % 2 ^ 63 := by
  rw [show (0x7fffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - 1) by decide]
  exact toNat_and_two_pow_sub_one w 63 (by decide)

theorem toNat_and_mask48 (w : BitVec 64) :
    (w &&& 0xffffffffffff#64).toNat = w.toNat % 2 ^ 48 := by
  rw [show (0xffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 48 - 1) by decide]
  exact toNat_and_two_pow_sub_one w 48 (by decide)

theorem toNat_and_mask127 (x : BitVec 128) :
    (f128Abs x).toNat = x.toNat % 2 ^ 127 := by
  unfold f128Abs
  rw [show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 127 - 1) by decide]
  exact toNat_and_two_pow_sub_one x 127 (by decide)

theorem toNat_f128Exp (x : BitVec 128) :
    (f128Exp x).toNat = (x.toNat / 2 ^ 112) % 2 ^ 15 := by
  simp [f128Exp, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem toNat_f128Mant (x : BitVec 128) :
    (f128Mant x).toNat = x.toNat % 2 ^ 112 := by
  simp [f128Mant, BitVec.extractLsb'_toNat]

theorem toNat_append64 (hi lo : BitVec 64) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  apply nat_or_eq_add_of_and_zero
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.zero_testBit]
  by_cases h64 : 64 ≤ i
  · have : lo.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) h64))
    simp [this]
  · simp [h64]

/-- Carry output of `AddWithCarry64 a (~~~b) c` (`a - b - !c` borrow-free iff `b + !c ≤ a`). -/
theorem addWithCarry64_sub_c (a b : BitVec 64) (cin : Bool) :
    (AsmCore.AddWithCarry64 a (~~~b) cin).2.c = decide (b.toNat + (if cin then 0 else 1) ≤ a.toNat) := by
  have h := AtomSep.BV.addWithCarry64_val a (~~~b) cin
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have hr := (AsmCore.AddWithCarry64 a (~~~b) cin).1.isLt
  cases hc : (AsmCore.AddWithCarry64 a (~~~b) cin).2.c <;> cases cin <;> simp_all <;> omega

/-- `N == V` flag of `AddWithCarry64 a (~~~b) c` (128-bit signed `≥` when `c` is low-word carry). -/
theorem addWithCarry64_sub_ge (a b : BitVec 64) (cin : Bool) :
    ((AsmCore.AddWithCarry64 a (~~~b) cin).2.n == (AsmCore.AddWithCarry64 a (~~~b) cin).2.v) =
      decide (b.toInt + (if cin then 0 else 1) ≤ a.toInt) := by
  have hbool : ∀ x y : Bool, (x == (y != x)) = !y := by decide
  have hse : ∀ x : BitVec 64, (BitVec.signExtend 65 x).toNat =
      if 2 * x.toNat < 2 ^ 64 then x.toNat else x.toNat + 2 ^ 64 := by
    intro x
    have hI : (BitVec.signExtend 65 x).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide)
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hI
    have hx := x.isLt; have hs := (BitVec.signExtend 65 x).isLt
    by_cases h1 : 2 * x.toNat < 2 ^ 64 <;> by_cases h2 : 2 * (BitVec.signExtend 65 x).toNat < 2 ^ 65 <;>
      simp [h1, h2] at hI ⊢ <;> omega
  unfold AsmCore.AddWithCarry64
  dsimp only
  rw [hbool]
  have ha := a.isLt; have hb := b.isLt
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have hflip : (2 * (2 ^ 64 - 1 - b.toNat) < 2 ^ 64) ↔ ¬(2 * b.toNat < 2 ^ 64) := by omega
  cases cin
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.msb_eq_decide, BitVec.zero_add,
      BitVec.toNat_add, hse, BitVec.toInt_eq_toNat_cond, hnot, hflip]
    by_cases h1 : 2 * a.toNat < 2 ^ 64 <;> by_cases h2 : 2 * b.toNat < 2 ^ 64 <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      (apply Bool.eq_iff_iff.mpr; simp; omega)
  · simp only [↓reduceIte, BitVec.msb_eq_decide, BitVec.toNat_add, hse,
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, hnot, hflip]
    by_cases h1 : 2 * a.toNat < 2 ^ 64 <;> by_cases h2 : 2 * b.toNat < 2 ^ 64 <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      (apply Bool.eq_iff_iff.mpr; simp; omega)

theorem f128_isNaN_iff_sbcs (x : BitVec 128) :
    (!(AsmCore.AddWithCarry64 0x7fff000000000000#64 (~~~(x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64))
        (AsmCore.AddWithCarry64 0#64 (~~~(x.extractLsb' 0 64)) true).2.c).2.c) = f128IsNaN x := by
  rw [addWithCarry64_sub_c, addWithCarry64_sub_c, toNat_and_mask63, toNat_hi64, toNat_lo64]
  unfold f128IsNaN
  have he := toNat_f128Exp x; have hm := toNat_f128Mant x; have hx := x.isLt
  have heq : (f128Exp x == 0x7fff#15) = decide ((f128Exp x).toNat = 0x7fff) := by
    apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq]
  have hmq : (f128Mant x != 0#112) = decide ((f128Mant x).toNat ≠ 0) := by
    apply Bool.eq_iff_iff.mpr; simp [bne, BitVec.toNat_eq]
  rw [heq, hmq, he, hm]
  simp only [BitVec.toNat_ofNat]
  by_cases h0 : x.toNat % 2 ^ 64 = 0 <;> by_cases h1 : (x.toNat / 2 ^ 112) % 2 ^ 15 = 0x7fff <;>
    by_cases h2 : x.toNat % 2 ^ 112 = 0 <;> simp_all <;> try omega

theorem f128_bothZero_iff_or (a b : BitVec 128) :
    ((b.extractLsb' 0 64 ||| a.extractLsb' 0 64 |||
      (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64 |||
       a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)) == 0#64) =
    (f128IsZero a && f128IsZero b) := by
  have hor0 : ∀ u v : BitVec 64, (u ||| v) = 0#64 ↔ u = 0#64 ∧ v = 0#64 := by
    intro u v; constructor
    · intro h; constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; have := congrArg (·.getLsbD i) h; simp_all)
    · rintro ⟨rfl, rfl⟩; decide
  have hz : ∀ x : BitVec 128, f128IsZero x = true ↔
      x.extractLsb' 0 64 = 0#64 ∧ (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) = 0#64 := by
    intro x; unfold f128IsZero
    simp only [beq_iff_eq, BitVec.toNat_eq, toNat_and_mask127, toNat_lo64, toNat_and_mask63,
      toNat_hi64, BitVec.toNat_ofNat]
    have := x.isLt; omega
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, hor0, Bool.and_eq_true, hz]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h2, h4⟩, ⟨h1, h3⟩⟩,
         fun ⟨⟨h2, h4⟩, ⟨h1, h3⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

theorem f128_bothNeg_iff_tst (a b : BitVec 128) :
    (b.extractLsb' 64 64 &&& a.extractLsb' 64 64).getMsbD 0 = (f128Sign a && f128Sign b) := by
  unfold f128Sign
  rw [BitVec.getMsbD_and]
  have hmsb : ∀ x : BitVec 128, (x.extractLsb' 64 64).getMsbD 0 = decide (x.toNat ≥ 2 ^ 127) := by
    intro x
    rw [BitVec.getMsbD_eq_getLsbD, show 64 - 1 - 0 = 63 by decide,
        BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_eq_testBit_toNat, toNat_hi64, Nat.testBit_eq_decide_div_mod_eq]
    have := x.isLt; simp; omega
  rw [hmsb a, hmsb b, Bool.and_comm]

theorem f128_eq_iff_lo_hi (a b : BitVec 128) :
    (a == b) = ((a.extractLsb' 0 64 == b.extractLsb' 0 64) &&
                (a.extractLsb' 64 64 == b.extractLsb' 64 64)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.toNat_eq, toNat_lo64, toNat_hi64]
  have := a.isLt; have := b.isLt; omega

theorem f128_ne_of_lt {a b : BitVec 128} (h : f128Lt a b = true) : (a == b) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro heq; subst heq
  unfold f128Lt at h
  split at h
  · simp at h
  · cases hs : f128Sign a <;> simp [hs] at h

theorem f128_signed_ge_iff (a b : BitVec 128)
    (hNotBothNeg : (f128Sign a && f128Sign b) = false)
    (hNotBothZero : (f128IsZero a && f128IsZero b) = false) :
    ((AsmCore.AddWithCarry64 (a.extractLsb' 64 64) (~~~(b.extractLsb' 64 64))
        (AsmCore.AddWithCarry64 (a.extractLsb' 0 64) (~~~(b.extractLsb' 0 64)) true).2.c).2.n ==
     (AsmCore.AddWithCarry64 (a.extractLsb' 64 64) (~~~(b.extractLsb' 64 64))
        (AsmCore.AddWithCarry64 (a.extractLsb' 0 64) (~~~(b.extractLsb' 0 64)) true).2.c).2.v) =
      !(f128Lt a b) := by
  rw [addWithCarry64_sub_ge, addWithCarry64_sub_c]
  unfold f128Sign at hNotBothNeg
  unfold f128Lt f128Sign
  simp only [hNotBothZero, Bool.false_eq_true, ↓reduceIte]
  simp only [BitVec.toInt_eq_toNat_cond, toNat_lo64, toNat_hi64, BitVec.lt_def]
  have ha := a.isLt; have hb := b.isLt
  by_cases hsa : a.toNat ≥ 2 ^ 127 <;> by_cases hsb : b.toNat ≥ 2 ^ 127
  · simp [hsa, hsb] at hNotBothNeg
  · simp [hsa, hsb, show ¬(2 * (a.toNat / 2 ^ 64) < 2 ^ 64) by omega,
          show 2 * (b.toNat / 2 ^ 64) < 2 ^ 64 by omega]
    by_cases hl : b.toNat % 2 ^ 64 ≤ a.toNat % 2 ^ 64 <;> simp [hl] <;> omega
  · simp [hsa, hsb, show 2 * (a.toNat / 2 ^ 64) < 2 ^ 64 by omega,
          show ¬(2 * (b.toNat / 2 ^ 64) < 2 ^ 64) by omega]
    by_cases hl : b.toNat % 2 ^ 64 ≤ a.toNat % 2 ^ 64 <;> simp [hl] <;> omega
  · simp [hsa, hsb, show 2 * (a.toNat / 2 ^ 64) < 2 ^ 64 by omega,
          show 2 * (b.toNat / 2 ^ 64) < 2 ^ 64 by omega]
    by_cases hl : b.toNat % 2 ^ 64 ≤ a.toNat % 2 ^ 64 <;>
      by_cases hlt : a.toNat < b.toNat <;> simp [hl, hlt] <;> omega

theorem f128_neg_signed_ge_iff (a b : BitVec 128)
    (hBothNeg : (f128Sign a && f128Sign b) = true)
    (hNotBothZero : (f128IsZero a && f128IsZero b) = false) :
    ((AsmCore.AddWithCarry64 (b.extractLsb' 64 64) (~~~(a.extractLsb' 64 64))
        (AsmCore.AddWithCarry64 (b.extractLsb' 0 64) (~~~(a.extractLsb' 0 64)) true).2.c).2.n ==
     (AsmCore.AddWithCarry64 (b.extractLsb' 64 64) (~~~(a.extractLsb' 64 64))
        (AsmCore.AddWithCarry64 (b.extractLsb' 0 64) (~~~(a.extractLsb' 0 64)) true).2.c).2.v) =
      !(f128Lt a b) := by
  rw [addWithCarry64_sub_ge, addWithCarry64_sub_c]
  unfold f128Sign at hBothNeg
  unfold f128Lt f128Sign
  simp only [hNotBothZero, Bool.false_eq_true, ↓reduceIte]
  simp only [BitVec.toInt_eq_toNat_cond, toNat_lo64, toNat_hi64, BitVec.lt_def]
  have ha := a.isLt; have hb := b.isLt
  have ⟨hsa, hsb⟩ : a.toNat ≥ 2 ^ 127 ∧ b.toNat ≥ 2 ^ 127 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBothNeg; exact hBothNeg
  simp [hsa, hsb, show ¬(2 * (a.toNat / 2 ^ 64) < 2 ^ 64) by omega,
        show ¬(2 * (b.toNat / 2 ^ 64) < 2 ^ 64) by omega]
  by_cases hl : a.toNat % 2 ^ 64 ≤ b.toNat % 2 ^ 64 <;>
    by_cases hlt : b.toNat < a.toNat <;> simp [hl, hlt] <;> omega

private theorem clz_loop_spec {n : Nat} (bv : BitVec n) :
    ∀ k, k ≤ n → (∃ i < k, bv.getLsbD i = true) →
      let c := Arm64.countLeadingZeros.loop bv k
      c < n ∧ n - 1 - c < k ∧ bv.getLsbD (n - 1 - c) = true ∧
        ∀ j, n - 1 - c < j → j < k → bv.getLsbD j = false := by
  intro k hk hex
  induction k with
  | zero => obtain ⟨i, hi, _⟩ := hex; omega
  | succ k' ih =>
    unfold Arm64.countLeadingZeros.loop
    cases hb : bv.getLsbD k'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ i < k', bv.getLsbD i = true := by
        obtain ⟨i, hi, hbi⟩ := hex
        by_cases heq : i = k'
        · subst heq; simp [hb] at hbi
        · exact ⟨i, by omega, hbi⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) hex'
      refine ⟨h1, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases heq : j = k'
      · subst heq; exact hb
      · exact h4 j hj1 (by omega)
    · simp only [↓reduceIte]
      have hsub : n - 1 - (n - 1 - k') = k' := by omega
      refine ⟨by omega, by omega, ?_, fun j hj1 hj2 => by omega⟩
      rw [hsub]; exact hb

/-- Tight power-of-two bracket for `Arm64.countLeadingZeros` on any nonzero bitvector. -/
theorem clz_pow2_bounds {n : Nat} {bv : BitVec n} (hne : bv ≠ 0#n) :
    Arm64.countLeadingZeros bv < n ∧
      2 ^ (n - 1 - Arm64.countLeadingZeros bv) ≤ bv.toNat ∧
      bv.toNat < 2 ^ (n - Arm64.countLeadingZeros bv) := by
  have hex : ∃ i < n, bv.getLsbD i = true := by
    apply Classical.byContradiction
    intro hno
    apply hne
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases hb : bv.getLsbD i
    · simp
    · exact False.elim (hno ⟨i, hi, hb⟩)
  obtain ⟨hc, _, hset, habove⟩ := clz_loop_spec bv n (Nat.le_refl n) hex
  refine ⟨hc, ?_, ?_⟩
  · have hdiv : bv.toNat / 2 ^ (n - 1 - Arm64.countLeadingZeros bv) % 2 = 1 := by
      have : bv.toNat.testBit (n - 1 - Arm64.countLeadingZeros bv) = true := hset
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using this
    have hpos : 1 ≤ bv.toNat / 2 ^ (n - 1 - Arm64.countLeadingZeros bv) := by
      cases hq : bv.toNat / 2 ^ (n - 1 - Arm64.countLeadingZeros bv)
      · rw [hq] at hdiv; simp at hdiv
      · omega
    have h1 := Nat.mul_le_mul_left (2 ^ (n - 1 - Arm64.countLeadingZeros bv)) hpos
    rw [Nat.mul_one] at h1
    have h2 := Nat.div_add_mod bv.toNat (2 ^ (n - 1 - Arm64.countLeadingZeros bv))
    omega
  · have hdef : Arm64.countLeadingZeros bv = Arm64.countLeadingZeros.loop bv n := rfl
    let m := n - Arm64.countLeadingZeros bv
    have hm : m ≤ n := by dsimp only [m]; omega
    have heq : (bv.setWidth m).setWidth n = bv := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      by_cases him : i < m
      · simp [him, hi]
      · simp only [him, hi, decide_true, decide_false, Bool.false_and, Bool.and_false]
        exact (habove i (by omega) hi).symm
    have htn := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m))
          (Nat.pow_le_pow_right (by decide) hm))] at htn
    rw [← htn]
    exact Nat.mod_lt _ (Nat.two_pow_pos m)

end

end VerifiedLibraries.MuslRust
