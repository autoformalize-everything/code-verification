/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Pure

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# IEEE-754 `binary128` (`long double`) Integer Conversions & Arithmetic Wrappers (MuslRust)

Placement-generic AtomSep machine-code proofs for the `compiler_builtins` `f128` conversion leaves
and thin arithmetic wrappers in `VerifiedLibraries/MuslRust/Generated/MuslRustAtoms.lean`:
- `__floatunsitf` (`floatunsitfAtom` + `cb_floatunsitf_cst16Atom`, `16` insns)
- `__floatsitf` (`floatsitfAtom`, `21` insns)
- `__fixunstfsi` (`fixunstfsiAtom`, `24` insns)
- `__fixtfsi` (`fixtfsiAtom`, `30` insns)
- `__addtf3`, `__subtf3`, `__multf3`, `__divtf3` (`6..13` insns, parametric over core `f128` ops)

-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure IEEE-754 `binary128` Conversion Models -/

public section

/-- Exact conversion from unsigned 32-bit integer `u` to IEEE-754 `binary128`. -/
@[expose] def f128OfUInt32 (u : BitVec 32) : BitVec 128 :=
  if u == 0#32 then 0#128
  else
    let k := Nat.log2 u.toNat
    BitVec.ofNat 128 ((16383 + k) * 2 ^ 112 + (u.toNat - 2 ^ k) * 2 ^ (112 - k))

/-- Exact conversion from signed two's-complement 32-bit integer `x` to IEEE-754 `binary128`. -/
@[expose] def f128OfInt32 (x : BitVec 32) : BitVec 128 :=
  if x == 0#32 then 0#128
  else
    let mag : BitVec 32 := if x.msb then -x else x
    (if x.msb then (1#128 <<< 127) else 0#128) ||| f128OfUInt32 mag

/-- Saturating truncation from IEEE-754 `binary128` to unsigned 32-bit integer (`__fixunstfsi`).
    Returns `0` for negative values, NaN, and `< 1.0`; returns `0xffffffff` for `≥ 2^32` or `+∞`. -/
@[expose] def f128ToUInt32 (x : BitVec 128) : BitVec 32 :=
  if f128Sign x || f128IsNaN x || decide ((f128Exp x).toNat < 16383) then 0#32
  else if decide ((f128Exp x).toNat ≥ 16415) then 0xffffffff#32
  else BitVec.ofNat 32 ((2 ^ 112 + (f128Mant x).toNat) / 2 ^ (112 - ((f128Exp x).toNat - 16383)))

/-- Saturating truncation from IEEE-754 `binary128` to signed 32-bit integer (`__fixtfsi`).
    Returns `0` for NaN and `|x| < 1.0`; saturates to `INT32_MAX` / `INT32_MIN` on overflow. -/
@[expose] def f128ToInt32 (x : BitVec 128) : BitVec 32 :=
  if f128IsNaN x || decide ((f128Exp x).toNat < 16383) then 0#32
  else if decide ((f128Exp x).toNat ≥ 16414) then
    if f128Sign x then 0x80000000#32 else 0x7fffffff#32
  else
    let mag := BitVec.ofNat 32
      ((2 ^ 112 + (f128Mant x).toNat) / 2 ^ (112 - ((f128Exp x).toNat - 16383)))
    if f128Sign x then -mag else mag

/-- IEEE-754 `binary128` negation (flips the sign bit 127). -/
@[expose] def f128Neg (x : BitVec 128) : BitVec 128 :=
  x ^^^ (1#128 <<< 127)

/-! ## 2. ABI Specifications & Interface Bundles -/

/-- `AbiSpec` for `__floatunsitf(uint32_t u) -> long double`. -/
@[expose] def floatunsitfSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb0 rb1 :=
    ⌜rb1.simd.v0 = f128OfUInt32 (BitVec.truncate 32 rb0.x0)⌝

/-- `AbiSpec` for `__floatsitf(int32_t x) -> long double`. -/
@[expose] def floatsitfSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb0 rb1 :=
    ⌜rb1.simd.v0 = f128OfInt32 (BitVec.truncate 32 rb0.x0)⌝

/-- `AbiSpec` for `__fixunstfsi(long double x) -> uint32_t`. -/
@[expose] def fixunstfsiSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb0 rb1 :=
    ⌜rb1.x0 = (f128ToUInt32 rb0.simd.v0).zeroExtend 64⌝

/-- `AbiSpec` for `__fixtfsi(long double x) -> int32_t`. -/
@[expose] def fixtfsiSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb0 rb1 :=
    ⌜rb1.x0 = (f128ToInt32 rb0.simd.v0).zeroExtend 64⌝

/-- Generic `AbiSpec` for a binary `f128` operation `(v0, v1) -> v0` with `stackNeed := stk`. -/
@[expose] def f128BinOpSpec (op : BitVec 128 → BitVec 128 → BitVec 128) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre _ := emp
  post rb0 rb1 :=
    ⌜rb1.simd.v0 = op rb0.simd.v0 rb0.simd.v1⌝

/-- Existential interface bundle for the four `int32`/`uint32` ↔ `f128` conversions. -/
structure F128ConvIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctxPers : SepPersistent Ctx]
  floatunsitf_ok : AbiCallOk onExit (pl.symAddr "__floatunsitf") Ctx floatunsitfSpec
  floatsitf_ok : AbiCallOk onExit (pl.symAddr "__floatsitf") Ctx floatsitfSpec
  fixunstfsi_ok : AbiCallOk onExit (pl.symAddr "__fixunstfsi") Ctx fixunstfsiSpec
  fixtfsi_ok : AbiCallOk onExit (pl.symAddr "__fixtfsi") Ctx fixtfsiSpec

attribute [instance] F128ConvIface.ctxPers

/-- Existential interface bundle for the four `f128` arithmetic wrappers (`__addtf3`, `__subtf3`,
    `__multf3`, `__divtf3`), parameterized by the core `compiler_builtins` operation functions
    and callee stack bounds. -/
structure F128ArithWrappersIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (addFn mulFn divFn : BitVec 128 → BitVec 128 → BitVec 128)
    (addStk mulStk divStk : Nat) where
  Ctx : SepProp
  [ctxPers : SepPersistent Ctx]
  addtf3_ok : AbiCallOk onExit (pl.symAddr "__addtf3") Ctx (f128BinOpSpec addFn (16 + addStk))
  subtf3_ok : AbiCallOk onExit (pl.symAddr "__subtf3") Ctx
    (f128BinOpSpec (fun a b => addFn a (f128Neg b)) (32 + addStk))
  multf3_ok : AbiCallOk onExit (pl.symAddr "__multf3") Ctx (f128BinOpSpec mulFn (16 + mulStk))
  divtf3_ok : AbiCallOk onExit (pl.symAddr "__divtf3") Ctx (f128BinOpSpec divFn (16 + divStk))

attribute [instance] F128ArithWrappersIface.ctxPers

/-- Persistent loaded atoms required by `F128ConvIface`. -/
@[expose] def f128ConvCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded floatunsitfAtom pl ∗
  RODataAtomLoaded cb_floatunsitf_cst16Atom pl ∗
  CodeAtomLoaded floatsitfAtom pl ∗
  CodeAtomLoaded fixunstfsiAtom pl ∗
  CodeAtomLoaded fixtfsiAtom pl

instance instSepPersistentF128ConvCtx (pl : LinkPlacement) :
    SepPersistent (f128ConvCtx pl) := by
  unfold f128ConvCtx; infer_instance

/-- Persistent loaded code atoms required by `F128ArithWrappersIface` (beyond the callee context). -/
@[expose] def f128ArithWrappersCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded addtf3Atom pl ∗
  CodeAtomLoaded subtf3Atom pl ∗
  CodeAtomLoaded multf3Atom pl ∗
  CodeAtomLoaded divtf3Atom pl

instance instSepPersistentF128ArithWrappersCodeCtx (pl : LinkPlacement) :
    SepPersistent (f128ArithWrappersCodeCtx pl) := by
  unfold f128ArithWrappersCodeCtx; infer_instance

end

/-! ## 3. Pure Bit-Arithmetic Bridges -/

private theorem evalAddSub_W64_SUBS_snd (a b : BitVec 64) (c : Bool) :
    (Arm64.evalAddSub RegWidth.W64 AddSubOp.SUBS a b (some c)).snd =
      some (AsmCore.AddWithCarry64 a (~~~b) c).2 := rfl

private theorem condHolds_CS (ps : AsmCore.PState) : ConditionHolds CondCode.CS ps = ps.c := rfl
private theorem condHolds_CC (ps : AsmCore.PState) : ConditionHolds CondCode.CC ps = !ps.c := rfl

private theorem nat_log2_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  have hne : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  have h1 : k ≤ Nat.log2 n := (Nat.le_log2 hne).mpr hlo
  have h2 : ¬(k + 1 ≤ Nat.log2 n) := fun h => by
    have := (Nat.le_log2 hne).mp h; omega
  omega

private theorem clz32_eq_31_sub_log2 {u : BitVec 32} (hne : u ≠ 0#32) :
    Arm64.countLeadingZeros u = 31 - Nat.log2 u.toNat := by
  have ⟨hlt, hlo, hhi⟩ := clz_pow2_bounds hne
  have hlog : Nat.log2 u.toNat = 31 - Arm64.countLeadingZeros u := by
    apply nat_log2_eq_of_bounds
    · simpa using hlo
    · have : 31 - Arm64.countLeadingZeros u + 1 = 32 - Arm64.countLeadingZeros u := by omega
      rw [this]; exact hhi
  omega

private theorem uint32_to_f128_hi_eq (u : BitVec 32) (hne : u ≠ 0#32) :
    let lz : BitVec 64 := BitVec.ofNat 64 (Arm64.countLeadingZeros u)
    let sh : BitVec 64 := BitVec.zeroExtend 64 (BitVec.truncate 32 lz + 17#32)
    let exp : BitVec 64 := BitVec.zeroExtend 64 (16414#32 - BitVec.truncate 32 lz)
    let hi : BitVec 64 :=
      ((u.zeroExtend 64 <<< (sh.toNat % 64)) + (exp <<< 48)) + 0xffff000000000000#64
    (hi ++ 0#64) = f128OfUInt32 u := by
  intro lz sh exp hi
  have hclz := clz32_eq_31_sub_log2 hne
  have ⟨hlt, hlo, hhi⟩ := clz_pow2_bounds hne
  let k := Nat.log2 u.toNat
  have hlt_log : Nat.log2 u.toNat < 32 :=
    (Nat.log2_lt (fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h)))).mpr u.isLt
  have hk_le : k ≤ 31 := by dsimp only [k]; omega
  have hlo' : 2 ^ k ≤ u.toNat := by
    have : 32 - 1 - Arm64.countLeadingZeros u = k := by dsimp only [k]; omega
    rw [← this]; exact hlo
  have hhi' : u.toNat < 2 ^ (k + 1) := by
    have : 32 - Arm64.countLeadingZeros u = k + 1 := by dsimp only [k]; omega
    rw [← this]; exact hhi
  have hsh : sh.toNat = 48 - k := by
    dsimp only [sh, lz, BitVec.zeroExtend]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.truncate_eq_setWidth,
      BitVec.toNat_ofNat]
    omega
  have hsh64 : sh.toNat % 64 = 48 - k := by rw [hsh]; omega
  have hexp : exp.toNat = 16383 + k := by
    dsimp only [exp, lz, BitVec.zeroExtend]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.truncate_eq_setWidth,
      BitVec.toNat_ofNat]
    omega
  have hpow49 : 2 ^ (k + 1) * 2 ^ (48 - k) = 2 ^ 49 := by
    have hs : (k + 1) + (48 - k) = 49 := by omega
    rw [← Nat.pow_add, hs]
  have hpow48 : 2 ^ k * 2 ^ (48 - k) = 2 ^ 48 := by
    have hs : k + (48 - k) = 48 := by omega
    rw [← Nat.pow_add, hs]
  have hmul_lt : u.toNat * 2 ^ (48 - k) < 2 ^ 49 := by
    calc u.toNat * 2 ^ (48 - k) < 2 ^ (k + 1) * 2 ^ (48 - k) :=
          Nat.mul_lt_mul_of_pos_right hhi' (Nat.two_pow_pos _)
      _ = 2 ^ 49 := hpow49
  have hshift_eq : (u.zeroExtend 64 <<< (sh.toNat % 64)).toNat = u.toNat * 2 ^ (48 - k) := by
    rw [hsh64, BitVec.toNat_shiftLeft]
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_setWidth]
    have hu_lt : u.toNat < 2 ^ 32 := u.isLt
    have hu_mod : u.toNat % 2 ^ 64 = u.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hu_mod, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hge48 : 2 ^ 48 ≤ u.toNat * 2 ^ (48 - k) := by
    calc 2 ^ 48 = 2 ^ k * 2 ^ (48 - k) := hpow48.symm
      _ ≤ u.toNat * 2 ^ (48 - k) := Nat.mul_le_mul_right _ hlo'
  have hsub48 : u.toNat * 2 ^ (48 - k) - 2 ^ 48 = (u.toNat - 2 ^ k) * 2 ^ (48 - k) := by
    rw [Nat.sub_mul, hpow48]
  have hhi_val : hi.toNat = (16383 + k) * 2 ^ 48 + (u.toNat - 2 ^ k) * 2 ^ (48 - k) := by
    dsimp only [hi]
    rw [BitVec.toNat_add, BitVec.toNat_add, hshift_eq, BitVec.toNat_shiftLeft, hexp]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1 : (16383 + k) * 2 ^ 48 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : u.toNat * 2 ^ (48 - k) + (16383 + k) * 2 ^ 48 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h2]
    omega
  apply BitVec.eq_of_toNat_eq
  unfold f128OfUInt32
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, toNat_append64, hhi_val,
    BitVec.toNat_ofNat]
  have hpow112 : 2 ^ (48 - k) * 2 ^ 64 = 2 ^ (112 - k) := by
    have hs : (48 - k) + 64 = 112 - k := by omega
    rw [← Nat.pow_add, hs]
  have hpow112' : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by decide
  rw [Nat.add_mul, Nat.mul_assoc, hpow112', Nat.mul_assoc, hpow112, Nat.zero_mod, Nat.add_zero]
  have hlt128 : (16383 + k) * 2 ^ 112 + (u.toNat - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 128 := by
    have h1 : (u.toNat - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 112 := by
      have hpow' : 2 ^ k * 2 ^ (112 - k) = 2 ^ 112 := by
        have hs : k + (112 - k) = 112 := by omega
        rw [← Nat.pow_add, hs]
      have hlt_sub : u.toNat - 2 ^ k < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      calc (u.toNat - 2 ^ k) * 2 ^ (112 - k) < 2 ^ k * 2 ^ (112 - k) :=
            Nat.mul_lt_mul_of_pos_right hlt_sub (Nat.two_pow_pos _)
        _ = 2 ^ 112 := hpow'
    omega
  change _ = _ % 2 ^ 128
  exact (Nat.mod_eq_of_lt hlt128).symm

private theorem f128_fix_core_eq (x : BitVec 128) (hge : 16383 ≤ (f128Exp x).toNat)
    (hlt : (f128Exp x).toNat < 16415) :
    let absHi : BitVec 64 := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let sig32 : BitVec 32 := BitVec.truncate 32 (absHi >>> 17) ||| 0x80000000#32
    let sh32 : BitVec 32 := BitVec.truncate 32 (30#64 - (absHi >>> 48))
    sig32 >>> (sh32.toNat % 32) =
      BitVec.ofNat 32 ((2 ^ 112 + (f128Mant x).toNat) / 2 ^ (112 - ((f128Exp x).toNat - 16383))) := by
  intro absHi sig32 sh32
  let e := (f128Exp x).toNat - 16383
  have he_lt : e < 32 := by omega
  have habs : absHi.toNat = (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 := by
    dsimp only [absHi]
    rw [toNat_and_mask63, toNat_hi64, toNat_f128Exp, toNat_f128Mant]
    have := x.isLt; omega
  have hdiv48 : (absHi >>> 48).toNat = (f128Exp x).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, habs]
    have := (f128Mant x).isLt; omega
  have hsh : sh32.toNat % 32 = 31 - e := by
    dsimp only [sh32]
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, hdiv48]
    simp only [BitVec.toNat_ofNat]
    omega
  have hsig : sig32.toNat = 2 ^ 31 + (f128Mant x).toNat / 2 ^ 81 := by
    dsimp only [sig32]
    have hbit31 : (BitVec.truncate 32 (absHi >>> 17)).toNat % 2 ^ 31 =
        (f128Mant x).toNat / 2 ^ 81 := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow, habs]
      have hm := (f128Mant x).isLt
      have : ((f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64) / 2 ^ 17 =
          (f128Exp x).toNat * 2 ^ 31 + (f128Mant x).toNat / 2 ^ 81 := by omega
      rw [this]; omega
    have hdisj : ((BitVec.truncate 32 (absHi >>> 17) &&& 0x7fffffff#32) &&& 0x80000000#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h31 : i = 31
      · subst h31
        rw [show (0x7fffffff#32 : BitVec 32).getLsbD 31 = false by decide]
        simp
      · have h0 : (0x80000000#32 : BitVec 32).getLsbD i = false := by
          rw [show (0x80000000#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31) by decide,
              BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
          simp [show 31 ≠ i by omega]
        simp [h0]
    have hor_eq : BitVec.truncate 32 (absHi >>> 17) ||| 0x80000000#32 =
        (BitVec.truncate 32 (absHi >>> 17) &&& 0x7fffffff#32) ||| 0x80000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
      by_cases hi31 : i = 31
      · subst hi31
        rw [show (0x80000000#32 : BitVec 32).getLsbD 31 = true by decide]
        simp
      · have h1 : (0x7fffffff#32 : BitVec 32).getLsbD i = true := by
          rw [show (0x7fffffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31 - 1) by decide,
              BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
          have hlt31 : i < 31 := by omega
          simp [hi, hlt31]
        simp [h1]
    rw [hor_eq, toNat_or_eq_add_of_and_zero _ _ hdisj,
        show (0x7fffffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31 - 1) by decide,
        toNat_and_two_pow_sub_one _ 31 (by decide), hbit31]
    simp only [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsig, BitVec.toNat_ofNat]
  have h2 : 2 ^ (112 - e) = 2 ^ 81 * 2 ^ (31 - e) := by
    have hs : 81 + (31 - e) = 112 - e := by omega
    rw [← Nat.pow_add, hs]
  rw [h2, ← Nat.div_div_eq_div_mul]
  have h3 : (2 ^ 112 + (f128Mant x).toNat) / 2 ^ 81 = 2 ^ 31 + (f128Mant x).toNat / 2 ^ 81 := by omega
  rw [h3]
  have hlt32 : (2 ^ 31 + (f128Mant x).toNat / 2 ^ 81) / 2 ^ (31 - e) < 2 ^ 32 := by
    have hm := (f128Mant x).isLt
    have hnum : 2 ^ 31 + (f128Mant x).toNat / 2 ^ 81 < 2 ^ 32 := by omega
    calc (2 ^ 31 + (f128Mant x).toNat / 2 ^ 81) / 2 ^ (31 - e)
        ≤ 2 ^ 31 + (f128Mant x).toNat / 2 ^ 81 := Nat.div_le_self _ _
      _ < 2 ^ 32 := hnum
  rw [Nat.mod_eq_of_lt hlt32]

private theorem bf_sbfm_ne_ubfm : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl
private theorem bf_sbfm_eq_sbfm : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl
private theorem not_maxexp64 : (~~~9223090561878065152#64 : BitVec 64) = 9223653511831486463#64 := by
  decide

private theorem f128_fixu_sbcs_iff (x : BitVec 128) :
    (AsmCore.AddWithCarry64 (x.extractLsb' 64 64) 9223653511831486463#64
      (decide (1#64 ≤ x.extractLsb' 0 64))).2.c = (f128Sign x || f128IsNaN x) := by
  rw [← not_maxexp64, addWithCarry64_sub_c, toNat_hi64]
  have hle : decide (1#64 ≤ x.extractLsb' 0 64) = decide (1 ≤ x.toNat % 2 ^ 64) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, toNat_lo64]
  rw [hle]
  unfold f128Sign f128IsNaN
  have he := toNat_f128Exp x; have hm := toNat_f128Mant x; have hx := x.isLt
  have heq : (f128Exp x == 0x7fff#15) = decide ((f128Exp x).toNat = 0x7fff) := by
    apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq]
  have hmq : (f128Mant x != 0#112) = decide ((f128Mant x).toNat ≠ 0) := by
    apply Bool.eq_iff_iff.mpr; simp [bne, BitVec.toNat_eq]
  rw [heq, hmq, he, hm]
  simp only [BitVec.toNat_ofNat]
  by_cases h0 : 1 ≤ x.toNat % 2 ^ 64 <;> by_cases hs : x.toNat ≥ 2 ^ 127 <;>
    by_cases h1 : (x.toNat / 2 ^ 112) % 2 ^ 15 = 0x7fff <;>
    by_cases h2 : x.toNat % 2 ^ 112 = 0 <;> simp_all <;> try omega

private theorem f128_fixs_sbcs_iff (x : BitVec 128) :
    (AsmCore.AddWithCarry64 (x.extractLsb' 64 64 &&& 9223372036854775807#64) 9223653511831486463#64
      (decide (1#64 ≤ x.extractLsb' 0 64))).2.c = f128IsNaN x := by
  rw [← not_maxexp64, addWithCarry64_sub_c,
      show (9223372036854775807#64 : BitVec 64) = 0x7fffffffffffffff#64 by decide,
      toNat_and_mask63, toNat_hi64]
  have hle : decide (1#64 ≤ x.extractLsb' 0 64) = decide (1 ≤ x.toNat % 2 ^ 64) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, toNat_lo64]
  rw [hle]
  unfold f128IsNaN
  have he := toNat_f128Exp x; have hm := toNat_f128Mant x; have hx := x.isLt
  have heq : (f128Exp x == 0x7fff#15) = decide ((f128Exp x).toNat = 0x7fff) := by
    apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq]
  have hmq : (f128Mant x != 0#112) = decide ((f128Mant x).toNat ≠ 0) := by
    apply Bool.eq_iff_iff.mpr; simp [bne, BitVec.toNat_eq]
  rw [heq, hmq, he, hm]
  simp only [BitVec.toNat_ofNat]
  by_cases h0 : 1 ≤ x.toNat % 2 ^ 64 <;> by_cases h1 : (x.toNat / 2 ^ 112) % 2 ^ 15 = 0x7fff <;>
    by_cases h2 : x.toNat % 2 ^ 112 = 0 <;> simp_all <;> try omega

private theorem word128OfBytesLE_flipSignByte (v : BitVec 128) :
    word128OfBytesLE
      (writeSlice (leBytes128 v) 15
        [BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 ((readSlice (leBytes128 v) 15 1).getD 0 0#8) ^^^
                549755814016#64)))])
      0 = f128Neg v := by
  have hlen : (leBytes128 v).length = 16 := by simp [leBytes128, leBytes64]
  have hbyte :
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 ((readSlice (leBytes128 v) 15 1).getD 0 0#8) ^^^
              549755814016#64))) =
      ((leBytes128 v).getD 15 0#8) ^^^ 0x80#8 := by
    have hr : (readSlice (leBytes128 v) 15 1).getD 0 0#8 = (leBytes128 v).getD 15 0#8 := by
      simp [readSlice, List.getD_eq_getElem?_getD, hlen]
    rw [hr]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_xor, hi, decide_true, Bool.true_and,
      show i < 32 by omega, show i < 64 by omega]
    have hconst : (549755814016#64 : BitVec 64).getLsbD i = (0x80#8 : BitVec 8).getLsbD i := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hconst]
  rw [hbyte]
  have hws : writeSlice (leBytes128 v) 15 [((leBytes128 v).getD 15 0#8) ^^^ 0x80#8] =
      (leBytes128 v).take 15 ++ [((leBytes128 v).getD 15 0#8) ^^^ 0x80#8] := by
    simp [writeSlice, hlen]
  rw [hws]
  have hbytes_eq : (leBytes128 v).take 15 ++ [((leBytes128 v).getD 15 0#8) ^^^ 0x80#8] =
      leBytes128 (f128Neg v) := by
    have h15 : (leBytes128 v).getD 15 0#8 = BitVec.extractLsb' 56 8 (BitVec.extractLsb' 64 64 v) := rfl
    rw [h15]
    unfold f128Neg
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.take_succ_cons,
      List.take_zero, List.cons.injEq, and_true]
    repeat' constructor
    all_goals
      (apply BitVec.eq_of_getLsbD_eq; intro k hk
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
         hk, decide_true, Bool.true_and]
       have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
       rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp [])
  rw [hbytes_eq, word128OfBytesLE_leBytes128]

private theorem append_or_sign64 (hi : BitVec 64) (s : Bool) :
    ((hi ||| if s then 1#64 <<< 63 else 0#64) ++ 0#64) =
    ((if s then 1#128 <<< 127 else 0#128) ||| (hi ++ 0#64)) := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero, BitVec.zero_or]
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
    by_cases h64 : i < 64
    · simp [h64, show i < 127 by omega]
    · simp only [h64, ↓reduceIte]
      by_cases htop : i = 127
      · subst htop
        rw [show (1#64 : BitVec 64).getLsbD 0 = true by decide,
            show (1#128 : BitVec 128).getLsbD 0 = true by decide]
        simp
      · simp [show i - 64 < 63 by omega, show i < 127 by omega]

private theorem setWidth64_or_ushiftRight (a : BitVec 32) (sh : Nat) :
    (BitVec.setWidth 64 a ||| 2147483648#64) >>> sh =
      BitVec.setWidth 64 ((a ||| 2147483648#32) >>> sh) := by
  have hor : BitVec.setWidth 64 a ||| 2147483648#64 = BitVec.setWidth 64 (a ||| 2147483648#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · have : (2147483648#64 : BitVec 64).getLsbD i = (2147483648#32 : BitVec 32).getLsbD i := by
        rw [show (2147483648#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 31) by decide,
            show (2147483648#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31) by decide,
            BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
        simp [hi, h32]
      rw [this]
    · have h1 : (2147483648#64 : BitVec 64).getLsbD i = false := by
        rw [show (2147483648#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 31) by decide,
            BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
        simp [show 31 ≠ i by omega]
      have h2 : (2147483648#32 : BitVec 32).getLsbD i = false := by
        simp [BitVec.getLsbD_ofNat, show ¬(i < 32) by omega]
      rw [h1, h2]
  rw [hor]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have hlt := (a ||| 2147483648#32).isLt
  have h1 : (a ||| 2147483648#32).toNat % 2 ^ 64 = (a ||| 2147483648#32).toNat :=
    Nat.mod_eq_of_lt (by omega)
  have h2 : (a ||| 2147483648#32).toNat / 2 ^ sh < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [h1, Nat.mod_eq_of_lt h2]

/-! ## 4. Machine-Code Proofs -/

private theorem cb_cst16_bytes :
    cb_floatunsitf_cst16Atom.bytes = List.replicate 16 0#8 := by decide

private theorem floatunsitf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr floatunsitfAtom.id)
      (CodeAtomLoaded floatunsitfAtom pl ∗ RODataAtomLoaded cb_floatunsitf_cst16Atom pl)
      floatunsitfSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [floatunsitfSpec]
  sym_branch
  · -- w0 == 0: load +0.0L from cb_floatunsitf_cst16Atom
    have hro : RODataAtomLoaded cb_floatunsitf_cst16Atom pl ⊢
        ptsTo (pl.atomAddr cb_floatunsitf_cst16Atom.id) .discarded (List.replicate 16 0#8) := by
      rw [← cb_cst16_bytes]
      exact roDataAtomLoaded_noRelocs rfl rfl
    refine Reaches.mono_pre
      (entails_add_from_pers (C := RODataAtomLoaded cb_floatunsitf_cst16Atom pl) (by sep_perm) hro) ?_
    sym_steps
    sym_ret
    have hu0 : BitVec.truncate 32 rb0.x0 = 0#32 := beq_iff_eq.mp hbr
    unfold f128OfUInt32
    simp only [hu0, beq_self_eq_true, ↓reduceIte]
    decide
  · -- w0 != 0
    sym_stack_alloc 16
    sym_steps
    sym_stack_free
    sym_ret
    have hne : BitVec.truncate 32 rb0.x0 ≠ 0#32 := beq_eq_false_iff_ne.mp hbr
    have h := uint32_to_f128_hi_eq (BitVec.truncate 32 rb0.x0) hne
    have hclz_lt : Arm64.countLeadingZeros (BitVec.truncate 32 rb0.x0) < 32 :=
      (clz_pow2_bounds hne).1
    have hsh_eq :
        (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.truncate 32 rb0.x0))) + 17#32)).toNat % 64 =
        (Arm64.countLeadingZeros (BitVec.truncate 32 rb0.x0) + 17) % 64 := by
      dsimp only [BitVec.zeroExtend]
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega
    have hof32 :
        BitVec.truncate 32 (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.truncate 32 rb0.x0))) =
        BitVec.ofNat 32 (Arm64.countLeadingZeros (BitVec.truncate 32 rb0.x0)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    dsimp only [BitVec.zeroExtend] at h
    rw [hsh_eq, hof32] at h
    simpa only [BitVec.truncate_eq_setWidth] using h

private theorem floatsitf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr floatsitfAtom.id) (CodeAtomLoaded floatsitfAtom pl)
      floatsitfSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [floatsitfSpec]
  sym_branch
  · -- w0 == 0
    sym_stack_alloc 16
    sym_steps
    sym_stack_free
    sym_ret
    have hx0 : BitVec.setWidth 32 rb0.x0 = 0#32 := by
      simpa only [BitVec.truncate_eq_setWidth] using beq_iff_eq.mp hbr
    simp only [bf_ubfm_eq_ubfm, ↓reduceIte, hx0]
    decide
  · -- w0 != 0
    sym_stack_alloc 16
    sym_steps
    sym_stack_free
    sym_ret
    simp only [bf_ubfm_eq_ubfm, ↓reduceIte]
    have hne : BitVec.setWidth 32 rb0.x0 ≠ 0#32 := by
      simpa only [BitVec.truncate_eq_setWidth] using beq_eq_false_iff_ne.mp hbr
    let x : BitVec 32 := BitVec.setWidth 32 rb0.x0
    have hmag_eq :
        BitVec.setWidth 32 (if x.msb = false then BitVec.setWidth 64 x else -BitVec.setWidth 64 x) =
        (if x.msb then -x else x) := by
      cases hm : x.msb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq; simp []
      · simp only [Bool.true_eq_false, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_neg]
        have := x.isLt
        have hxpos : x.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
        omega
    change _ = f128OfInt32 x
    rw [show BitVec.setWidth 32 rb0.x0 = x from rfl, hmag_eq]
    let mag : BitVec 32 := if x.msb then -x else x
    have hmag_ne : mag ≠ 0#32 := by
      dsimp only [mag]; cases x.msb
      · exact hne
      · intro h; exact hne (by simpa using congrArg (-·) h)
    have hcore := uint32_to_f128_hi_eq mag hmag_ne
    have hclz_lt : Arm64.countLeadingZeros mag < 32 :=
      (clz_pow2_bounds hmag_ne).1
    have hsh_eq :
        (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.ofNat 64 (Arm64.countLeadingZeros mag)) + 17#32)).toNat % 64 =
        (Arm64.countLeadingZeros mag + 17) % 64 := by
      dsimp only [BitVec.zeroExtend]
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega
    have hof32 :
        BitVec.truncate 32 (BitVec.ofNat 64 (Arm64.countLeadingZeros mag)) =
        BitVec.ofNat 32 (Arm64.countLeadingZeros mag) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    dsimp only [BitVec.zeroExtend] at hcore
    rw [hsh_eq, hof32] at hcore
    have hsgn64 :
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x >>> 31)))) <<< 63 =
        if x.msb then (1#64 <<< 63) else 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hxlt := x.isLt
      by_cases h : 2 ^ 31 ≤ x.toNat
      · simp [h]; omega
      · simp [h]; omega
    rw [hsgn64]
    have hx_ne : (x == 0#32) = false := beq_eq_false_iff_ne.mpr hne
    unfold f128OfInt32
    simp only [hx_ne, Bool.false_eq_true, ↓reduceIte]
    rw [← hcore]
    exact append_or_sign64 _ x.msb

private theorem fixunstfsi_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr fixunstfsiAtom.id) (CodeAtomLoaded fixunstfsiAtom pl)
      fixunstfsiSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fixunstfsiSpec]
  sym_stack_alloc 16
  sym_steps
  sym_branch
  · -- hi ≥u 0x3fff000000000000
    have hge1 : 4611404543450677248 ≤ (rb0.simd.v0.extractLsb' 64 64).toNat := by
      have := of_decide_eq_true hbr
      rwa [BitVec.le_def] at this
    clear hbr
    sym_steps
    sym_branch
    · -- hi ≥u 0x401f000000000000
      have hge2 : 4620411742705418240 ≤ (rb0.simd.v0.extractLsb' 64 64).toNat := by
        have := of_decide_eq_true hbr
        rwa [BitVec.le_def] at this
      clear hbr
      sym_steps
      simp only [evalAddSub_W64_SUBS_snd, AtomSep.subPState_c, not_maxexp64]
      sym_stack_free
      sym_ret
      rw [condHolds_CS, f128_fixu_sbcs_iff]
      unfold f128ToUInt32
      have hexp := toNat_f128Exp rb0.simd.v0
      have hhi := toNat_hi64 rb0.simd.v0
      have hx := rb0.simd.v0.isLt
      cases hs : f128Sign rb0.simd.v0
      · cases hn : f128IsNaN rb0.simd.v0
        · simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true]
          have hsign_lt : rb0.simd.v0.toNat < 2 ^ 127 := by
            unfold f128Sign at hs
            have : ¬(rb0.simd.v0.toNat ≥ 2 ^ 127) := by simpa using hs
            omega
          have hge_e : 16415 ≤ (f128Exp rb0.simd.v0).toNat := by omega
          simp only [show ¬((f128Exp rb0.simd.v0).toNat < 16383) by omega, decide_false,
            hge_e, decide_true, ↓reduceIte, Bool.false_eq_true]
          decide
        · simp only [Bool.or_true, ↓reduceIte, Bool.true_or]; decide
      · simp only [Bool.true_or, ↓reduceIte]; decide
    · -- 1.0 ≤ x < 2^32
      have hlt2 : (rb0.simd.v0.extractLsb' 64 64).toNat < 4620411742705418240 := by
        have := of_decide_eq_false hbr
        rw [BitVec.le_def, BitVec.toNat_ofNat] at this; omega
      clear hbr
      sym_steps
      sym_stack_free
      sym_ret
      have hhi := toNat_hi64 rb0.simd.v0
      have hexp := toNat_f128Exp rb0.simd.v0
      have hx := rb0.simd.v0.isLt
      have hs : f128Sign rb0.simd.v0 = false := by
        unfold f128Sign; simp [show ¬(rb0.simd.v0.toNat ≥ 2 ^ 127) by omega]
      have hn : f128IsNaN rb0.simd.v0 = false := by
        unfold f128IsNaN
        have : f128Exp rb0.simd.v0 ≠ 0x7fff#15 := fun h => by
          have := congrArg BitVec.toNat h; simp at this; omega
        simp [beq_eq_false_iff_ne.mpr this]
      have he_ge : 16383 ≤ (f128Exp rb0.simd.v0).toNat := by omega
      have he_lt : (f128Exp rb0.simd.v0).toNat < 16415 := by omega
      have hcore := f128_fix_core_eq rb0.simd.v0 he_ge he_lt
      have habs_eq : (rb0.simd.v0.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) =
          rb0.simd.v0.extractLsb' 64 64 := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_and_mask63]; omega
      rw [habs_eq] at hcore
      unfold f128ToUInt32
      simp only [hs, hn, Bool.false_or, show ¬((f128Exp rb0.simd.v0).toNat < 16383) by omega,
        show ¬((f128Exp rb0.simd.v0).toNat ≥ 16415) by omega, decide_false, Bool.false_eq_true,
        ↓reduceIte, bf_ubfm_eq_ubfm]
      rw [setWidth64_or_ushiftRight]
      congr 1
      have hsh_eq :
          (18446744073709551616 - (rb0.simd.v0.toNat >>> 64 % 18446744073709551616) >>> 48 + 30) % 32 =
          (BitVec.truncate 32 (30#64 - (rb0.simd.v0.extractLsb' 64 64 >>> 48))).toNat % 32 := by
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
          BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, hhi, Nat.shiftRight_eq_div_pow]
        omega
      rw [hsh_eq]
      simpa only [BitVec.truncate_eq_setWidth] using hcore
  · -- hi <u 0x3fff000000000000
    have hlt1 : (rb0.simd.v0.extractLsb' 64 64).toNat < 4611404543450677248 := by
      have := of_decide_eq_false hbr
      rw [BitVec.le_def, BitVec.toNat_ofNat] at this; omega
    clear hbr
    sym_steps
    sym_stack_free
    sym_ret
    have hhi := toNat_hi64 rb0.simd.v0
    have hexp := toNat_f128Exp rb0.simd.v0
    have hx := rb0.simd.v0.isLt
    unfold f128ToUInt32
    simp only [show (f128Exp rb0.simd.v0).toNat < 16383 by omega, decide_true, Bool.or_true,
      ↓reduceIte]
    decide

private theorem fixtfsi_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr fixtfsiAtom.id) (CodeAtomLoaded fixtfsiAtom pl)
      fixtfsiSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fixtfsiSpec]
  sym_stack_alloc 16
  sym_steps
  sym_branch
  · -- |hi| ≥u 0x3fff000000000000
    have hge1 : 4611404543450677248 ≤
        (rb0.simd.v0.extractLsb' 64 64 &&& 9223372036854775807#64).toNat := by
      have := of_decide_eq_true hbr
      rwa [BitVec.le_def] at this
    clear hbr
    sym_steps
    sym_branch
    · -- |hi| ≥u 0x401e000000000000
      have hge2 : 4620130267728707584 ≤
          (rb0.simd.v0.extractLsb' 64 64 &&& 9223372036854775807#64).toNat := by
        have := of_decide_eq_true hbr
        rwa [BitVec.le_def] at this
      clear hbr
      sym_steps
      simp only [evalAddSub_W64_SUBS_snd, AtomSep.subPState_c, not_maxexp64]
      sym_branch
      · -- NaN
        rw [condHolds_CS, f128_fixs_sbcs_iff] at hbr
        have hnan : f128IsNaN rb0.simd.v0 = true := hbr
        clear hbr
        sym_steps
        sym_stack_free
        sym_ret
        unfold f128ToInt32
        simp only [hnan, Bool.true_or, ↓reduceIte]
        decide
      · -- ±overflow
        rw [condHolds_CS, f128_fixs_sbcs_iff] at hbr
        have hnan : f128IsNaN rb0.simd.v0 = false := hbr
        clear hbr
        sym_steps
        sym_stack_free
        sym_ret
        simp only [bf_sbfm_ne_ubfm, bf_sbfm_eq_sbfm, Bool.false_eq_true, ↓reduceIte]
        have hhi := toNat_hi64 rb0.simd.v0
        have hexp := toNat_f128Exp rb0.simd.v0
        have hm63 := toNat_and_mask63 (rb0.simd.v0.extractLsb' 64 64)
        have hx := rb0.simd.v0.isLt
        have hge_e : 16414 ≤ (f128Exp rb0.simd.v0).toNat := by
          rw [show (9223372036854775807#64 : BitVec 64) = 0x7fffffffffffffff#64 by decide, hm63, hhi] at hge2
          omega
        unfold f128ToInt32
        simp only [hnan, Bool.false_or, show ¬((f128Exp rb0.simd.v0).toNat < 16383) by omega,
          hge_e, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
        have hass : (rb0.simd.v0.extractLsb' 64 64).sshiftRight 63 =
            if f128Sign rb0.simd.v0 then 0xffffffffffffffff#64 else 0#64 := by
          unfold f128Sign
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_sshiftRight]
          have hmsb : (rb0.simd.v0.extractLsb' 64 64).msb = decide (rb0.simd.v0.toNat ≥ 2 ^ 127) := by
            rw [BitVec.msb_eq_decide, hhi]; apply Bool.eq_iff_iff.mpr; simp; omega
          have hall : (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true := by
            rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) by decide,
                BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
            simp [hi]
          by_cases h0 : i = 0
          · subst h0
            have h63 : (rb0.simd.v0.extractLsb' 64 64).getLsbD 63 = decide (rb0.simd.v0.toNat ≥ 2 ^ 127) := by
              rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, hhi,
                  Nat.testBit_eq_decide_div_mod_eq]; simp; omega
            cases hs : decide (rb0.simd.v0.toNat ≥ 2 ^ 127)
            · simp only [Nat.add_zero, ↓reduceIte, h63, hs, Bool.false_eq_true]
              rfl
            · simp only [Nat.add_zero, ↓reduceIte, h63, hs, hall]
              rfl
          · have hge64 : ¬(63 + i < 64) := by omega
            have hlt64 : ¬(64 ≤ i) := by omega
            cases hs : decide (rb0.simd.v0.toNat ≥ 2 ^ 127)
            · simp [hge64, hlt64, hmsb, hs]
            · simp [hge64, hlt64, hmsb, hs, hall]
        rw [hass]
        cases f128Sign rb0.simd.v0 <;> decide
    · -- 1.0 ≤ |x| < 2^31
      have hlt2 : (rb0.simd.v0.extractLsb' 64 64 &&& 9223372036854775807#64).toNat <
          4620130267728707584 := by
        have := of_decide_eq_false hbr
        rw [BitVec.le_def, BitVec.toNat_ofNat] at this; omega
      clear hbr
      sym_steps
      sym_stack_free
      sym_ret
      have hhi := toNat_hi64 rb0.simd.v0
      have hexp := toNat_f128Exp rb0.simd.v0
      have hm63 := toNat_and_mask63 (rb0.simd.v0.extractLsb' 64 64)
      have hx := rb0.simd.v0.isLt
      rw [show (9223372036854775807#64 : BitVec 64) = 0x7fffffffffffffff#64 by decide, hm63, hhi] at hge1 hlt2
      have he_ge : 16383 ≤ (f128Exp rb0.simd.v0).toNat := by omega
      have he_lt : (f128Exp rb0.simd.v0).toNat < 16414 := by omega
      have hnan : f128IsNaN rb0.simd.v0 = false := by
        unfold f128IsNaN
        have : f128Exp rb0.simd.v0 ≠ 0x7fff#15 := fun h => by
          have := congrArg BitVec.toNat h; simp at this; omega
        simp [beq_eq_false_iff_ne.mpr this]
      have hcore := f128_fix_core_eq rb0.simd.v0 he_ge (by omega)
      have hmsb : rb0.simd.v0.getMsbD 0 = f128Sign rb0.simd.v0 := by
        unfold f128Sign
        rw [BitVec.getMsbD_eq_getLsbD, show 128 - 1 - 0 = 127 by decide,
            BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq]
        apply Bool.eq_iff_iff.mpr; simp; omega
      unfold f128ToInt32
      simp only [hnan, Bool.false_or, show ¬((f128Exp rb0.simd.v0).toNat < 16383) by omega,
        show ¬((f128Exp rb0.simd.v0).toNat ≥ 16414) by omega, decide_false, Bool.false_eq_true,
        ↓reduceIte, ← hcore, ← hmsb, bf_ubfm_eq_ubfm]
      have hsh_eq :
          (18446744073709551616 -
            (rb0.simd.v0.toNat >>> 64 % 18446744073709551616 &&& 9223372036854775807) >>> 48 + 30) % 32 =
          (BitVec.truncate 32 (30#64 - ((rb0.simd.v0.extractLsb' 64 64 &&& 9223372036854775807#64) >>> 48))).toNat % 32 := by
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
          BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
          toNat_and_mask63, hhi, Nat.shiftRight_eq_div_pow]
        have hmod : rb0.simd.v0.toNat / 2 ^ 64 % 18446744073709551616 = rb0.simd.v0.toNat / 2 ^ 64 :=
          Nat.mod_eq_of_lt (by omega)
        have hmask : 9223372036854775807 = 2 ^ 63 - 1 := by decide
        rw [hmod, hmask, Nat.and_two_pow_sub_one_eq_mod]
        omega
      rw [setWidth64_or_ushiftRight, hsh_eq]
      let m32 : BitVec 32 :=
        (BitVec.setWidth 32 ((rb0.simd.v0.extractLsb' 64 64 &&& 9223372036854775807#64) >>> 17) |||
          2147483648#32) >>>
        ((BitVec.truncate 32 (30#64 - (rb0.simd.v0.extractLsb' 64 64 &&& 9223372036854775807#64) >>> 48)).toNat % 32)
      have hm_lt : m32.toNat < 2 ^ 32 := m32.isLt
      cases hm : rb0.simd.v0.getMsbD 0
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate_eq_setWidth]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth]
        change m32.toNat % 2 ^ 64 % 2 ^ 32 = m32.toNat
        omega
      · simp only [Bool.true_eq_false, ↓reduceIte, BitVec.truncate_eq_setWidth]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_neg]
        change (2 ^ 64 - m32.toNat % 2 ^ 64) % 2 ^ 64 % 2 ^ 32 = (2 ^ 32 - m32.toNat) % 2 ^ 32
        by_cases h0 : m32.toNat = 0
        · rw [h0]
        · omega
  · -- |hi| <u 0x3fff000000000000
    have hlt1 : (rb0.simd.v0.extractLsb' 64 64 &&& 9223372036854775807#64).toNat <
        4611404543450677248 := by
      have := of_decide_eq_false hbr
      rw [BitVec.le_def, BitVec.toNat_ofNat] at this; omega
    clear hbr
    sym_steps
    sym_stack_free
    sym_ret
    have hhi := toNat_hi64 rb0.simd.v0
    have hexp := toNat_f128Exp rb0.simd.v0
    have hm63 := toNat_and_mask63 (rb0.simd.v0.extractLsb' 64 64)
    have hx := rb0.simd.v0.isLt
    rw [show (9223372036854775807#64 : BitVec 64) = 0x7fffffffffffffff#64 by decide, hm63, hhi] at hlt1
    unfold f128ToInt32
    simp only [show (f128Exp rb0.simd.v0).toNat < 16383 by omega, decide_true, Bool.or_true,
      ↓reduceIte]
    decide

private theorem addtf3_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (addFn : BitVec 128 → BitVec 128 → BitVec 128) (addStk : Nat)
    (hven : pl.veneerAt addtf3Atom.id 8 = none)
    (hAdd : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3add3addC4f128EB6_")
      ctx (f128BinOpSpec addFn addStk)) :
    AbiCallOk onExit (pl.atomAddr addtf3Atom.id)
      (CodeAtomLoaded addtf3Atom pl ∗ ctx)
      (f128BinOpSpec addFn (16 + addStk)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [f128BinOpSpec]
  sym_stack_alloc 16
  sym_steps
  sym_call hAdd
  sym_steps
  sym_stack_free
  sym_ret

private theorem subtf3_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (addFn : BitVec 128 → BitVec 128 → BitVec 128) (addStk : Nat)
    (hven : pl.veneerAt subtf3Atom.id 32 = none)
    (hAdd : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3add3addC4f128EB6_")
      ctx (f128BinOpSpec addFn addStk)) :
    AbiCallOk onExit (pl.atomAddr subtf3Atom.id)
      (CodeAtomLoaded subtf3Atom pl ∗ ctx)
      (f128BinOpSpec (fun a b => addFn a (f128Neg b)) (32 + addStk)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [f128BinOpSpec]
  sym_stack_alloc 32
  sym_steps
  sym_call hAdd
  sym_steps
  sym_stack_free
  sym_ret
  rw [word128OfBytesLE_flipSignByte] at hpure
  exact hpure

private theorem multf3_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat)
    (hven : pl.veneerAt multf3Atom.id 8 = none)
    (hMul : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3mul3mulC4f128EB6_")
      ctx (f128BinOpSpec mulFn mulStk)) :
    AbiCallOk onExit (pl.atomAddr multf3Atom.id)
      (CodeAtomLoaded multf3Atom pl ∗ ctx)
      (f128BinOpSpec mulFn (16 + mulStk)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [f128BinOpSpec]
  sym_stack_alloc 16
  sym_steps
  sym_call hMul
  sym_steps
  sym_stack_free
  sym_ret

private theorem divtf3_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (divFn : BitVec 128 → BitVec 128 → BitVec 128) (divStk : Nat)
    (hven : pl.veneerAt divtf3Atom.id 8 = none)
    (hDiv : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3div3divC4f128EB6_")
      ctx (f128BinOpSpec divFn divStk)) :
    AbiCallOk onExit (pl.atomAddr divtf3Atom.id)
      (CodeAtomLoaded divtf3Atom pl ∗ ctx)
      (f128BinOpSpec divFn (16 + divStk)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [f128BinOpSpec]
  sym_stack_alloc 16
  sym_steps
  sym_call hDiv
  sym_steps
  sym_stack_free
  sym_ret

public section

@[fn_spec "__floatunsitf"]
theorem floatunsitf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__floatunsitf" = pl.atomAddr floatunsitfAtom.id) :
    AbiCallOk onExit (pl.symAddr "__floatunsitf")
      (CodeAtomLoaded floatunsitfAtom pl ∗ RODataAtomLoaded cb_floatunsitf_cst16Atom pl)
      floatunsitfSpec := by
  rw [hsym]; exact floatunsitf_atom_ok onExit pl

@[fn_spec "__floatsitf"]
theorem floatsitf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__floatsitf" = pl.atomAddr floatsitfAtom.id) :
    AbiCallOk onExit (pl.symAddr "__floatsitf")
      (CodeAtomLoaded floatsitfAtom pl) floatsitfSpec := by
  rw [hsym]; exact floatsitf_atom_ok onExit pl

@[fn_spec "__fixunstfsi"]
theorem fixunstfsi_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__fixunstfsi" = pl.atomAddr fixunstfsiAtom.id) :
    AbiCallOk onExit (pl.symAddr "__fixunstfsi")
      (CodeAtomLoaded fixunstfsiAtom pl) fixunstfsiSpec := by
  rw [hsym]; exact fixunstfsi_atom_ok onExit pl

@[fn_spec "__fixtfsi"]
theorem fixtfsi_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__fixtfsi" = pl.atomAddr fixtfsiAtom.id) :
    AbiCallOk onExit (pl.symAddr "__fixtfsi")
      (CodeAtomLoaded fixtfsiAtom pl) fixtfsiSpec := by
  rw [hsym]; exact fixtfsi_atom_ok onExit pl

@[fn_spec "__addtf3"]
theorem addtf3_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (coreCtx : SepProp) [SepPersistent coreCtx]
    (addFn : BitVec 128 → BitVec 128 → BitVec 128) (addStk : Nat)
    (hsym : pl.symAddr "__addtf3" = pl.atomAddr addtf3Atom.id)
    (hven : pl.veneerAt addtf3Atom.id 8 = none)
    (hAdd : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3add3addC4f128EB6_")
      coreCtx (f128BinOpSpec addFn addStk)) :
    AbiCallOk onExit (pl.symAddr "__addtf3")
      (CodeAtomLoaded addtf3Atom pl ∗ coreCtx)
      (f128BinOpSpec addFn (16 + addStk)) := by
  rw [hsym]; exact addtf3_atom_ok onExit pl coreCtx addFn addStk hven hAdd

@[fn_spec "__subtf3"]
theorem subtf3_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (coreCtx : SepProp) [SepPersistent coreCtx]
    (addFn : BitVec 128 → BitVec 128 → BitVec 128) (addStk : Nat)
    (hsym : pl.symAddr "__subtf3" = pl.atomAddr subtf3Atom.id)
    (hven : pl.veneerAt subtf3Atom.id 32 = none)
    (hAdd : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3add3addC4f128EB6_")
      coreCtx (f128BinOpSpec addFn addStk)) :
    AbiCallOk onExit (pl.symAddr "__subtf3")
      (CodeAtomLoaded subtf3Atom pl ∗ coreCtx)
      (f128BinOpSpec (fun a b => addFn a (f128Neg b)) (32 + addStk)) := by
  rw [hsym]; exact subtf3_atom_ok onExit pl coreCtx addFn addStk hven hAdd

@[fn_spec "__multf3"]
theorem multf3_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (coreCtx : SepProp) [SepPersistent coreCtx]
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128) (mulStk : Nat)
    (hsym : pl.symAddr "__multf3" = pl.atomAddr multf3Atom.id)
    (hven : pl.veneerAt multf3Atom.id 8 = none)
    (hMul : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3mul3mulC4f128EB6_")
      coreCtx (f128BinOpSpec mulFn mulStk)) :
    AbiCallOk onExit (pl.symAddr "__multf3")
      (CodeAtomLoaded multf3Atom pl ∗ coreCtx)
      (f128BinOpSpec mulFn (16 + mulStk)) := by
  rw [hsym]; exact multf3_atom_ok onExit pl coreCtx mulFn mulStk hven hMul

@[fn_spec "__divtf3"]
theorem divtf3_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (coreCtx : SepProp) [SepPersistent coreCtx]
    (divFn : BitVec 128 → BitVec 128 → BitVec 128) (divStk : Nat)
    (hsym : pl.symAddr "__divtf3" = pl.atomAddr divtf3Atom.id)
    (hven : pl.veneerAt divtf3Atom.id 8 = none)
    (hDiv : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3div3divC4f128EB6_")
      coreCtx (f128BinOpSpec divFn divStk)) :
    AbiCallOk onExit (pl.symAddr "__divtf3")
      (CodeAtomLoaded divtf3Atom pl ∗ coreCtx)
      (f128BinOpSpec divFn (16 + divStk)) := by
  rw [hsym]; exact divtf3_atom_ok onExit pl coreCtx divFn divStk hven hDiv

/-- Placement requirements for instantiating `F128ConvIface`. -/
@[expose] def F128ConvPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__floatunsitf" = pl.atomAddr floatunsitfAtom.id ∧
  pl.symAddr "__floatsitf" = pl.atomAddr floatsitfAtom.id ∧
  pl.symAddr "__fixunstfsi" = pl.atomAddr fixunstfsiAtom.id ∧
  pl.symAddr "__fixtfsi" = pl.atomAddr fixtfsiAtom.id

/-- Build `F128ConvIface` from `f128ConvCtx pl` and symbol-address resolution. -/
def mkF128ConvIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : F128ConvPlacement pl) : F128ConvIface onExit pl where
  Ctx := f128ConvCtx pl
  floatunsitf_ok := by
    rw [hPl.1]
    exact AbiCallOk.mono_ctx (by unfold f128ConvCtx; sep_cancel) (floatunsitf_atom_ok onExit pl)
  floatsitf_ok := by
    rw [hPl.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128ConvCtx; sep_cancel) (floatsitf_atom_ok onExit pl)
  fixunstfsi_ok := by
    rw [hPl.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128ConvCtx; sep_cancel) (fixunstfsi_atom_ok onExit pl)
  fixtfsi_ok := by
    rw [hPl.2.2.2]
    exact AbiCallOk.mono_ctx (by unfold f128ConvCtx; sep_cancel) (fixtfsi_atom_ok onExit pl)

theorem mkF128ConvIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : F128ConvPlacement pl) :
    (mkF128ConvIface onExit pl hPl).Ctx = f128ConvCtx pl := by rfl

/-- Placement requirements for instantiating `F128ArithWrappersIface`. -/
@[expose] def F128ArithWrappersPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__addtf3" = pl.atomAddr addtf3Atom.id ∧
  pl.symAddr "__subtf3" = pl.atomAddr subtf3Atom.id ∧
  pl.symAddr "__multf3" = pl.atomAddr multf3Atom.id ∧
  pl.symAddr "__divtf3" = pl.atomAddr divtf3Atom.id ∧
  pl.veneerAt addtf3Atom.id 8 = none ∧
  pl.veneerAt subtf3Atom.id 32 = none ∧
  pl.veneerAt multf3Atom.id 8 = none ∧
  pl.veneerAt divtf3Atom.id 8 = none

/-- Build `F128ArithWrappersIface` given contracts for the core `compiler_builtins` `f128`
    `add`/`mul`/`div` routines. -/
def mkF128ArithWrappersIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (coreCtx : SepProp) [SepPersistent coreCtx]
    (addFn mulFn divFn : BitVec 128 → BitVec 128 → BitVec 128)
    (addStk mulStk divStk : Nat)
    (hAdd : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3add3addC4f128EB6_")
      coreCtx (f128BinOpSpec addFn addStk))
    (hMul : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3mul3mulC4f128EB6_")
      coreCtx (f128BinOpSpec mulFn mulStk))
    (hDiv : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3div3divC4f128EB6_")
      coreCtx (f128BinOpSpec divFn divStk))
    (hPl : F128ArithWrappersPlacement pl) :
    F128ArithWrappersIface onExit pl addFn mulFn divFn addStk mulStk divStk where
  Ctx := f128ArithWrappersCodeCtx pl ∗ coreCtx
  addtf3_ok := by
    rw [hPl.1]
    exact AbiCallOk.mono_ctx (by unfold f128ArithWrappersCodeCtx; sep_cancel)
      (addtf3_atom_ok onExit pl coreCtx addFn addStk hPl.2.2.2.2.1 hAdd)
  subtf3_ok := by
    rw [hPl.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128ArithWrappersCodeCtx; sep_cancel)
      (subtf3_atom_ok onExit pl coreCtx addFn addStk hPl.2.2.2.2.2.1 hAdd)
  multf3_ok := by
    rw [hPl.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128ArithWrappersCodeCtx; sep_cancel)
      (multf3_atom_ok onExit pl coreCtx mulFn mulStk hPl.2.2.2.2.2.2.1 hMul)
  divtf3_ok := by
    rw [hPl.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128ArithWrappersCodeCtx; sep_cancel)
      (divtf3_atom_ok onExit pl coreCtx divFn divStk hPl.2.2.2.2.2.2.2 hDiv)

theorem mkF128ArithWrappersIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (coreCtx : SepProp) [SepPersistent coreCtx]
    (addFn mulFn divFn : BitVec 128 → BitVec 128 → BitVec 128)
    (addStk mulStk divStk : Nat)
    (hAdd : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3add3addC4f128EB6_")
      coreCtx (f128BinOpSpec addFn addStk))
    (hMul : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3mul3mulC4f128EB6_")
      coreCtx (f128BinOpSpec mulFn mulStk))
    (hDiv : AbiCallOk onExit
      (pl.symAddr "_RINvNtNtCs2CEOJDvxtsK_17compiler_builtins5float3div3divC4f128EB6_")
      coreCtx (f128BinOpSpec divFn divStk))
    (hPl : F128ArithWrappersPlacement pl) :
    (mkF128ArithWrappersIface onExit pl coreCtx addFn mulFn divFn addStk mulStk divStk
      hAdd hMul hDiv hPl).Ctx = f128ArithWrappersCodeCtx pl ∗ coreCtx := by rfl

end

end VerifiedLibraries.MuslRust
