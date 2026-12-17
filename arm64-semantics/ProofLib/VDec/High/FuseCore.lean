/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.BV.Solve
public meta import Lean
public meta import ProofLib.BV.BitExt

/-!
# Architecture-Neutral Width-Cast, Rotate, & BV Solver Normalizer (`ProofLib.VDec.High.FuseCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Architecture-neutral core of `ProofLib.VDec.High.Fuse` (zero `Arm64` imports):
  bit-vector width-cast, rotate/extract, shifted-field mask lemmas and simproc
  (`bvShiftedFieldMaskSimproc`), `vdec_fuse_core`, and extensible `vdec_bv_solve_fast` /
  `vdec_bv_solve` closers wired to `ProofLib.BV.Solve`.
-/

public section

set_option autoImplicit false

namespace VDec.High

/-! ## Width-Cast, Boolean, & Bit-Vector Algebraic Normal Forms -/

theorem zeroExtend_self {w : Nat} (x : BitVec w) : x.zeroExtend w = x :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt])

theorem truncate_self {w : Nat} (x : BitVec w) : x.truncate w = x :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt])

theorem zeroExtend_zeroExtend_of_le {w₁ w₂ w₃ : Nat} (h : w₁ ≤ w₂) (x : BitVec w₁) :
    (x.zeroExtend w₂).zeroExtend w₃ = x.zeroExtend w₃ :=
  BitVec.eq_of_toNat_eq (by
    have hlt : x.toNat < 2 ^ w₂ := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt])

theorem truncate_zeroExtend_of_le {w₁ w₂ w₃ : Nat} (h : w₁ ≤ w₂) (x : BitVec w₁) :
    (x.zeroExtend w₂).truncate w₃ = x.zeroExtend w₃ :=
  zeroExtend_zeroExtend_of_le h x

theorem zeroExtend64_zeroExtend32_bv8 (b : BitVec 8) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 :=
  zeroExtend_zeroExtend_of_le (by decide : 8 ≤ 32) b

theorem zeroExtend64_zeroExtend32_bv16 (b : BitVec 16) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 :=
  zeroExtend_zeroExtend_of_le (by decide : 16 ≤ 32) b

theorem truncate32_zeroExtend64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 :=
  truncate_zeroExtend_of_le (by decide : 8 ≤ 64) b

theorem truncate32_zeroExtend64_bv16 (b : BitVec 16) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 :=
  truncate_zeroExtend_of_le (by decide : 16 ≤ 64) b

theorem truncate8_zeroExtend64 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b :=
  (truncate_zeroExtend_of_le (by decide : 8 ≤ 64) b).trans (zeroExtend_self b)

theorem truncate16_zeroExtend64 (b : BitVec 16) : (b.zeroExtend 64).truncate 16 = b :=
  (truncate_zeroExtend_of_le (by decide : 16 ≤ 64) b).trans (zeroExtend_self b)

theorem truncate64_zeroExtend128 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x :=
  (truncate_zeroExtend_of_le (by decide : 64 ≤ 128) x).trans (zeroExtend_self x)

/-! ## Rotate (`ROR`) & Extract (`EXTR`) Canonical Normal Forms -/

theorem rotateRight_zero_bv {w : Nat} (x : BitVec w) : BitVec.rotateRight x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem rotateRight64_mod (x : BitVec 64) (n : Nat) :
    BitVec.rotateRight x (n % 64) = BitVec.rotateRight x n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem rotateRight32_mod (x : BitVec 32) (n : Nat) :
    BitVec.rotateRight x (n % 32) = BitVec.rotateRight x n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem rotateRight64_ofNat (x : BitVec 64) (k : Nat) :
    BitVec.rotateRight x (BitVec.ofNat 64 k).toNat = BitVec.rotateRight x k := by
  rw [← rotateRight64_mod x (BitVec.ofNat 64 k).toNat, ← rotateRight64_mod x k]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd k (by decide : 64 ∣ 2 ^ 64)]

theorem rotateRight32_ofNat (x : BitVec 32) (k : Nat) :
    BitVec.rotateRight x (BitVec.ofNat 32 k).toNat = BitVec.rotateRight x k := by
  rw [← rotateRight32_mod x (BitVec.ofNat 32 k).toNat, ← rotateRight32_mod x k]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd k (by decide : 32 ∣ 2 ^ 32)]

theorem extr64_zero (rn rm : BitVec 64) : ((rn ++ rm) >>> 0).truncate 64 = rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]

theorem extr32_zero (rn rm : BitVec 32) : ((rn ++ rm) >>> 0).truncate 32 = rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]

theorem extr64_self_eq_rotateRight {x : BitVec 64} {k : Nat} (hk : k < 64) :
    ((x ++ x) >>> k).truncate 64 = BitVec.rotateRight x k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt hk]
  by_cases hlt : k + i < 64
  · have h1 : i < 64 - k := by omega
    simp [hlt, h1]
  · have h1 : ¬ (i < 64 - k) := by omega
    have heq : k + i - 64 = i - (64 - k) := by omega
    simp [hlt, h1, heq]

theorem extr32_self_eq_rotateRight {x : BitVec 32} {k : Nat} (hk : k < 32) :
    ((x ++ x) >>> k).truncate 32 = BitVec.rotateRight x k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt hk]
  by_cases hlt : k + i < 32
  · have h1 : i < 32 - k := by omega
    simp [hlt, h1]
  · have h1 : ¬ (i < 32 - k) := by omega
    have heq : k + i - 32 = i - (32 - k) := by omega
    simp [hlt, h1, heq]

theorem extr64_self_mod (x : BitVec 64) (lsb : Nat) :
    ((x ++ x) >>> (lsb % 64)).truncate 64 = BitVec.rotateRight x lsb :=
  (extr64_self_eq_rotateRight (Nat.mod_lt lsb (by decide))).trans (rotateRight64_mod x lsb)

theorem extr32_self_mod (x : BitVec 32) (lsb : Nat) :
    ((x ++ x) >>> (lsb % 32)).truncate 32 = BitVec.rotateRight x lsb :=
  (extr32_self_eq_rotateRight (Nat.mod_lt lsb (by decide))).trans (rotateRight32_mod x lsb)


theorem truncate32_zeroExtend64_bv (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x :=
  (truncate_zeroExtend_of_le (by decide : 32 ≤ 64) x).trans (zeroExtend_self x)

theorem truncate8_zeroExtend32_bv (x : BitVec 8) : (x.zeroExtend 32).truncate 8 = x :=
  (truncate_zeroExtend_of_le (by decide : 8 ≤ 32) x).trans (zeroExtend_self x)

theorem truncate16_zeroExtend32_bv (x : BitVec 16) : (x.zeroExtend 32).truncate 16 = x :=
  (truncate_zeroExtend_of_le (by decide : 16 ≤ 32) x).trans (zeroExtend_self x)

theorem getLsbD_shifted_mask_eq {w len pos i : Nat} (m : BitVec w)
    (hlen : pos + len ≤ w)
    (hm : m = (BitVec.ofNat w (2 ^ len - 1)) <<< pos) :
    m.getLsbD i = (decide (pos ≤ i) && decide (i < pos + len)) := by
  subst hm
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h1 : pos ≤ i <;> by_cases h2 : i < pos + len
  · simp [h1, h2, show i < w by omega, show i - pos < w by omega, show i - pos < len by omega]
  · simp [h1, h2, show ¬(i - pos < len) by omega]
  · simp [h1, h2]
  · simp [h1, h2]

theorem getLsbD_not_shifted_mask_eq {w len pos i : Nat} (m : BitVec w)
    (hlen : pos + len ≤ w)
    (hm : m = ~~~((BitVec.ofNat w (2 ^ len - 1)) <<< pos)) :
    m.getLsbD i = (decide (i < w) && !(decide (pos ≤ i) && decide (i < pos + len))) := by
  subst hm
  rw [BitVec.getLsbD_not, getLsbD_shifted_mask_eq _ hlen rfl]

theorem toNat_zeroExtend_of_le {w₁ w₂ : Nat} (h : w₁ ≤ w₂) (x : BitVec w₁) :
    (x.zeroExtend w₂).toNat = x.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))

theorem toNat_zeroExtend64_32 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat :=
  toNat_zeroExtend_of_le (by decide) x

theorem toNat_zeroExtend64_16 (x : BitVec 16) : (x.zeroExtend 64).toNat = x.toNat :=
  toNat_zeroExtend_of_le (by decide) x

theorem toNat_zeroExtend64_8 (x : BitVec 8) : (x.zeroExtend 64).toNat = x.toNat :=
  toNat_zeroExtend_of_le (by decide) x

theorem toNat_zeroExtend32_16 (x : BitVec 16) : (x.zeroExtend 32).toNat = x.toNat :=
  toNat_zeroExtend_of_le (by decide) x

theorem toNat_zeroExtend32_8 (x : BitVec 8) : (x.zeroExtend 32).toNat = x.toNat :=
  toNat_zeroExtend_of_le (by decide) x

theorem sub_zero_bv {w : Nat} (x : BitVec w) : x - 0#w = x :=
  BitVec.sub_zero x

theorem add_zero_bv {w : Nat} (x : BitVec w) : x + 0#w = x :=
  BitVec.add_zero x

theorem zero_add_bv {w : Nat} (x : BitVec w) : 0#w + x = x :=
  BitVec.zero_add x

theorem sub_self_bv {w : Nat} (x : BitVec w) : x - x = 0#w :=
  BitVec.sub_self x

theorem or_zero_bv {w : Nat} (x : BitVec w) : x ||| 0#w = x :=
  BitVec.or_zero

theorem zero_or_bv {w : Nat} (x : BitVec w) : 0#w ||| x = x :=
  BitVec.zero_or

theorem or_self_bv {w : Nat} (x : BitVec w) : x ||| x = x :=
  BitVec.or_self

theorem and_zero_bv {w : Nat} (x : BitVec w) : x &&& 0#w = 0#w :=
  BitVec.and_zero

theorem zero_and_bv {w : Nat} (x : BitVec w) : 0#w &&& x = 0#w :=
  BitVec.zero_and

theorem and_self_bv {w : Nat} (x : BitVec w) : x &&& x = x :=
  BitVec.and_self

theorem xor_zero_bv {w : Nat} (x : BitVec w) : x ^^^ 0#w = x :=
  BitVec.xor_zero

theorem zero_xor_bv {w : Nat} (x : BitVec w) : 0#w ^^^ x = x :=
  BitVec.zero_xor

theorem xor_self_bv {w : Nat} (x : BitVec w) : x ^^^ x = 0#w :=
  BitVec.xor_self

theorem not_beq_eq_bne {α : Type} [BEq α] (a b : α) : (!(a == b)) = (a != b) :=
  rfl

theorem not_bne_eq_beq {α : Type} [BEq α] (a b : α) : (!(a != b)) = (a == b) := by
  simp only [bne, Bool.not_not]

theorem decide_ult_eq_blt {w : Nat} (a b : BitVec w) :
    decide (a < b) = a.ult b := by
  simp only [BitVec.ult, BitVec.lt_def]

theorem decide_ule_eq_ble {w : Nat} (a b : BitVec w) :
    decide (a ≤ b) = a.ule b := by
  simp only [BitVec.ule, BitVec.le_def]

theorem beq_zeroExtend_of_le {w₁ w₂ : Nat} (h : w₁ ≤ w₂) (a b : BitVec w₁) :
    (a.zeroExtend w₂ == b.zeroExtend w₂) = (a == b) := by
  have ha : a.toNat < 2 ^ w₂ := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) h)
  have hb : b.toNat < 2 ^ w₂ := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h)
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro heq
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat heq
    simpa only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] using this
  · intro heq; rw [heq]

theorem bne_zeroExtend_of_le {w₁ w₂ : Nat} (h : w₁ ≤ w₂) (a b : BitVec w₁) :
    (a.zeroExtend w₂ != b.zeroExtend w₂) = (a != b) := by
  simp only [bne, beq_zeroExtend_of_le h]

end VDec.High

end

public meta section

namespace VDec.High

open Lean Meta Elab Tactic Simp

/-- If `v` is a non-zero contiguous run of `len` 1-bits starting at `pos` inside width `w`
    (`v = (2^len - 1) <<< pos`, `pos + len ≤ w`), return `some (len, pos)`. -/
private def isShiftedFieldMask? (w v : Nat) : Option (Nat × Nat) := Id.run do
  if v == 0 || w == 0 then return none
  let mut pos := 0
  let mut cur := v
  while pos < w && cur % 2 == 0 do
    cur := cur / 2
    pos := pos + 1
  if cur == 0 then return none
  let mut len := 0
  while pos + len < w && cur % 2 == 1 do
    cur := cur / 2
    len := len + 1
  if cur == 0 && len > 0 && pos + len ≤ w then
    return some (len, pos)
  return none

/-- Simproc: rewrite `m.getLsbD i` for concrete shifted bitfield masks `(2^len - 1) <<< pos`
    and their complements `~~~((2^len - 1) <<< pos)` into symbolic range checks on `i`. -/
simproc_decl bvShiftedFieldMaskSimproc (BitVec.getLsbD _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.getLsbD 3 do return .continue
  let m := e.getArg! 1
  let iExpr := e.getArg! 2
  if (← getNatValue? iExpr).isSome then
    return .continue
  let some ⟨w, bv⟩ ← AtomSep.BV.evalConcreteBV? m | return .continue
  let wExpr := mkNatLit w
  let v := bv.toNat
  if let some (len, pos) := isShiftedFieldMask? w v then
    let lenExpr := mkNatLit len
    let posExpr := mkNatLit pos
    let sumExpr ← mkAppM ``HAdd.hAdd #[posExpr, lenExpr]
    let hlen ← AtomSep.BV.mkKernelDecideProof (← mkAppM ``LE.le #[sumExpr, wExpr])
    let twoPowSubOne ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, lenExpr], mkNatLit 1]
    let baseMask := mkApp2 (mkConst ``BitVec.ofNat) wExpr twoPowSubOne
    let targetMask ← mkAppM ``HShiftLeft.hShiftLeft #[baseMask, posExpr]
    let hm ← AtomSep.BV.mkKernelDecideProof (← mkEq m targetMask)
    let prf := mkAppN (mkConst ``VDec.High.getLsbD_shifted_mask_eq)
      #[wExpr, lenExpr, posExpr, iExpr, m, hlen, hm]
    let d1 ← AtomSep.BV.mkDecideExpr (← mkAppM ``LE.le #[posExpr, iExpr])
    let d2 ← AtomSep.BV.mkDecideExpr (← mkAppM ``LT.lt #[iExpr, sumExpr])
    let resExpr := mkApp2 (mkConst ``and) d1 d2
    return .done { expr := resExpr, proof? := some prf }
  let full := (1 <<< w) - 1
  if v ≤ full then
    if let some (len, pos) := isShiftedFieldMask? w (full - v) then
      let lenExpr := mkNatLit len
      let posExpr := mkNatLit pos
      let sumExpr ← mkAppM ``HAdd.hAdd #[posExpr, lenExpr]
      let hlen ← AtomSep.BV.mkKernelDecideProof (← mkAppM ``LE.le #[sumExpr, wExpr])
      let twoPowSubOne ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, lenExpr], mkNatLit 1]
      let baseMask := mkApp2 (mkConst ``BitVec.ofNat) wExpr twoPowSubOne
      let shifted ← mkAppM ``HShiftLeft.hShiftLeft #[baseMask, posExpr]
      let targetMask ← mkAppM ``Complement.complement #[shifted]
      let hm ← AtomSep.BV.mkKernelDecideProof (← mkEq m targetMask)
      let prf := mkAppN (mkConst ``VDec.High.getLsbD_not_shifted_mask_eq)
        #[wExpr, lenExpr, posExpr, iExpr, m, hlen, hm]
      let dW ← AtomSep.BV.mkDecideExpr (← mkAppM ``LT.lt #[iExpr, wExpr])
      let d1 ← AtomSep.BV.mkDecideExpr (← mkAppM ``LE.le #[posExpr, iExpr])
      let d2 ← AtomSep.BV.mkDecideExpr (← mkAppM ``LT.lt #[iExpr, sumExpr])
      let resExpr := mkApp2 (mkConst ``and) dW (mkApp (mkConst ``not) (mkApp2 (mkConst ``and) d1 d2))
      return .done { expr := resExpr, proof? := some prf }
  return .continue

end VDec.High

end


public section

namespace VDec.High

/-! ## Architecture-Neutral Cast/Algebra Normalization & Extensible BV Solver Tactics -/

/-- Architecture-neutral width-cast, `EXTR`/`ROR`, and bit-vector algebra normalizer. -/
macro "vdec_fuse_core" : tactic => `(tactic| simp (discharger := decide) only [
  zeroExtend_self, truncate_self,
  truncate32_zeroExtend64_bv, zeroExtend64_zeroExtend32_bv8, zeroExtend64_zeroExtend32_bv16,
  truncate32_zeroExtend64_bv8, truncate32_zeroExtend64_bv16,
  truncate8_zeroExtend32_bv, truncate8_zeroExtend64,
  truncate16_zeroExtend32_bv, truncate16_zeroExtend64, truncate64_zeroExtend128,
  rotateRight_zero_bv, rotateRight64_mod, rotateRight32_mod,
  rotateRight64_ofNat, rotateRight32_ofNat,
  extr64_zero, extr32_zero, extr64_self_mod, extr32_self_mod,
  extr64_self_eq_rotateRight, extr32_self_eq_rotateRight,
  sub_zero_bv, add_zero_bv, zero_add_bv, sub_self_bv,
  or_zero_bv, zero_or_bv, or_self_bv,
  and_zero_bv, zero_and_bv, and_self_bv,
  xor_zero_bv, zero_xor_bv, xor_self_bv,
  not_beq_eq_bne, not_bne_eq_beq,
  Bool.not_not, Bool.not_true, Bool.not_false, ite_true, ite_false])

/-- Architecture-neutral normalizer in hypothesis `h`. -/
macro "vdec_fuse_core" " at " h:ident : tactic => `(tactic| simp (discharger := decide) only [
  zeroExtend_self, truncate_self,
  truncate32_zeroExtend64_bv, zeroExtend64_zeroExtend32_bv8, zeroExtend64_zeroExtend32_bv16,
  truncate32_zeroExtend64_bv8, truncate32_zeroExtend64_bv16,
  truncate8_zeroExtend32_bv, truncate8_zeroExtend64,
  truncate16_zeroExtend32_bv, truncate16_zeroExtend64, truncate64_zeroExtend128,
  rotateRight_zero_bv, rotateRight64_mod, rotateRight32_mod,
  rotateRight64_ofNat, rotateRight32_ofNat,
  extr64_zero, extr32_zero, extr64_self_mod, extr32_self_mod,
  extr64_self_eq_rotateRight, extr32_self_eq_rotateRight,
  sub_zero_bv, add_zero_bv, zero_add_bv, sub_self_bv,
  or_zero_bv, zero_or_bv, or_self_bv,
  and_zero_bv, zero_and_bv, and_self_bv,
  xor_zero_bv, zero_xor_bv, xor_self_bv,
  not_beq_eq_bne, not_bne_eq_beq,
  Bool.not_not, Bool.not_true, Bool.not_false, ite_true, ite_false] at $h:ident)

/-- Architecture-neutral normalizer across the goal and all hypotheses. -/
macro "vdec_fuse_core" " at " "*" : tactic => `(tactic| simp (discharger := decide) only [
  zeroExtend_self, truncate_self,
  truncate32_zeroExtend64_bv, zeroExtend64_zeroExtend32_bv8, zeroExtend64_zeroExtend32_bv16,
  truncate32_zeroExtend64_bv8, truncate32_zeroExtend64_bv16,
  truncate8_zeroExtend32_bv, truncate8_zeroExtend64,
  truncate16_zeroExtend32_bv, truncate16_zeroExtend64, truncate64_zeroExtend128,
  rotateRight_zero_bv, rotateRight64_mod, rotateRight32_mod,
  rotateRight64_ofNat, rotateRight32_ofNat,
  extr64_zero, extr32_zero, extr64_self_mod, extr32_self_mod,
  extr64_self_eq_rotateRight, extr32_self_eq_rotateRight,
  sub_zero_bv, add_zero_bv, zero_add_bv, sub_self_bv,
  or_zero_bv, zero_or_bv, or_self_bv,
  and_zero_bv, zero_and_bv, and_self_bv,
  xor_zero_bv, zero_xor_bv, xor_self_bv,
  not_beq_eq_bne, not_bne_eq_beq,
  Bool.not_not, Bool.not_true, Bool.not_false, ite_true, ite_false] at *)

/-- Extensible pre-solver normalization hook (defaults to `vdec_fuse_core at *`; architecture
    layers such as `ProofLib.VDec.High.Fuse` extend it with ISA flag fusion). -/
syntax "vdec_bv_pre_fuse" : tactic
macro_rules
  | `(tactic| vdec_bv_pre_fuse) => `(tactic| vdec_fuse_core at *)

/-- Extensible bitfield fast-solver hook (defaults to failing; architecture layers such as
    `ProofLib.VDec.High.Fuse` extend it with `vdec_bfm_solve_fast`). -/
syntax "vdec_bv_bfm_hook" : tactic
macro_rules
  | `(tactic| vdec_bv_bfm_hook) => `(tactic| fail)

/-- Normalize width-casts/algebra (and architecture flags when loaded), then discharge the
    remaining bitvector/arithmetic obligation via `bv_solve_fast` (Tiers 0–4, pure Lean,
    never invokes `bv_kernel`). -/
macro "vdec_bv_solve_fast" : tactic =>
  `(tactic| (
    try intros
    try vdec_bv_pre_fuse
    all_goals (first
      | vdec_bv_bfm_hook
      | bv_solve_fast
      | (simp only [beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not,
          BitVec.toNat_eq, BitVec.lt_def, BitVec.le_def,
          toNat_zeroExtend64_32, toNat_zeroExtend64_16, toNat_zeroExtend64_8,
          toNat_zeroExtend32_16, toNat_zeroExtend32_8] at *
         bv_solve_fast)
      | fail "vdec_bv_solve_fast: all pure-Lean kernel tiers (0–4) failed to close the goal")))

/-- Normalize width-casts/algebra (and architecture flags when loaded), then discharge via
    `bv_solve_fast` first, falling back to full `bv_solve` (Tier 5 `bv_kernel`) only if needed. -/
macro "vdec_bv_solve" : tactic =>
  `(tactic| (
    try intros
    try vdec_bv_pre_fuse
    all_goals (first
      | vdec_bv_bfm_hook
      | bv_solve_fast
      | (simp only [beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not,
          BitVec.toNat_eq, BitVec.lt_def, BitVec.le_def,
          toNat_zeroExtend64_32, toNat_zeroExtend64_16, toNat_zeroExtend64_8,
          toNat_zeroExtend32_16, toNat_zeroExtend32_8] at *
         bv_solve_fast)
      | bv_solve)))

end VDec.High
