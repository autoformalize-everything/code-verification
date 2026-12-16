/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Pure Model and Rodata Table Lemmas for Musl `__intscan`

Pure specification of musl's `__intscan(FILE *f, unsigned base, int pok, unsigned long long lim)`
(`src/internal/intscan.c`) on NUL-terminated byte buffers, together with kernel-checked
correspondence lemmas for `tableAtom` (257-byte digit table) and `intscan_rodata_s4Atom`
(8-byte power-of-2 shift table).
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

public section

/-- Pure ASCII whitespace test matching musl `isspace` (`' '` or `'\t'..'\r'`). -/
@[expose] def isAsciiSpaceByte (b : BitVec 8) : Bool :=
  (b == 0x20#8) || decide ((b - 0x09#8).toNat ≤ 4)

/-- Pure base-36 digit value matching musl's `table[b + 1]`:
    `'0'..'9' ↦ 0..9`, `'A'..'Z'` / `'a'..'z' ↦ 10..35`, all other bytes `↦ 255`. -/
@[expose] def intscanDigitVal (b : BitVec 8) : Nat :=
  let n := b.toNat
  if 0x30 ≤ n ∧ n ≤ 0x39 then n - 0x30
  else if 0x41 ≤ n ∧ n ≤ 0x5a then n - 0x41 + 10
  else if 0x61 ≤ n ∧ n ≤ 0x7a then n - 0x61 + 10
  else 255

/-- Pure `log2(base)` shift amount for power-of-2 bases `{2, 4, 8, 16, 32}`. -/
@[expose] def intscanPow2Shift (base : Nat) : Nat :=
  match base with
  | 2 => 1
  | 4 => 2
  | 8 => 3
  | 16 => 4
  | 32 => 5
  | _ => 0

/-- Pure unsigned 64-bit digit accumulation with overflow flag and digit draining.
    Returns `(finalVal, overflowed64, digitsConsumed)`. -/
@[expose] def intscanAccum (base : Nat) (acc : Nat) (ovf : Bool) : List (BitVec 8) → Nat × Bool × Nat
  | [] => (acc, ovf, 0)
  | b :: rest =>
    let d := intscanDigitVal b
    if d < base then
      let (acc', ovf') :=
        if !ovf ∧ acc * base + d < 2 ^ 64 then (acc * base + d, false)
        else (acc, true)
      let (v, o, cnt) := intscanAccum base acc' ovf' rest
      (v, o, cnt + 1)
    else
      (acc, ovf, 0)

/-- Post-loop clamping and `ERANGE` (`34`) decision matching `__intscan` `+0540..+0624`.
    Returns `(returnValue, optionalErrno)`. -/
@[expose] def intscanFinish (val : Nat) (ovf neg : Bool) (lim : BitVec 64) :
    BitVec 64 × Option (BitVec 32) :=
  if ovf then
    if lim.getLsbD 0 then (lim, some 34#32)
    else if neg then (-lim, some 34#32)
    else (lim - 1#64, some 34#32)
  else
    let v := BitVec.ofNat 64 val
    if lim < v then
      if !neg && !lim.getLsbD 0 then (lim - 1#64, some 34#32)
      else (lim, some 34#32)
    else if v = lim ∧ !neg ∧ !lim.getLsbD 0 then
      (lim - 1#64, some 34#32)
    else
      (if neg then -v else v, none)

/-- Count leading ASCII whitespace bytes in `bs`. -/
@[expose] def countSpaces : List (BitVec 8) → Nat
  | [] => 0
  | b :: rest => if isAsciiSpaceByte b then countSpaces rest + 1 else 0

/-- Pure result of `__intscan(f, base, pok, lim)` on unread buffer `bs`. -/
structure IntscanResult where
  retVal        : BitVec 64
  consumed      : Nat
  errnoOpt      : Option (BitVec 32)
  didResetShlim : Bool
  deriving DecidableEq

/-- Complete pure specification of `__intscan(f, base, pok, lim)` over unread bytes `bs`
    containing a terminating NUL byte `0#8`. -/
@[expose] def intscanPure (bs : List (BitVec 8)) (base pok : BitVec 32) (lim : BitVec 64) :
    IntscanResult :=
  if base.toNat > 36 ∨ base.toNat = 1 then
    { retVal := 0#64, consumed := 0, errnoOpt := some 22#32, didResetShlim := false }
  else
    let sp := countSpaces bs
    let afterSp := bs.drop sp
    match afterSp with
    | [] => { retVal := 0#64, consumed := sp, errnoOpt := some 22#32, didResetShlim := true }
    | b0 :: rest0 =>
      let (neg, cIdx, afterSign) :=
        if b0 = 0x2b#8 ∨ b0 = 0x2d#8 then (b0 == 0x2d#8, sp + 1, rest0)
        else (false, sp, b0 :: rest0)
      match afterSign with
      | [] => { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
      | c0 :: rest1 =>
        if c0 = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16) then
          match rest1 with
          | [] =>
            let effBase := if base.toNat = 0 then 8 else 16
            let (v, o, cnt) := intscanAccum effBase 0 false []
            let (rv, eo) := intscanFinish v o neg lim
            { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
          | c1 :: rest2 =>
            if (c1 ||| 0x20#8) = 0x78#8 then
              match rest2 with
              | [] =>
                if pok ≠ 0#32 then
                  { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
                else
                  { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
              | c2 :: rest3 =>
                if intscanDigitVal c2 ≤ 15 then
                  let (v, o, cnt) := intscanAccum 16 0 false (c2 :: rest3)
                  let (rv, eo) := intscanFinish v o neg lim
                  { retVal := rv, consumed := cIdx + 2 + cnt, errnoOpt := eo, didResetShlim := false }
                else if pok ≠ 0#32 then
                  { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
                else
                  { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
            else
              let effBase := if base.toNat = 0 then 8 else 16
              let (v, o, cnt) := intscanAccum effBase 0 false (c1 :: rest2)
              let (rv, eo) := intscanFinish v o neg lim
              { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
        else
          let effBase := if base.toNat = 0 then 10 else base.toNat
          if intscanDigitVal c0 < effBase then
            let (v, o, cnt) := intscanAccum effBase 0 false (c0 :: rest1)
            let (rv, eo) := intscanFinish v o neg lim
            { retVal := rv, consumed := cIdx + cnt, errnoOpt := eo, didResetShlim := false }
          else
            { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }

/-- Address of `tableAtom` (257-byte base-36 digit lookup table). -/
@[expose] def intscanTableAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr tableAtomId

/-- Address of `intscan_rodata_s4Atom` (8-byte power-of-2 shift lookup table). -/
@[expose] def intscanShiftAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr intscan_rodata_s4AtomId

/-- Persistent rodata context for `intscan` (`tableAtom` and `intscan_rodata_s4Atom`). -/
@[expose] def intscanRodataCtx (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes ∗
  ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes

instance instSepPersistentIntscanRodataCtx (pl : LinkPlacement) :
    SepPersistent (intscanRodataCtx pl) := by
  unfold intscanRodataCtx; infer_instance

/-- Persistent code + rodata context for `__intscan`. -/
@[expose] def intscanCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded intscanAtom pl ∗ intscanRodataCtx pl

instance instSepPersistentIntscanCodeCtx (pl : LinkPlacement) :
    SepPersistent (intscanCodeCtx pl) := by
  unfold intscanCodeCtx; infer_instance

end

/-! ## 2. Pure Arithmetic & Rodata Verification Lemmas -/

private theorem tableAtom_bytes_len : tableAtom.bytes.length = 257 := by decide +kernel

private theorem intscan_rodata_s4_len : intscan_rodata_s4Atom.bytes.length = 9 := by decide +kernel

/-- Every unsigned byte `b : BitVec 8` maps via `tableAtom.bytes[b.toNat + 1]` to
    `BitVec.ofNat 8 (intscanDigitVal b)`. -/
private theorem tableAtom_lookup (b : BitVec 8) :
    tableAtom.bytes[b.toNat + 1]'(by rw [tableAtom_bytes_len]; omega) =
      BitVec.ofNat 8 (intscanDigitVal b) := by
  revert b; decide +kernel

/-- Every power-of-2 base in `{2, 4, 8, 16, 32}` maps via `intscan_rodata_s4Atom.bytes`
    at index `((0x17 * base) >>> 5) &&& 7` to `BitVec.ofNat 8 (intscanPow2Shift base)`. -/
private theorem shiftTable_lookup (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    let idx := ((0x17 * base) >>> 5) &&& 7
    intscan_rodata_s4Atom.bytes[idx]'(by
      rw [intscan_rodata_s4_len]
      rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide) =
      BitVec.ofNat 8 (intscanPow2Shift base) := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

public section

theorem shiftTable_idx_val (base : BitVec 32)
    (hPow : base.toNat = 2 ∨ base.toNat = 4 ∨ base.toNat = 8 ∨ base.toNat = 16 ∨ base.toNat = 32) :
    let w := base * 0x17#32
    ((w >>> 5) &&& 7#32).toNat = ((0x17 * base.toNat) >>> 5) &&& 7 := by
  rcases hPow with h | h | h | h | h <;>
    (have hb : base = BitVec.ofNat 32 base.toNat := by bv_omega
     rw [hb, h]; decide)

theorem pow2_base_cases (base : BitVec 32)
    (hLo : 2 ≤ base.toNat) (hHi : base.toNat ≤ 36)
    (hPow : (base - 1#32) &&& base = 0#32) :
    base.toNat = 2 ∨ base.toNat = 4 ∨ base.toNat = 8 ∨ base.toNat = 16 ∨ base.toNat = 32 := by
  have hb : base = BitVec.ofNat 32 base.toNat := by bv_omega
  rw [hb] at hPow
  have hcheck : ∀ n : Nat, 2 ≤ n → n ≤ 36 →
      (BitVec.ofNat 32 n - 1#32) &&& BitVec.ofNat 32 n = 0#32 →
      n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 := by
    intro n hn1 hn2 hp
    match n with
    | 2 => exact Or.inl rfl
    | 4 => exact Or.inr (Or.inl rfl)
    | 8 => exact Or.inr (Or.inr (Or.inl rfl))
    | 16 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 32 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24
    | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 33 | 34 | 35 | 36 => exact absurd hp (by decide)
    | 0 | 1 | _ + 37 => omega
  exact hcheck base.toNat hLo hHi hPow

theorem pow2_two_pow_shift (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    2 ^ intscanPow2Shift base = base := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem intscanDigitVal_le_255 (b : BitVec 8) : intscanDigitVal b ≤ 255 := by
  revert b; decide

theorem intscanDigitVal_zero : intscanDigitVal 0#8 = 255 := by decide

theorem isAsciiSpaceByte_zero : isAsciiSpaceByte 0#8 = false := by decide

theorem isAsciiSpaceByte_iff (b : BitVec 8) :
    isAsciiSpaceByte b = true ↔
      (b = 0x20#8 ∨ BitVec.zeroExtend 32 b - 0x09#32 ≤ 4#32) := by
  revert b; decide

theorem intscanDigitVal_lt10_iff (b : BitVec 8) :
    intscanDigitVal b < 10 ↔ (BitVec.zeroExtend 32 b - 0x30#32 ≤ 9#32) := by
  revert b; decide

theorem intscanDigitVal_eq_sub30 (b : BitVec 8) (h : intscanDigitVal b < 10) :
    intscanDigitVal b = (b - 0x30#8).toNat := by
  revert b h; decide

theorem intscanAccum_cons_digit (base acc : Nat) (ovf : Bool) (b : BitVec 8) (rest : List (BitVec 8))
    (hd : intscanDigitVal b < base) :
    intscanAccum base acc ovf (b :: rest) =
      let (acc', ovf') :=
        if !ovf ∧ acc * base + intscanDigitVal b < 2 ^ 64 then
          (acc * base + intscanDigitVal b, false)
        else (acc, true)
      let (v, o, cnt) := intscanAccum base acc' ovf' rest
      (v, o, cnt + 1) := by
  simp only [intscanAccum, hd, ↓reduceIte]

theorem intscanAccum_cons_stop (base acc : Nat) (ovf : Bool) (b : BitVec 8) (rest : List (BitVec 8))
    (hd : ¬ intscanDigitVal b < base) :
    intscanAccum base acc ovf (b :: rest) = (acc, ovf, 0) := by
  simp only [intscanAccum, hd, ↓reduceIte]

theorem intscanAccum_ovf_true (base acc : Nat) :
    ∀ (l : List (BitVec 8)), (intscanAccum base acc true l).2.1 = true
  | [] => rfl
  | b :: rest => by
    by_cases hd : intscanDigitVal b < base
    · simp only [intscanAccum, hd, ↓reduceIte, Bool.not_true]
      exact intscanAccum_ovf_true base acc rest
    · simp only [intscanAccum, hd, ↓reduceIte]

/-- Soundness of `umulh` + `mul` + `cmp x1, ~~~d` 64-bit unsigned multiply-add overflow check:
    `acc * base + d < 2^64` iff `umulh(acc, base) = 0 ∧ mul(acc, base) ≤ ~~~d`. -/
theorem mul_add_no_ovf_iff (acc base d : Nat) (hd : d < 2 ^ 64) :
    acc * base + d < 2 ^ 64 ↔
      (acc * base / 2 ^ 64 = 0 ∧ (acc * base) % 2 ^ 64 ≤ (2 ^ 64 - 1) - d) := by
  constructor
  · intro h
    have hmul : acc * base < 2 ^ 64 := by omega
    refine ⟨Nat.div_eq_of_lt hmul, ?_⟩
    rw [Nat.mod_eq_of_lt hmul]; omega
  · rintro ⟨hdiv, hle⟩
    have hmul : acc * base = (acc * base) % 2 ^ 64 := by
      have := Nat.div_add_mod (acc * base) (2 ^ 64)
      rw [hdiv, Nat.mul_zero, Nat.zero_add] at this
      exact this.symm
    omega

/-- Read one byte from `ptsTo base dq bs` at index `i < bs.length`. -/
theorem ptsTo_focus_byte_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      sepExists fun R =>
        ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗
        ⌜(ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗ R) ⊢ ptsTo base dq bs⌝ ∗ R := by
  have hlen1 : (bs.take i).length = i := by simp; omega
  have hDrop : bs.drop i = [bs[i]] ++ bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi]; rfl
  have hSplit1 : ptsTo base dq bs ⊢
      ptsTo base dq (bs.take i) ∗ ptsTo (base + BitVec.ofNat 64 i) dq (bs.drop i) := by
    have h := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take i) (bs2 := bs.drop i)
      (by simp; omega)
    rw [List.take_append_drop, hlen1] at h
    exact Entails.of_eq h
  have hSplit2 : ptsTo (base + BitVec.ofNat 64 i) dq (bs.drop i) ⊢
      ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗
      ptsTo (base + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1)) := by
    rw [hDrop]
    have h := ptsTo_append (addr := base + BitVec.ofNat 64 i) (dq := dq)
      (bs1 := [bs[i]]) (bs2 := bs.drop (i + 1)) (by simp; omega)
    exact Entails.of_eq (by simpa using h)
  have hBack : (ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗
      (ptsTo base dq (bs.take i) ∗ ptsTo (base + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1)))) ⊢
      ptsTo base dq bs := by
    have hM2 : (ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗
        ptsTo (base + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1))) ⊢
        ptsTo (base + BitVec.ofNat 64 i) dq (bs.drop i) := by
      rw [hDrop]
      have h := ptsTo_append (addr := base + BitVec.ofNat 64 i) (dq := dq)
        (bs1 := [bs[i]]) (bs2 := bs.drop (i + 1)) (by simp; omega)
      exact Entails.of_eq (by simpa using h.symm)
    have hM1 : (ptsTo base dq (bs.take i) ∗
        ptsTo (base + BitVec.ofNat 64 i) dq (bs.drop i)) ⊢ ptsTo base dq bs := by
      have h := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take i) (bs2 := bs.drop i)
        (by simp; omega)
      rw [List.take_append_drop, hlen1] at h
      exact Entails.of_eq h.symm
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.refl _) hM2) hM1)
  refine Entails.trans hSplit1 ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) hSplit2) ?_
  refine Entails.trans ?_ (sepExists_intro _ (ptsTo base dq (bs.take i) ∗
    ptsTo (base + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1))))
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗ emp ∗ _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (pure_intro hBack) (Entails.refl _)))

/-- Read `tableAtom` byte at `intscanTableAddr pl + (b.toNat + 1)` from persistent `intscanRodataCtx`. -/
theorem rodata_table_byte (pl : LinkPlacement) (b : BitVec 8)
    (hbd : (intscanTableAddr pl).toNat + 257 ≤ 2 ^ 64) :
    intscanRodataCtx pl ⊢
      intscanRodataCtx pl ∗
      ptsTo (intscanTableAddr pl + BitVec.ofNat 64 (b.toNat + 1)) .discarded
        [BitVec.ofNat 8 (intscanDigitVal b)] := by
  unfold intscanRodataCtx
  unfold intscanTableAddr at hbd ⊢
  have hdup : ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes ⊢
      ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes ∗
      ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes := by sep_frame
  have hlen : tableAtom.bytes.length = 257 := tableAtom_bytes_len
  have hi : b.toNat + 1 < tableAtom.bytes.length := by rw [hlen]; omega
  have hfocus := ptsTo_focus_byte_at (pl.atomAddr tableAtomId) .discarded tableAtom.bytes
    (b.toNat + 1) hi (by rw [hlen]; exact hbd)
  rw [tableAtom_lookup b] at hfocus
  have h1 : ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes ⊢
      ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes ∗
      ptsTo (pl.atomAddr tableAtomId + BitVec.ofNat 64 (b.toNat + 1)) .discarded
        [BitVec.ofNat 8 (intscanDigitVal b)] := by
    refine Entails.trans hdup (sepConj_mono (Entails.refl _) ?_)
    refine Entails.trans hfocus (sepExists_elim fun _ => sepConj_elim_left _ _)
  exact Entails.trans (sepConj_mono h1 (Entails.refl _)) (by sep_perm)

/-- Read `intscan_rodata_s4Atom` byte at `intscanShiftAddr pl + idx` from persistent `intscanRodataCtx`. -/
theorem rodata_shift_byte (pl : LinkPlacement) (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hbd : (intscanShiftAddr pl).toNat + 9 ≤ 2 ^ 64) :
    let idx := ((0x17 * base) >>> 5) &&& 7
    intscanRodataCtx pl ⊢
      intscanRodataCtx pl ∗
      ptsTo (intscanShiftAddr pl + BitVec.ofNat 64 idx) .discarded
        [BitVec.ofNat 8 (intscanPow2Shift base)] := by
  intro idx
  unfold intscanRodataCtx
  unfold intscanShiftAddr at hbd ⊢
  have hdup : ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes ⊢
      ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes ∗
      ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes := by
    sep_frame
  have hlen : intscan_rodata_s4Atom.bytes.length = 9 := intscan_rodata_s4_len
  have hi : idx < intscan_rodata_s4Atom.bytes.length := by
    rw [hlen]; rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide
  have hfocus := ptsTo_focus_byte_at (pl.atomAddr intscan_rodata_s4AtomId) .discarded
    intscan_rodata_s4Atom.bytes idx hi (by rw [hlen]; exact hbd)
  have hlu := shiftTable_lookup base hPow
  dsimp only at hlu
  rw [hlu] at hfocus
  have h1 : ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes ⊢
      ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes ∗
      ptsTo (pl.atomAddr intscan_rodata_s4AtomId + BitVec.ofNat 64 idx) .discarded
        [BitVec.ofNat 8 (intscanPow2Shift base)] := by
    refine Entails.trans hdup (sepConj_mono (Entails.refl _) ?_)
    refine Entails.trans hfocus (sepExists_elim fun _ => sepConj_elim_left _ _)
  exact Entails.trans (sepConj_mono (Entails.refl _) h1) (by sep_perm)

end

end VerifiedLibraries.MuslRust
