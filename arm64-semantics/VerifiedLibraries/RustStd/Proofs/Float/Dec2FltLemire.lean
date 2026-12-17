/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltModel
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltComputeFloatV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltComputeFloatWpV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseNumV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseNumTailV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseNumWpV4
import VerifiedLibraries.RustStd.Generated.RustStdAtoms
meta import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `core::num::imp::dec2flt` Eisel-Lemire & `parse_number` (`VerifiedLibraries.RustStd.Proofs.Float.Dec2FltLemire`)

Verifies the Eisel-Lemire fast converter and ASCII decimal parser in `RustStdAtoms` against their
pure functional models in `VerifiedLibraries.RustStd.Proofs.Pure.Float` via ProofLib V4:
1. Low-RSS `.rodata` lookup certificate for `POWER_OF_FIVE_128`.
2. `core::num::imp::dec2flt::lemire::compute_float::<f64>` (`compute_float_atom_ok`,
   `compute_float_sym_ok`) refining `pureComputeFloat`.
3. `core::num::imp::dec2flt::parse::parse_number` (`parse_number_atom_ok`, `parse_number_sym_ok`)
   refining `pureParseNumber`.
   (`<f64 as core::str::traits::FromStr>::from_str` is verified in
   `VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStr`.)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Reified Atoms, Link-Placement Bundle, & `.rodata` Lookup Certificate -/

@[expose] def dec2fltComputeFloatAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rINvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt6lemire13compute_floatdEBaAtom"
@[expose] def dec2fltParseNumberAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5parse12parse_numberAtom"
@[expose] def f64FromStrAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvXs2_NtNtCs2kXltWtc1W_4core3num11float_parsedNtNtNtB9_3str6traits7FromStr8from_strAtom"
@[expose] def powerOfFive128Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5table17POWER_OF_FIVE_128Atom"
@[expose] def pow10F64_346Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_346Atom"
@[expose] def intPow10_0Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_0Atom"
@[expose] def oneE22Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.cst8_off0Atom"
@[expose] def shiftTable32Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_32Atom"

abbrev dec2fltComputeFloatSym : String :=
  "_RINvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt6lemire13compute_floatdEBa_"
abbrev dec2fltParseNumberSym : String :=
  "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5parse12parse_number"
abbrev f64FromStrSym : String :=
  "_RNvXs2_NtNtCs2kXltWtc1W_4core3num11float_parsedNtNtNtB9_3str6traits7FromStr8from_str"
abbrev powerOfFive128Sym : String :=
  "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5table17POWER_OF_FIVE_128"

/-- Abstract link-placement hypotheses required by `Dec2FltLemire.lean`. -/
structure Dec2FltLemirePlacement (pl : LinkPlacement) : Prop where
  sym_compute_float :
    pl.symAddr dec2fltComputeFloatSym = pl.atomAddr dec2fltComputeFloatAtom.id := by rfl
  sym_parse_number :
    pl.symAddr dec2fltParseNumberSym = pl.atomAddr dec2fltParseNumberAtom.id := by rfl
  sym_float_from_str :
    pl.symAddr f64FromStrSym = pl.atomAddr f64FromStrAtom.id := by rfl
  sym_power_of_five_128 :
    pl.symAddr powerOfFive128Sym = pl.atomAddr powerOfFive128Atom.id := by rfl
  ven_from_str_0x05c : pl.veneerAt f64FromStrAtom.id 0x05c = none := by rfl
  ven_from_str_0x104 : pl.veneerAt f64FromStrAtom.id 0x104 = none := by rfl
  ven_from_str_0x120 : pl.veneerAt f64FromStrAtom.id 0x120 = none := by rfl
  ven_from_str_0x1e0 : pl.veneerAt f64FromStrAtom.id 0x1e0 = none := by rfl
  ven_from_str_0x1fc : pl.veneerAt f64FromStrAtom.id 0x1fc = none := by rfl
  ven_from_str_0x2a8 : pl.veneerAt f64FromStrAtom.id 0x2a8 = none := by rfl
  ven_from_str_0x30c : pl.veneerAt f64FromStrAtom.id 0x30c = none := by rfl
  ven_from_str_0x350 : pl.veneerAt f64FromStrAtom.id 0x350 = none := by rfl
  ven_from_str_0x374 : pl.veneerAt f64FromStrAtom.id 0x374 = none := by rfl
  ven_from_str_0x438 : pl.veneerAt f64FromStrAtom.id 0x438 = none := by rfl
  ven_from_str_0x440 : pl.veneerAt f64FromStrAtom.id 0x440 = none := by rfl

/-- Persistent code, GOT, and `.rodata` bundle for `Dec2FltLemire`. -/
@[expose] def Dec2FltLemireLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded dec2fltComputeFloatAtom pl ∗
  CodeAtomLoaded dec2fltParseNumberAtom pl ∗
  CodeAtomLoaded f64FromStrAtom pl ∗
  GotSlotFrozen pl (.sym powerOfFive128Sym false) ∗
  RODataAtomLoaded powerOfFive128Atom pl ∗
  RODataAtomLoaded pow10F64_346Atom pl ∗
  RODataAtomLoaded intPow10_0Atom pl ∗
  RODataAtomLoaded oneE22Atom pl ∗
  RODataAtomLoaded shiftTable32Atom pl

instance instSepPersistentDec2FltLemireLoadedCtx (pl : LinkPlacement) :
    SepPersistent (Dec2FltLemireLoadedCtx pl) := by
  unfold Dec2FltLemireLoadedCtx
  infer_instance

private theorem dec2fltComputeFloatAtom_eq_v4 :
    dec2fltComputeFloatAtom = computeFloatV4Atom := rfl
private theorem dec2fltParseNumberAtom_eq_v4 :
    dec2fltParseNumberAtom = parseNumberV4Atom := rfl
set_option maxRecDepth 100000 in
private theorem powerOfFive128Atom_eq :
    powerOfFive128Atom = rNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5table17POWER_OF_FIVE_128Atom := rfl

private theorem leBytes64_word64OfBytesLE_eight (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [Arm64.leBytes64, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  have bit8 (x y : BitVec 8)
      (h0 : x.getLsbD 0 = y.getLsbD 0) (h1 : x.getLsbD 1 = y.getLsbD 1)
      (h2 : x.getLsbD 2 = y.getLsbD 2) (h3 : x.getLsbD 3 = y.getLsbD 3)
      (h4 : x.getLsbD 4 = y.getLsbD 4) (h5 : x.getLsbD 5 = y.getLsbD 5)
      (h6 : x.getLsbD 6 = y.getLsbD 6) (h7 : x.getLsbD 7 = y.getLsbD 7) : x = y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
    | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  simp only [List.cons.injEq, and_true]
  refine ⟨bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          bit8 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    (simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; rfl)

private theorem log2_eq_of_bounds {n lg : Nat} (hlo : 2 ^ lg ≤ n) (hhi : n < 2 ^ (lg + 1)) :
    Nat.log2 n = lg := by
  have hne : n ≠ 0 := by
    have hpos : 0 < 2 ^ lg := Nat.two_pow_pos lg
    omega
  have hge : lg ≤ Nat.log2 n := (Nat.le_log2 hne).mpr hlo
  have hlt : Nat.log2 n < lg + 1 := (Nat.log2_lt hne).mpr hhi
  omega

private theorem div_eq_of_bounds {num d q : Nat} (hd : 0 < d) (hlo : q * d ≤ num)
    (hhi : num < (q + 1) * d) : num / d = q := by
  have hge : q ≤ num / d := (Nat.le_div_iff_mul_le hd).mpr hlo
  have hlt : num / d < q + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hhi
  omega

private theorem bv64_pair_eq_of_nat {v : Nat} {wHi wLo : BitVec 64}
    (hv : v = wHi.toNat * 2 ^ 64 + wLo.toNat) :
    (BitVec.ofNat 64 (v >>> 64), BitVec.ofNat 64 v) = (wHi, wLo) := by
  have hhi : v >>> 64 = wHi.toNat := by
    rw [Nat.shiftRight_eq_div_pow, hv, Nat.mul_comm wHi.toNat (2 ^ 64),
        Nat.mul_add_div (by decide), Nat.div_eq_of_lt wLo.isLt, Nat.add_zero]
  have hlo : v % 2 ^ 64 = wLo.toNat := by
    rw [hv, Nat.mul_comm wHi.toNat (2 ^ 64), Nat.mul_add_mod, Nat.mod_eq_of_lt wLo.isLt]
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
  · rw [hhi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wHi.isLt]
  · rw [BitVec.toNat_ofNat, hlo]

private def splitNegPos16 :
    Nat → List (BitVec 8) → List (BitVec 64 × BitVec 64) →
      Option (List (BitVec 64 × BitVec 64) × List (BitVec 8))
  | 0, bs, acc => some (acc, bs)
  | rem + 1, bs, acc =>
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
      b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest =>
      let wHi := Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0
      let wLo := Arm64.word64OfBytesLE [b8, b9, b10, b11, b12, b13, b14, b15] 0
      splitNegPos16 rem rest ((wHi, wLo) :: acc)
    | _ => none

private theorem splitNegPos16_sound (n : Nat) :
    ∀ (bs : List (BitVec 8)) (acc negRev : List (BitVec 64 × BitVec 64)) (posBs : List (BitVec 8)),
      splitNegPos16 n bs acc = some (negRev, posBs) →
      posBs = bs.drop (16 * n) ∧
      ∀ k, k < n →
        ∃ wHi wLo,
          negRev[n - 1 - k]? = some (wHi, wLo) ∧
          (bs.drop (16 * k)).take 16 = Arm64.leBytes64 wHi ++ Arm64.leBytes64 wLo := by
  induction n with
  | zero =>
    intro bs acc negRev posBs h
    simp only [splitNegPos16, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by simp [h.2], fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n' ih =>
    intro bs acc negRev posBs h
    dsimp only [splitNegPos16] at h
    split at h
    · next b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 rest =>
      let wHi := Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0
      let wLo := Arm64.word64OfBytesLE [b8, b9, b10, b11, b12, b13, b14, b15] 0
      have ⟨hpos, hneg⟩ := ih rest ((wHi, wLo) :: acc) negRev posBs h
      have hdrop_step (m : Nat) :
          (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
           b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest).drop (16 * (m + 1)) =
            rest.drop (16 * m) := by
        rw [show 16 * (m + 1) = 16 + 16 * m by omega, ← List.drop_drop]; rfl
      refine ⟨by rw [hdrop_step, hpos], fun k hk => ?_⟩
      rcases k with _ | k'
      · have hacc_idx : ∀ (m : Nat) (xs : List (BitVec 8)) (a nr : List (BitVec 64 × BitVec 64))
            (pb : List (BitVec 8)),
            splitNegPos16 m xs a = some (nr, pb) →
            nr.drop m = a := by
          intro m
          induction m with
          | zero =>
            intro xs a nr pb hm
            simp only [splitNegPos16, Option.some.injEq, Prod.mk.injEq] at hm
            simp [hm.1]
          | succ m' ihm =>
            intro xs a nr pb hm
            dsimp only [splitNegPos16] at hm
            split at hm
            · next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs =>
              have hdrop1 := ihm rs _ nr pb hm
              rw [show m' + 1 = m' + 1 from rfl, ← List.drop_drop, hdrop1]; rfl
            · cases hm
        have hnr := hacc_idx n' rest ((wHi, wLo) :: acc) negRev posBs h
        have hget : negRev[n']? = some (wHi, wLo) := by
          have h0 : (negRev.drop n')[0]? = some (wHi, wLo) := by rw [hnr]; rfl
          simpa [List.getElem?_drop] using h0
        refine ⟨wHi, wLo, by simpa using hget, ?_⟩
        rw [Nat.mul_zero, List.drop_zero,
            leBytes64_word64OfBytesLE_eight, leBytes64_word64OfBytesLE_eight]
        rfl
      · rcases hneg k' (by omega) with ⟨pHi, pLo, hget, hsl⟩
        refine ⟨pHi, pLo, ?_, ?_⟩
        · rw [show n' + 1 - 1 - (k' + 1) = n' - 1 - k' by omega]; exact hget
        · rw [hdrop_step]; exact hsl
    · cases h

private def checkNegPow5 :
    Nat → Nat → Nat → Nat → Nat → List (BitVec 64 × BitVec 64) → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, k, d, lg, pow2, pairs =>
    match pairs with
    | (wHi, wLo) :: rest =>
      let v := wHi.toNat * 18446744073709551616 + wLo.toNat
      let base := if Nat.ble k 27 then v - 1 else v
      let num := pow2 <<< 128
      let d' := d * 5
      Nat.ble pow2 d && Nat.blt d (2 * pow2) &&
        (if Nat.ble k 27 then Nat.blt 0 v else true) &&
        Nat.ble (base * d) num && Nat.blt num ((base + 1) * d) &&
        (if Nat.blt d' (8 * pow2) then
           checkNegPow5 rem (k + 1) d' (lg + 2) (4 * pow2) rest
         else
           checkNegPow5 rem (k + 1) d' (lg + 3) (8 * pow2) rest)
    | [] => false

private theorem checkNegPow5_sound (rem : Nat) :
    ∀ (k d lg pow2 j : Nat) (pairs : List (BitVec 64 × BitVec 64)),
      1 ≤ k →
      k + j ≤ 342 →
      j < rem →
      d = 5 ^ k →
      pow2 = 2 ^ lg →
      checkNegPow5 rem k d lg pow2 pairs = true →
      ∃ wHi wLo, pairs[j]? = some (wHi, wLo) ∧ powerOfFive128 (342 - (k + j)) = (wHi, wLo) := by
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
  | succ rem' ih =>
    intro k d lg pow2 j pairs hk1 hkj hj hd hpow2 hchk
    dsimp only [checkNegPow5] at hchk
    cases pairs with
    | nil => cases hchk
    | cons p rest =>
      rcases p with ⟨wHi, wLo⟩
      dsimp only at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hlo_d, hhi_d⟩, hv_pos⟩, hlo_q⟩, hhi_q⟩, hrec_b⟩
      rw [Nat.ble_eq] at hlo_d hlo_q
      rw [Nat.blt_eq] at hhi_d hhi_q
      rcases j with _ | j'
      · refine ⟨wHi, wLo, rfl, ?_⟩
        have hlg : Nat.log2 (5 ^ k) = lg := by
          apply log2_eq_of_bounds
          · rw [← hd, ← hpow2]; exact hlo_d
          · rw [← hd, Nat.pow_succ, Nat.mul_comm _ 2, ← hpow2]; exact hhi_d
        have hnum : 1 <<< (lg + 128) = pow2 <<< 128 := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_add, hpow2]
        have hd_pos : 0 < 5 ^ k := Nat.pow_pos (by decide)
        have hdiv : (1 <<< (Nat.log2 (5 ^ k) + 128)) / 5 ^ k =
            if Nat.ble k 27 then (wHi.toNat * 18446744073709551616 + wLo.toNat) - 1
            else wHi.toNat * 18446744073709551616 + wLo.toNat := by
          rw [hlg, hnum]
          apply div_eq_of_bounds hd_pos
          · rw [← hd]; exact hlo_q
          · rw [← hd]; exact hhi_q
        have hval : powerOfFive128Val (((342 - (k + 0) : Nat) : Int) - 342) =
            wHi.toNat * 2 ^ 64 + wLo.toNat := by
          unfold powerOfFive128Val
          have hq_eq : (((342 - (k + 0) : Nat) : Int) - 342) = -(k : Int) := by omega
          have hq_neg : ¬(-(k : Int) ≥ 0) := by omega
          have hneg_toNat : (-(-(k : Int))).toNat = k := by omega
          rw [hq_eq]
          simp only [hq_neg, ↓reduceIte]
          rw [hneg_toNat, hdiv]
          by_cases hk27 : k ≤ 27
          · have hble : Nat.ble k 27 = true := Nat.ble_eq.mpr hk27
            have hq27 : -(k : Int) ≥ -27 := by omega
            have hv0 : 0 < wHi.toNat * 18446744073709551616 + wLo.toNat := by
              simp only [hble, ↓reduceIte, Nat.blt_eq] at hv_pos
              exact hv_pos
            simp only [hble, hq27, ↓reduceIte]
            change wHi.toNat * 18446744073709551616 + wLo.toNat - 1 + 1 =
              wHi.toNat * 18446744073709551616 + wLo.toNat
            omega
          · have hble : Nat.ble k 27 = false := by
              cases hb : Nat.ble k 27
              · rfl
              · exact absurd (Nat.ble_eq.mp hb) hk27
            have hq27 : ¬(-(k : Int) ≥ -27) := by omega
            simp only [hble, Bool.false_eq_true, hq27, ↓reduceIte]
        unfold powerOfFive128
        exact bv64_pair_eq_of_nat hval
      · have hd' : d * 5 = 5 ^ (k + 1) := by rw [hd, Nat.pow_succ]
        split at hrec_b
        · have hpow' : 4 * pow2 = 2 ^ (lg + 2) := by
            rw [hpow2, Nat.pow_add, Nat.mul_comm (2 ^ lg)]
          have hrec := ih (k + 1) (d * 5) (lg + 2) (4 * pow2) j' rest
            (by omega) (by omega) (by omega) hd' hpow' hrec_b
          simpa [show k + (j' + 1) = (k + 1) + j' by omega] using hrec
        · have hpow' : 8 * pow2 = 2 ^ (lg + 3) := by
            rw [hpow2, Nat.pow_add, Nat.mul_comm (2 ^ lg)]
          have hrec := ih (k + 1) (d * 5) (lg + 3) (8 * pow2) j' rest
            (by omega) (by omega) (by omega) hd' hpow' hrec_b
          simpa [show k + (j' + 1) = (k + 1) + j' by omega] using hrec

private def checkPosPow5 : Nat → Nat → Nat → Nat → List (BitVec 8) → Bool
  | 0, _, _, _, _ => true
  | rem + 1, p, lg, pow2, bs =>
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
      b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest =>
      let wHi := Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0
      let wLo := Arm64.word64OfBytesLE [b8, b9, b10, b11, b12, b13, b14, b15] 0
      let bl := lg + 1
      let val := if Nat.ble bl 128 then p <<< (128 - bl) else p >>> (bl - 128)
      let p' := p * 5
      Nat.ble pow2 p && Nat.blt p (2 * pow2) &&
        (wHi == BitVec.ofNat 64 (val >>> 64)) &&
        (wLo == BitVec.ofNat 64 val) &&
        (if Nat.blt p' (8 * pow2) then
           checkPosPow5 rem p' (lg + 2) (4 * pow2) rest
         else
           checkPosPow5 rem p' (lg + 3) (8 * pow2) rest)
    | _ => false

private theorem checkPosPow5_sound (rem : Nat) :
    ∀ (base p lg pow2 k : Nat) (bs : List (BitVec 8)),
      k < rem →
      p = 5 ^ base →
      pow2 = 2 ^ lg →
      checkPosPow5 rem p lg pow2 bs = true →
      (bs.drop (16 * k)).take 16 =
        Arm64.leBytes64 (powerOfFive128 (342 + base + k)).1 ++
        Arm64.leBytes64 (powerOfFive128 (342 + base + k)).2 := by
  induction rem with
  | zero => intro _ _ _ _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ rem' ih =>
    intro base p lg pow2 k bs hk hp hpow2 hchk
    dsimp only [checkPosPow5] at hchk
    split at hchk
    · next b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 rest =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hlo_p, hhi_p⟩, hwHi⟩, hwLo⟩, hrec_b⟩
      rw [Nat.ble_eq] at hlo_p
      rw [Nat.blt_eq] at hhi_p
      rcases k with _ | k'
      · have hlg : Nat.log2 (5 ^ base) = lg := by
          apply log2_eq_of_bounds
          · rw [← hp, ← hpow2]; exact hlo_p
          · rw [← hp, Nat.pow_succ, Nat.mul_comm _ 2, ← hpow2]; exact hhi_p
        have hval : powerOfFive128Val (((342 + base + 0 : Nat) : Int) - 342) =
            if Nat.ble (lg + 1) 128 then p <<< (128 - (lg + 1)) else p >>> (lg + 1 - 128) := by
          unfold powerOfFive128Val
          have hq_eq : (((342 + base + 0 : Nat) : Int) - 342) = (base : Int) := by omega
          have hq_ge : (base : Int) ≥ 0 := by omega
          rw [hq_eq]
          simp only [hq_ge, ↓reduceIte]
          rw [Int.toNat_natCast, hlg, hp]
          by_cases hbl : lg + 1 ≤ 128
          · simp [hbl, Nat.ble_eq.mpr hbl]
          · have hbf : Nat.ble (lg + 1) 128 = false := by
              cases hb : Nat.ble (lg + 1) 128
              · rfl
              · exact absurd (Nat.ble_eq.mp hb) hbl
            simp [hbl, hbf]
        have hpair : powerOfFive128 (342 + base + 0) =
            (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0,
             Arm64.word64OfBytesLE [b8, b9, b10, b11, b12, b13, b14, b15] 0) := by
          unfold powerOfFive128
          dsimp only
          rw [hval, ← hwHi, ← hwLo]
        rw [hpair, Nat.mul_zero, List.drop_zero,
            leBytes64_word64OfBytesLE_eight, leBytes64_word64OfBytesLE_eight]
        rfl
      · have hd :
            (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
             b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest).drop (16 * (k' + 1)) =
              rest.drop (16 * k') := by
          rw [show 16 * (k' + 1) = 16 + 16 * k' by omega, ← List.drop_drop]; rfl
        have hp' : p * 5 = 5 ^ (base + 1) := by rw [hp, Nat.pow_succ]
        rw [hd, show 342 + base + (k' + 1) = 342 + (base + 1) + k' by omega]
        split at hrec_b
        · have hpow' : 4 * pow2 = 2 ^ (lg + 2) := by
            rw [hpow2, Nat.pow_add, Nat.mul_comm (2 ^ lg)]
          exact ih (base + 1) (p * 5) (lg + 2) (4 * pow2) k' rest (by omega) hp' hpow' hrec_b
        · have hpow' : 8 * pow2 = 2 ^ (lg + 3) := by
            rw [hpow2, Nat.pow_add, Nat.mul_comm (2 ^ lg)]
          exact ih (base + 1) (p * 5) (lg + 3) (8 * pow2) k' rest (by omega) hp' hpow' hrec_b
    · cases hchk

private def checkPowerOfFive128Fast (bs : List (BitVec 8)) : Bool :=
  match splitNegPos16 342 bs [] with
  | some (negRev, posBs) =>
    checkNegPow5 342 1 5 2 4 negRev && checkPosPow5 309 1 0 1 posBs
  | none => false

set_option maxRecDepth 200000 in
private theorem checkPowerOfFive128Fast_ok :
    checkPowerOfFive128Fast
      rNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5table17POWER_OF_FIVE_128Atom.bytes = true := by
  decide +kernel

set_option maxRecDepth 150000 in
private theorem powerOfFive128_bytes_len :
    powerOfFive128Atom.bytes.length = 10416 := by
  rw [powerOfFive128Atom_eq]; rfl

private theorem powerOfFive128_size :
    powerOfFive128Atom.size = 10416 := by
  rw [powerOfFive128Atom_eq]; rfl

private theorem powerOfFive128_relocs :
    powerOfFive128Atom.relocs = [] := by
  rw [powerOfFive128Atom_eq]; rfl

private theorem powerOfFive128_slice {i : Nat} (hi : i < 651) :
    (powerOfFive128Atom.bytes.drop (16 * i)).take 16 =
      Arm64.leBytes64 (powerOfFive128 i).1 ++ Arm64.leBytes64 (powerOfFive128 i).2 := by
  rw [powerOfFive128Atom_eq]
  have hok := checkPowerOfFive128Fast_ok
  unfold checkPowerOfFive128Fast at hok
  cases hsp : splitNegPos16 342
      rNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5table17POWER_OF_FIVE_128Atom.bytes [] with
  | none => rw [hsp] at hok; cases hok
  | some pair =>
    rcases pair with ⟨negRev, posBs⟩
    rw [hsp] at hok
    simp only [Bool.and_eq_true] at hok
    have ⟨hpos_eq, hneg_slice⟩ := splitNegPos16_sound 342 _ [] negRev posBs hsp
    by_cases hlt342 : i < 342
    · rcases hneg_slice i hlt342 with ⟨wHi, wLo, hget1, hsl⟩
      rcases checkNegPow5_sound 342 1 5 2 4 (341 - i) negRev
          (by omega) (by omega) (by omega) rfl rfl hok.1 with ⟨wHi', wLo', hget2, hp5⟩
      have hidx_eq : 342 - 1 - i = 341 - i := by omega
      rw [hidx_eq] at hget1
      rw [hget1, Option.some.injEq, Prod.mk.injEq] at hget2
      rw [show 342 - (1 + (341 - i)) = i by omega] at hp5
      rw [hsl, hp5, hget2.1, hget2.2]
    · have hpos := checkPosPow5_sound 309 0 1 0 1 (i - 342) posBs
          (by omega) rfl rfl hok.2
      rw [hpos_eq, List.drop_drop, show 16 * 342 + 16 * (i - 342) = 16 * i by omega,
          show 342 + 0 + (i - 342) = i by omega] at hpos
      exact hpos

/-! ## 2. `compute_float` (`0` B stack, ProofLib V4) -/

private theorem bytesLE_8_eq_leBytes64 (v : BitVec 64) :
    Arm64.Obj.bytesLE 8 v = Arm64.leBytes64 v := rfl

private theorem readCallConvArgs_cc2_2 (rb : MachineRegs) :
    readCallConvArgs cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

private theorem readCallConvRets_cc2_2 (rb : MachineRegs) :
    readCallConvRets cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

private theorem readCallConvArgs_ccSret2 (rb : MachineRegs) :
    readCallConvArgs ccSret2 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] := rfl

/-- Contract for `core::num::dec2flt::lemire::compute_float::<f64>(q, w) -> AdjustedMantissa`. -/
@[expose] def computeFloatSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' =>
    let res := pureComputeFloat rb.x0.toInt rb.x1.toNat
    ⌜rb'.x0 = res.1 ∧ rb'.x1 = BitVec.zeroExtend 64 res.2⌝

#derive_abi_frames computeFloatSpec

/-- `compute_floatAtom` satisfies `computeFloatSpec`. -/
theorem compute_float_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : Dec2FltLemirePlacement pl) :
    AbiCallOk onExit
      (pl.atomAddr dec2fltComputeFloatAtom.id)
      (CodeAtomLoaded dec2fltComputeFloatAtom pl ∗
       GotSlotFrozen pl (.sym powerOfFive128Sym false) ∗
       RODataAtomLoaded powerOfFive128Atom pl)
      computeFloatSpec := by
  let ctx : SepProp :=
    CodeAtomLoaded dec2fltComputeFloatAtom pl ∗
    GotSlotFrozen pl (.sym powerOfFive128Sym false) ∗
    RODataAtomLoaded powerOfFive128Atom pl
  let persData : SepProp :=
    GotSlotFrozen pl (.sym powerOfFive128Sym false) ∗
    RODataAtomLoaded powerOfFive128Atom pl
  have hAbsorb : ctx ⊢ ctx ∗ persData := by
    dsimp only [ctx, persData]; sep_perm
  refine AbiCallOk.mono_ctx hAbsorb (AbiCallOk.absorb_pers_ctx ?_)
  let gotAddr : BitVec 64 := pl.gotSlot (.sym powerOfFive128Sym false)
  let baseAddr : BitVec 64 := pl.atomAddr powerOfFive128Atom.id
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => gotAddr
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 2
      pre := fun args =>
        ⌜∃ q w : BitVec 64, args = [Val.int W.w64 q, Val.int W.w64 w]⌝ ∗
        ptsTo gotAddr .discarded (Arm64.leBytes64 baseAddr) ∗
        ptsTo baseAddr .discarded powerOfFive128Atom.bytes
      post := fun args rets =>
        ⌜∀ q w : BitVec 64, args = [Val.int W.w64 q, Val.int W.w64 w] →
          let res := pureComputeFloat q.toInt w.toNat
          rets = [Val.int W.w64 res.1, Val.int W.w64 (BitVec.zeroExtend 64 res.2)]⌝ }
  have hLower :
      Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr dec2fltComputeFloatAtom.id) ctx envCtx
        cc2_2 0 .sysv computeFloat_l2 := by
    rw [dec2fltComputeFloatAtom_eq_v4]
    exact computeFloat_lower_l2 onExit pl ctx envCtx
      (by rw [← dec2fltComputeFloatAtom_eq_v4]; exact sepConj_elim_left _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
      rfl
  refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr (U := SepProp) (stSpec := shallowStateOfSep)
    (rv := { entry := computeFloat_l2.entry, bodyBlocks := [], exits := [] })
    (pre := fun _ args w =>
      (∃ q w0 : BitVec 64, args = [Val.int W.w64 q, Val.int W.w64 w0]) ∧
      w = ⟨memStateEmpty,
        ptsTo gotAddr .discarded (Arm64.leBytes64 baseAddr) ∗
        ptsTo baseAddr .discarded powerOfFive128Atom.bytes⟩)
    (exitPost := fun _ _ _ => False) (v4Spec := v4Spec)
    (Nat.le_refl 0) ?_ ?_ hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
  · intro rb
    dsimp only [AbiSpec.withPersCtx, computeFloatSpec, v4Spec, persData]
    rw [readCallConvArgs_cc2_2]
    have hGotPts : GotSlotFrozen pl (.sym powerOfFive128Sym false) ⊢
        ptsTo gotAddr .discarded (Arm64.leBytes64 baseAddr) := by
      dsimp only [GotSlotFrozen, gotAddr, baseAddr]
      rw [show pl.targetBase (.sym powerOfFive128Sym false) = pl.symAddr powerOfFive128Sym from rfl,
          hpl.sym_power_of_five_128, bytesLE_8_eq_leBytes64]
      exact Entails.refl _
    have hRoPts : RODataAtomLoaded powerOfFive128Atom pl ⊢
        ptsTo baseAddr .discarded powerOfFive128Atom.bytes :=
      roDataAtomLoaded_noRelocs powerOfFive128_relocs (by rw [powerOfFive128_bytes_len, powerOfFive128_size])
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    exact sepConj_mono (pure_intro ⟨rb.x0, rb.x1, rfl⟩) (sepConj_mono hGotPts hRoPts)
  · intro rb rb'
    dsimp only [AbiSpec.withPersCtx, computeFloatSpec, v4Spec]
    rw [readCallConvArgs_cc2_2, readCallConvRets_cc2_2]
    refine pure_elim fun h => pure_intro ?_
    have hEq := h rb.x0 rb.x1 rfl
    injection hEq with h0 htl
    injection htl with h1 _
    injection h0 with _ h0'
    injection h1 with _ h1'
    exact ⟨h0', h1'⟩
  · intro args ab
    dsimp only [v4Spec]
    have ha : allocaRes computeFloat_l2.allocas ab = emp := rfl
    rw [ha, sepConj_emp]
    refine pure_sepConj_elim_left fun hex => ?_
    refine Entails.trans ?_
      (sepExists_intro _ ⟨memStateEmpty,
        ptsTo gotAddr .discarded (Arm64.leBytes64 baseAddr) ∗
        ptsTo baseAddr .discarded powerOfFive128Atom.bytes⟩)
    refine pure_sepConj_intro_left ⟨hex, rfl⟩ ?_
    rw [shallow_interpWorld_sep, memStateEmpty_interp, emp_sepConj]
    exact Entails.refl _
  · intro args ab w0 ⟨⟨q, w, hargs⟩, hw0⟩
    subst hargs hw0
    dsimp only [v4Spec]
    refine regionLiftTerm_of_wpFnTerm_sep ?_
    have hwp := computeFloat_wp_ok envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
      gotAddr baseAddr powerOfFive128Atom.bytes q w rfl powerOfFive128_bytes_len
      (fun i hi => powerOfFive128_slice hi)
    refine Entails.trans hwp
      (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } computeFloat_l2 ab
        (fun rets => bupd_mono (sepConj_mono_right _ (pure_elim fun hrets => pure_intro fun q' w' heq => by
          injection heq with hq htl
          injection htl with hw _
          injection hq with _ hq'
          injection hw with _ hw'
          subst hq'; subst hw'
          exact hrets)))
        (fun _ => pure_elim fun h => h.elim)
        (fun _ _ h => h) _)

@[fn_spec "_RINvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt6lemire13compute_floatdEBa_"]
theorem compute_float_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Dec2FltLemirePlacement pl)
    (hctx : ctx ⊢
      CodeAtomLoaded dec2fltComputeFloatAtom pl ∗
      GotSlotFrozen pl (.sym powerOfFive128Sym false) ∗
      RODataAtomLoaded powerOfFive128Atom pl) :
    AbiCallOk onExit
      (pl.symAddr dec2fltComputeFloatSym)
      ctx computeFloatSpec := by
  rw [hpl.sym_compute_float]
  exact AbiCallOk.mono_ctx hctx (compute_float_atom_ok onExit pl hpl)

/-! ## 3. `core::num::dec2flt::parse::parse_number` (`16` B stack, ProofLib V4) -/

/-- Stack-allocated 24-byte `Option<Number>` layout written by `parse_number` at `sretPtr` (`x8`):
    - `some num`: `exponent` at `+0..+8`, `mantissa` at `+8..+16`, `negative = false` (`0#8`) at `+16`,
      `many_digits` (`1#8` / `0#8`) at `+17`, and `6` uninitialized padding bytes at `+18..+24`.
    - `none`: niche tag `2#8` at `+17`, with `+0..+17` and `+18..+24` left uninitialized. -/
@[expose] def OptionNumberAt (ptr : BitVec 64) (opt : Option PureNumber) : SepProp :=
  match opt with
  | some num =>
    ptsToU64 ptr .full num.exponent ∗
    ptsToU64 (ptr + 8#64) .full num.mantissa ∗
    ptsToU8 (ptr + 16#64) .full 0#8 ∗
    ptsToU8 (ptr + 17#64) .full (if num.manyDigits then 1#8 else 0#8) ∗
    ptsToUninit (ptr + 18#64) 6
  | none =>
    ptsToUninit ptr 17 ∗
    ptsToU8 (ptr + 17#64) .full 2#8 ∗
    ptsToUninit (ptr + 18#64) 6

theorem optionNumberAt_to_uninit (ptr : BitVec 64) (opt : Option PureNumber) :
    OptionNumberAt ptr opt ⊢ |==> ptsToUninit ptr 24 := by
  cases opt with
  | none =>
    dsimp only [OptionNumberAt, ptsToU8]
    have hu1 : ptsTo (ptr + 17#64) .full [2#8] ⊢ |==> ptsToUninit (ptr + 17#64) 1 :=
      ptsTo_uninit_of_full (ptr + 17#64) [2#8]
    have h1 :
        ptsToUninit ptr 17 ∗ ptsTo (ptr + 17#64) .full [2#8] ∗ ptsToUninit (ptr + 18#64) 6 ⊢
          (ptsTo (ptr + 17#64) .full [2#8]) ∗ (ptsToUninit ptr 17 ∗ ptsToUninit (ptr + 18#64) 6) := by
      sep_perm
    have h2 :
        (|==> ptsToUninit (ptr + 17#64) 1) ∗ (ptsToUninit ptr 17 ∗ ptsToUninit (ptr + 18#64) 6) ⊢
          |==> (ptsToUninit (ptr + 17#64) 1 ∗ (ptsToUninit ptr 17 ∗ ptsToUninit (ptr + 18#64) 6)) :=
      bupd_frame_r _ _
    refine Entails.trans h1 (Entails.trans (sepConj_mono_left _ hu1) (Entails.trans h2 (bupd_mono ?_)))
    have hm18 : (ptsToUninit ptr 17 ∗ ptsToUninit (ptr + 17#64) 1) = ptsToUninit ptr 18 :=
      ptsToUninit_remerge_eq (by decide) rfl rfl
    have hm24 : (ptsToUninit ptr 18 ∗ ptsToUninit (ptr + 18#64) 6) = ptsToUninit ptr 24 :=
      ptsToUninit_remerge_eq (by decide) rfl rfl
    rw [← hm24, ← hm18]
    sep_perm
  | some num =>
    dsimp only [OptionNumberAt, ptsToU64, ptsToU8]
    let bs18 : List (BitVec 8) :=
      Arm64.leBytes64 num.exponent ++
        (Arm64.leBytes64 num.mantissa ++ ([0#8] ++ [if num.manyDigits then 1#8 else 0#8]))
    have hbs18_len : bs18.length = 18 := by
      dsimp only [bs18]; simp [Arm64.leBytes64]
    have hmerge18 :
        ptsTo ptr .full bs18 =
          (ptsTo ptr .full (Arm64.leBytes64 num.exponent) ∗
           ptsTo (ptr + 8#64) .full (Arm64.leBytes64 num.mantissa) ∗
           ptsTo (ptr + 16#64) .full [0#8] ∗
           ptsTo (ptr + 17#64) .full [if num.manyDigits then 1#8 else 0#8]) := by
      dsimp only [bs18]
      have m3 : ptsTo (ptr + 16#64) .full ([0#8] ++ [if num.manyDigits then 1#8 else 0#8]) =
          (ptsTo (ptr + 16#64) .full [0#8] ∗
           ptsTo (ptr + 17#64) .full [if num.manyDigits then 1#8 else 0#8]) := by
        rw [ptsTo_append (by simp), List.length_singleton, BitVec.add_assoc]; rfl
      have m2 : ptsTo (ptr + 8#64) .full
            (Arm64.leBytes64 num.mantissa ++ ([0#8] ++ [if num.manyDigits then 1#8 else 0#8])) =
          (ptsTo (ptr + 8#64) .full (Arm64.leBytes64 num.mantissa) ∗
           ptsTo (ptr + 16#64) .full ([0#8] ++ [if num.manyDigits then 1#8 else 0#8])) := by
        rw [ptsTo_append (by simp [Arm64.leBytes64]), show (Arm64.leBytes64 num.mantissa).length = 8 from rfl, BitVec.add_assoc]; rfl
      have m1 : ptsTo ptr .full
            (Arm64.leBytes64 num.exponent ++
              (Arm64.leBytes64 num.mantissa ++ ([0#8] ++ [if num.manyDigits then 1#8 else 0#8]))) =
          (ptsTo ptr .full (Arm64.leBytes64 num.exponent) ∗
           ptsTo (ptr + 8#64) .full
             (Arm64.leBytes64 num.mantissa ++ ([0#8] ++ [if num.manyDigits then 1#8 else 0#8]))) := by
        rw [ptsTo_append (by simp [Arm64.leBytes64])]; rfl
      rw [m1, m2, m3]
    have hu18 : ptsTo ptr .full bs18 ⊢ |==> ptsToUninit ptr 18 := by
      have h := ptsTo_uninit_of_full ptr bs18
      rwa [hbs18_len] at h
    have hperm :
        ptsTo ptr .full (Arm64.leBytes64 num.exponent) ∗
        ptsTo (ptr + 8#64) .full (Arm64.leBytes64 num.mantissa) ∗
        ptsTo (ptr + 16#64) .full [0#8] ∗
        ptsTo (ptr + 17#64) .full [if num.manyDigits then 1#8 else 0#8] ∗
        ptsToUninit (ptr + 18#64) 6 ⊢
          ptsTo ptr .full bs18 ∗ ptsToUninit (ptr + 18#64) 6 := by
      rw [hmerge18]; sep_perm
    have hm24 : (ptsToUninit ptr 18 ∗ ptsToUninit (ptr + 18#64) 6) = ptsToUninit ptr 24 :=
      ptsToUninit_remerge_eq (by decide) rfl rfl
    refine Entails.trans hperm (Entails.trans (sepConj_mono_left _ hu18)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    rw [hm24]
    exact Entails.refl _

/-- Contract for `core::num::dec2flt::parse::parse_number(s) -> Option<Number>`. -/
@[expose] def parseNumberSpec (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 62 ∧ sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsTo slicePtr dq bs
  post := fun _ _ =>
    OptionNumberAt sretPtr (pureParseNumber bs) ∗
    ptsTo slicePtr dq bs

#derive_abi_frames parseNumberSpec

/-- `parse_numberAtom` satisfies `parseNumberSpec`. -/
theorem parse_number_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr dec2fltParseNumberAtom.id)
      (CodeAtomLoaded dec2fltParseNumberAtom pl)
      (parseNumberSpec sretPtr slicePtr dq bs) := by
  let ctx : SepProp := CodeAtomLoaded dec2fltParseNumberAtom pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_sret 2
      pre := fun args =>
        ⌜args = [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] ∧
          bs.length < 2 ^ 62⌝ ∗
        ptsToUninit sretPtr 24 ∗
        ptsTo slicePtr dq bs
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        OptionNumberAt sretPtr (pureParseNumber bs) ∗
        ptsTo slicePtr dq bs }
  have hLower :
      Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr dec2fltParseNumberAtom.id) ctx envCtx
        ccSret2 16 .sysv parseNumber_l2 := by
    rw [dec2fltParseNumberAtom_eq_v4]
    exact parseNumber_lower_l2 onExit pl ctx envCtx
      (by rw [← dec2fltParseNumberAtom_eq_v4]; exact Entails.refl _)
  refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr (U := SepProp) (stSpec := shallowStateOfSep)
    (rv := { entry := parseNumber_l2.entry, bodyBlocks := [], exits := [] })
    (pre := fun _ args w =>
      args = [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] ∧
      bs.length < 2 ^ 62 ∧
      w = ⟨memStateEmpty, ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs⟩)
    (exitPost := fun _ _ _ => False) (v4Spec := v4Spec)
    (Nat.le_refl 16) ?_ ?_ hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
  · intro rb
    dsimp only [parseNumberSpec, v4Spec]
    rw [readCallConvArgs_ccSret2]
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hbs_lt, _, _, _⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
      (sepConj_mono (pure_intro ⟨by rw [hx0, hx1, hx8], hbs_lt⟩) (Entails.refl _))
  · intro _ _
    dsimp only [parseNumberSpec, v4Spec]
    exact sepConj_elim_right _ _
  · intro args ab
    dsimp only [v4Spec]
    have ha : allocaRes parseNumber_l2.allocas ab = emp := rfl
    rw [ha, sepConj_emp]
    refine pure_sepConj_elim_left fun ⟨hargs, hbs_lt⟩ => ?_
    refine Entails.trans ?_
      (sepExists_intro _ ⟨memStateEmpty, ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs⟩)
    refine pure_sepConj_intro_left ⟨hargs, hbs_lt, rfl⟩ ?_
    rw [shallow_interpWorld_sep, memStateEmpty_interp, emp_sepConj]
    exact Entails.refl _
  · intro args ab w0 ⟨hargs, hbs_lt, hw0⟩
    subst hargs hw0
    dsimp only [v4Spec]
    refine regionLiftTerm_of_wpFnTerm_sep ?_
    have hOptEq : PnOptionAt sretPtr (pureParseNumber bs) = OptionNumberAt sretPtr (pureParseNumber bs) := rfl
    have hwp := parseNumber_wp_ok envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
      sretPtr slicePtr dq bs hbs_lt
    refine Entails.trans hwp
      (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } parseNumber_l2 ab
        (fun rets => by
          rw [hOptEq, show allocaRes parseNumber_l2.allocas ab = emp from rfl]
          exact Entails.trans (by sep_perm) (bupd_intro _))
        (fun _ => pure_elim fun h => h.elim)
        (fun _ _ h => h) _)

@[fn_spec "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5parse12parse_number"]
theorem parse_number_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Dec2FltLemirePlacement pl)
    (hctx : ctx ⊢ CodeAtomLoaded dec2fltParseNumberAtom pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.symAddr dec2fltParseNumberSym)
      ctx (parseNumberSpec sretPtr slicePtr dq bs) := by
  rw [hpl.sym_parse_number]
  exact AbiCallOk.mono_ctx hctx (parse_number_atom_ok onExit pl sretPtr slicePtr dq bs)

end VerifiedLibraries.RustStd

end
