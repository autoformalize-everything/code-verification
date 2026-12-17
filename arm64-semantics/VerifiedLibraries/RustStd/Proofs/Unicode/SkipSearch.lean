/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Unicode.CfLookupSlowV4
public import VerifiedLibraries.RustStd.Proofs.Pure.UnicodePure
public import VerifiedLibraries.RustStd.Proofs.CcTable
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# Shared Unicode `skip_search` Specifications, Table Certificates, & V4 Loop Proofs

Shared models, decidable table certificates, `CallSpec`s, and ProofLib V4 byte-offset scan proofs
for Rust `libcore`'s compressed Unicode property lookup helpers (`core::unicode::unicode_data`):
- Pure models instantiated on the compiled `.rodata` tables: `cnLookupModel`,
  `graphemeLookupModel`, `defIgnLookupModel`, `cfLookupModel`, `charIsAssignedModel`, and
  `charEscapeDebugPrintableNonAscii`.
- Exact byte certificate `whitespaceMap_bytes_eq` for `white_space::WHITESPACE_MAP` and
  `validSkipRuns` structural certificates (`cfTable_valid`, `defIgnTable_valid`,
  `graphemeTable_valid`, `cnTable_valid`).
- Exported `CallSpec` contracts for all four `lookup_slow` entry points and shared ProofLib V4
  proofs (`SkipSearch.skipScan_v4_blk1_ok`, `SkipSearch.skipScan_v4_blk5_ok`) covering the
  common post-binary-search `OFFSETS` scan blocks.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure

/-! ## 1. Pure Models Instantiated on Compiled `.rodata` Tables -/

/-- Pure `core::unicode::unicode_data::cn_planes_0_3::lookup_slow` predicate. -/
@[expose] def cnLookupModel (c : Nat) : Bool :=
  skipSearchPure
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_317SHORT_OFFSET_RUNSAtom.bytes
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_37OFFSETSAtom.bytes c

/-- Pure `core::unicode::unicode_data::grapheme_extend::lookup_slow` predicate. -/
@[expose] def graphemeLookupModel (c : Nat) : Bool :=
  skipSearchPure
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend17SHORT_OFFSET_RUNSAtom.bytes
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend7OFFSETSAtom.bytes c

/-- Pure `core::unicode::unicode_data::default_ignorable_code_point::lookup_slow` predicate. -/
@[expose] def defIgnLookupModel (c : Nat) : Bool :=
  skipSearchPure
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtom.bytes
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtom.bytes c

/-- Pure `core::unicode::unicode_data::cf::lookup_slow` predicate. -/
@[expose] def cfLookupModel (c : Nat) : Bool :=
  skipSearchPure
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf17SHORT_OFFSET_RUNSAtom.bytes
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf7OFFSETSAtom.bytes c

/-- Pure model of `core::char::methods::<impl char>::is_assigned`. -/
@[expose] def charIsAssignedModel (c : Nat) : Bool :=
  if c < 0x378 then true
  else if c < 0x3fffe then !cnLookupModel c
  else if c == 0xe0001 then true
  else if 0xe0020 ≤ c && c < 0xe0080 then true
  else if 0xe0100 ≤ c && c < 0xe01f0 then true
  else if 0xf0000 ≤ c && c < 0xffffe then true
  else if 0x100000 ≤ c && c < 0x10fffe then true
  else false

/-- Pure non-ASCII printability decision computed by `core::char::methods::<impl char>::escape_debug_ext`. -/
@[expose] def charEscapeDebugPrintableNonAscii (c : Nat) : Bool :=
  if c < 0x20 then false
  else if 0x7f ≤ c && c < 0xa0 then false
  else if 0xe000 ≤ c && c < 0xf900 then false
  else if 0xf0000 ≤ c && c < 0xffffe then false
  else if c == 0x20 then false
  else if 0x100000 ≤ c && c < 0x10fffe then false
  else if c < 0x85 then charIsAssignedModel c
  else if rustWhiteSpaceNonAscii c then false
  else if 0x2ff < c then
    if graphemeLookupModel c then false
    else if defIgnLookupModel c then false
    else if cfLookupModel c then false
    else charIsAssignedModel c
  else if c ≤ 0xac then charIsAssignedModel c
  else if defIgnLookupModel c then false
  else if cfLookupModel c then false
  else charIsAssignedModel c

/-! ## 2. Compiled Table Certificates -/

/-- Exact byte equality between compiled `WHITESPACE_MAP` and `Pure.rustWhitespaceMapBytes`. -/
theorem whitespaceMap_bytes_eq :
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtom.bytes =
      Pure.rustWhitespaceMapBytes := by
  decide +kernel

/-- Structural monotonicity and bounds certificate for the `cf` lookup tables. -/
theorem cfTable_valid :
    validSkipRuns
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf17SHORT_OFFSET_RUNSAtom.bytes
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf7OFFSETSAtom.bytes = true := by
  decide +kernel

/-- Structural monotonicity and bounds certificate for the `default_ignorable_code_point` tables. -/
theorem defIgnTable_valid :
    validSkipRuns
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point17SHORT_OFFSET_RUNSAtom.bytes
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point7OFFSETSAtom.bytes = true := by
  decide +kernel

/-- Structural monotonicity and bounds certificate for the `grapheme_extend` tables. -/
theorem graphemeTable_valid :
    validSkipRuns
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend17SHORT_OFFSET_RUNSAtom.bytes
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend7OFFSETSAtom.bytes = true := by
  decide +kernel

/-- Structural monotonicity and bounds certificate for the `cn_planes_0_3` tables. -/
theorem cnTable_valid :
    validSkipRuns
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_317SHORT_OFFSET_RUNSAtom.bytes
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_37OFFSETSAtom.bytes = true := by
  decide +kernel

/-! ## 3. Exported `CallSpec`s -/

/-- `CallSpec` for `core::unicode::unicode_data::cf::lookup_slow`. -/
@[expose] def coreUnicodeCfLookupSlowSpec (c : BitVec 32) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
    (post := fun _ ret => ⌜ret = if cfLookupModel c.toNat then 1#64 else 0#64⌝)

/-- `CallSpec` for `core::unicode::unicode_data::default_ignorable_code_point::lookup_slow`. -/
@[expose] def coreUnicodeDefIgnLookupSlowSpec (c : BitVec 32) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
    (post := fun _ ret => ⌜ret = if defIgnLookupModel c.toNat then 1#64 else 0#64⌝)

/-- `CallSpec` for `core::unicode::unicode_data::grapheme_extend::lookup_slow`. -/
@[expose] def coreUnicodeGraphemeLookupSlowSpec (c : BitVec 32) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
    (post := fun _ ret => ⌜ret = if graphemeLookupModel c.toNat then 1#64 else 0#64⌝)

/-- `CallSpec` for `core::unicode::unicode_data::cn_planes_0_3::lookup_slow`. -/
@[expose] def coreUnicodeCnLookupSlowSpec (c : BitVec 32) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
    (post := fun _ ret => ⌜ret = if cnLookupModel c.toNat then 1#64 else 0#64⌝)

/-! ## 4. Shared Bitvector, Byte-Slice, & ProofLib V4 `skip_search` Helpers -/

namespace SkipSearch

private theorem shl11_lt_iff {c w : BitVec 32} (hc : c.toNat ≤ 0x10FFFF) :
    (c <<< 11 < w <<< 11) ↔ c.toNat < (w &&& 0x1fffff#32).toNat := by
  have hmask : (w &&& 0x1fffff#32).toNat = w.toNat % 2 ^ 21 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 21
  rw [hmask, BitVec.lt_def, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  omega

theorem shl11_final_inc_v4 {c w : BitVec 32} (hc : c.toNat ≤ 0x10FFFF) :
    (let r1 : BitVec 32 := if (w <<< 11 != c <<< 11) then 0#32 else 1#32
     if (c <<< 11 ≤ w <<< 11) then r1.zeroExtend 64 else r1.zeroExtend 64 + 1#64) =
    if (w &&& 0x1fffff#32).toNat ≤ c.toNat then 1#64 else 0#64 := by
  have hmask : (w &&& 0x1fffff#32).toNat = w.toNat % 2 ^ 21 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 21
  have hw : (w <<< 11).toNat = (w.toNat % 2 ^ 21) * 2048 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hc' : (c <<< 11).toNat = c.toNat * 2048 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hne : (w <<< 11 != c <<< 11) = decide (w.toNat % 2 ^ 21 ≠ c.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.toNat_eq, hw, hc']
    omega
  have hle : (c <<< 11 ≤ w <<< 11) ↔ c.toNat ≤ w.toNat % 2 ^ 21 := by
    simp only [BitVec.le_def, hw, hc']; omega
  dsimp only
  rw [hne, hmask]
  by_cases h1 : w.toNat % 2 ^ 21 = c.toNat
  · have hle' : c <<< 11 ≤ w <<< 11 := hle.mpr (by omega)
    simp [h1, hle']
  · by_cases h2 : w.toNat % 2 ^ 21 ≤ c.toNat
    · have hle' : ¬(c <<< 11 ≤ w <<< 11) := fun h => by have := hle.mp h; omega
      simp [h1, h2, hle']
    · have hle' : c <<< 11 ≤ w <<< 11 := hle.mpr (by omega)
      simp [h1, h2, hle']

theorem word32OfBytesLE_readSlice_runWord (bs : List (BitVec 8)) (i : Nat)
    (_h : 4 * i + 4 ≤ bs.length) :
    word32OfBytesLE (AtomSep.Pure.readSlice bs (4 * i) 4) 0 = runWord bs i := by
  have hg : ∀ k, k < 4 → (AtomSep.Pure.readSlice bs (4 * i) 4).getD k 0#8 = bs.getD (4 * i + k) 0#8 := by
    intro k hk
    simp only [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take,
      List.getElem?_drop, hk, ↓reduceIte]
  simp only [word32OfBytesLE, Nat.zero_add, runWord]
  rw [hg 3 (by omega), hg 2 (by omega), hg 1 (by omega), hg 0 (by omega)]
  rfl

theorem readSlice1_getD0 (bs : List (BitVec 8)) (off : Nat) :
    (AtomSep.Pure.readSlice bs off MemW.w8.bytes)[0]?.getD 0#8 = bs.getD off 0#8 := by
  simp only [AtomSep.Pure.readSlice, MemW.bytes, List.getD_eq_getElem?_getD, List.getElem?_take,
    List.getElem?_drop, Nat.zero_lt_one, ↓reduceIte, Nat.add_zero]

theorem zext_lsr21_eq_runOff (bs : List (BitVec 8)) (i : Nat) :
    ((runWord bs i).zeroExtend 64 >>> 21) = BitVec.ofNat 64 (runOff bs i) := by
  dsimp only [runOff]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have := (runWord bs i).isLt
  omega

theorem bsearch_step_select_eq {c w : BitVec 32} {lo step : Nat}
    (hc : c.toNat ≤ 0x10FFFF) (_hlo : lo + step < 1024) :
    (if decide (c <<< 11 < w <<< 11)
     then BitVec.ofNat 64 lo
     else BitVec.ofNat 64 lo + BitVec.ofNat 64 step) =
    BitVec.ofNat 64 (if c.toNat < (w &&& 0x1fffff#32).toNat then lo else lo + step) := by
  by_cases h : c.toNat < (w &&& 0x1fffff#32).toNat
  · have hlt : c <<< 11 < w <<< 11 := (shl11_lt_iff hc).mpr h
    simp only [h, hlt, decide_true, ↓reduceIte]
  · have hnlt : ¬(c <<< 11 < w <<< 11) := fun hlt => h ((shl11_lt_iff hc).mp hlt)
    simp only [h, hnlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (BitVec.ofNat_add lo step).symm

theorem bsearch_step_select_ofNat_eq {c w : BitVec 32} {lo step : Nat}
    (hc : c.toNat ≤ 0x10FFFF) (_hlo : lo + step < 1024) :
    (if decide (c <<< 11 < w <<< 11)
     then BitVec.ofNat 64 lo
     else BitVec.ofNat 64 (lo + step)) =
    BitVec.ofNat 64 (if c.toNat < (w &&& 0x1fffff#32).toNat then lo else lo + step) := by
  have h := bsearch_step_select_eq (c := c) (w := w) (lo := lo) (step := step) hc _hlo
  rwa [← BitVec.ofNat_add lo step] at h

theorem addr_add_shl2 (base : BitVec 64) (idx : Nat) :
    base + (BitVec.ofNat 64 idx <<< 2) = base + BitVec.ofNat 64 (4 * idx) := by
  have : BitVec.ofNat 64 idx <<< 2 = BitVec.ofNat 64 (4 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [this]

theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_or_pow2_eq_add {lo step : Nat} (hstep : step = 2 ∨ step = 4 ∨ step = 8)
    (hdvd : lo % (2 * step) = 0) (_hlo : lo < 1024) :
    BitVec.ofNat 64 lo ||| BitVec.ofNat 64 step = BitVec.ofNat 64 (lo + step) := by
  rcases hstep with rfl | rfl | rfl <;> bv_solve

theorem bv64_ofNat_hi_iff {k m : Nat} (hk : k < 4096) (hm : m < 4096) :
    decide (BitVec.ofNat 64 m < BitVec.ofNat 64 k) = true ↔ m < k := by
  simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat]; omega

theorem bv64_ofNat_le_of_hi_false {k m : Nat} (hk : k < 4096) (_hm : m < 4096)
    (h : decide (BitVec.ofNat 64 m < BitVec.ofNat 64 k) = false) : k ≤ m := by
  simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat] at h; omega

theorem bv64_ofNat_add_ite1 (lo : Nat) (b : Prop) [Decidable b] :
    (if b then 1#64 else 0#64) + BitVec.ofNat 64 lo =
      BitVec.ofNat 64 (lo + if b then 1 else 0) := by
  by_cases h : b
  · simp only [h, ↓reduceIte]
    exact (BitVec.add_comm _ _).trans (BitVec.ofNat_add lo 1).symm
  · simp only [h, ↓reduceIte, Nat.add_zero]
    exact BitVec.zero_add _

private theorem bv64_ofNat_ne_iff {a b : Nat} (ha : a < 4096) (hb : b < 4096) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = true ↔ a ≠ b := by
  simp only [bne_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.toNat_ofNat]; omega

private theorem bv64_ofNat_eq_of_ne_false {a b : Nat} (ha : a < 4096) (hb : b < 4096)
    (h : (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = false) : a = b := by
  simp only [bne_eq_false_iff_eq, BitVec.toNat_eq, BitVec.toNat_ofNat] at h; omega

private theorem bv32_trunc_lt_ofNat {a b : Nat} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) :
    (decide ((BitVec.ofNat 64 a).truncate 32 < BitVec.ofNat 32 b) = true) ↔ a < b := by
  simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem bv32_trunc_ge_ofNat {a b : Nat} (_ha : a < 2 ^ 24) (hb : b < 2 ^ 24)
    (h : decide ((BitVec.ofNat 64 a).truncate 32 < BitVec.ofNat 32 b) = false) : b ≤ a := by
  simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  omega

private theorem bv64_add_not_eq_zero_iff (a b : Nat) (ha : a < 4096) (hb : b < 4096) (hlt : a < b) :
    (BitVec.ofNat 64 b + ~~~(BitVec.ofNat 64 a) = 0#64) ↔ b - 1 - a = 0 := by
  simp only [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

private theorem bv64_parity_bit (idx : Nat) (_h : idx < 4096) :
    BitVec.zeroExtend 64 ((BitVec.ofNat 64 idx).truncate 32 &&& 1#32) =
      if decide (idx % 2 = 1) then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.zeroExtend 64 ((BitVec.ofNat 64 idx).truncate 32 &&& 1#32)).toNat = idx % 2 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    change ((idx % 2 ^ 64 % 2 ^ 32) &&& (2 ^ 1 - 1)) % 2 ^ 64 = idx % 2
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h1]
  by_cases hp : idx % 2 = 1
  · simp [hp]
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

/-! ### Shared Post-Binary-Search ProofLib V4 L2 Blocks (Blocks 1..3 and 5..9) -/

/-- Canonical V4 L2 block 1 shared by all four `lookup_slow` atoms (projected from generated L2 IR). -/
@[expose] def v4Blk1 : V4Block := cfLookupSlow_l2.blocks[1]!

/-- Canonical V4 L2 block 2 shared by all four `lookup_slow` atoms (projected from generated L2 IR). -/
@[expose] def v4Blk2 : V4Block := cfLookupSlow_l2.blocks[2]!

/-- Canonical V4 L2 block 3 shared by all four `lookup_slow` atoms (projected from generated L2 IR). -/
@[expose] def v4Blk3 : V4Block := cfLookupSlow_l2.blocks[3]!

/-- Canonical V4 L2 block 5 shared by all four `lookup_slow` atoms (projected from generated L2 IR). -/
@[expose] def v4Blk5 : V4Block := cfLookupSlow_l2.blocks[5]!

/-- Canonical V4 L2 block 6 shared by all four `lookup_slow` atoms (projected from generated L2 IR). -/
@[expose] def v4Blk6 : V4Block := cfLookupSlow_l2.blocks[6]!

/-- Canonical V4 L2 block 7 shared by all four `lookup_slow` atoms (projected from generated L2 IR). -/
@[expose] def v4Blk7 : V4Block := cfLookupSlow_l2.blocks[7]!

/-- Canonical V4 L2 block 8 shared by all four `lookup_slow` atoms (projected from generated L2 IR). -/
@[expose] def v4Blk8 : V4Block := cfLookupSlow_l2.blocks[8]!

/-- Canonical V4 L2 block 9 shared by all four `lookup_slow` atoms (projected from generated L2 IR). -/
@[expose] def v4Blk9 : V4Block := cfLookupSlow_l2.blocks[9]!

/-- Shared V4 postcondition for `lookup_slow` (zero allocas). -/
@[expose] def lookupRetPost (target : Bool) : List Val → SepProp :=
  fun rets =>
    |==> (emp ∗ match rets with
      | [.int .w64 ret] => ⌜ret = if target then 1#64 else 0#64⌝
      | _ => ⌜False⌝)

private theorem skipScan_v4_blk9_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {idx : Nat} {target : Bool} {P : SepProp}
    (hb9 : fn.blocks[9]? = some v4Blk9)
    (hidx : idx < 4096)
    (htgt : decide (idx % 2 = 1) = target) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
          (lookupRetPost target) tailPost onExit 9 [.int .w64 (BitVec.ofNat 64 idx)] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) hb9 ?_
  simp only [v4Blk9, cfLookupSlow_l2, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]
  wp_erased_steps
  simp only [lookupRetPost, emp_sepConj]
  refine Entails.trans (affine_elim P) (Entails.trans ?_ (bupd_intro _))
  rw [bv64_parity_bit idx hidx, htgt]
  exact pure_intro rfl

private theorem skipScan_loadVal_w8_single (offsPtr : BitVec 64) (offsBytes : List (BitVec 8))
    (idx : Nat) :
    (memStateSingleImmut .discarded offsPtr offsBytes).loadVal .w8 ⟨0, idx, 1⟩ =
      .int .w8 (offsBytes.getD idx 0#8) := by
  simp only [MemState.loadVal, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
    List.getElem?_cons_zero, Val.decodeLE, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_drop, Nat.zero_lt_one, ↓reduceIte, Nat.add_zero]

private theorem skipScan_loadVal_w32_runs (runsPtr offsPtr : BitVec 64)
    (runsBytes offsBytes : List (BitVec 8)) (i : Nat) (h : 4 * i + 4 ≤ runsBytes.length) :
    (memState2 ⟨.immut .discarded, ⟨runsPtr, runsBytes.length⟩⟩ runsBytes
      ⟨.immut .discarded, ⟨offsPtr, offsBytes.length⟩⟩ offsBytes).loadVal .w32 ⟨0, 4 * i, 4⟩ =
      .int .w32 (runWord runsBytes i) := by
  simp only [MemState.loadVal, MemState.readSlice, memState2, memStateOfEntries,
    List.getElem?_cons_zero, Val.decodeLE]
  exact congrArg (Val.int .w32) (word32OfBytesLE_readSlice_runWord runsBytes i h)

private theorem skipScan_memState2_interp (runsPtr offsPtr : BitVec 64)
    (runsBytes offsBytes : List (BitVec 8)) :
    Shallow.interp (L := arm64V4Arch.logic)
      (memState2 ⟨.immut .discarded, ⟨runsPtr, runsBytes.length⟩⟩ runsBytes
        ⟨.immut .discarded, ⟨offsPtr, offsBytes.length⟩⟩ offsBytes) =
      (ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes) := by
  change (ptsTo runsPtr .discarded runsBytes ∗ (ptsTo offsPtr .discarded offsBytes ∗ emp)) = _
  rw [sepConj_emp]

private theorem skipScan_memState2_wellSized (runsPtr offsPtr : BitVec 64)
    (runsBytes offsBytes : List (BitVec 8)) :
    (memState2 ⟨.immut .discarded, ⟨runsPtr, runsBytes.length⟩⟩ runsBytes
      ⟨.immut .discarded, ⟨offsPtr, offsBytes.length⟩⟩ offsBytes).WellSized := by
  refine memStateOfEntries_wellSized _ fun i o bs h => ?_
  match i with
  | 0 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
  | 1 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
  | _ + 2 => simp at h

private theorem skipScan_v4_blk7_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {offsPtr : BitVec 64} {offsBytes : List (BitVec 8)}
    {delta endIdx : Nat} {target : Bool}
    (hb7 : fn.blocks[7]? = some v4Blk7)
    (hb8 : fn.blocks[8]? = some v4Blk8)
    (hb9 : fn.blocks[9]? = some v4Blk9)
    (hdelta_le : delta ≤ 0x10FFFF)
    (hend_le : endIdx ≤ offsBytes.length)
    (hend_lt : endIdx < 4096)
    (rem : Nat) (hrem_pos : 0 < rem) :
    ∀ (idx acc : Nat),
      endIdx - 1 - idx = rem →
      idx < endIdx - 1 →
      acc ≤ delta →
      skipScan offsBytes delta rem idx acc = target →
      ptsTo offsPtr .discarded offsBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
          (lookupRetPost target) tailPost onExit 7
          [.int .w64 (BitVec.ofNat 64 idx),
           .int .w64 (BitVec.ofNat 64 (endIdx - 1)),
           .int .w64 (BitVec.ofNat 64 acc),
           .int .w64 (BitVec.ofNat 64 delta),
           .int .w64 offsPtr] := by
  induction rem with
  | zero => omega
  | succ rem' ih =>
    intro idx acc hrem_eq hidx_lt hacc_le hscan_eq
    refine Entails.trans (shallow_ptsTo_noWrap offsPtr .discarded offsBytes)
      (pure_sepConj_elim_left fun hNwOffs => ?_)
    let st := memStateSingleImmut .discarded offsPtr offsBytes
    have hStEq : ptsTo offsPtr .discarded offsBytes = Shallow.interp (L := arm64V4Arch.logic) st ∗ emp := by
      rw [memStateSingleImmut_interp_eq, sepConj_emp]
    rw [hStEq]
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) hb7 ?_
    simp only [v4Blk7, cfLookupSlow_l2, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    wp_erased_pure
    refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := idx)
      rfl hNwOffs (memStateSingleImmut_wellSized .discarded offsPtr offsBytes)
      rfl (by simp only [MemW.bytes]; omega) ?_
    rw [skipScan_loadVal_w8_single]
    wp_erased_steps
    have hb_lt := (offsBytes.getD idx 0#8).isLt
    have hacc'_bv : (BitVec.ofNat 64 acc).truncate 32 + (offsBytes.getD idx 0#8).zeroExtend 32 =
        BitVec.ofNat 32 (acc + (offsBytes.getD idx 0#8).toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hacc'_zext : (BitVec.ofNat 32 (acc + (offsBytes.getD idx 0#8).toNat)).zeroExtend 64 =
        BitVec.ofNat 64 (acc + (offsBytes.getD idx 0#8).toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [hacc'_bv, hacc'_zext]
    split
    · rename_i hhi
      have hlt_acc' : delta < acc + (offsBytes.getD idx 0#8).toNat := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits] at hhi
        omega
      have hres := skipScan_step_hit (offsBytes := offsBytes) (by omega) hlt_acc'
      exact skipScan_v4_blk9_ok hb9 (by omega) (by rw [← hscan_eq, hres])
    · rename_i hhi
      have hle_acc' : acc + (offsBytes.getD idx 0#8).toNat ≤ delta := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits] at hhi
        omega
      refine wpBlockTerm_enter_erased (A := arm64V4Arch) hb8 ?_
      simp only [v4Blk8, cfLookupSlow_l2, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      wp_erased_steps
      have hidx1_bv : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) :=
        bv64_ofNat_add idx 1
      rw [hidx1_bv]
      cases hne : (BitVec.ofNat 64 (endIdx - 1) != BitVec.ofNat 64 (idx + 1))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hidx1_eq : endIdx - 1 = idx + 1 :=
          bv64_ofNat_eq_of_ne_false (by omega) (by omega) hne
        have hrem'0 : rem' = 0 := by omega
        subst hrem'0
        have hstep := skipScan_step_cont (offsBytes := offsBytes)
          (rem := 1) (by omega) (by omega : ¬(delta < acc + (offsBytes.getD idx 0#8).toNat))
        rw [Nat.sub_self, skipScan_zero] at hstep
        exact skipScan_v4_blk9_ok hb9 (by omega) (by rw [← hscan_eq, hstep])
      · simp only [↓reduceIte]
        have hidx1_ne : endIdx - 1 ≠ idx + 1 :=
          (bv64_ofNat_ne_iff (by omega) (by omega)).mp hne
        have hstep := skipScan_step_cont (offsBytes := offsBytes)
          (rem := rem' + 1) (by omega) (by omega : ¬(delta < acc + (offsBytes.getD idx 0#8).toNat))
        simp only [Nat.add_sub_cancel] at hstep
        rw [← hStEq]
        exact ih (by omega) (idx + 1) (acc + (offsBytes.getD idx 0#8).toNat)
          (by omega) (by omega) hle_acc' (by rw [← hstep, hscan_eq])

private theorem skipScan_v4_blk6_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {offsPtr a0 : BitVec 64} {c : BitVec 32} {offsBytes : List (BitVec 8)}
    {baseCp startIdx endIdx : Nat} {target : Bool}
    (hsym1 : envCtx.symAddr 1 = offsPtr)
    (hb6 : fn.blocks[6]? = some v4Blk6)
    (hb7 : fn.blocks[7]? = some v4Blk7)
    (hb8 : fn.blocks[8]? = some v4Blk8)
    (hb9 : fn.blocks[9]? = some v4Blk9)
    (hx0 : a0.truncate 32 = c)
    (hc : c.toNat ≤ 0x10FFFF)
    (hrem_pos : startIdx < endIdx - 1)
    (hend_le : endIdx ≤ offsBytes.length)
    (hend_lt : endIdx < 4096)
    (hbase_le : baseCp ≤ c.toNat)
    (htarget : skipScan offsBytes (c.toNat - baseCp) (endIdx - 1 - startIdx) startIdx 0 = target) :
    ptsTo offsPtr .discarded offsBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
        (lookupRetPost target) tailPost onExit 6
        [.int .w64 a0,
         .int .w64 (BitVec.ofNat 64 startIdx),
         .int .w64 (BitVec.ofNat 64 endIdx),
         .int .w64 (BitVec.ofNat 64 baseCp)] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) hb6 ?_
  simp only [v4Blk6, cfLookupSlow_l2, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]
  wp_erased_steps
  dsimp only [W.bits, arm64V4Arch]
  rw [hsym1]
  have hsub_bv : (a0.truncate 32 - (BitVec.ofNat 64 baseCp).truncate 32).zeroExtend 64 =
      BitVec.ofNat 64 (c.toNat - baseCp) := by
    rw [hx0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hendm1_bv : BitVec.ofNat 64 endIdx - 1#64 = BitVec.ofNat 64 (endIdx - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hsub_bv, hendm1_bv]
  exact skipScan_v4_blk7_loop hb7 hb8 hb9 (by omega) hend_le hend_lt
    (endIdx - 1 - startIdx) (by omega) startIdx 0 rfl hrem_pos (Nat.zero_le _) htarget

/-- Generic ProofLib V4 proof of block 5 (loads previous run word at `k - 1` and dispatches to
    block 9 or block 6), shared by all four Unicode `lookup_slow` proofs. -/
theorem skipScan_v4_blk5_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {runsPtr offsPtr a0 : BitVec 64} {c : BitVec 32}
    {runsBytes offsBytes : List (BitVec 8)}
    {k endIdx : Nat} {target : Bool}
    (hsym1 : envCtx.symAddr 1 = offsPtr)
    (hb5 : fn.blocks[5]? = some v4Blk5)
    (hb6 : fn.blocks[6]? = some v4Blk6)
    (hb7 : fn.blocks[7]? = some v4Blk7)
    (hb8 : fn.blocks[8]? = some v4Blk8)
    (hb9 : fn.blocks[9]? = some v4Blk9)
    (hx0 : a0.truncate 32 = c)
    (hc : c.toNat ≤ 0x10FFFF)
    (hk_pos : 0 < k) (hk_lt_1024 : k < 1024)
    (hruns_len : 4 * k ≤ runsBytes.length)
    (hstart_lt : runOff runsBytes k < endIdx)
    (hend_le : endIdx ≤ offsBytes.length)
    (hend_lt : endIdx < 4096)
    (hbase_le : runCp runsBytes (k - 1) ≤ c.toNat)
    (htarget : skipScan offsBytes (c.toNat - runCp runsBytes (k - 1))
        (endIdx - 1 - runOff runsBytes k) (runOff runsBytes k) 0 = target) :
    (ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
        (lookupRetPost target) tailPost onExit 5
        [.int .w64 a0,
         .int .w64 (BitVec.ofNat 64 (runOff runsBytes k)),
         .int .w64 (BitVec.ofNat 64 endIdx),
         .int .w64 (runsPtr + BitVec.ofNat 64 (4 * k))] := by
  refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap runsPtr .discarded runsBytes)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNwRuns => ?_)
  let st := memState2 ⟨.immut .discarded, ⟨runsPtr, runsBytes.length⟩⟩ runsBytes
    ⟨.immut .discarded, ⟨offsPtr, offsBytes.length⟩⟩ offsBytes
  have hStEq : (ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes) =
      Shallow.interp (L := arm64V4Arch.logic) st ∗ emp := by
    rw [skipScan_memState2_interp, sepConj_emp]
  rw [hStEq]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) hb5 ?_
  simp only [v4Blk5, cfLookupSlow_l2, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]
  wp_erased_pure
  have haddr_prev :
      runsPtr + BitVec.ofNat 64 (4 * k) + 0xfffffffffffffffc#64 =
        runsPtr + BitVec.ofNat 64 (4 * (k - 1)) := by
    have h4 : (0xfffffffffffffffc#64 : BitVec 64) = -4#64 := by decide
    rw [h4, BitVec.add_assoc]
    refine congrArg (runsPtr + ·) ?_
    have hk' : 4 * k = 4 * (k - 1) + 4 := by omega
    rw [hk', BitVec.ofNat_add, BitVec.add_assoc]
    have h0 : BitVec.ofNat 64 4 + (-4#64) = 0#64 := by decide
    rw [h0, BitVec.add_zero]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (k - 1))
    rfl hNwRuns (skipScan_memState2_wellSized _ _ _ _)
    (by exact haddr_prev) (by simp only [MemW.bytes]; omega) ?_
  rw [skipScan_loadVal_w32_runs _ _ _ _ (k - 1) (by omega)]
  wp_erased_steps
  cases hzero : (BitVec.ofNat 64 endIdx + ~~~BitVec.ofNat 64 (runOff runsBytes k) == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne0 : endIdx - 1 - runOff runsBytes k ≠ 0 := by
      have hne_bv : BitVec.ofNat 64 endIdx + ~~~BitVec.ofNat 64 (runOff runsBytes k) ≠ 0#64 :=
        beq_eq_false_iff_ne.mp hzero
      intro h0
      exact hne_bv ((bv64_add_not_eq_zero_iff (runOff runsBytes k) endIdx
        (by omega) (by omega) hstart_lt).mpr h0)
    have hbase_bv : (runWord runsBytes (k - 1) &&& 0x1fffff#32).zeroExtend 64 =
        BitVec.ofNat 64 (runCp runsBytes (k - 1)) := by
      dsimp only [runCp]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [hbase_bv, ← hStEq]
    refine Entails.trans (sepConj_mono (affine_elim _) (Entails.refl _)) ?_
    rw [emp_sepConj]
    exact skipScan_v4_blk6_ok hsym1 hb6 hb7 hb8 hb9 hx0 hc (by omega) hend_le hend_lt hbase_le htarget
  · simp only [↓reduceIte]
    have h0 : endIdx - 1 - runOff runsBytes k = 0 :=
      (bv64_add_not_eq_zero_iff (runOff runsBytes k) endIdx (by omega) (by omega) hstart_lt).mp
        (beq_iff_eq.mp hzero)
    rw [h0, skipScan_zero] at htarget
    exact skipScan_v4_blk9_ok hb9 (by omega) htarget

/-- Generic ProofLib V4 proof of blocks 1..3 (when `k + 1 < n`), shared by all four Unicode
    `lookup_slow` proofs. -/
theorem skipScan_v4_blk1_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {runsPtr offsPtr a0 : BitVec 64} {c : BitVec 32}
    {runsBytes offsBytes : List (BitVec 8)}
    {k : Nat} {target : Bool}
    (hsym1 : envCtx.symAddr 1 = offsPtr)
    (hb1 : fn.blocks[1]? = some v4Blk1)
    (hb2 : fn.blocks[2]? = some v4Blk2)
    (hb3 : fn.blocks[3]? = some v4Blk3)
    (hb5 : fn.blocks[5]? = some v4Blk5)
    (hb6 : fn.blocks[6]? = some v4Blk6)
    (hb7 : fn.blocks[7]? = some v4Blk7)
    (hb8 : fn.blocks[8]? = some v4Blk8)
    (hb9 : fn.blocks[9]? = some v4Blk9)
    (hx0 : a0.truncate 32 = c)
    (hc : c.toNat ≤ 0x10FFFF)
    (hk_lt_1024 : k < 1024)
    (hruns_len : 4 * (k + 2) ≤ runsBytes.length)
    (hoff_step : runOff runsBytes k < runOff runsBytes (k + 1))
    (hoff_next_le : runOff runsBytes (k + 1) ≤ offsBytes.length)
    (hoff_next_lt : runOff runsBytes (k + 1) < 4096)
    (hprev : 0 < k → runCp runsBytes (k - 1) ≤ c.toNat)
    (htarget : skipScan offsBytes (c.toNat - if k = 0 then 0 else runCp runsBytes (k - 1))
        (runOff runsBytes (k + 1) - 1 - runOff runsBytes k) (runOff runsBytes k) 0 = target) :
    (ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
        (lookupRetPost target) tailPost onExit 1
        [.int .w64 a0,
         .int .w64 (BitVec.ofNat 64 (runOff runsBytes k)),
         .int .w64 (runsPtr + BitVec.ofNat 64 (4 * k)),
         .int .w64 (BitVec.ofNat 64 k)] := by
  refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap runsPtr .discarded runsBytes)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNwRuns => ?_)
  let st := memState2 ⟨.immut .discarded, ⟨runsPtr, runsBytes.length⟩⟩ runsBytes
    ⟨.immut .discarded, ⟨offsPtr, offsBytes.length⟩⟩ offsBytes
  have hStEq : (ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes) =
      Shallow.interp (L := arm64V4Arch.logic) st ∗ emp := by
    rw [skipScan_memState2_interp, sepConj_emp]
  rw [hStEq]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) hb1 ?_
  simp only [v4Blk1, cfLookupSlow_l2, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]
  wp_erased_pure
  have haddr_next :
      runsPtr + BitVec.ofNat 64 (4 * k) + 4#64 = runsPtr + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [BitVec.add_assoc, bv64_ofNat_add]
    refine congrArg (runsPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 4 * (k + 1))
    rfl hNwRuns (skipScan_memState2_wellSized _ _ _ _)
    (by exact haddr_next) (by simp only [MemW.bytes]; omega) ?_
  rw [skipScan_loadVal_w32_runs _ _ _ _ (k + 1) (by omega)]
  wp_erased_steps
  rw [zext_lsr21_eq_runOff]
  cases hk_nz : (BitVec.ofNat 64 k != 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hk0 : k = 0 := by
      have := bne_eq_false_iff_eq.mp hk_nz
      simp only [BitVec.toNat_eq, BitVec.toNat_ofNat] at this
      omega
    subst hk0
    simp only [↓reduceIte, Nat.sub_zero, Nat.zero_add] at htarget ⊢
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) hb2 ?_
    simp only [v4Blk2, cfLookupSlow_l2, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    wp_erased_steps
    cases hne : (BitVec.ofNat 64 (runOff runsBytes 1) + ~~~BitVec.ofNat 64 (runOff runsBytes 0) != 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : runOff runsBytes 1 - 1 - runOff runsBytes 0 = 0 :=
        (bv64_add_not_eq_zero_iff (runOff runsBytes 0) (runOff runsBytes 1)
          (by omega) (by omega) hoff_step).mp (bne_eq_false_iff_eq.mp hne)
      rw [h0, skipScan_zero] at htarget
      refine wpBlockTerm_enter_erased (A := arm64V4Arch) hb3 ?_
      simp only [v4Blk3, cfLookupSlow_l2, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      wp_erased_steps
      exact skipScan_v4_blk9_ok hb9 (by omega) htarget
    · simp only [↓reduceIte]
      have hne0 : runOff runsBytes 1 - 1 - runOff runsBytes 0 ≠ 0 := by
        intro h0
        exact (bne_iff_ne.mp hne) ((bv64_add_not_eq_zero_iff (runOff runsBytes 0) (runOff runsBytes 1)
          (by omega) (by omega) hoff_step).mpr h0)
      rw [← hStEq]
      refine Entails.trans (sepConj_mono (affine_elim _) (Entails.refl _)) ?_
      rw [emp_sepConj]
      exact skipScan_v4_blk6_ok hsym1 hb6 hb7 hb8 hb9 hx0 hc (by omega) hoff_next_le hoff_next_lt
        (Nat.zero_le _) (by simpa [Nat.sub_zero] using htarget)
  · simp only [↓reduceIte]
    have hk_pos : 0 < k := by
      have := bne_iff_ne.mp hk_nz
      simp only [ne_eq, BitVec.toNat_eq, BitVec.toNat_ofNat] at this
      omega
    have hne0 : k ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at htarget
    rw [← hStEq]
    exact skipScan_v4_blk5_ok hsym1 hb5 hb6 hb7 hb8 hb9 hx0 hc hk_pos hk_lt_1024 (by omega)
      hoff_step hoff_next_le hoff_next_lt (hprev hk_pos) htarget

/-- Lift a `wpBlockTerm` entry proof for any Unicode `lookup_slow` `V4Fn` directly to `FnSpecAt`
    for its `.fn1` `CallSpec`, keeping `ptsTo` for `SHORT_OFFSET_RUNS` and `OFFSETS` in the
    persistent context `ctx`. -/
theorem lookupSlow_fnSpecAt_of_v4
    {onExit : ProcessOutcome → Prop} {entry runsPtr offsPtr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {fn : V4Fn}
    {runsBytes offsBytes : List (BitVec 8)}
    {c : BitVec 32} {target : Bool}
    (hAlloc : fn.allocas = [])
    (hEntry : fn.entry = 0)
    (hRuns : ctx ⊢ ptsTo runsPtr .discarded runsBytes)
    (hOffs : ctx ⊢ ptsTo offsPtr .discarded offsBytes)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc1_1 0 .sysv fn)
    (hWp : ∀ (tp : BitVec 64) (a0 : BitVec 64) (ab : AllocaId → BitVec 64),
      a0.truncate 32 = c → c.toNat ≤ 0x10FFFF →
      (ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (lookupRetPost target) (lookupRetPost target) (fun out _ => onExit out) 0
          [.int .w64 a0]) :
    ctx ⊢ FnSpecAt onExit entry
      (.fn1 (stackNeed := 0)
        (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
        (post := fun _ ret => ⌜ret = if target then 1#64 else 0#64⌝)) := by
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args => match args with
        | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝ ∗
            ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes
        | _ => ⌜False⌝
      post := fun _ rets => match rets with
        | [.int .w64 ret] => ⌜ret = if target then 1#64 else 0#64⌝
        | _ => ⌜False⌝ }
  have hNoPre : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by
    dsimp only [v4Spec]; split <;> infer_instance
  have hNoPost : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun args rets => by
    dsimp only [v4Spec]; split <;> infer_instance
  have hFn := @fnSpecAt_of_v4_tpidr onExit entry ctx _ envCtx cc1_1 0 .sysv fn v4Spec
    (CallSig.c 1 1 0 .sysv) hNoPre hNoPost (callConvToCallSig?_cc1_1 0 .sysv) hLower (by
      intro tp args ab
      rcases args with _ | ⟨v, _ | _⟩
      · dsimp only [v4Spec]
        exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
          (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
      · cases v with
        | int w a0 =>
          cases w with
          | w64 =>
            simp only [v4Spec, allocaRes, hAlloc, allocaResAux, sepConj_emp, wpFnTerm, hEntry]
            exact pure_sepConj_elim_left (fun (h : a0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF) =>
              hWp tp a0 ab h.1 h.2)
          | _ =>
            dsimp only [v4Spec]
            exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
              (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
        | _ =>
          dsimp only [v4Spec]
          exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
            (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
      · simp only [v4Spec]
        exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
          (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim))
  have hAbi := abiCallOk_of_fnSpecAt hFn
  refine fnSpecAt_of_abiCallOk ?_
  intro rb cap hsp hcap
  have hstep := hAbi rb cap hsp hcap
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hstep)
  · intro pc'
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' => ?_)
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) ?_))
    change ⌜rb'.x0 = if target = true then 1#64 else 0#64⌝ ⊢
      ⌜rb'.x0 = if target = true then 1#64 else 0#64⌝
    exact Entails.refl _
  · have hCtxTables : ctx ⊢ (ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes) :=
      Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hRuns hOffs)
    change (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ⌜rb.x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝ ∗
          ptsTo runsPtr .discarded runsBytes ∗ ptsTo offsPtr .discarded offsBytes))
    refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) (Entails.refl _)) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono (Entails.refl _) hCtxTables) (Entails.refl _)) ?_
    exact Entails.of_eq (by sep_perm)

end SkipSearch

end VerifiedLibraries.RustStd

end
