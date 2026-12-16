/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64V4

/-!
# `core::fmt::num::imp::_fmt_inner` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64`)

Verifies `<u64 as core::fmt::num::imp::DisplayInt>::_fmt_inner` (`@[fn_spec]`) via ProofLib V4
`Shallow`: formats `v` into the suffix of a 20-byte scratch buffer `[bufPtr, bufPtr + 20)`,
returning `20 - digits.length` in `x0`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-- AAPCS64 contract for `core::fmt::num::imp::_fmt_inner` on a 20-byte scratch buffer. -/
@[expose] def fmtInnerU64Spec (v bufPtr : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = v ∧ rb.x1 = bufPtr ∧ rb.x2 = 20#64 ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗ ptsToUninit bufPtr 20
  post := fun _ rb' =>
    let digits := formatDecimalNat v.toNat; let off := 20 - digits.length
    ⌜rb'.x0 = BitVec.ofNat 64 off⌝ ∗ ptsToUninit bufPtr off ∗ ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits

#derive_abi_frames fmtInnerU64Spec

/-! ## Shallow LUT Memory Model & Pure BitVec Helpers -/

private abbrev decLutAtom : ObjDataAtom :=
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

private theorem lut_atom_bytes_eq : decLutAtom.bytes = Pure.decDigitsLut := by decide +kernel

private theorem decDigitsLut_take1_even {k : Nat} (hk : k < 100) :
    (Pure.decDigitsLut.drop (2 * k)).take 1 = [Pure.digitAscii (k / 10)] := by
  simpa [List.take_take] using congrArg (List.take 1) (Pure.decDigitsLut_pair hk)

private theorem decDigitsLut_take1_odd {k : Nat} (hk : k < 100) :
    (Pure.decDigitsLut.drop (2 * k + 1)).take 1 = [Pure.digitAscii (k % 10)] := by
  revert hk; suffices ∀ j : Fin 100, (Pure.decDigitsLut.drop (2 * j.val + 1)).take 1 = [Pure.digitAscii (j.val % 10)] by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

private def decLutMem (pl : LinkPlacement) : MemState :=
  memStateSingleImmut .discarded (pl.atomAddr decLutAtom.id) Pure.decDigitsLut

private theorem decLutMem_wellSized (pl : LinkPlacement) : (decLutMem pl).WellSized :=
  memStateSingleImmut_wellSized .discarded (pl.atomAddr decLutAtom.id) Pure.decDigitsLut

private theorem decLutMem_load_pair (pl : LinkPlacement) {k : Nat} (hk : k < 100) :
    (decLutMem pl).loadVal .w16 ⟨0, 2 * k, 2⟩ = Val.decodeLE .w16 (Pure.twoDigitsAscii k) := by
  have hr : (decLutMem pl).readSlice ⟨0, 2 * k, 2⟩ = Pure.twoDigitsAscii k := by
    change (Pure.decDigitsLut.drop (2 * k)).take 2 = Pure.twoDigitsAscii k
    exact Pure.decDigitsLut_pair hk
  simp [MemState.loadVal, hr]

private theorem decLutMem_load_even (pl : LinkPlacement) {k : Nat} (hk : k < 100) :
    (decLutMem pl).loadVal .w8 ⟨0, 2 * k, 1⟩ = .int .w8 (Pure.digitAscii (k / 10)) := by
  refine loadVal_w8_eq ?_
  change (Pure.decDigitsLut.drop (2 * k)).take 1 = [Pure.digitAscii (k / 10)]
  exact decDigitsLut_take1_even hk

private theorem decLutMem_load_odd (pl : LinkPlacement) {k : Nat} (hk : k < 100) :
    (decLutMem pl).loadVal .w8 ⟨0, 2 * k + 1, 1⟩ = .int .w8 (Pure.digitAscii (k % 10)) := by
  refine loadVal_w8_eq ?_
  change (Pure.decDigitsLut.drop (2 * k + 1)).take 1 = [Pure.digitAscii (k % 10)]
  exact decDigitsLut_take1_odd hk

private theorem bv64_sub_nat {a b : Nat} (hb : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [show a = (a - b) + b by omega]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem truncate32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 from by decide, Nat.mod_mul_right_mod]

private theorem zeroExtend64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; have hn64 : n < 2 ^ 64 := by omega
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]

private theorem truncate16_ofNat32 (n : Nat) :
    BitVec.truncate 16 (BitVec.ofNat 32 n) = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 ^ 32 : Nat) = 2 ^ 16 * 2 ^ 16 from by decide, Nat.mod_mul_right_mod]

private theorem zeroExtend64_ofNat16 {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; have hn64 : n < 2 ^ 64 := by omega
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]

private theorem shl1_ofNat64 {k : Nat} (hk : k < 100) :
    (BitVec.ofNat 64 k) <<< 1 = BitVec.ofNat 64 (2 * k) := by
  revert hk; suffices ∀ j : Fin 100, (BitVec.ofNat 64 j.val) <<< 1 = BitVec.ofNat 64 (2 * j.val) by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

private theorem and_15_shl1 {q : Nat} (hq : q < 10) :
    (BitVec.ofNat 64 q &&& 15#64) <<< 1 = BitVec.ofNat 64 (2 * q) := by
  revert hq; suffices ∀ j : Fin 10, (BitVec.ofNat 64 j.val &&& 15#64) <<< 1 = BitVec.ofNat 64 (2 * j.val) by
    intro hq; exact this ⟨q, hq⟩
  decide +kernel

private theorem and_ffff_shl1 {k : Nat} (hk : k < 100) :
    (BitVec.ofNat 64 k &&& 0xffff#64) <<< 1 = BitVec.ofNat 64 (2 * k) := by
  revert hk; suffices ∀ j : Fin 100, (BitVec.ofNat 64 j.val &&& 0xffff#64) <<< 1 = BitVec.ofNat 64 (2 * j.val) by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

private theorem ule200_or1_false {k : Nat} (hk : k < 100) :
    (200#64 : BitVec 64).ule (BitVec.ofNat 64 (2 * k) ||| 1#64) = false := by
  revert hk
  suffices ∀ j : Fin 100, (200#64 : BitVec 64).ule (BitVec.ofNat 64 (2 * j.val) ||| 1#64) = false by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

private theorem umulh_lsr11_div10000 {n : Nat} (hn : n < 2 ^ 64) :
    (((BitVec.ofNat 64 n).zeroExtend 128 * (0x346dc5d63886594b#64 : BitVec 64).zeroExtend 128) >>> 64).truncate 64 >>> 11 =
      BitVec.ofNat 64 (n / 10000) := by
  apply BitVec.eq_of_toNat_eq
  have hm_lt : n * 0x346dc5d63886594b < 2 ^ 128 := by omega
  have hq_lt : (n * 0x346dc5d63886594b) / 2 ^ 64 < 2 ^ 64 := by omega
  have hres_lt : n / 10000 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      show ((0x346dc5d63886594b#64 : BitVec 64).zeroExtend 128).toNat = 0x346dc5d63886594b from rfl,
      Nat.mod_eq_of_lt hm_lt, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hq_lt, Pure.div_10000_magic hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hres_lt]

private theorem div100_chain_w32 {r : Nat} (hr : r < 10000) :
    (((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 =
      BitVec.ofNat 32 (r / 100) := by
  have hr32 : r < 2 ^ 32 := by omega
  have hq4 : r / 4 < 16384 := by omega
  have hm_lt : (r / 4) * 5243 < 2 ^ 32 := by omega
  have h1 : ((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) = BitVec.ofNat 32 (r / 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr32]
    change (r >>> 2) &&& 16383 = (r / 4) % 4294967296
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 from rfl, show (16383 : Nat) = 2 ^ 14 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hq4, Nat.mod_eq_of_lt (by omega)]
  rw [h1]; apply BitVec.eq_of_toNat_eq; have hq4_32 : r / 4 < 2 ^ 32 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq4_32,
      show (5243#32 : BitVec 32).toNat = 5243 from rfl, Nat.mod_eq_of_lt hm_lt,
      Nat.shiftRight_eq_div_pow, show 2 ^ 17 = 131072 from rfl, Pure.div_100_magic hr,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem mod100_msub_w32 (r : Nat) :
    BitVec.ofNat 32 r - BitVec.ofNat 32 (r / 100) * 100#32 = BitVec.ofNat 32 (r % 100) := by
  conv => lhs; arg 1; rw [show r = (r / 100) * 100 + r % 100 by omega]
  change BitVec.ofNat 32 ((r / 100) * 100 + r % 100) - BitVec.ofNat 32 (r / 100) * BitVec.ofNat 32 100 = _
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem mod10000_msub_w32 (n : Nat) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 (n % 10000) := by
  conv => lhs; arg 1; rw [show n = (n / 10000) * 10000 + n % 10000 by omega]
  change BitVec.ofNat 32 ((n / 10000) * 10000 + n % 10000) -
      BitVec.ofNat 32 (n / 10000) * BitVec.ofNat 32 10000 = _
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_add_ofNat_step (base : BitVec 64) {a b : Nat} (hab : a + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := by omega
  have hb : b < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hab]

private theorem ptsTo_merge_suffix (base : BitVec 64) {off : Nat} (bs1 bs2 : List (BitVec 8))
    (hbnd : off + bs1.length + bs2.length < 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full bs1 ∗
      ptsTo (base + BitVec.ofNat 64 (off + bs1.length)) .full bs2) =
    ptsTo (base + BitVec.ofNat 64 off) .full (bs1 ++ bs2) := by
  rw [← bv64_add_ofNat_step base (by omega : off + bs1.length < 2 ^ 64),
      ← ptsTo_append (by omega : bs1.length + bs2.length ≤ 2 ^ 64)]

private theorem bv64_add20_sub20 (x : BitVec 64) : 20#64 + (x - 20#64) = x := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

private theorem bv64_sub20_sub4 {pos : Nat} (hlo : 4 ≤ pos) (hhi : pos ≤ 20) :
    (BitVec.ofNat 64 pos - 20#64) - 4#64 = BitVec.ofNat 64 (pos - 4) - 20#64 := by
  rw [← bv64_sub_nat hlo (by omega : pos < 2 ^ 64)]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem bv64_slot_sub4 (base : BitVec 64) {pos : Nat} (hlo : 4 ≤ pos) (hhi : pos ≤ 20) :
    (base + BitVec.ofNat 64 pos - 22#64) - 4#64 = base + BitVec.ofNat 64 (pos - 4) - 22#64 := by
  have hstep := bv64_add_ofNat_step base (a := pos - 4) (b := 4) (by omega)
  rw [show (pos - 4) + 4 = pos by omega] at hstep
  rw [← hstep]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem bv64_slot_add20 (base : BitVec 64) {pos : Nat} (hlo : 4 ≤ pos) (hhi : pos ≤ 20) :
    (base + BitVec.ofNat 64 pos - 22#64) + 20#64 = (base + BitVec.ofNat 64 (pos - 4)) + 2#64 := by
  have hstep := bv64_add_ofNat_step base (a := pos - 4) (b := 4) (by omega)
  rw [show (pos - 4) + 4 = pos by omega] at hstep
  rw [← hstep]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem bv64_slot_m2 (base : BitVec 64) {pos : Nat} :
    ((base + BitVec.ofNat 64 (pos - 4)) + 2#64) + 0xfffffffffffffffe#64 =
      base + BitVec.ofNat 64 (pos - 4) := by
  rw [BitVec.add_assoc]; simp

private theorem bv64_slot_m1 (base : BitVec 64) {pos : Nat} :
    ((base + BitVec.ofNat 64 (pos - 4)) + 2#64) + 0xffffffffffffffff#64 =
      (base + BitVec.ofNat 64 (pos - 4)) + 1#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_slot_p1 (base : BitVec 64) {pos : Nat} :
    ((base + BitVec.ofNat 64 (pos - 4)) + 2#64) + 1#64 =
      (base + BitVec.ofNat 64 (pos - 4)) + 3#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem ptsToUninit_split_four (base : BitVec 64) {pos : Nat} (hlo : 4 ≤ pos) (hhi : pos ≤ 20) :
    ptsToUninit base pos =
      (ptsToUninit base (pos - 4) ∗ ptsToUninit (base + BitVec.ofNat 64 (pos - 4)) 1 ∗
        ptsToUninit ((base + BitVec.ofNat 64 (pos - 4)) + 1#64) 1 ∗
        ptsToUninit ((base + BitVec.ofNat 64 (pos - 4)) + 2#64) 1 ∗
        ptsToUninit ((base + BitVec.ofNat 64 (pos - 4)) + 3#64) 1) := by
  let s0 := base + BitVec.ofNat 64 (pos - 4)
  have h0 : ptsToUninit base pos = (ptsToUninit base (pos - 4) ∗ ptsToUninit s0 4) := by
    (conv => lhs; rw [show pos = (pos - 4) + 4 by omega]); exact ptsToUninit_add (by omega)
  have h1 : ptsToUninit s0 4 = (ptsToUninit s0 1 ∗ ptsToUninit (s0 + 1#64) 3) :=
    ptsToUninit_add (m := 1) (n := 3) (by decide)
  have h2 : ptsToUninit (s0 + 1#64) 3 = (ptsToUninit (s0 + 1#64) 1 ∗ ptsToUninit (s0 + 2#64) 2) := by
    have h := ptsToUninit_add (addr := s0 + 1#64) (m := 1) (n := 2) (by decide)
    rwa [BitVec.add_assoc s0 1#64 1#64] at h
  have h3 : ptsToUninit (s0 + 2#64) 2 = (ptsToUninit (s0 + 2#64) 1 ∗ ptsToUninit (s0 + 3#64) 1) := by
    have h := ptsToUninit_add (addr := s0 + 2#64) (m := 1) (n := 1) (by decide)
    rwa [BitVec.add_assoc s0 2#64 1#64] at h
  rw [h0, h1, h2, h3]

private theorem ptsTo_merge_four (base : BitVec 64) {pos : Nat}
    (d0 d1 d2 d3 : BitVec 8) (suffixBs : List (BitVec 8))
    (hlo : 4 ≤ pos) (hbnd : pos + suffixBs.length ≤ 20) :
    (ptsTo (base + BitVec.ofNat 64 (pos - 4)) .full [d0] ∗
      ptsTo ((base + BitVec.ofNat 64 (pos - 4)) + 1#64) .full [d1] ∗
      ptsTo ((base + BitVec.ofNat 64 (pos - 4)) + 2#64) .full [d2] ∗
      ptsTo ((base + BitVec.ofNat 64 (pos - 4)) + 3#64) .full [d3] ∗
      ptsTo (base + BitVec.ofNat 64 pos) .full suffixBs) =
    ptsTo (base + BitVec.ofNat 64 (pos - 4)) .full ([d0, d1, d2, d3] ++ suffixBs) := by
  let s0 := base + BitVec.ofNat 64 (pos - 4)
  have m01 : (ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1]) = ptsTo s0 .full [d0, d1] :=
    (ptsTo_append (addr := s0) (dq := .full) (bs1 := [d0]) (bs2 := [d1]) (by simp)).symm
  have m012 : (ptsTo s0 .full [d0, d1] ∗ ptsTo (s0 + 2#64) .full [d2]) = ptsTo s0 .full [d0, d1, d2] :=
    (ptsTo_append (addr := s0) (dq := .full) (bs1 := [d0, d1]) (bs2 := [d2]) (by simp)).symm
  have m0123 : (ptsTo s0 .full [d0, d1, d2] ∗ ptsTo (s0 + 3#64) .full [d3]) = ptsTo s0 .full [d0, d1, d2, d3] :=
    (ptsTo_append (addr := s0) (dq := .full) (bs1 := [d0, d1, d2]) (bs2 := [d3]) (by simp)).symm
  have msuf := ptsTo_merge_suffix base (off := pos - 4) [d0, d1, d2, d3] suffixBs (by simp; omega)
  rw [show (pos - 4) + ([d0, d1, d2, d3] : List (BitVec 8)).length = pos by simp; omega] at msuf
  calc
    (ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1] ∗ ptsTo (s0 + 2#64) .full [d2] ∗
        ptsTo (s0 + 3#64) .full [d3] ∗ ptsTo (base + BitVec.ofNat 64 pos) .full suffixBs)
      = ((((ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1]) ∗ ptsTo (s0 + 2#64) .full [d2]) ∗
          ptsTo (s0 + 3#64) .full [d3]) ∗ ptsTo (base + BitVec.ofNat 64 pos) .full suffixBs) := by ac_rfl
    _ = ptsTo s0 .full ([d0, d1, d2, d3] ++ suffixBs) := by rw [m01, m012, m0123, msuf]

private theorem formatDecimalNat_twoDigits {n : Nat} (hn : 10 ≤ n) :
    formatDecimalNat n =
      (if n / 100 = 0 then [] else formatDecimalNat (n / 100)) ++ Pure.twoDigitsAscii (n % 100) := by
  have h1 := Pure.formatDecimalNat_ge_10 hn
  by_cases h100 : n / 10 < 10
  · have hq0 : n / 100 = 0 := by omega
    rw [h1, Pure.formatDecimalNat_lt_10 h100]
    simp only [hq0, ↓reduceIte, List.nil_append, Pure.twoDigitsAscii]
    have hm : n % 100 = n := Nat.mod_eq_of_lt (by omega)
    rw [hm]; rfl
  · have h2 := Pure.formatDecimalNat_ge_10 (show 10 ≤ n / 10 by omega)
    have hq_ne : n / 100 ≠ 0 := by omega
    rw [h1, h2]
    simp only [hq_ne, ↓reduceIte, Pure.twoDigitsAscii, List.append_assoc]
    have hd1 : (n / 10) / 10 = n / 100 := by omega
    have hd2 : (n / 10) % 10 = (n % 100) / 10 := by omega
    have hd3 : n % 10 = (n % 100) % 10 := by omega
    rw [hd1, hd2, hd3]; rfl

private theorem fmtInner_post_intro {v bufPtr : BitVec 64} {ab : AllocaId → BitVec 64}
    {off : Nat} (hoff : off = 20 - (formatDecimalNat v.toNat).length) :
    (ptsToUninit bufPtr off ∗ ptsTo (bufPtr + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat)) ⊢
      |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
        (let digits := formatDecimalNat v.toNat
         let off' := 20 - digits.length
         ⌜[Val.int .w64 (BitVec.ofNat 64 off)] = [Val.int .w64 (BitVec.ofNat 64 off')]⌝ ∗
         ptsToUninit bufPtr off' ∗
         ptsTo (bufPtr + BitVec.ofNat 64 off') .full digits)) := by
  subst hoff
  refine Entails.trans ?_ (bupd_intro _)
  change _ ⊢ emp ∗ _
  rw [emp_sepConj]
  exact pure_sepConj_intro_left rfl (Entails.refl _)

private theorem wpOps_store_uninit_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (ptsTo a .full (Val.encodeLE w (envGet env valVar)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit a w.bytes ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  wpOps_store_uninit_erased (A := arm64V4Arch) hAddr hCont

/-! ## Shallow Block Lemmas for `fmtInnerU64_l2` -/

private theorem fmtInner_blk13_ok {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (v bufPtr : BitVec 64) (off : Nat)
    (hoff : off = 20 - (formatDecimalNat v.toNat).length) :
    (ptsToUninit bufPtr off ∗ ptsTo (bufPtr + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab
        (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
          (let digits := formatDecimalNat v.toNat
           let off := 20 - digits.length
           ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
           ptsToUninit bufPtr off ∗
           ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
        (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
          (let digits := formatDecimalNat v.toNat
           let off := 20 - digits.length
           ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
           ptsToUninit bufPtr off ∗
           ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
        (fun out _ => onExit out) 13 [.int .w64 (BitVec.ofNat 64 off)] := by
  wp_erased_steps
  rw [BitVec.zero_or]
  exact fmtInner_post_intro hoff

private theorem fmtInner_blk14_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (v bufPtr : BitVec 64) (n pos : Nat) (suffixBs : List (BitVec 8))
    (hLutNw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hpos : 1 ≤ pos) (hpos20 : pos ≤ 20) (hn : n < 10)
    (hfmt : Pure.digitAscii n :: suffixBs = formatDecimalNat v.toNat)
    (hsum : pos + suffixBs.length = 20) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
      { mem := decLutMem pl
        user := ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs } ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab
        (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
          (let digits := formatDecimalNat v.toNat
           let off := 20 - digits.length
           ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
           ptsToUninit bufPtr off ∗
           ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
        (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
          (let digits := formatDecimalNat v.toNat
           let off := 20 - digits.length
           ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
           ptsToUninit bufPtr off ∗
           ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
        (fun out _ => onExit out) 14
        [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 pos),
         .int .w64 (pl.atomAddr decLutAtom.id), .int .w64 (BitVec.ofNat 64 n)] := by
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs }
  have hWs0 : (decLutMem pl).WellSized := decLutMem_wellSized pl
  wp_erased_steps
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * n + 1) rfl hLutNw hWs0
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      rw [and_15_shl1 hn]
      exact bv64_add_ofNat_step (pl.atomAddr decLutAtom.id) (a := 2 * n) (b := 1) (by omega))
    (by change (2 * n + 1) + 1 ≤ 200; omega) ?_
  rw [decLutMem_load_odd pl (by omega : n < 100), Nat.mod_eq_of_lt hn]
  wp_erased_steps
  have hpos_sub : BitVec.ofNat 64 pos - 1#64 = BitVec.ofNat 64 (pos - 1) :=
    bv64_sub_nat hpos (by omega)
  have hsplit : ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - 1) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 1)) 1) := by
    (conv => lhs; rw [show pos = (pos - 1) + 1 by omega]); exact ptsToUninit_add (by omega)
  refine Entails.trans (Q := ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 1)) 1 ∗
      (ptsToUninit bufPtr (pos - 1) ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs))
    (by
      change (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
        (ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs)) ∗ emp ⊢ _
      rw [hsplit]
      refine Entails.trans (sepConj_elim_left _ emp) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      sep_perm) ?_
  refine wpOps_store_uninit_arm64 (w := .w8)
    (a := bufPtr + BitVec.ofNat 64 (pos - 1)) ?_ ?_
  · change bufPtr + (BitVec.ofNat 64 pos - 1#64) = _; rw [hpos_sub]
  wp_erased_steps
  rw [hpos_sub]
  have hmerge := ptsTo_merge_suffix bufPtr (off := pos - 1) [Pure.digitAscii n] suffixBs (by simp; omega)
  rw [show (pos - 1) + ([Pure.digitAscii n] : List (BitVec 8)).length = pos by simp; omega] at hmerge
  have hoff : pos - 1 = 20 - (formatDecimalNat v.toNat).length := by
    have hlen := congrArg List.length hfmt; simp at hlen; omega
  change (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 1)) .full [Pure.digitAscii n] ∗
    ptsToUninit bufPtr (pos - 1) ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) ⊢ _
  refine Entails.trans ?_ (fmtInner_post_intro (v := v) (bufPtr := bufPtr) (ab := ab) hoff)
  simp only [List.cons_append, List.nil_append] at hmerge
  rw [← hfmt, ← hmerge]
  sep_perm

private theorem fmtInner_blk11_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (v bufPtr : BitVec 64) (n pos : Nat) (suffixBs : List (BitVec 8))
    (hLutNw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hpos20 : pos ≤ 20) (hn : n < 10) (hsum : pos + suffixBs.length = 20)
    (hcases :
      (v = 0#64 ∧ n = 0 ∧ pos = 20 ∧ suffixBs = []) ∨
      (v ≠ 0#64 ∧ n = 0 ∧ suffixBs = formatDecimalNat v.toNat) ∨
      (v ≠ 0#64 ∧ 1 ≤ n ∧ Pure.digitAscii n :: suffixBs = formatDecimalNat v.toNat)) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
      { mem := decLutMem pl
        user := ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs } ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab
        (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
          (let digits := formatDecimalNat v.toNat
           let off := 20 - digits.length
           ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
           ptsToUninit bufPtr off ∗
           ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
        (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
          (let digits := formatDecimalNat v.toNat
           let off := 20 - digits.length
           ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
           ptsToUninit bufPtr off ∗
           ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
        (fun out _ => onExit out) 11
        [.int .w64 v, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 pos),
         .int .w64 (pl.atomAddr decLutAtom.id), .int .w64 (BitVec.ofNat 64 n)] := by
  wp_erased_steps
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hv_ne, rfl, hfmt⟩ | ⟨hv_ne, hn1, hfmt⟩
  · simp only [beq_self_eq_true, ↓reduceIte]
    exact fmtInner_blk14_ok 0#64 bufPtr 0 20 [] hLutNw (by omega) (by omega) (by omega) rfl rfl
  · have hbeq : (v == 0#64) = false := beq_false_of_ne hv_ne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (Q := ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs)
      (by
        change (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ _) ∗ emp ⊢ _
        exact Entails.trans (sepConj_elim_left _ emp) (sepConj_elim_right _ _)) ?_
    rw [hfmt]
    exact fmtInner_blk13_ok v bufPtr pos (by rw [← hfmt]; omega)
  · have hbeq : (v == 0#64) = false := beq_false_of_ne hv_ne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    have hbne : (BitVec.ofNat 64 n != 0#64) = true := by
      rw [bne_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      simp only [BitVec.toNat_ofNat] at ht; omega
    simp only [hbne, ↓reduceIte]
    have hpos1 : 1 ≤ pos := by
      have hlen := congrArg List.length hfmt
      have hle := (Pure.formatDecimalNat_u64_length v.isLt).2
      simp at hlen; omega
    exact fmtInner_blk14_ok v bufPtr n pos suffixBs hLutNw hpos1 hpos20 hn hfmt hsum

private theorem fmtInner_blk10_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (v bufPtr : BitVec 64) (n pos : Nat) (suffixBs : List (BitVec 8))
    (hLutNw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hn_lo : 10 ≤ n) (hn_hi : n < 1000) (hpos20 : pos ≤ 20)
    (hsum : pos + suffixBs.length = 20)
    (hfmt : formatDecimalNat n ++ suffixBs = formatDecimalNat v.toNat) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
      { mem := decLutMem pl
        user := ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs } ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab
        (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
          (let digits := formatDecimalNat v.toNat
           let off := 20 - digits.length
           ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
           ptsToUninit bufPtr off ∗
           ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
        (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
          (let digits := formatDecimalNat v.toNat
           let off := 20 - digits.length
           ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
           ptsToUninit bufPtr off ∗
           ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
        (fun out _ => onExit out) 10
        [.int .w64 v, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 pos),
         .int .w64 (pl.atomAddr decLutAtom.id), .int .w64 (BitVec.ofNat 64 n)] := by
  have hpos2 : 2 ≤ pos := by
    have hlen := congrArg List.length hfmt
    have hle := (Pure.formatDecimalNat_u64_length v.isLt).2
    have hfn := Pure.formatDecimalNat_ge_10 hn_lo
    have hge2 : 2 ≤ (formatDecimalNat n).length := by
      rw [hfn]; simp only [List.length_append, List.length_cons, List.length_nil]
      by_cases hq : n / 10 < 10
      · rw [Pure.formatDecimalNat_lt_10 hq]; simp
      · rw [Pure.formatDecimalNat_ge_10 (by omega)]; simp
    simp only [List.length_append] at hlen; omega
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs }
  have hWs0 : (decLutMem pl).WellSized := decLutMem_wellSized pl
  have hdiv : (((BitVec.ofNat 32 n >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 =
      BitVec.ofNat 32 (n / 100) := div100_chain_w32 (by omega)
  have hrem_lt : n % 100 < 100 := Nat.mod_lt n (by decide)
  have hq_eq : BitVec.zeroExtend 64 (BitVec.ofNat 32 (n / 100)) = BitVec.ofNat 64 (n / 100) :=
    zeroExtend64_ofNat32 (by omega)
  have hmod_eq : BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 100) * 100#32 = BitVec.ofNat 32 (n % 100) :=
    mod100_msub_w32 n
  have hrem64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (n % 100)) = BitVec.ofNat 64 (n % 100) :=
    zeroExtend64_ofNat32 (by omega)
  have hpos_sub : BitVec.ofNat 64 pos - 2#64 = BitVec.ofNat 64 (pos - 2) :=
    bv64_sub_nat hpos2 (by omega)
  wp_erased_steps
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * (n % 100)) rfl hLutNw hWs0
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      rw [truncate32_ofNat64, hdiv, hmod_eq, hrem64, and_ffff_shl1 hrem_lt])
    (by change 2 * (n % 100) + 2 ≤ 200; omega) ?_
  rw [decLutMem_load_pair pl hrem_lt]
  wp_erased_steps
  have hsplit : ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - 2) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 2)) 2) := by
    (conv => lhs; rw [show pos = (pos - 2) + 2 by omega]); exact ptsToUninit_add (by omega)
  refine Entails.trans (Q := ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 2)) 2 ∗
      (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
        ptsToUninit bufPtr (pos - 2) ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs))
    (by
      change (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
        (ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs)) ∗ emp ⊢ _
      rw [hsplit]; sep_perm) ?_
  refine wpOps_store_uninit_arm64 (w := .w16)
    (a := bufPtr + BitVec.ofNat 64 (pos - 2)) ?_ ?_
  · change bufPtr + (BitVec.ofNat 64 pos - 2#64) = _; rw [hpos_sub]
  wp_erased_steps
  have henc : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (n % 100))) =
      Pure.twoDigitsAscii (n % 100) := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
  have hmerge := ptsTo_merge_suffix bufPtr (off := pos - 2) (Pure.twoDigitsAscii (n % 100)) suffixBs
    (by simp [Pure.twoDigitsAscii_length]; omega)
  rw [show (pos - 2) + (Pure.twoDigitsAscii (n % 100)).length = pos by
      simp [Pure.twoDigitsAscii_length]; omega] at hmerge
  have hv_ne : v ≠ 0#64 := by
    intro h0; subst h0
    have hlen := congrArg List.length hfmt
    have hfn := formatDecimalNat_twoDigits hn_lo
    rw [hfn, Pure.formatDecimalNat_lt_10 (show (0#64 : BitVec 64).toNat < 10 by decide)] at hlen
    simp only [List.length_append, Pure.twoDigitsAscii_length, List.length_cons, List.length_nil] at hlen
    omega
  have hcases :
      (v = 0#64 ∧ n / 100 = 0 ∧ pos - 2 = 20 ∧ Pure.twoDigitsAscii (n % 100) ++ suffixBs = []) ∨
      (v ≠ 0#64 ∧ n / 100 = 0 ∧ Pure.twoDigitsAscii (n % 100) ++ suffixBs = formatDecimalNat v.toNat) ∨
      (v ≠ 0#64 ∧ 1 ≤ n / 100 ∧
        Pure.digitAscii (n / 100) :: (Pure.twoDigitsAscii (n % 100) ++ suffixBs) = formatDecimalNat v.toNat) := by
    by_cases hq0 : n / 100 = 0
    · right; left; refine ⟨hv_ne, hq0, ?_⟩
      have hfn := formatDecimalNat_twoDigits hn_lo
      simp only [hq0, ↓reduceIte, List.nil_append] at hfn; rw [← hfn, hfmt]
    · right; right; refine ⟨hv_ne, by omega, ?_⟩
      have hfn := formatDecimalNat_twoDigits hn_lo
      simp only [hq0, ↓reduceIte, Pure.formatDecimalNat_lt_10 (show n / 100 < 10 by omega)] at hfn
      rw [← List.singleton_append, ← List.append_assoc, ← hfn, hfmt]
  rw [truncate32_ofNat64, hdiv, hq_eq, hpos_sub, henc]
  refine Entails.trans ?_
    (fmtInner_blk11_ok v bufPtr (n / 100) (pos - 2) (Pure.twoDigitsAscii (n % 100) ++ suffixBs)
      hLutNw (by omega) (by omega) (by simp [Pure.twoDigitsAscii_length]; omega) hcases)
  change (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (n % 100)) ∗
    Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
    ptsToUninit bufPtr (pos - 2) ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) ⊢
    (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
      (ptsToUninit bufPtr (pos - 2) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (n % 100) ++ suffixBs))) ∗ emp
  rw [← hmerge]; sep_perm

private theorem fmtInner_loop_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (v bufPtr : BitVec 64)
    (hLutNw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64) :
    ∀ (n : Nat), 1000 ≤ n → n < 2 ^ 64 →
    ∀ (pos : Nat) (suffixBs : List (BitVec 8)),
      pos ≤ 20 →
      pos + suffixBs.length = 20 →
      formatDecimalNat n ++ suffixBs = formatDecimalNat v.toNat →
      (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        { mem := decLutMem pl
          user := ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs } ∗ emp) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab
          (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
            (let digits := formatDecimalNat v.toNat
             let off := 20 - digits.length
             ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
             ptsToUninit bufPtr off ∗
             ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
          (fun rets => |==> (allocaRes fmtInnerU64_l2.allocas ab ∗
            (let digits := formatDecimalNat v.toNat
             let off := 20 - digits.length
             ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
             ptsToUninit bufPtr off ∗
             ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits)))
          (fun out _ => onExit out) 2
          [.int .w64 v, .int .w64 bufPtr, .int .w64 20#64,
           .int .w64 (pl.atomAddr decLutAtom.id),
           .int .w64 (BitVec.ofNat 64 pos - 20#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 pos - 22#64),
           .int .w64 0x346dc5d63886594b#64, .int .w64 10000#64,
           .int .w64 5243#64, .int .w64 100#64, .int .w64 9999999#64,
           .int .w64 (BitVec.ofNat 64 n)] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn_lo hn_hi pos suffixBs hpos20 hsum hfmt
    have hpos4 : 4 ≤ pos := by
      have hlen := congrArg List.length hfmt
      have hle := (Pure.formatDecimalNat_u64_length v.isLt).2
      have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
      have hge4 : 4 ≤ (formatDecimalNat n).length := by
        rw [hfn]; simp only [List.length_append, Pure.fourDigitsAscii_length]; omega
      simp only [List.length_append] at hlen; omega
    have hWs0 : (decLutMem pl).WellSized := decLutMem_wellSized pl
    let rem4 := n % 10000
    let hi2 := rem4 / 100
    let lo2 := rem4 % 100
    let d0 := Pure.digitAscii (hi2 / 10)
    let d1 := Pure.digitAscii (hi2 % 10)
    let d2 := Pure.digitAscii (lo2 / 10)
    let d3 := Pure.digitAscii (lo2 % 10)
    let s0 := bufPtr + BitVec.ofNat 64 (pos - 4)
    have hhi2_lt : hi2 < 100 := by dsimp [hi2, rem4]; omega
    have hlo2_lt : lo2 < 100 := by dsimp [lo2, rem4]; omega
    -- Block 2: check pos - 4 < 20
    wp_erased_steps
    have hpos_m4 : BitVec.ofNat 64 pos - 4#64 = BitVec.ofNat 64 (pos - 4) :=
      bv64_sub_nat hpos4 (by omega)
    have hge4 : (20#64 : BitVec 64).ule (BitVec.ofNat 64 pos - 4#64) = false := by
      rw [hpos_m4, BitVec.ule, decide_eq_false_iff_not]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pos - 4 < 2 ^ 64 by omega)]
      omega
    simp only [bv64_add20_sub20, hge4, Bool.false_eq_true, ↓reduceIte]
    -- Block 3: umulh, div10000, div100, load d0 at [lut + 2*hi2], store d0 at [s0]
    wp_erased_enter
    refine wpOps_cons_umulh_erased (va := BitVec.ofNat 64 n) (vb := 0x346dc5d63886594b#64) rfl ?_
    wp_erased_steps
    have hq_div : (((BitVec.ofNat 64 n).zeroExtend 128 * (0x346dc5d63886594b#64 : BitVec 64).zeroExtend 128) >>> 64).truncate 64 >>> 11 =
        BitVec.ofNat 64 (n / 10000) := umulh_lsr11_div10000 hn_hi
    have hdiv100 : (((BitVec.ofNat 32 rem4 >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 =
        BitVec.ofNat 32 hi2 := div100_chain_w32 (Nat.mod_lt n (by decide))
    have hmod10000 : BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 rem4 :=
      mod10000_msub_w32 n
    have hhi2_64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 hi2) = BitVec.ofNat 64 hi2 :=
      zeroExtend64_ofNat32 (by omega)
    have hhi2_shl : (BitVec.ofNat 64 hi2) <<< 1 = BitVec.ofNat 64 (2 * hi2) :=
      shl1_ofNat64 hhi2_lt
    have hslot20 : (bufPtr + BitVec.ofNat 64 pos - 22#64) + 20#64 = s0 + 2#64 :=
      bv64_slot_add20 bufPtr hpos4 hpos20
    have hge3 : (20#64 : BitVec 64).ule (BitVec.ofNat 64 pos - 3#64) = false := by
      rw [bv64_sub_nat (by omega : 3 ≤ pos) (by omega), BitVec.ule, decide_eq_false_iff_not]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pos - 3 < 2 ^ 64 by omega)]; omega
    have hge1 : (20#64 : BitVec 64).ule (BitVec.ofNat 64 pos - 1#64) = false := by
      rw [bv64_sub_nat (by omega : 1 ≤ pos) (by omega), BitVec.ule, decide_eq_false_iff_not]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pos - 1 < 2 ^ 64 by omega)]; omega
    have htr10000 : BitVec.truncate 32 (10000#64 : BitVec 64) = 10000#32 := rfl
    have htr5243 : BitVec.truncate 32 (5243#64 : BitVec 64) = 5243#32 := rfl
    have htr100 : BitVec.truncate 32 (100#64 : BitVec 64) = 100#32 := rfl
    let user0 : SepProp :=
      ptsToUninit bufPtr (pos - 4) ∗ ptsToUninit s0 1 ∗ ptsToUninit (s0 + 1#64) 1 ∗
      ptsToUninit (s0 + 2#64) 1 ∗ ptsToUninit (s0 + 3#64) 1 ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs
    let world3 : WorldState SepProp := { mem := decLutMem pl, user := user0 }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world3 ∗ emp)
      (by
        change (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
          (ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs)) ∗ emp ⊢
          (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ user0) ∗ emp
        rw [ptsToUninit_split_four bufPtr hpos4 hpos20]; dsimp only [user0]; sep_perm) ?_
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world3)
      (oid := 0) (off := 2 * hi2) rfl hLutNw hWs0
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        simp only [hq_div, htr10000, htr5243, truncate32_ofNat64, hmod10000, hdiv100, hhi2_64, hhi2_shl])
      (by change 2 * hi2 + 1 ≤ 200; omega) ?_
    rw [decLutMem_load_even pl hhi2_lt]
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit s0 1 ∗
        (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
         ptsToUninit bufPtr (pos - 4) ∗ ptsToUninit (s0 + 1#64) 1 ∗
         ptsToUninit (s0 + 2#64) 1 ∗ ptsToUninit (s0 + 3#64) 1 ∗
         ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs))
      (by
        change (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ user0) ∗ emp ⊢ _
        dsimp only [user0]; sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w8) (a := s0) ?_ ?_
    · change ((bufPtr + BitVec.ofNat 64 pos - 22#64) + 20#64) + 0xfffffffffffffffe#64 = s0
      rw [hslot20]; exact bv64_slot_m2 bufPtr
    wp_erased_steps
    simp only [hq_div, htr10000, htr5243, truncate32_ofNat64, hmod10000, hdiv100, hhi2_64, hhi2_shl,
      ]
    -- Block 4: load d1 at [lut + 2*hi2 + 1], store d1 at [s0 + 1]
    let user4 : SepProp :=
      ptsTo s0 .full [d0] ∗ ptsToUninit bufPtr (pos - 4) ∗ ptsToUninit (s0 + 1#64) 1 ∗
      ptsToUninit (s0 + 2#64) 1 ∗ ptsToUninit (s0 + 3#64) 1 ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs
    let world4 : WorldState SepProp := { mem := decLutMem pl, user := user4 }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world4 ∗ emp)
      (by
        change (ptsTo s0 .full [d0] ∗ Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ _) ⊢
          (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ user4) ∗ emp
        dsimp only [user4]; sep_perm) ?_
    wp_erased_steps
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world4)
      (oid := 0) (off := 2 * hi2 + 1) rfl hLutNw hWs0
      (by
        change (pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * hi2)) + 1#64 =
          pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * hi2 + 1)
        exact bv64_add_ofNat_step (pl.atomAddr decLutAtom.id) (a := 2 * hi2) (b := 1) (by omega))
      (by change (2 * hi2 + 1) + 1 ≤ 200; omega) ?_
    rw [decLutMem_load_odd pl hhi2_lt]
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (s0 + 1#64) 1 ∗
        (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
         ptsTo s0 .full [d0] ∗ ptsToUninit bufPtr (pos - 4) ∗
         ptsToUninit (s0 + 2#64) 1 ∗ ptsToUninit (s0 + 3#64) 1 ∗
         ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs))
      (by
        change (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ user4) ∗ emp ⊢ _
        dsimp only [user4]; sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w8) (a := s0 + 1#64) ?_ ?_
    · change ((bufPtr + BitVec.ofNat 64 pos - 22#64) + 20#64) + 0xffffffffffffffff#64 = s0 + 1#64
      rw [hslot20]; exact bv64_slot_m1 bufPtr
    wp_erased_steps
    have hpos_m2 : BitVec.ofNat 64 pos - 2#64 = BitVec.ofNat 64 (pos - 2) :=
      bv64_sub_nat (by omega) (by omega)
    have hge2 : (20#64 : BitVec 64).ule (BitVec.ofNat 64 (pos - 2)) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pos - 2 < 2 ^ 64 by omega)]
      omega
    simp only [bv64_add20_sub20, hpos_m2, hge2, Bool.false_eq_true, ↓reduceIte]
    -- Block 5: compute lo2, load d2 at [lut + 2*lo2], store d2 at [s0 + 2]
    let user5 : SepProp :=
      ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1] ∗ ptsToUninit bufPtr (pos - 4) ∗
      ptsToUninit (s0 + 2#64) 1 ∗ ptsToUninit (s0 + 3#64) 1 ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs
    let world5 : WorldState SepProp := { mem := decLutMem pl, user := user5 }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world5 ∗ emp)
      (by
        change (ptsTo (s0 + 1#64) .full [d1] ∗ Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ _) ⊢
          (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ user5) ∗ emp
        dsimp only [user5]; sep_perm) ?_
    wp_erased_steps
    have hrem4_rt : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 rem4)) = BitVec.ofNat 32 rem4 := by
      rw [zeroExtend64_ofNat32 (by omega), truncate32_ofNat64]
    have hmod100 : BitVec.ofNat 32 rem4 - BitVec.ofNat 32 hi2 * 100#32 = BitVec.ofNat 32 lo2 :=
      mod100_msub_w32 rem4
    have hlo2_64 : BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.ofNat 32 lo2)) = BitVec.ofNat 64 lo2 := by
      rw [truncate16_ofNat32, zeroExtend64_ofNat16 (by omega)]
    have hlo2_shl : (BitVec.ofNat 64 lo2) <<< 1 = BitVec.ofNat 64 (2 * lo2) :=
      shl1_ofNat64 hlo2_lt
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world5)
      (oid := 0) (off := 2 * lo2) rfl hLutNw hWs0
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        simp only [htr100, hrem4_rt, truncate32_ofNat64, hmod100, hlo2_64, hlo2_shl])
      (by change 2 * lo2 + 1 ≤ 200; omega) ?_
    rw [decLutMem_load_even pl hlo2_lt]
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (s0 + 2#64) 1 ∗
        (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
         ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1] ∗
         ptsToUninit bufPtr (pos - 4) ∗ ptsToUninit (s0 + 3#64) 1 ∗
         ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs))
      (by
        change (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ user5) ∗ emp ⊢ _
        dsimp only [user5]; sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w8) (a := s0 + 2#64) ?_ ?_
    · change (bufPtr + BitVec.ofNat 64 pos - 22#64) + 20#64 = s0 + 2#64; exact hslot20
    wp_erased_steps
    simp only [htr100, hrem4_rt, truncate32_ofNat64, hmod100, hlo2_64, hlo2_shl,
      ]
    -- Block 6: load d3 at [lut + 2*lo2 + 1], store d3 at [s0 + 3]
    let user6 : SepProp :=
      ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1] ∗ ptsTo (s0 + 2#64) .full [d2] ∗
      ptsToUninit bufPtr (pos - 4) ∗ ptsToUninit (s0 + 3#64) 1 ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs
    let world6 : WorldState SepProp := { mem := decLutMem pl, user := user6 }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world6 ∗ emp)
      (by
        change (ptsTo (s0 + 2#64) .full [d2] ∗ Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ _) ⊢
          (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ user6) ∗ emp
        dsimp only [user6]; sep_perm) ?_
    wp_erased_steps
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world6)
      (oid := 0) (off := 2 * lo2 + 1) rfl hLutNw hWs0
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        exact bv64_add_ofNat_step (pl.atomAddr decLutAtom.id) (a := 2 * lo2) (b := 1) (by omega))
      (by change (2 * lo2 + 1) + 1 ≤ 200; omega) ?_
    rw [decLutMem_load_odd pl hlo2_lt]
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (s0 + 3#64) 1 ∗
        (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
         ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1] ∗ ptsTo (s0 + 2#64) .full [d2] ∗
         ptsToUninit bufPtr (pos - 4) ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs))
      (by
        change (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗ user6) ∗ emp ⊢ _
        dsimp only [user6]; sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w8) (a := s0 + 3#64) ?_ ?_
    · change ((bufPtr + BitVec.ofNat 64 pos - 22#64) + 20#64) + 1#64 = s0 + 3#64
      rw [hslot20]; exact bv64_slot_p1 bufPtr
    wp_erased_steps
    have hmerge4 := ptsTo_merge_four bufPtr d0 d1 d2 d3 suffixBs hpos4 (by omega)
    have hfour : [d0, d1, d2, d3] = Pure.fourDigitsAscii (n % 10000) := rfl
    rw [hfour] at hmerge4
    simp only [BitVec.zero_or, bv64_sub20_sub4 hpos4 hpos20, bv64_slot_sub4 bufPtr hpos4 hpos20]
    let worldNext : WorldState SepProp :=
      { mem := decLutMem pl
        user := ptsToUninit bufPtr (pos - 4) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (pos - 4)) .full (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) }
    have hRepack :
        (ptsTo (s0 + 3#64) .full [d3] ∗ Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
          ptsTo s0 .full [d0] ∗ ptsTo (s0 + 1#64) .full [d1] ∗ ptsTo (s0 + 2#64) .full [d2] ∗
          ptsToUninit bufPtr (pos - 4) ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) ⊢
        (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep worldNext ∗ emp) := by
      change _ ⊢ (Shallow.interp (L := arm64V4Arch.logic) (decLutMem pl) ∗
        (ptsToUninit bufPtr (pos - 4) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (pos - 4)) .full (Pure.fourDigitsAscii (n % 10000) ++ suffixBs))) ∗ emp
      rw [← hmerge4]; sep_perm
    refine Entails.trans hRepack ?_
    by_cases hgt : 9999999 < n
    · have hgt_bv : (9999999#64 : BitVec 64).ult (BitVec.ofNat 64 n) = true := by
        rw [BitVec.ult, decide_eq_true_iff]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_hi]; exact hgt
      simp only [hgt_bv, ↓reduceIte]
      have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
      have hq_ne : n / 10000 ≠ 0 := by omega
      simp only [hq_ne, ↓reduceIte] at hfn
      exact ih (n / 10000) (by omega) (by omega) (by omega) (pos - 4)
        (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) (by omega)
        (by simp [Pure.fourDigitsAscii_length]; omega)
        (by rw [← List.append_assoc, ← hfn, hfmt])
    · have hgt_bv : (9999999#64 : BitVec 64).ult (BitVec.ofNat 64 n) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_hi]; omega
      simp only [hgt_bv, Bool.false_eq_true, ↓reduceIte]
      -- Block 7
      wp_erased_steps
      simp only [bv64_add20_sub20]
      by_cases hq10 : 10 ≤ n / 10000
      · have hge10 : (10#64 : BitVec 64).ule (BitVec.ofNat 64 (n / 10000)) = true := by
          rw [BitVec.ule, decide_eq_true_iff]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n / 10000 < 2 ^ 64 by omega)]
          exact hq10
        simp only [hge10, ↓reduceIte]
        have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
        have hq_ne : n / 10000 ≠ 0 := by omega
        simp only [hq_ne, ↓reduceIte] at hfn
        exact fmtInner_blk10_ok v bufPtr (n / 10000) (pos - 4)
          (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) hLutNw hq10 (by omega) (by omega)
          (by simp [Pure.fourDigitsAscii_length]; omega)
          (by rw [← List.append_assoc, ← hfn, hfmt])
      · have hge10 : (10#64 : BitVec 64).ule (BitVec.ofNat 64 (n / 10000)) = false := by
          rw [BitVec.ule, decide_eq_false_iff_not]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n / 10000 < 2 ^ 64 by omega)]
          omega
        simp only [hge10, Bool.false_eq_true, ↓reduceIte]
        -- Block 8 -> Block 11
        wp_erased_steps
        have hv_ne : v ≠ 0#64 := by
          intro h0; subst h0
          have hlen := congrArg List.length hfmt
          have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
          rw [hfn, Pure.formatDecimalNat_lt_10 (show (0#64 : BitVec 64).toNat < 10 by decide)] at hlen
          simp only [List.length_append, Pure.fourDigitsAscii_length, List.length_cons, List.length_nil] at hlen
          omega
        have hcases :
            (v = 0#64 ∧ n / 10000 = 0 ∧ pos - 4 = 20 ∧ Pure.fourDigitsAscii (n % 10000) ++ suffixBs = []) ∨
            (v ≠ 0#64 ∧ n / 10000 = 0 ∧ Pure.fourDigitsAscii (n % 10000) ++ suffixBs = formatDecimalNat v.toNat) ∨
            (v ≠ 0#64 ∧ 1 ≤ n / 10000 ∧
              Pure.digitAscii (n / 10000) :: (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) = formatDecimalNat v.toNat) := by
          by_cases hq0 : n / 10000 = 0
          · right; left; refine ⟨hv_ne, hq0, ?_⟩
            have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
            simp only [hq0, ↓reduceIte, List.nil_append] at hfn; rw [← hfn, hfmt]
          · right; right; refine ⟨hv_ne, by omega, ?_⟩
            have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
            simp only [hq0, ↓reduceIte, Pure.formatDecimalNat_lt_10 (show n / 10000 < 10 by omega)] at hfn
            rw [← List.singleton_append, ← List.append_assoc, ← hfn, hfmt]
        exact fmtInner_blk11_ok v bufPtr (n / 10000) (pos - 4)
          (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) hLutNw (by omega) (by omega)
          (by simp [Pure.fourDigitsAscii_length]; omega) hcases

/-! ## Top-Level Atom & Symbol Theorems -/

/-- Atom-level verification of `<u64 as core::fmt::num::imp::DisplayInt>::_fmt_inner`. -/
theorem fmt_inner_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v bufPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
      ctx (fmtInnerU64Spec v bufPtr) := by
  let envCtx : Arm64EnvCtx := {
    callConvs := rustStdCallConvTable
    symAddr := fun _ => pl.atomAddr decLutAtom.id
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
  }
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      ⌜args = [.int .w64 v, .int .w64 bufPtr, .int .w64 20#64] ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗
      RODataAtomLoaded decLutAtom pl ∗
      ptsToUninit bufPtr 20
    post := fun _ rets =>
      let digits := formatDecimalNat v.toNat
      let off := 20 - digits.length
      ⌜rets = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
      ptsToUninit bufPtr off ∗
      ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits
  }
  have hLower := fmtInnerU64_lower_l2 (onExit := onExit) pl ctx envCtx hcode rfl
  let extSpec : AbiSpec := {
    stackNeed := 16
    pre := fun rb => RODataAtomLoaded decLutAtom pl ∗ (fmtInnerU64Spec v bufPtr).pre rb
    post := (fmtInnerU64Spec v bufPtr).post
  }
  have hOk : AbiCallOk onExit
      (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
      ctx extSpec := by
    refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec) (Nat.le_refl 16)
      (fun rb => ?_) (fun rb rb' => ?_) hLower (fun args ab => ?_)
    · dsimp only [extSpec, fmtInnerU64Spec, v4Spec]
      refine Entails.trans (Q := ⌜rb.x0 = v ∧ rb.x1 = bufPtr ∧ rb.x2 = 20#64 ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗
          (RODataAtomLoaded decLutAtom pl ∗ ptsToUninit bufPtr 20)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hbnd⟩ => ?_
      refine pure_sepConj_intro_left ⟨by
        change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _
        rw [hx0, hx1, hx2], hbnd⟩ (Entails.refl _)
    · dsimp only [extSpec, fmtInnerU64Spec, v4Spec]
      refine pure_sepConj_elim_left fun hret => ?_
      have hret' : [Val.int .w64 rb'.x0] =
          [Val.int .w64 (BitVec.ofNat 64 (20 - (formatDecimalNat v.toNat).length))] := hret
      have hx0 : rb'.x0 = BitVec.ofNat 64 (20 - (formatDecimalNat v.toNat).length) := by
        injection hret' with h1
        injection h1
      exact pure_sepConj_intro_left hx0 (Entails.refl _)
    · dsimp only [v4Spec]
      refine Entails.trans (Q := ⌜args = [Val.int .w64 v, Val.int .w64 bufPtr, Val.int .w64 20#64] ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗
          (RODataAtomLoaded decLutAtom pl ∗ ptsToUninit bufPtr 20))
        (by simp only [allocaRes, allocaResAux, fmtInnerU64_l2]; sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, _hbnd⟩ => ?_
      subst hargs
      -- Extract Shallow LUT MemState and NoWrap bound from RODataAtomLoaded
      have hLutExtract : RODataAtomLoaded decLutAtom pl ⊢
          ⌜(pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut := by
        refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded decLutAtom pl))) ?_
        refine sepConj_mono ?_ ?_
        · refine Entails.trans (roDataAtomLoaded_bounds decLutAtom pl)
            (pure_elim fun ⟨_, h48⟩ => pure_intro (by change (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 48 at h48; omega))
        · have hpt := roData_ptsTo_discarded decLutAtom pl (hlen := by decide +kernel)
          rwa [lut_atom_bytes_eq] at hpt
      refine Entails.trans (sepConj_mono_left _ hLutExtract) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hLutNw => ?_
      let world0 : WorldState SepProp :=
        { mem := decLutMem pl
          user := ptsToUninit bufPtr 20 ∗ ptsTo (bufPtr + BitVec.ofNat 64 20) .full [] }
      have hPack : (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToUninit bufPtr 20) ⊢
          (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp) := by
        change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗
          (ptsToUninit bufPtr 20 ∗ ptsTo (bufPtr + BitVec.ofNat 64 20) .full [])) ∗ emp
        rw [ptsTo_nil]; sep_perm
      refine Entails.trans hPack ?_
      -- Block 0
      wp_erased_steps
      have hv_ofNat : v = BitVec.ofNat 64 v.toNat :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt])
      by_cases hv1000 : v.toNat < 1000
      · have hlt : v.ult 0x3e8#64 = true := by
          rw [BitVec.ult, decide_eq_true_iff]; exact hv1000
        simp only [hlt, ↓reduceIte]
        -- Block 9
        wp_erased_steps
        simp only [BitVec.zero_or]
        by_cases hv10 : v.toNat < 10
        · have hlt10 : v.ult 10#64 = true := by
            rw [BitVec.ult, decide_eq_true_iff]; exact hv10
          simp only [hlt10, ↓reduceIte]
          have hcases :
              (v = 0#64 ∧ v.toNat = 0 ∧ 20 = 20 ∧ ([] : List (BitVec 8)) = []) ∨
              (v ≠ 0#64 ∧ v.toNat = 0 ∧ ([] : List (BitVec 8)) = formatDecimalNat v.toNat) ∨
              (v ≠ 0#64 ∧ 1 ≤ v.toNat ∧ Pure.digitAscii v.toNat :: [] = formatDecimalNat v.toNat) := by
            by_cases hv0 : v = 0#64
            · left; subst hv0; exact ⟨rfl, rfl, rfl, rfl⟩
            · right; right; refine ⟨hv0, ?_, (Pure.formatDecimalNat_lt_10 hv10).symm⟩
              exact Nat.pos_of_ne_zero fun hz => hv0 (BitVec.eq_of_toNat_eq hz)
          have h11 := fmtInner_blk11_ok (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
            v bufPtr v.toNat 20 [] hLutNw (by omega) hv10 rfl hcases
          rw [← hv_ofNat] at h11
          exact h11
        · have hlt10 : v.ult 10#64 = false := by
            rw [BitVec.ult, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
          simp only [hlt10, Bool.false_eq_true, ↓reduceIte]
          have h10 := fmtInner_blk10_ok (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
            v bufPtr v.toNat 20 [] hLutNw (by omega) hv1000 (by omega) rfl (List.append_nil _)
          rw [← hv_ofNat] at h10
          exact h10
      · have hlt : v.ult 0x3e8#64 = false := by
          rw [BitVec.ult, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
        simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        -- Block 1 -> Block 2 loop
        wp_erased_steps
        simp only [BitVec.zero_or]
        have hloop := fmtInner_loop_ok (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
          v bufPtr hLutNw v.toNat (by omega) v.isLt 20 [] (by omega) rfl (List.append_nil _)
        have hslot0 : bufPtr + BitVec.ofNat 64 20 - 22#64 = bufPtr - 2#64 := by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        have hneg0 : BitVec.ofNat 64 20 - 20#64 = 0#64 := by decide
        rw [← hv_ofNat, hslot0, hneg0] at hloop
        exact hloop
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hOk rb cap hsp hcap)
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded decLutAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hlut)
  dsimp only [extSpec]
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

/-- Symbol-level `AbiCallOk` for `_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner`. -/
@[fn_spec "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner"]
theorem fmt_inner_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v bufPtr : BitVec 64)
    (hsym : pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner" =
      pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit (pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner")
      ctx (fmtInnerU64Spec v bufPtr) := by
  rw [hsym]; exact fmt_inner_atom_ok onExit pl ctx v bufPtr hcode hlut

end VerifiedLibraries.RustStd

end
