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

/-!
# Decimal Formatting Leaf: `core::fmt::num::imp::u16::__fmt` (`252 B`)

Exact 5-range (`< 10`, `10..99`, `100..999`, `1000..9999`, `10000..65535`) placement-generic
`AtomSep` specification for `core::fmt::num::imp::u16::__fmt` (`stackNeed := 0`, 0 loops):
formats `v : BitVec 16` into the suffix of `[bufPtr, bufPtr + bufLen)` (`5 ≤ bufLen.toNat`)
using the 200-byte lookup table `core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom`,
returning `(bufPtr + (bufLen - digits.length), digits.length)` in `(x0, x1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.RustStd.Pure

public section

/-- AAPCS64 contract for `core::fmt::num::imp::u16::__fmt` writing decimal digits into the suffix of
    a caller-provided scratch buffer of at least 5 bytes. -/
@[expose] def fmtDecimalU16Spec (v : BitVec 16) (bufPtr bufLen : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0.truncate 16 = v ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen ∧ 5 ≤ bufLen.toNat⌝ ∗
    ptsToUninit bufPtr bufLen.toNat
  post _ rb :=
    let ds := formatDecimalNat v.toNat
    ⌜rb.x0 = bufPtr + (bufLen - BitVec.ofNat 64 ds.length) ∧ rb.x1 = BitVec.ofNat 64 ds.length⌝ ∗
    ptsToUninit bufPtr (bufLen.toNat - ds.length) ∗
    ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 ds.length)) .full ds

#derive_abi_frames fmtDecimalU16Spec

end

/-! ## Private LUT & Arithmetic Helpers -/

private abbrev decLutU16Atom : ObjDataAtom :=
  core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

private abbrev decLutU16AtomId : AtomId :=
  core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId

private abbrev fmtU16Atom : CodeAtom :=
  rNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4_fmtAtom

private theorem decLutU16_bytes_eq : decLutU16Atom.bytes = decDigitsLut := by decide +kernel

private theorem decDigitsLut_take1_even16 {k : Nat} (hk : k < 100) :
    (decDigitsLut.drop (2 * k)).take 1 = [digitAscii (k / 10)] := by
  simpa [List.take_take] using congrArg (List.take 1) (decDigitsLut_pair hk)

private theorem decDigitsLut_take1_odd16 {k : Nat} (hk : k < 100) :
    (decDigitsLut.drop (2 * k + 1)).take 1 = [digitAscii (k % 10)] := by
  revert hk
  suffices ∀ j : Fin 100, (decDigitsLut.drop (2 * j.val + 1)).take 1 = [digitAscii (j.val % 10)] by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

private theorem lut16_odd (pl : LinkPlacement) (k : Nat) (hk : k < 10) :
    RODataAtomLoaded decLutU16Atom pl ⊢
    ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k + 1)) .discarded (digitAscii k) := by
  have hex := roDataAtomLoaded_extract_slice (atom := decLutU16Atom) (pl := pl)
    (off := 2 * k + 1) (len := 1) (by change (2 * k + 1) + 1 ≤ 200; omega) rfl (by decide +kernel)
  change RODataAtomLoaded decLutU16Atom pl ⊢
    ptsTo (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k + 1)) .discarded [digitAscii k]
  rw [decLutU16_bytes_eq, decDigitsLut_take1_odd16 (by omega), Nat.mod_eq_of_lt hk] at hex
  exact hex

private theorem lut16_even (pl : LinkPlacement) (k : Nat) (hk : k < 100) :
    RODataAtomLoaded decLutU16Atom pl ⊢
    ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k)) .discarded (digitAscii (k / 10)) := by
  have hex := roDataAtomLoaded_extract_slice (atom := decLutU16Atom) (pl := pl)
    (off := 2 * k) (len := 1) (by change 2 * k + 1 ≤ 200; omega) rfl (by decide +kernel)
  change RODataAtomLoaded decLutU16Atom pl ⊢
    ptsTo (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k)) .discarded [digitAscii (k / 10)]
  rw [decLutU16_bytes_eq, decDigitsLut_take1_even16 hk] at hex
  exact hex

private theorem lut16_odd100 (pl : LinkPlacement) (k : Nat) (hk : k < 100) :
    RODataAtomLoaded decLutU16Atom pl ⊢
    ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k + 1)) .discarded (digitAscii (k % 10)) := by
  have hex := roDataAtomLoaded_extract_slice (atom := decLutU16Atom) (pl := pl)
    (off := 2 * k + 1) (len := 1) (by change (2 * k + 1) + 1 ≤ 200; omega) rfl (by decide +kernel)
  change RODataAtomLoaded decLutU16Atom pl ⊢
    ptsTo (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k + 1)) .discarded [digitAscii (k % 10)]
  rw [decLutU16_bytes_eq, decDigitsLut_take1_odd16 hk] at hex
  exact hex

private def u16Pair16 (b0 b1 : BitVec 8) : BitVec 16 := b1 ++ b0

private theorem leBytes16_u16Pair16 (b0 b1 : BitVec 8) :
    leBytes16 (u16Pair16 b0 b1) = [b0, b1] := by
  simp only [leBytes16, u16Pair16, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

private theorem lut16_pair (pl : LinkPlacement) (k : Nat) (hk : k < 100) :
    RODataAtomLoaded decLutU16Atom pl ⊢
    ptsToU16 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k)) .discarded
      (u16Pair16 (digitAscii (k / 10)) (digitAscii (k % 10))) := by
  have hex := roDataAtomLoaded_extract_slice (atom := decLutU16Atom) (pl := pl)
    (off := 2 * k) (len := 2) (by change 2 * k + 2 ≤ 200; omega) rfl (by decide +kernel)
  change RODataAtomLoaded decLutU16Atom pl ⊢
    ptsTo (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k)) .discarded
      (leBytes16 (u16Pair16 (digitAscii (k / 10)) (digitAscii (k % 10))))
  rw [leBytes16_u16Pair16]
  rw [decLutU16_bytes_eq, decDigitsLut_pair hk] at hex
  exact hex

private theorem split_uninit_tail16 (bufPtr bufLen : BitVec 64) (d : Nat) (hd : d ≤ bufLen.toNat) :
    ptsToUninit bufPtr bufLen.toNat =
      ptsToUninit bufPtr (bufLen.toNat - d) ∗ ptsToUninit (bufPtr + (bufLen - BitVec.ofNat 64 d)) d := by
  have h1 := ptsToUninit_split bufPtr (bufLen.toNat - d) d (by omega)
  rw [show bufLen.toNat - d + d = bufLen.toNat by omega] at h1
  have haddr : BitVec.ofNat 64 (bufLen.toNat - d) = bufLen - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := bufLen.isLt; omega
  rwa [haddr] at h1

private theorem u16_tail_helper {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded fmtU16Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutU16Atom pl)
    (bufPtr bufLen : BitVec 64) (k : Nat) (hk : k < 10)
    (d : Nat) (hd : d + 1 ≤ bufLen.toNat)
    (acc : List (BitVec 8)) (hacc : acc.length = d)
    (rb : MachineRegs)
    (hx1 : rb.x1 = bufPtr) (hx2 : rb.x2 = bufLen)
    (hx8 : rb.x8.truncate 4 = BitVec.ofNat 4 k)
    (hx9 : rb.x9 = bufLen - BitVec.ofNat 64 d) :
    Reaches onExit (pl.atomAddr fmtU16Atom.id + 0xd0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        ptsToUninit bufPtr (bufLen.toNat - d) ∗
        ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 0 ∗
          ⌜rb'.x0 = bufPtr + (bufLen - BitVec.ofNat 64 (d + 1)) ∧ rb'.x1 = BitVec.ofNat 64 (d + 1)⌝ ∗
          ptsToUninit bufPtr (bufLen.toNat - (d + 1)) ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 1))) .full (digitAscii k :: acc)) := by
  have hdup : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * k + 1))
      .discarded (digitAscii k) :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
      (sepConj_mono Entails.rfl (Entails.trans hlut (lut16_odd pl k hk)))
  have hsplit : ptsToUninit bufPtr (bufLen.toNat - d) =
      ptsToUninit bufPtr (bufLen.toNat - (d + 1)) ∗
      ptsToUninit (bufPtr + (bufLen - BitVec.ofNat 64 (d + 1))) 1 := by
    have h1 := ptsToUninit_split bufPtr (bufLen.toNat - (d + 1)) 1 (by omega)
    rw [show bufLen.toNat - (d + 1) + 1 = bufLen.toNat - d by omega] at h1
    have haddr : BitVec.ofNat 64 (bufLen.toNat - (d + 1)) = bufLen - BitVec.ofNat 64 (d + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := bufLen.isLt; omega
    rwa [haddr] at h1
  rw [hsplit]
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm)) ?_
  sym_steps 5
  have hubfiz : BitVec.zeroExtend 64 (BitVec.truncate 32
      ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1)) =
      BitVec.ofNat 64 (2 * k) := by
    have h15 : BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) = 15#64 := rfl
    rw [h15]
    apply BitVec.eq_of_toNat_eq
    have htr : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x8) &&& 15#64).toNat = (rb.x8.truncate 4).toNat := by
      have hsub : BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x8) &&& 15#64 = BitVec.zeroExtend 64 (rb.x8.truncate 4) := by
        bv_solve
      rw [hsub]; simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]; omega
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, htr, hx8,
      BitVec.toNat_ofNat]
    omega
  have hsub9 : rb.x9 - 1#64 = bufLen - BitVec.ofNat 64 (d + 1) := by
    rw [hx9]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := bufLen.isLt; omega
  rw [hubfiz, hsub9, hx1]
  sym_steps
  have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii k)) = digitAscii k := by bv_omega
  have hlen_ret : rb.x2 - (bufLen - BitVec.ofNat 64 (d + 1)) = BitVec.ofNat 64 (d + 1) := by
    rw [hx2]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := bufLen.isLt; omega
  rw [htr8, hlen_ret]
  have hjoin : ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 1))) .full [digitAscii k] ∗
      ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc =
      ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 1))) .full (digitAscii k :: acc) := by
    have hcons : digitAscii k :: acc = [digitAscii k] ++ acc := rfl
    rw [hcons, ptsTo_append (by simp; omega)]
    simp only [List.length_singleton]
    have ha : bufPtr + (bufLen - BitVec.ofNat 64 (d + 1)) + 1#64 = bufPtr + (bufLen - BitVec.ofNat 64 d) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := bufLen.isLt; omega
    rw [ha]
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢
        (ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 1))) .full [digitAscii k] ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc) ∗ _)
      (sepConj_mono (Entails.of_eq hjoin) Entails.rfl)) ?_
  sym_ret!

private theorem u16_div10000_magic (v : BitVec 16) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 +
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v)) >>> 4 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 12 - 1)) *
          BitVec.truncate 32 839#64) >>> 19)) =
    BitVec.ofNat 64 (v.toNat / 10000) := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  have h4095 : Nat.shiftLeft 1 12 - 1 = 4095 := rfl
  have h839 : 839 % 2 ^ 64 % 2 ^ 32 = 839 := by decide
  have h0 : 0 % 2 ^ 64 % 2 ^ 32 = 0 := by decide
  rw [h4095]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [h839, h0, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4095 < 2 ^ 64),
    Nat.and_two_pow_sub_one_eq_mod _ 12]
  have h1 : v.toNat / 2 ^ 4 < 4096 := by omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : v.toNat / 2 ^ 4 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2]
  have h3 : v.toNat / 16 * 839 < 2 ^ 32 := by omega
  rw [show 2 ^ 4 = 16 by decide, Nat.mod_eq_of_lt h3, Nat.zero_add,
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : v.toNat / 16 * 839 < 2 ^ 64),
    show 2 ^ 19 = 524288 by decide,
    Nat.mod_eq_of_lt (by omega : v.toNat / 16 * 839 / 524288 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat / 16 * 839 / 524288 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 64)]
  omega

private theorem u16_div100_magic (r : BitVec 16) (hr : r.toNat < 10000) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 +
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 r)) >>> 2 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) *
          BitVec.truncate 32 5243#64) >>> 17)) =
    BitVec.ofNat 64 (r.toNat / 100) := by
  apply BitVec.eq_of_toNat_eq
  have h16383 : Nat.shiftLeft 1 14 - 1 = 16383 := rfl
  have h5243 : 5243 % 2 ^ 64 % 2 ^ 32 = 5243 := by decide
  have h0 : 0 % 2 ^ 64 % 2 ^ 32 = 0 := by decide
  rw [h16383]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [h5243, h0, Nat.mod_eq_of_lt (by omega : r.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16383 < 2 ^ 64),
    Nat.and_two_pow_sub_one_eq_mod _ 14]
  have h1 : r.toNat / 2 ^ 2 < 16384 := by omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : r.toNat / 2 ^ 2 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2]
  have h3 : r.toNat / 4 * 5243 < 2 ^ 32 := by omega
  rw [show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt h3, Nat.zero_add,
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : r.toNat / 4 * 5243 < 2 ^ 64),
    show 2 ^ 17 = 131072 by decide,
    Nat.mod_eq_of_lt (by omega : r.toNat / 4 * 5243 / 131072 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r.toNat / 4 * 5243 / 131072 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.toNat / 100 < 2 ^ 64)]
  omega

private theorem u16_ge1000_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded fmtU16Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutU16Atom pl)
    (v : BitVec 16) (hv1000 : 1000 ≤ v.toNat) (bufPtr bufLen : BitVec 64) (hlen5 : 5 ≤ bufLen.toNat)
    (rb0 : MachineRegs) (hx0 : rb0.x0.truncate 16 = v) (hx1 : rb0.x1 = bufPtr) (hx2 : rb0.x2 = bufLen)
    (hand16 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 281470681808895#64) =
      BitVec.zeroExtend 32 v) :
    Reaches onExit (pl.atomAddr fmtU16Atom.id + 0x0c#64)
      (ctx ∗ regsOwn { rb0 with
          x8 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 281470681808895#64)),
          pstate := subPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 281470681808895#64))
            (BitVec.truncate 32 1000#64) } ∗
        StackBelow rb0.sp 0 ∗ ptsToUninit bufPtr bufLen.toNat)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          ⌜rb'.x0 = bufPtr + (bufLen - BitVec.ofNat 64 (formatDecimalNat v.toNat).length) ∧
            rb'.x1 = BitVec.ofNat 64 (formatDecimalNat v.toNat).length⌝ ∗
          ptsToUninit bufPtr (bufLen.toNat - (formatDecimalNat v.toNat).length) ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (formatDecimalNat v.toNat).length)) .full (formatDecimalNat v.toNat)) := by
  have hv_lt := v.isLt
  have hbuf_lt := bufLen.isLt
  have hsimd_eq :
      (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
        rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
        rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
        rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
      rb0.simd := rfl
  let hi2 : Nat := (v.toNat % 10000) / 100
  let lo2 : Nat := v.toNat % 100
  have hhi2_lt : hi2 < 100 := by dsimp [hi2]; omega
  have hlo2_lt : lo2 < 100 := Nat.mod_lt _ (by omega)
  have hdup_hi : ctx ⊢ ctx ∗ ptsToU16 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * hi2))
      .discarded (u16Pair16 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10))) :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
      (sepConj_mono Entails.rfl (Entails.trans hlut (lut16_pair pl hi2 hhi2_lt)))
  have hdup_e : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * lo2))
      .discarded (digitAscii (lo2 / 10)) :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
      (sepConj_mono Entails.rfl (Entails.trans hlut (lut16_even pl lo2 hlo2_lt)))
  have hdup_o : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * lo2 + 1))
      .discarded (digitAscii (lo2 % 10)) :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
      (sepConj_mono Entails.rfl (Entails.trans hlut (lut16_odd100 pl lo2 hlo2_lt)))
  have hdup3 : ctx ⊢ ctx ∗
      ptsToU16 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * hi2))
        .discarded (u16Pair16 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10))) ∗
      ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * lo2))
        .discarded (digitAscii (lo2 / 10)) ∗
      ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * lo2 + 1))
        .discarded (digitAscii (lo2 % 10)) :=
    Entails.trans hdup_hi (Entails.trans (sepConj_mono hdup_e Entails.rfl)
      (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hdup_o Entails.rfl) (by sep_perm))))
  rw [split_uninit_tail16 bufPtr bufLen 4 (by omega)]
  have hsp4 : ptsToUninit (bufPtr + (bufLen - 4#64)) 4 =
      ptsToUninit (bufPtr + (bufLen - 4#64)) 2 ∗
      ptsToUninit (bufPtr + (bufLen - 2#64)) 1 ∗
      ptsToUninit (bufPtr + (bufLen - 1#64)) 1 := by
    have h1 := ptsToUninit_split (bufPtr + (bufLen - 4#64)) 2 2 (by omega)
    have h2 := ptsToUninit_split (bufPtr + (bufLen - 2#64)) 1 1 (by omega)
    have ha1 : bufPtr + (bufLen - 4#64) + 2#64 = bufPtr + (bufLen - 2#64) := by bv_omega
    have ha2 : bufPtr + (bufLen - 2#64) + 1#64 = bufPtr + (bufLen - 1#64) := by bv_omega
    rw [ha1] at h1; rw [ha2] at h2; rw [h1, h2]
  rw [hsp4]
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup3 Entails.rfl) (by sep_perm)) ?_
  sym_steps 14
  have hq4_eq :
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) >>> 4 &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 12 - 1)) =
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v)) >>> 4 &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 12 - 1)) := by
    rw [← hx0, show BitVec.ofNat 64 (Nat.shiftLeft 1 12 - 1) = 4095#64 from rfl]; bv_solve
  have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hq10k_norm : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000))) =
      BitVec.ofNat 64 (v.toNat / 10000) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 64)]
  simp only [hubfm_t, ↓reduceIte, hq4_eq, u16_div10000_magic v, hq10k_norm]
  have hrem10000_16 : BitVec.truncate 16
      (BitVec.truncate 32 rb0.x0 - BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000)) * BitVec.truncate 32 10000#64) =
      BitVec.ofNat 16 (v.toNat % 10000) := by
    have hsub : ∀ (a b : BitVec 32), BitVec.truncate 16 (a - b * 10000#32) =
        BitVec.truncate 16 a - BitVec.truncate 16 b * 10000#16 := by intro a b; bv_solve
    have h10k : BitVec.truncate 32 10000#64 = 10000#32 := rfl
    have ha : BitVec.truncate 16 (BitVec.truncate 32 rb0.x0) = v := by rw [← hx0]; bv_solve
    have hb : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000))) =
        BitVec.ofNat 16 (v.toNat / 10000) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 32)]
    rw [h10k, hsub, ha, hb]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : 10000 < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : v.toNat / 10000 * 10000 < 2 ^ 16)]
    omega
  have hhi2_ubfx :
      BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32 rb0.x0 -
            BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000)) * BitVec.truncate 32 10000#64) >>> 2 &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) =
      BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (v.toNat % 10000)))) >>> 2 &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) := by
    have hmask : ∀ y : BitVec 32,
        BitVec.truncate 32 (BitVec.zeroExtend 64 y >>> 2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) =
        BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 16 y))) >>> 2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) := by
      intro y; rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1) = 16383#64 from rfl]; bv_solve
    rw [hmask, hrem10000_16]
  have hhi2_val := u16_div100_magic (BitVec.ofNat 16 (v.toNat % 10000))
    (by simp [BitVec.toNat_ofNat]; omega)
  have hhi2_nat : (BitVec.ofNat 16 (v.toNat % 10000)).toNat / 100 = hi2 := by
    simp only [BitVec.toNat_ofNat, hi2]; rw [Nat.mod_eq_of_lt (by omega : v.toNat % 10000 < 2 ^ 16)]
  rw [hhi2_nat] at hhi2_val
  have hhi2_norm : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 hi2)) = BitVec.ofNat 64 hi2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 64)]
  simp only [hhi2_ubfx, hhi2_val, hhi2_norm]
  have hhi2_addr : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 hi2)) <<< 1 =
      BitVec.ofNat 64 (2 * hi2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 64)]; omega
  have hlo2_addr : BitVec.zeroExtend 64 (BitVec.truncate 16
      (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0 -
          BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000)) * BitVec.truncate 32 10000#64 -
        BitVec.truncate 32 (BitVec.ofNat 64 hi2) * BitVec.truncate 32 100#64))) <<< 1 =
      BitVec.ofNat 64 (2 * lo2) := by
    have h16 : BitVec.truncate 16
        (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0 -
            BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000)) * BitVec.truncate 32 10000#64 -
          BitVec.truncate 32 (BitVec.ofNat 64 hi2) * BitVec.truncate 32 100#64)) =
        BitVec.ofNat 16 lo2 := by
      have hsub : ∀ (a b : BitVec 32), BitVec.truncate 16 (BitVec.zeroExtend 64 (a - b * 100#32)) =
          BitVec.truncate 16 a - BitVec.truncate 16 b * 100#16 := by intro a b; bv_solve
      have h100 : BitVec.truncate 32 100#64 = 100#32 := rfl
      have hb : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 hi2)) = BitVec.ofNat 16 hi2 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 32)]
      rw [h100, hsub, hrem10000_16, hb]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hi2, lo2]
      rw [Nat.mod_eq_of_lt (by omega : v.toNat % 10000 < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : v.toNat % 10000 / 100 < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : 100 < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : v.toNat % 10000 / 100 * 100 < 2 ^ 16)]
      omega
    rw [h16]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : lo2 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : lo2 < 2 ^ 64)]; omega
  have ha_m2 : bufPtr + bufLen + 18446744073709551614#64 = bufPtr + (bufLen - 2#64) := by bv_omega
  have ha_m1 : bufPtr + bufLen + 18446744073709551615#64 = bufPtr + (bufLen - 1#64) := by bv_omega
  rw [← hhi2_addr, hx1, hx2]
  sym_steps 5
  rw [hlo2_addr, ← ha_m2]
  sym_steps 5
  rw [← ha_m1]
  sym_steps 2
  rw [ha_m2, ha_m1]
  have htr16 : BitVec.truncate 16 (BitVec.zeroExtend 64
      (u16Pair16 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10)))) =
      u16Pair16 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10)) := by bv_omega
  have htr8_e : BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii (lo2 / 10))) = digitAscii (lo2 / 10) := by bv_omega
  have htr8_o : BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii (lo2 % 10))) = digitAscii (lo2 % 10) := by bv_omega
  rw [htr16, htr8_e, htr8_o, ptsToU16, leBytes16_u16Pair16]
  have hfour : fourDigitsAscii (v.toNat % 10000) =
      [digitAscii (hi2 / 10), digitAscii (hi2 % 10), digitAscii (lo2 / 10), digitAscii (lo2 % 10)] := by
    simp only [fourDigitsAscii, twoDigitsAscii, List.cons_append, List.nil_append, hi2, lo2]
    have : v.toNat % 10000 % 100 = v.toNat % 100 := by omega
    rw [this]
  have hjoin4 :
      ptsTo (bufPtr + (bufLen - 4#64)) .full [digitAscii (hi2 / 10), digitAscii (hi2 % 10)] ∗
      ptsTo (bufPtr + (bufLen - 2#64)) .full [digitAscii (lo2 / 10)] ∗
      ptsTo (bufPtr + (bufLen - 1#64)) .full [digitAscii (lo2 % 10)] =
      ptsTo (bufPtr + (bufLen - 4#64)) .full (fourDigitsAscii (v.toNat % 10000)) := by
    rw [hfour]
    have h1 := ptsTo_append (addr := bufPtr + (bufLen - 2#64)) (dq := .full)
      (bs1 := [digitAscii (lo2 / 10)]) (bs2 := [digitAscii (lo2 % 10)]) (by simp)
    simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at h1
    have ha1 : bufPtr + (bufLen - 2#64) + 1#64 = bufPtr + (bufLen - 1#64) := by bv_omega
    rw [ha1] at h1
    have h2 := ptsTo_append (addr := bufPtr + (bufLen - 4#64)) (dq := .full)
      (bs1 := [digitAscii (hi2 / 10), digitAscii (hi2 % 10)])
      (bs2 := [digitAscii (lo2 / 10), digitAscii (lo2 % 10)]) (by simp)
    simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at h2
    have ha2 : bufPtr + (bufLen - 4#64) + 2#64 = bufPtr + (bufLen - 2#64) := by bv_omega
    rw [ha2] at h2
    rw [h1] at h2; simpa [sepConj_assoc] using h2.symm
  sym_branch hzero
  · exfalso
    have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 281470681808895#64) = 0#32 := by
      simpa using hzero
    rw [hand16] at h1
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2; omega
  · sym_step; sym_branch hq_nz
    · have hv10k : 10000 ≤ v.toNat := by
        have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000))) &&& 281470681808895#64) ≠ 0#32 := by
          simpa using hq_nz
        exact Classical.byContradiction fun hlt10k => by
          have hd0 : v.toNat / 10000 = 0 := by omega
          apply h1; rw [hd0]; decide
      have hq_nz_nat : v.toNat / 10000 ≠ 0 := by omega
      rw [formatDecimalNat_ge_1000 hv1000]
      simp only [hq_nz_nat, ↓reduceIte, formatDecimalNat_lt_10 (by omega : v.toNat / 10000 < 10),
        List.singleton_append]
      have hlen4 : (fourDigitsAscii (v.toNat % 10000)).length = 4 := by rw [hfour]; rfl
      simp only [List.length_cons, hlen4]
      rw [hsimd_eq]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsTo (bufPtr + (bufLen - 4#64)) .full [digitAscii (hi2 / 10), digitAscii (hi2 % 10)] ∗
              ptsTo (bufPtr + (bufLen - 2#64)) .full [digitAscii (lo2 / 10)] ∗
              ptsTo (bufPtr + (bufLen - 1#64)) .full [digitAscii (lo2 % 10)]) ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hjoin4) Entails.rfl) (by sep_perm)))
        (Reaches.mono_post (fun pc' => ?_)
          (u16_tail_helper hcode hlut bufPtr bufLen (v.toNat / 10000) (by omega) 4 (by omega)
            (fourDigitsAscii (v.toNat % 10000)) hlen4
            { rb0 with
              x1 := bufPtr, x2 := bufLen,
              x8 := BitVec.ofNat 64 (v.toNat / 10000), x9 := bufLen - 4#64,
              x10 := BitVec.zeroExtend 64 (digitAscii (lo2 % 10)),
              x11 := bufPtr + bufLen,
              x12 := BitVec.zeroExtend 64 (digitAscii (lo2 / 10)),
              pstate := logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000))) &&& 281470681808895#64)) }
            rfl rfl (by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]) rfl))
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun hcs => pure_intro (by cases hcs; constructor <;> assumption)) Entails.rfl
    · have hv10k : v.toNat < 10000 := by
        have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 10000))) &&& 281470681808895#64) = 0#32 := by
          simpa using hq_nz
        have hcases : v.toNat / 10000 = 0 ∨ v.toNat / 10000 = 1 ∨ v.toNat / 10000 = 2 ∨ v.toNat / 10000 = 3 ∨
            v.toNat / 10000 = 4 ∨ v.toNat / 10000 = 5 ∨ v.toNat / 10000 = 6 := by omega
        rcases hcases with h | h | h | h | h | h | h
        · omega
        all_goals (rw [h] at h1; exact absurd h1 (by decide))
      have hq0 : v.toNat / 10000 = 0 := by omega
      rw [formatDecimalNat_ge_1000 hv1000]
      simp only [hq0, ↓reduceIte, List.nil_append]
      have hlen4 : (fourDigitsAscii (v.toNat % 10000)).length = 4 := by rw [hfour]; rfl
      rw [hlen4]
      sym_steps
      have hlen_ret : bufLen - (bufLen - 4#64) = 4#64 := by bv_omega
      rw [hlen_ret]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsTo (bufPtr + (bufLen - 4#64)) .full [digitAscii (hi2 / 10), digitAscii (hi2 % 10)] ∗
              ptsTo (bufPtr + (bufLen - 2#64)) .full [digitAscii (lo2 / 10)] ∗
              ptsTo (bufPtr + (bufLen - 1#64)) .full [digitAscii (lo2 % 10)]) ∗ _)
          (sepConj_mono (Entails.of_eq hjoin4) Entails.rfl)) ?_
      sym_ret!

/-! ## Public `AtomSep` Theorems -/

public section

set_option maxHeartbeats 600000 in
/-- Atom-level proof of `fmtDecimalU16Spec` for `core::fmt::num::imp::u16::__fmt`. -/
theorem fmt_decimal_u16_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v : BitVec 16) (bufPtr bufLen : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4_fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4_fmtAtom.id)
      ctx (fmtDecimalU16Spec v bufPtr bufLen) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [fmtDecimalU16Spec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 16 = v ∧ rb0.x1 = bufPtr ∧ rb0.x2 = bufLen ∧ 5 ≤ bufLen.toNat⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToUninit bufPtr bufLen.toNat))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlen5⟩ => ?_)
  have hbuf_lt := bufLen.isLt
  have hv_lt := v.isLt
  have hand16 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 281470681808895#64) =
      BitVec.zeroExtend 32 v := by
    rw [← hx0]; bv_solve
  have hsimd_eq :
      (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
        rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
        rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
        rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
      rb0.simd := rfl
  sym_steps 2
  sym_branch hlo1000
  · -- Branch `v < 1000` (at `+0x64`)
    have hv1000 : v.toNat < 1000 := by
      rw [hand16] at hlo1000
      have h : (BitVec.zeroExtend 32 v).toNat < (BitVec.truncate 32 1000#64).toNat := by
        simpa [BitVec.lt_def] using hlo1000
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      omega
    sym_steps 3
    sym_branch hlo10
    · -- Subbranch `v < 10` (at `+0xb0`)
      have hv10 : v.toNat < 10 := by
        rw [hand16] at hlo10
        have h : (BitVec.zeroExtend 32 v).toNat < (BitVec.truncate 32 10#64).toNat := by
          simpa [BitVec.lt_def] using hlo10
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
        omega
      rw [formatDecimalNat_lt_10 hv10]
      simp only [List.length_singleton]
      have htr4 : (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)))).truncate 4 =
          BitVec.ofNat 4 v.toNat := by
        apply BitVec.eq_of_toNat_eq
        have h16 := congrArg BitVec.toNat hx0
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_or,
          BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or] at h16 ⊢
        omega
      have hemp : ptsTo (bufPtr + (bufLen - 0#64)) .full [] = emp := ptsTo_nil _ _
      sym_step; sym_branch hzero
      · rw [hsimd_eq]
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
          (Reaches.mono_post (fun pc' => ?_)
            (u16_tail_helper hcode hlut bufPtr bufLen v.toNat hv10 0 (by omega) [] rfl
              { rb0 with
                x8 := BitVec.zeroExtend 64 (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))),
                x9 := rb0.x2,
                pstate := logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 281470681808895#64)) }
              hx1 hx2 htr4 (by rw [hx2]; bv_omega)))
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
        exact sepConj_mono (pure_elim fun hcs => pure_intro (by cases hcs; constructor <;> assumption)) Entails.rfl
      · sym_step; sym_branch hnz8
        · rw [hsimd_eq]
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
            (Reaches.mono_post (fun pc' => ?_)
              (u16_tail_helper hcode hlut bufPtr bufLen v.toNat hv10 0 (by omega) [] rfl
                { rb0 with
                  x8 := BitVec.zeroExtend 64 (BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))),
                  x9 := rb0.x2,
                  pstate := logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))) &&& 281470681808895#64)) }
                hx1 hx2 htr4 (by rw [hx2]; bv_omega)))
          refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
          exact sepConj_mono (pure_elim fun hcs => pure_intro (by cases hcs; constructor <;> assumption)) Entails.rfl
        · exfalso
          have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 281470681808895#64) ≠ 0#32 := by
            simpa using hzero
          have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))) &&& 281470681808895#64) = 0#32 := by
            simpa using hnz8
          apply h1; rw [← h2]; bv_solve
    · -- Subbranch `10 ≤ v < 1000` (at `+0x74`)
      have hv10 : 10 ≤ v.toNat := by
        rw [hand16] at hlo10
        have h : ¬ (BitVec.zeroExtend 32 v).toNat < (BitVec.truncate 32 10#64).toNat := by
          simpa [BitVec.lt_def] using hlo10
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
        omega
      have hr_lt : v.toNat % 100 < 100 := Nat.mod_lt _ (by omega)
      have hdup_e : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * (v.toNat % 100)))
          .discarded (digitAscii ((v.toNat % 100) / 10)) :=
        Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
          (sepConj_mono Entails.rfl (Entails.trans hlut (lut16_even pl (v.toNat % 100) hr_lt)))
      have hdup_o : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * (v.toNat % 100) + 1))
          .discarded (digitAscii ((v.toNat % 100) % 10)) :=
        Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
          (sepConj_mono Entails.rfl (Entails.trans hlut (lut16_odd100 pl (v.toNat % 100) hr_lt)))
      rw [split_uninit_tail16 bufPtr bufLen 2 (by omega)]
      have hsp2 : ptsToUninit (bufPtr + (bufLen - 2#64)) 2 =
          ptsToUninit (bufPtr + (bufLen - 2#64)) 1 ∗ ptsToUninit (bufPtr + (bufLen - 1#64)) 1 := by
        have h := ptsToUninit_split (bufPtr + (bufLen - 2#64)) 1 1 (by omega)
        have ha : bufPtr + (bufLen - 2#64) + 1#64 = bufPtr + (bufLen - 1#64) := by bv_omega
        rwa [ha] at h
      rw [hsp2]
      have hdup2 : ctx ⊢ ctx ∗
          ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * (v.toNat % 100))) .discarded (digitAscii ((v.toNat % 100) / 10)) ∗
          ptsToU8 (pl.atomAddr decLutU16AtomId + BitVec.ofNat 64 (2 * (v.toNat % 100) + 1)) .discarded (digitAscii ((v.toNat % 100) % 10)) :=
        Entails.trans hdup_e (Entails.trans (sepConj_mono hdup_o Entails.rfl) (by sep_perm))
      refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup2 Entails.rfl) (by sep_perm)) ?_
      sym_steps 10
      have hq100_eq :
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) >>> 2 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) =
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v)) >>> 2 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) := by
        rw [← hx0, show BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1) = 16383#64 from rfl]; bv_solve
      have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
      have hq100_norm : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) =
          BitVec.ofNat 64 (v.toNat / 100) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 64)]
      simp only [hubfm_t, ↓reduceIte, hq100_eq, u16_div100_magic v (by omega), hq100_norm]
      have hrem16 : BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.zeroExtend 64
          (BitVec.truncate 32 rb0.x0 - BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100)) * BitVec.truncate 32 100#64))) <<< 1 =
          BitVec.ofNat 64 (2 * (v.toNat % 100)) := by
        have h16sub : BitVec.truncate 16 (BitVec.zeroExtend 64
            (BitVec.truncate 32 rb0.x0 - BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100)) * BitVec.truncate 32 100#64)) =
            BitVec.ofNat 16 (v.toNat % 100) := by
          have hsub : ∀ (a b : BitVec 32), BitVec.truncate 16 (BitVec.zeroExtend 64 (a - b * 100#32)) =
              BitVec.truncate 16 a - BitVec.truncate 16 b * 100#16 := by intro a b; bv_solve
          have h100 : BitVec.truncate 32 100#64 = 100#32 := rfl
          have ha : BitVec.truncate 16 (BitVec.truncate 32 rb0.x0) = v := by rw [← hx0]; bv_solve
          have hb : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) =
              BitVec.ofNat 16 (v.toNat / 100) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 32)]
          rw [h100, hsub, ha, hb]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : 100 < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : v.toNat / 100 * 100 < 2 ^ 16)]
          omega
        rw [h16sub]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : v.toNat % 100 < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : v.toNat % 100 < 2 ^ 64)]; omega
      rw [hrem16, hx1, hx2]
      have ha_m1 : bufPtr + bufLen + 18446744073709551615#64 = bufPtr + (bufLen - 1#64) := by bv_omega
      sym_steps 5
      rw [← ha_m1]
      sym_steps 2
      rw [ha_m1]
      have htr8_e : BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii (v.toNat % 100 / 10))) =
          digitAscii (v.toNat % 100 / 10) := by bv_omega
      have htr8_o : BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii (v.toNat % 100 % 10))) =
          digitAscii (v.toNat % 100 % 10) := by bv_omega
      rw [htr8_e, htr8_o]
      have hjoin2 : ptsTo (bufPtr + (bufLen - 2#64)) .full [digitAscii (v.toNat % 100 / 10)] ∗
          ptsTo (bufPtr + (bufLen - 1#64)) .full [digitAscii (v.toNat % 100 % 10)] =
          ptsTo (bufPtr + (bufLen - 2#64)) .full [digitAscii (v.toNat % 100 / 10), digitAscii (v.toNat % 100 % 10)] := by
        have h := ptsTo_append (addr := bufPtr + (bufLen - 2#64)) (dq := .full)
          (bs1 := [digitAscii (v.toNat % 100 / 10)]) (bs2 := [digitAscii (v.toNat % 100 % 10)]) (by simp)
        have ha : bufPtr + (bufLen - 2#64) + 1#64 = bufPtr + (bufLen - 1#64) := by bv_omega
        simpa [ha] using h.symm
      sym_branch hzero
      · exfalso
        have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 281470681808895#64) = 0#32 := by
          simpa using hzero
        rw [hand16] at h1
        have h2 := congrArg BitVec.toNat h1
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2; omega
      · sym_step; sym_branch hq_nz
        · -- `100 ≤ v < 1000`
          have hv100 : 100 ≤ v.toNat := by
            have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) &&& 281470681808895#64) ≠ 0#32 := by
              simpa using hq_nz
            exact Classical.byContradiction fun hlt100 => by
              have hd0 : v.toNat / 100 = 0 := by omega
              apply h1; rw [hd0]; decide
          rw [formatDecimalNat_100_to_999 hv100 hv1000]
          simp only [List.length_cons, List.length_nil, twoDigitsAscii]
          rw [hsimd_eq]
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢
                (ptsTo (bufPtr + (bufLen - 2#64)) .full [digitAscii (v.toNat % 100 / 10)] ∗
                  ptsTo (bufPtr + (bufLen - 1#64)) .full [digitAscii (v.toNat % 100 % 10)]) ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hjoin2) Entails.rfl) (by sep_perm)))
            (Reaches.mono_post (fun pc' => ?_)
              (u16_tail_helper hcode hlut bufPtr bufLen (v.toNat / 100) (by omega) 2 (by omega)
                [digitAscii (v.toNat % 100 / 10), digitAscii (v.toNat % 100 % 10)] rfl
                { rb0 with
                  x1 := bufPtr, x2 := bufLen,
                  x8 := BitVec.ofNat 64 (v.toNat / 100), x9 := bufLen - 2#64,
                  x10 := BitVec.zeroExtend 64 (digitAscii (v.toNat % 100 % 10)),
                  x11 := bufPtr + bufLen,
                  pstate := logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) &&& 281470681808895#64)) }
                rfl rfl (by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]) rfl))
          refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
          exact sepConj_mono (pure_elim fun hcs => pure_intro (by cases hcs; constructor <;> assumption)) Entails.rfl
        · -- `10 ≤ v < 100`
          have hv100 : v.toNat < 100 := by
            have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) &&& 281470681808895#64) = 0#32 := by
              simpa using hq_nz
            have hq_lt : v.toNat / 100 < 10 := by omega
            have hcases : v.toNat / 100 = 0 ∨ v.toNat / 100 = 1 ∨ v.toNat / 100 = 2 ∨ v.toNat / 100 = 3 ∨
                v.toNat / 100 = 4 ∨ v.toNat / 100 = 5 ∨ v.toNat / 100 = 6 ∨ v.toNat / 100 = 7 ∨
                v.toNat / 100 = 8 ∨ v.toNat / 100 = 9 := by omega
            rcases hcases with h | h | h | h | h | h | h | h | h | h
            · omega
            all_goals (rw [h] at h1; exact absurd h1 (by decide))
          rw [formatDecimalNat_10_to_99 hv10 hv100]
          simp only [twoDigitsAscii, List.length_cons, List.length_nil]
          have hmod : v.toNat % 100 = v.toNat := Nat.mod_eq_of_lt hv100
          rw [hmod] at hjoin2 ⊢
          sym_steps
          have hlen2 : bufLen - (bufLen - 2#64) = 2#64 := by bv_omega
          rw [hlen2]
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢
                (ptsTo (bufPtr + (bufLen - 2#64)) .full [digitAscii (v.toNat / 10)] ∗
                  ptsTo (bufPtr + (bufLen - 1#64)) .full [digitAscii (v.toNat % 10)]) ∗ _)
              (sepConj_mono (Entails.of_eq hjoin2) Entails.rfl)) ?_
          sym_ret!
  · -- Branch `1000 ≤ v < 65536` (at `+0x0c`)
    have hv1000 : 1000 ≤ v.toNat := by
      rw [hand16] at hlo1000
      have h : ¬ (BitVec.zeroExtend 32 v).toNat < (BitVec.truncate 32 1000#64).toNat := by
        simpa [BitVec.lt_def] using hlo1000
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      omega
    rw [hsimd_eq]
    exact u16_ge1000_branch hcode hlut v hv1000 bufPtr bufLen hlen5 rb0 hx0 hx1 hx2 hand16

/-- Symbol-level proof of `fmtDecimalU16Spec` for
    `_RNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4__fmt`. -/
@[fn_spec "_RNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4__fmt"]
theorem fmt_decimal_u16_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v : BitVec 16) (bufPtr bufLen : BitVec 64)
    (hsym : pl.symAddr "_RNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4__fmt" =
      pl.atomAddr rNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4_fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4_fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtNtNtCs2kXltWtc1W_4core3fmt3num3impt4__fmt")
      ctx (fmtDecimalU16Spec v bufPtr bufLen) := by
  rw [hsym]
  exact fmt_decimal_u16_atom_ok onExit pl ctx v bufPtr bufLen hcode hlut

end

end VerifiedLibraries.RustStd
