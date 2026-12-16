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
# Decimal Formatting Leaf: `core::fmt::num::imp::u32::__fmt` (`244 B`)

Exact placement-generic `AtomSep` specification for `core::fmt::num::imp::u32::__fmt`
(`stackNeed := 0`), handling all `v : BitVec 32` via 0, 1, or 2 four-digit chunks plus the
`< 1000` suffix using the 200-byte lookup table
`core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom`, returning
`(bufPtr + (bufLen - digits.length), digits.length)` in `(x0, x1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.RustStd.Pure

public section

/-- AAPCS64 contract for `core::fmt::num::imp::u32::__fmt` writing decimal digits into the suffix of
    a caller-provided scratch buffer of at least 10 bytes. -/
@[expose] def fmtDecimalU32Spec (v : BitVec 32) (bufPtr bufLen : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0.truncate 32 = v ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen ∧ 10 ≤ bufLen.toNat⌝ ∗
    ptsToUninit bufPtr bufLen.toNat
  post _ rb :=
    let ds := formatDecimalNat v.toNat
    ⌜rb.x0 = bufPtr + (bufLen - BitVec.ofNat 64 ds.length) ∧ rb.x1 = BitVec.ofNat 64 ds.length⌝ ∗
    ptsToUninit bufPtr (bufLen.toNat - ds.length) ∗
    ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 ds.length)) .full ds

#derive_abi_frames fmtDecimalU32Spec

end

/-! ## Private LUT & Arithmetic Helpers -/

private abbrev decLutU32Atom : ObjDataAtom :=
  core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

private abbrev decLutU32AtomId : AtomId :=
  core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId

private abbrev fmtU32Atom : CodeAtom :=
  rNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4_fmtAtom

private theorem decLutU32_bytes_eq : decLutU32Atom.bytes = decDigitsLut := by decide +kernel

private theorem decDigitsLut_take1_odd32 {k : Nat} (hk : k < 100) :
    (decDigitsLut.drop (2 * k + 1)).take 1 = [digitAscii (k % 10)] := by
  revert hk
  suffices ∀ j : Fin 100, (decDigitsLut.drop (2 * j.val + 1)).take 1 = [digitAscii (j.val % 10)] by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

private theorem lut32_odd (pl : LinkPlacement) (k : Nat) (hk : k < 10) :
    RODataAtomLoaded decLutU32Atom pl ⊢
    ptsToU8 (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * k + 1)) .discarded (digitAscii k) := by
  have hex := roDataAtomLoaded_extract_slice (atom := decLutU32Atom) (pl := pl)
    (off := 2 * k + 1) (len := 1) (by change (2 * k + 1) + 1 ≤ 200; omega) rfl (by decide +kernel)
  change RODataAtomLoaded decLutU32Atom pl ⊢
    ptsTo (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * k + 1)) .discarded [digitAscii k]
  rw [decLutU32_bytes_eq, decDigitsLut_take1_odd32 (by omega), Nat.mod_eq_of_lt hk] at hex
  exact hex

private def u16Pair32 (b0 b1 : BitVec 8) : BitVec 16 := b1 ++ b0

private theorem leBytes16_u16Pair32 (b0 b1 : BitVec 8) :
    leBytes16 (u16Pair32 b0 b1) = [b0, b1] := by
  simp only [leBytes16, u16Pair32, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

private theorem lut32_pair (pl : LinkPlacement) (k : Nat) (hk : k < 100) :
    RODataAtomLoaded decLutU32Atom pl ⊢
    ptsToU16 (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * k)) .discarded
      (u16Pair32 (digitAscii (k / 10)) (digitAscii (k % 10))) := by
  have hex := roDataAtomLoaded_extract_slice (atom := decLutU32Atom) (pl := pl)
    (off := 2 * k) (len := 2) (by change 2 * k + 2 ≤ 200; omega) rfl (by decide +kernel)
  change RODataAtomLoaded decLutU32Atom pl ⊢
    ptsTo (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * k)) .discarded
      (leBytes16 (u16Pair32 (digitAscii (k / 10)) (digitAscii (k % 10))))
  rw [leBytes16_u16Pair32]
  rw [decLutU32_bytes_eq, decDigitsLut_pair hk] at hex
  exact hex

private theorem split_uninit_step32 (bufPtr bufLen : BitVec 64) (d k : Nat) (hdk : d + k ≤ bufLen.toNat) :
    ptsToUninit bufPtr (bufLen.toNat - d) =
      ptsToUninit bufPtr (bufLen.toNat - (d + k)) ∗
      ptsToUninit (bufPtr + (bufLen - BitVec.ofNat 64 (d + k))) k := by
  have h1 := ptsToUninit_split bufPtr (bufLen.toNat - (d + k)) k (by omega)
  rw [show bufLen.toNat - (d + k) + k = bufLen.toNat - d by omega] at h1
  have haddr : BitVec.ofNat 64 (bufLen.toNat - (d + k)) = bufLen - BitVec.ofNat 64 (d + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := bufLen.isLt; omega
  rwa [haddr] at h1

private theorem u32_div100_magic (r : Nat) (hr : r < 10000) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 +
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 r)) >>> 2 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) *
          BitVec.truncate 32 5243#64) >>> 17)) =
    BitVec.ofNat 64 (r / 100) := by
  apply BitVec.eq_of_toNat_eq
  have h16383 : Nat.shiftLeft 1 14 - 1 = 16383 := rfl
  have h5243 : 5243 % 2 ^ 64 % 2 ^ 32 = 5243 := by decide
  have h0 : 0 % 2 ^ 64 % 2 ^ 32 = 0 := by decide
  rw [h16383]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [h5243, h0, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r < 2 ^ 32), Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16383 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod _ 14]
  have h1 : r / 2 ^ 2 < 16384 := by omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : r / 2 ^ 2 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2]
  have h3 : r / 4 * 5243 < 2 ^ 32 := by omega
  rw [show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt h3, Nat.zero_add,
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : r / 4 * 5243 < 2 ^ 64),
    show 2 ^ 17 = 131072 by decide,
    Nat.mod_eq_of_lt (by omega : r / 4 * 5243 / 131072 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r / 4 * 5243 / 131072 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 64)]
  omega

private theorem u32_tail_digit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded fmtU32Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutU32Atom pl)
    (bufPtr bufLen : BitVec 64) (k : Nat) (hk : k < 10)
    (d : Nat) (hd : d + 1 ≤ bufLen.toNat)
    (acc : List (BitVec 8)) (hacc : acc.length = d)
    (rb : MachineRegs)
    (hx1 : rb.x1 = bufPtr) (hx2 : rb.x2 = bufLen)
    (hx8 : rb.x8 = pl.atomAddr decLutU32AtomId)
    (hx9 : rb.x9 = bufLen - BitVec.ofNat 64 d)
    (hx10 : rb.x10.truncate 4 = BitVec.ofNat 4 k) :
    Reaches onExit (pl.atomAddr fmtU32Atom.id + 0xd0#64)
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
  have hdup : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * k + 1))
      .discarded (digitAscii k) :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
      (sepConj_mono Entails.rfl (Entails.trans hlut (lut32_odd pl k hk)))
  rw [split_uninit_step32 bufPtr bufLen d 1 hd]
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm)) ?_
  sym_steps 3
  have hubfiz : BitVec.zeroExtend 64 (BitVec.truncate 32
      ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x10) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1)) =
      BitVec.ofNat 64 (2 * k) := by
    have h15 : BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) = 15#64 := rfl
    rw [h15]
    apply BitVec.eq_of_toNat_eq
    have htr : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x10) &&& 15#64).toNat = (rb.x10.truncate 4).toNat := by
      have hsub : BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x10) &&& 15#64 = BitVec.zeroExtend 64 (rb.x10.truncate 4) := by
        bv_solve
      rw [hsub]; simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]; omega
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, htr, hx10,
      BitVec.toNat_ofNat]
    omega
  have hsub9 : rb.x9 - 1#64 = bufLen - BitVec.ofNat 64 (d + 1) := by
    rw [hx9]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := bufLen.isLt; omega
  rw [hx8, hubfiz, hsub9, hx1]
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

private theorem u32_tail_lt1000 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded fmtU32Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutU32Atom pl)
    (v : BitVec 32) (bufPtr bufLen : BitVec 64)
    (rem : Nat) (hrem : rem < 1000)
    (d : Nat) (hd : d + (if rem < 10 then 1 else if rem < 100 then 2 else 3) ≤ bufLen.toNat)
    (acc : List (BitVec 8)) (hacc : acc.length = d)
    (hzero_iff : v.toNat = 0 → rem = 0 ∧ d = 0)
    (rb : MachineRegs)
    (hx0 : rb.x0.truncate 32 = v) (hx1 : rb.x1 = bufPtr) (hx2 : rb.x2 = bufLen)
    (hx8 : rb.x8 = pl.atomAddr decLutU32AtomId)
    (hx9 : rb.x9 = bufLen - BitVec.ofNat 64 d)
    (hx10 : rb.x10 = BitVec.ofNat 64 rem) :
    let out := (if rem = 0 ∧ v.toNat ≠ 0 then [] else formatDecimalNat rem) ++ acc
    Reaches onExit (pl.atomAddr fmtU32Atom.id + 0x84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        ptsToUninit bufPtr (bufLen.toNat - d) ∗
        ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 0 ∗
          ⌜rb'.x0 = bufPtr + (bufLen - BitVec.ofNat 64 out.length) ∧ rb'.x1 = BitVec.ofNat 64 out.length⌝ ∗
          ptsToUninit bufPtr (bufLen.toNat - out.length) ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 out.length)) .full out) := by
  dsimp only
  have hbuf_lt := bufLen.isLt
  have hsimd_eq :
      (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
        rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
        rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
        rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
      rb.simd := rfl
  sym_step
  sym_branch hls9
  · -- `rem ≤ 9` (at `+0xb8`)
    have hrem10 : rem < 10 := by
      rw [hx10] at hls9
      have h : (BitVec.truncate 32 (BitVec.ofNat 64 rem)).toNat ≤ (BitVec.truncate 32 9#64).toNat := by
        simpa [BitVec.le_def] using hls9
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      omega
    have hd1 : d + 1 ≤ bufLen.toNat := by simp [hrem10] at hd; omega
    sym_branch hv0
    · -- `v == 0` -> jump to `+0xd0`
      have hv_eq0 : v.toNat = 0 := by
        rw [hx0] at hv0
        have := congrArg BitVec.toNat (by simpa using hv0)
        simpa using this
      have ⟨hrem0, _⟩ := hzero_iff hv_eq0
      simp only [hrem0, hv_eq0, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        formatDecimalNat_lt_10 (by omega : 0 < 10), List.singleton_append, List.length_cons, hacc]
      rw [hsimd_eq]
      refine Reaches.mono_post (fun pc' => ?_)
        (u32_tail_digit hcode hlut bufPtr bufLen 0 (by omega) d (by omega) acc hacc
          { rb with pstate := subPState (BitVec.truncate 32 rb.x10) (BitVec.truncate 32 9#64) }
          hx1 hx2 hx8 hx9 (by rw [hx10, hrem0]; decide))
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun hcs => pure_intro (by cases hcs; constructor <;> assumption)) Entails.rfl
    · -- `v ≠ 0` -> check `cbnz w10, 0xd0`
      have hv_ne0 : v.toNat ≠ 0 := by
        intro hz; apply (by simpa [hx0] using hv0 : v ≠ 0#32)
        apply BitVec.eq_of_toNat_eq; simpa using hz
      sym_branch hrem_nz
      · have hrem_ne0 : rem ≠ 0 := by
          intro hz; apply (by simpa [hx10] using hrem_nz : BitVec.truncate 32 (BitVec.ofNat 64 rem) ≠ 0#32)
          rw [hz]; decide
        simp only [hrem_ne0, false_and, ↓reduceIte, formatDecimalNat_lt_10 hrem10,
          List.singleton_append, List.length_cons, hacc]
        rw [hsimd_eq]
        refine Reaches.mono_post (fun pc' => ?_)
          (u32_tail_digit hcode hlut bufPtr bufLen rem hrem10 d (by omega) acc hacc
            { rb with pstate := subPState (BitVec.truncate 32 rb.x10) (BitVec.truncate 32 9#64) }
            hx1 hx2 hx8 hx9 (by rw [hx10]; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]))
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
        exact sepConj_mono (pure_elim fun hcs => pure_intro (by cases hcs; constructor <;> assumption)) Entails.rfl
      · have hrem0 : rem = 0 := by
          have hz : BitVec.truncate 32 (BitVec.ofNat 64 rem) = 0#32 := by simpa [hx10] using hrem_nz
          have := congrArg BitVec.toNat hz
          simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
        simp only [hrem0, hv_ne0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, List.nil_append, hacc]
        sym_steps
        rw [hx1, hx2, hx9]
        have hlen_ret : bufLen - (bufLen - BitVec.ofNat 64 d) = BitVec.ofNat 64 d := by bv_omega
        rw [hlen_ret]
        sym_ret!
  · -- `10 ≤ rem < 1000` (at `+0x8c`)
    have hrem10 : 10 ≤ rem := by
      rw [hx10] at hls9
      have h : ¬ (BitVec.truncate 32 (BitVec.ofNat 64 rem)).toNat ≤ (BitVec.truncate 32 9#64).toNat := by
        simpa [BitVec.le_def] using hls9
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      omega
    have hrem_ne0 : rem ≠ 0 := by omega
    have hd2 : d + 2 ≤ bufLen.toNat := by
      have hnot10 : ¬ rem < 10 := by omega
      simp only [hnot10, ↓reduceIte] at hd; split at hd <;> omega
    simp only [hrem_ne0, false_and, ↓reduceIte]
    have hr_lt : rem % 100 < 100 := Nat.mod_lt _ (by omega)
    have hdup2 : ctx ⊢ ctx ∗ ptsToU16 (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * (rem % 100)))
        .discarded (u16Pair32 (digitAscii (rem % 100 / 10)) (digitAscii (rem % 100 % 10))) :=
      Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
        (sepConj_mono Entails.rfl (Entails.trans hlut (lut32_pair pl (rem % 100) hr_lt)))
    rw [split_uninit_step32 bufPtr bufLen d 2 (by omega)]
    refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup2 Entails.rfl) (by sep_perm)) ?_
    sym_steps 8
    have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    have hq_norm : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (rem / 100))) =
        BitVec.ofNat 64 (rem / 100) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 64)]
    rw [hx10, hx8, hx9]
    simp only [hubfm_t, ↓reduceIte, u32_div100_magic rem (by omega), hq_norm]
    have hsub9 : bufLen - BitVec.ofNat 64 d - 2#64 = bufLen - BitVec.ofNat 64 (d + 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hrem_lo :
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rem) -
          BitVec.truncate 32 (BitVec.ofNat 64 (rem / 100)) * BitVec.truncate 32 100#64) &&& 65535#64 =
        BitVec.ofNat 64 (rem % 100) := by
      apply BitVec.eq_of_toNat_eq
      have h100 : 100 % 2 ^ 64 % 2 ^ 32 = 100 := by decide
      have h65535 : 65535 % 2 ^ 64 = 65535 := by decide
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and,
        BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [h100, h65535, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : rem / 100 * 100 < 2 ^ 32),
        Nat.and_two_pow_sub_one_eq_mod _ 16]
      have hdiff : (2 ^ 32 - rem / 100 * 100 + rem) % 2 ^ 32 = rem % 100 := by omega
      rw [hdiff, Nat.mod_eq_of_lt (by omega : rem % 100 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem % 100 < 2 ^ 16)]
    have hshl2 : BitVec.ofNat 64 (rem % 100) <<< 1 = BitVec.ofNat 64 (2 * (rem % 100)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    rw [hsub9, hrem_lo, ← hshl2, hx1]
    sym_steps 3
    have htr16 : BitVec.truncate 16 (BitVec.zeroExtend 64
        (u16Pair32 (digitAscii (rem % 100 / 10)) (digitAscii (rem % 100 % 10)))) =
        u16Pair32 (digitAscii (rem % 100 / 10)) (digitAscii (rem % 100 % 10)) := by bv_omega
    rw [htr16, ptsToU16, leBytes16_u16Pair32]
    have hq_mov : BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (rem / 100))))) =
        BitVec.ofNat 64 (rem / 100) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_or,
        BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or]
      omega
    rw [hq_mov]
    have hjoin2 :
        ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) .full [digitAscii (rem % 100 / 10), digitAscii (rem % 100 % 10)] ∗
        ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc =
        ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) .full (twoDigitsAscii (rem % 100) ++ acc) := by
      have h := ptsTo_append (addr := bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) (dq := .full)
        (bs1 := twoDigitsAscii (rem % 100)) (bs2 := acc) (by simp [twoDigitsAscii]; omega)
      have ha : bufPtr + (bufLen - BitVec.ofNat 64 (d + 2)) + 2#64 = bufPtr + (bufLen - BitVec.ofNat 64 d) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      simpa [twoDigitsAscii, ha] using h.symm
    sym_branch hv0
    · exfalso
      have hv_eq0 : v.toNat = 0 := by
        rw [hx0] at hv0; have := congrArg BitVec.toNat (by simpa using hv0); simpa using this
      have ⟨hrem0, _⟩ := hzero_iff hv_eq0; omega
    · sym_branch hq_nz
      · have hrem100 : 100 ≤ rem := by
          have h1 : BitVec.truncate 32 (BitVec.ofNat 64 (rem / 100)) ≠ 0#32 := by simpa using hq_nz
          exact Classical.byContradiction fun hlt => by
            have : rem / 100 = 0 := by omega
            apply h1; rw [this]; decide
        have hd3 : d + 3 ≤ bufLen.toNat := by
          have hnot10 : ¬ rem < 10 := by omega
          have hnot100 : ¬ rem < 100 := by omega
          simp only [hnot10, hnot100, ↓reduceIte] at hd; omega
        rw [formatDecimalNat_100_to_999 hrem100 hrem, List.cons_append]
        have hlen_acc2 : (twoDigitsAscii (rem % 100) ++ acc).length = d + 2 := by
          simp [twoDigitsAscii, hacc]
        simp only [List.length_cons, hlen_acc2]
        rw [hsimd_eq]
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
              (ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) .full [digitAscii (rem % 100 / 10), digitAscii (rem % 100 % 10)] ∗
                ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc) ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hjoin2) Entails.rfl) (by sep_perm)))
          (Reaches.mono_post (fun pc' => ?_)
            (u32_tail_digit hcode hlut bufPtr bufLen (rem / 100) (by omega) (d + 2) (by omega)
              (twoDigitsAscii (rem % 100) ++ acc) hlen_acc2
              { rb with
                x1 := bufPtr, x8 := pl.atomAddr decLutU32AtomId,
                x9 := bufLen - BitVec.ofNat 64 (d + 2), x10 := BitVec.ofNat 64 (rem / 100),
                x11 := BitVec.ofNat 64 (rem / 100), x12 := BitVec.zeroExtend 64 (BitVec.truncate 32 100#64),
                pstate := subPState (BitVec.truncate 32 (BitVec.ofNat 64 rem)) (BitVec.truncate 32 9#64) }
              rfl hx2 rfl rfl (by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate])))
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
        exact sepConj_mono (pure_elim fun hcs => pure_intro (by cases hcs; constructor <;> assumption)) Entails.rfl
      · have hrem100 : rem < 100 := by
          have hz : BitVec.truncate 32 (BitVec.ofNat 64 (rem / 100)) = 0#32 := by simpa using hq_nz
          have := congrArg BitVec.toNat hz
          simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
        rw [formatDecimalNat_10_to_99 hrem10 hrem100]
        have hmod : rem % 100 = rem := Nat.mod_eq_of_lt hrem100
        rw [hmod] at hjoin2 ⊢
        have hlen_acc2 : (twoDigitsAscii rem ++ acc).length = d + 2 := by
          simp [twoDigitsAscii, hacc]
        rw [hlen_acc2]
        sym_steps
        rw [hx2]
        have hlen_ret : bufLen - (bufLen - BitVec.ofNat 64 (d + 2)) = BitVec.ofNat 64 (d + 2) := by bv_omega
        rw [hlen_ret]
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
              (ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) .full [digitAscii (rem / 10), digitAscii (rem % 10)] ∗
                ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc) ∗ _)
            (sepConj_mono (Entails.of_eq hjoin2) Entails.rfl)) ?_
        sym_ret!

private theorem bv_zext_trunc_ofNat (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c)) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  have h32_64 : (2 : Nat) ^ 32 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc h32_64
  rw [Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc64]

private theorem u32_umull_div10000 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 3518437209#64)) >>> 45 =
    BitVec.ofNat 64 (n / 10000) := by
  have hc32 : 3518437209 < 2 ^ 32 := by omega
  change (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 3518437209))) >>> 45 =
    BitVec.ofNat 64 (n / 10000)
  rw [bv_zext_trunc_ofNat n hn, bv_zext_trunc_ofNat 3518437209 hc32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h32_64 : (2 : Nat) ^ 32 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hn64 : n < 2 ^ 64 := Nat.lt_trans hn h32_64
  have hc64 : 3518437209 < 2 ^ 64 := Nat.lt_trans hc32 h32_64
  have h3 : n * 3518437209 < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hn hc32) (by rw [← Nat.pow_add])
  have h4 : n / 10000 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self n 10000) hn64
  rw [Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
  have hnr : n = 10000 * (n / 10000) + n % 10000 := (Nat.div_add_mod n 10000).symm
  have hq : n / 10000 ≤ 429496 :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hn (by omega : 2 ^ 32 ≤ 10000 * 429497)))
  have hr : n % 10000 ≤ 9999 := Nat.le_of_lt_succ (Nat.mod_lt n (by omega))
  have hrem : (n / 10000) * 1168 + (n % 10000) * 3518437209 < 2 ^ 45 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_right 1168 hq) (Nat.mul_le_mul_right 3518437209 hr))
      (by decide)
  have hconst : 10000 * 3518437209 = 2 ^ 45 + 1168 := by decide
  have hexp : n * 3518437209 =
      2 ^ 45 * (n / 10000) + ((n / 10000) * 1168 + (n % 10000) * 3518437209) := by
    calc n * 3518437209
        = (10000 * (n / 10000) + n % 10000) * 3518437209 := by rw [← hnr]
      _ = (n / 10000) * (10000 * 3518437209) + (n % 10000) * 3518437209 := by
            rw [Nat.add_mul, Nat.mul_comm 10000, Nat.mul_assoc]
      _ = (n / 10000) * (2 ^ 45 + 1168) + (n % 10000) * 3518437209 := by rw [hconst]
      _ = 2 ^ 45 * (n / 10000) + ((n / 10000) * 1168 + (n % 10000) * 3518437209) := by
            rw [Nat.mul_add, Nat.mul_comm (n / 10000) (2 ^ 45), Nat.add_assoc]
  rw [hexp, Nat.mul_add_div (by omega : 0 < 2 ^ 45), Nat.div_eq_of_lt hrem, Nat.add_zero]

private theorem u32_chunk4_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded fmtU32Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutU32Atom pl)
    (bufPtr bufLen : BitVec 64) (n : Nat) (hn : n < 2 ^ 32)
    (d : Nat) (hd : d + 4 ≤ bufLen.toNat)
    (acc : List (BitVec 8)) (hacc : acc.length = d)
    (rb : MachineRegs)
    (hx8 : rb.x8 = pl.atomAddr decLutU32AtomId)
    (hx9 : rb.x9 = bufLen - BitVec.ofNat 64 d)
    (hx10 : rb.x10 = BitVec.ofNat 64 n)
    (hx11 : rb.x11 = bufPtr - 2#64)
    (hx12 : rb.x12 = 3518437209#64)
    (hx13 : rb.x13 = 10000#64)
    (hx14 : rb.x14 = 5243#64)
    (hx15 : rb.x15 = 100#64)
    (hx16 : rb.x16 = 9999999#64) :
    Reaches onExit (pl.atomAddr fmtU32Atom.id + 0x40#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit bufPtr (bufLen.toNat - d) ∗
        ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc)
      (fun pc' =>
        ⌜pc' = pl.atomAddr fmtU32Atom.id + (if n > 9999999 then 0x40#64 else 0x84#64)⌝ ∗
        ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb' ∧
            rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x30 = rb.x30 ∧
            rb'.x8 = pl.atomAddr decLutU32AtomId ∧
            rb'.x9 = bufLen - BitVec.ofNat 64 (d + 4) ∧
            rb'.x10 = BitVec.ofNat 64 (n / 10000) ∧
            rb'.x11 = bufPtr - 2#64 ∧ rb'.x12 = 3518437209#64 ∧ rb'.x13 = 10000#64 ∧
            rb'.x14 = 5243#64 ∧ rb'.x15 = 100#64 ∧ rb'.x16 = 9999999#64⌝ ∗
          regsOwn rb' ∗
          ptsToUninit bufPtr (bufLen.toNat - (d + 4)) ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) .full (fourDigitsAscii (n % 10000) ++ acc)) := by
  have hbuf_lt := bufLen.isLt
  let hi2 : Nat := (n % 10000) / 100
  let lo2 : Nat := n % 100
  have hhi2_lt : hi2 < 100 := by dsimp [hi2]; omega
  have hlo2_lt : lo2 < 100 := Nat.mod_lt _ (by omega)
  have hdup_hi : ctx ⊢ ctx ∗ ptsToU16 (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * hi2))
      .discarded (u16Pair32 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10))) :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
      (sepConj_mono Entails.rfl (Entails.trans hlut (lut32_pair pl hi2 hhi2_lt)))
  have hdup_lo : ctx ⊢ ctx ∗ ptsToU16 (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * lo2))
      .discarded (u16Pair32 (digitAscii (lo2 / 10)) (digitAscii (lo2 % 10))) :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
      (sepConj_mono Entails.rfl (Entails.trans hlut (lut32_pair pl lo2 hlo2_lt)))
  rw [split_uninit_step32 bufPtr bufLen d 4 hd]
  have hsp4 : ptsToUninit (bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) 4 =
      ptsToUninit (bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) 2 ∗
      ptsToUninit (bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) 2 := by
    have h := ptsToUninit_split (bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) 2 2 (by omega)
    have ha : bufPtr + (bufLen - BitVec.ofNat 64 (d + 4)) + 2#64 = bufPtr + (bufLen - BitVec.ofNat 64 (d + 2)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rwa [ha] at h
  rw [hsp4]
  have hdup2 : ctx ⊢ ctx ∗
      ptsToU16 (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * hi2))
        .discarded (u16Pair32 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10))) ∗
      ptsToU16 (pl.atomAddr decLutU32AtomId + BitVec.ofNat 64 (2 * lo2))
        .discarded (u16Pair32 (digitAscii (lo2 / 10)) (digitAscii (lo2 % 10))) :=
    Entails.trans hdup_hi (Entails.trans (sepConj_mono hdup_lo Entails.rfl) (by sep_perm))
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup2 Entails.rfl) (by sep_perm)) ?_
  sym_steps 11
  rw [hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16]
  have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp only [hubfm_t, ↓reduceIte, u32_umull_div10000 n hn]
  have hmov17_32 : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n))) = BitVec.truncate 32 (BitVec.ofNat 64 n) := by
    bv_solve
  have hmov17 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hmov17_32, hmov17]
  have hrem10k : BitVec.truncate 32 (BitVec.ofNat 64 n) -
      BitVec.truncate 32 (BitVec.ofNat 64 (n / 10000)) * BitVec.truncate 32 10000#64 =
      BitVec.truncate 32 (BitVec.ofNat 64 (n % 10000)) := by
    apply BitVec.eq_of_toNat_eq
    have h10k : 10000 % 2 ^ 64 % 2 ^ 32 = 10000 := by decide
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [h10k, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (by omega : n / 10000 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n / 10000 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n / 10000 * 10000 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n % 10000 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n % 10000 < 2 ^ 32)]
    omega
  have hhi2_norm : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 hi2)) = BitVec.ofNat 64 hi2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ 64)]
  rw [hrem10k, u32_div100_magic (n % 10000) (by omega)]
  change Reaches onExit _ _ _
  have hhi2_eq : BitVec.ofNat 64 (n % 10000 / 100) = BitVec.ofNat 64 hi2 := rfl
  rw [hhi2_eq, hhi2_norm]
  have hhi2_addr : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 hi2)) <<< 1 =
      BitVec.ofNat 64 (2 * hi2) := by
    rw [hhi2_norm]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have hlo2_val : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n % 10000)) -
      BitVec.truncate 32 (BitVec.ofNat 64 hi2) * BitVec.truncate 32 100#64) &&& 65535#64 =
      BitVec.ofNat 64 lo2 := by
    apply BitVec.eq_of_toNat_eq
    have h100 : 100 % 2 ^ 64 % 2 ^ 32 = 100 := by decide
    have h65535 : 65535 % 2 ^ 64 = 65535 := by decide
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hi2, lo2]
    rw [h100, h65535, Nat.mod_eq_of_lt (by omega : n % 10000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n % 10000 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n % 10000 / 100 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n % 10000 / 100 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n % 10000 / 100 * 100 < 2 ^ 32),
      Nat.and_two_pow_sub_one_eq_mod _ 16]
    have hdiff : (2 ^ 32 - n % 10000 / 100 * 100 + n % 10000) % 2 ^ 32 = n % 100 := by omega
    rw [hdiff, Nat.mod_eq_of_lt (by omega : n % 100 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n % 100 < 2 ^ 16)]
  have hlo2_shl : BitVec.ofNat 64 lo2 <<< 1 = BitVec.ofNat 64 (2 * lo2) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have hsub9 : bufLen - BitVec.ofNat 64 d - 4#64 = bufLen - BitVec.ofNat 64 (d + 4) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hx4_eq : bufPtr - 2#64 + (bufLen - BitVec.ofNat 64 d) = bufPtr + (bufLen - BitVec.ofNat 64 (d + 2)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := bufPtr.isLt; omega
  have hx4_m2 : bufPtr + (bufLen - BitVec.ofNat 64 (d + 2)) + 18446744073709551614#64 =
      bufPtr + (bufLen - BitVec.ofNat 64 (d + 4)) := by
    bv_omega
  rw [hsub9, hx4_eq, ← hhi2_addr]
  sym_steps 1
  rw [← hx4_m2]
  sym_steps 2
  rw [hx4_m2, hlo2_val, ← hlo2_shl]
  sym_steps 2
  have htr16_hi : BitVec.truncate 16 (BitVec.zeroExtend 64
      (u16Pair32 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10)))) =
      u16Pair32 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10)) := by bv_omega
  have htr16_lo : BitVec.truncate 16 (BitVec.zeroExtend 64
      (u16Pair32 (digitAscii (lo2 / 10)) (digitAscii (lo2 % 10)))) =
      u16Pair32 (digitAscii (lo2 / 10)) (digitAscii (lo2 % 10)) := by bv_omega
  rw [htr16_hi, htr16_lo, ptsToU16, ptsToU16, leBytes16_u16Pair32, leBytes16_u16Pair32]
  have hjoin4 :
      ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) .full [digitAscii (hi2 / 10), digitAscii (hi2 % 10)] ∗
      ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) .full [digitAscii (lo2 / 10), digitAscii (lo2 % 10)] ∗
      ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc =
      ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) .full (fourDigitsAscii (n % 10000) ++ acc) := by
    have hfour : fourDigitsAscii (n % 10000) =
        [digitAscii (hi2 / 10), digitAscii (hi2 % 10)] ++ [digitAscii (lo2 / 10), digitAscii (lo2 % 10)] := by
      simp only [fourDigitsAscii, twoDigitsAscii, hi2, lo2]
      have : n % 10000 % 100 = n % 100 := by omega
      rw [this]
    rw [hfour, List.append_assoc]
    have h1 := ptsTo_append (addr := bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) (dq := .full)
      (bs1 := [digitAscii (lo2 / 10), digitAscii (lo2 % 10)]) (bs2 := acc) (by simp; omega)
    simp only [List.length_cons, List.length_nil] at h1
    have ha1 : bufPtr + (bufLen - BitVec.ofNat 64 (d + 2)) + 2#64 = bufPtr + (bufLen - BitVec.ofNat 64 d) := by
      have hsub : bufLen - BitVec.ofNat 64 (d + 2) + 2#64 = bufLen - BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [BitVec.add_assoc, hsub]
    rw [ha1] at h1
    have h2 := ptsTo_append (addr := bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) (dq := .full)
      (bs1 := [digitAscii (hi2 / 10), digitAscii (hi2 % 10)])
      (bs2 := [digitAscii (lo2 / 10), digitAscii (lo2 % 10)] ++ acc) (by simp; omega)
    simp only [List.length_cons, List.length_nil] at h2
    have ha2 : bufPtr + (bufLen - BitVec.ofNat 64 (d + 4)) + 2#64 = bufPtr + (bufLen - BitVec.ofNat 64 (d + 2)) := by
      have hsub : bufLen - BitVec.ofNat 64 (d + 4) + 2#64 = bufLen - BitVec.ofNat 64 (d + 2) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [BitVec.add_assoc, hsub]
    rw [ha2, h1] at h2
    simpa [sepConj_assoc] using h2.symm
  have hsimd_eq :
      (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
        rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
        rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
        rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
      rb.simd := rfl
  let rbNext : MachineRegs :=
    { rb with
      x3 := BitVec.zeroExtend 64 (u16Pair32 (digitAscii (hi2 / 10)) (digitAscii (hi2 % 10))),
      x4 := bufPtr + (bufLen - BitVec.ofNat 64 (d + 2)),
      x8 := pl.atomAddr decLutU32AtomId,
      x9 := bufLen - BitVec.ofNat 64 (d + 4),
      x10 := BitVec.ofNat 64 (n / 10000),
      x11 := bufPtr - 2#64, x12 := 3518437209#64, x13 := 10000#64, x14 := 5243#64,
      x15 := 100#64, x16 := 9999999#64, x17 := BitVec.ofNat 64 n,
      x18 := BitVec.zeroExtend 64 (u16Pair32 (digitAscii (lo2 / 10)) (digitAscii (lo2 % 10))),
      pstate := subPState (BitVec.truncate 32 (BitVec.ofNat 64 n)) (BitVec.truncate 32 9999999#64) }
  sym_branch hhi
  · have hgt : n > 9999999 := by
      have h : (BitVec.truncate 32 9999999#64).toNat < (BitVec.truncate 32 (BitVec.ofNat 64 n)).toNat := by
        simpa [BitVec.lt_def] using hhi
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h; omega
    simp only [hgt, ↓reduceIte]
    rw [hsimd_eq]
    refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) ?_)
    refine Entails.trans ?_ (sepExists_intro _ rbNext)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ regsOwn rbNext ∗ _)
      (sepConj_mono (pure_intro ⟨by constructor <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (sepConj_mono Entails.rfl ?_))
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) .full [digitAscii (hi2 / 10), digitAscii (hi2 % 10)] ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) .full [digitAscii (lo2 / 10), digitAscii (lo2 % 10)] ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc) ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hjoin4) Entails.rfl) (by sep_frame))
  · have hle : ¬ n > 9999999 := by
      have h : ¬ (BitVec.truncate 32 9999999#64).toNat < (BitVec.truncate 32 (BitVec.ofNat 64 n)).toNat := by
        simpa [BitVec.lt_def] using hhi
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h; omega
    simp only [hle, ↓reduceIte]
    rw [hsimd_eq]
    refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) ?_)
    refine Entails.trans ?_ (sepExists_intro _ rbNext)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ regsOwn rbNext ∗ _)
      (sepConj_mono (pure_intro ⟨by constructor <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (sepConj_mono Entails.rfl ?_))
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 4))) .full [digitAscii (hi2 / 10), digitAscii (hi2 % 10)] ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 (d + 2))) .full [digitAscii (lo2 / 10), digitAscii (lo2 % 10)] ∗
          ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 d)) .full acc) ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hjoin4) Entails.rfl) (by sep_frame))

/-! ## Public `AtomSep` Theorems -/

public section

set_option maxHeartbeats 600000 in
/-- Atom-level proof of `fmtDecimalU32Spec` for `core::fmt::num::imp::u32::__fmt`. -/
theorem fmt_decimal_u32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v : BitVec 32) (bufPtr bufLen : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4_fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4_fmtAtom.id)
      ctx (fmtDecimalU32Spec v bufPtr bufLen) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [fmtDecimalU32Spec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 32 = v ∧ rb0.x1 = bufPtr ∧ rb0.x2 = bufLen ∧ 10 ≤ bufLen.toNat⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToUninit bufPtr bufLen.toNat))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlen10⟩ => ?_)
  have hv_lt := v.isLt
  have hsimd_eq :
      (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
        rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
        rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
        rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
      rb0.simd := rfl
  have hmov_v : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))) =
      BitVec.ofNat 64 v.toNat := by
    rw [hx0]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_or,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or]; omega
  have hemp : ptsTo (bufPtr + (bufLen - 0#64)) .full [] = emp := ptsTo_nil _ _
  sym_steps 5
  sym_branch hlo1000
  · -- `v < 1000`
    have hv1000 : v.toNat < 1000 := by
      rw [hx0] at hlo1000
      have h : v.toNat < (BitVec.truncate 32 1000#64).toNat := by simpa [BitVec.lt_def] using hlo1000
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h; omega
    have htail := u32_tail_lt1000 (onExit := onExit) hcode hlut v bufPtr bufLen v.toNat hv1000 0
      (by split; omega; split <;> omega) [] rfl
      (fun hv0 => ⟨hv0, rfl⟩)
      { rb0 with
        x8 := pl.atomAddr decLutU32AtomId, x9 := rb0.x2, x10 := BitVec.ofNat 64 v.toNat,
        pstate := subPState (BitVec.truncate 32 rb0.x0) (BitVec.truncate 32 1000#64) }
      hx0 hx1 hx2 rfl (by rw [hx2]; bv_omega) rfl
    have hout : ((if v.toNat = 0 ∧ v.toNat ≠ 0 then [] else formatDecimalNat v.toNat) ++ []) = formatDecimalNat v.toNat := by
      simp
    rw [hout] at htail
    rw [hsimd_eq, hmov_v]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
      (Reaches.mono_post (fun pc' => ?_) htail)
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    exact sepConj_mono (pure_elim fun hcs => pure_intro (by cases hcs; constructor <;> assumption)) Entails.rfl
  · -- `1000 ≤ v < 2^32`
    have hv1000 : 1000 ≤ v.toNat := by
      rw [hx0] at hlo1000
      have h : ¬ v.toNat < (BitVec.truncate 32 1000#64).toNat := by simpa [BitVec.lt_def] using hlo1000
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h; omega
    sym_steps 10
    rw [hsimd_eq, hmov_v, hx1]
    have hstep1 := u32_chunk4_step (onExit := onExit) hcode hlut bufPtr bufLen v.toNat hv_lt 0 (by omega) [] rfl
      { rb0 with
        x1 := bufPtr, x8 := pl.atomAddr decLutU32AtomId, x9 := rb0.x2, x10 := BitVec.ofNat 64 v.toNat,
        x11 := bufPtr - 2#64, x12 := 3518437209#64, x13 := 10000#64, x14 := 5243#64, x15 := 100#64,
        x16 := 9999999#64, pstate := subPState (BitVec.truncate 32 rb0.x0) (BitVec.truncate 32 1000#64) }
      rfl (by rw [hx2]; bv_omega) rfl rfl rfl rfl rfl rfl rfl
    have hconst : BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 5977#64) &&& 18446744069414649855#64 ||| 3518431232#64)) =
        3518437209#64 := by decide
    have hconst16 : BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 38527#64) &&& 18446744069414649855#64 ||| 9961472#64)) =
        9999999#64 := by decide
    have htr13 : BitVec.zeroExtend 64 (BitVec.truncate 32 10000#64) = 10000#64 := by decide
    have htr14 : BitVec.zeroExtend 64 (BitVec.truncate 32 5243#64) = 5243#64 := by decide
    have htr15 : BitVec.zeroExtend 64 (BitVec.truncate 32 100#64) = 100#64 := by decide
    rw [hconst, hconst16, htr13, htr14, htr15]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
      (Reaches.bind (Reaches.frame (ctx ∗ StackBelow rb0.sp 0) hstep1) fun pc1 => ?_)
    refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc1 => ?_)
    rw [hpc1]
    refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb1 => ?_)
    refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _))
      (Reaches.pure_left fun ⟨hcs1, h0_1, h1_1, h2_1, h30_1, h8_1, h9_1, h10_1, h11_1, h12_1, h13_1, h14_1, h15_1, h16_1⟩ => ?_)
    simp only [Nat.zero_add, List.append_nil] at h9_1 ⊢
    by_cases hgt : v.toNat > 9999999
    · -- `v ≥ 10,000,000`: 2nd 4-digit chunk
      simp only [hgt, ↓reduceIte]
      have hlen4 : (fourDigitsAscii (v.toNat % 10000)).length = 4 := by simp [fourDigitsAscii, twoDigitsAscii]
      have hstep2 := u32_chunk4_step (onExit := onExit) hcode hlut bufPtr bufLen (v.toNat / 10000) (by omega)
        4 (by omega) (fourDigitsAscii (v.toNat % 10000)) hlen4 rb1
        h8_1 h9_1 h10_1 h11_1 h12_1 h13_1 h14_1 h15_1 h16_1
      have hle2 : ¬ (v.toNat / 10000 > 9999999) := by omega
      simp only [hle2, ↓reduceIte] at hstep2
      refine Reaches.mono_pre (by sep_perm)
        (Reaches.bind (Reaches.frame (ctx ∗ StackBelow rb0.sp 0) hstep2) fun pc2 => ?_)
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc2 => ?_)
      rw [hpc2]
      refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb2 => ?_)
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _))
        (Reaches.pure_left fun ⟨hcs2, h0_2, h1_2, h2_2, h30_2, h8_2, h9_2, h10_2, _, _, _, _, _, _⟩ => ?_)
      have hdiv2 : v.toNat / 10000 / 10000 < 1000 := by omega
      have hlen8 : (fourDigitsAscii (v.toNat / 10000 % 10000) ++ fourDigitsAscii (v.toNat % 10000)).length = 8 := by
        simp [fourDigitsAscii, twoDigitsAscii]
      have htail := u32_tail_lt1000 (onExit := onExit) hcode hlut v bufPtr bufLen (v.toNat / 10000 / 10000) hdiv2 8
        (by split; omega; split <;> omega)
        (fourDigitsAscii (v.toNat / 10000 % 10000) ++ fourDigitsAscii (v.toNat % 10000)) hlen8
        (fun hv0 => by omega) rb2 (by rw [h0_2, h0_1]; exact hx0) (h1_2.trans h1_1) (h2_2.trans (h2_1.trans hx2))
        h8_2 h9_2 h10_2
      have hout :
          ((if v.toNat / 10000 / 10000 = 0 ∧ v.toNat ≠ 0 then [] else formatDecimalNat (v.toNat / 10000 / 10000)) ++
            (fourDigitsAscii (v.toNat / 10000 % 10000) ++ fourDigitsAscii (v.toNat % 10000))) =
          formatDecimalNat v.toNat := by
        rw [formatDecimalNat_ge_1000 hv1000]
        have h1 : v.toNat / 10000 ≠ 0 := by omega
        simp only [h1, ↓reduceIte]
        rw [formatDecimalNat_ge_1000 (by omega : 1000 ≤ v.toNat / 10000), List.append_assoc]
        by_cases h2 : v.toNat / 10000 / 10000 = 0
        · simp [h2]; intro h; omega
        · simp [h2]
      rw [hout, hcs2.sp_eq, hcs1.sp_eq, h30_2, h30_1] at htail
      refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) htail)
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun hcs => pure_intro (by
        have hcs12 : CalleeSavedPreserved rb0 rb2 :=
          CalleeSavedPreserved.trans (by constructor <;> rfl) (CalleeSavedPreserved.trans hcs1 hcs2)
        cases hcs; constructor <;> simp_all [hcs12.x19_eq, hcs12.x20_eq, hcs12.x21_eq, hcs12.x22_eq,
          hcs12.x23_eq, hcs12.x24_eq, hcs12.x25_eq, hcs12.x26_eq, hcs12.x27_eq, hcs12.x28_eq,
          hcs12.x29_eq, hcs12.sp_eq, hcs12.d8_eq, hcs12.d9_eq, hcs12.d10_eq, hcs12.d11_eq,
          hcs12.d12_eq, hcs12.d13_eq, hcs12.d14_eq, hcs12.d15_eq])) Entails.rfl
    · -- `1000 ≤ v ≤ 9,999,999`: directly to `+0x84`
      simp only [hgt, ↓reduceIte]
      have hdiv1 : v.toNat / 10000 < 1000 := by omega
      have hlen4 : (fourDigitsAscii (v.toNat % 10000)).length = 4 := by simp [fourDigitsAscii, twoDigitsAscii]
      have htail := u32_tail_lt1000 (onExit := onExit) hcode hlut v bufPtr bufLen (v.toNat / 10000) hdiv1 4
        (by split; omega; split <;> omega)
        (fourDigitsAscii (v.toNat % 10000)) hlen4 (fun hv0 => by omega) rb1
        (by rw [h0_1]; exact hx0) h1_1 (h2_1.trans hx2) h8_1 h9_1 h10_1
      have hout :
          ((if v.toNat / 10000 = 0 ∧ v.toNat ≠ 0 then [] else formatDecimalNat (v.toNat / 10000)) ++
            fourDigitsAscii (v.toNat % 10000)) = formatDecimalNat v.toNat := by
        rw [formatDecimalNat_ge_1000 hv1000]
        by_cases h1 : v.toNat / 10000 = 0
        · simp [h1]; intro h; omega
        · simp [h1]
      rw [hout, hcs1.sp_eq, h30_1] at htail
      refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) htail)
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun hcs => pure_intro (by
        have hcs01 : CalleeSavedPreserved rb0 rb1 :=
          CalleeSavedPreserved.trans (by constructor <;> rfl) hcs1
        cases hcs; constructor <;> simp_all [hcs01.x19_eq, hcs01.x20_eq, hcs01.x21_eq, hcs01.x22_eq,
          hcs01.x23_eq, hcs01.x24_eq, hcs01.x25_eq, hcs01.x26_eq, hcs01.x27_eq, hcs01.x28_eq,
          hcs01.x29_eq, hcs01.sp_eq, hcs01.d8_eq, hcs01.d9_eq, hcs01.d10_eq, hcs01.d11_eq,
          hcs01.d12_eq, hcs01.d13_eq, hcs01.d14_eq, hcs01.d15_eq])) Entails.rfl

/-- Symbol-level proof of `fmtDecimalU32Spec` for
    `_RNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4__fmt`. -/
@[fn_spec "_RNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4__fmt"]
theorem fmt_decimal_u32_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v : BitVec 32) (bufPtr bufLen : BitVec 64)
    (hsym : pl.symAddr "_RNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4__fmt" =
      pl.atomAddr rNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4_fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4_fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtNtNtCs2kXltWtc1W_4core3fmt3num3impm4__fmt")
      ctx (fmtDecimalU32Spec v bufPtr bufLen) := by
  rw [hsym]
  exact fmt_decimal_u32_atom_ok onExit pl ctx v bufPtr bufLen hcode hlut

end

end VerifiedLibraries.RustStd
