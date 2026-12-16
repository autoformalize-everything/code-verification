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
# Decimal Formatting Leaf: `core::fmt::num::imp::u8::__fmt` (`132 B`)

Exact 3-range (`< 10`, `10..99`, `100..255`) placement-generic `AtomSep` specification for
`core::fmt::num::imp::u8::__fmt` (`stackNeed := 0`, 0 loops): formats `v : BitVec 8` into the
suffix of `[bufPtr, bufPtr + bufLen)` (`3 ≤ bufLen.toNat`) using the 200-byte lookup table
`core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom`, returning
`(bufPtr + (bufLen - digits.length), digits.length)` in `(x0, x1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.RustStd.Pure

public section

/-- AAPCS64 contract for `core::fmt::num::imp::u8::__fmt` writing decimal digits into the suffix of
    a caller-provided scratch buffer of at least 3 bytes. -/
@[expose] def fmtDecimalU8Spec (v : BitVec 8) (bufPtr bufLen : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0.truncate 8 = v ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen ∧ 3 ≤ bufLen.toNat⌝ ∗
    ptsToUninit bufPtr bufLen.toNat
  post _ rb :=
    let ds := formatDecimalNat v.toNat
    ⌜rb.x0 = bufPtr + (bufLen - BitVec.ofNat 64 ds.length) ∧ rb.x1 = BitVec.ofNat 64 ds.length⌝ ∗
    ptsToUninit bufPtr (bufLen.toNat - ds.length) ∗
    ptsTo (bufPtr + (bufLen - BitVec.ofNat 64 ds.length)) .full ds

#derive_abi_frames fmtDecimalU8Spec

end

/-! ## Private LUT & Buffer Helpers -/

private abbrev decLutU8Atom : ObjDataAtom :=
  core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

private abbrev decLutU8AtomId : AtomId :=
  core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId

private abbrev fmtU8Atom : CodeAtom :=
  rNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4_fmtAtom

private theorem decLutU8Atom_bytes_eq : decLutU8Atom.bytes = decDigitsLut := by decide +kernel

private theorem decDigitsLut_take1_odd_u8 {k : Nat} (hk : k < 100) :
    (decDigitsLut.drop (2 * k + 1)).take 1 = [digitAscii (k % 10)] := by
  revert hk
  suffices ∀ j : Fin 100, (decDigitsLut.drop (2 * j.val + 1)).take 1 = [digitAscii (j.val % 10)] by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

private theorem decLutU8_odd (pl : LinkPlacement) (k : Nat) (hk : k < 10) :
    RODataAtomLoaded decLutU8Atom pl ⊢
    ptsToU8 (pl.atomAddr decLutU8AtomId + BitVec.ofNat 64 (2 * k + 1)) .discarded (digitAscii k) := by
  have hex := roDataAtomLoaded_extract_slice (atom := decLutU8Atom) (pl := pl)
    (off := 2 * k + 1) (len := 1) (by change (2 * k + 1) + 1 ≤ 200; omega) rfl (by decide +kernel)
  change RODataAtomLoaded decLutU8Atom pl ⊢
    ptsTo (pl.atomAddr decLutU8AtomId + BitVec.ofNat 64 (2 * k + 1)) .discarded [digitAscii k]
  rw [decLutU8Atom_bytes_eq, decDigitsLut_take1_odd_u8 (by omega), Nat.mod_eq_of_lt hk] at hex
  exact hex

private def u16PairU8 (b0 b1 : BitVec 8) : BitVec 16 := b1 ++ b0

private theorem leBytes16_u16PairU8 (b0 b1 : BitVec 8) :
    leBytes16 (u16PairU8 b0 b1) = [b0, b1] := by
  simp only [leBytes16, u16PairU8, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

private theorem decLutU8_pair (pl : LinkPlacement) (k : Nat) (hk : k < 100) :
    RODataAtomLoaded decLutU8Atom pl ⊢
    ptsToU16 (pl.atomAddr decLutU8AtomId + BitVec.ofNat 64 (2 * k)) .discarded
      (u16PairU8 (digitAscii (k / 10)) (digitAscii (k % 10))) := by
  have hex := roDataAtomLoaded_extract_slice (atom := decLutU8Atom) (pl := pl)
    (off := 2 * k) (len := 2) (by change 2 * k + 2 ≤ 200; omega) rfl (by decide +kernel)
  change RODataAtomLoaded decLutU8Atom pl ⊢
    ptsTo (pl.atomAddr decLutU8AtomId + BitVec.ofNat 64 (2 * k)) .discarded
      (leBytes16 (u16PairU8 (digitAscii (k / 10)) (digitAscii (k % 10))))
  rw [leBytes16_u16PairU8]
  rw [decLutU8Atom_bytes_eq, decDigitsLut_pair hk] at hex
  exact hex

private theorem split_uninit_tail_u8 (bufPtr bufLen : BitVec 64) (d : Nat) (hd : d ≤ bufLen.toNat) :
    ptsToUninit bufPtr bufLen.toNat =
      ptsToUninit bufPtr (bufLen.toNat - d) ∗ ptsToUninit (bufPtr + (bufLen - BitVec.ofNat 64 d)) d := by
  have h1 := ptsToUninit_split bufPtr (bufLen.toNat - d) d (by omega)
  rw [show bufLen.toNat - d + d = bufLen.toNat by omega] at h1
  have haddr : BitVec.ofNat 64 (bufLen.toNat - d) = bufLen - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := bufLen.isLt; omega
  rwa [haddr] at h1

private theorem u8_tail_helper {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded fmtU8Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutU8Atom pl)
    (bufPtr bufLen : BitVec 64) (k : Nat) (hk : k < 10)
    (d : Nat) (hd : d + 1 ≤ bufLen.toNat)
    (acc : List (BitVec 8)) (hacc : acc.length = d)
    (rb : MachineRegs)
    (hx1 : rb.x1 = bufPtr) (hx2 : rb.x2 = bufLen)
    (hx8 : rb.x8 = pl.atomAddr decLutU8AtomId)
    (hx9 : rb.x9 = bufLen - BitVec.ofNat 64 d)
    (hx10 : rb.x10.truncate 7 = BitVec.ofNat 7 k) :
    Reaches onExit (pl.atomAddr fmtU8Atom.id + 0x60#64)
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
  have hdup : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr decLutU8AtomId + BitVec.ofNat 64 (2 * k + 1))
      .discarded (digitAscii k) :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
      (sepConj_mono Entails.rfl (Entails.trans hlut (decLutU8_odd pl k hk)))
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
  sym_steps 3
  have hubfiz : (rb.x10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)) <<< 1 = BitVec.ofNat 64 (2 * k) := by
    have h127 : BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1) = 127#64 := rfl
    rw [h127]
    apply BitVec.eq_of_toNat_eq
    have htr : (rb.x10 &&& 127#64).toNat = (rb.x10.truncate 7).toNat := by
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
      exact Nat.and_two_pow_sub_one_eq_mod rb.x10.toNat 7
    rw [BitVec.toNat_shiftLeft, htr, hx10]
    simp only [BitVec.toNat_ofNat]; omega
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

/-! ## Public `AtomSep` Theorems -/

public section

/-- Atom-level proof of `fmtDecimalU8Spec` for `core::fmt::num::imp::u8::__fmt`. -/
theorem fmt_decimal_u8_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v : BitVec 8) (bufPtr bufLen : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4_fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4_fmtAtom.id)
      ctx (fmtDecimalU8Spec v bufPtr bufLen) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [fmtDecimalU8Spec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 8 = v ∧ rb0.x1 = bufPtr ∧ rb0.x2 = bufLen ∧ 3 ≤ bufLen.toNat⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToUninit bufPtr bufLen.toNat))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlen3⟩ => ?_)
  have hbuf_lt := bufLen.isLt
  have hv_lt := v.isLt
  have hand_ff : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 1095216660735#64) =
      BitVec.zeroExtend 32 v := by
    rw [← hx0]; bv_solve
  sym_steps 6
  sym_branch hlo
  · -- Case `v < 10`
    have hv10 : v.toNat < 10 := by
      rw [hand_ff] at hlo
      have h : (BitVec.zeroExtend 32 v).toNat < (BitVec.truncate 32 10#64).toNat := by
        simpa [BitVec.lt_def] using hlo
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      omega
    rw [formatDecimalNat_lt_10 hv10]
    simp only [List.length_singleton]
    have htr7 : (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0)))).truncate 7 =
        BitVec.ofNat 7 v.toNat := by
      apply BitVec.eq_of_toNat_eq
      have h8 := congrArg BitVec.toNat hx0
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_or,
        BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or] at h8 ⊢
      omega
    have hemp : ptsTo (bufPtr + (bufLen - 0#64)) .full [] = emp := ptsTo_nil _ _
    have hsimd_eq :
        (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
          rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
          rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
          rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
        rb0.simd := rfl
    sym_step; sym_branch hzero
    · -- `v == 0` -> `+0x60`
      rw [hsimd_eq]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
        (Reaches.mono_post (fun pc' => ?_)
          (u8_tail_helper hcode hlut bufPtr bufLen v.toNat hv10 0 (by omega) [] rfl
            { rb0 with
              x8 := pl.atomAddr decLutU8AtomId, x9 := rb0.x2,
              x10 := BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))),
              x11 := BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 1095216660735#64)),
              pstate := logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 1095216660735#64)) }
            hx1 hx2 rfl (by rw [hx2]; bv_omega) htr7))
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun hcs => pure_intro (by
        cases hcs; constructor <;> assumption)) Entails.rfl
    · -- `1 ≤ v < 10`: tests `w10 & 0xff`, which is non-zero -> `+0x60`
      sym_step; sym_branch hnz10
      · rw [hsimd_eq]
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
          (Reaches.mono_post (fun pc' => ?_)
            (u8_tail_helper hcode hlut bufPtr bufLen v.toNat hv10 0 (by omega) [] rfl
              { rb0 with
                x8 := pl.atomAddr decLutU8AtomId, x9 := rb0.x2,
                x10 := BitVec.zeroExtend 64 (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))),
                x11 := BitVec.zeroExtend 64 (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 1095216660735#64)),
                pstate := logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))) &&& 1095216660735#64)) }
              hx1 hx2 rfl (by rw [hx2]; bv_omega) htr7))
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
        exact sepConj_mono (pure_elim fun hcs => pure_intro (by
          cases hcs; constructor <;> assumption)) Entails.rfl
      · exfalso
        have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 1095216660735#64) ≠ 0#32 := by
          simpa using hzero
        have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))) &&& 1095216660735#64) = 0#32 := by
          simpa using hnz10
        apply h1; rw [← h2]; bv_solve
  · -- Case `10 ≤ v < 256`
    have hv10 : 10 ≤ v.toNat := by
      rw [hand_ff] at hlo
      have h : ¬ (BitVec.zeroExtend 32 v).toNat < (BitVec.truncate 32 10#64).toNat := by
        simpa [BitVec.lt_def] using hlo
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      omega
    have hr_lt : v.toNat % 100 < 100 := Nat.mod_lt _ (by omega)
    have hdup2 : ctx ⊢ ctx ∗ ptsToU16 (pl.atomAddr decLutU8AtomId + BitVec.ofNat 64 (2 * (v.toNat % 100)))
        .discarded (u16PairU8 (digitAscii ((v.toNat % 100) / 10)) (digitAscii ((v.toNat % 100) % 10))) :=
      Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx)
        (sepConj_mono Entails.rfl (Entails.trans hlut (decLutU8_pair pl (v.toNat % 100) hr_lt)))
    rw [split_uninit_tail_u8 bufPtr bufLen 2 (by omega)]
    refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup2 Entails.rfl) (by sep_perm)) ?_
    sym_steps 7
    have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    simp only [hubfm_t, ↓reduceIte, hand_ff]
    have hq_val :
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 + BitVec.zeroExtend 32 v * BitVec.truncate 32 41#64) >>> 12)) =
        BitVec.ofNat 64 (v.toNat / 100) := by
      suffices ∀ x : BitVec 8,
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
            (BitVec.truncate 32 0#64 + BitVec.zeroExtend 32 x * BitVec.truncate 32 41#64) >>> 12)) =
          BitVec.ofNat 64 (x.toNat / 100) from this v
      decide +kernel
    rw [hq_val]
    have hrem_val :
        BitVec.zeroExtend 64
          (BitVec.truncate 32 rb0.x0 -
            BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100)) * BitVec.truncate 32 100#64) &&& 255#64 =
        BitVec.ofNat 64 (v.toNat % 100) := by
      have hmask : ∀ y : BitVec 32, BitVec.zeroExtend 64 y &&& 255#64 = BitVec.zeroExtend 64 (BitVec.truncate 8 y) := by
        intro y; bv_solve
      have h8sub : ∀ (a b : BitVec 32), BitVec.truncate 8 (a - b * 100#32) =
          BitVec.truncate 8 a - BitVec.truncate 8 b * 100#8 := by
        intro a b; bv_solve
      have h8x : BitVec.truncate 8 (BitVec.truncate 32 rb0.x0) = v := by rw [← hx0]; bv_solve
      have h8q : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) =
          BitVec.ofNat 8 (v.toNat / 100) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 32)]
      have h100 : BitVec.truncate 32 100#64 = 100#32 := rfl
      rw [hmask, h100, h8sub, h8x, h8q]
      have hv_mod : v - BitVec.ofNat 8 (v.toNat / 100) * 100#8 = BitVec.ofNat 8 (v.toNat % 100) := by
        suffices ∀ x : BitVec 8, x - BitVec.ofNat 8 (x.toNat / 100) * 100#8 = BitVec.ofNat 8 (x.toNat % 100) from this v
        decide +kernel
      rw [hv_mod]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : v.toNat % 100 < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega : v.toNat % 100 < 2 ^ 64)]
    have hq_norm : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) =
        BitVec.ofNat 64 (v.toNat / 100) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 64)]
    have hshl2 : BitVec.ofNat 64 (v.toNat % 100) <<< 1 = BitVec.ofNat 64 (2 * (v.toNat % 100)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    rw [hrem_val, hq_norm, hx1, hx2, ← hshl2]
    sym_steps 3
    have htr16 : BitVec.truncate 16 (BitVec.zeroExtend 64
        (u16PairU8 (digitAscii ((v.toNat % 100) / 10)) (digitAscii ((v.toNat % 100) % 10)))) =
        u16PairU8 (digitAscii ((v.toNat % 100) / 10)) (digitAscii ((v.toNat % 100) % 10)) := by bv_omega
    rw [htr16]
    sym_branch hzero
    · exfalso
      have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) &&& 1095216660735#64) = 0#32 := by
        simpa using hzero
      rw [hand_ff] at h1
      have h2 := congrArg BitVec.toNat h1
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2; omega
    · sym_step; sym_branch hq_nz
      · -- `100 ≤ v < 256` -> `+0x60`
        have hv100 : 100 ≤ v.toNat := by
          have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) &&& 1095216660735#64) ≠ 0#32 := by
            simpa using hq_nz
          exact Classical.byContradiction fun hlt100 => by
            have hdiv0 : v.toNat / 100 = 0 := by omega
            apply h1; rw [hdiv0]; decide
        rw [formatDecimalNat_100_to_999 hv100 (by omega)]
        simp only [List.length_cons, List.length_nil, twoDigitsAscii]
        rw [ptsToU16, leBytes16_u16PairU8]
        have hsimd_eq :
            (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
              rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
              rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
              rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
            rb0.simd := rfl
        rw [hsimd_eq]
        refine Reaches.mono_pre (by sep_perm)
          (Reaches.mono_post (fun pc' => ?_)
            (u8_tail_helper hcode hlut bufPtr bufLen (v.toNat / 100) (by omega) 2 (by omega)
              [digitAscii (v.toNat % 100 / 10), digitAscii (v.toNat % 100 % 10)] rfl
              { rb0 with
                x1 := bufPtr, x2 := bufLen,
                x8 := pl.atomAddr decLutU8AtomId, x9 := bufLen - 2#64,
                x10 := BitVec.ofNat 64 (v.toNat / 100),
                x11 := BitVec.zeroExtend 64 (u16PairU8 (digitAscii ((v.toNat % 100) / 10)) (digitAscii ((v.toNat % 100) % 10))),
                pstate := logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) &&& 1095216660735#64)) }
              rfl rfl rfl rfl
              (by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate])))
        refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
        exact sepConj_mono (pure_elim fun hcs => pure_intro (by
          cases hcs; constructor <;> assumption)) Entails.rfl
      · -- `10 ≤ v < 100` -> return `(bufPtr + (bufLen - 2), 2)`
        have hv100 : v.toNat < 100 := by
          have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v.toNat / 100))) &&& 1095216660735#64) = 0#32 := by
            simpa using hq_nz
          have hcases : v.toNat / 100 = 0 ∨ v.toNat / 100 = 1 ∨ v.toNat / 100 = 2 := by omega
          rcases hcases with h | h | h
          · omega
          · rw [h] at h1; exact absurd h1 (by decide)
          · rw [h] at h1; exact absurd h1 (by decide)
        rw [formatDecimalNat_10_to_99 hv10 hv100]
        simp only [twoDigitsAscii, List.length_cons, List.length_nil]
        have hmod : v.toNat % 100 = v.toNat := Nat.mod_eq_of_lt hv100
        rw [hmod, ptsToU16, leBytes16_u16PairU8]
        sym_steps
        have hlen2 : bufLen - (bufLen - 2#64) = 2#64 := by bv_omega
        rw [hlen2]
        sym_ret!

/-- Symbol-level proof of `fmtDecimalU8Spec` for
    `_RNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4__fmt`. -/
@[fn_spec "_RNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4__fmt"]
theorem fmt_decimal_u8_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (v : BitVec 8) (bufPtr bufLen : BitVec 64)
    (hsym : pl.symAddr "_RNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4__fmt" =
      pl.atomAddr rNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4_fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4_fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtCs2kXltWtc1W_4core3fmt3num3imph4__fmt")
      ctx (fmtDecimalU8Spec v bufPtr bufLen) := by
  rw [hsym]
  exact fmt_decimal_u8_atom_ok onExit pl ctx v bufPtr bufLen hcode hlut

end

end VerifiedLibraries.RustStd
