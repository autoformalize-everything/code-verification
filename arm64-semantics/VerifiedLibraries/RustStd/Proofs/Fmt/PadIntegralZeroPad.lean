/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralSigned

import ProofLib.Sep.Tactics

/-!
# Zero-Padded `core::fmt::Formatter::pad_integral` (`VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralZeroPad`)

Verifies `core::fmt::Formatter::pad_integral` on the non-negative, non-alternate,
zero-padded (`ZERO_PAD` bit 24 = 1, `SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0)
path for an arbitrary 16-bit minimum `width` and arbitrary ignored `(x2, x3)` prefix
arguments:
- When `width.toNat ≤ digits.length`: runs the fast unpadded path (`write_prefix` +
  tail call to `vt.writeStrFn`).
- When `digits.length < width.toNat`: mutates `Formatter.flags`, calls `write_prefix`,
  writes `width.toNat - digits.length` ASCII `'0'` (`0x30#8`) characters via
  `vt.writeCharFn`, writes `digits` via `vt.writeStrFn`, and restores `Formatter.flags`
  on success.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

/-- Repeatedly writing ASCII byte `ch` `n` times via `onWrite`, stopping immediately
    on the first `failed = true` result. -/
@[expose] def WriteRepeatCharRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (ch : BitVec 8) : Nat → σ → σ → Bool → Prop
  | 0, s, s_out, failed => failed = false ∧ s_out = s
  | n + 1, s, s_out, failed =>
      (failed = true ∧ onWrite s [ch] s_out true) ∨
      ∃ s_mid : σ, onWrite s [ch] s_mid false ∧ WriteRepeatCharRel onWrite ch n s_mid s_out failed

/-- State-transition relation for zero-padded `Formatter::pad_integral`: writes
    `width - digits.length` leading `'0'` bytes via `write_char`, and on success writes
    `digits` via `write_str`. -/
@[expose] def PadIntegralZeroPadRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (width : Nat) (digits : List (BitVec 8)) (s s_out : σ) (failed : Bool) : Prop :=
  let padCount := width - digits.length
  (failed = true ∧ WriteRepeatCharRel onWrite 0x30#8 padCount s s_out true) ∨
  ∃ s_mid : σ,
    WriteRepeatCharRel onWrite 0x30#8 padCount s s_mid false ∧
    onWrite s_mid digits s_out failed

/-- Post-call `Formatter.flags` field after zero-padded `Formatter::pad_integral`.
    On success (or when `width.toNat ≤ digits.length`), `flags` is unchanged; on an I/O
    error during the zero-pad branch, `Formatter.flags` retains the temporary zero-fill
    value written before `write_prefix`. -/
@[expose] def zeroPadFlagsPost (flags : BitVec 32) (width : BitVec 16)
    (digitsLen : Nat) (failed : Bool) : BitVec 32 :=
  if failed && decide (digitsLen < width.toNat) then
    ((flags &&& 0x9fe00000#32) ||| 0x30#32) ||| 0x20000000#32
  else
    flags

@[simp] theorem zeroPadFlagsPost_false (flags : BitVec 32) (width : BitVec 16) (digitsLen : Nat) :
    zeroPadFlagsPost flags width digitsLen false = flags :=
  rfl

@[simp] theorem PadIntegralZeroPadRel_of_le {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    {width : Nat} {digits : List (BitVec 8)} (hle : width ≤ digits.length)
    (s s_out : σ) (failed : Bool) :
    PadIntegralZeroPadRel onWrite width digits s s_out failed ↔ onWrite s digits s_out failed := by
  have hsub : width - digits.length = 0 := Nat.sub_eq_zero_of_le hle
  unfold PadIntegralZeroPadRel
  rw [hsub]
  simp [WriteRepeatCharRel]

/-- For an infallible byte-appending writer (`toBytes s' = toBytes s ++ bs`),
    `WriteRepeatCharRel` appends `List.replicate n ch`. -/
theorem WriteRepeatCharRel_append {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    (toBytes : σ → List (BitVec 8))
    (hAppend : ∀ s bs s' failed, onWrite s bs s' failed →
      failed = false ∧ toBytes s' = toBytes s ++ bs)
    (ch : BitVec 8) :
    ∀ (n : Nat) (s s_out : σ) (failed : Bool),
      WriteRepeatCharRel onWrite ch n s s_out failed →
      failed = false ∧ toBytes s_out = toBytes s ++ List.replicate n ch
  | 0, s, s_out, failed, h => by
      rcases h with ⟨rfl, rfl⟩
      simp
  | n + 1, s, s_out, failed, h => by
      rcases h with ⟨rfl, h1⟩ | ⟨s_mid, h1, hrest⟩
      · have ⟨hf, _⟩ := hAppend _ _ _ _ h1
        cases hf
      · have ⟨_, h1b⟩ := hAppend _ _ _ _ h1
        have ⟨hf, hrb⟩ := WriteRepeatCharRel_append toBytes hAppend ch n s_mid s_out failed hrest
        refine ⟨hf, ?_⟩
        rw [hrb, h1b, List.replicate_succ, List.append_assoc]
        rfl

/-- For an infallible byte-appending writer, `PadIntegralZeroPadRel` never fails and
    appends `List.replicate (width - digits.length) 0x30#8 ++ digits`. -/
theorem PadIntegralZeroPadRel_append {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    (toBytes : σ → List (BitVec 8))
    (hAppend : ∀ s bs s' failed, onWrite s bs s' failed →
      failed = false ∧ toBytes s' = toBytes s ++ bs)
    (width : Nat) (digits : List (BitVec 8)) (s s_out : σ) (failed : Bool)
    (h : PadIntegralZeroPadRel onWrite width digits s s_out failed) :
    failed = false ∧
      toBytes s_out = toBytes s ++ List.replicate (width - digits.length) 0x30#8 ++ digits := by
  rcases h with ⟨rfl, hrep⟩ | ⟨s_mid, hrep, hdig⟩
  · have ⟨hf, _⟩ := WriteRepeatCharRel_append toBytes hAppend 0x30#8 _ _ _ _ hrep
    cases hf
  · have ⟨_, hrepB⟩ := WriteRepeatCharRel_append toBytes hAppend 0x30#8 _ _ _ _ hrep
    have ⟨hf, hdigB⟩ := hAppend _ _ _ _ hdig
    refine ⟨hf, ?_⟩
    rw [hdigB, hrepB]

/-- AAPCS64 contract for `core::fmt::Formatter::pad_integral` on the non-negative,
    non-alternate, zero-padded path (`ZERO_PAD` bit 24 = 1, `SIGN_PLUS` bit 21 = 0,
    `ALTERNATE` bit 23 = 0, `w1 = 1#32`, arbitrary 16-bit `width`, arbitrary ignored
    `(x2, x3)` prefix arguments). Requires `.full` ownership of `Formatter` because
    the zero-pad branch temporarily updates `Formatter.flags`. -/
@[expose] def padIntegralZeroPadSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8))
    (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max 48 (Nat.max vt.writeCharStackNeed vt.stackNeed)
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      flags &&& 0x00200000#32 = 0#32 ∧
      flags &&& 0x00800000#32 = 0#32 ∧
      flags &&& 0x01000000#32 ≠ 0#32 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digits.length < 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo digitsPtr ddq digits ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜PadIntegralZeroPadRel vt.onWrite width.toNat digits s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr
        (zeroPadFlagsPost flags width digits.length failed) width prec) ∗
      vt.recv dataPtr s' failed

#derive_abi_frames padIntegralZeroPadSpec

end

private abbrev padAtom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom
private abbrev wpAtom := rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom

private theorem fmt_split_fields (fmtPtr dataPtr vtPtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    ptsTo fmtPtr .full (formatterBytes dataPtr vtPtr flags width prec) =
      (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
       ptsTo (fmtPtr + 8#64) .full (leBytes64 vtPtr) ∗
       ptsTo (fmtPtr + 16#64) .full (leBytes32 flags) ∗
       ptsTo (fmtPtr + 20#64) .full (leBytes16 width) ∗
       ptsTo (fmtPtr + 22#64) .full (leBytes16 prec)) := by
  unfold formatterBytes
  have h1 := ptsTo_append (addr := fmtPtr) (dq := .full) (bs1 := leBytes64 dataPtr)
    (bs2 := leBytes64 vtPtr ++ (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec))) (by simp)
  have h2 := ptsTo_append (addr := fmtPtr + 8#64) (dq := .full) (bs1 := leBytes64 vtPtr)
    (bs2 := leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) (by simp)
  have h3 := ptsTo_append (addr := fmtPtr + 16#64) (dq := .full) (bs1 := leBytes32 flags)
    (bs2 := leBytes16 width ++ leBytes16 prec) (by simp)
  have h4 := ptsTo_append (addr := fmtPtr + 20#64) (dq := .full) (bs1 := leBytes16 width)
    (bs2 := leBytes16 prec) (by simp)
  have ha1 : fmtPtr + BitVec.ofNat 64 (leBytes64 dataPtr).length = fmtPtr + 8#64 := rfl
  have ha2 : (fmtPtr + 8#64) + BitVec.ofNat 64 (leBytes64 vtPtr).length = fmtPtr + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha3 : (fmtPtr + 16#64) + BitVec.ofNat 64 (leBytes32 flags).length = fmtPtr + 20#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha4 : (fmtPtr + 20#64) + BitVec.ofNat 64 (leBytes16 width).length = fmtPtr + 22#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h1, ha1, h2, ha2, h3, ha3, h4, ha4]

private theorem fmt_pair_8_24 (fmtPtr vtPtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    (ptsTo (fmtPtr + 8#64) .full (leBytes64 vtPtr) ∗
     ptsTo (fmtPtr + 16#64) .full (leBytes32 flags) ∗
     ptsTo (fmtPtr + 20#64) .full (leBytes16 width) ∗
     ptsTo (fmtPtr + 22#64) .full (leBytes16 prec)) =
    (ptsTo (fmtPtr + 8#64) .full (leBytes64 vtPtr) ∗
     ptsTo (fmtPtr + 16#64) .full (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec))) := by
  have h3 := ptsTo_append (addr := fmtPtr + 16#64) (dq := .full) (bs1 := leBytes32 flags)
    (bs2 := leBytes16 width ++ leBytes16 prec) (by simp)
  have h4 := ptsTo_append (addr := fmtPtr + 20#64) (dq := .full) (bs1 := leBytes16 width)
    (bs2 := leBytes16 prec) (by simp)
  have ha3 : (fmtPtr + 16#64) + BitVec.ofNat 64 (leBytes32 flags).length = fmtPtr + 20#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha4 : (fmtPtr + 20#64) + BitVec.ofNat 64 (leBytes16 width).length = fmtPtr + 22#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h3, ha3, h4, ha4]

private theorem packFlagsWidthPrec_trunc32 (flags : BitVec 32) (width prec : BitVec 16) :
    (Arm64.word64OfBytesLE (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) 0).truncate 32 = flags := by
  have h1 : AsmCore.word32OfBytesLE (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) 0 = flags := by
    have := AtomSep.Pure.word32OfBytesLE_leBytes32 flags
    simpa [AsmCore.word32OfBytesLE, leBytes32, List.getD, List.cons_append] using this
  have h2 : (AsmCore.word32OfBytesLE (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) 4 ++
      AsmCore.word32OfBytesLE (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) 0).truncate 32 =
      AsmCore.word32OfBytesLE (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    by_cases hi : i < 32 <;> simp [hi]
  exact h2.trans h1

private theorem leBytes64_packFlagsWidthPrec (flags : BitVec 32) (width prec : BitVec 16) :
    leBytes64 (Arm64.word64OfBytesLE (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) 0) =
      leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec) := by
  have h := AtomSep.Pure.leBytes64_word64OfBytesLE
    (xs := leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) (off := 0) (by simp)
  simpa [List.take_of_length_le] using h

private theorem flagsMut_step_eq (flags : BitVec 32) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 flags &&& BitVec.zeroExtend 64 (BitVec.truncate 32 2682257408#64))) |||
            206158430256#64)) |||
        2305843009750564864#64) =
    ((flags &&& 0x9fe00000#32) ||| 0x30#32) ||| 0x20000000#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt64 : i < 64 := by omega
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, hi, hlt64, decide_true, Bool.true_and]
  have h1 : (2682257408#64 : BitVec 64).getLsbD i = (0x9fe00000#32 : BitVec 32).getLsbD i := by
    have : ∀ j : Fin 32, (2682257408#64 : BitVec 64).getLsbD j.1 = (0x9fe00000#32 : BitVec 32).getLsbD j.1 := by decide
    exact this ⟨i, hi⟩
  have h2 : (206158430256#64 : BitVec 64).getLsbD i = (0x30#32 : BitVec 32).getLsbD i := by
    have : ∀ j : Fin 32, (206158430256#64 : BitVec 64).getLsbD j.1 = (0x30#32 : BitVec 32).getLsbD j.1 := by decide
    exact this ⟨i, hi⟩
  have h3 : (2305843009750564864#64 : BitVec 64).getLsbD i = (0x20000000#32 : BitVec 32).getLsbD i := by
    have : ∀ j : Fin 32, (2305843009750564864#64 : BitVec 64).getLsbD j.1 = (0x20000000#32 : BitVec 32).getLsbD j.1 := by decide
    exact this ⟨i, hi⟩
  rw [h1, h2, h3]

private theorem trunc16_of_trunc32 (x : BitVec 64) :
    BitVec.truncate 16 x = BitVec.truncate 16 (BitVec.truncate 32 x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

private theorem mask_281470681808895_trunc32 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 281470681808895#64) =
      BitVec.zeroExtend 32 (BitVec.truncate 16 x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt64 : i < 64 := by omega
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, hlt64, decide_true, Bool.true_and]
  have hm : (281470681808895#64 : BitVec 64).getLsbD i = decide (i < 16) := by
    have : ∀ j : Fin 32, (281470681808895#64 : BitVec 64).getLsbD j.1 = decide (j.1 < 16) := by decide
    exact this ⟨i, hi⟩
  rw [hm, Bool.and_comm]

private theorem sp_sub_112_mod16 {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0) (_hge : 112 ≤ sp0.toNat) :
    (sp0 - 112#64).toNat % 16 = 0 := by
  have h112 : (112#64 : BitVec 64).toNat = 112 := rfl
  have hlt := sp0.isLt
  rw [BitVec.toNat_sub, h112]
  omega

private theorem savedPairAddr_eq (sp0 : BitVec 64) :
    (sp0 - 112#64 + 8#64 = sp0 - 104#64) ∧
    (sp0 - 112#64 + 16#64 = sp0 - 96#64) ∧
    (sp0 - 112#64 + 32#64 = sp0 - 80#64) ∧
    (sp0 - 112#64 + 32#64 + 16#64 = sp0 - 64#64) ∧
    (sp0 - 112#64 + 32#64 + 16#64 + 16#64 = sp0 - 48#64) ∧
    (sp0 - 112#64 + 32#64 + 16#64 + 16#64 + 16#64 = sp0 - 32#64) ∧
    (sp0 - 112#64 + 32#64 + 16#64 + 16#64 + 16#64 + 16#64 = sp0 - 16#64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)

private theorem flags_bit23_false {flags : BitVec 32} (hAlt : flags &&& 0x00800000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags).getLsbD 23 = false := by
  have h := congrArg (·.getLsbD 23) hAlt
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h
  have h1 : (0x00800000#32 : BitVec 32).getLsbD 23 = true := by decide
  rw [h1, Bool.and_true] at h
  rw [BitVec.getLsbD_setWidth]
  simpa [BitVec.getLsbD_eq_getElem] using h

private theorem flags_bit24_true {flags : BitVec 32} (hZeroPad : flags &&& 0x01000000#32 ≠ 0#32) :
    (BitVec.zeroExtend 64 flags).getLsbD 24 = true := by
  have hb : flags.getLsbD 24 = true := by
    cases h : flags.getLsbD 24 with
    | true => rfl
    | false =>
      exfalso; apply hZeroPad
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h24 : i = 24
      · subst h24
        have : flags[24] = false := by simpa [BitVec.getLsbD_eq_getElem] using h
        simp [this]
      · have h0 : (0x01000000#32 : BitVec 32).getLsbD i = false := by
          have : (0x01000000 : Nat).testBit i = false := by
            change (2 ^ 24).testBit i = false
            rw [Nat.testBit_two_pow]; simp [Ne.symm h24]
          simp [BitVec.getLsbD_ofNat, this]
        rw [h0, Bool.and_false]
  rw [BitVec.getLsbD_setWidth]
  simpa [BitVec.getLsbD_eq_getElem] using hb

private theorem flags_bit21_zero {flags : BitVec 32} (hSignPlus : flags &&& 0x00200000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags >>> 21 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) = 0#64) ∧
    (BitVec.zeroExtend 64 flags &&& 2097152#64 = 0#64) := by
  have h21 : flags.getLsbD 21 = false := by
    have h := congrArg (·.getLsbD 21) hSignPlus
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h
    have h1 : (0x00200000#32 : BitVec 32).getLsbD 21 = true := by decide
    rwa [h1, Bool.and_true] at h
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero]
    by_cases h0i : i = 0
    · subst h0i
      have : flags[21] = false := by simpa [BitVec.getLsbD_eq_getElem] using h21
      simp [this]
    · have h0 : (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD i = false := by
        change (1#64 : BitVec 64).getLsbD i = false
        have : (1 : Nat).testBit i = false := by
          change (2 ^ 0).testBit i = false
          rw [Nat.testBit_two_pow]; simp [Ne.symm h0i]
        simp [BitVec.getLsbD_ofNat, this]
      rw [h0, Bool.and_false]
  · apply BitVec.eq_of_toNat_eq
    have hEq := congrArg BitVec.toNat hSignPlus
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_zero] at hEq ⊢
    have hlt := flags.isLt
    have hm : flags.toNat % 2 ^ 64 = flags.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    simpa using hEq

private theorem bit0_of_trunc32 {x : BitVec 64} {b : BitVec 32} (h : x.truncate 32 = b) :
    x.getLsbD 0 = b.getLsbD 0 := by
  have := congrArg (·.getLsbD 0) h
  simpa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] using this

private structure SimdD8_15Eq (rb0 rb : MachineRegs) : Prop where
  d8  : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9  : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10 : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11 : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12 : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13 : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14 : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15 : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem SimdD8_15Eq.step {rb0 rb1 rb1' rb2 rb2' : MachineRegs}
    (h1 : SimdD8_15Eq rb0 rb1) (h2 : CalleeSavedPreserved rb1' rb2)
    (ha8 : rb1'.simd.v8.truncate 64 = rb1.simd.v8.truncate 64 := by rfl)
    (ha9 : rb1'.simd.v9.truncate 64 = rb1.simd.v9.truncate 64 := by rfl)
    (ha10 : rb1'.simd.v10.truncate 64 = rb1.simd.v10.truncate 64 := by rfl)
    (ha11 : rb1'.simd.v11.truncate 64 = rb1.simd.v11.truncate 64 := by rfl)
    (ha12 : rb1'.simd.v12.truncate 64 = rb1.simd.v12.truncate 64 := by rfl)
    (ha13 : rb1'.simd.v13.truncate 64 = rb1.simd.v13.truncate 64 := by rfl)
    (ha14 : rb1'.simd.v14.truncate 64 = rb1.simd.v14.truncate 64 := by rfl)
    (ha15 : rb1'.simd.v15.truncate 64 = rb1.simd.v15.truncate 64 := by rfl)
    (hb8 : rb2'.simd.v8.truncate 64 = rb2.simd.v8.truncate 64 := by rfl)
    (hb9 : rb2'.simd.v9.truncate 64 = rb2.simd.v9.truncate 64 := by rfl)
    (hb10 : rb2'.simd.v10.truncate 64 = rb2.simd.v10.truncate 64 := by rfl)
    (hb11 : rb2'.simd.v11.truncate 64 = rb2.simd.v11.truncate 64 := by rfl)
    (hb12 : rb2'.simd.v12.truncate 64 = rb2.simd.v12.truncate 64 := by rfl)
    (hb13 : rb2'.simd.v13.truncate 64 = rb2.simd.v13.truncate 64 := by rfl)
    (hb14 : rb2'.simd.v14.truncate 64 = rb2.simd.v14.truncate 64 := by rfl)
    (hb15 : rb2'.simd.v15.truncate 64 = rb2.simd.v15.truncate 64 := by rfl) :
    SimdD8_15Eq rb0 rb2' :=
  ⟨(hb8.trans h2.d8_eq).trans (ha8.trans h1.d8),
   (hb9.trans h2.d9_eq).trans (ha9.trans h1.d9),
   (hb10.trans h2.d10_eq).trans (ha10.trans h1.d10),
   (hb11.trans h2.d11_eq).trans (ha11.trans h1.d11),
   (hb12.trans h2.d12_eq).trans (ha12.trans h1.d12),
   (hb13.trans h2.d13_eq).trans (ha13.trans h1.d13),
   (hb14.trans h2.d14_eq).trans (ha14.trans h1.d14),
   (hb15.trans h2.d15_eq).trans (ha15.trans h1.d15)⟩

private theorem reaches_conseq_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P P' : SepProp} {Q : BitVec 64 → SepProp}
    (hpre : P ⊢ P')
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P') Q) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) Q :=
  Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ hpre)) (fun _ => Entails.refl _) h

private theorem reaches_conseq_stack_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx S : SepProp} {rb : MachineRegs} {P P' : SepProp} {Q : BitVec 64 → SepProp}
    (hpre : S ∗ P ⊢ P')
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P') Q) :
    Reaches onExit pc (S ∗ ctx ∗ regsOwn rb ∗ P) Q := by
  refine Reaches.conseq ?_ (fun _ => Entails.refl _) h
  refine Entails.trans (by sep_perm : S ∗ ctx ∗ regsOwn rb ∗ P ⊢ ctx ∗ regsOwn rb ∗ (S ∗ P)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ hpre)

private theorem reaches_add_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P Q : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hQ : ctx ⊢ Q) (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.dupl_pers ?_
  refine Reaches.conseq ?_ (fun _ => Entails.refl _) h
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hQ)) ?_
  sep_perm

private theorem reaches_drop_third {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (A ∗ B ∗ D) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D) post :=
  Reaches.conseq (by sep_cancel) (fun _ => Entails.refl _) h

/-- Shared epilogue at `+0360` (`mov w19, #1; mov w0, w19; restore x19..x30; add sp, #0x70; ret`)
    for any `failed = true` exit on the zero-pad branch (`digits.length < width.toNat`). -/
private theorem zero_pad_err_epilogue_ok
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8))
    (s0 s' : σ)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl)
    (hLt : digits.length < width.toNat)
    (hRel : PadIntegralZeroPadRel vt.onWrite width.toNat digits s0 s' true)
    (rb0 rb : MachineRegs) (cap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 112#64)
    (hsp_ge : 112 ≤ rb0.sp.toNat)
    (hcap_ge : 112 ≤ cap)
    (hd : SimdD8_15Eq rb0 rb) :
    let flagsMut := ((flags &&& 0x9fe00000#32) ||| 0x30#32) ||| 0x20000000#32
    Reaches onExit (pl.atomAddr padAtom.id + 0x360#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) (cap - 112) ∗
       ptsToUninit (rb0.sp - 112#64) 8 ∗
       ptsTo (rb0.sp - 104#64) .full (leBytes64 digitsPtr) ∗
       ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (rb0.sp - 64#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flagsMut width prec) ∗
       ptsTo digitsPtr ddq digits ∗
       vt.recv dataPtr s' true)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          (padIntegralZeroPadSpec vt fmtPtr dataPtr flags width prec digitsPtr ddq digits s0).post rb0 rb') := by
  intro flagsMut
  rcases hd with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hsp_mod16 : (rb0.sp - 112#64).toNat % 16 = 0 := sp_sub_112_mod16 hsp0 hsp_ge
  cases rb; dsimp only at hsp hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 ⊢; subst hsp
  sym_steps to 0x384
  sym_stack_free
  sym_ret
  have hFlagsPost : zeroPadFlagsPost flags width digits.length true = flagsMut := by
    simp [zeroPadFlagsPost, hLt, flagsMut]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flagsMut width prec) ∗
      vt.recv dataPtr s' true) ∗ ctx) ?_
  refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ true)
  refine Entails.trans ?_ (sepExists_intro _ s')
  rw [hFlagsPost]
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine sepConj_mono (pure_intro ⟨hRel, by decide⟩) (Entails.refl _)

/-- Zero-padding loop at `+0298` through post-loop `write_str` (`+02d4..+02f4`) and
    function return (`+0360..+0384`), proved by induction on the remaining `'0'` count `rem`. -/
private theorem zero_pad_loop_ok
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8))
    (s0 : σ)
    (hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl)
    (hdig_nw : digitsPtr.toNat + digits.length ≤ 2 ^ 64)
    (hLt : digits.length < width.toNat)
    (rb0 : MachineRegs) (cap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_ge : 112 ≤ rb0.sp.toNat)
    (hcap_ge : 112 + Nat.max 48 (Nat.max vt.writeCharStackNeed vt.stackNeed) ≤ cap) :
    let padCount := width.toNat - digits.length
    let flagsMut := ((flags &&& 0x9fe00000#32) ||| 0x30#32) ||| 0x20000000#32
    let savedFwp := Arm64.word64OfBytesLE (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) 0
    ∀ (rem i : Nat) (sCur : σ) (rb : MachineRegs),
      i + rem = padCount →
      rb.sp = rb0.sp - 112#64 →
      rb.x19 = BitVec.ofNat 64 digits.length →
      rb.x20.truncate 32 = BitVec.ofNat 32 padCount →
      rb.x21 = fmtPtr →
      rb.x22.truncate 32 = BitVec.ofNat 32 i →
      rb.x25 = dataPtr →
      rb.x26 = vt.vtablePtr →
      rb.x28 = savedFwp →
      SimdD8_15Eq rb0 rb →
      (∀ sOut failed,
        ((failed = true ∧ WriteRepeatCharRel vt.onWrite 0x30#8 rem sCur sOut true) ∨
          ∃ sMid, WriteRepeatCharRel vt.onWrite 0x30#8 rem sCur sMid false ∧
            vt.onWrite sMid digits sOut failed) →
        PadIntegralZeroPadRel vt.onWrite width.toNat digits s0 sOut failed) →
      Reaches onExit (pl.atomAddr padAtom.id + 0x298#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) (cap - 112) ∗
         ptsToUninit (rb0.sp - 112#64) 8 ∗
         ptsTo (rb0.sp - 104#64) .full (leBytes64 digitsPtr) ∗
         ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
         ptsTo (rb0.sp - 64#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
         ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flagsMut width prec) ∗
         ptsTo digitsPtr ddq digits ∗
         vt.recv dataPtr sCur false)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            (padIntegralZeroPadSpec vt fmtPtr dataPtr flags width prec digitsPtr ddq digits s0).post rb0 rb') := by
  intro padCount flagsMut savedFwp rem
  have hPadLt : padCount < 65536 := by
    have hw := width.isLt
    omega
  have hsp_mod16 : (rb0.sp - 112#64).toNat % 16 = 0 := sp_sub_112_mod16 hsp0 hsp_ge
  induction rem with
  | zero =>
    intro i sCur rb hi hsp hx19 hx20 hx21 hx22 hx25 hx26 hx28 hd hCont
    have hiEq : i = padCount := by omega
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx22 hx25 hx26 hx28 hd ⊢; subst hsp
    -- +0298..+02a0: loop guard `cmp w8, w20, uxth; b.hs 0x2d4` -> taken!
    sym_steps to 0x2a0
    sym_branch hbr
    · -- Taken: jump to +02d4 (`write_str` + restore + return)
      have hvt_slot_al : (vt.vtablePtr + 0x18#64).toNat % 8 = 0 := vt.slot_align
      refine reaches_add_pers vt.hvtable_slot ?_
      sym_steps to 0x2d8
      -- Drop duplicated `.discarded` vtable slot right after `ldr x8, [x26, #0x18]`
      refine reaches_drop_third ?_
      sym_steps to 0x2e4
      sym_call (vt.hwrite_str dataPtr digitsPtr ddq digits sCur)
      sym_open_inv as ⟨failed, s', hWrite, hRet⟩
      have hRel : PadIntegralZeroPadRel vt.onWrite width.toNat digits s0 s' failed :=
        hCont s' failed (Or.inr ⟨sCur, ⟨rfl, rfl⟩, hWrite⟩)
      sym_steps to 0x2e8
      sym_branch hbr2
      · -- Taken (`failed = true`): branch to +0360
        have hFailed : failed = true := by
          cases failed with
          | true => rfl
          | false =>
            have hb0 := bit0_of_trunc32 hRet
            simp only [Bool.false_eq_true, ↓reduceIte] at hb0
            rw [hb0] at hbr2; simp at hbr2
        subst hFailed
        refine reaches_conseq_rb ?_
          (zero_pad_err_epilogue_ok pl ctx vt fmtPtr dataPtr flags width prec digitsPtr ddq digits
            s0 s' hcode_pad hLt hRel rb0 _ cap hsp0 rfl hsp_ge (by omega)
            (SimdD8_15Eq.step hd hcs))
        sep_perm
      · -- Fallthrough (`failed = false`): restore `[fmtPtr + 0x10..0x18)` and return 0!
        have hFailed : failed = false := by
          cases failed with
          | false => rfl
          | true =>
            have hb0 := bit0_of_trunc32 hRet
            simp only [↓reduceIte] at hb0
            rw [hb0] at hbr2; simp at hbr2
        subst hFailed
        have hSplitMut :
            ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flagsMut width prec) =
              (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
               ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
               ptsTo (fmtPtr + 16#64) .full (leBytes32 flagsMut ++ (leBytes16 width ++ leBytes16 prec))) := by
          rw [fmt_split_fields, fmt_pair_8_24]
        have hJoinOrig :
            (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
             ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
             ptsTo (fmtPtr + 16#64) .full (leBytes64 savedFwp)) =
            ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flags width prec) := by
          rw [leBytes64_packFlagsWidthPrec, ← fmt_pair_8_24, ← fmt_split_fields]
        sep_rw [hSplitMut]
        sym_steps to 0x2f4
        sym_steps to 0x384
        sym_stack_free
        rcases SimdD8_15Eq.step (rb2' := rb_ret) hd hcs with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
        sym_ret
        rw [hx28]
        refine Entails.trans (by sep_perm : _ ⊢
          ((ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
            ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
            ptsTo (fmtPtr + 16#64) .full (leBytes64 savedFwp)) ∗
            vt.recv dataPtr s' false) ∗ ctx) ?_
        rw [hJoinOrig]
        refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ false)
        refine Entails.trans ?_ (sepExists_intro _ s')
        rw [zeroPadFlagsPost_false]
        refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
        refine sepConj_mono (pure_intro ⟨hRel, by decide⟩) (Entails.refl _)
    · -- Impossible fallthrough: `i = padCount`
      exfalso
      revert hbr
      rw [trunc16_of_trunc32, hx20, hx22, hiEq, mask_281470681808895_trunc32]
      intro h; simp only [decide_eq_false_iff_not] at h; exact h (BitVec.le_refl _)
  | succ rem' ih =>
    intro i sCur rb hi hsp hx19 hx20 hx21 hx22 hx25 hx26 hx28 hd hCont
    have hiLt : i < padCount := by omega
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx22 hx25 hx26 hx28 hd ⊢; subst hsp
    sym_steps to 0x2a0
    sym_branch hbr
    · -- Impossible taken branch: `i < padCount < 65536`
      exfalso
      revert hbr
      rw [trunc16_of_trunc32, hx20, hx22, mask_281470681808895_trunc32]
      intro h; simp only [decide_eq_true_eq] at h
      have hle := BitVec.le_def.mp h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hle
      omega
    · -- Fallthrough (`i < padCount`): call `vt.writeCharFn(dataPtr, '0')`
      have hvt_char_al : (vt.vtablePtr + 0x20#64).toNat % 8 = 0 := vt.char_slot_align
      refine reaches_add_pers vt.hvtable_char_slot ?_
      sym_steps to 0x2b4
      refine reaches_drop_third ?_
      sym_call (vt.hwrite_char dataPtr 0x30#32 sCur (by decide))
      sym_open_inv as ⟨failed, sMid, hWrite, hRet⟩
      sym_steps to 0x2b8
      sym_branch hbr2
      · -- Taken (`tbz w0, #0, 0x298` -> `failed = false`): loop back with `rem'`, `i + 1`, `sMid`!
        have hFailed : failed = false := by
          cases failed with
          | false => rfl
          | true =>
            have hb0 := bit0_of_trunc32 hRet
            simp only [↓reduceIte] at hb0
            rw [hb0] at hbr2; simp at hbr2
        subst hFailed
        have hCont' : ∀ sOut f,
            ((f = true ∧ WriteRepeatCharRel vt.onWrite 0x30#8 rem' sMid sOut true) ∨
              ∃ sM, WriteRepeatCharRel vt.onWrite 0x30#8 rem' sMid sM false ∧
                vt.onWrite sM digits sOut f) →
            PadIntegralZeroPadRel vt.onWrite width.toNat digits s0 sOut f := by
          intro sOut f hSub
          apply hCont sOut f
          rcases hSub with ⟨rfl, hR⟩ | ⟨sM, hR, hD⟩
          · exact Or.inl ⟨rfl, Or.inr ⟨sMid, hWrite, hR⟩⟩
          · exact Or.inr ⟨sM, Or.inr ⟨sMid, hWrite, hR⟩, hD⟩
        refine reaches_conseq_rb ?_
          (ih (i + 1) sMid _ (by omega) rfl hx19 hx20 hx21
            (by
              dsimp only
              have hStep : ∀ x : BitVec 64,
                  BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x + BitVec.truncate 32 1#64)) =
                  BitVec.truncate 32 x + 1#32 := fun x => by
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add]
              rw [hStep, hx22]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega)
            hx25 hx26 hx28
            (SimdD8_15Eq.step hd hcs) hCont')
        sep_perm
      · -- Fallthrough (`failed = true`): `+02bc: b 0x360` -> error epilogue!
        have hFailed : failed = true := by
          cases failed with
          | true => rfl
          | false =>
            have hb0 := bit0_of_trunc32 hRet
            simp only [Bool.false_eq_true, ↓reduceIte] at hb0
            rw [hb0] at hbr2; simp at hbr2
        subst hFailed
        have hRel : PadIntegralZeroPadRel vt.onWrite width.toNat digits s0 sMid true :=
          hCont sMid true (Or.inl ⟨rfl, Or.inl ⟨rfl, hWrite⟩⟩)
        sym_steps to 0x360
        refine reaches_conseq_rb ?_
          (zero_pad_err_epilogue_ok pl ctx vt fmtPtr dataPtr flags width prec digitsPtr ddq digits
            s0 sMid hcode_pad hLt hRel rb0 _ cap hsp0 rfl hsp_ge (by omega)
            (SimdD8_15Eq.step hd hcs))
        sep_perm

public section

/-- Atom-level verification of zero-padded `core::fmt::Formatter::pad_integral`
    (`ZERO_PAD = 1`, `SIGN_PLUS = 0`, `ALTERNATE = 0`, `is_nonnegative = true`,
    arbitrary 16-bit `width`, arbitrary ignored `(x2, x3)` prefix arguments). -/
theorem pad_integral_zero_pad_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8))
    (s : σ)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp_fast : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hven_wp_zero : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x288 = none) :
    AbiCallOk onExit (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id) ctx
      (padIntegralZeroPadSpec vt fmtPtr dataPtr flags width prec digitsPtr ddq digits s) := by
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [padIntegralZeroPadSpec]
  sym_open_inv as ⟨hx0, hx1, hx4, hx5, hSignPlus, hAlt, hZeroPad, hfmt_al, hfmt_nw, hdig_lt, hdig_nw⟩
  have hAltBit := flags_bit23_false hAlt
  have hZpBit := flags_bit24_true hZeroPad
  obtain ⟨hSpBit, hSpAnd⟩ := flags_bit21_zero hSignPlus
  have hX1Ne : (BitVec.truncate 32 rb0.x1 != BitVec.truncate 32 0#64) = true := by
    rw [hx1]; decide
  sym_stack_alloc 112
  -- Split `Formatter` into fields so `ldr w26, [x0, #0x10]` and `ldrh w20, [x21, #0x14]` hit exact `ptsTo`s
  sep_rw [fmt_split_fields fmtPtr dataPtr vt.vtablePtr flags width prec]
  sym_steps to 0x5c
  -- `tbnz w26, #0x17, 0xc0` (ALTERNATE = 0 -> auto-pruned to fallthrough!)
  sym_branch hAltBr
  sym_steps to 0x6c
  -- `cmp x27, x20; b.lo 0x234` (`digits.length < width.toNat`)
  sym_branch hPadBr
  · -- Taken (`digits.length < width.toNat`): zero-pad branch (`+0234`)
    have hLt : digits.length < width.toNat := by
      simp only [hSpBit, hx5, BitVec.zero_add, decide_eq_true_eq] at hPadBr
      have hlt := BitVec.lt_def.mp hPadBr
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hdig_lt] at hlt
      have hw := width.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hlt
      exact hlt
    sym_steps to 0x238
    -- `tbnz w26, #0x18, 0x258` (ZERO_PAD ≠ 0 -> auto-pruned to taken!)
    sym_branch hZpBr
    -- Taken to `+0258`: join `[fmtPtr + 16..24)` for `ldp x26, x28, [x21, #0x8]`
    sep_rw [fmt_pair_8_24 fmtPtr vt.vtablePtr flags width prec]
    sym_steps to 0x284
    -- Split `[fmtPtr + 16..24)` back to update `[fmtPtr + 16..20)` via `str w8, [x21, #0x10]`
    sep_rw [← fmt_pair_8_24 fmtPtr vt.vtablePtr flags width prec]
    sym_steps to 0x288
    -- Simplify `x2`, `x27`, and mutated `flags` before calling `write_prefix`
    have hW28 := packFlagsWidthPrec_trunc32 flags width prec
    have hFmEq := flagsMut_step_eq flags
    simp only [hSpAnd, hSpBit, BitVec.zero_add, hx5, hx4, hW28, hFmEq]
    -- `bl write_prefix` at `+0x288`
    sym_call (write_prefix_atom_ok onExit pl ctx hcode_wp)
    sym_open_inv as ⟨hwp0⟩
    rw [hwp0]
    sym_steps to 0x28c
    -- `tbnz w0, #0, 0x360` (`write_prefix` returned 0 -> auto-pruned to fallthrough!)
    sym_branch hWpBr
    sym_steps to 0x298
    let flagsMut := ((flags &&& 0x9fe00000#32) ||| 0x30#32) ||| 0x20000000#32
    have hJoinMut :
        (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
         ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
         ptsTo (fmtPtr + 16#64) .full (leBytes32 flagsMut) ∗
         ptsTo (fmtPtr + 20#64) .full (leBytes16 width) ∗
         ptsTo (fmtPtr + 22#64) .full (leBytes16 prec)) =
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flagsMut width prec) :=
      (fmt_split_fields fmtPtr dataPtr vt.vtablePtr flagsMut width prec).symm
    obtain ⟨ha8, ha16, ha32, ha48, ha64, ha80, ha96⟩ := savedPairAddr_eq rb0.sp
    refine reaches_conseq_rb ?_
      (zero_pad_loop_ok pl ctx vt fmtPtr dataPtr flags width prec digitsPtr ddq digits s
        hcode_pad hdig_nw hLt rb0
        (112 + Nat.max 48 (Nat.max vt.writeCharStackNeed vt.stackNeed))
        hsp0 (by omega) (Nat.le_refl _)
        (width.toNat - digits.length) 0 s _ (by omega)
        rfl rfl
        (by
          dsimp only
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have hw := width.isLt
          omega)
        hx0 rfl rfl rfl rfl
        (SimdD8_15Eq.step ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs)
        (fun _ _ h => h))
    dsimp only [flagsMut] at hJoinMut
    rw [← hJoinMut, ha96, ha80, ha64, ha48, ha32, ha16, ha8]
    sep_perm
  · -- Fallthrough (`width.toNat ≤ digits.length`): fast unpadded path (`+0070..+00bc`)
    have hLe : width.toNat ≤ digits.length := by
      simp only [hSpBit, hx5, BitVec.zero_add, decide_eq_false_iff_not] at hPadBr
      have hge := BitVec.not_lt.mp hPadBr
      have hle := BitVec.le_def.mp hge
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hdig_lt] at hle
      have hw := width.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hle
      exact hle
    sym_steps to 0x88
    simp only [hSpAnd, hSpBit, BitVec.zero_add, hx5, hx4]
    -- `bl write_prefix` at `+0x88`
    sym_call (write_prefix_atom_ok onExit pl ctx hcode_wp)
    sym_open_inv as ⟨hwp0⟩
    rw [hwp0]
    sym_steps to 0x8c
    sym_branch hWpBr
    -- Load `x3 = [x21, #0x18]` (`vt.writeStrFn`) from `vt.hvtable_slot`, restore frame, tail `br x3`!
    have hvt_slot_al : (vt.vtablePtr + 0x18#64).toNat % 8 = 0 := vt.slot_align
    refine reaches_add_pers vt.hvtable_slot ?_
    sym_steps to 0xbc
    sym_stack_free
    have hJoinOrig :
        (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
         ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
         ptsTo (fmtPtr + 16#64) .full (leBytes32 flags) ∗
         ptsTo (fmtPtr + 20#64) .full (leBytes16 width) ∗
         ptsTo (fmtPtr + 22#64) .full (leBytes16 prec)) =
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flags width prec) :=
      (fmt_split_fields fmtPtr dataPtr vt.vtablePtr flags width prec).symm
    have hd8 := hcs.d8_eq; have hd9 := hcs.d9_eq; have hd10 := hcs.d10_eq; have hd11 := hcs.d11_eq
    have hd12 := hcs.d12_eq; have hd13 := hcs.d13_eq; have hd14 := hcs.d14_eq; have hd15 := hcs.d15_eq
    refine reaches_conseq_stack_rb ?_
      (step_atom_tail_call_br (atom := padAtom) (pl := pl) (off := 0xbc) (rn := .x3)
        (entry := vt.writeStrFn) (ctx := ctx) (rb := rb0)
        (cap := 112 + Nat.max 48 (Nat.max vt.writeCharStackNeed vt.stackNeed))
        (R := ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn))
        (spec := fmtWriteStrSpec vt.stackNeed vt.recv vt.onWrite dataPtr digitsPtr ddq digits s)
        (callerPost := (padIntegralZeroPadSpec vt fmtPtr dataPtr flags width prec digitsPtr ddq digits s).post rb0)
        hcode_pad (htarget := rfl)
        (hcs := by constructor <;> first | rfl | assumption) (hx30 := rfl)
        (hsp := hsp0)
        (hcap := by
          dsimp only [fmtWriteStrSpec]
          simp only [Nat.max_def]
          split <;> split <;> omega)
        (hok := vt.hwrite_str dataPtr digitsPtr ddq digits s)
        (hpost := fun rb' _ => by
          dsimp only [fmtWriteStrSpec, padIntegralZeroPadSpec]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo digitsPtr ddq digits ∗
             ((∃ₛ failed : Bool, ∃ₛ s' : σ,
               ⌜vt.onWrite s digits s' failed ∧
                 rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
               vt.recv dataPtr s' failed) ∗
              ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flags width prec))) ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn)) ?_
          refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
          refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
          refine sepConj_mono_right _ ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun failed => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun s' => ?_
          refine Entails.trans ?_ (sepExists_intro _ failed)
          refine Entails.trans ?_ (sepExists_intro _ s')
          have hFlagsEq : zeroPadFlagsPost flags width digits.length failed = flags := by
            have hnot : ¬ (digits.length < width.toNat) := by omega
            simp [zeroPadFlagsPost, hnot]
          rw [hFlagsEq]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜vt.onWrite s digits s' failed ∧
              rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            (ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
             vt.recv dataPtr s' failed)) ?_
          refine sepConj_mono_left _ (pure_elim fun ⟨hw, hr⟩ => pure_intro ?_)
          exact ⟨(PadIntegralZeroPadRel_of_le vt.onWrite hLe s s' failed).mpr hw, hr⟩))
    dsimp only [fmtWriteStrSpec]
    rw [← hJoinOrig]
    sep_cancel

/-- Symbol-level verification of zero-padded `core::fmt::Formatter::pad_integral`. -/
theorem pad_integral_zero_pad_sym_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8))
    (s : σ)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp_fast : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hven_wp_zero : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x288 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralZeroPadSpec vt fmtPtr dataPtr flags width prec digitsPtr ddq digits s) := by
  rw [hsym]
  exact pad_integral_zero_pad_atom_ok onExit pl ctx vt fmtPtr dataPtr flags width prec
    digitsPtr ddq digits s hcode_pad hcode_wp hven_wp_fast hven_wp_zero

end

end VerifiedLibraries.RustStd
