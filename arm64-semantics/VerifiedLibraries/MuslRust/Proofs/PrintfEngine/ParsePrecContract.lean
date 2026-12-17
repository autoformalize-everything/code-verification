/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParseWidth

/-!
# Precision & Specifier Entry/DFA Composition (`PrintfEngine.ParsePrecContract`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves:
  1. `parseFlags_entry_ok` (`+00e0` → `+014c`): non-positional prefix check + flag loop.
  2. `parsePrec_absent_ok`, `parsePrec_inline_ok`, `parsePrec_star_pass1_ok`, and
     `parsePrec_star_pass2_ok` (`+0280` → `+03c8`).
  3. `parseDfa_entry_ok` (`+03c8` → `+0410`): initializes `ps = 0` and runs `parseStateDfa_loop_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Non-Positional Check + Flags Loop (`+00e0` → `+014c`) -/

/-- Starting at `%` (`+00e0`, `x19 = fmtPtr + idx`, `startsWithPosArg (fmt.drop (idx + 1)) = false`),
    advances past `'%'`, sets `w2 = -1`, parses all flag bytes, and lands at `+014c`. -/
theorem parseFlags_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {idx : Nat}
    (hidx : idx < fmt.length)
    (hnoPos : startsWithPosArg (fmt.drop (idx + 1)) = false)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hcont : ∀ rb' : MachineRegs,
      let res := parseFlags 0#32 (fmt.drop (idx + 1))
      let consumed := (fmt.drop (idx + 1)).length - res.2.length
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1 + consumed) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 1 + consumed]'(by
        have hle := parseFlags_length_le 0#32 (fmt.drop (idx + 1))
        dsimp only [consumed]; rw [List.length_drop] at hle ⊢
        simp only [List.length_append, List.length_singleton]; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = 0xffffffff#32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
      rb'.x25.truncate 32 = res.1 →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x14c#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0xe0#64)
      (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
  have haddr1 : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by
    rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
  have hTail : ∀ rb0 : MachineRegs,
      rb0.sp = rb.sp →
      rb0.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1) →
      rb0.x0.truncate 32 = ((fmt ++ [0#8])[idx + 1]'hi1).zeroExtend 32 →
      rb0.x2.truncate 32 = 0xffffffff#32 →
      rb0.x5.truncate 32 = FLAG_MASK →
      rb0.x11.truncate 32 = 1#32 →
      rb0.x20 = rb.x20 → rb0.x21 = rb.x21 → rb0.x22 = rb.x22 →
      rb0.x23 = rb.x23 → rb0.x24 = rb.x24 →
      rb0.x25.truncate 32 = 0#32 →
      rb0.x28 = rb.x28 → rb0.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb0 →
      Reaches onExit (printfCoreAddr pl + 0x138#64)
        (ctx ∗ regsOwn rb0 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
    intro rb0 hsp0 hx19_0 hw0_0 hw2_0 hw5_0 hw11_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hw25_0 hx28_0 hx29_0 hsimd0
    refine parseFlags_loop_ok (R := R) (dqFmt := dqFmt) hctx hfmtBound (fmt.drop (idx + 1)) (idx + 1) 0#32 rb0
      (by omega) rfl hx19_0 hw0_0 hw5_0 hw11_0 hw25_0 ?_
    intro rb1; dsimp only; intro hsp1 hx19_1 hw0_1 hw2_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hw25_1 hx28_1 hx29_1 hsimd1
    exact hcont rb1 (hsp1.trans hsp0) hx19_1 hw0_1 (hw2_1.trans hw2_0)
      (hx20_1.trans hx20_0) (hx21_1.trans hx21_0) (hx22_1.trans hx22_0) (hx23_1.trans hx23_0)
      (hx24_1.trans hx24_0) hw25_1 (hx28_1.trans hx28_0) (hx29_1.trans hx29_0)
      (simdCalleeSavedEq_trans hsimd0 hsimd1)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  rw [fmt_byte_eq hi1, ← haddr1]
  sym_steps to 0xec
  rw [haddr1]
  sym_branch hbrNotDig
  · sym_steps to 0x138
    sym_bind_regs rb0
    have hw2_0 : rb0.x2.truncate 32 = 0xffffffff#32 := by dsimp only [rb0]; rw [zext64_trunc32_eq]; bv_solve
    have hw5_0 : rb0.x5.truncate 32 = FLAG_MASK := by dsimp only [rb0]; rw [zext64_trunc32_eq]; exact flag_mask_const_eq
    refine reaches_pre ?_
      (hTail rb0 rfl (by dsimp only [rb0]; exact haddr1) (by simp [rb0]) hw2_0 hw5_0 (by simp [rb0])
        rfl rfl rfl rfl rfl (by simp [rb0]) rfl rfl (simdCalleeSavedEq_refl rb))
    rw [fmt_byte_eq hi1]; sep_cancel
  · have hdig1 : isAsciiDigit ((fmt ++ [0#8])[idx + 1]'hi1) = true := by
      unfold isAsciiDigit
      have h48 : BitVec.truncate 32 48#64 = 0x30#32 := by decide
      have h9 : BitVec.truncate 32 9#64 = 9#32 := by decide
      rw [h48, h9] at hbrNotDig
      have hnotGt : ¬(9#32 < ((fmt ++ [0#8])[idx + 1]'hi1).zeroExtend 32 - 0x30#32) := by
        simpa using hbrNotDig
      exact decide_eq_true (by bv_omega)
    have hlt1 : idx + 1 < fmt.length := by
      cases Nat.lt_or_eq_of_le (show idx + 1 ≤ fmt.length by omega) with
      | inl h => exact h
      | inr heq => exfalso; simp [heq, isAsciiDigit] at hdig1
    have hi2 : idx + 2 < (fmt ++ [0#8]).length := by simp; omega
    have hneDollar : (fmt ++ [0#8])[idx + 2]'hi2 ≠ 0x24#8 := by
      intro hd
      cases Nat.lt_or_eq_of_le (show idx + 2 ≤ fmt.length by omega) with
      | inl hlt2 =>
        have hdrop : fmt.drop (idx + 1) = (fmt[idx + 1]'hlt1) :: (fmt[idx + 2]'hlt2) :: fmt.drop (idx + 3) := by
          rw [List.drop_eq_getElem_cons hlt1, List.drop_eq_getElem_cons hlt2]
        have h1' : fmt[idx + 1]'hlt1 = (fmt ++ [0#8])[idx + 1]'hi1 := (List.getElem_append_left hlt1).symm
        have h2' : fmt[idx + 2]'hlt2 = 0x24#8 := by simpa [List.getElem_append_left hlt2] using hd
        rw [hdrop, h2', startsWithPosArg, h1', hdig1] at hnoPos; cases hnoPos
      | inr heq2 => simp [heq2] at hd
    sym_bind_regs rbA
    have haddr2 : rb.x19 + 2#64 = fmtPtr + BitVec.ofNat 64 (idx + 2) := by
      rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
    refine reaches_pre
      (P' := ctx ∗ regsOwn rbA ∗ CodeAtomLoaded printf_coreAtom pl ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      (by rw [fmt_byte_eq hi1]; sep_perm) ?_
    rw [fmt_byte_eq hi2, ← haddr2]
    sym_steps to 0xf8
    rw [haddr2]
    sym_branch hbrDollar
    · exfalso
      have h36 : BitVec.truncate 32 36#64 = 0x24#32 := by decide
      rw [h36] at hbrDollar
      have heq := congrArg (BitVec.truncate 8) (beq_iff_eq.mp hbrDollar)
      exact hneDollar (by simpa using heq)
    · sym_steps to 0x138
      sym_bind_regs rb0
      have hw2_0 : rb0.x2.truncate 32 = 0xffffffff#32 := by dsimp only [rb0]; rw [zext64_trunc32_eq]; bv_solve
      have hw5_0 : rb0.x5.truncate 32 = FLAG_MASK := by dsimp only [rb0]; rw [zext64_trunc32_eq]; exact flag_mask_const_eq
      refine reaches_pre ?_
        (hTail rb0 rfl (by dsimp only [rb0]; exact haddr1) (by simp [rb0]) hw2_0 hw5_0 (by simp [rb0])
          rfl rfl rfl rfl rfl (by simp [rb0]) rfl rfl (simdCalleeSavedEq_refl rb))
      rw [fmt_byte_eq hi2]; sep_cancel

/-! ## 2. Precision Parsing (`+0280` → `+03c8`): Absent, Inline, & `.*` -/

/-- Absent precision (`(fmt ++ [0])[idx] ≠ '.'`): sets `w12 = 0`, `w27 = -1`, lands at `+03c8`. -/
theorem parsePrec_absent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb : MachineRegs} {idx : Nat}
    (hidx : idx ≤ fmt.length)
    (hneDot : (fmt ++ [0#8])[idx]'(by simp; omega) ≠ 0x2e#8)
    (hw0 : rb.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x12.truncate 32 = 0#32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 →
      rb'.x26 = rb.x26 →
      rb'.x27.truncate 32 = 0xffffffff#32 →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x3c8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x280#64)
      (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x284
  sym_branch hbrNe
  · sym_steps to 0x3c8
    sym_bind_regs rb1
    have hw12_1 : rb1.x12.truncate 32 = 0#32 := by dsimp only [rb1]; rw [zext64_trunc32_eq]; simp [hw22]
    have hw27_1 : rb1.x27.truncate 32 = 0xffffffff#32 := by dsimp only [rb1]; rw [zext64_trunc32_eq]; bv_solve
    exact reaches_pre (by sep_cancel)
      (hcont rb1 rfl rfl hw0 rfl hw12_1 rfl rfl rfl rfl rfl rfl rfl hw27_1 rfl rfl (simdCalleeSavedEq_refl rb))
  · exfalso
    rw [hw0] at hbrNe
    have h46 : BitVec.truncate 32 46#64 = 0x2e#32 := by decide
    rw [h46] at hbrNe
    have heq := congrArg (BitVec.truncate 8) (bne_eq_false_iff_eq.mp hbrNe)
    exact hneDot (by simpa using heq)

/-- Inline decimal precision (`fmt[idx] = '.'`, `(fmt ++ [0])[idx + 1] ≠ '*'`), landing at `+03c8`
    with `w12 = 1#32` (`xp = true`) and `w27 = (parseIntDigits 0 (fmt.drop (idx + 1))).1`. -/
theorem parsePrec_inline_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {idx : Nat}
    (hidx : idx < fmt.length)
    (hneStar : (fmt ++ [0#8])[idx + 1]'(by simp; omega) ≠ 0x2a#8)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw0 : rb.x0.truncate 32 = (0x2e#8 : BitVec 8).zeroExtend 32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hcont : ∀ rb' : MachineRegs,
      let res := parseIntDigits 0#32 (fmt.drop (idx + 1))
      let consumed := (fmt.drop (idx + 1)).length - res.2.length
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1 + consumed) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 1 + consumed]'(by
        have hle := parseIntDigits_length_le 0#32 (fmt.drop (idx + 1))
        dsimp only [consumed]; rw [List.length_drop] at hle ⊢
        simp only [List.length_append, List.length_singleton]; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x12.truncate 32 = 1#32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 →
      rb'.x26 = rb.x26 →
      rb'.x27.truncate 32 = res.1 →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x3c8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x280#64)
      (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
  have haddr1 : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by
    rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x284
  sym_branch hbrNe
  · exfalso; rw [hw0] at hbrNe; simp at hbrNe
  · rw [fmt_byte_eq hi1, ← haddr1]
    sym_steps to 0x290
    rw [haddr1]
    sym_branch hbrNeStar
    · sym_steps to 0x38c
      sym_bind_regs rb1
      have hw4_1 : rb1.x4.truncate 32 = 0x0ccccccc#32 := by
        dsimp only [rb1]; rw [zext64_trunc32_eq]; exact getint_w4_const_eq
      have hw5_1 : rb1.x5.truncate 32 = 0xfffffff6#32 := by
        dsimp only [rb1]; rw [zext64_trunc32_eq]; bv_solve
      have hw11_1 : rb1.x11.truncate 32 = 0x7fffffff#32 := by
        dsimp only [rb1]; rw [zext64_trunc32_eq]; exact trunc32_neg80000000
      have hw12_1 : rb1.x12.truncate 32 = 0xffffffff#32 := by
        dsimp only [rb1]; rw [zext64_trunc32_eq]; bv_solve
      have hw27_1 : rb1.x27.truncate 32 = 0#32 := by
        dsimp only [rb1]; rw [zext64_trunc32_eq]; simp [hw22]
      refine reaches_pre ?_
        (parseIntDigits_prec_loop_ok (R := R) (dqFmt := dqFmt) hctx hfmtBound (fmt.drop (idx + 1)) (idx + 1) 0#32 rb1
          (by omega) rfl (by dsimp only [rb1]; exact haddr1) (by simp [rb1])
          hw4_1 hw5_1 hw11_1 hw12_1 hw27_1 ?_)
      · rw [fmt_byte_eq hi1]; sep_cancel
      intro rb2; dsimp only; intro hsp2 hx19_2 hw0_2 hw2_2 hw12_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2
        hx25_2 hx26_2 hw27_2 hx28_2 hx29_2 hsimd2
      exact hcont rb2 hsp2 hx19_2 hw0_2 hw2_2 hw12_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2
        hw27_2 hx28_2 hx29_2 hsimd2
    · exfalso
      have h42 : BitVec.truncate 32 42#64 = 0x2a#32 := by decide
      rw [h42] at hbrNeStar
      have heq := congrArg (BitVec.truncate 8) (bne_eq_false_iff_eq.mp hbrNeStar)
      exact hneStar (by simpa using heq)

/-- Dynamic `.*` precision parsing (`+0280` → `+03c8`) for Pass 1 (`f = 0`, `nl_arg_used = 0`). -/
theorem parsePrec_star_pass1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb : MachineRegs} {idx : Nat}
    (hidx : idx + 1 < fmt.length)
    (hstar : (fmt ++ [0#8])[idx + 1]'(by simp; omega) = 0x2a#8)
    (hnoPos : startsWithPosArg (fmt.drop (idx + 2)) = false)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw0 : rb.x0.truncate 32 = (0x2e#8 : BitVec 8).zeroExtend 32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hx24 : rb.x24 = 0#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 2) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 2]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x12.truncate 32 = 1#32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = 0#64 → rb'.x25 = rb.x25 →
      rb'.x26 = rb.x26 →
      rb'.x27.truncate 32 = 0#32 →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x3c8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x280#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
  have hi2 : idx + 2 < (fmt ++ [0#8]).length := by simp; omega
  have haddr1 : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by
    rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
  have haddr2 : rb.x19 + 2#64 = fmtPtr + BitVec.ofNat 64 (idx + 2) := by
    rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x284
  sym_branch hbrNe
  · exfalso; rw [hw0] at hbrNe; simp at hbrNe
  · rw [fmt_byte_eq hi1, ← haddr1]
    sym_steps to 0x290
    rw [haddr1]
    sym_branch hbrNeStar
    · exfalso; rw [hstar] at hbrNeStar; simp at hbrNeStar
    · sym_bind_regs rbA
      refine reaches_pre
        (P' := ctx ∗ regsOwn rbA ∗ CodeAtomLoaded printf_coreAtom pl ∗
               ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
               ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        (by rw [fmt_byte_eq hi1]; sep_perm) ?_
      rw [fmt_byte_eq hi2, ← haddr2]
      sym_steps to 0x2a0
      rw [haddr2]
      sym_branch hbrNotDig
      · sym_steps to 0x2b4
        sym_branch hbrPosUsed
        sym_steps to 0x2b8
        sym_branch hbrF0
        · sym_steps to 0x3c8
          sym_bind_regs rb1
          have hw27_1 : rb1.x27.truncate 32 = 0#32 := by dsimp only [rb1]; rw [zext64_trunc32_eq]; simp [hw22]
          refine reaches_pre ?_
            (hcont rb1 rfl (by dsimp only [rb1]; exact haddr2) (by simp [rb1]) rfl (by simp [rb1])
              rfl rfl rfl rfl hx24 rfl rfl hw27_1 rfl rfl (simdCalleeSavedEq_refl rb))
          rw [fmt_byte_eq hi2]; sep_cancel
        · exfalso; rw [hx24] at hbrF0; simp at hbrF0
      · have hdig2 : isAsciiDigit ((fmt ++ [0#8])[idx + 2]'hi2) = true := by
          unfold isAsciiDigit
          have h48 : BitVec.truncate 32 48#64 = 0x30#32 := by decide
          have h9 : BitVec.truncate 32 9#64 = 9#32 := by decide
          rw [h48, h9] at hbrNotDig
          have hnotGt : ¬(9#32 < ((fmt ++ [0#8])[idx + 2]'hi2).zeroExtend 32 - 0x30#32) := by
            simpa using hbrNotDig
          exact decide_eq_true (by bv_omega)
        have hlt2 : idx + 2 < fmt.length := by
          cases Nat.lt_or_eq_of_le (show idx + 2 ≤ fmt.length by omega) with
          | inl h => exact h
          | inr heq => exfalso; simp [heq, isAsciiDigit] at hdig2
        have hi3 : idx + 3 < (fmt ++ [0#8]).length := by simp; omega
        have hneDollar : (fmt ++ [0#8])[idx + 3]'hi3 ≠ 0x24#8 := by
          intro hd
          cases Nat.lt_or_eq_of_le (show idx + 3 ≤ fmt.length by omega) with
          | inl hlt3 =>
            have hdrop : fmt.drop (idx + 2) = (fmt[idx + 2]'hlt2) :: (fmt[idx + 3]'hlt3) :: fmt.drop (idx + 4) := by
              rw [List.drop_eq_getElem_cons hlt2, List.drop_eq_getElem_cons hlt3]
            have h1' : fmt[idx + 2]'hlt2 = (fmt ++ [0#8])[idx + 2]'hi2 := (List.getElem_append_left hlt2).symm
            have h2' : fmt[idx + 3]'hlt3 = 0x24#8 := by simpa [List.getElem_append_left hlt3] using hd
            rw [hdrop, h2', startsWithPosArg, h1', hdig2] at hnoPos; cases hnoPos
          | inr heq3 => simp [heq3] at hd
        sym_bind_regs rbB
        have haddr3 : rb.x19 + 3#64 = fmtPtr + BitVec.ofNat 64 (idx + 3) := by
          rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
        refine reaches_pre
          (P' := ctx ∗ regsOwn rbB ∗ CodeAtomLoaded printf_coreAtom pl ∗
                 ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
                 ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          (by rw [fmt_byte_eq hi2]; sep_perm) ?_
        rw [fmt_byte_eq hi3, ← haddr3]
        sym_steps to 0x2ac
        rw [haddr3]
        sym_branch hbrDollar
        · exfalso
          have h36 : BitVec.truncate 32 36#64 = 0x24#32 := by decide
          rw [h36] at hbrDollar
          have heq := congrArg (BitVec.truncate 8) (beq_iff_eq.mp hbrDollar)
          exact hneDollar (by simpa using heq)
        · sym_steps to 0x2b4
          sym_branch hbrPosUsed
          sym_steps to 0x2b8
          sym_branch hbrF0
          · sym_steps to 0x3c8
            sym_bind_regs rb1
            have hw27_1 : rb1.x27.truncate 32 = 0#32 := by dsimp only [rb1]; rw [zext64_trunc32_eq]; simp [hw22]
            refine reaches_pre ?_
              (hcont rb1 rfl (by dsimp only [rb1]; exact haddr2) (by simp [rb1]) rfl (by simp [rb1])
                rfl rfl rfl rfl hx24 rfl rfl hw27_1 rfl rfl (simdCalleeSavedEq_refl rb))
            rw [fmt_byte_eq hi3]; sep_cancel
          · exfalso; rw [hx24] at hbrF0; simp at hbrF0

private theorem va_mvn_lsr31_raw (v : BitVec 32) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| ~~~BitVec.zeroExtend 64 v)) >>> 31) =
    if 0 ≤ v.toInt then 1#32 else 0#32 := by bv_solve

private theorem parsePrec_star_finish_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr ap stackPtr grTop vrTop stkOut : BitVec 64} {dqFmt dqSrc : Dfrac}
    {fmt rawBs : List (BitVec 8)} {grOffs vrOffs grOut : BitVec 32}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb rbL : MachineRegs} {idx : Nat}
    (hidx : idx + 1 < fmt.length)
    (hrawLen : rawBs.length = 4)
    (hsrcAlign : (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1.toNat % 4 = 0)
    (hstkEq : stkOut = (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).2.1)
    (hgrEq : grOut = (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).2.2.1)
    (hspL : rbL.sp = rb.sp)
    (hx0L : rbL.x0 = (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1)
    (hx19L : rbL.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw2L : rbL.x2.truncate 32 = rb.x2.truncate 32)
    (hx20L : rbL.x20 = rb.x20) (hx21L : rbL.x21 = rb.x21) (hx22L : rbL.x22 = rb.x22)
    (hx23L : rbL.x23 = rb.x23) (hx24L : rbL.x24 = f) (hx25L : rbL.x25 = rb.x25)
    (hx26L : rbL.x26 = rb.x26) (hx28L : rbL.x28 = rb.x28) (hx29L : rbL.x29 = rb.x29)
    (hsimdL : SimdCalleeSavedEq rb rbL)
    (hcont : ∀ rb' : MachineRegs,
      let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
      let rawP := AsmCore.word32OfBytesLE rawBs 0
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 2) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 2]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x12.truncate 32 = (if 0 ≤ rawP.toInt then 1#32 else 0#32) →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = f → rb'.x25 = rb.x25 →
      rb'.x26 = rb.x26 →
      rb'.x27.truncate 32 = rawP →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x3c8#64)
        (ctx ∗ regsOwn rb' ∗
         ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
         ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         vaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
         ptsTo step.1 dqSrc rawBs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (printfCoreAddr pl + 0x2d8#64)
      (ctx ∗ regsOwn rbL ∗
       ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
       ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
       vaListPtsTo ap .full stkOut grTop vrTop grOut vrOffs ∗
       ptsTo step.1 dqSrc rawBs ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi2 : idx + 2 < (fmt ++ [0#8]).length := by simp; omega
  have haddr2 : rbL.x19 + 2#64 = fmtPtr + BitVec.ofNat 64 (idx + 2) := by
    rw [hx19L]; rw [BitVec.ofNat_add]; bv_solve
  have hrawBytes : rawBs = AsmCore.leBytes32 (AsmCore.word32OfBytesLE rawBs 0) := by
    have h := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := rawBs) (off := 0) (by omega)
    have htake : rawBs.take 4 = rawBs := List.take_of_length_le (by omega)
    simpa [htake] using h.symm
  have hsrcAlignL : rbL.x0.toNat % 4 = 0 := hx0L.symm ▸ hsrcAlign
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  rw [hrawBytes, fmt_byte_eq hi2, ← hx0L, ← haddr2]
  sym_steps to 0x3c8
  rw [hx0L, haddr2, ← hrawBytes]
  sym_bind_regs rbF
  have hw12F : rbF.x12.truncate 32 = (if 0 ≤ (AsmCore.word32OfBytesLE rawBs 0).toInt then 1#32 else 0#32) := by
    dsimp only [rbF]; rw [zext64_trunc32_eq]; exact va_mvn_lsr31_raw (AsmCore.word32OfBytesLE rawBs 0)
  have hw27F : rbF.x27.truncate 32 = AsmCore.word32OfBytesLE rawBs 0 := by
    dsimp only [rbF]; exact zext64_trunc32_eq _
  have hcont' := hcont rbF hspL rfl (by simp [rbF]) hw2L hw12F
    hx20L hx21L hx22L hx23L hx24L hx25L hx26L hw27F hx28L hx29L hsimdL
  rw [← hstkEq, ← hgrEq] at hcont'
  refine reaches_pre ?_ hcont'
  rw [fmt_byte_eq hi2]; sep_cancel

private theorem parsePrec_star_va_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr ap stackPtr grTop vrTop : BitVec 64} {dqFmt dqSrc : Dfrac}
    {fmt rawBs : List (BitVec 8)} {grOffs vrOffs : BitVec 32}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb rb0 : MachineRegs} {idx : Nat}
    (hidx : idx + 1 < fmt.length)
    (hrawLen : rawBs.length = 4)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hsrcAlign : (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1.toNat % 4 = 0)
    (hsp0 : rb0.sp = rb.sp)
    (hx19_0 : rb0.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw2_0 : rb0.x2.truncate 32 = rb.x2.truncate 32)
    (hx20_0 : rb0.x20 = rb.x20) (hx21_0 : rb0.x21 = rb.x21) (hx22_0 : rb0.x22 = rb.x22)
    (hx23_0 : rb0.x23 = rb.x23) (hx24_0 : rb0.x24 = f) (hx25_0 : rb0.x25 = rb.x25)
    (hx26_0 : rb0.x26 = rb.x26) (hx28_0 : rb0.x28 = rb.x28) (hx29_0 : rb0.x29 = rb.x29)
    (hsimd0 : SimdCalleeSavedEq rb rb0)
    (hcont : ∀ rb' : MachineRegs,
      let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
      let rawP := AsmCore.word32OfBytesLE rawBs 0
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 2) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 2]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x12.truncate 32 = (if 0 ≤ rawP.toInt then 1#32 else 0#32) →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = f → rb'.x25 = rb.x25 →
      rb'.x26 = rb.x26 →
      rb'.x27.truncate 32 = rawP →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x3c8#64)
        (ctx ∗ regsOwn rb' ∗
         ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
         ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         vaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
         ptsTo step.1 dqSrc rawBs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (printfCoreAddr pl + 0x2bc#64)
      (ctx ∗ regsOwn rb0 ∗
       ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
       ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
       vaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
       ptsTo step.1 dqSrc rawBs ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hspAlign0 : rb0.sp.toNat % 16 = 0 := hsp0.symm ▸ hspAlign
  have h0_32 : BitVec.truncate 32 0#64 = 0#32 := by decide
  have h8_32 : BitVec.truncate 32 8#64 = 8#32 := by decide
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  rw [vaListPtsTo_split_eq, ← hsp0]
  sym_steps to 0x2c8
  sym_branch hbrGrNeg
  · have hgrNeg : grOffs.getLsbD 31 = true := hbrGrNeg
    sym_steps to 0x344
    sym_branch hbrGt0
    · have hgt0 : decide (0 < (grOffs + 8#32).toInt) = true := by
        rw [h0_32, h8_32, va_gr_gt0_iff] at hbrGt0; exact hbrGt0
      sym_steps to 0x2d8
      sym_bind_regs rbL
      have hstepEq : popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs =
          (stackPtr, (stackPtr + 11#64) &&& 0xfffffffffffffff8#64, grOffs + 8#32, vrOffs) := by
        rw [popArgVaStep_int_eq]; dsimp only; rw [hgrNeg, hgt0]; rfl
      refine reaches_pre ?_
        (parsePrec_star_finish_ok (R := R) (dqFmt := dqFmt) (dqSrc := dqSrc) (rb := rb) (rbL := rbL)
          hctx hidx hrawLen hsrcAlign (by rw [hstepEq]) (by rw [hstepEq]) hsp0 (by simp [rbL, hstepEq])
          hx19_0 hw2_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hx25_0 hx26_0 hx28_0 hx29_0 hsimd0 hcont)
      rw [vaListPtsTo_split_eq, hsp0, h8_32]; sep_cancel
    · have hle0 : decide (0 < (grOffs + 8#32).toInt) = false := by
        rw [h0_32, h8_32, va_gr_gt0_iff] at hbrGt0; exact hbrGt0
      sym_steps to 0x2d8
      sym_bind_regs rbL
      have hstepEq : popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs =
          (grTop + grOffs.signExtend 64, stackPtr, grOffs + 8#32, vrOffs) := by
        rw [popArgVaStep_int_eq]; dsimp only; rw [hgrNeg, hle0]; rfl
      have hx0L : rbL.x0 = (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1 := by rw [hstepEq]
      refine reaches_pre ?_
        (parsePrec_star_finish_ok (R := R) (dqFmt := dqFmt) (dqSrc := dqSrc) (rb := rb) (rbL := rbL)
          hctx hidx hrawLen hsrcAlign (by rw [hstepEq]) (by rw [hstepEq]) hsp0 hx0L
          hx19_0 hw2_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hx25_0 hx26_0 hx28_0 hx29_0 hsimd0 hcont)
      rw [vaListPtsTo_split_eq, hsp0, h8_32]; sep_cancel
  · have hgrPos : grOffs.getLsbD 31 = false := hbrGrNeg
    sym_steps to 0x2d8
    sym_bind_regs rbL
    have hstepEq : popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs =
        (stackPtr, (stackPtr + 11#64) &&& 0xfffffffffffffff8#64, grOffs, vrOffs) := by
      rw [popArgVaStep_int_eq]; dsimp only; rw [hgrPos]; rfl
    refine reaches_pre ?_
      (parsePrec_star_finish_ok (R := R) (dqFmt := dqFmt) (dqSrc := dqSrc) (rb := rb) (rbL := rbL)
        hctx hidx hrawLen hsrcAlign (by rw [hstepEq]) (by rw [hstepEq]) hsp0 (by simp [rbL, hstepEq])
        hx19_0 hw2_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hx25_0 hx26_0 hx28_0 hx29_0 hsimd0 hcont)
    rw [vaListPtsTo_split_eq, hsp0]; sep_cancel

/-- Dynamic `.*` precision parsing (`+0280` → `+03c8`) for Pass 2 (`f ≠ 0`). -/
theorem parsePrec_star_pass2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr ap stackPtr grTop vrTop : BitVec 64} {dqFmt dqSrc : Dfrac}
    {fmt rawBs : List (BitVec 8)} {grOffs vrOffs : BitVec 32}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb : MachineRegs} {idx : Nat}
    (hfNe : f ≠ 0#64)
    (hidx : idx + 1 < fmt.length)
    (hstar : (fmt ++ [0#8])[idx + 1]'(by simp; omega) = 0x2a#8)
    (hnoPos : startsWithPosArg (fmt.drop (idx + 2)) = false)
    (hrawLen : rawBs.length = 4)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hsrcAlign : (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1.toNat % 4 = 0)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw0 : rb.x0.truncate 32 = (0x2e#8 : BitVec 8).zeroExtend 32)
    (hx24 : rb.x24 = f)
    (hcont : ∀ rb' : MachineRegs,
      let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
      let rawP := AsmCore.word32OfBytesLE rawBs 0
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 2) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 2]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x12.truncate 32 = (if 0 ≤ rawP.toInt then 1#32 else 0#32) →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = f → rb'.x25 = rb.x25 →
      rb'.x26 = rb.x26 →
      rb'.x27.truncate 32 = rawP →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x3c8#64)
        (ctx ∗ regsOwn rb' ∗
         ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
         ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         vaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
         ptsTo step.1 dqSrc rawBs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (printfCoreAddr pl + 0x280#64)
      (ctx ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
       ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
       vaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
       ptsTo step.1 dqSrc rawBs ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
  have hi2 : idx + 2 < (fmt ++ [0#8]).length := by simp; omega
  have haddr1 : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by
    rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
  have haddr2 : rb.x19 + 2#64 = fmtPtr + BitVec.ofNat 64 (idx + 2) := by
    rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x284
  sym_branch hbrNe
  · exfalso; rw [hw0] at hbrNe; simp at hbrNe
  · rw [fmt_byte_eq hi1, ← haddr1]
    sym_steps to 0x290
    rw [haddr1]
    sym_branch hbrNeStar
    · exfalso; rw [hstar] at hbrNeStar; simp at hbrNeStar
    · sym_bind_regs rbA
      refine reaches_pre
        (P' := ctx ∗ regsOwn rbA ∗ CodeAtomLoaded printf_coreAtom pl ∗
               ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
               ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
               vaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
               ptsTo (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1 dqSrc rawBs ∗
               ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        (by rw [fmt_byte_eq hi1]; sep_perm) ?_
      rw [fmt_byte_eq hi2, ← haddr2]
      sym_steps to 0x2a0
      rw [haddr2]
      sym_branch hbrNotDig
      · sym_steps to 0x2b4
        sym_branch hbrPosUsed
        sym_steps to 0x2b8
        sym_branch hbrF0
        · exfalso; rw [hx24] at hbrF0; exact hfNe (beq_iff_eq.mp hbrF0)
        · sym_bind_regs rb0
          refine reaches_pre ?_
            (parsePrec_star_va_ok (R := R) (fmtPtr := fmtPtr) (dqFmt := dqFmt) (dqSrc := dqSrc)
              (rb := rb) (rb0 := rb0) hctx hidx hrawLen hspAlign hsrcAlign
              rfl hx19 rfl rfl rfl rfl rfl hx24 rfl rfl rfl rfl
              (simdCalleeSavedEq_refl rb) hcont)
          rw [fmt_byte_eq hi2]; sep_cancel
      · have hdig2 : isAsciiDigit ((fmt ++ [0#8])[idx + 2]'hi2) = true := by
          unfold isAsciiDigit
          have h48 : BitVec.truncate 32 48#64 = 0x30#32 := by decide
          have h9 : BitVec.truncate 32 9#64 = 9#32 := by decide
          rw [h48, h9] at hbrNotDig
          have hnotGt : ¬(9#32 < ((fmt ++ [0#8])[idx + 2]'hi2).zeroExtend 32 - 0x30#32) := by
            simpa using hbrNotDig
          exact decide_eq_true (by bv_omega)
        have hlt2 : idx + 2 < fmt.length := by
          cases Nat.lt_or_eq_of_le (show idx + 2 ≤ fmt.length by omega) with
          | inl h => exact h
          | inr heq => exfalso; simp [heq, isAsciiDigit] at hdig2
        have hi3 : idx + 3 < (fmt ++ [0#8]).length := by simp; omega
        have hneDollar : (fmt ++ [0#8])[idx + 3]'hi3 ≠ 0x24#8 := by
          intro hd
          cases Nat.lt_or_eq_of_le (show idx + 3 ≤ fmt.length by omega) with
          | inl hlt3 =>
            have hdrop : fmt.drop (idx + 2) = (fmt[idx + 2]'hlt2) :: (fmt[idx + 3]'hlt3) :: fmt.drop (idx + 4) := by
              rw [List.drop_eq_getElem_cons hlt2, List.drop_eq_getElem_cons hlt3]
            have h1' : fmt[idx + 2]'hlt2 = (fmt ++ [0#8])[idx + 2]'hi2 := (List.getElem_append_left hlt2).symm
            have h2' : fmt[idx + 3]'hlt3 = 0x24#8 := by simpa [List.getElem_append_left hlt3] using hd
            rw [hdrop, h2', startsWithPosArg, h1', hdig2] at hnoPos; cases hnoPos
          | inr heq3 => simp [heq3] at hd
        sym_bind_regs rbB
        have haddr3 : rb.x19 + 3#64 = fmtPtr + BitVec.ofNat 64 (idx + 3) := by
          rw [hx19]; rw [BitVec.ofNat_add]; bv_solve
        refine reaches_pre
          (P' := ctx ∗ regsOwn rbB ∗ CodeAtomLoaded printf_coreAtom pl ∗
                 ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
                 ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
                 vaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
                 ptsTo (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1 dqSrc rawBs ∗
                 ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          (by rw [fmt_byte_eq hi2]; sep_perm) ?_
        rw [fmt_byte_eq hi3, ← haddr3]
        sym_steps to 0x2ac
        rw [haddr3]
        sym_branch hbrDollar
        · exfalso
          have h36 : BitVec.truncate 32 36#64 = 0x24#32 := by decide
          rw [h36] at hbrDollar
          have heq := congrArg (BitVec.truncate 8) (beq_iff_eq.mp hbrDollar)
          exact hneDollar (by simpa using heq)
        · sym_steps to 0x2b4
          sym_branch hbrPosUsed
          sym_steps to 0x2b8
          sym_branch hbrF0
          · exfalso; rw [hx24] at hbrF0; exact hfNe (beq_iff_eq.mp hbrF0)
          · sym_bind_regs rb0
            refine reaches_pre ?_
              (parsePrec_star_va_ok (R := R) (fmtPtr := fmtPtr) (dqFmt := dqFmt) (dqSrc := dqSrc)
                (rb := rb) (rb0 := rb0) hctx hidx hrawLen hspAlign hsrcAlign
                rfl hx19 rfl rfl rfl rfl rfl hx24 rfl rfl rfl rfl
                (simdCalleeSavedEq_refl rb) hcont)
            rw [fmt_byte_eq hi3]; sep_cancel

/-! ## 3. DFA Entry Wrapper (`+03c8` → `+0410`) -/

/-- Initialize `ps = 0` at `+03c8` and execute `parseStateDfa_loop_ok` to `+0410`. -/
theorem parseDfa_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {idx psOut : Nat} {st : BitVec 32} {convChar : BitVec 8} {rest : List (BitVec 8)}
    (hidx : idx ≤ fmt.length)
    (hdfa : parseStateDfa 0 (fmt.drop idx) = some (psOut, st, convChar, rest))
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw0 : rb.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32)
    (hx20 : rb.x20 = statesTableAddr pl)
    (hcont : ∀ rb' : MachineRegs,
      let consumed := (fmt.drop idx).length - rest.length
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + consumed) →
      rb'.x11.truncate 32 = BitVec.ofNat 32 psOut →
      rb'.x1.truncate 32 = st →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x12.truncate 32 = rb.x12.truncate 32 →
      rb'.x20 = statesTableAddr pl →
      rb'.x21 = rb.x21 → rb'.x22 = rb.x22 → rb'.x23 = rb.x23 →
      rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
      rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x410#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x3c8#64)
      (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x3cc
  sym_bind_regs rb0
  refine reaches_pre ?_
    (parseStateDfa_loop_ok (R := R) (dqFmt := dqFmt) hctx hfmtBound (fmt.drop idx) idx 0 psOut st convChar rest rb0
      hidx (by omega) rfl hdfa hx19 hw0 (by simp [rb0]) hx20 hcont)
  sep_cancel

end VerifiedLibraries.MuslRust.PrintfEngine
