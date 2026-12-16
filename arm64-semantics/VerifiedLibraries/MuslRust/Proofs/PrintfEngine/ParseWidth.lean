/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ScanChunk

/-!
# Width Parsing (`PrintfEngine.ParseWidth`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Inline decimal width (`parseWidth_inline_ok`) and dynamic `*` width
  (`parseWidth_star_pass1_ok`, `parseWidth_star_pass2_ok`) at `+014c` → `+0280`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem getLsbD31_ofNat_lt31 {x : BitVec 64} {n : Nat}
    (hx : x.truncate 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 31) :
    x.getLsbD 31 = false := by
  have h1 : x.getLsbD 31 = (x.truncate 32).getLsbD 31 := by bv_solve
  have hlt : (BitVec.ofNat 32 n).toNat < 2 ^ 31 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn
  rw [h1, hx]
  exact Bool.eq_false_iff.mpr fun ht => by
    have hmsb : (BitVec.ofNat 32 n).msb = true := by
      rw [BitVec.msb_eq_getLsbD_last]; exact ht
    rw [BitVec.msb_eq_decide] at hmsb
    have hge : 2 ^ 31 ≤ (BitVec.ofNat 32 n).toNat := of_decide_eq_true hmsb
    omega

/-- Inline decimal width parsing (`+014c` → `+0280`), when `(fmt ++ [0])[idx] ≠ '*'` and parsed width
    does not overflow (`w < 2^31`). -/
theorem parseWidth_inline_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {idx w : Nat} {rest : List (BitVec 8)}
    (hidx : idx ≤ fmt.length)
    (hneStar : (fmt ++ [0#8])[idx]'(by simp; omega) ≠ 0x2a#8)
    (hparse : parseIntDigits 0#32 (fmt.drop idx) = (BitVec.ofNat 32 w, rest))
    (hwBound : w < 2 ^ 31)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw0 : rb.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hcont : ∀ rb' : MachineRegs,
      let consumed := (fmt.drop idx).length - rest.length
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + consumed) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + consumed]'(by
        have hle := parseIntDigits_length_le 0#32 (fmt.drop idx)
        rw [hparse] at hle; rw [List.length_drop] at hle
        dsimp only [consumed]; rw [List.length_drop]
        simp only [List.length_append, List.length_singleton]; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 →
      rb'.x26.truncate 32 = BitVec.ofNat 32 w →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x280#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x14c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x150
  sym_branch hbrNe
  · sym_steps to 0x234
    sym_bind_regs rb1
    have hw4_1 : rb1.x4.truncate 32 = 0x0ccccccc#32 := by
      dsimp only [rb1]; rw [zext64_trunc32_eq]; exact getint_w4_const_eq
    have hw5_1 : rb1.x5.truncate 32 = 0xfffffff6#32 := by
      dsimp only [rb1]; rw [zext64_trunc32_eq]; bv_solve
    have hw11_1 : rb1.x11.truncate 32 = 0x7fffffff#32 := by
      dsimp only [rb1]; rw [zext64_trunc32_eq]; exact trunc32_neg80000000
    have hw12_1 : rb1.x12.truncate 32 = 0xffffffff#32 := by
      dsimp only [rb1]; rw [zext64_trunc32_eq]; bv_solve
    have hw26_1 : rb1.x26.truncate 32 = 0#32 := by
      dsimp only [rb1]; rw [zext64_trunc32_eq]; simp [hw22]
    refine reaches_pre ?_
      (parseIntDigits_width_loop_ok (R := R) (dqFmt := dqFmt) hctx hfmtBound (fmt.drop idx) idx 0#32 rb1 hidx rfl
        hx19 hw0 hw4_1 hw5_1 hw11_1 hw12_1 hw26_1 ?_)
    · sep_cancel
    intro rb2; dsimp only; intro hsp2 hx19_2 hw0_2 hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2
      hw26_2 hx28_2 hx29_2 hsimd2
    have hconsEq : (fmt.drop idx).length - (parseIntDigits 0#32 (fmt.drop idx)).2.length =
        (fmt.drop idx).length - rest.length := by rw [hparse]
    have hx19_2' : rb2.x19 = fmtPtr + BitVec.ofNat 64 (idx + ((fmt.drop idx).length - rest.length)) := by
      rw [← hconsEq]; exact hx19_2
    have hidxC : idx + ((fmt.drop idx).length - rest.length) < (fmt ++ [0#8]).length := by
      have hle := parseIntDigits_length_le 0#32 (fmt.drop idx)
      rw [hparse] at hle; rw [List.length_drop] at hle
      rw [List.length_drop]; simp only [List.length_append, List.length_singleton]; omega
    have hw0_2' : rb2.x0.truncate 32 = ((fmt ++ [0#8])[idx + ((fmt.drop idx).length - rest.length)]'hidxC).zeroExtend 32 := by
      simpa only [hconsEq] using hw0_2
    have hw26_2' : rb2.x26.truncate 32 = BitVec.ofNat 32 w := by rw [hw26_2, hparse]
    have hsp2' : rb2.sp = rb.sp := hsp2
    have hw2_2' : rb2.x2.truncate 32 = rb.x2.truncate 32 := hw2_2
    have hx20_2' : rb2.x20 = rb.x20 := hx20_2
    have hx21_2' : rb2.x21 = rb.x21 := hx21_2
    have hx22_2' : rb2.x22 = rb.x22 := hx22_2
    have hx23_2' : rb2.x23 = rb.x23 := hx23_2
    have hx24_2' : rb2.x24 = rb.x24 := hx24_2
    have hx25_2' : rb2.x25 = rb.x25 := hx25_2
    have hx28_2' : rb2.x28 = rb.x28 := hx28_2
    have hx29_2' : rb2.x29 = rb.x29 := hx29_2
    have hsimd2' : SimdCalleeSavedEq rb rb2 := hsimd2
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_branch hbrNeg
    · exfalso
      rw [getLsbD31_ofNat_lt31 hw26_2' hwBound] at hbrNeg; cases hbrNeg
    · exact reaches_pre (by sep_cancel)
        (hcont rb2 hsp2' hx19_2' hw0_2' hw2_2' hx20_2' hx21_2' hx22_2' hx23_2' hx24_2' hx25_2' hw26_2'
          hx28_2' hx29_2' hsimd2')
  · exfalso
    rw [hw0] at hbrNe
    have h42 : BitVec.truncate 32 42#64 = 0x2a#32 := by decide
    rw [h42] at hbrNe
    have heq := congrArg (BitVec.truncate 8) (bne_eq_false_iff_eq.mp hbrNe)
    exact hneStar (by simpa using heq)

/-- Dynamic `*` width parsing (`+014c` → `+0280`) for Pass 1 (`f = 0`, `nl_arg_used = 0`,
    non-positional `fmt[idx+1..]`). -/
theorem parseWidth_star_pass1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {idx : Nat}
    (hidx : idx < fmt.length)
    (_hstar : (fmt ++ [0#8])[idx]'(by simp; omega) = 0x2a#8)
    (hnoPos : startsWithPosArg (fmt.drop (idx + 1)) = false)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw0 : rb.x0.truncate 32 = (0x2a#8 : BitVec 8).zeroExtend 32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hx24 : rb.x24 = 0#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 1]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = 0#64 → rb'.x25 = rb.x25 →
      rb'.x26.truncate 32 = 0#32 →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x280#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x14c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
  have haddr1 : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by rw [hx19]; bv_omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x150
  sym_branch hbrNe
  · exfalso; rw [hw0] at hbrNe; simp at hbrNe
  · rw [fmt_byte_eq hi1, ← haddr1]
    sym_steps to 0x160
    rw [haddr1]
    sym_branch hbrNotDig
    · sym_steps to 0x174
      sym_branch hbrPosUsed
      sym_steps to 0x180
      sym_branch hbrF0
      · sym_bind_regs rb1
        have hw26_1 : rb1.x26.truncate 32 = 0#32 := by
          dsimp only [rb1]; rw [zext64_trunc32_eq]; simp [hw22]
        refine reaches_pre ?_
          (hcont rb1 rfl (by simp [rb1, haddr1]) (by simp [rb1]) rfl rfl rfl rfl rfl hx24 rfl
            hw26_1 rfl rfl (simdCalleeSavedEq_refl rb))
        rw [fmt_byte_eq hi1]; sep_cancel
      · exfalso; rw [hx24] at hbrF0; simp at hbrF0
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
      have haddr2 : rb.x19 + 2#64 = fmtPtr + BitVec.ofNat 64 (idx + 2) := by rw [hx19]; bv_omega
      refine reaches_pre
        (P' := ctx ∗ regsOwn rbA ∗ CodeAtomLoaded printf_coreAtom pl ∗
               ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
               ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        (by rw [fmt_byte_eq hi1]; sep_perm) ?_
      rw [fmt_byte_eq hi2, ← haddr2]
      sym_steps to 0x16c
      rw [haddr2]
      sym_branch hbrDollar
      · exfalso
        have h36 : BitVec.truncate 32 36#64 = 0x24#32 := by decide
        rw [h36] at hbrDollar
        have heq := congrArg (BitVec.truncate 8) (beq_iff_eq.mp hbrDollar)
        exact hneDollar (by simpa using heq)
      · sym_steps to 0x174
        sym_branch hbrPosUsed
        sym_steps to 0x180
        sym_branch hbrF0
        · sym_bind_regs rb1
          have hw26_1 : rb1.x26.truncate 32 = 0#32 := by
            dsimp only [rb1]; rw [zext64_trunc32_eq]; simp [hw22]
          refine reaches_pre ?_
            (hcont rb1 rfl (by simp [rb1, haddr1]) (by simp [rb1]) rfl rfl rfl rfl rfl hx24 rfl
              hw26_1 rfl rfl (simdCalleeSavedEq_refl rb))
          rw [fmt_byte_eq hi2]; sep_cancel
        · exfalso; rw [hx24] at hbrF0; simp at hbrF0

private theorem parseWidth_star_finish_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr ap stackPtr grTop vrTop stkOut : BitVec 64} {dqFmt dqSrc : Dfrac}
    {fmt rawBs : List (BitVec 8)} {grOffs vrOffs grOut fl : BitVec 32}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb rbL : MachineRegs} {idx : Nat}
    (hidx : idx < fmt.length)
    (hrawLen : rawBs.length = 4)
    (hsrcAlign : (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1.toNat % 4 = 0)
    (hstkEq : stkOut = (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).2.1)
    (hgrEq : grOut = (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).2.2.1)
    (hspL : rbL.sp = rb.sp)
    (hx0L : rbL.x0 = (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1)
    (hx19L : rbL.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1))
    (hw2L : rbL.x2.truncate 32 = rb.x2.truncate 32)
    (hx20L : rbL.x20 = rb.x20) (hx21L : rbL.x21 = rb.x21) (hx22L : rbL.x22 = rb.x22)
    (hx23L : rbL.x23 = rb.x23) (hx24L : rbL.x24 = f) (hw25L : rbL.x25.truncate 32 = fl)
    (hx28L : rbL.x28 = rb.x28) (hx29L : rbL.x29 = rb.x29)
    (hsimdL : SimdCalleeSavedEq rb rbL)
    (hcont : ∀ rb' : MachineRegs,
      let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
      let rawW := AsmCore.word32OfBytesLE rawBs 0
      let fl' := if rawW.getLsbD 31 then fl ||| FLAG_LEFT_ADJ else fl
      let w' := if rawW.getLsbD 31 then (-rawW).toNat else rawW.toNat
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 1]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = f →
      rb'.x25.truncate 32 = fl' →
      rb'.x26.truncate 32 = BitVec.ofNat 32 w' →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x280#64)
        (ctx ∗ regsOwn rb' ∗
         ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
         ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         vaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
         ptsTo step.1 dqSrc rawBs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (printfCoreAddr pl + 0x1a0#64)
      (ctx ∗ regsOwn rbL ∗
       ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
       ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
       vaListPtsTo ap .full stkOut grTop vrTop grOut vrOffs ∗
       ptsTo step.1 dqSrc rawBs ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
  have hrawBytes : rawBs = AsmCore.leBytes32 (AsmCore.word32OfBytesLE rawBs 0) := by
    have h := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := rawBs) (off := 0) (by omega)
    have htake : rawBs.take 4 = rawBs := List.take_of_length_le (by omega)
    simpa [htake] using h.symm
  let rawW := AsmCore.word32OfBytesLE rawBs 0
  have hsrcAlignL : rbL.x0.toNat % 4 = 0 := hx0L.symm ▸ hsrcAlign
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  rw [hrawBytes, fmt_byte_eq hi1, ← hx0L, ← hx19L]
  sym_steps to 0x1a8
  rw [hx0L, hx19L, ← hrawBytes]
  sym_branch hbrPos
  · have hpos : rawW.getLsbD 31 = false := by simpa [rawW] using hbrPos
    sym_bind_regs rbF
    have hw26F : rbF.x26.truncate 32 = BitVec.ofNat 32 rawW.toNat := by
      dsimp only [rbF]; rw [zext64_trunc32_eq]; apply BitVec.eq_of_toNat_eq; simp [rawW]
    have hcont' := hcont rbF hspL rfl (by simp [rbF]) hw2L hx20L hx21L hx22L hx23L hx24L
      (by simp only [show (AsmCore.word32OfBytesLE rawBs 0).getLsbD 31 = false from hpos, Bool.false_eq_true, ↓reduceIte]; exact hw25L)
      (by simp only [show (AsmCore.word32OfBytesLE rawBs 0).getLsbD 31 = false from hpos, Bool.false_eq_true, ↓reduceIte]; exact hw26F)
      hx28L hx29L hsimdL
    rw [← hstkEq, ← hgrEq] at hcont'
    refine reaches_pre ?_ hcont'
    rw [fmt_byte_eq hi1]; sep_cancel
  · have hneg : rawW.getLsbD 31 = true := by simpa [rawW] using hbrPos
    sym_steps to 0x280
    sym_bind_regs rbF
    have hw25F : rbF.x25.truncate 32 = fl ||| FLAG_LEFT_ADJ := by
      dsimp only [rbF]; rw [zext64_trunc32_eq, hw25L]; unfold FLAG_LEFT_ADJ; bv_solve
    have hw26F : rbF.x26.truncate 32 = BitVec.ofNat 32 (-rawW).toNat := by
      dsimp only [rbF]; rw [zext64_trunc32_eq]
      have h0 : BitVec.truncate 32 0#64 = 0#32 := by decide
      rw [h0, BitVec.zero_sub]; apply BitVec.eq_of_toNat_eq; simp [rawW]
    have hcont' := hcont rbF hspL rfl (by simp [rbF]) hw2L hx20L hx21L hx22L hx23L hx24L
      (by simpa [rawW, hneg] using hw25F) (by simpa [rawW, hneg] using hw26F) hx28L hx29L hsimdL
    rw [← hstkEq, ← hgrEq] at hcont'
    refine reaches_pre ?_ hcont'
    rw [fmt_byte_eq hi1]; sep_cancel

private theorem parseWidth_star_va_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr ap stackPtr grTop vrTop : BitVec 64} {dqFmt dqSrc : Dfrac}
    {fmt rawBs : List (BitVec 8)} {grOffs vrOffs fl : BitVec 32}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb rb0 : MachineRegs} {idx : Nat}
    (hidx : idx < fmt.length)
    (hrawLen : rawBs.length = 4)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (_hapAlign : ap.toNat % 8 = 0)
    (hsrcAlign : (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1.toNat % 4 = 0)
    (hsp0 : rb0.sp = rb.sp)
    (hx19_0 : rb0.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1))
    (hw2_0 : rb0.x2.truncate 32 = rb.x2.truncate 32)
    (hx20_0 : rb0.x20 = rb.x20) (hx21_0 : rb0.x21 = rb.x21) (hx22_0 : rb0.x22 = rb.x22)
    (hx23_0 : rb0.x23 = rb.x23) (hx24_0 : rb0.x24 = f) (hw25_0 : rb0.x25.truncate 32 = fl)
    (hx28_0 : rb0.x28 = rb.x28) (hx29_0 : rb0.x29 = rb.x29)
    (hsimd0 : SimdCalleeSavedEq rb rb0)
    (hcont : ∀ rb' : MachineRegs,
      let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
      let rawW := AsmCore.word32OfBytesLE rawBs 0
      let fl' := if rawW.getLsbD 31 then fl ||| FLAG_LEFT_ADJ else fl
      let w' := if rawW.getLsbD 31 then (-rawW).toNat else rawW.toNat
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 1]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = f →
      rb'.x25.truncate 32 = fl' →
      rb'.x26.truncate 32 = BitVec.ofNat 32 w' →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x280#64)
        (ctx ∗ regsOwn rb' ∗
         ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
         ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         vaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
         ptsTo step.1 dqSrc rawBs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (printfCoreAddr pl + 0x184#64)
      (ctx ∗ regsOwn rb0 ∗
       ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
       ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
       vaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
       ptsTo step.1 dqSrc rawBs ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hspAlign0 : rb0.sp.toNat % 16 = 0 := hsp0.symm ▸ hspAlign
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  rw [vaListPtsTo_split_eq, ← hsp0]
  sym_steps to 0x190
  have h0_32 : BitVec.truncate 32 0#64 = 0#32 := by decide
  have h8_32 : BitVec.truncate 32 8#64 = 8#32 := by decide
  sym_branch hbrGrNeg
  · have hgrNeg : grOffs.getLsbD 31 = true := hbrGrNeg
    sym_steps to 0x218
    sym_branch hbrGt0
    · have hgt0 : decide (0 < (grOffs + 8#32).toInt) = true := by
        rw [h0_32, h8_32, va_gr_gt0_iff] at hbrGt0; exact hbrGt0
      sym_steps to 0x1a0
      sym_bind_regs rbL
      have hstepEq : popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs =
          (stackPtr, (stackPtr + 11#64) &&& 0xfffffffffffffff8#64, grOffs + 8#32, vrOffs) := by
        rw [popArgVaStep_int_eq]; dsimp only; rw [hgrNeg, hgt0]; rfl
      refine reaches_pre ?_
        (parseWidth_star_finish_ok (R := R) (dqFmt := dqFmt) (dqSrc := dqSrc) (rb := rb) (rbL := rbL)
          hctx hidx hrawLen hsrcAlign (by rw [hstepEq]) (by rw [hstepEq]) hsp0 (by simp [rbL, hstepEq])
          hx19_0 hw2_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hw25_0 hx28_0 hx29_0 hsimd0 hcont)
      rw [vaListPtsTo_split_eq, hsp0, h8_32]; sep_cancel
    · have hle0 : decide (0 < (grOffs + 8#32).toInt) = false := by
        rw [h0_32, h8_32, va_gr_gt0_iff] at hbrGt0; exact hbrGt0
      sym_steps to 0x1a0
      sym_bind_regs rbL
      have hstepEq : popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs =
          (grTop + grOffs.signExtend 64, stackPtr, grOffs + 8#32, vrOffs) := by
        rw [popArgVaStep_int_eq]; dsimp only; rw [hgrNeg, hle0]; rfl
      have hx0L : rbL.x0 = (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1 := by
        rw [hstepEq]
      refine reaches_pre ?_
        (parseWidth_star_finish_ok (R := R) (dqFmt := dqFmt) (dqSrc := dqSrc) (rb := rb) (rbL := rbL)
          hctx hidx hrawLen hsrcAlign (by rw [hstepEq]) (by rw [hstepEq]) hsp0 hx0L
          hx19_0 hw2_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hw25_0 hx28_0 hx29_0 hsimd0 hcont)
      rw [vaListPtsTo_split_eq, hsp0, h8_32]; sep_cancel
  · have hgrPos : grOffs.getLsbD 31 = false := hbrGrNeg
    sym_steps to 0x1a0
    sym_bind_regs rbL
    have hstepEq : popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs =
        (stackPtr, (stackPtr + 11#64) &&& 0xfffffffffffffff8#64, grOffs, vrOffs) := by
      rw [popArgVaStep_int_eq]; dsimp only; rw [hgrPos]; rfl
    refine reaches_pre ?_
      (parseWidth_star_finish_ok (R := R) (dqFmt := dqFmt) (dqSrc := dqSrc) (rb := rb) (rbL := rbL)
        hctx hidx hrawLen hsrcAlign (by rw [hstepEq]) (by rw [hstepEq]) hsp0 (by simp [rbL, hstepEq])
        hx19_0 hw2_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hw25_0 hx28_0 hx29_0 hsimd0 hcont)
    rw [vaListPtsTo_split_eq, hsp0]; sep_cancel

/-- Dynamic `*` width parsing (`+014c` → `+0280`) for Pass 2 (`f ≠ 0`): consumes `'*'`, reads `w`
    via inlined `va_arg(ap, int)` (matching `popArgVaStep 10#32`), and if `w < 0` sets `FLAG_LEFT_ADJ`
    and negates `w`. -/
theorem parseWidth_star_pass2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr ap stackPtr grTop vrTop : BitVec 64} {dqFmt dqSrc : Dfrac}
    {fmt rawBs : List (BitVec 8)} {grOffs vrOffs fl : BitVec 32}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {idx : Nat}
    (hfNe : f ≠ 0#64)
    (hidx : idx < fmt.length)
    (_hstar : (fmt ++ [0#8])[idx]'(by simp; omega) = 0x2a#8)
    (hnoPos : startsWithPosArg (fmt.drop (idx + 1)) = false)
    (hrawLen : rawBs.length = 4)
    (_hneMin : AsmCore.word32OfBytesLE rawBs 0 ≠ 0x80000000#32)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (_hapAlign : ap.toNat % 8 = 0)
    (hsrcAlign : (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1.toNat % 4 = 0)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hw0 : rb.x0.truncate 32 = (0x2a#8 : BitVec 8).zeroExtend 32)
    (_hw22 : rb.x22.truncate 32 = 0#32)
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hcont : ∀ rb' : MachineRegs,
      let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
      let rawW := AsmCore.word32OfBytesLE rawBs 0
      let fl' := if rawW.getLsbD 31 then fl ||| FLAG_LEFT_ADJ else fl
      let w' := if rawW.getLsbD 31 then (-rawW).toNat else rawW.toNat
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1) →
      rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + 1]'(by simp; omega)).zeroExtend 32 →
      rb'.x2.truncate 32 = rb.x2.truncate 32 →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = f →
      rb'.x25.truncate 32 = fl' →
      rb'.x26.truncate 32 = BitVec.ofNat 32 w' →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x280#64)
        (ctx ∗ regsOwn rb' ∗
         ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
         ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         vaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
         ptsTo step.1 dqSrc rawBs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    let step := popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (printfCoreAddr pl + 0x14c#64)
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
  have haddr1 : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by rw [hx19]; bv_omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x150
  sym_branch hbrNe
  · exfalso; rw [hw0] at hbrNe; simp at hbrNe
  · rw [fmt_byte_eq hi1, ← haddr1]
    sym_steps to 0x160
    rw [haddr1]
    sym_branch hbrNotDig
    · sym_steps to 0x174
      sym_branch hbrPosUsed
      sym_steps to 0x180
      sym_branch hbrF0
      · exfalso; rw [hx24] at hbrF0; exact hfNe (beq_iff_eq.mp hbrF0)
      · sym_bind_regs rb0
        refine reaches_pre ?_
          (parseWidth_star_va_ok (R := R) (fmtPtr := fmtPtr) (dqFmt := dqFmt) (dqSrc := dqSrc)
            (rb := rb) (rb0 := rb0) hctx hidx hrawLen hspAlign _hapAlign hsrcAlign
            rfl (by dsimp only [rb0]; exact haddr1) rfl rfl rfl rfl rfl hx24 hw25 rfl rfl
            (simdCalleeSavedEq_refl rb) hcont)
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
      have haddr2 : rb.x19 + 2#64 = fmtPtr + BitVec.ofNat 64 (idx + 2) := by rw [hx19]; bv_omega
      refine reaches_pre
        (P' := ctx ∗ regsOwn rbA ∗ CodeAtomLoaded printf_coreAtom pl ∗
               ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
               ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
               vaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
               ptsTo (popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs).1 dqSrc rawBs ∗
               ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        (by rw [fmt_byte_eq hi1]; sep_perm) ?_
      rw [fmt_byte_eq hi2, ← haddr2]
      sym_steps to 0x16c
      rw [haddr2]
      sym_branch hbrDollar
      · exfalso
        have h36 : BitVec.truncate 32 36#64 = 0x24#32 := by decide
        rw [h36] at hbrDollar
        have heq := congrArg (BitVec.truncate 8) (beq_iff_eq.mp hbrDollar)
        exact hneDollar (by simpa using heq)
      · sym_steps to 0x174
        sym_branch hbrPosUsed
        sym_steps to 0x180
        sym_branch hbrF0
        · exfalso; rw [hx24] at hbrF0; exact hfNe (beq_iff_eq.mp hbrF0)
        · sym_bind_regs rb0
          refine reaches_pre ?_
            (parseWidth_star_va_ok (R := R) (fmtPtr := fmtPtr) (dqFmt := dqFmt) (dqSrc := dqSrc)
              (rb := rb) (rb0 := rb0) hctx hidx hrawLen hspAlign _hapAlign hsrcAlign
              rfl (by dsimp only [rb0]; exact haddr1) rfl rfl rfl rfl rfl hx24 hw25 rfl rfl
              (simdCalleeSavedEq_refl rb) hcont)
          rw [fmt_byte_eq hi2]; sep_cancel

end VerifiedLibraries.MuslRust.PrintfEngine
