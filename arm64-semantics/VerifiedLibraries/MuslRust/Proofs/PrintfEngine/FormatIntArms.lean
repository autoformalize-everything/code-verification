/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.FormatIntLoops

/-!
# Integer Conversion Arms (`PrintfEngine.FormatIntArms`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves the 5 integer conversion arms composing `FormatIntLoops` with
  `IntTail.printfCore_intTail_ok` and reclaiming `buf[32]`:
  `formatHex_arm_ok` (`%x`/`%X`), `formatPtr_arm_ok` (`%p`), `formatOct_arm_ok` (`%o`),
  `formatSignedDec_arm_ok` (`%d`/`%i`), `formatUnsignedDec_arm_ok` (`%u`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem hex_lcMask_eq (t : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (t.zeroExtend 32) &&& 137438953504#64) =
      (t &&& 0x20#8).zeroExtend 32 := by
  bv_solve

private theorem trunc32_or0_zero (x : BitVec 64) (h : x.truncate 32 = 0#32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (x.truncate 32)) = 0#32 := by
  rw [h]; bv_solve

private theorem prefixStr_resolve_eq (pl : LinkPlacement) (off : Nat) :
    Obj.pageOf (pl.resolveTarget (TargetRef.atom printf_core_str1_8_off0AtomId 0) (Int.ofNat off)) +
      Obj.lo12Of (pl.resolveTarget (TargetRef.atom printf_core_str1_8_off0AtomId 0) (Int.ofNat off)) =
      prefixStrAddr pl + BitVec.ofNat 64 off := by
  rw [add_pageOf_lo12Of]
  unfold prefixStrAddr LinkPlacement.resolveTarget LinkPlacement.targetBase
  simp only [printf_core_str1_8_off0AtomId, BitVec.add_zero]
  rfl

private theorem hex_x4_hi_nibble (x : BitVec 64) (b : BitVec 8)
    (h : x.truncate 32 = b.zeroExtend 32) :
    (x >>> 4) &&& 15#64 = (b >>> 4).zeroExtend 64 := by
  have : (x >>> 4) &&& 15#64 = ((x.truncate 32 >>> 4) &&& 15#32).zeroExtend 64 := by bv_solve
  rw [this, h]; bv_solve

/-! ## 1. Hexadecimal (`%x`/`%X`) & Pointer (`%p`) Arms -/

/-- Shared `%x`/`%X` body starting at `+04e0` (also reached by `%p`). -/
private theorem formatHex_body_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {t : BitVec 8} {fl p flags : BitVec 32} {xp : Bool} {argVal : BitVec 64}
    {w cnt : Nat} {acc : List (BitVec 8)}
    (ht : t = 0x78#8 ∨ t = 0x58#8)
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hw4 : rb.x4.truncate 32 = t.zeroExtend 32)
    (hw5 : rb.x5.truncate 32 = (t &&& 0x20#8).zeroExtend 32)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hcntRoom :
      let bodyBs := fmtHexDigits argVal (t &&& 0x20#8)
      let prefLen := if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
      let pEff := intEffectivePrec argVal p bodyBs.length
      prefLen + pEff < 2 ^ 31 ∧ cnt + max w (prefLen + pEff) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd :
      let bodyBs := fmtHexDigits argVal (t &&& 0x20#8)
      let prefLen := if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
      let pEff := intEffectivePrec argVal p bodyBs.length
      outBoundOk sink.outBound (acc.length + max w (prefLen + pEff)))
    (hcont : ∀ rb' : MachineRegs,
      let bodyBs := fmtHexDigits argVal (t &&& 0x20#8)
      let prefLen := if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
      let totalW := max w (prefLen + intEffectivePrec argVal p bodyBs.length)
      let out := formatHexSpec fl (BitVec.ofNat 32 w) p xp t argVal
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
         ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x4e0#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hbodyLe : (fmtHexDigits argVal (t &&& 0x20#8)).length ≤ 16 := fmtHexDigits_length_le argVal _
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x5a4
  sym_bind_regs rb0
  have hx2_0 : rb0.x2 = xdigitsTableAddr pl := by
    dsimp only [rb0]; exact add_pageOf_lo12Of _
  have hx28_0 : rb0.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 ([] : List (BitVec 8)).length := by
    dsimp only [rb0]; simp
  let Rloop := printfCoreScratch rb.sp ∗ ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗ StackBelow rb.sp rem ∗ R
  refine reaches_pre ?_
    (fmt_x_loop_ok (R := Rloop) (lcMask := t &&& 0x20#8) hctx 16 argVal [] rb0
      (by have := argVal.isLt; omega) (by simp) (by simp [rb0]) hx2_0 hw5 hx28_0 ?_)
  · dsimp only [Rloop]
    have hnil : ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 0) .full [] = emp := by simp [ptsTo_nil]
    rw [List.length_nil, hnil]; simp only [Nat.sub_zero]; sep_cancel
  intro rb1; dsimp only; intro hsp1 hx4_1 hx10_1 hx12_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1
    hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hsimd1
  dsimp only [rb0] at hsp1 hx4_1 hx10_1 hx12_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1
  rw [List.append_nil] at hx28_1 ⊢
  let bodyBs := fmtHexDigits argVal (t &&& 0x20#8)
  have hbodyLe' : bodyBs.length ≤ 16 := hbodyLe
  have hzeroBody : argVal = 0#64 → bodyBs = [] := fun h => by simp [bodyBs, h, fmtHexDigits_zero]
  have hfinish : ∀ (prefOff : Nat) (prefBs : List (BitVec 8)) (rb2 : MachineRegs),
      prefOff + prefBs.length ≤ 9 →
      prefBs = (printfPrefixTable.drop prefOff).take prefBs.length →
      prefBs = (if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then
                  if t == 0x58#8 then [0x30#8, 0x58#8] else [0x30#8, 0x78#8]
                else []) →
      rb2.sp = rb.sp →
      rb2.x4 = prefixStrAddr pl + BitVec.ofNat 64 prefOff →
      rb2.x5.truncate 32 = BitVec.ofNat 32 prefBs.length →
      rb2.x10 = argVal →
      rb2.x12.truncate 32 = (if xp then 1#32 else 0#32) →
      rb2.x19 = rb.x19 → rb2.x20 = rb.x20 → rb2.x21 = rb.x21 →
      rb2.x22.truncate 32 = 0#32 → rb2.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) →
      rb2.x24 = f → rb2.x25.truncate 32 = fl →
      rb2.x26.truncate 32 = BitVec.ofNat 32 w → rb2.x27.truncate 32 = p →
      rb2.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length →
      rb2.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb2 →
      Reaches onExit (printfCoreAddr pl + 0x6c4#64)
        (ctx ∗ regsOwn rb2 ∗ CodeAtomLoaded printf_coreAtom pl ∗
         ptsToUninit (rb.sp + 0xc0#64) (32 - bodyBs.length) ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ∗ Rloop) post := by
    intro prefOff prefBs rb2 hsub hslice hprefEq hsp2 hx4_2 hw5_2 hx10_2 hw12_2 hx19_2 hx20_2 hx21_2
      hw22_2 hw23_2 hx24_2 hw25_2 hw26_2 hw27_2 hx28_2 hx29_2 hsimd2
    have hprefPers : ctx ⊢ ptsTo (prefixStrAddr pl + BitVec.ofNat 64 prefOff) .discarded prefBs := by
      rw [hslice]; exact Entails.trans hctx (prefixStr_slice_at pl prefOff prefBs.length hsub)
    have hprefLen : prefBs.length = if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0 := by
      rw [hprefEq]
      split
      · split <;> rfl
      · rfl
    let Rtail := ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
      ptsToUninit (rb.sp + 0xc0#64) (32 - bodyBs.length) ∗ R
    refine reaches_pre ?_
      (printfCore_intTail_ok (R := Rtail) (dqPref := .discarded) (prefixBs := prefBs) (bodyBs := bodyBs)
        (acc := acc) (rb := rb2) hctx hPl sink hrem (hsp2.symm ▸ hspAlign)
        hx24_2 hx4_2 hw5_2 hx10_2 hw12_2 hw22_2 hw25_2 hw26_2 hw27_2 hw23_2 (hsp2.symm ▸ hx28_2)
        (by omega) hzeroBody hxpPrec hwBound (by rw [hprefLen]; exact hcntRoom.1)
        (by rw [hprefLen]; exact hcntRoom.2) hnoErr (by rw [hprefLen]; exact houtBd) ?_)
    · refine Entails.trans (sepConj_mono (pers_extract hprefPers) (Entails.refl _)) ?_
      dsimp only [Rloop, Rtail]; rw [hsp2]; sep_cancel
    intro rb3; dsimp only; intro hsp3 hx19_3 hx20_3 hx21_3 hx24_3 hx29_3 hw10_3 hsimd3
    have hout : formatIntCommon fl (BitVec.ofNat 32 w) p xp argVal prefBs bodyBs =
        formatHexSpec fl (BitVec.ofNat 32 w) p xp t argVal := by
      unfold formatHexSpec; rw [← hprefEq]
    rw [hprefLen] at hw10_3
    rw [hout, hsp2]
    exact reaches_pre (by dsimp only [Rtail]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb3 ∗ printfCoreScratch rb.sp ∗
              ptsTo (prefixStrAddr pl + BitVec.ofNat 64 prefOff) .discarded prefBs ∗
              ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
              ptsTo f .full (AsmCore.leBytes32 flags) ∗
              sink.rest (acc ++ formatHexSpec fl (BitVec.ofNat 32 w) p xp t argVal) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_buf32_ok rb.sp bodyBs (by omega))
        (reaches_pre (by sep_cancel)
          (hcont rb3 (hsp3.trans hsp2) (hx19_3.trans hx19_2) (hx20_3.trans hx20_2)
            (hx21_3.trans hx21_2) hx24_3 (hx29_3.trans hx29_2) hw10_3
            (simdCalleeSavedEq_trans hsimd2 hsimd3))))
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_branch hbrZero
  · have harg0 : argVal = 0#64 := by rw [hx10_1] at hbrZero; exact beq_iff_eq.mp hbrZero
    sym_steps to 0x6c4
    sym_bind_regs rb2
    have hx4_2 : rb2.x4 = prefixStrAddr pl + BitVec.ofNat 64 0 := by
      dsimp only [rb2]; unfold prefixStrAddr; rw [BitVec.add_zero]; exact add_pageOf_lo12Of _
    have hw5_2 : rb2.x5.truncate 32 = BitVec.ofNat 32 0 := by
      dsimp only [rb2]; rw [zext64_trunc32_eq, hx22_1]; exact trunc32_or0_zero rb.x22 hw22
    exact hfinish 0 [] rb2 (by decide) rfl (by simp [harg0]) hsp1 hx4_2 hw5_2 hx10_1
      (by rw [hx12_1]; exact hw12) hx19_1 hx20_1 hx21_1 (by rw [hx22_1]; exact hw22)
      (by rw [hx23_1]; exact hw23) (hx24_1.trans hx24) (by rw [hx25_1]; exact hw25) (by rw [hx26_1]; exact hw26)
      (by rw [hx27_1]; exact hw27) hx28_1 hx29_1 hsimd1
  · have hargNe : (argVal != 0#64) = true := by
      rw [hx10_1] at hbrZero; exact bne_iff_ne.mpr (by simpa using hbrZero)
    sym_branch hbrNoAlt
    · have halt0 : ((fl &&& FLAG_ALT_FORM) != 0#32) = false := by
        have h1 : rb1.x25.getLsbD 3 = fl.getLsbD 3 := by
          have : rb1.x25.truncate 32 = fl := by rw [hx25_1]; exact hw25
          rw [← this]; bv_solve
        rw [h1] at hbrNoAlt
        have hlsb : fl.getLsbD 3 = false := by simpa using hbrNoAlt
        unfold FLAG_ALT_FORM; bv_solve
      sym_steps to 0x6c4
      sym_bind_regs rb2
      have hx4_2 : rb2.x4 = prefixStrAddr pl + BitVec.ofNat 64 0 := by
        dsimp only [rb2]; unfold prefixStrAddr; rw [BitVec.add_zero]; exact add_pageOf_lo12Of _
      have hw5_2 : rb2.x5.truncate 32 = BitVec.ofNat 32 0 := by
        dsimp only [rb2]; rw [zext64_trunc32_eq, hx22_1]; exact trunc32_or0_zero rb.x22 hw22
      exact hfinish 0 [] rb2 (by decide) rfl (by simp [halt0]) hsp1 hx4_2 hw5_2 hx10_1
        (by rw [hx12_1]; exact hw12) hx19_1 hx20_1 hx21_1 (by rw [hx22_1]; exact hw22)
        (by rw [hx23_1]; exact hw23) (hx24_1.trans hx24) (by rw [hx25_1]; exact hw25) (by rw [hx26_1]; exact hw26)
        (by rw [hx27_1]; exact hw27) hx28_1 hx29_1 hsimd1
    · have halt1 : ((fl &&& FLAG_ALT_FORM) != 0#32) = true := by
        have h1 : rb1.x25.getLsbD 3 = fl.getLsbD 3 := by
          have : rb1.x25.truncate 32 = fl := by rw [hx25_1]; exact hw25
          rw [← this]; bv_solve
        rw [h1] at hbrNoAlt
        have hlsb : fl.getLsbD 3 = true := by simpa using hbrNoAlt
        unfold FLAG_ALT_FORM; bv_solve
      sym_steps to 0x6c4
      sym_bind_regs rb2
      rcases ht with rfl | rfl
      · have hx4_2 : rb2.x4 = prefixStrAddr pl + BitVec.ofNat 64 7 := by
          dsimp only [rb2]; unfold prefixStrAddr; rw [hx4_1]
          have h15 : BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) = 15#64 := by decide
          rw [h15, hex_x4_hi_nibble rb.x4 0x78#8 hw4]; exact BitVec.add_comm _ _
        exact hfinish 7 [0x30#8, 0x78#8] rb2 (by decide) (by decide)
          (by simp [hargNe, halt1]) hsp1 hx4_2 (by dsimp only [rb2]; bv_solve) hx10_1
          (by rw [hx12_1]; exact hw12) hx19_1 hx20_1 hx21_1 (by rw [hx22_1]; exact hw22)
          (by rw [hx23_1]; exact hw23) (hx24_1.trans hx24) (by rw [hx25_1]; exact hw25) (by rw [hx26_1]; exact hw26)
          (by rw [hx27_1]; exact hw27) hx28_1 hx29_1 hsimd1
      · have hx4_2 : rb2.x4 = prefixStrAddr pl + BitVec.ofNat 64 5 := by
          dsimp only [rb2]; unfold prefixStrAddr; rw [hx4_1]
          have h15 : BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) = 15#64 := by decide
          rw [h15, hex_x4_hi_nibble rb.x4 0x58#8 hw4]; exact BitVec.add_comm _ _
        exact hfinish 5 [0x30#8, 0x58#8] rb2 (by decide) (by decide)
          (by simp [hargNe, halt1]) hsp1 hx4_2 (by dsimp only [rb2]; bv_solve) hx10_1
          (by rw [hx12_1]; exact hw12) hx19_1 hx20_1 hx21_1 (by rw [hx22_1]; exact hw22)
          (by rw [hx23_1]; exact hw23) (hx24_1.trans hx24) (by rw [hx25_1]; exact hw25) (by rw [hx26_1]; exact hw26)
          (by rw [hx27_1]; exact hw27) hx28_1 hx29_1 hsimd1

/-- `%x` / `%X` arm (`+04dc` → `+009c`). -/
theorem formatHex_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {t : BitVec 8} {fl p flags : BitVec 32} {xp : Bool} {argVal : BitVec 64}
    {w cnt : Nat} {acc : List (BitVec 8)}
    (ht : t = 0x78#8 ∨ t = 0x58#8)
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hw4 : rb.x4.truncate 32 = t.zeroExtend 32)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hcntRoom :
      let bodyBs := fmtHexDigits argVal (t &&& 0x20#8)
      let prefLen := if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
      let pEff := intEffectivePrec argVal p bodyBs.length
      prefLen + pEff < 2 ^ 31 ∧ cnt + max w (prefLen + pEff) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd :
      let bodyBs := fmtHexDigits argVal (t &&& 0x20#8)
      let prefLen := if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
      let pEff := intEffectivePrec argVal p bodyBs.length
      outBoundOk sink.outBound (acc.length + max w (prefLen + pEff)))
    (hcont : ∀ rb' : MachineRegs,
      let bodyBs := fmtHexDigits argVal (t &&& 0x20#8)
      let prefLen := if argVal != 0#64 && (fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
      let totalW := max w (prefLen + intEffectivePrec argVal p bodyBs.length)
      let out := formatHexSpec fl (BitVec.ofNat 32 w) p xp t argVal
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
         ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x4dc#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x4e0
  sym_bind_regs rb0
  have hw5_0 : rb0.x5.truncate 32 = (t &&& 0x20#8).zeroExtend 32 := by
    dsimp only [rb0]; rw [zext64_trunc32_eq, hw4]; exact hex_lcMask_eq t
  exact reaches_pre (by sep_cancel)
    (formatHex_body_ok (R := R) (acc := acc) (rb := rb0) hctx hPl sink ht hrem hspAlign hw4 hw5_0
      hw12 hw22 hw23 hx24 hw25 hw26 hw27 hxpPrec hwBound hcntRoom hnoErr houtBd hcont)

/-- `%p` arm (`+0574` → `+009c`): promotes `p' = max_u32(p, 16)`, sets `FLAG_ALT_FORM`, delegates to `%x`. -/
theorem formatPtr_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl p flags : BitVec 32} {xp : Bool} {argVal : BitVec 64}
    {w cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hcntRoom :
      let p' := if 16#32 ≤ p then p else 16#32
      let bodyBs := fmtHexDigits argVal 0x20#8
      let prefLen := if argVal != 0#64 then 2 else 0
      let pEff := intEffectivePrec argVal p' bodyBs.length
      prefLen + pEff < 2 ^ 31 ∧ cnt + max w (prefLen + pEff) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd :
      let p' := if 16#32 ≤ p then p else 16#32
      let bodyBs := fmtHexDigits argVal 0x20#8
      let prefLen := if argVal != 0#64 then 2 else 0
      let pEff := intEffectivePrec argVal p' bodyBs.length
      outBoundOk sink.outBound (acc.length + max w (prefLen + pEff)))
    (hcont : ∀ rb' : MachineRegs,
      let p' := if 16#32 ≤ p then p else 16#32
      let bodyBs := fmtHexDigits argVal 0x20#8
      let prefLen := if argVal != 0#64 then 2 else 0
      let totalW := max w (prefLen + intEffectivePrec argVal p' bodyBs.length)
      let out := formatPtrSpec fl (BitVec.ofNat 32 w) p xp argVal
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
         ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x574#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  let p' := if 16#32 ≤ p then p else 16#32
  have hxpPrec' : xp = true → 0 ≤ p'.toInt := fun h => by
    have hp := hxpPrec h
    dsimp only [p']; split
    · exact hp
    · decide
  have haltOr : (((fl ||| FLAG_ALT_FORM) &&& FLAG_ALT_FORM) != 0#32) = true := by
    unfold FLAG_ALT_FORM; bv_solve
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x4e0
  sym_bind_regs rb0
  have hw4_0 : rb0.x4.truncate 32 = (0x78#8 : BitVec 8).zeroExtend 32 := by dsimp only [rb0]; bv_solve
  have hw5_0 : rb0.x5.truncate 32 = (0x78#8 &&& 0x20#8 : BitVec 8).zeroExtend 32 := by dsimp only [rb0]; bv_solve
  have hw25_0 : rb0.x25.truncate 32 = fl ||| FLAG_ALT_FORM := by
    dsimp only [rb0]; rw [zext64_trunc32_eq, hw25]; unfold FLAG_ALT_FORM
    have hbit : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x ||| 34359738376#64) = x ||| 8#32 := by
      intro x; bv_solve
    exact hbit fl
  have hw27_0 : rb0.x27.truncate 32 = p' := by
    dsimp only [rb0, p']; rw [zext64_trunc32_eq, hw27]
    have h16 : BitVec.truncate 32 16#64 = 16#32 := by decide
    rw [h16]
    by_cases hle : 16#32 ≤ p
    · simp only [hle, decide_true, ↓reduceIte, zext64_trunc32_eq]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, zext64_trunc32_eq]
  have hcntRoom' :
      let bodyBs := fmtHexDigits argVal (0x78#8 &&& 0x20#8)
      let prefLen := if argVal != 0#64 && ((fl ||| FLAG_ALT_FORM) &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
      let pEff := intEffectivePrec argVal p' bodyBs.length
      prefLen + pEff < 2 ^ 31 ∧ cnt + max w (prefLen + pEff) ≤ 0x7fffffff := by
    simpa [haltOr, p'] using hcntRoom
  have houtBd' :
      let bodyBs := fmtHexDigits argVal (0x78#8 &&& 0x20#8)
      let prefLen := if argVal != 0#64 && ((fl ||| FLAG_ALT_FORM) &&& FLAG_ALT_FORM) != 0#32 then 2 else 0
      let pEff := intEffectivePrec argVal p' bodyBs.length
      outBoundOk sink.outBound (acc.length + max w (prefLen + pEff)) := by
    simpa [haltOr, p'] using houtBd
  exact reaches_pre (by sep_cancel)
    (formatHex_body_ok (R := R) (acc := acc) (rb := rb0) (t := 0x78#8) (fl := fl ||| FLAG_ALT_FORM) (p := p')
      hctx hPl sink (Or.inl rfl) hrem hspAlign hw4_0 hw5_0 hw12 hw22 hw23 hx24 hw25_0 hw26 hw27_0
      hxpPrec' hwBound hcntRoom' hnoErr houtBd' (fun rb' hsp' hx19' hx20' hx21' hx24' hx29' hw10' hsimd' => by
        have h32 : (0x78#8 &&& 0x20#8 : BitVec 8) = 0x20#8 := by decide
        have hw10'' : rb'.x10.truncate 32 = BitVec.ofNat 32
            (max w ((if argVal != 0#64 then 2 else 0) +
              intEffectivePrec argVal p' (fmtHexDigits argVal 0x20#8).length)) := by
          simpa only [haltOr, Bool.and_true, h32] using hw10'
        exact hcont rb' hsp' hx19' hx20' hx21' hx24' hx29' hw10'' hsimd'))

/-! ## 2. Octal (`%o`) Arm -/

/-- `%o` arm (`+05c8` → `+009c`). -/
theorem formatOct_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl p flags : BitVec 32} {xp : Bool} {argVal : BitVec 64}
    {w cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hcntRoom :
      let bodyBs := fmtOctDigits argVal
      let p' := if (fl &&& FLAG_ALT_FORM) != 0#32 && !(Int.ofNat bodyBs.length < p.toInt) then
                  BitVec.ofNat 32 (bodyBs.length + 1) else p
      let pEff := intEffectivePrec argVal p' bodyBs.length
      pEff < 2 ^ 31 ∧ cnt + max w pEff ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd :
      let bodyBs := fmtOctDigits argVal
      let p' := if (fl &&& FLAG_ALT_FORM) != 0#32 && !(Int.ofNat bodyBs.length < p.toInt) then
                  BitVec.ofNat 32 (bodyBs.length + 1) else p
      let pEff := intEffectivePrec argVal p' bodyBs.length
      outBoundOk sink.outBound (acc.length + max w pEff))
    (hcont : ∀ rb' : MachineRegs,
      let bodyBs := fmtOctDigits argVal
      let p' := if (fl &&& FLAG_ALT_FORM) != 0#32 && !(Int.ofNat bodyBs.length < p.toInt) then
                  BitVec.ofNat 32 (bodyBs.length + 1) else p
      let totalW := max w (intEffectivePrec argVal p' bodyBs.length)
      let out := formatOctSpec fl (BitVec.ofNat 32 w) p xp argVal
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
         ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x5c8#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  let bodyBs := fmtOctDigits argVal
  have hbodyLe : bodyBs.length ≤ 22 := fmtOctDigits_length_le argVal
  let p' := if (fl &&& FLAG_ALT_FORM) != 0#32 && !(Int.ofNat bodyBs.length < p.toInt) then
              BitVec.ofNat 32 (bodyBs.length + 1) else p
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x5e8
  sym_bind_regs rb0
  have hx28_0 : rb0.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 ([] : List (BitVec 8)).length := by
    dsimp only [rb0]; simp
  let Rloop := printfCoreScratch rb.sp ∗ ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗ StackBelow rb.sp rem ∗ R
  refine reaches_pre ?_
    (fmt_o_loop_ok (R := Rloop) hctx 22 argVal [] rb0
      (by have := argVal.isLt; omega) (by simp) (by simp [rb0]) hx28_0 ?_)
  · dsimp only [Rloop]
    have hnil : ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 0) .full [] = emp := by simp [ptsTo_nil]
    rw [List.length_nil, hnil]; simp only [Nat.sub_zero]; sep_cancel
  intro rb1; dsimp only; intro hsp1 hx10_1 hx12_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1
    hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hsimd1
  rw [List.append_nil] at hx28_1 ⊢
  have hzeroBody : argVal = 0#64 → bodyBs = [] := fun h => by simp [bodyBs, h, fmtOctDigits_zero]
  have hfinish : ∀ rb2 : MachineRegs,
      rb2.sp = rb.sp →
      rb2.x4 = prefixStrAddr pl →
      rb2.x5.truncate 32 = 0#32 →
      rb2.x10 = argVal →
      rb2.x12.truncate 32 = (if xp then 1#32 else 0#32) →
      rb2.x19 = rb.x19 → rb2.x20 = rb.x20 → rb2.x21 = rb.x21 →
      rb2.x22.truncate 32 = 0#32 → rb2.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) →
      rb2.x24 = f → rb2.x25.truncate 32 = fl →
      rb2.x26.truncate 32 = BitVec.ofNat 32 w → rb2.x27.truncate 32 = p' →
      rb2.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length →
      rb2.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb2 →
      Reaches onExit (printfCoreAddr pl + 0x6c4#64)
        (ctx ∗ regsOwn rb2 ∗ CodeAtomLoaded printf_coreAtom pl ∗
         ptsToUninit (rb.sp + 0xc0#64) (32 - bodyBs.length) ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ∗ Rloop) post := by
    intro rb2 hsp2 hx4_2 hw5_2 hx10_2 hw12_2 hx19_2 hx20_2 hx21_2 hw22_2 hw23_2 hx24_2 hw25_2
      hw26_2 hw27_2 hx28_2 hx29_2 hsimd2
    have hxpPrec' : xp = true → 0 ≤ p'.toInt := fun h => by
      dsimp only [p']; split
      · rw [bv32_ofNat_toInt (by omega)]; omega
      · exact hxpPrec h
    have hprefPers : ctx ⊢ ptsTo (prefixStrAddr pl) .discarded [] := by
      have := prefixStr_slice_at pl 0 0 (by omega); rw [BitVec.add_zero] at this
      exact Entails.trans hctx this
    let Rtail := ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
      ptsToUninit (rb.sp + 0xc0#64) (32 - bodyBs.length) ∗ R
    refine reaches_pre ?_
      (printfCore_intTail_ok (R := Rtail) (dqPref := .discarded) (prefixBs := []) (bodyBs := bodyBs)
        (acc := acc) (rb := rb2) hctx hPl sink hrem (hsp2.symm ▸ hspAlign)
        hx24_2 hx4_2 hw5_2 hx10_2 hw12_2 hw22_2 hw25_2 hw26_2 hw27_2 hw23_2 (hsp2.symm ▸ hx28_2)
        (by omega) hzeroBody hxpPrec' hwBound (by simpa [p'] using hcntRoom.1)
        (by simpa [p'] using hcntRoom.2) hnoErr (by simpa [p'] using houtBd) ?_)
    · refine Entails.trans (sepConj_mono (pers_extract hprefPers) (Entails.refl _)) ?_
      dsimp only [Rloop, Rtail]; rw [hsp2]; sep_cancel
    intro rb3; dsimp only; intro hsp3 hx19_3 hx20_3 hx21_3 hx24_3 hx29_3 hw10_3 hsimd3
    have hout : formatIntCommon fl (BitVec.ofNat 32 w) p' xp argVal [] bodyBs =
        formatOctSpec fl (BitVec.ofNat 32 w) p xp argVal := rfl
    rw [List.length_nil, Nat.zero_add] at hw10_3
    rw [hout, hsp2]
    exact reaches_pre (by dsimp only [Rtail]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb3 ∗ printfCoreScratch rb.sp ∗
              ptsTo (prefixStrAddr pl) .discarded [] ∗
              ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
              ptsTo f .full (AsmCore.leBytes32 flags) ∗
              sink.rest (acc ++ formatOctSpec fl (BitVec.ofNat 32 w) p xp argVal) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_buf32_ok rb.sp bodyBs (by omega))
        (reaches_pre (by sep_cancel)
          (hcont rb3 (hsp3.trans hsp2) (hx19_3.trans hx19_2) (hx20_3.trans hx20_2)
            (hx21_3.trans hx21_2) hx24_3 (hx29_3.trans hx29_2) hw10_3
            (simdCalleeSavedEq_trans hsimd2 hsimd3))))
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_branch hbrNoAlt
  · have halt0 : ((fl &&& FLAG_ALT_FORM) != 0#32) = false := by
      have h1 : rb1.x25.getLsbD 3 = fl.getLsbD 3 := by
        have : rb1.x25.truncate 32 = fl := by rw [hx25_1]; exact hw25
        rw [← this]; bv_solve
      rw [h1] at hbrNoAlt
      have hlsb : fl.getLsbD 3 = false := by simpa using hbrNoAlt
      unfold FLAG_ALT_FORM; bv_solve
    sym_steps to 0x6c4
    sym_bind_regs rb2
    have hx4_2 : rb2.x4 = prefixStrAddr pl := by dsimp only [rb2]; exact add_pageOf_lo12Of _
    have hw5_2 : rb2.x5.truncate 32 = 0#32 := by
      dsimp only [rb2]; rw [zext64_trunc32_eq, hx22_1]; exact trunc32_or0_zero rb0.x22 hw22
    exact hfinish rb2 hsp1 hx4_2 hw5_2 hx10_1 (by rw [hx12_1]; exact hw12) hx19_1 hx20_1 hx21_1
      (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) (hx24_1.trans hx24) (by rw [hx25_1]; exact hw25)
      (by rw [hx26_1]; exact hw26)
      (by simp only [p', halt0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [hx27_1]; exact hw27)
      hx28_1 hx29_1 hsimd1
  · have halt1 : ((fl &&& FLAG_ALT_FORM) != 0#32) = true := by
      have h1 : rb1.x25.getLsbD 3 = fl.getLsbD 3 := by
        have : rb1.x25.truncate 32 = fl := by rw [hx25_1]; exact hw25
        rw [← this]; bv_solve
      rw [h1] at hbrNoAlt
      have hlsb : fl.getLsbD 3 = true := by simpa using hbrNoAlt
      unfold FLAG_ALT_FORM; bv_solve
    sym_steps to 0x5fc
    have hlenSub : (rb1.sp + 0xe0#64) - rb1.x28 = BitVec.ofNat 64 bodyBs.length := by
      rw [hsp1, hx28_1]; bv_solve
    have hsltIff : BitVec.slt (BitVec.ofNat 64 bodyBs.length) (p.signExtend 64) =
        decide (Int.ofNat bodyBs.length < p.toInt) := by
      rw [BitVec.slt_eq_decide, bv64_ofNat_toInt (by omega), BitVec.toInt_signExtend_of_le (by omega)]
      rfl
    sym_branch hbrLt
    · have hlt : decide (Int.ofNat bodyBs.length < p.toInt) = true := by
        rw [hlenSub, show rb1.x27.truncate 32 = p by rw [hx27_1]; exact hw27, hsltIff] at hbrLt; exact hbrLt
      sym_steps to 0x6c4
      sym_bind_regs rb2
      have hx4_2 : rb2.x4 = prefixStrAddr pl := by dsimp only [rb2]; exact add_pageOf_lo12Of _
      have hw5_2 : rb2.x5.truncate 32 = 0#32 := by
        dsimp only [rb2]; rw [zext64_trunc32_eq, hx22_1]; exact trunc32_or0_zero rb0.x22 hw22
      exact hfinish rb2 hsp1 hx4_2 hw5_2 hx10_1 (by rw [hx12_1]; exact hw12) hx19_1 hx20_1 hx21_1
        (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) (hx24_1.trans hx24) (by rw [hx25_1]; exact hw25)
        (by rw [hx26_1]; exact hw26)
        (by simp only [p', halt1, hlt, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rw [hx27_1]; exact hw27)
        hx28_1 hx29_1 hsimd1
    · have hge : decide (Int.ofNat bodyBs.length < p.toInt) = false := by
        rw [hlenSub, show rb1.x27.truncate 32 = p by rw [hx27_1]; exact hw27, hsltIff] at hbrLt; exact hbrLt
      sym_steps to 0x6c4
      sym_bind_regs rb2
      have hx4_2 : rb2.x4 = prefixStrAddr pl := by dsimp only [rb2]; exact add_pageOf_lo12Of _
      have hw5_2 : rb2.x5.truncate 32 = 0#32 := by
        dsimp only [rb2]; rw [zext64_trunc32_eq, hx22_1]; exact trunc32_or0_zero rb0.x22 hw22
      have hw27_2 : rb2.x27.truncate 32 = p' := by
        dsimp only [rb2, p']; rw [zext64_trunc32_eq, hlenSub]
        simp only [halt1, hge, Bool.not_false, Bool.and_true, ↓reduceIte]
        have h1 : BitVec.truncate 32 1#64 = 1#32 := by decide
        have htr : BitVec.truncate 32 (BitVec.ofNat 64 bodyBs.length) = BitVec.ofNat 32 bodyBs.length := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [h1, htr, ← BitVec.ofNat_add]
      exact hfinish rb2 hsp1 hx4_2 hw5_2 hx10_1 (by rw [hx12_1]; exact hw12) hx19_1 hx20_1 hx21_1
        (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) (hx24_1.trans hx24) (by rw [hx25_1]; exact hw25)
        (by rw [hx26_1]; exact hw26) hw27_2 hx28_1 hx29_1 hsimd1

/-! ## 3. Signed & Unsigned Decimal (`%d`/`%i`, `%u`) Arms -/

/-- Shared decimal body starting at `+064c` (used by `%d`, `%i`, `%u`). -/
private theorem formatDec_body_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem prefOff : Nat} {prefBs : List (BitVec 8)}
    {fl p flags : BitVec 32} {xp : Bool} {absVal : BitVec 64}
    {w cnt : Nat} {acc : List (BitVec 8)}
    (hsub : prefOff + prefBs.length ≤ 9)
    (hslice : prefBs = (printfPrefixTable.drop prefOff).take prefBs.length)
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx4 : rb.x4 = prefixStrAddr pl + BitVec.ofNat 64 prefOff)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefBs.length)
    (hx10 : rb.x10 = absVal)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hcntRoom :
      let bodyBs := fmtDecDigits absVal
      let pEff := intEffectivePrec absVal p bodyBs.length
      prefBs.length + pEff < 2 ^ 31 ∧ cnt + max w (prefBs.length + pEff) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd :
      let bodyBs := fmtDecDigits absVal
      let pEff := intEffectivePrec absVal p bodyBs.length
      outBoundOk sink.outBound (acc.length + max w (prefBs.length + pEff)))
    (hcont : ∀ rb' : MachineRegs,
      let bodyBs := fmtDecDigits absVal
      let totalW := max w (prefBs.length + intEffectivePrec absVal p bodyBs.length)
      let out := formatIntCommon fl (BitVec.ofNat 32 w) p xp absVal prefBs bodyBs
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x64c#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  let bodyBs := fmtDecDigits absVal
  have hbodyLe : bodyBs.length ≤ 20 := fmtDecDigits_length_le absVal
  have hprefPers : ctx ⊢ ptsTo (prefixStrAddr pl + BitVec.ofNat 64 prefOff) .discarded prefBs := by
    rw [hslice]; exact Entails.trans hctx (prefixStr_slice_at pl prefOff prefBs.length hsub)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x6b0
  sym_bind_regs rb0
  have hx11_0 : rb0.x11 = 0xcccccccccccccccd#64 := by
    change ((14757395258967641292#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 65535 <<< 0) |||
      BitVec.ofNat 64 52429 <<< 0) = 0xcccccccccccccccd#64
    exact dec_magic_const_eq.symm
  have hx28_0 : rb0.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 ([] : List (BitVec 8)).length := by
    dsimp only [rb0]; simp
  let Rloop := printfCoreScratch rb.sp ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
    sink.rest acc ∗ StackBelow rb.sp rem ∗ R
  refine reaches_pre ?_
    (fmt_u_loop_ok (R := Rloop) hctx 20 absVal [] rb0
      (by have := absVal.isLt; omega) (by simp) (by dsimp only [rb0]; exact hx10)
      hx11_0 hx28_0 ?_)
  · dsimp only [Rloop]
    have hnil : ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 0) .full [] = emp := by simp [ptsTo_nil]
    rw [List.length_nil, hnil]; simp only [Nat.sub_zero]; sep_cancel
  intro rb1; dsimp only; intro hsp1 hx4_1 hx5_1 hx10_1 hx12_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1
    hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hsimd1
  dsimp only [rb0] at hsp1 hx4_1 hx5_1 hx10_1 hx12_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1
  rw [List.append_nil] at hx28_1 ⊢
  have hzeroBody : absVal = 0#64 → bodyBs = [] := fun h => by simp [bodyBs, h, fmtDecDigits_zero]
  let Rtail := ptsToUninit (rb.sp + 0xc0#64) (32 - bodyBs.length) ∗ R
  refine reaches_pre ?_
    (printfCore_intTail_ok (R := Rtail) (dqPref := .discarded) (prefixBs := prefBs) (bodyBs := bodyBs)
      (fl := fl) (acc := acc) (rb := rb1) hctx hPl sink hrem (hsp1.symm ▸ hspAlign)
      (hx24_1.trans hx24) (hx4_1.trans hx4) (by rw [hx5_1]; exact hw5) (hx10_1.trans hx10)
      (by rw [hx12_1]; exact hw12) (by rw [hx22_1]; exact hw22) (by rw [hx25_1]; exact hw25)
      (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) (by rw [hx23_1]; exact hw23)
      (hsp1.symm ▸ hx28_1) (by omega) hzeroBody hxpPrec hwBound hcntRoom.1 hcntRoom.2 hnoErr houtBd ?_)
  · refine Entails.trans (sepConj_mono (pers_extract hprefPers) (Entails.refl _)) ?_
    dsimp only [Rloop, Rtail]; rw [hsp1]; sep_cancel
  intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
  rw [hsp1]
  exact reaches_pre (by dsimp only [Rtail]; sep_perm)
    (reaches_bupd_sub
      (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗
            ptsTo (prefixStrAddr pl + BitVec.ofNat 64 prefOff) .discarded prefBs ∗
            ptsTo f .full (AsmCore.leBytes32 flags) ∗
            sink.rest (acc ++ formatIntCommon fl (BitVec.ofNat 32 w) p xp absVal prefBs bodyBs) ∗
            StackBelow rb.sp rem ∗ R)
      (reclaim_buf32_ok rb.sp bodyBs (by omega))
      (reaches_pre (by sep_cancel)
        (hcont rb2 (hsp2.trans hsp1) (hx19_2.trans hx19_1) (hx20_2.trans hx20_1)
          (hx21_2.trans hx21_1) hx24_2 (hx29_2.trans hx29_1) hw10_2
          (simdCalleeSavedEq_trans hsimd1 hsimd2))))

/-- `%d` / `%i` arm (`+0614` → `+009c`): handles negative sign (overwriting `[sp+0xb0]`), `+`, `' '`,
    and delegates to `formatDec_body_ok`. -/
theorem formatSignedDec_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl p flags : BitVec 32} {xp : Bool} {argVal : BitVec 64}
    {w cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hcntRoom :
      let absVal := if argVal.getLsbD 63 then -argVal else argVal
      let prefLen := if argVal.getLsbD 63 || (fl &&& FLAG_MARK_POS) != 0#32 || (fl &&& FLAG_PAD_POS) != 0#32
                     then 1 else 0
      let pEff := intEffectivePrec absVal p (fmtDecDigits absVal).length
      prefLen + pEff < 2 ^ 31 ∧ cnt + max w (prefLen + pEff) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd :
      let absVal := if argVal.getLsbD 63 then -argVal else argVal
      let prefLen := if argVal.getLsbD 63 || (fl &&& FLAG_MARK_POS) != 0#32 || (fl &&& FLAG_PAD_POS) != 0#32
                     then 1 else 0
      let pEff := intEffectivePrec absVal p (fmtDecDigits absVal).length
      outBoundOk sink.outBound (acc.length + max w (prefLen + pEff)))
    (hcont : ∀ rb' : MachineRegs,
      let absVal := if argVal.getLsbD 63 then -argVal else argVal
      let prefLen := if argVal.getLsbD 63 || (fl &&& FLAG_MARK_POS) != 0#32 || (fl &&& FLAG_PAD_POS) != 0#32
                     then 1 else 0
      let totalW := max w (prefLen + intEffectivePrec absVal p (fmtDecDigits absVal).length)
      let out := formatSignedDecSpec fl (BitVec.ofNat 32 w) p xp argVal
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 absVal) ∗
         ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x614#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x618
  sym_branch hbrNeg
  · have hneg : argVal.getLsbD 63 = true := hbrNeg
    sym_steps to 0x64c
    sym_bind_regs rb0
    have hx4_0 : rb0.x4 = prefixStrAddr pl + BitVec.ofNat 64 0 := by
      dsimp only [rb0]; unfold prefixStrAddr; rw [BitVec.add_zero]; exact add_pageOf_lo12Of _
    have hx10_0 : rb0.x10 = -argVal := by dsimp only [rb0]; bv_solve
    let Rarg := ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 (-argVal)) ∗ R
    refine reaches_pre ?_
      (formatDec_body_ok (R := Rarg) (prefOff := 0) (prefBs := [0x2d#8]) (absVal := -argVal)
        (acc := acc) (rb := rb0) hctx hPl sink (by decide) (by decide) hrem hspAlign hx4_0
        (by dsimp only [rb0]; bv_solve)
        hx10_0 hw12 hw22 hw23 hx24 hw25 hw26 hw27 hxpPrec hwBound
        (by simpa [hneg] using hcntRoom) hnoErr (by simpa [hneg] using houtBd) ?_)
    · dsimp only [Rarg]; rw [show (0#64 - argVal) = -argVal by bv_solve]; sep_cancel
    intro rb1; dsimp only; intro hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 hw10_1 hsimd1
    refine reaches_pre ?_
      (hcont rb1 hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 (by simpa [hneg] using hw10_1) hsimd1)
    dsimp only [Rarg]; simp only [formatSignedDecSpec, hneg, ↓reduceIte]; sep_perm
  · have hpos : argVal.getLsbD 63 = false := hbrNeg
    let Rarg := ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗ R
    sym_branch hbrPlus
    · have hplus : ((fl &&& FLAG_MARK_POS) != 0#32) = true := by
        have h1 : rb.x25.getLsbD 11 = fl.getLsbD 11 := by rw [← hw25]; bv_solve
        rw [h1] at hbrPlus; unfold FLAG_MARK_POS; bv_solve
      sym_steps to 0x64c
      sym_bind_regs rb0
      have hx4_0 : rb0.x4 = prefixStrAddr pl + BitVec.ofNat 64 1 := by
        dsimp only [rb0]; exact prefixStr_resolve_eq pl 1
      refine reaches_pre ?_
        (formatDec_body_ok (R := Rarg) (prefOff := 1) (prefBs := [0x2b#8]) (absVal := argVal)
          (acc := acc) (rb := rb0) hctx hPl sink (by decide) (by decide) hrem hspAlign hx4_0
          (by dsimp only [rb0]; bv_solve)
          rfl hw12 hw22 hw23 hx24 hw25 hw26 hw27 hxpPrec hwBound
          (by simp only [hpos, hplus, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
            List.length_singleton] at hcntRoom ⊢; exact hcntRoom) hnoErr
          (by simp only [hpos, hplus, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
            List.length_singleton] at houtBd ⊢; exact houtBd) ?_)
      · dsimp only [Rarg]; sep_cancel
      intro rb1; dsimp only; intro hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 hw10_1 hsimd1
      refine reaches_pre ?_
        (hcont rb1 hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1
          (by simp only [hpos, hplus, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
            List.length_singleton] at hw10_1 ⊢; exact hw10_1) hsimd1)
      dsimp only [Rarg]; simp only [formatSignedDecSpec, hpos, hplus, Bool.false_eq_true, ↓reduceIte]; sep_perm
    · have hnoPlus : ((fl &&& FLAG_MARK_POS) != 0#32) = false := by
        have h1 : rb.x25.getLsbD 11 = fl.getLsbD 11 := by rw [← hw25]; bv_solve
        rw [h1] at hbrPlus; unfold FLAG_MARK_POS; bv_solve
      sym_branch hbrSpace
      · have hspace : ((fl &&& FLAG_PAD_POS) != 0#32) = true := by
          have h1 : rb.x25.getLsbD 0 = fl.getLsbD 0 := by rw [← hw25]; bv_solve
          rw [h1] at hbrSpace; unfold FLAG_PAD_POS; bv_solve
        sym_steps to 0x64c
        sym_bind_regs rb0
        have hx4_0 : rb0.x4 = prefixStrAddr pl + BitVec.ofNat 64 2 := by
          dsimp only [rb0]; exact prefixStr_resolve_eq pl 2
        refine reaches_pre ?_
          (formatDec_body_ok (R := Rarg) (prefOff := 2) (prefBs := [0x20#8]) (absVal := argVal)
            (acc := acc) (rb := rb0) hctx hPl sink (by decide) (by decide) hrem hspAlign hx4_0
            (by dsimp only [rb0]; bv_solve)
            rfl hw12 hw22 hw23 hx24 hw25 hw26 hw27 hxpPrec hwBound
            (by simp only [hpos, hnoPlus, hspace, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.length_singleton] at hcntRoom ⊢; exact hcntRoom) hnoErr
            (by simp only [hpos, hnoPlus, hspace, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.length_singleton] at houtBd ⊢; exact houtBd) ?_)
        · dsimp only [Rarg]; sep_cancel
        intro rb1; dsimp only; intro hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 hw10_1 hsimd1
        refine reaches_pre ?_
          (hcont rb1 hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1
            (by simp only [hpos, hnoPlus, hspace, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.length_singleton] at hw10_1 ⊢; exact hw10_1) hsimd1)
        dsimp only [Rarg]
        simp only [formatSignedDecSpec, hpos, hnoPlus, hspace, Bool.false_eq_true, ↓reduceIte]; sep_perm
      · have hnoSpace : ((fl &&& FLAG_PAD_POS) != 0#32) = false := by
          have h1 : rb.x25.getLsbD 0 = fl.getLsbD 0 := by rw [← hw25]; bv_solve
          rw [h1] at hbrSpace; unfold FLAG_PAD_POS; bv_solve
        sym_steps to 0x64c
        sym_bind_regs rb0
        have hx4_0 : rb0.x4 = prefixStrAddr pl + BitVec.ofNat 64 0 := by
          dsimp only [rb0]; unfold prefixStrAddr; rw [BitVec.add_zero]; exact add_pageOf_lo12Of _
        have hw5_0 : rb0.x5.truncate 32 = BitVec.ofNat 32 0 := by
          dsimp only [rb0]; rw [zext64_trunc32_eq]; exact trunc32_or0_zero rb.x22 hw22
        refine reaches_pre ?_
          (formatDec_body_ok (R := Rarg) (prefOff := 0) (prefBs := []) (absVal := argVal)
            (acc := acc) (rb := rb0) hctx hPl sink (by decide) (by decide) hrem hspAlign hx4_0 hw5_0
            rfl hw12 hw22 hw23 hx24 hw25 hw26 hw27 hxpPrec hwBound
            (by simp only [hpos, hnoPlus, hnoSpace, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.length_nil] at hcntRoom ⊢; exact hcntRoom) hnoErr
            (by simp only [hpos, hnoPlus, hnoSpace, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.length_nil] at houtBd ⊢; exact houtBd) ?_)
        · dsimp only [Rarg]; sep_cancel
        intro rb1; dsimp only; intro hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 hw10_1 hsimd1
        refine reaches_pre ?_
          (hcont rb1 hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1
            (by simp only [hpos, hnoPlus, hnoSpace, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.length_nil] at hw10_1 ⊢; exact hw10_1) hsimd1)
        dsimp only [Rarg]
        simp only [formatSignedDecSpec, hpos, hnoPlus, hnoSpace, Bool.false_eq_true, ↓reduceIte]; sep_perm

/-- `%u` arm (`+0660` → `+009c`): empty prefix, delegates to `formatDec_body_ok`. -/
theorem formatUnsignedDec_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl p flags : BitVec 32} {xp : Bool} {argVal : BitVec 64}
    {w cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hcntRoom :
      let pEff := intEffectivePrec argVal p (fmtDecDigits argVal).length
      pEff < 2 ^ 31 ∧ cnt + max w pEff ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd :
      let pEff := intEffectivePrec argVal p (fmtDecDigits argVal).length
      outBoundOk sink.outBound (acc.length + max w pEff))
    (hcont : ∀ rb' : MachineRegs,
      let totalW := max w (intEffectivePrec argVal p (fmtDecDigits argVal).length)
      let out := formatUnsignedDecSpec fl (BitVec.ofNat 32 w) p xp argVal
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
         ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x660#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x64c
  sym_bind_regs rb0
  have hx4_0 : rb0.x4 = prefixStrAddr pl + BitVec.ofNat 64 0 := by
    dsimp only [rb0]; unfold prefixStrAddr; rw [BitVec.add_zero]; exact add_pageOf_lo12Of _
  have hw5_0 : rb0.x5.truncate 32 = BitVec.ofNat 32 0 := by
    dsimp only [rb0]; rw [zext64_trunc32_eq]; exact trunc32_or0_zero rb.x22 hw22
  let Rarg := ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗ R
  refine reaches_pre ?_
    (formatDec_body_ok (R := Rarg) (prefOff := 0) (prefBs := []) (absVal := argVal)
      (acc := acc) (rb := rb0) hctx hPl sink (by decide) (by decide) hrem hspAlign hx4_0 hw5_0
      rfl hw12 hw22 hw23 hx24 hw25 hw26 hw27 hxpPrec hwBound
      (by simpa using hcntRoom) hnoErr (by simpa using houtBd) ?_)
  · dsimp only [Rarg]; sep_cancel
  intro rb1; dsimp only; intro hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 hw10_1 hsimd1
  refine reaches_pre ?_
    (hcont rb1 hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 (by simpa using hw10_1) hsimd1)
  dsimp only [Rarg]; sep_perm

end VerifiedLibraries.MuslRust.PrintfEngine
