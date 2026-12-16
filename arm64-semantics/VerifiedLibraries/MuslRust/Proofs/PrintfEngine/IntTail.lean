/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.OutputTail

/-!
# Shared Integer Common Tail (`PrintfEngine.IntTail`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves musl `printf_core`'s shared integer common tail (`+06c4..+0728`,
  `+0af8..+0b08` → `+009c`), factoring each short basic-block sequence into its own lemma.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem zero_or_trunc32 (x : BitVec 64) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x)) =
    BitVec.truncate 32 x := by bv_solve

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_solve

private theorem trunc32_and_shr31 (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& BitVec.zeroExtend 64 (b >>> 31)) =
    a &&& (b >>> 31) := by bv_solve

private theorem fl_clear_zero_pad (fl : BitVec 32) (xp : Bool) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (if ((if xp = true then 1#32 else 0#32) != BitVec.truncate 32 0#64) = true
       then BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 fl &&& 18446462598732775423#64))
       else BitVec.zeroExtend 64 fl))) =
    if xp then fl &&& ~~~FLAG_ZERO_PAD else fl := by
  cases xp <;> simp [FLAG_ZERO_PAD] <;> bv_solve

private theorem msb_zero_of_nonneg (p : BitVec 32) (hp : 0 ≤ p.toInt) : p >>> 31 = 0#32 := by
  bv_solve

private theorem and255_of_trunc32_bool {x : BitVec 64} {b : Bool}
    (hx : x.truncate 32 = if b then 1#32 else 0#32) :
    (x &&& 255#64) = if b then 1#64 else 0#64 := by
  have h1 : (x &&& 255#64) = (x.truncate 32).zeroExtend 64 &&& 255#64 := by bv_solve
  rw [h1, hx]; cases b <;> decide

private theorem se_ofNat32_lt31 {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  have hlsb : (BitVec.ofNat 32 n).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp only [show 31 < 32 by omega, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    simp [Nat.div_eq_of_lt hn]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by simpa [BitVec.msb_eq_getLsbD_last] using hlsb)]
  apply BitVec.eq_of_toNat_eq; simp; omega

private theorem sle_ofNat64_of_le {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 64 a) ((BitVec.ofNat 32 b).signExtend 64) = true := by
  rw [se_ofNat32_lt31 hb, BitVec.sle_eq_decide, bv64_ofNat_toInt (by omega), bv64_ofNat_toInt (by omega)]
  exact decide_eq_true (by omega)

/-- Effective integer precision `pEff` computed by `+06c4..+0720`. -/
@[expose] def intEffectivePrec (argVal : BitVec 64) (p : BitVec 32) (bodyLen : Nat) : Nat :=
  if argVal == 0#64 && p == 0#32 then 0
  else
    let minDigits := bodyLen + (if argVal == 0#64 then 1 else 0)
    let pNat := if p.toInt < 0 then 0 else p.toNat
    max bodyLen (max minDigits pNat)

private theorem intTail_zeroCase_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f prefixPtr : BitVec 64} {dqPref : Dfrac} {prefixBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl' flags : BitVec 32} {w cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx4 : rb.x4 = prefixPtr)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefixBs.length)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw25 : rb.x25.truncate 32 = fl')
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hwBound : w < 2 ^ 31)
    (hlBound : prefixBs.length + 0 < 2 ^ 31)
    (hcntRoom : cnt + max w (prefixBs.length + 0) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + max w (prefixBs.length + 0)))
    (hcont : ∀ rb' : MachineRegs,
      let out := formatPaddedOutput fl' (BitVec.ofNat 32 w) (BitVec.ofNat 32 0) prefixBs []
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (max w (prefixBs.length + 0)) →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo prefixPtr dqPref prefixBs ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 ([] : List (BitVec 8)).length) .full [] ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0xaf8#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo prefixPtr dqPref prefixBs ∗
       ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 ([] : List (BitVec 8)).length) .full [] ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x72c
  sym_bind_regs rb1
  have hw22_1 : rb1.x22.truncate 32 = BitVec.ofNat 32 (prefixBs.length + 0) := by
    simp [rb1, hw5]
  have hw27_1 : rb1.x27.truncate 32 = BitVec.ofNat 32 0 := by
    simp [rb1, hw22]
  have hx12_1 : rb1.x12 = BitVec.ofNat 64 ([] : List (BitVec 8)).length := by simp [rb1]
  have hx28_1 : rb1.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 ([] : List (BitVec 8)).length := by simp [rb1]
  refine reaches_pre ?_
    (printfCore_paddedTail_at_72c_ok (R := R) (dqPref := dqPref) (dqBody := .full)
      (rb := rb1) (bodyBs := []) (acc := acc)
      hctx hPl sink hrem hspAlign hx24 hx4 hw5 hx28_1 hx12_1
      hw27_1 hw25 hw26 hw22_1 hw23 (by simp) hwBound hlBound hcntRoom hnoErr houtBd hcont)
  sep_cancel

private theorem intTail_gen_step2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f prefixPtr : BitVec 64} {dqPref : Dfrac} {prefixBs bodyBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl' p flags : BitVec 32} {minDigits pEff w cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx4 : rb.x4 = prefixPtr)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefixBs.length)
    (hx0 : rb.x0 = BitVec.ofNat 64 minDigits)
    (hw1 : rb.x1.truncate 32 = 0x7fffffff#32)
    (hx12 : rb.x12 = BitVec.ofNat 64 bodyBs.length)
    (hw25 : rb.x25.truncate 32 = fl')
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hx27 : rb.x27 = p.signExtend 64)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx28 : rb.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length)
    (hminLt : minDigits < 2 ^ 31)
    (hpEffEq : pEff = max minDigits (if p.toInt < 0 then 0 else p.toNat))
    (hbodyLeEff : bodyBs.length ≤ pEff)
    (hwBound : w < 2 ^ 31)
    (hlBound : prefixBs.length + pEff < 2 ^ 31)
    (hcntRoom : cnt + max w (prefixBs.length + pEff) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + max w (prefixBs.length + pEff)))
    (hcont : ∀ rb' : MachineRegs,
      let out := formatPaddedOutput fl' (BitVec.ofNat 32 w) (BitVec.ofNat 32 pEff) prefixBs bodyBs
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (max w (prefixBs.length + pEff)) →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo prefixPtr dqPref prefixBs ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x704#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo prefixPtr dqPref prefixBs ∗
       ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hpeffBound : pEff < 2 ^ 31 := by omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x718
  sym_bind_regs rbA
  have hcselEq : BitVec.truncate 32 (if rb.x27.sle rb.x0 = true then rb.x0 else rb.x27) = BitVec.ofNat 32 pEff := by
    rw [hpEffEq, hx0, hx27]; exact csel_ge_max64 minDigits p hminLt
  have hw27A : rbA.x27.truncate 32 = BitVec.ofNat 32 pEff := by
    dsimp only [rbA]; rw [trunc32_zext64, zero_or_trunc32, hcselEq]
  have hsubEq : BitVec.truncate 32 rb.x1 - BitVec.truncate 32 rb.x5 =
      BitVec.ofNat 32 (0x7fffffff - prefixBs.length) := by
    rw [hw1, hw5]; apply BitVec.eq_of_toNat_eq; bv_omega
  have hnoOv : BitVec.slt (BitVec.ofNat 32 (0x7fffffff - prefixBs.length)) (BitVec.ofNat 32 pEff) = false := by
    rw [subPState_lt_iff_nat (by omega) hpeffBound]; exact decide_eq_false (by omega)
  sym_branch hbrLe
  · sym_steps to 0x724
    sym_branch hbrOv
    · exfalso
      rw [hsubEq, zero_or_trunc32, hcselEq, hnoOv] at hbrOv; cases hbrOv
    · sym_bind_regs rbB
      refine reaches_pre ?_
        (printfCore_paddedTail_at_728_ok (R := R) (post := post) (dqPref := dqPref) (dqBody := .full)
          (rb := rbB) (acc := acc) hctx hPl sink hrem hspAlign
          hx24 hx4 hw5 hx28 hx12 hw27A hw25 hw26 hw23 hbodyLeEff hwBound hlBound hcntRoom hnoErr houtBd hcont)
      sep_cancel
  · exfalso
    rw [hx12, hcselEq, sle_ofNat64_of_le hbodyLeEff hpeffBound] at hbrLe; cases hbrLe

private theorem intTail_generalCase_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f prefixPtr : BitVec 64} {dqPref : Dfrac} {prefixBs bodyBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl' p flags : BitVec 32} {argVal : BitVec 64} {w cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx4 : rb.x4 = prefixPtr)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefixBs.length)
    (hw0 : rb.x0.truncate 32 = if argVal == 0#64 then 1#32 else 0#32)
    (hw25 : rb.x25.truncate 32 = fl')
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx28 : rb.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length)
    (hbodyMax : bodyBs.length ≤ 32)
    (hnotzp : ¬(argVal = 0#64 ∧ p = 0#32))
    (hwBound : w < 2 ^ 31)
    (hlBound : prefixBs.length + intEffectivePrec argVal p bodyBs.length < 2 ^ 31)
    (hcntRoom : cnt + max w (prefixBs.length + intEffectivePrec argVal p bodyBs.length) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + max w (prefixBs.length + intEffectivePrec argVal p bodyBs.length)))
    (hcont : ∀ rb' : MachineRegs,
      let pEff := intEffectivePrec argVal p bodyBs.length
      let out := formatPaddedOutput fl' (BitVec.ofNat 32 w) (BitVec.ofNat 32 pEff) prefixBs bodyBs
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (max w (prefixBs.length + pEff)) →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo prefixPtr dqPref prefixBs ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x6ec#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo prefixPtr dqPref prefixBs ∗
       ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hcondFalse : (argVal == 0#64 && p == 0#32) = false := by
    by_cases h1 : argVal = 0#64
    · by_cases h2 : p = 0#32
      · exact absurd ⟨h1, h2⟩ hnotzp
      · simp [h1, h2]
    · simp [h1]
  let minDigits := bodyBs.length + (if argVal == 0#64 then 1 else 0)
  let pEff := intEffectivePrec argVal p bodyBs.length
  have hpEffEq : pEff = max minDigits (if p.toInt < 0 then 0 else p.toNat) := by
    simp only [pEff, intEffectivePrec, hcondFalse, Bool.false_eq_true, ↓reduceIte, minDigits]
    split <;> omega
  have hbodyLeEff : bodyBs.length ≤ pEff := by
    rw [hpEffEq]; dsimp only [minDigits]; split <;> omega
  have hminLt : minDigits < 2 ^ 31 := by
    dsimp only [minDigits]; split <;> omega
  have hx12Val : (rb.sp + 0xe0#64) - (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) =
      BitVec.ofNat 64 bodyBs.length := by bv_omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x704
  sym_bind_regs rb0
  have hx12_0 : rb0.x12 = BitVec.ofNat 64 bodyBs.length := by
    simp only [rb0, hx28]; exact hx12Val
  have hx0_0 : rb0.x0 = BitVec.ofNat 64 minDigits := by
    simp only [rb0, hx28, hx12Val, and255_of_trunc32_bool hw0]
    dsimp only [minDigits]; split <;> bv_omega
  have hx27_0 : rb0.x27 = p.signExtend 64 := by
    simp only [rb0, sxtw_eq_signExtend, hw27]
  have hw1_0 : rb0.x1.truncate 32 = 0x7fffffff#32 := by simp [rb0]
  refine reaches_pre ?_
    (intTail_gen_step2_ok (R := R) (post := post) (dqPref := dqPref)
      (rb := rb0) (acc := acc) hctx hPl sink hrem hspAlign
      hx24 hx4 hw5 hx0_0 hw1_0 hx12_0 hw25 hw26 hx27_0 hw23 hx28 hminLt hpEffEq hbodyLeEff
      hwBound hlBound hcntRoom hnoErr houtBd hcont)
  sep_cancel

/-- Shared integer common tail (`+06c4` → `+009c`): handles `xp` flag clearing, `argVal = 0 ∧ p = 0`,
    digit-count vs precision selection, and delegates to the 6-phase padded tail. -/
theorem printfCore_intTail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f prefixPtr : BitVec 64} {dqPref : Dfrac} {prefixBs bodyBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl p flags : BitVec 32} {xp : Bool} {argVal : BitVec 64} {w cnt : Nat}
    {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx4 : rb.x4 = prefixPtr)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefixBs.length)
    (hx10 : rb.x10 = argVal)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx28 : rb.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length)
    (hbodyMax : bodyBs.length ≤ 32)
    (hzeroBody : argVal = 0#64 → bodyBs = [])
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hlBound : prefixBs.length + intEffectivePrec argVal p bodyBs.length < 2 ^ 31)
    (hcntRoom : cnt + max w (prefixBs.length + intEffectivePrec argVal p bodyBs.length) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + max w (prefixBs.length + intEffectivePrec argVal p bodyBs.length)))
    (hcont : ∀ rb' : MachineRegs,
      let out := formatIntCommon fl (BitVec.ofNat 32 w) p xp argVal prefixBs bodyBs
      let totalW := max w (prefixBs.length + intEffectivePrec argVal p bodyBs.length)
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo prefixPtr dqPref prefixBs ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x6c4#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo prefixPtr dqPref prefixBs ∗
       ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have htstZero : ((if xp then 1#32 else 0#32) &&& (p >>> 31)) = 0#32 := by
    cases xp
    · simp
    · simp [msb_zero_of_nonneg p (hxpPrec rfl)]
  let fl' : BitVec 32 := if xp then fl &&& ~~~FLAG_ZERO_PAD else fl
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x6c8
  sym_branch hbrXp
  · exfalso
    rw [hw12, hw27, trunc32_and_shr31, htstZero] at hbrXp; simp at hbrXp
  · sym_steps! to 0x6e8
    sym_bind_regs rbMid
    have hflMid : rbMid.x25.truncate 32 = fl' := by
      simpa only [rbMid, hw12, hw25] using fl_clear_zero_pad fl xp
    have hw0Mid : rbMid.x0.truncate 32 = if argVal == 0#64 then 1#32 else 0#32 := by
      simp only [rbMid, hx10]
      by_cases h1 : argVal = 0#64 <;> simp [h1]
    have hspMid : rbMid.sp = rb.sp := rfl
    have hx4Mid : rbMid.x4 = prefixPtr := hx4
    have hw5Mid : rbMid.x5.truncate 32 = BitVec.ofNat 32 prefixBs.length := hw5
    have hw22Mid : rbMid.x22.truncate 32 = 0#32 := hw22
    have hx24Mid : rbMid.x24 = f := hx24
    have hw26Mid : rbMid.x26.truncate 32 = BitVec.ofNat 32 w := hw26
    have hw27Mid : rbMid.x27.truncate 32 = p := hw27
    have hw23Mid : rbMid.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) := hw23
    have hx28Mid : rbMid.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length := hx28
    have hx19Mid : rbMid.x19 = rb.x19 := rfl
    have hx20Mid : rbMid.x20 = rb.x20 := rfl
    have hx21Mid : rbMid.x21 = rb.x21 := rfl
    have hx29Mid : rbMid.x29 = rb.x29 := rfl
    have hsimdMid : SimdCalleeSavedEq rb rbMid := simdCalleeSavedEq_refl rb
    have hcondNe : ConditionHolds .NE rbMid.pstate = (argVal == 0#64 && p == 0#32) := by
      unfold ConditionHolds
      simp only [rbMid, hx10, hw27]
      by_cases h1 : argVal = 0#64 <;> by_cases h2 : p = 0#32 <;> simp [h1, h2, PState.ofBits4]
    clear_value rbMid
    sym_branch hbrZero
    · -- `argVal == 0 && p == 0` -> `+0af8`
      simp only [Bool.and_eq_true, beq_iff_eq] at hbrZero
      rcases hbrZero with ⟨harg0, hp0⟩
      have hbodyNil : bodyBs = [] := hzeroBody harg0
      subst harg0; subst hp0; subst hbodyNil
      have hpeff0 : intEffectivePrec 0#64 0#32 0 = 0 := by decide
      have hfmtEq : formatIntCommon fl (BitVec.ofNat 32 w) 0#32 xp 0#64 prefixBs [] =
          formatPaddedOutput fl' (BitVec.ofNat 32 w) (BitVec.ofNat 32 0) prefixBs [] := by
        simp [formatIntCommon, fl']
      simp only [List.length_nil, hpeff0] at hlBound hcntRoom houtBd
      have hstep := intTail_zeroCase_ok (R := R) (post := post) (dqPref := dqPref)
        (rb := rbMid) (acc := acc) hctx hPl sink hrem (hspMid.symm ▸ hspAlign)
        hx24Mid hx4Mid hw5Mid hw22Mid hflMid hw26Mid hw23Mid hwBound hlBound hcntRoom hnoErr houtBd ?_
      · rw [hspMid] at hstep
        exact reaches_pre (by sep_cancel) hstep
      · intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
        have hcont' := hcont rb2 (hsp2.trans hspMid) (hx19_2.trans hx19Mid) (hx20_2.trans hx20Mid)
          (hx21_2.trans hx21Mid) hx24_2 (hx29_2.trans hx29Mid)
          (by simpa [hpeff0] using hw10_2) (simdCalleeSavedEq_trans hsimdMid hsimd2)
        simp only [hfmtEq] at hcont'
        rw [hspMid] at *
        exact reaches_pre (by sep_perm) hcont'
    · -- General case `¬(argVal = 0 ∧ p = 0)` -> `+06ec`
      have hnotzp : ¬(argVal = 0#64 ∧ p = 0#32) := by
        rintro ⟨rfl, rfl⟩; simp at hbrZero
      have hfmtEq : formatIntCommon fl (BitVec.ofNat 32 w) p xp argVal prefixBs bodyBs =
          formatPaddedOutput fl' (BitVec.ofNat 32 w)
            (BitVec.ofNat 32 (intEffectivePrec argVal p bodyBs.length)) prefixBs bodyBs := by
        have hcondF : (argVal == 0#64 && p == 0#32) = false := hbrZero
        simp [formatIntCommon, fl', hcondF, intEffectivePrec]
      have hstep := intTail_generalCase_ok (R := R) (post := post) (dqPref := dqPref)
        (rb := rbMid) (acc := acc) hctx hPl sink hrem (hspMid.symm ▸ hspAlign)
        hx24Mid hx4Mid hw5Mid hw0Mid hflMid hw26Mid hw27Mid hw23Mid
        (hspMid.symm ▸ hx28Mid) hbodyMax hnotzp hwBound hlBound hcntRoom hnoErr houtBd ?_
      · rw [hspMid] at hstep
        exact reaches_pre (by sep_cancel) hstep
      · intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
        have hcont' := hcont rb2 (hsp2.trans hspMid) (hx19_2.trans hx19Mid) (hx20_2.trans hx20Mid)
          (hx21_2.trans hx21Mid) hx24_2 (hx29_2.trans hx29Mid) hw10_2
          (simdCalleeSavedEq_trans hsimdMid hsimd2)
        simp only [hfmtEq] at hcont'
        rw [hspMid] at *
        exact reaches_pre (by sep_perm) hcont'

end VerifiedLibraries.MuslRust.PrintfEngine
