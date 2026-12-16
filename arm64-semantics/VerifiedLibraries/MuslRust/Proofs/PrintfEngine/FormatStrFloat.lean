/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.OutputTail
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ScanChunk

/-!
# Character, String, & Floating-Point Conversion Arms (`PrintfEngine.FormatStrFloat`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves:
  1. `formatChar_arm_ok` (`%c`, `+04d4` → `+009c`).
  2. `formatStr_arm_ok` (`%s`, `+0828` → `+009c`, covering `NULL` → `"(null)"`, `p ≥ 0`, and `p < 0`).
  3. `formatFloat_arm_ok` (`%e/%E/%f/%F/%g/%G/%a/%A`, `+0990` → `+009c`, delegating to `fmt_fp`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pure Helpers -/

private theorem clr_zero_pad_eq' (fl : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 fl &&& 18446462598732775423#64) = fl &&& ~~~FLAG_ZERO_PAD := by
  unfold FLAG_ZERO_PAD; bv_solve

private theorem reclaim_buf32_last1 (sp : BitVec 64) (b : BitVec 8) :
    ptsToUninit (sp + 0xc0#64) 31 ∗ ptsTo (sp + 0xdf#64) .full [b] ⊢
      |==> ptsToUninit (sp + 0xc0#64) 0x20 := by
  have h1 : ptsToUninit (sp + 0xc0#64) 31 ⊢ |==> ptsToUninit (sp + 0xc0#64) 31 := bupd_intro _
  have h2 := ptsTo_reclaim_len (a := sp + 0xdf#64) (bs := [b]) (len := 1) rfl
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  have haddr : sp + 0xc0#64 + BitVec.ofNat 64 31 = sp + 0xdf#64 := by bv_solve
  rw [ptsToUninit_merge_eq (tot := 0x20) haddr (by omega) (by omega)]; exact Entails.refl _

private theorem str_prefix_focus_eq {s : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {len : Nat}
    (hlen : len ≤ bs.length) :
    ptsTo s dq bs = ptsTo s dq (bs.take len) ∗ PtsToFocusedRest s dq bs 0 len := by
  exact AtomSep.ptsTo_focus_eq_simplified (base := s) (addr := s) (dq := dq)
    (fullBs := bs) (off := 0) (len := len) (by simp [BitVec.add_zero]) (by omega)
    (by simp [AtomSep.Pure.readSlice])

private theorem str_byte_focus_eq {s : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {i : Nat}
    (hi : i < bs.length) :
    ptsTo s dq bs = ptsTo (s + BitVec.ofNat 64 i) dq [bs[i]'hi] ∗ PtsToFocusedRest s dq bs i 1 := by
  have htake : AtomSep.Pure.readSlice bs i 1 = [bs[i]'hi] := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
  exact AtomSep.ptsTo_focus_eq_simplified (base := s) (addr := s + BitVec.ofNat 64 i) (dq := dq)
    (fullBs := bs) (off := i) (len := 1) rfl (by omega) htake

private theorem tst_xp_neg_prec_false {xp : Bool} {p : BitVec 32} (hxpPrec : xp = true → 0 ≤ p.toInt) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (if xp = true then 1#32 else 0#32) &&& BitVec.zeroExtend 64 (p >>> 31)) = 0#32 := by
  cases xp with
  | false => bv_solve
  | true =>
    have hp := hxpPrec rfl
    have hlt : p.toNat < 2 ^ 31 := by
      have hti := BitVec.toInt_eq_toNat_cond p
      split at hti <;> omega
    have hmsb : p.getLsbD 31 = false :=
      Bool.eq_false_iff.mpr fun ht => by
        have hmsb' : p.msb = true := by rw [BitVec.msb_eq_getLsbD_last]; exact ht
        rw [BitVec.msb_eq_decide] at hmsb'
        have := of_decide_eq_true hmsb'; omega
    bv_solve

private theorem getLsbD31_ofNat32_lt {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).getLsbD 31 = false := by
  have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).getLsbD 31 = (BitVec.ofNat 32 n).getLsbD 31 := by bv_solve
  have hlt : (BitVec.ofNat 32 n).toNat < 2 ^ 31 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn
  rw [h1]
  exact Bool.eq_false_iff.mpr fun ht => by
    have hmsb : (BitVec.ofNat 32 n).msb = true := by rw [BitVec.msb_eq_getLsbD_last]; exact ht
    rw [BitVec.msb_eq_decide] at hmsb
    have := of_decide_eq_true hmsb; omega

private theorem sle_ofNat64_self (n : Nat) (hn : n < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 64 n) ((BitVec.ofNat 32 n).signExtend 64) = true := by
  have htr : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by apply BitVec.eq_of_toNat_eq; simp
  have hse : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
    rw [← htr]; exact sxtw_nat_lt31 htr hn
  rw [hse, BitVec.sle_eq_decide]; simp

/-! ## 2. `%c` Conversion Arm (`+04d4` → `+009c`) -/

/-- `%c` conversion arm (`+04d4` → `+009c`): loads byte from `[sp + 0xb0]`, stores at `[sp + 0xdf]`,
    clears `FLAG_ZERO_PAD`, delegates to `OutputTail.printfCore_paddedTail_at_72c_ok`, and reclaims
    `buf[32]`. -/
theorem formatChar_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {argVal : BitVec 64} {w cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hwBound : w < 2 ^ 31)
    (hcntRoom : cnt + max w 1 ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + max w 1))
    (hcont : ∀ rb' : MachineRegs,
      let out := formatCharSpec fl (BitVec.ofNat 32 w) argVal
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (max w 1) →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
         ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x4d4#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hprefPers : ctx ⊢ ptsTo (prefixStrAddr pl) .discarded [] := by
    have := prefixStr_slice_at pl 0 0 (by omega); rw [BitVec.add_zero] at this
    exact Entails.trans hctx this
  have hsplit : ptsToUninit (rb.sp + 0xc0#64) 0x20 =
      ptsToUninit (rb.sp + 0xc0#64) 31 ∗ ptsToUninit (rb.sp + 0xdf#64) 1 := by
    have h := ptsToUninit_split (rb.sp + 0xc0#64) 31 1 (by omega)
    have ha : rb.sp + 0xc0#64 + BitVec.ofNat 64 31 = rb.sp + 0xdf#64 := by bv_solve
    simpa [ha] using h
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  rw [hsplit]
  sym_steps to 0x72c
  sym_bind_regs rb0
  have hx4_0 : rb0.x4 = prefixStrAddr pl := by dsimp only [rb0]; exact add_pageOf_lo12Of _
  have hw5_0 : rb0.x5.truncate 32 = BitVec.ofNat 32 0 := by dsimp only [rb0]; rw [zext64_trunc32_eq]; simp [hw22]
  have hw25_0 : rb0.x25.truncate 32 = fl &&& ~~~FLAG_ZERO_PAD := by
    dsimp only [rb0]; rw [zext64_trunc32_eq, hw25]; exact clr_zero_pad_eq' fl
  let Rtail := ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
    ptsToUninit (rb.sp + 0xc0#64) 31 ∗ R
  refine reaches_pre ?_
    (printfCore_paddedTail_at_72c_ok (R := Rtail) (dqPref := .discarded) (dqBody := .full)
      (prefixBs := []) (bodyBs := [argVal.truncate 8]) (fl := fl &&& ~~~FLAG_ZERO_PAD) (p := 1)
      (acc := acc) (rb := rb0) hctx hPl sink hrem hspAlign hx24 hx4_0 hw5_0
      (by dsimp only [rb0]) (by dsimp only [rb0]; rfl)
      (by dsimp only [rb0]; rw [zext64_trunc32_eq]; bv_solve)
      hw25_0 hw26
      (by dsimp only [rb0]; rw [zext64_trunc32_eq]; bv_solve)
      hw23
      (by simp) hwBound (by simp) (by simpa using hcntRoom) hnoErr (by simpa using houtBd) ?_)
  · refine Entails.trans (sepConj_mono (pers_extract hprefPers) (Entails.refl _)) ?_
    dsimp only [Rtail]; sep_cancel
  intro rb1; dsimp only; intro hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 hw10_1 hsimd1
  rw [List.length_nil, Nat.zero_add] at hw10_1
  exact reaches_pre (by dsimp only [Rtail]; sep_perm)
    (reaches_bupd_sub
      (R := ctx ∗ regsOwn rb1 ∗ printfCoreScratch rb.sp ∗
            ptsTo (prefixStrAddr pl) .discarded [] ∗
            ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
            ptsTo f .full (AsmCore.leBytes32 flags) ∗
            sink.rest (acc ++ formatCharSpec fl (BitVec.ofNat 32 w) argVal) ∗
            StackBelow rb.sp rem ∗ R)
      (reclaim_buf32_last1 rb.sp (argVal.truncate 8))
      (reaches_pre (by sep_cancel)
        (hcont rb1 hsp1 hx19_1 hx20_1 hx21_1 hx24_1 hx29_1 hw10_1 hsimd1)))

/-! ## 3. `%s` Conversion Arm (`+0828` → `+009c`) -/

/-- Shared `%s` tail at `+0804`: clears `FLAG_ZERO_PAD`, checks `x12 ≤ p`, delegates to
    `OutputTail.printfCore_paddedTail_at_728_ok`, and restores the full `ptsTo strPtr dqStr strBs`. -/
private theorem formatStr_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f strPtr : BitVec 64} {dqStr : Dfrac} {strBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb rb1 : MachineRegs} {rem strLen w cnt : Nat}
    {fl flags : BitVec 32} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hstrLe : strLen ≤ strBs.length)
    (hstrLt : strLen < 2 ^ 31)
    (hwBound : w < 2 ^ 31)
    (hcntRoom : cnt + max w strLen ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + max w strLen))
    (hsp1 : rb1.sp = rb.sp)
    (hx12_1 : rb1.x12 = strPtr + BitVec.ofNat 64 strLen)
    (hx19_1 : rb1.x19 = rb.x19) (hx20_1 : rb1.x20 = rb.x20) (hx21_1 : rb1.x21 = rb.x21)
    (hw22_1 : rb1.x22.truncate 32 = 0#32)
    (hw23_1 : rb1.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24_1 : rb1.x24 = f)
    (hw25_1 : rb1.x25.truncate 32 = fl)
    (hw26_1 : rb1.x26.truncate 32 = BitVec.ofNat 32 w)
    (hx27_1 : rb1.x27 = BitVec.ofNat 64 strLen)
    (hx28_1 : rb1.x28 = strPtr)
    (hx29_1 : rb1.x29 = rb.x29)
    (hsimd1 : SimdCalleeSavedEq rb rb1)
    (hcont : ∀ rb' : MachineRegs,
      let out := formatStrSpec fl (BitVec.ofNat 32 w) (strBs.take strLen)
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (max w strLen) →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo strPtr dqStr strBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x804#64)
      (ctx ∗ regsOwn rb1 ∗ printfCoreScratch rb.sp ∗
       ptsTo strPtr dqStr strBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hprefPers : ctx ⊢ ptsTo (prefixStrAddr pl) .discarded [] := by
    have := prefixStr_slice_at pl 0 0 (by omega); rw [BitVec.add_zero] at this
    exact Entails.trans hctx this
  have htakeLen : (strBs.take strLen).length = strLen := by rw [List.length_take]; omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x820
  rw [trunc32_neg80000000]
  have hsub12 : rb1.x12 - rb1.x28 = BitVec.ofNat 64 strLen := by rw [hx12_1, hx28_1]; bv_solve
  have hw27Tr : rb1.x27.truncate 32 = BitVec.ofNat 32 strLen := by
    rw [hx27_1]; apply BitVec.eq_of_toNat_eq; simp
  sym_branch hbrGt
  · exfalso
    rw [hsub12, hw27Tr] at hbrGt
    have hnotGt : ¬BitVec.slt ((BitVec.ofNat 32 strLen).signExtend 64) (BitVec.ofNat 64 strLen) := by
      have htr : (BitVec.ofNat 64 strLen).truncate 32 = BitVec.ofNat 32 strLen := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [← htr, sxtw_nat_lt31 htr hstrLt, BitVec.slt_eq_decide]; simp
    have : BitVec.slt ((BitVec.ofNat 32 strLen).signExtend 64) (BitVec.ofNat 64 strLen) = false :=
      Bool.eq_false_iff.mpr (by simpa using hnotGt)
    rw [this] at hbrGt; cases hbrGt
  · sym_steps to 0x728
    sym_bind_regs rb2
    have hx4_2 : rb2.x4 = prefixStrAddr pl := by dsimp only [rb2]; exact add_pageOf_lo12Of _
    have hw5_2 : rb2.x5.truncate 32 = BitVec.ofNat 32 0 := by dsimp only [rb2]; rw [zext64_trunc32_eq]; simp [hw22_1]
    have hw25_2 : rb2.x25.truncate 32 = fl &&& ~~~FLAG_ZERO_PAD := by
      dsimp only [rb2]; rw [zext64_trunc32_eq, hw25_1]; exact clr_zero_pad_eq' fl
    have hx12_2 : rb2.x12 = BitVec.ofNat 64 (strBs.take strLen).length := by
      dsimp only [rb2]; rw [htakeLen]; exact hsub12
    have hw27_2 : rb2.x27.truncate 32 = BitVec.ofNat 32 strLen := hw27Tr
    let Rtail := PtsToFocusedRest strPtr dqStr strBs 0 strLen ∗ R
    refine reaches_pre ?_
      (printfCore_paddedTail_at_728_ok (R := Rtail) (dqPref := .discarded) (dqBody := dqStr)
        (prefixBs := []) (bodyBs := strBs.take strLen) (p := strLen) (acc := acc) (rb := rb2)
        hctx hPl sink hrem (hsp1.symm ▸ hspAlign) hx24_1 hx4_2 hw5_2 hx28_1 hx12_2 hw27_2
        hw25_2 hw26_1 hw23_1 (by omega) hwBound (by simpa using hstrLt) (by simpa using hcntRoom)
        hnoErr (by simpa using houtBd) ?_)
    · refine Entails.trans (sepConj_mono (pers_extract hprefPers) (Entails.refl _)) ?_
      dsimp only [Rtail]; rw [hsp1, str_prefix_focus_eq hstrLe]; sep_cancel
    intro rb3; dsimp only; intro hsp3 hx19_3 hx20_3 hx21_3 hx24_3 hx29_3 hw10_3 hsimd3
    have hout : formatPaddedOutput (fl &&& ~~~FLAG_ZERO_PAD) (BitVec.ofNat 32 w) (BitVec.ofNat 32 strLen)
        [] (strBs.take strLen) = formatStrSpec fl (BitVec.ofNat 32 w) (strBs.take strLen) := by
      unfold formatStrSpec; rw [htakeLen]
    rw [hout, hsp1]
    rw [List.length_nil, Nat.zero_add] at hw10_3
    refine reaches_pre ?_
      (hcont rb3 (hsp3.trans hsp1) (hx19_3.trans hx19_1) (hx20_3.trans hx20_1)
        (hx21_3.trans hx21_1) hx24_3 (hx29_3.trans hx29_1) hw10_3
        (simdCalleeSavedEq_trans hsimd1 hsimd3))
    dsimp only [Rtail]; rw [str_prefix_focus_eq hstrLe]; sep_cancel

/-- `%s` conversion arm (`+0828` → `+009c`): resolves `NULL` → `"(null)"` or non-null `argVal`
    with `ptsTo strPtr dqStr strBs`, calls `strnlen`, checks NUL when `p < 0`, and outputs
    `formatStrSpec fl w (strBs.take strLen)`. -/
theorem formatStr_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (callees : PrintfCoreCalleesBounded onExit pl ctx (padPart0Addr pl) (popArgAddr pl) (fmtFpAddr pl) f)
    {rb : MachineRegs} {rem strLen w cnt : Nat}
    {fl p flags : BitVec 32} {argVal strPtr : BitVec 64}
    {dqStr : Dfrac} {strBs : List (BitVec 8)} {acc : List (BitVec 8)}
    (hrem : max callees.sink.fwritexStk (max callees.sink.padStk callees.strnlenStk) ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hstrPtr : strPtr = if argVal == 0#64 then nullStrAddr pl else argVal)
    (hstrNonNull : 1 ≤ strPtr.toNat ∧ strPtr.toNat + strBs.length ≤ 2 ^ 64)
    (hstrSpec :
      let maxLen : BitVec 64 := if p.getLsbD 31 then 0x7fffffff#64 else BitVec.ofNat 64 p.toNat
      ((strBs.length = maxLen.toNat ∧ strLen = (bytesFindIdx strBs 0#8).getD strBs.length) ∨
       (strLen < strBs.length ∧ strBs[strLen]? = some 0#8 ∧
        (∀ i < strLen, strBs[i]? ≠ some 0#8) ∧ strLen ≤ maxLen.toNat ∧
        (((strPtr.toNat + strLen) / 8 + 1) * 8 ≤ strPtr.toNat + strBs.length ∨
         maxLen.toNat ≤ strBs.length))))
    (hnegNul : p.getLsbD 31 = true → ∃ hlt : strLen < strBs.length, strBs[strLen]'hlt = 0#8)
    (hstrLe : strLen ≤ strBs.length)
    (hstrLt : strLen < 2 ^ 31)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hwBound : w < 2 ^ 31)
    (hcntRoom : cnt + max w strLen ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk callees.sink.outBound (acc.length + max w strLen))
    (hcont : ∀ rb' : MachineRegs,
      let out := formatStrSpec fl (BitVec.ofNat 32 w) (strBs.take strLen)
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (max w strLen) →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
         ptsTo strPtr dqStr strBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x828#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗
       ptsTo strPtr dqStr strBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hremTail : max callees.sink.fwritexStk callees.sink.padStk ≤ rem := by omega
  have hremStrnlen : callees.strnlenStk ≤ rem := by omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x7ec
  sym_bind_regs rb0
  have hx28_0 : rb0.x28 = strPtr := by
    dsimp only [rb0]; rw [hstrPtr]; unfold nullStrAddr; rfl
  have hsp0 : rb0.sp = rb.sp := rfl
  let Rstr := ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 argVal) ∗ R
  sym_branch hbrNegP
  · have hpNeg : p.getLsbD 31 = true := by
      have h1 : rb.x27.getLsbD 31 = p.getLsbD 31 := by rw [← hw27]; bv_solve
      rw [h1] at hbrNegP; exact hbrNegP
    sym_steps to 0xb14
    have hven : pl.veneerAt printf_coreAtom.id 0xb14 = none :=
      veneer_none_at hPl 0xb14 (by decide)
    have hsn := callees.strnlen_ok strPtr 0x7fffffff#64 dqStr strBs strLen
      (by simpa only [hpNeg, ↓reduceIte] using hstrSpec)
    sym_call hsn
    refine Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 strLen) (by sep_cancel) (fun hret => ?_)
    sym_steps to 0xb20
    sym_bind_regs rb1
    rcases hnegNul hpNeg with ⟨hltNul, hnulEq⟩
    have hx28_1 : rb1.x28 = strPtr := hx28_0
    have hx0_1 : rb1.x0 = BitVec.ofNat 64 strLen := by dsimp only [rb1]; exact hret
    have hnulAddr : rb1.x28 + rb1.x0 = strPtr + BitVec.ofNat 64 strLen := by rw [hx28_1, hx0_1]
    have hsp1 : rb1.sp = rb.sp := rfl
    have hx12_1 : rb1.x12 = strPtr + BitVec.ofNat 64 strLen := by
      dsimp only [rb1]; rw [hret, hstrPtr]; unfold nullStrAddr; rfl
    have hx19_1 : rb1.x19 = rb.x19 := rfl
    have hx20_1 : rb1.x20 = rb.x20 := rfl
    have hx21_1 : rb1.x21 = rb.x21 := rfl
    have hw22_1 : rb1.x22.truncate 32 = 0#32 := hw22
    have hw23_1 : rb1.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) := hw23
    have hx24_1 : rb1.x24 = f := hx24
    have hw25_1 : rb1.x25.truncate 32 = fl := hw25
    have hw26_1 : rb1.x26.truncate 32 = BitVec.ofNat 32 w := hw26
    have hx27_1 : rb1.x27 = BitVec.ofNat 64 strLen := by dsimp only [rb1]; exact hret
    have hx29_1 : rb1.x29 = rb.x29 := rfl
    have hsimd1 : SimdCalleeSavedEq rb rb1 :=
      ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    clear_value rb1
    rw [str_byte_focus_eq hltNul, hnulEq, ← hnulAddr]
    sym_steps to 0xb24
    rw [hnulAddr]
    sym_branch hbrNul
    sym_bind_regs rb2
    refine reaches_pre ?_
      (formatStr_tail_ok (R := Rstr) (dqStr := dqStr) (acc := acc) (rb := rb) (rb1 := rb2) hctx hPl callees.sink
        hremTail hspAlign hstrLe hstrLt hwBound hcntRoom hnoErr houtBd hsp1 hx12_1 hx19_1 hx20_1 hx21_1
        hw22_1 hw23_1 hx24_1 hw25_1 hw26_1 hx27_1 hx28_1 hx29_1 hsimd1 ?_)
    · dsimp only [Rstr]; rw [str_byte_focus_eq hltNul, hnulEq]; sep_cancel
    intro rb3; dsimp only; intro hsp3 hx19_3 hx20_3 hx21_3 hx24_3 hx29_3 hw10_3 hsimd3
    refine reaches_pre ?_ (hcont rb3 hsp3 hx19_3 hx20_3 hx21_3 hx24_3 hx29_3 hw10_3 hsimd3)
    dsimp only [Rstr]; sep_perm
  · have hpPos : p.getLsbD 31 = false := by
      have h1 : rb.x27.getLsbD 31 = p.getLsbD 31 := by rw [← hw27]; bv_solve
      rw [h1] at hbrNegP; exact hbrNegP
    have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0xffffffff#64 := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 ((1 <<< 32) - 1)).toNat = (0xffffffff#64).toNat
      rw [Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    have hsxtw : (rb.x27 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 p.toNat := by
      rw [hmask]
      have h1 : rb.x27 &&& 0xffffffff#64 ||| 0#64 &&& ~~~0xffffffff#64 =
          BitVec.zeroExtend 64 (rb.x27.truncate 32) := by bv_solve
      rw [h1, hw27]; apply BitVec.eq_of_toNat_eq; simp
    sym_steps to 0x7f8
    have hven : pl.veneerAt printf_coreAtom.id 0x7f8 = none :=
      veneer_none_at hPl 0x7f8 (by decide)
    have hsn := callees.strnlen_ok strPtr (BitVec.ofNat 64 p.toNat) dqStr strBs strLen
      (by simpa only [hpPos, Bool.false_eq_true, ↓reduceIte] using hstrSpec)
    sym_call hsn
    refine Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 strLen) (by sep_cancel) (fun hret => ?_)
    sym_steps to 0x804
    sym_bind_regs rb1
    have hsimd1 : SimdCalleeSavedEq rb rb1 :=
      ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    refine reaches_pre ?_
      (formatStr_tail_ok (R := Rstr) (dqStr := dqStr) (acc := acc) (rb := rb) (rb1 := rb1) hctx hPl callees.sink
        hremTail hspAlign hstrLe hstrLt hwBound hcntRoom hnoErr houtBd rfl
        (by dsimp only [rb1]; rw [hret, hstrPtr]; unfold nullStrAddr; rfl)
        rfl rfl rfl hw22 hw23 hx24 hw25 hw26
        (by dsimp only [rb1]; exact hret) hx28_0 rfl hsimd1 ?_)
    · dsimp only [Rstr]; sep_cancel
    intro rb3; dsimp only; intro hsp3 hx19_3 hx20_3 hx21_3 hx24_3 hx29_3 hw10_3 hsimd3
    refine reaches_pre ?_ (hcont rb3 hsp3 hx19_3 hx20_3 hx21_3 hx24_3 hx29_3 hw10_3 hsimd3)
    dsimp only [Rstr]; sep_perm

/-! ## 4. Floating-Point Conversion Arm (`+0990` → `+009c`, delegating to `fmt_fp`) -/

/-- Floating-point conversion arm (`%e/%E/%f/%F/%g/%G/%a/%A`, `+0990` → `+009c`):
    loads `q0 = y` from `[sp + 0xb0]`, calls abstract `callees.fmtFp_ok`, checks non-negative
    return and `cnt + outBs.length ≤ 0x7fffffff`, and jumps to `+009c`. -/
theorem formatFloat_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (callees : PrintfCoreCalleesBounded onExit pl ctx (padPart0Addr pl) (popArgAddr pl) (fmtFpAddr pl) f)
    {rb : MachineRegs} {rem w cnt : Nat}
    {t : BitVec 8} {y : BitVec 128} {fl p flags : BitVec 32} {xp : Bool}
    {acc : List (BitVec 8)}
    (hrem : callees.fmtFpStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hpred : callees.fmtFpPred y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32))
    (hw4 : rb.x4.truncate 32 = t.zeroExtend 32)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (houtLen : (callees.fmtFpOut y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32)).length < 2 ^ 31)
    (hcntRoom : cnt + (callees.fmtFpOut y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32)).length ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk callees.sink.outBound
      (acc.length + (callees.fmtFpOut y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32)).length))
    (hcont : ∀ rb' : MachineRegs,
      let out := callees.fmtFpOut y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32)
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 out.length →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗
         ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes128 y) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x990#64)
      (ctx ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes128 y) ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x994
  sym_branch hbrBad
  · exfalso
    rw [hw12, hw27, tst_xp_neg_prec_false hxpPrec] at hbrBad; simp at hbrBad
  · sym_steps to 0x9ac
    have hven : pl.veneerAt printf_coreAtom.id 0x9ac = none :=
      veneer_none_at hPl 0x9ac (by decide)
    have hfp := callees.fmtFp_ok y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32) flags acc hpred houtBd
    unfold fmtFpAddr at hfp
    sym_call hfp
    refine Reaches.assert_pure
      (φ := BitVec.truncate 32 rb_ret.x0 =
        BitVec.ofNat 32 (callees.fmtFpOut y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32)).length)
      (by sep_cancel) (fun hret => ?_)
    sym_steps to 0x9b4
    sym_branch hbrNonNeg
    · sym_steps to 0x98
      sym_branch hbrOv
      · exfalso
        have hw10Tr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 rb_ret.x0)) =
            BitVec.ofNat 32 (callees.fmtFpOut y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32)).length := by
          rw [hret]; bv_solve
        rw [hw23, hw10Tr, subPState_lt_iff_nat (by omega) houtLen, decide_eq_false (by omega)] at hbrOv
        cases hbrOv
      · sym_bind_regs rb1
        have hw10_1 : rb1.x10.truncate 32 =
            BitVec.ofNat 32 (callees.fmtFpOut y (BitVec.ofNat 32 w) p fl (t.zeroExtend 32)).length := by
          dsimp only [rb1]; rw [zext64_trunc32_eq, hret]; bv_solve
        have hsimd1 : SimdCalleeSavedEq rb rb1 :=
          ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
        exact reaches_pre (by sep_cancel) (hcont rb1 rfl rfl rfl rfl hx24 rfl hw10_1 hsimd1)
    · exfalso
      have hlsb : rb_ret.x0.getLsbD 31 = false := by
        have h1 : rb_ret.x0.getLsbD 31 = (rb_ret.x0.truncate 32).getLsbD 31 := by bv_solve
        rw [h1, hret]
        have h2 := getLsbD31_ofNat32_lt houtLen
        simpa [BitVec.getLsbD_setWidth] using h2
      rw [hlsb] at hbrNonNeg; simp at hbrNonNeg

end VerifiedLibraries.MuslRust.PrintfEngine
