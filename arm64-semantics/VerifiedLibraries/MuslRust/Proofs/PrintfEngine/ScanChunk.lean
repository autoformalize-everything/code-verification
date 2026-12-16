/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParseDfa

/-!
# Outer Chunk Scanner & Shared Parser Helpers (`PrintfEngine.ScanChunk`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Composes `scanLit_loop_ok` and `scanPercentPairs_loop_ok` into
  `printfCore_scanChunk_pass1_ok` (`+00a0`, `f = 0`) and `printfCore_scanChunk_pass2_ok`
  (`+00a0`, `f ≠ 0`, calling `__fwritex`), plus shared `va_list` and bitvector helpers for
  `ParseWidth` and `ParsePrecSpec`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. `va_list` Split Helper, Spec Input Types, & Fast BitVec Lemmas -/

/-- Split `vaListPtsTo` into its 5 constituent field `ptsTo` chunks. -/
theorem vaListPtsTo_split_eq (ap : BitVec 64) (dq : Dfrac)
    (stackPtr grTop vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) :
    vaListPtsTo ap dq stackPtr grTop vrTop grOffs vrOffs =
      ptsTo ap dq (AsmCore.leBytes64 stackPtr) ∗
      ptsTo (ap + 8#64) dq (AsmCore.leBytes64 grTop) ∗
      ptsTo (ap + 16#64) dq (AsmCore.leBytes64 vrTop) ∗
      ptsTo (ap + 24#64) dq (AsmCore.leBytes32 grOffs) ∗
      ptsTo (ap + 28#64) dq (AsmCore.leBytes32 vrOffs) := by
  unfold vaListPtsTo
  have h1 : ptsTo ap dq (AsmCore.leBytes64 stackPtr ++ AsmCore.leBytes64 grTop) =
      ptsTo ap dq (AsmCore.leBytes64 stackPtr) ∗ ptsTo (ap + 8#64) dq (AsmCore.leBytes64 grTop) := by
    rw [ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
  have h2 : ptsTo (ap + 16#64) dq
        (AsmCore.leBytes64 vrTop ++ AsmCore.leBytes32 grOffs ++ AsmCore.leBytes32 vrOffs) =
      ptsTo (ap + 16#64) dq (AsmCore.leBytes64 vrTop) ∗
      ptsTo (ap + 24#64) dq (AsmCore.leBytes32 grOffs) ∗
      ptsTo (ap + 28#64) dq (AsmCore.leBytes32 vrOffs) := by
    rw [List.append_assoc, ptsTo_append (by simp [AsmCore.leBytes64, AsmCore.leBytes32]),
        ptsTo_append (by simp [AsmCore.leBytes32])]
    simp only [AsmCore.leBytes64, AsmCore.leBytes32, List.length_cons, List.length_nil]
    have ha : ap + 16#64 + 8#64 = ap + 24#64 := by bv_omega
    have hb : ap + 24#64 + 4#64 = ap + 28#64 := by bv_omega
    rw [ha, hb]
  rw [h1, h2]; ac_rfl

/-- Width source parsed at `+014c..+0280`. -/
inductive WidthSpec where
  | inline (w : Nat)
  | star   (rawBs : List (BitVec 8)) (dq : Dfrac)
  deriving DecidableEq

/-- Precision source parsed at `+0280..+03c8`. -/
inductive PrecSpec where
  | absent
  | inline (p : Nat)
  | star   (rawBs : List (BitVec 8)) (dq : Dfrac)
  deriving DecidableEq

/-- Pure post-`%` non-positional specifier step (`startsWithPosArg = false`). -/
structure SpecParseInput where
  width : WidthSpec
  prec  : PrecSpec

theorem zext64_trunc32_eq (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_solve

theorem flag_mask_const_eq :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 10377#64) &&& ~~~(BitVec.ofNat 64 65535 <<< 16) |||
       BitVec.ofNat 64 1 <<< 16) = FLAG_MASK := by unfold FLAG_MASK; bv_solve

theorem getint_w4_const_eq :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 52428#64) &&& ~~~(BitVec.ofNat 64 65535 <<< 16) |||
       BitVec.ofNat 64 3276 <<< 16) = 0x0ccccccc#32 := by bv_solve

theorem trunc32_7fffffff : BitVec.truncate 32 2147483647#64 = 0x7fffffff#32 := by bv_solve

theorem trunc32_neg80000000 : BitVec.truncate 32 18446744071562067967#64 = 0x7fffffff#32 := by bv_solve

theorem sub_7fffffff_ofNat (cnt : Nat) (h : cnt ≤ 0x7fffffff) :
    (0x7fffffff#32 : BitVec 32) - BitVec.ofNat 32 cnt = BitVec.ofNat 32 (0x7fffffff - cnt) := by
  have hadd : BitVec.ofNat 32 cnt + BitVec.ofNat 32 (0x7fffffff - cnt) = 0x7fffffff#32 := by
    rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h]
  bv_omega

theorem popArgVaStep_int_eq (stackPtr grTop vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) :
    popArgVaStep 10#32 stackPtr grTop vrTop grOffs vrOffs =
      let grNext := grOffs + 8#32
      let inReg := grOffs.getLsbD 31 && !decide (0 < grNext.toInt)
      let grOut := if grOffs.getLsbD 31 then grNext else grOffs
      let stkOut := if inReg then stackPtr else (stackPtr + 11#64) &&& 0xfffffffffffffff8#64
      let src := if inReg then grTop + grOffs.signExtend 64 else stackPtr
      (src, stkOut, grOut, vrOffs) := by
  unfold popArgVaStep
  have h1 : decide (9#32 ≤ (10#32 : BitVec 32)) = true := by
    rw [decide_eq_true_iff]; bv_omega
  have h2 : decide ((10#32 : BitVec 32) ≤ 24#32) = true := by
    rw [decide_eq_true_iff]; bv_omega
  have h3 : ((10#32 : BitVec 32) == 10#32) = true := by bv_solve
  simp only [h1, h2, h3, Bool.and_true, Bool.true_or, ↓reduceIte]

theorem va_mvn_lsr31_eq (v : BitVec 32) :
    (~~~v) >>> 31 = if 0 ≤ v.toInt then 1#32 else 0#32 := by bv_solve

theorem va_gr_gt0_iff (grOffs : BitVec 32) :
    BitVec.slt 0#32 (grOffs + 8#32) = decide (0 < (grOffs + 8#32).toInt) := by
  rw [BitVec.slt_eq_decide]; simp

theorem sxtw_nat_lt31 {x : BitVec 64} {n : Nat}
    (hx : x.truncate 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 31) :
    (x.truncate 32).signExtend 64 = BitVec.ofNat 64 n := by
  rw [hx]
  have hlsb : (BitVec.ofNat 32 n).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp only [show 31 < 32 by omega, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    simp [Nat.div_eq_of_lt hn]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by simpa [BitVec.msb_eq_getLsbD_last] using hlsb)]
  apply BitVec.eq_of_toNat_eq; simp; omega

private theorem trunc32_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem slt_sxtw_ofNat_false {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hle : b ≤ a) :
    BitVec.slt ((BitVec.ofNat 32 a).signExtend 64) (BitVec.ofNat 64 b) = false := by
  have htr := trunc32_ofNat64 a
  have hse : (BitVec.ofNat 32 a).signExtend 64 = BitVec.ofNat 64 a := by
    rw [← htr]; exact sxtw_nat_lt31 htr ha
  rw [hse, BitVec.slt_eq_decide, bv64_ofNat_toInt (by omega), bv64_ofNat_toInt (by omega)]
  exact decide_eq_false (by omega)

private theorem bv32_ofNat_eq_zero_iff {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.ofNat 32 n = 0#32 ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simpa using this
  · intro h; subst h; rfl

private theorem split_uninit_8_4' (base : BitVec 64) :
    ptsToUninit base 8 = ptsToUninit base 4 ∗ ptsToUninit (base + 4#64) 4 :=
  (ptsToUninit_merge_eq (base := base) (next := base + 4#64) (m := 4) (n := 4) (tot := 8) rfl rfl (by omega)).symm

private theorem reclaim_scratch_70_u32' (sp : BitVec 64) (v : BitVec 32) :
    ptsTo (sp + 0x70#64) .full (AsmCore.leBytes32 v) ∗
    ptsToUninit (sp + 0x70#64 + 4#64) 4 ∗
    ptsToUninit (sp + 0x88#64) 8 ∗
    ptsToUninit (sp + 0x94#64) 0x1c ⊢ |==> printfCoreScratch sp := by
  unfold printfCoreScratch
  have h1 := ptsTo_reclaim_len (a := sp + 0x70#64) (bs := AsmCore.leBytes32 v) (len := 4) (by simp)
  have h2 : ptsToUninit (sp + 0x70#64 + 4#64) 4 ⊢ |==> ptsToUninit (sp + 0x70#64 + 4#64) 4 := bupd_intro _
  have h12 : ptsTo (sp + 0x70#64) .full (AsmCore.leBytes32 v) ∗ ptsToUninit (sp + 0x70#64 + 4#64) 4 ⊢
      |==> ptsToUninit (sp + 0x70#64) 8 := by
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    rw [ptsToUninit_merge_eq (m := 4) (n := 4) (tot := 8) rfl rfl (by omega)]; exact Entails.refl _
  have h3 : ptsToUninit (sp + 0x88#64) 8 ∗ ptsToUninit (sp + 0x94#64) 0x1c ⊢
      |==> (ptsToUninit (sp + 0x88#64) 8 ∗ ptsToUninit (sp + 0x94#64) 0x1c) := bupd_intro _
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h12 h3)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))

/-! ## 2. Outer Chunk Scanner — Pass 1 (`+00a0`, `f = 0`) -/

private theorem scanChunk_tail_pass1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb : MachineRegs} {idx litLen pctPairs cnt : Nat}
    (hfmtBound : fmt.length < 2 ^ 31)
    (_hidxEnd : idx + litLen + 2 * pctPairs ≤ fmt.length)
    (hcntRoom : cnt + (litLen + pctPairs) ≤ 0x7fffffff)
    (hx24 : rb.x24 = 0#64)
    (hx28 : rb.x28 = fmtPtr + BitVec.ofNat 64 idx)
    (hx2 : rb.x2 = fmtPtr + BitVec.ofNat 64 (idx + litLen + pctPairs))
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs))
    (hw21 : rb.x21.truncate 32 = BitVec.ofNat 32 cnt)
    (hcontLoop : litLen + pctPairs > 0 → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs) →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (litLen + pctPairs) →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 cnt →
      rb'.x24 = 0#64 →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post)
    (hcontSpec : litLen + pctPairs = 0 → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 cnt →
      rb'.x22.truncate 32 = 0#32 →
      rb'.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) →
      rb'.x24 = 0#64 →
      rb'.x28 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0xe0#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x6c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  let l := litLen + pctPairs
  have hlBound : l < 2 ^ 31 := by omega
  have hsub22 : (fmtPtr + BitVec.ofNat 64 (idx + litLen + pctPairs)) - (fmtPtr + BitVec.ofNat 64 idx) =
      BitVec.ofNat 64 l := by
    have : idx + litLen + pctPairs = idx + l := by omega
    rw [this, BitVec.ofNat_add]; bv_solve
  have hsub23 := sub_7fffffff_ofNat cnt (by omega)
  have hnoOv := slt_sxtw_ofNat_false (a := 0x7fffffff - cnt) (b := l) (by omega) hlBound (by omega)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x7c
  rw [trunc32_neg80000000]
  sym_branch hbrOv
  · exfalso
    rw [hx2, hx28, hsub22, hw21, hsub23] at hbrOv
    rw [hnoOv] at hbrOv; cases hbrOv
  · sym_steps to 0x84
    sym_branch hbrZ
    · sym_steps to 0x90
      sym_branch hbrW22
      · have hl0 : l = 0 := by
          rw [hx2, hx28, hsub22, trunc32_ofNat64 l] at hbrW22
          exact (bv32_ofNat_eq_zero_iff hlBound).mp (beq_iff_eq.mp hbrW22)
        sym_bind_regs rb1
        have hidxEq : idx + litLen + 2 * pctPairs = idx := by omega
        have hx19' : rb1.x19 = fmtPtr + BitVec.ofNat 64 idx := by simpa [rb1, hidxEq] using hx19
        have hw22' : rb1.x22.truncate 32 = 0#32 := by
          simp only [rb1, hx2, hx28, hsub22, hl0]; rfl
        have hw23' : rb1.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) := by
          dsimp only [rb1]; rw [zext64_trunc32_eq, hw21]; exact hsub23
        exact reaches_pre (by sep_cancel)
          (hcontSpec hl0 rb1 rfl hx19' rfl hw21 hw22' hw23' hx24 hx28 rfl (simdCalleeSavedEq_refl rb))
      · have hlPos : l > 0 := by
          rw [hx2, hx28, hsub22] at hbrW22
          cases Nat.eq_zero_or_pos l with
          | inl hz => simp [hz] at hbrW22
          | inr hp => exact hp
        sym_steps to 0x98
        sym_branch hbrOv2
        · exfalso
          rw [hx2, hx28, hsub22, hw21, hsub23] at hbrOv2
          have h10 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 l))) = BitVec.ofNat 32 l := by
            rw [trunc32_ofNat64 l]; bv_solve
          rw [h10, subPState_lt_iff_nat (by omega) hlBound] at hbrOv2
          rw [decide_eq_false (by omega)] at hbrOv2; cases hbrOv2
        · sym_bind_regs rb1
          have hw10' : rb1.x10.truncate 32 = BitVec.ofNat 32 l := by
            dsimp only [rb1]; rw [zext64_trunc32_eq, hx2, hx28, hsub22, trunc32_ofNat64 l]; bv_solve
          exact reaches_pre (by sep_cancel)
            (hcontLoop hlPos rb1 rfl hx19 hw10' rfl hw21 hx24 rfl (simdCalleeSavedEq_refl rb))
    · exfalso; rw [hx24] at hbrZ; simp at hbrZ

/-- Outer chunk scan at `+00a0` for Pass 1 (`f = 0`). -/
theorem printfCore_scanChunk_pass1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hnoNul : 0#8 ∉ fmt)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {idx cnt addCnt : Nat}
    (hidx : idx ≤ fmt.length)
    (_hcntAdd : cnt + addCnt ≤ 0x7fffffff)
    (hcntRoom :
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      cnt + addCnt + (litLen + pctPairs) ≤ 0x7fffffff)
    (hx24 : rb.x24 = 0#64)
    (hx28 : rb.x28 = fmtPtr + BitVec.ofNat 64 idx)
    (hw21 : rb.x21.truncate 32 = BitVec.ofNat 32 cnt)
    (hw10 : rb.x10.truncate 32 = BitVec.ofNat 32 addCnt)
    (hcontEnd : idx = fmt.length → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) →
      rb'.x24 = 0#64 →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0xa68#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post)
    (hcontLoop :
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      idx < fmt.length → litLen + pctPairs > 0 → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs) →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (litLen + pctPairs) →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) →
      rb'.x24 = 0#64 →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post)
    (hcontSpec :
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      idx < fmt.length → litLen + pctPairs = 0 → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) →
      rb'.x22.truncate 32 = 0#32 →
      rb'.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - (cnt + addCnt)) →
      rb'.x24 = 0#64 →
      rb'.x28 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0xe0#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0xa0#64)
      (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi : idx < (fmt ++ [0#8]).length := by simp; omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  rw [fmt_byte_eq hi, ← hx28]
  sym_steps to 0xa8
  rw [hx28]
  sym_branch hbrNul
  · have hch0 : (fmt ++ [0#8])[idx]'hi = 0#8 := by
      have := congrArg (BitVec.truncate 8) (beq_iff_eq.mp hbrNul); simpa using this
    have heq : idx = fmt.length := by
      cases Nat.lt_or_eq_of_le hidx with
      | inl hlt =>
        exfalso; apply hnoNul
        rw [List.getElem_append_left hlt] at hch0
        rw [← hch0]; exact List.getElem_mem hlt
      | inr h => exact h
    sym_bind_regs rb1
    have hw21_1 : rb1.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) := by
      dsimp only [rb1]; rw [zext64_trunc32_eq, hw21, hw10]; apply BitVec.eq_of_toNat_eq; simp
    refine reaches_pre ?_ (hcontEnd heq rb1 rfl rfl hw21_1 hx24 rfl (simdCalleeSavedEq_refl rb))
    rw [fmt_byte_eq hi]; sep_cancel
  · have hlt : idx < fmt.length := by
      cases Nat.lt_or_eq_of_le hidx with
      | inl h => exact h
      | inr heq => exfalso; subst heq; simp at hbrNul
    sym_steps to 0xb0
    sym_bind_regs rb1
    have hw21_1 : rb1.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) := by
      dsimp only [rb1]; rw [zext64_trunc32_eq, hw21, hw10]; apply BitVec.eq_of_toNat_eq; simp
    let litLen := scanLitLen (fmt.drop idx)
    let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
    have hlitLe : idx + litLen ≤ fmt.length := by
      have := scanLitLen_le (fmt.drop idx); rw [List.length_drop] at this; omega
    have hpctLe : idx + litLen + 2 * pctPairs ≤ fmt.length := by
      have := countPercentPairs_double_le (fmt.drop (idx + litLen))
      rw [List.length_drop] at this; omega
    refine reaches_pre ?_
      (scanLit_loop_ok (R := R) (fmtPtr := fmtPtr) (dqFmt := dqFmt) hctx hnoNul hfmtBound litLen idx rb1 hidx rfl
        rfl (by simp [rb1]) ?_)
    · rw [fmt_byte_eq hi]; sep_cancel
    intro rb2; dsimp only; intro hsp2 hx2_2 hw5_2 hx20_2 hx21_2 hx24_2 hx28_2 hx29_2 hsimd2
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x58
    sym_bind_regs rb3
    refine reaches_pre ?_
      (scanPercentPairs_loop_ok (R := R) (dqFmt := dqFmt) hctx hfmtBound pctPairs (idx + litLen) (idx + litLen) rb3 hlitLe rfl
        (by simpa [rb3] using hx2_2) hx2_2 hw5_2 ?_)
    · sep_cancel
    intro rb4 hsp4 hx19_4 hx2_4 hx20_4 hx21_4 hx24_4 hx28_4 hx29_4 hsimd4
    have hspAll : rb4.sp = rb.sp := hsp4.trans hsp2
    have hx20All : rb4.x20 = rb.x20 := hx20_4.trans hx20_2
    have hx21All : rb4.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) := by
      rw [hx21_4, hx21_2]; exact hw21_1
    have hx24All : rb4.x24 = 0#64 := hx24_4.trans (hx24_2.trans hx24)
    have hx28All : rb4.x28 = fmtPtr + BitVec.ofNat 64 idx := hx28_4.trans hx28_2
    have hx29All : rb4.x29 = rb.x29 := hx29_4.trans hx29_2
    have hsimdAll : SimdCalleeSavedEq rb rb4 := simdCalleeSavedEq_trans hsimd2 hsimd4
    exact scanChunk_tail_pass1_ok hctx hfmtBound hpctLe hcntRoom hx24All hx28All hx2_4 hx19_4 hx21All
      (fun hpos rb5 hsp5 hx19_5 hw10_5 hx20_5 hw21_5 hx24_5 hx29_5 hsimd5 =>
        hcontLoop hlt hpos rb5 (hsp5.trans hspAll) hx19_5 hw10_5 (hx20_5.trans hx20All) hw21_5 hx24_5
          (hx29_5.trans hx29All) (simdCalleeSavedEq_trans hsimdAll hsimd5))
      (fun hz rb5 hsp5 hx19_5 hx20_5 hw21_5 hw22_5 hw23_5 hx24_5 hx28_5 hx29_5 hsimd5 =>
        hcontSpec hlt hz rb5 (hsp5.trans hspAll) hx19_5 (hx20_5.trans hx20All) hw21_5 hw22_5 hw23_5
          hx24_5 hx28_5 (hx29_5.trans hx29All) (simdCalleeSavedEq_trans hsimdAll hsimd5))

/-! ## 3. Outer Chunk Scanner — Pass 2 (`+00a0`, `f ≠ 0`) -/

/-- Post-`__fwritex` tail at `+0090` for Pass 2: branches on `w22 == 0` (`+00e0`) vs `l > 0` (`+009c`). -/
private theorem scanChunk_tail_pass2_post_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb rb1 : MachineRegs} {rem idx litLen pctPairs cnt : Nat}
    {flags : BitVec 32} {acc : List (BitVec 8)}
    (_hidxEnd : idx + litLen + 2 * pctPairs ≤ fmt.length)
    (hcntRoom : cnt + (litLen + pctPairs) ≤ 0x7fffffff)
    (hsp1 : rb1.sp = rb.sp)
    (hx19_1 : rb1.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs))
    (hx20_1 : rb1.x20 = rb.x20)
    (hw21_1 : rb1.x21.truncate 32 = BitVec.ofNat 32 cnt)
    (hw22_1 : rb1.x22.truncate 32 = BitVec.ofNat 32 (litLen + pctPairs))
    (hw10_1 : rb1.x10.truncate 32 = BitVec.ofNat 32 (litLen + pctPairs))
    (hw23_1 : rb1.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24_1 : rb1.x24 = f)
    (hx28_1 : rb1.x28 = fmtPtr + BitVec.ofNat 64 idx)
    (hx29_1 : rb1.x29 = rb.x29)
    (hsimd1 : SimdCalleeSavedEq rb rb1)
    (hcontLoop : litLen + pctPairs > 0 → ∀ rb' : MachineRegs,
      let chunkBs := ((fmt ++ [0#8]).drop idx).take (litLen + pctPairs)
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs) →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (litLen + pctPairs) →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 cnt →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ chunkBs) ∗
         StackBelow rb.sp rem ∗ R) post)
    (hcontSpec : litLen + pctPairs = 0 → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 cnt →
      rb'.x22.truncate 32 = 0#32 →
      rb'.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) →
      rb'.x24 = f →
      rb'.x28 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0xe0#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
         StackBelow rb.sp rem ∗ R) post) :
    let chunkBs := ((fmt ++ [0#8]).drop idx).take (litLen + pctPairs)
    Reaches onExit (printfCoreAddr pl + 0x90#64)
      (ctx ∗ regsOwn rb1 ∗ printfCoreScratch rb.sp ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ chunkBs) ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  let l := litLen + pctPairs
  have hlBound : l < 2 ^ 31 := by omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_branch hbrW22
  · have hl0 : l = 0 := by
      rw [hw22_1] at hbrW22
      exact (bv32_ofNat_eq_zero_iff hlBound).mp (beq_iff_eq.mp hbrW22)
    have hidxEq : idx + litLen + 2 * pctPairs = idx := by omega
    have hchunkNil : ((fmt ++ [0#8]).drop idx).take l = [] := by simp [hl0]
    rw [show ((fmt ++ [0#8]).drop idx).take (litLen + pctPairs) = [] from hchunkNil, List.append_nil]
    exact reaches_pre (by sep_cancel)
      (hcontSpec hl0 rb1 hsp1 (by simpa [hidxEq] using hx19_1) hx20_1 hw21_1
        (by rw [hw22_1, show litLen + pctPairs = 0 from hl0]) hw23_1 hx24_1 hx28_1 hx29_1 hsimd1)
  · have hlPos : l > 0 := by
      rw [hw22_1] at hbrW22
      cases Nat.eq_zero_or_pos l with
      | inl hz => rw [show litLen + pctPairs = 0 from hz] at hbrW22; simp at hbrW22
      | inr hp => exact hp
    sym_steps to 0x98
    sym_branch hbrOv2
    · exfalso
      rw [hw23_1, hw10_1, subPState_lt_iff_nat (by omega) hlBound, decide_eq_false (by omega)] at hbrOv2
      cases hbrOv2
    · sym_bind_regs rb2
      exact reaches_pre (by sep_cancel)
        (hcontLoop hlPos rb2 hsp1 hx19_1 hw10_1 hx20_1 hw21_1 hx24_1 hx29_1 hsimd1)

private theorem scanChunk_tail_pass2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem idx litLen pctPairs cnt : Nat}
    {flags : BitVec 32} {acc : List (BitVec 8)}
    (hfNe : f ≠ 0#64)
    (hrem : sink.fwritexStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (_hfmtBound : fmt.length < 2 ^ 31)
    (_hidxEnd : idx + litLen + 2 * pctPairs ≤ fmt.length)
    (hcntRoom : cnt + (litLen + pctPairs) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + (litLen + pctPairs)))
    (hx24 : rb.x24 = f)
    (hx28 : rb.x28 = fmtPtr + BitVec.ofNat 64 idx)
    (hx2 : rb.x2 = fmtPtr + BitVec.ofNat 64 (idx + litLen + pctPairs))
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs))
    (hw21 : rb.x21.truncate 32 = BitVec.ofNat 32 cnt)
    (hcontLoop : litLen + pctPairs > 0 → ∀ rb' : MachineRegs,
      let chunkBs := ((fmt ++ [0#8]).drop idx).take (litLen + pctPairs)
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs) →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (litLen + pctPairs) →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 cnt →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ chunkBs) ∗
         StackBelow rb.sp rem ∗ R) post)
    (hcontSpec : litLen + pctPairs = 0 → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 cnt →
      rb'.x22.truncate 32 = 0#32 →
      rb'.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) →
      rb'.x24 = f →
      rb'.x28 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0xe0#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x6c#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  let l := litLen + pctPairs
  have hlBound : l < 2 ^ 31 := by omega
  have hsliceLe : idx + l ≤ (fmt ++ [0#8]).length := by simp; omega
  have hchunkLen : (((fmt ++ [0#8]).drop idx).take l).length = l := by
    rw [List.length_take, List.length_drop]; simp; omega
  have hsub22 : (fmtPtr + BitVec.ofNat 64 (idx + litLen + pctPairs)) - (fmtPtr + BitVec.ofNat 64 idx) =
      BitVec.ofNat 64 l := by
    have : idx + litLen + pctPairs = idx + l := by omega
    rw [this, BitVec.ofNat_add]; bv_solve
  have hsub23 := sub_7fffffff_ofNat cnt (by omega)
  have hnoOv := slt_sxtw_ofNat_false (a := 0x7fffffff - cnt) (b := l) (by omega) hlBound (by omega)
  have hbit5 : flags.getLsbD 5 = false := by
    have : (flags &&& 0x20#32).getLsbD 5 = false := by rw [hnoErr]; rfl
    simpa [BitVec.getLsbD_and] using this
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps 4
  rw [trunc32_neg80000000]
  sym_branch hbrOv
  · exfalso
    rw [hx2, hx28, hsub22, hw21, hsub23] at hbrOv
    rw [hnoOv] at hbrOv; cases hbrOv
  · sym_steps to 0x84
    sym_branch hbrZ
    · exfalso; rw [hx24] at hbrZ; exact hfNe (beq_iff_eq.mp hbrZ)
    · sym_steps to 0x8c
      sym_branch hbrErr
      · unfold printfCoreScratch
        rw [split_uninit_8_4' (rb.sp + 0x70#64)]
        rw [fmt_slice_eq hsliceLe]
        sym_steps to 0xd4
        have hven : pl.veneerAt printf_coreAtom.id 0xd4 = none :=
          veneer_none_at hPl 0xd4 (by decide)
        have hsxtw : ((rb.x2 - rb.x28) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if (rb.x2 - rb.x28).getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
              ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
            BitVec.ofNat 64 (((fmt ++ [0#8]).drop idx).take l).length := by
          rw [hx2, hx28, hsub22, hchunkLen, sxtw_eq_signExtend]
          exact sxtw_nat_lt31 (trunc32_ofNat64 l) hlBound
        have hlen64 : (((fmt ++ [0#8]).drop idx).take l).length < 2 ^ 64 := by omega
        have hfw := sink.fwritex_ok (fmtPtr + BitVec.ofNat 64 idx) dqFmt
          (((fmt ++ [0#8]).drop idx).take l) flags acc (by rw [hchunkLen]; exact houtBd)
        sym_call hfw
        sym_steps to 0x90
        sym_bind_regs rb1
        have hw22_1 : rb1.x22.truncate 32 = BitVec.ofNat 32 l := by
          dsimp only [rb1]; rw [hx2, hx28, hsub22]; exact trunc32_ofNat64 l
        have hw10_1 : rb1.x10.truncate 32 = BitVec.ofNat 32 l := by
          dsimp only [rb1]; rw [zext64_trunc32_eq, hx2, hx28, hsub22]; exact trunc32_ofNat64 l
        have hw23_1 : rb1.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) := by
          dsimp only [rb1]; rw [zext64_trunc32_eq, hw21]; exact hsub23
        have hsimd1 : SimdCalleeSavedEq rb rb1 :=
          ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
        have hsp1 : rb1.sp = rb.sp := rfl
        have hx19_1 : rb1.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs) := hx19
        have hx20_1 : rb1.x20 = rb.x20 := rfl
        have hw21_1 : rb1.x21.truncate 32 = BitVec.ofNat 32 cnt := hw21
        have hx24_1 : rb1.x24 = f := hx24
        have hx28_1 : rb1.x28 = fmtPtr + BitVec.ofNat 64 idx := hx28
        have hx29_1 : rb1.x29 = rb.x29 := rfl
        clear_value rb1
        exact reaches_pre (by sep_perm)
          (reaches_bupd_sub
            (R := ctx ∗ regsOwn rb1 ∗ CodeAtomLoaded printf_coreAtom pl ∗
                  ptsTo (fmtPtr + BitVec.ofNat 64 idx) dqFmt (((fmt ++ [0#8]).drop idx).take l) ∗
                  PtsToFocusedRest fmtPtr dqFmt (fmt ++ [0#8]) idx l ∗
                  ptsTo f .full (AsmCore.leBytes32 flags) ∗
                  sink.rest (acc ++ ((fmt ++ [0#8]).drop idx).take l) ∗ StackBelow rb.sp rem ∗ R)
            (reclaim_scratch_70_u32' rb.sp (BitVec.truncate 32 (rb.x2 - rb.x28)))
            (reaches_pre (by rw [fmt_slice_eq hsliceLe]; sep_cancel)
              (scanChunk_tail_pass2_post_ok (R := R) (acc := acc) hctx sink _hidxEnd hcntRoom
                hsp1 hx19_1 hx20_1 hw21_1 hw22_1 hw10_1 hw23_1 hx24_1 hx28_1 hx29_1 hsimd1
                hcontLoop hcontSpec)))
      · exfalso
        have hze : (BitVec.zeroExtend 64 flags).getLsbD 5 = flags.getLsbD 5 := by bv_solve
        rw [hze, hbit5] at hbrErr; simp at hbrErr

/-- Outer chunk scan at `+00a0` for Pass 2 (`f ≠ 0`). -/
theorem printfCore_scanChunk_pass2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    (hnoNul : 0#8 ∉ fmt)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {rem idx cnt addCnt : Nat}
    {flags : BitVec 32} {acc : List (BitVec 8)}
    (hfNe : f ≠ 0#64)
    (hrem : sink.fwritexStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hidx : idx ≤ fmt.length)
    (_hcntAdd : cnt + addCnt ≤ 0x7fffffff)
    (hcntRoom :
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      cnt + addCnt + (litLen + pctPairs) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd :
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      outBoundOk sink.outBound (acc.length + (litLen + pctPairs)))
    (hx24 : rb.x24 = f)
    (hx28 : rb.x28 = fmtPtr + BitVec.ofNat 64 idx)
    (hw21 : rb.x21.truncate 32 = BitVec.ofNat 32 cnt)
    (hw10 : rb.x10.truncate 32 = BitVec.ofNat 32 addCnt)
    (hcontEnd : idx = fmt.length → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0xa68#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
         StackBelow rb.sp rem ∗ R) post)
    (hcontLoop :
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      let chunkBs := (fmt.drop idx).take litLen ++ List.replicate pctPairs 0x25#8
      idx < fmt.length → litLen + pctPairs > 0 → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + litLen + 2 * pctPairs) →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (litLen + pctPairs) →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ chunkBs) ∗
         StackBelow rb.sp rem ∗ R) post)
    (hcontSpec :
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      idx < fmt.length → litLen + pctPairs = 0 → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x20 = rb.x20 →
      rb'.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) →
      rb'.x22.truncate 32 = 0#32 →
      rb'.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - (cnt + addCnt)) →
      rb'.x24 = f →
      rb'.x28 = fmtPtr + BitVec.ofNat 64 idx →
      rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0xe0#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
         StackBelow rb.sp rem ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0xa0#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hi : idx < (fmt ++ [0#8]).length := by simp; omega
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  rw [fmt_byte_eq hi, ← hx28]
  sym_steps to 0xa8
  rw [hx28]
  sym_branch hbrNul
  · have hch0 : (fmt ++ [0#8])[idx]'hi = 0#8 := by
      have := congrArg (BitVec.truncate 8) (beq_iff_eq.mp hbrNul); simpa using this
    have heq : idx = fmt.length := by
      cases Nat.lt_or_eq_of_le hidx with
      | inl hlt =>
        exfalso; apply hnoNul
        rw [List.getElem_append_left hlt] at hch0
        rw [← hch0]; exact List.getElem_mem hlt
      | inr h => exact h
    sym_bind_regs rb1
    have hw21_1 : rb1.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) := by
      dsimp only [rb1]; rw [zext64_trunc32_eq, hw21, hw10]; apply BitVec.eq_of_toNat_eq; simp
    refine reaches_pre ?_ (hcontEnd heq rb1 rfl rfl hw21_1 hx24 rfl (simdCalleeSavedEq_refl rb))
    rw [fmt_byte_eq hi]; sep_cancel
  · have hlt : idx < fmt.length := by
      cases Nat.lt_or_eq_of_le hidx with
      | inl h => exact h
      | inr heq => exfalso; subst heq; simp at hbrNul
    sym_steps to 0xb0
    sym_bind_regs rb1
    have hw21_1 : rb1.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) := by
      dsimp only [rb1]; rw [zext64_trunc32_eq, hw21, hw10]; apply BitVec.eq_of_toNat_eq; simp
    let litLen := scanLitLen (fmt.drop idx)
    let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
    have hlitLe : idx + litLen ≤ fmt.length := by
      have := scanLitLen_le (fmt.drop idx); rw [List.length_drop] at this; omega
    have hpctLe : idx + litLen + 2 * pctPairs ≤ fmt.length := by
      have := countPercentPairs_double_le (fmt.drop (idx + litLen))
      rw [List.length_drop] at this; omega
    let Rextra := printfCoreScratch rb.sp ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
      sink.rest acc ∗ StackBelow rb.sp rem ∗ R
    refine reaches_pre ?_
      (scanLit_loop_ok (R := Rextra) (fmtPtr := fmtPtr) (dqFmt := dqFmt) hctx hnoNul hfmtBound litLen idx rb1 hidx rfl
        rfl (by simp [rb1]) ?_)
    · dsimp only [Rextra]; rw [fmt_byte_eq hi]; sep_cancel
    intro rb2; dsimp only; intro hsp2 hx2_2 hw5_2 hx20_2 hx21_2 hx24_2 hx28_2 hx29_2 hsimd2
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x58
    sym_bind_regs rb3
    refine reaches_pre ?_
      (scanPercentPairs_loop_ok (R := Rextra) (dqFmt := dqFmt) hctx hfmtBound pctPairs (idx + litLen) (idx + litLen) rb3 hlitLe rfl
        (by simpa [rb3] using hx2_2) hx2_2 hw5_2 ?_)
    · sep_cancel
    intro rb4 hsp4 hx19_4 hx2_4 hx20_4 hx21_4 hx24_4 hx28_4 hx29_4 hsimd4
    have hspAll : rb4.sp = rb.sp := hsp4.trans hsp2
    have hx20All : rb4.x20 = rb.x20 := hx20_4.trans hx20_2
    have hx21All : rb4.x21.truncate 32 = BitVec.ofNat 32 (cnt + addCnt) := by
      rw [hx21_4, hx21_2]; exact hw21_1
    have hx24All : rb4.x24 = f := hx24_4.trans (hx24_2.trans hx24)
    have hx28All : rb4.x28 = fmtPtr + BitVec.ofNat 64 idx := hx28_4.trans hx28_2
    have hx29All : rb4.x29 = rb.x29 := hx29_4.trans hx29_2
    have hsimdAll : SimdCalleeSavedEq rb rb4 := simdCalleeSavedEq_trans hsimd2 hsimd4
    have hchunkEq : ((fmt ++ [0#8]).drop idx).take (litLen + pctPairs) =
        (fmt.drop idx).take litLen ++ List.replicate pctPairs 0x25#8 := by
      have h1 : ((fmt ++ [0#8]).drop idx).take (litLen + pctPairs) =
          (fmt.drop idx).take (litLen + pctPairs) := by
        rw [List.drop_append_of_le_length hidx, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      rw [h1]
      have hdrop2 : (fmt.drop idx).drop litLen = fmt.drop (idx + litLen) := by rw [List.drop_drop]
      have h2 := take_lit_and_percentPairs (fmt.drop idx)
      dsimp only at h2; rw [hdrop2] at h2; exact h2
    refine reaches_pre ?_
      (scanChunk_tail_pass2_ok (R := R) (acc := acc) hctx hPl sink hfNe hrem
        (hspAll.symm ▸ hspAlign) hfmtBound hpctLe hcntRoom hnoErr houtBd hx24All hx28All hx2_4 hx19_4 hx21All
        (fun hpos rb5 => by
          dsimp only; intro hsp5 hx19_5 hw10_5 hx20_5 hw21_5 hx24_5 hx29_5 hsimd5
          rw [hchunkEq, hspAll]
          exact hcontLoop hlt hpos rb5 (hsp5.trans hspAll) hx19_5 hw10_5 (hx20_5.trans hx20All)
            hw21_5 hx24_5 (hx29_5.trans hx29All) (simdCalleeSavedEq_trans hsimdAll hsimd5))
        (fun hz rb5 hsp5 hx19_5 hx20_5 hw21_5 hw22_5 hw23_5 hx24_5 hx28_5 hx29_5 hsimd5 => by
          rw [hspAll]
          exact hcontSpec hlt hz rb5 (hsp5.trans hspAll) hx19_5 (hx20_5.trans hx20All) hw21_5
            hw22_5 hw23_5 hx24_5 hx28_5 (hx29_5.trans hx29All) (simdCalleeSavedEq_trans hsimdAll hsimd5)))
    dsimp only [Rextra]; rw [hspAll]; sep_perm

end VerifiedLibraries.MuslRust.PrintfEngine
