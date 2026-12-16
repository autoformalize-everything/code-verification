/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Plan
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Atoms
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParseWidth
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParsePrecContract

/-!
# End-to-End Pass-1 (`f = NULL`) Verification (`PrintfEngine.Pass1`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves musl `printf_core` Pass 1 (`f = 0#64`):
  1. `parseStateDfa_loop_fail_ok` (`+03cc` → `+0ac8`) when `parseStateDfa ps rem = none`.
  2. `printfCore_einval_ok` (`+0ac8` → `ret`): calls `___errno_location`, stores `EINVAL (22)`,
     reclaims the 224-byte frame, returns `-1`.
  3. `printfCore_pass1_ok` (`evalPass1Fmt fmt = some .ok` → returns `0`) and
     `printfCore_pass1_fail_ok` (`evalPass1Fmt fmt = some .failEinval` → `errno := 22`, returns `-1`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pure Helpers -/

private theorem startsWithPosArg_eq_pure (bs : List (BitVec 8)) :
    startsWithPosArg bs = startsWithPosArgPure bs := by
  cases bs with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b _ => unfold startsWithPosArg startsWithPosArgPure; rfl

private theorem getD_fmt_eq {fmt : List (BitVec 8)} {idx : Nat}
    (hidx : idx < (fmt ++ [0#8]).length) :
    (fmt ++ [0#8]).getD idx 0#8 = (fmt ++ [0#8])[idx]'hidx := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]

private theorem states_x5_offset_fail (x11 : BitVec 64) (ps : Nat) (hps : ps < 8)
    (hx11 : x11.truncate 32 = BitVec.ofNat 32 ps) :
    (((x11 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< 3 -
        BitVec.zeroExtend 64 (BitVec.truncate 8 x11)) <<< 2 +
        BitVec.zeroExtend 64 (BitVec.truncate 8 x11)) <<< 1 =
      BitVec.ofNat 64 (58 * ps) := by
  have h1 : x11 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) =
      (x11.truncate 32).zeroExtend 64 &&& 0xff#64 := by bv_solve
  have h2 : BitVec.zeroExtend 64 (BitVec.truncate 8 x11) =
      (x11.truncate 32).zeroExtend 64 &&& 0xff#64 := by bv_solve
  have h3 : (BitVec.ofNat 32 ps).zeroExtend 64 = BitVec.ofNat 64 ps := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, h2, hx11, h3]
  exact states_row_offset_eq ps hps

private theorem bv8_col_se64_fail {ch : BitVec 8} (hle : ch.zeroExtend 32 - 0x41#32 ≤ 0x39#32) :
    (ch.zeroExtend 32 - 0x41#32).signExtend 64 =
      BitVec.ofNat 64 (ch.zeroExtend 32 - 0x41#32).toNat := by
  have hall : ∀ k : Fin 256,
      let ch : BitVec 8 := BitVec.ofNat 8 k.val
      ch.zeroExtend 32 - 0x41#32 ≤ 0x39#32 →
      (ch.zeroExtend 32 - 0x41#32).signExtend 64 =
        BitVec.ofNat 64 (ch.zeroExtend 32 - 0x41#32).toNat := by
    decide +kernel
  have hch : BitVec.ofNat 8 ch.toNat = ch := by apply BitVec.eq_of_toNat_eq; simp
  simpa [hch] using hall ⟨ch.toNat, ch.isLt⟩ (by simpa [hch] using hle)

private theorem trunc32_zext64_or0_u8_fail (x : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x))) =
    BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## 2. DFA Failure Loop (`+03cc` → `+0ac8`) -/

/-- `states` DFA failure path (`+03cc` → `+0ac8`): whenever `parseStateDfa ps (fmt.drop idx) = none`,
    execution reaches the `EINVAL` handler at `+0ac8` preserving `sp`, `x29`, and SIMD callee-saved regs. -/
theorem parseStateDfa_loop_fail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31) :
    ∀ (rem : List (BitVec 8)) (idx ps : Nat) (rb : MachineRegs)
      (hidx : idx ≤ fmt.length),
      ps < 8 →
      fmt.drop idx = rem →
      parseStateDfa ps rem = none →
      rb.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32 →
      rb.x11.truncate 32 = BitVec.ofNat 32 ps →
      rb.x20 = statesTableAddr pl →
      (∀ rb' : MachineRegs,
        rb'.sp = rb.sp →
        rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0xac8#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) →
      Reaches onExit (printfCoreAddr pl + 0x3cc#64)
        (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro rem
  induction rem with
  | nil =>
    intro idx ps rb hidx _ hdrop _ _ hw0 _ _ hcont
    have heq : idx = fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hnul : (fmt ++ [0#8])[idx]'(by simp; omega) = 0#8 := by
      subst heq; simp
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x3d4
    sym_branch hbrHi
    · sym_bind_regs rb1
      exact reaches_pre (by sep_cancel) (hcont rb1 rfl rfl (simdCalleeSavedEq_refl rb))
    · exfalso
      rw [hw0, hnul] at hbrHi; revert hbrHi; decide
  | cons ch bs ih =>
    intro idx ps rb hidx hps hdrop hdfa hx19 hw0 hw11 hx20 hcont
    have hlt : idx < fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hch : (fmt ++ [0#8])[idx]'(by simp; omega) = ch := by
      rw [List.getElem_append_left hlt]
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).1.symm
    have hdrop' : fmt.drop (idx + 1) = bs := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).2.symm
    simp only [parseStateDfa] at hdfa
    split at hdfa
    · rename_i hcolLe
      have hcolLt : (ch.zeroExtend 32 - 0x41#32).toNat < 58 := by bv_omega
      have hcolNat : 0x41 + (ch.zeroExtend 32 - 0x41#32).toNat = ch.toNat := by bv_omega
      have hchOfNat : BitVec.ofNat 8 (0x41 + (ch.zeroExtend 32 - 0x41#32).toNat) = ch := by
        rw [hcolNat]; apply BitVec.eq_of_toNat_eq; simp
      have hstSlice := statesTable_byte_at pl ps (ch.zeroExtend 32 - 0x41#32).toNat hps hcolLt
      rw [hchOfNat] at hstSlice
      have hstPers : ctx ⊢ ptsTo (statesTableAddr pl + BitVec.ofNat 64 (58 * ps + (ch.zeroExtend 32 - 0x41#32).toNat))
          .discarded [muslStateTrans ps ch] :=
        Entails.trans hctx hstSlice
      generalize hstEq : muslStateTrans ps ch = stByte at hstPers hdfa
      have hpersBoth : ctx ⊢ ctx ∗ CodeAtomLoaded printf_coreAtom pl ∗
          ptsTo (statesTableAddr pl + BitVec.ofNat 64 (58 * ps + (ch.zeroExtend 32 - 0x41#32).toNat))
            .discarded [stByte] :=
        Entails.trans (pers_extract hcode)
          (Entails.trans (sepConj_mono (pers_extract hstPers) (Entails.refl _)) (by sep_perm))
      unfold printfCoreAddr
      refine reaches_pre (Entails.trans (sepConj_mono hpersBoth (Entails.refl _)) (by sep_perm)) ?_
      sym_steps to 0x3d4
      sym_branch hbrHi
      · exfalso
        have h65 : BitVec.truncate 32 65#64 = 0x41#32 := by decide
        have h57 : BitVec.truncate 32 57#64 = 0x39#32 := by decide
        rw [hw0, hch, h65, h57] at hbrHi
        have : ¬(0x39#32 < ch.zeroExtend 32 - 0x41#32) := by bv_omega
        simp [this] at hbrHi
      · sym_steps to 0x3f0
        sym_bind_regs rb0
        have hstepAddr : rb0.x5 + (BitVec.truncate 32 rb0.x0).signExtend 64 =
            statesTableAddr pl + BitVec.ofNat 64 (58 * ps + (ch.zeroExtend 32 - 0x41#32).toNat) := by
          have hx5 : rb0.x5 = statesTableAddr pl + BitVec.ofNat 64 (58 * ps) := by
            simp only [rb0, hx20, states_x5_offset_fail rb.x11 ps hps hw11]
          have h65 : BitVec.truncate 32 65#64 = 0x41#32 := by decide
          have hw0' : BitVec.truncate 32 rb0.x0 = ch.zeroExtend 32 - 0x41#32 := by
            dsimp only [rb0]; rw [zext64_trunc32_eq, hw0, hch, h65]
          rw [hx5, hw0', bv8_col_se64_fail hcolLe]; bv_omega
        have hsp0 : rb0.sp = rb.sp := rfl
        have hx19_0 : rb0.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by
          simp only [rb0, hx19]; bv_omega
        have hx20_0 : rb0.x20 = statesTableAddr pl := hx20
        have hx29_0 : rb0.x29 = rb.x29 := rfl
        have hsimd0 : SimdCalleeSavedEq rb rb0 := simdCalleeSavedEq_refl rb
        clear_value rb0
        rw [← hstepAddr]
        sym_steps to 0x3fc
        split at hdfa
        · rename_i hmid
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
          have hps' : stByte.toNat < 8 := by
            rw [← hstEq]; exact muslStateTrans_lt8_of_le8 ps ch hps (hstEq.symm ▸ hmid.1) (hstEq.symm ▸ hmid.2)
          sym_branch hbrDone
          · exfalso
            have h1 : BitVec.truncate 32 1#64 = 1#32 := by decide
            have h7 : BitVec.truncate 32 7#64 = 7#32 := by decide
            rw [h1, h7] at hbrDone
            have hnotGt : ¬(7#32 < stByte.zeroExtend 32 - 1#32) := by bv_omega
            simp [hnotGt] at hbrDone
          · have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
            rw [fmt_byte_eq hi1, ← hx19_0]
            sym_steps to 0x3cc
            sym_bind_regs rb1
            rw [hx19_0]
            have hw11_1 : rb1.x11.truncate 32 = BitVec.ofNat 32 stByte.toNat := by
              dsimp only [rb1]; exact trunc32_zext64_or0_u8_fail stByte
            refine reaches_pre ?_
              (ih (idx + 1) stByte.toNat rb1 (by omega) hps' hdrop' hdfa hx19_0 (by simp [rb1]) hw11_1 hx20_0 ?_)
            · rw [fmt_byte_eq hi1]; sep_cancel
            intro rb2 hsp2 hx29_2 hsimd2
            exact hcont rb2 (hsp2.trans hsp0) (hx29_2.trans hx29_0) (simdCalleeSavedEq_trans hsimd0 hsimd2)
        · split at hdfa
          · rename_i hnotMid hzero
            have hst0 : stByte = 0#8 := beq_iff_eq.mp hzero
            sym_branch hbrDone
            · sym_branch hbrZ
              · sym_bind_regs rb1
                exact reaches_pre (by sep_cancel) (hcont rb1 hsp0 hx29_0 hsimd0)
              · exfalso; rw [hst0] at hbrZ; revert hbrZ; decide
            · exfalso
              rw [hst0] at hbrDone; revert hbrDone; decide
          · cases hdfa
    · rename_i hcolGt
      unfold printfCoreAddr
      refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
      sym_steps to 0x3d4
      sym_branch hbrHi
      · sym_bind_regs rb1
        exact reaches_pre (by sep_cancel) (hcont rb1 rfl rfl (simdCalleeSavedEq_refl rb))
      · exfalso
        have h65 : BitVec.truncate 32 65#64 = 0x41#32 := by decide
        have h57 : BitVec.truncate 32 57#64 = 0x39#32 := by decide
        rw [hw0, hch, h65, h57] at hbrHi
        have hgt : 0x39#32 < ch.zeroExtend 32 - 0x41#32 := by bv_omega
        simp [hgt] at hbrHi

/-! ## 3. Pass-1 Exits (`+04c4`, `+0a68`, `+0ac8`) -/

/-- Pass-1 success exit at `+04c4`: sets `w21 = 0`, reclaims `printfCoreFrame`, runs epilogue returning `0`. -/
private theorem printfCore_pass1_ret0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb0 rb : MachineRegs} {rem : Nat} {ap nlType nlArg : BitVec 64}
    (hsp : rb.sp = rb0.sp - 0xe0#64)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSavedEq rb0 rb) :
    Reaches onExit (printfCoreAddr pl + 0x4c4#64)
      (ctx ∗ regsOwn rb ∗ printfCoreSavedRegs rb.sp rb0 ∗
       printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗ StackBelow rb.sp rem ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = 0#32⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 0xe0) ∗ R) := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0xad8
  sym_bind_regs rb1
  refine reaches_pre (by sep_perm)
    (reaches_bupd_sub
      (R := ctx ∗ regsOwn rb1 ∗ CodeAtomLoaded printf_coreAtom pl ∗
            printfCoreSavedRegs rb.sp rb0 ∗ StackBelow rb.sp rem ∗ R)
      (printfCoreFrame_reclaim rb.sp ap nlType nlArg 0#32)
      (reaches_pre (by sep_cancel)
        (printfCore_epilogue_ok (R := R) (rb := rb1) hctx hsp hspAlign hspBound
          (by dsimp only [rb1]; decide) hsimd)))

/-- Pass-1 NUL exit at `+0a68` (`f = 0`, `nl_arg_used = 0`): branches to `+04c4` returning `0`. -/
private theorem printfCore_pass1_end_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb0 rb : MachineRegs} {rem : Nat} {ap nlType nlArg : BitVec 64}
    (hsp : rb.sp = rb0.sp - 0xe0#64)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hx24 : rb.x24 = 0#64)
    (hsimd : SimdCalleeSavedEq rb0 rb) :
    Reaches onExit (printfCoreAddr pl + 0xa68#64)
      (ctx ∗ regsOwn rb ∗ printfCoreSavedRegs rb.sp rb0 ∗
       printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗ StackBelow rb.sp rem ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = 0#32⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 0xe0) ∗ R) := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_branch hbrNz
  · exfalso; rw [hx24] at hbrNz; simp at hbrNz
  · unfold printfCoreFrame
    sym_steps to 0xa70
    sym_branch hbrZ
    sym_bind_regs rb1
    exact reaches_pre (by unfold printfCoreFrame; sep_cancel)
      (printfCore_pass1_ret0_ok (R := R) (rb := rb1) hctx hsp hspAlign hspBound hsimd)

/-- `EINVAL` error handler at `+0ac8`: calls `___errno_location`, writes `22#32` (`EINVAL`) to
    `*errnoPtr`, sets `w21 = -1`, reclaims `printfCoreFrame`, and runs epilogue returning `-1`. -/
theorem printfCore_einval_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    {errnoPtr : BitVec 64} {oldErrno : BitVec 32} {errnoStk : Nat}
    (herrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (errnoLocCallSpec errnoPtr errnoStk))
    {rb0 rb : MachineRegs} {rem : Nat} {ap nlType nlArg : BitVec 64}
    (hrem : errnoStk ≤ rem)
    (hsp : rb.sp = rb0.sp - 0xe0#64)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSavedEq rb0 rb) :
    Reaches onExit (printfCoreAddr pl + 0xac8#64)
      (ctx ∗ regsOwn rb ∗ printfCoreSavedRegs rb.sp rb0 ∗
       printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
       ptsTo errnoPtr .full (AsmCore.leBytes32 oldErrno) ∗ StackBelow rb.sp rem ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = 0xffffffff#32⌝ ∗
        regsOwn rb' ∗ ptsTo errnoPtr .full (AsmCore.leBytes32 ERRNO_EINVAL) ∗
        StackBelow rb0.sp (rem + 0xe0) ∗ R) := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hven : pl.veneerAt printf_coreAtom.id 0xac8 = none :=
    veneer_none_at hPl 0xac8 (by decide)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_call herrno
  refine Reaches.assert_pure (φ := rb_ret.x0 = errnoPtr) (by sep_cancel) (fun hret => ?_)
  rw [← hret]
  sym_steps to 0xad8
  rw [hret]
  sym_bind_regs rb1
  have hsimd1 : SimdCalleeSavedEq rb0 rb1 :=
    simdCalleeSavedEq_trans hsimd
      ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
  have h22 : BitVec.truncate 32 22#64 = ERRNO_EINVAL := by decide
  rw [h22]
  refine reaches_pre (by sep_perm)
    (reaches_bupd_sub
      (R := ctx ∗ regsOwn rb1 ∗ CodeAtomLoaded printf_coreAtom pl ∗
            printfCoreSavedRegs rb.sp rb0 ∗
            ptsTo errnoPtr .full (AsmCore.leBytes32 ERRNO_EINVAL) ∗ StackBelow rb.sp rem ∗ R)
      (printfCoreFrame_reclaim rb.sp ap nlType nlArg 0#32)
      (Reaches.conseq (by sep_cancel)
        (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
        (printfCore_epilogue_ok
          (R := ptsTo errnoPtr .full (AsmCore.leBytes32 ERRNO_EINVAL) ∗ R)
          (rb := rb1) (retVal := 0xffffffff#32)
          hctx hsp hspAlign hspBound (by dsimp only [rb1]; decide) hsimd1)))

/-! ## 4. Pass-1 Conversion Specifier Check (`+00e0` → `ret 0` or `+0ac8`) -/

private theorem pass1_spec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31)
    {rb : MachineRegs} {idx : Nat} {out : Pass1Outcome}
    (hidx : idx < fmt.length)
    (heval :
      (if startsWithPosArgPure (fmt.drop (idx + 1)) then none
       else
         let resF := parseFlags 0#32 (fmt.drop (idx + 1))
         let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
         let optIdxP : Option Nat :=
           if (fmt ++ [0#8]).getD idxW 0#8 == 0x2a#8 then
             if idxW < fmt.length && !startsWithPosArgPure (fmt.drop (idxW + 1)) then
               some (idxW + 1)
             else none
           else
             let resW := parseIntDigits 0#32 (fmt.drop idxW)
             if resW.1.toNat < 2 ^ 31 then
               some (idxW + ((fmt.drop idxW).length - resW.2.length))
             else none
         match optIdxP with
         | none => none
         | some idxP =>
           let optIdxD : Option Nat :=
             if (fmt ++ [0#8]).getD idxP 0#8 == 0x2e#8 then
               if (fmt ++ [0#8]).getD (idxP + 1) 0#8 == 0x2a#8 then
                 if idxP + 1 < fmt.length && !startsWithPosArgPure (fmt.drop (idxP + 2)) then
                   some (idxP + 2)
                 else none
               else if idxP < fmt.length then
                 let resP := parseIntDigits 0#32 (fmt.drop (idxP + 1))
                 some (idxP + 1 + ((fmt.drop (idxP + 1)).length - resP.2.length))
               else none
             else some idxP
           match optIdxD with
           | none => none
           | some idxD =>
             match parseStateDfa 0 (fmt.drop idxD) with
             | none => some .failEinval
             | some (_, st, _, _) => if st != 27#32 then some .ok else none) = some out)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hx20 : rb.x20 = statesTableAddr pl)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hx24 : rb.x24 = 0#64)
    (hcontOk : out = .ok → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp → rb'.x29 = rb.x29 → SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x4c4#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post)
    (hcontFail : out = .failEinval → ∀ rb' : MachineRegs,
      rb'.sp = rb.sp → rb'.x29 = rb.x29 → SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0xac8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0xe0#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hnoPosF : startsWithPosArg (fmt.drop (idx + 1)) = false := by
    rw [startsWithPosArg_eq_pure]
    cases h : startsWithPosArgPure (fmt.drop (idx + 1))
    · rfl
    · simp [h] at heval
  have heval1 := heval
  rw [← startsWithPosArg_eq_pure, hnoPosF] at heval1
  simp only [Bool.false_eq_true, ↓reduceIte] at heval1
  let R90 := ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗ R
  refine reaches_pre (by dsimp only [R90]; sep_perm)
    (parseFlags_entry_ok (R := R90) (dqFmt := dqFmt) hctx hfmtBound hidx hnoPosF hx19 ?_)
  intro rb1; dsimp only; intro hsp1 hx19_1 hw0_1 hw2_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hw25_1 hx28_1 hx29_1 hsimd1
  let resF := parseFlags 0#32 (fmt.drop (idx + 1))
  let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
  have hidxWLe : idxW ≤ fmt.length := by
    have hle := parseFlags_length_le 0#32 (fmt.drop (idx + 1))
    dsimp only [idxW, resF]; rw [List.length_drop] at hle ⊢; omega
  have hafterW : ∀ (idxP : Nat) (rb2 : MachineRegs) (hidxPLe : idxP ≤ fmt.length),
      (let optIdxD : Option Nat :=
         if (fmt ++ [0#8]).getD idxP 0#8 == 0x2e#8 then
           if (fmt ++ [0#8]).getD (idxP + 1) 0#8 == 0x2a#8 then
             if idxP + 1 < fmt.length && !startsWithPosArgPure (fmt.drop (idxP + 2)) then
               some (idxP + 2)
             else none
           else if idxP < fmt.length then
             let resP := parseIntDigits 0#32 (fmt.drop (idxP + 1))
             some (idxP + 1 + ((fmt.drop (idxP + 1)).length - resP.2.length))
           else none
         else some idxP
       match optIdxD with
       | none => none
       | some idxD =>
         match parseStateDfa 0 (fmt.drop idxD) with
         | none => some .failEinval
         | some (_, st, _, _) => if st != 27#32 then some .ok else none) = some out →
      rb2.sp = rb.sp →
      rb2.x19 = fmtPtr + BitVec.ofNat 64 idxP →
      rb2.x0.truncate 32 = ((fmt ++ [0#8])[idxP]'(by simp; omega)).zeroExtend 32 →
      rb2.x2.truncate 32 = 0xffffffff#32 →
      rb2.x20 = statesTableAddr pl →
      rb2.x22.truncate 32 = 0#32 →
      rb2.x24 = 0#64 →
      rb2.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb2 →
      Reaches onExit (printfCoreAddr pl + 0x280#64)
        (ctx ∗ regsOwn rb2 ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
    intro idxP rb2 hidxPLe hevalP hsp2 hx19_2 hw0_2 hw2_2 hx20_2 hw22_2 hx24_2 hx29_2 hsimd2
    have hafterP : ∀ (idxD : Nat) (rb3 : MachineRegs) (hidxDLe : idxD ≤ fmt.length),
        (match parseStateDfa 0 (fmt.drop idxD) with
         | none => some .failEinval
         | some (_, st, _, _) => if st != 27#32 then some .ok else none) = some out →
        rb3.sp = rb.sp →
        rb3.x19 = fmtPtr + BitVec.ofNat 64 idxD →
        rb3.x0.truncate 32 = ((fmt ++ [0#8])[idxD]'(by simp; omega)).zeroExtend 32 →
        rb3.x2.truncate 32 = 0xffffffff#32 →
        rb3.x20 = statesTableAddr pl →
        rb3.x24 = 0#64 →
        rb3.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb3 →
        Reaches onExit (printfCoreAddr pl + 0x3c8#64)
          (ctx ∗ regsOwn rb3 ∗ ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
           ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
      intro idxD rb3 hidxDLe hevalD hsp3 hx19_3 hw0_3 hw2_3 hx20_3 hx24_3 hx29_3 hsimd3
      cases hdfa : parseStateDfa 0 (fmt.drop idxD) with
      | none =>
        rw [hdfa] at hevalD
        have houtFail : out = .failEinval := (Option.some.inj hevalD).symm
        unfold printfCoreAddr
        refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
        sym_steps to 0x3cc
        sym_bind_regs rb4
        refine reaches_pre (by dsimp only [R90]; sep_cancel)
          (parseStateDfa_loop_fail_ok (R := R90) (dqFmt := dqFmt) hctx hfmtBound (fmt.drop idxD) idxD 0 rb4
            hidxDLe (by omega) rfl hdfa hx19_3 hw0_3 (by simp [rb4]) hx20_3 ?_)
        intro rb5 hsp5 hx29_5 hsimd5
        exact reaches_pre (by dsimp only [R90]; sep_perm)
          (hcontFail houtFail rb5 (hsp5.trans hsp3) (hx29_5.trans hx29_3) (simdCalleeSavedEq_trans hsimd3 hsimd5))
      | some res =>
        rcases res with ⟨psOut, st, convChar, restD⟩
        rw [hdfa] at hevalD
        have hstNe : (st != 27#32) = true := by
          cases h : (st != 27#32)
          · simp [h] at hevalD
          · rfl
        have houtOk : out = .ok := by simp [hstNe] at hevalD; exact hevalD.symm
        refine reaches_pre (by dsimp only [R90]; sep_perm)
          (parseDfa_entry_ok (R := R90) (dqFmt := dqFmt) hctx hfmtBound hidxDLe hdfa hx19_3 hw0_3 hx20_3 ?_)
        intro rb4; dsimp only; intro hsp4 _ _ hw1_4 hw2_4 _ _ _ _ _ hx24_4 _ _ _ _ hx29_4 hsimd4
        unfold printfCoreAddr
        refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
        sym_steps to 0x414
        sym_branch hbrEq27
        · exfalso
          have h27 : BitVec.truncate 32 27#64 = 27#32 := by decide
          rw [hw1_4, h27] at hbrEq27
          have : st = 27#32 := by
            have := of_decide_eq_true (by simpa [subPState] using hbrEq27)
            bv_solve
          simp [this] at hstNe
        · sym_branch hbrPos
          · sym_branch hbrF0
            · sym_bind_regs rb5
              exact reaches_pre (by dsimp only [R90]; sep_cancel)
                (hcontOk houtOk rb5 (by dsimp only [rb5]; exact hsp4.trans hsp3)
                  (by dsimp only [rb5]; exact hx29_4.trans hx29_3)
                  (by dsimp only [rb5]; exact simdCalleeSavedEq_trans hsimd3 hsimd4))
            · exfalso; rw [hx24_4, hx24_3] at hbrF0; simp at hbrF0
          · exfalso
            have hmsb : rb4.x2.getLsbD 31 = true := by
              have : rb4.x2.truncate 32 = 0xffffffff#32 := hw2_4.trans hw2_3
              have h1 : rb4.x2.getLsbD 31 = (rb4.x2.truncate 32).getLsbD 31 := by bv_solve
              rw [h1, this]; rfl
            rw [hmsb] at hbrPos; simp at hbrPos
    -- Branch on precision at `idxP`
    have hiP : idxP < (fmt ++ [0#8]).length := by simp; omega
    by_cases hdot : (fmt ++ [0#8])[idxP]'hiP = 0x2e#8
    · have hgetP : ((fmt ++ [0#8]).getD idxP 0#8 == 0x2e#8) = true := by rw [getD_fmt_eq hiP, hdot]; rfl
      simp only [hgetP, ↓reduceIte] at hevalP
      have hidxPLt : idxP < fmt.length := by
        cases Nat.lt_or_eq_of_le hidxPLe with
        | inl h => exact h
        | inr heq => exfalso; subst heq; simp at hdot
      have hiP1 : idxP + 1 < (fmt ++ [0#8]).length := by simp; omega
      by_cases hstarP : (fmt ++ [0#8])[idxP + 1]'hiP1 = 0x2a#8
      · have hgetP1 : ((fmt ++ [0#8]).getD (idxP + 1) 0#8 == 0x2a#8) = true := by
          rw [getD_fmt_eq hiP1, hstarP]; rfl
        simp only [hgetP1, ↓reduceIte] at hevalP
        have hcondP : idxP + 1 < fmt.length ∧ startsWithPosArgPure (fmt.drop (idxP + 2)) = false := by
          by_cases hc : (decide (idxP + 1 < fmt.length) && !startsWithPosArgPure (fmt.drop (idxP + 2))) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc; exact hc
          · exfalso
            have hcf : (decide (idxP + 1 < fmt.length) && !startsWithPosArgPure (fmt.drop (idxP + 2))) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hevalP
            cases hevalP
        have hevalP' :
            (match parseStateDfa 0 (fmt.drop (idxP + 2)) with
             | none => some .failEinval
             | some (_, st, _, _) => if st != 27#32 then some .ok else none) = some out := by
          simpa [hcondP.1, hcondP.2] using hevalP
        refine reaches_pre (by rw [hsp2]; sep_perm)
          (parsePrec_star_pass1_ok (R := R) (dqFmt := dqFmt) hctx hcondP.1 hstarP
            (by rw [startsWithPosArg_eq_pure]; exact hcondP.2) (hsp2.symm ▸ hspAlign) hx19_2
            (by rw [hw0_2, hdot]) hw22_2 hx24_2 ?_)
        intro rb3 hsp3 hx19_3 hw0_3 hw2_3 _ hx20_3 _ _ _ hx24_3 _ _ _ _ hx29_3 hsimd3
        exact reaches_pre (by rw [hsp2]; sep_perm)
          (hafterP (idxP + 2) rb3 (by omega) hevalP' (hsp3.trans hsp2) hx19_3 hw0_3 (hw2_3.trans hw2_2)
            (hx20_3.trans hx20_2) hx24_3 (hx29_3.trans hx29_2) (simdCalleeSavedEq_trans hsimd2 hsimd3))
      · have hgetP1 : ((fmt ++ [0#8]).getD (idxP + 1) 0#8 == 0x2a#8) = false := by
          rw [getD_fmt_eq hiP1]; exact beq_false_of_ne hstarP
        simp only [hgetP1, Bool.false_eq_true, ↓reduceIte, hidxPLt] at hevalP
        refine reaches_pre (by dsimp only [R90]; sep_perm)
          (parsePrec_inline_ok (R := R90) (dqFmt := dqFmt) hctx hfmtBound hidxPLt hstarP hx19_2
            (by rw [hw0_2, hdot]) hw22_2 ?_)
        intro rb3; dsimp only; intro hsp3 hx19_3 hw0_3 hw2_3 _ hx20_3 _ _ _ hx24_3 _ _ _ _ hx29_3 hsimd3
        let resP := parseIntDigits 0#32 (fmt.drop (idxP + 1))
        have hidxDLe : idxP + 1 + ((fmt.drop (idxP + 1)).length - resP.2.length) ≤ fmt.length := by
          have hle := parseIntDigits_length_le 0#32 (fmt.drop (idxP + 1))
          dsimp only [resP]; rw [List.length_drop] at hle ⊢; omega
        exact reaches_pre (by dsimp only [R90]; sep_perm)
          (hafterP (idxP + 1 + ((fmt.drop (idxP + 1)).length - resP.2.length)) rb3 hidxDLe hevalP
            (hsp3.trans hsp2) hx19_3 hw0_3 (hw2_3.trans hw2_2) (hx20_3.trans hx20_2)
            (hx24_3.trans hx24_2) (hx29_3.trans hx29_2) (simdCalleeSavedEq_trans hsimd2 hsimd3))
    · have hgetP : ((fmt ++ [0#8]).getD idxP 0#8 == 0x2e#8) = false := by
        rw [getD_fmt_eq hiP]; exact beq_false_of_ne hdot
      simp only [hgetP, Bool.false_eq_true, ↓reduceIte] at hevalP
      refine reaches_pre (by dsimp only [R90]; sep_perm)
        (parsePrec_absent_ok (R := R90) (fmtPtr := fmtPtr) (dqFmt := dqFmt) hctx hidxPLe hdot hw0_2 hw22_2 ?_)
      intro rb3 hsp3 hx19_3 hw0_3 hw2_3 _ hx20_3 _ _ _ hx24_3 _ _ _ _ hx29_3 hsimd3
      exact reaches_pre (by dsimp only [R90]; sep_perm)
        (hafterP idxP rb3 hidxPLe hevalP (hsp3.trans hsp2) (hx19_3.trans hx19_2) hw0_3 (hw2_3.trans hw2_2)
          (hx20_3.trans hx20_2) (hx24_3.trans hx24_2) (hx29_3.trans hx29_2) (simdCalleeSavedEq_trans hsimd2 hsimd3))
  -- Branch on width at `idxW`
  have hiW : idxW < (fmt ++ [0#8]).length := by simp; omega
  by_cases hstarW : (fmt ++ [0#8])[idxW]'hiW = 0x2a#8
  · have hgetW : ((fmt ++ [0#8]).getD idxW 0#8 == 0x2a#8) = true := by rw [getD_fmt_eq hiW, hstarW]; rfl
    dsimp only [idxW, resF] at hgetW
    simp only [hgetW, ↓reduceIte] at heval1
    have hcondW : idxW < fmt.length ∧ startsWithPosArgPure (fmt.drop (idxW + 1)) = false := by
      by_cases hc : (decide (idxW < fmt.length) && !startsWithPosArgPure (fmt.drop (idxW + 1))) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc; exact hc
      · exfalso
        have hcf : (decide (idxW < fmt.length) && !startsWithPosArgPure (fmt.drop (idxW + 1))) = false :=
          Bool.eq_false_iff.mpr hc
        dsimp only [idxW, resF] at hcf
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at heval1
        cases heval1
    have hevalW' :
        (let idxP := idxW + 1
         let optIdxD : Option Nat :=
           if (fmt ++ [0#8]).getD idxP 0#8 == 0x2e#8 then
             if (fmt ++ [0#8]).getD (idxP + 1) 0#8 == 0x2a#8 then
               if idxP + 1 < fmt.length && !startsWithPosArgPure (fmt.drop (idxP + 2)) then
                 some (idxP + 2)
               else none
             else if idxP < fmt.length then
               let resP := parseIntDigits 0#32 (fmt.drop (idxP + 1))
               some (idxP + 1 + ((fmt.drop (idxP + 1)).length - resP.2.length))
             else none
           else some idxP
         match optIdxD with
         | none => none
         | some idxD =>
           match parseStateDfa 0 (fmt.drop idxD) with
           | none => some .failEinval
           | some (_, st, _, _) => if st != 27#32 then some .ok else none) = some out := by
      have hct : (decide (idxW < fmt.length) && !startsWithPosArgPure (fmt.drop (idxW + 1))) = true := by
        simp only [hcondW.1, hcondW.2, decide_true, Bool.not_false, Bool.and_self]
      dsimp only [idxW, resF] at hct
      simp only [hct, ↓reduceIte] at heval1
      exact heval1
    refine reaches_pre (by dsimp only [R90]; rw [hsp1]; sep_perm)
      (parseWidth_star_pass1_ok (R := R) (dqFmt := dqFmt) hctx hfmtBound hcondW.1 hstarW
        (by rw [startsWithPosArg_eq_pure]; exact hcondW.2) (hsp1.symm ▸ hspAlign) hx19_1
        (by rw [hw0_1, hstarW]) (by rw [hx22_1]; exact hw22) (hx24_1.trans hx24) ?_)
    intro rb2 hsp2 hx19_2 hw0_2 hw2_2 hx20_2 _ hx22_2 _ hx24_2 _ _ _ hx29_2 hsimd2
    exact reaches_pre (by rw [hsp1]; sep_perm)
      (hafterW (idxW + 1) rb2 (by omega) hevalW' (hsp2.trans hsp1) hx19_2 hw0_2 (hw2_2.trans hw2_1)
        (hx20_2.trans (hx20_1.trans hx20)) (by rw [hx22_2, hx22_1]; exact hw22) hx24_2
        (hx29_2.trans hx29_1) (simdCalleeSavedEq_trans hsimd1 hsimd2))
  · have hgetW : ((fmt ++ [0#8]).getD idxW 0#8 == 0x2a#8) = false := by
      rw [getD_fmt_eq hiW]; exact beq_false_of_ne hstarW
    dsimp only [idxW, resF] at hgetW
    simp only [hgetW, Bool.false_eq_true, ↓reduceIte] at heval1
    let resW := parseIntDigits 0#32 (fmt.drop idxW)
    have hwBound : resW.1.toNat < 2 ^ 31 := by
      by_cases hc : resW.1.toNat < 2 ^ 31
      · exact hc
      · exfalso; dsimp only [resW, idxW, resF] at hc; simp only [hc, ↓reduceIte] at heval1; cases heval1
    have hevalW' :
        (let idxP := idxW + ((fmt.drop idxW).length - resW.2.length)
         let optIdxD : Option Nat :=
           if (fmt ++ [0#8]).getD idxP 0#8 == 0x2e#8 then
             if (fmt ++ [0#8]).getD (idxP + 1) 0#8 == 0x2a#8 then
               if idxP + 1 < fmt.length && !startsWithPosArgPure (fmt.drop (idxP + 2)) then
                 some (idxP + 2)
               else none
             else if idxP < fmt.length then
               let resP := parseIntDigits 0#32 (fmt.drop (idxP + 1))
               some (idxP + 1 + ((fmt.drop (idxP + 1)).length - resP.2.length))
             else none
           else some idxP
         match optIdxD with
         | none => none
         | some idxD =>
           match parseStateDfa 0 (fmt.drop idxD) with
           | none => some .failEinval
           | some (_, st, _, _) => if st != 27#32 then some .ok else none) = some out := by
      have hlt : resW.1.toNat < 2 ^ 31 := hwBound
      dsimp only [resW, idxW, resF] at hlt
      simp only [hlt, ↓reduceIte] at heval1
      exact heval1
    have hparseW : parseIntDigits 0#32 (fmt.drop idxW) = (BitVec.ofNat 32 resW.1.toNat, resW.2) := by
      have h1 : BitVec.ofNat 32 resW.1.toNat = resW.1 := by apply BitVec.eq_of_toNat_eq; simp
      rw [h1]
    refine reaches_pre (by sep_perm)
      (parseWidth_inline_ok (R := R90) (dqFmt := dqFmt) hctx hfmtBound hidxWLe hstarW hparseW hwBound
        hx19_1 hw0_1 (by rw [hx22_1]; exact hw22) ?_)
    intro rb2; dsimp only; intro hsp2 hx19_2 hw0_2 hw2_2 hx20_2 _ hx22_2 _ hx24_2 _ _ _ hx29_2 hsimd2
    have hidxPLe : idxW + ((fmt.drop idxW).length - resW.2.length) ≤ fmt.length := by
      have hle := parseIntDigits_length_le 0#32 (fmt.drop idxW)
      dsimp only [resW]; rw [List.length_drop] at hle ⊢; omega
    exact reaches_pre (by dsimp only [R90]; sep_perm)
      (hafterW (idxW + ((fmt.drop idxW).length - resW.2.length)) rb2 hidxPLe hevalW'
        (hsp2.trans hsp1) hx19_2 hw0_2 (hw2_2.trans hw2_1) (hx20_2.trans (hx20_1.trans hx20))
        (by rw [hx22_2, hx22_1]; exact hw22) (hx24_2.trans (hx24_1.trans hx24))
        (hx29_2.trans hx29_1) (simdCalleeSavedEq_trans hsimd1 hsimd2))

/-! ## 5. End-to-End Pass-1 Outer Loop & Entry Theorems -/

/-- Outer Pass-1 loop starting at `+00a0` driven by `evalPass1Go fmt fuel idx (cnt + addCnt) = some out`. -/
private theorem printfCore_pass1_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr ap nlType nlArg : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hnoNul : 0#8 ∉ fmt)
    (hfmtBound : fmt.length < 2 ^ 31)
    {out : Pass1Outcome}
    (rb0 : MachineRegs) :
    ∀ (fuel idx cnt addCnt : Nat) (rb : MachineRegs),
      idx ≤ fmt.length →
      cnt + addCnt ≤ 0x7fffffff →
      evalPass1Go fmt fuel idx (cnt + addCnt) = some out →
      rb.sp = rb0.sp - 0xe0#64 →
      rb.sp.toNat % 16 = 0 →
      rb.x20 = statesTableAddr pl →
      rb.x21.truncate 32 = BitVec.ofNat 32 cnt →
      rb.x10.truncate 32 = BitVec.ofNat 32 addCnt →
      rb.x24 = 0#64 →
      rb.x28 = fmtPtr + BitVec.ofNat 64 idx →
      SimdCalleeSavedEq rb0 rb →
      (out = .ok → ∀ rb' : MachineRegs,
        rb'.sp = rb0.sp - 0xe0#64 → SimdCalleeSavedEq rb0 rb' →
        Reaches onExit (printfCoreAddr pl + 0x4c4#64)
          (ctx ∗ regsOwn rb' ∗ printfCoreFrame (rb0.sp - 0xe0#64) ap nlType nlArg 0#32 ∗
           ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) →
      (out = .ok → ∀ rb' : MachineRegs,
        rb'.sp = rb0.sp - 0xe0#64 → rb'.x24 = 0#64 → SimdCalleeSavedEq rb0 rb' →
        Reaches onExit (printfCoreAddr pl + 0xa68#64)
          (ctx ∗ regsOwn rb' ∗ printfCoreFrame (rb0.sp - 0xe0#64) ap nlType nlArg 0#32 ∗
           ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) →
      (out = .failEinval → ∀ rb' : MachineRegs,
        rb'.sp = rb0.sp - 0xe0#64 → SimdCalleeSavedEq rb0 rb' →
        Reaches onExit (printfCoreAddr pl + 0xac8#64)
          (ctx ∗ regsOwn rb' ∗ printfCoreFrame (rb0.sp - 0xe0#64) ap nlType nlArg 0#32 ∗
           ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post) →
      Reaches onExit (printfCoreAddr pl + 0xa0#64)
        (ctx ∗ regsOwn rb ∗ printfCoreFrame (rb0.sp - 0xe0#64) ap nlType nlArg 0#32 ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ heval; simp [evalPass1Go] at heval
  | succ k ih =>
    intro idx cnt addCnt rb hidx hcntAdd heval hsp hspAlign hx20 hw21 hw10 hx24 hx28 hsimd hok4c4 hokA68 hfail
    simp only [evalPass1Go] at heval
    let Rfr := printfCoreFrame (rb0.sp - 0xe0#64) ap nlType nlArg 0#32 ∗ R
    by_cases hend : idx = fmt.length
    · have hbeq : (idx == fmt.length) = true := beq_iff_eq.mpr hend
      simp only [hbeq, hcntAdd, ↓reduceIte] at heval
      have houtOk : out = .ok := (Option.some.inj heval).symm
      have hcntRoom :
          let litLen := scanLitLen (fmt.drop idx)
          let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
          cnt + addCnt + (litLen + pctPairs) ≤ 0x7fffffff := by
        simp [hend, scanLitLen, countPercentPairs]; omega
      refine reaches_pre (by dsimp only [Rfr]; sep_perm)
        (printfCore_scanChunk_pass1_ok (R := Rfr) (dqFmt := dqFmt) hctx hnoNul hfmtBound
          hidx hcntAdd hcntRoom hx24 hx28 hw21 hw10 ?_ ?_ ?_)
      · intro _ rb1 hsp1 _ _ hx24_1 _ hsimd1
        exact reaches_pre (by dsimp only [Rfr]; sep_perm)
          (hokA68 houtOk rb1 (hsp1.trans hsp) hx24_1 (simdCalleeSavedEq_trans hsimd hsimd1))
      · intro hlt; omega
      · intro hlt; omega
    · have hbeq : (idx == fmt.length) = false := beq_false_of_ne hend
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at heval
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      by_cases hpos : litLen + pctPairs > 0
      · dsimp only [litLen, pctPairs] at hpos
        simp only [hpos, ↓reduceIte] at heval
        have hcntRoom : cnt + addCnt + (litLen + pctPairs) ≤ 0x7fffffff := by
          by_cases hr : cnt + addCnt + (litLen + pctPairs) ≤ 0x7fffffff
          · exact hr
          · exfalso; dsimp only [litLen, pctPairs] at hr; simp only [hr, ↓reduceIte] at heval; cases heval
        have hevalNext : evalPass1Go fmt k (idx + litLen + 2 * pctPairs) (cnt + addCnt + (litLen + pctPairs)) = some out := by
          have hr' : cnt + addCnt + (scanLitLen (fmt.drop idx) + countPercentPairs (fmt.drop (idx + scanLitLen (fmt.drop idx)))) ≤ 0x7fffffff := hcntRoom
          simp only [hr', ↓reduceIte] at heval
          exact heval
        refine reaches_pre (by dsimp only [Rfr]; sep_perm)
          (printfCore_scanChunk_pass1_ok (R := Rfr) (dqFmt := dqFmt) hctx hnoNul hfmtBound
            hidx hcntAdd hcntRoom hx24 hx28 hw21 hw10 (fun heq => absurd heq hend) ?_ (fun _ hz => by omega))
        dsimp only
        intro _ _ rb1 hsp1 hx19_1 hw10_1 hx20_1 hw21_1 hx24_1 _ hsimd1
        unfold printfCoreAddr
        refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
        sym_steps to 0xa0
        sym_bind_regs rb2
        have hnextLe : idx + litLen + 2 * pctPairs ≤ fmt.length := by
          have h1 := scanLitLen_le (fmt.drop idx)
          have h2 := countPercentPairs_double_le (fmt.drop (idx + litLen))
          rw [List.length_drop] at h1 h2; omega
        exact reaches_pre (by dsimp only [Rfr]; sep_cancel)
          (ih (idx + litLen + 2 * pctPairs) (cnt + addCnt) (litLen + pctPairs) rb2
            hnextLe hcntRoom hevalNext (hsp1.trans hsp) (by rw [hsp1]; exact hspAlign)
            (hx20_1.trans hx20) hw21_1 hw10_1 hx24_1 hx19_1
            (simdCalleeSavedEq_trans hsimd hsimd1) hok4c4 hokA68 hfail)
      · have hz : litLen + pctPairs = 0 := by omega
        have hlt : idx < fmt.length := by omega
        dsimp only [litLen, pctPairs] at hpos
        simp only [hpos, ↓reduceIte, hlt] at heval
        have hcntRoom : cnt + addCnt + (litLen + pctPairs) ≤ 0x7fffffff := by omega
        refine reaches_pre (by dsimp only [Rfr]; sep_perm)
          (printfCore_scanChunk_pass1_ok (R := Rfr) (dqFmt := dqFmt) hctx hnoNul hfmtBound
            hidx hcntAdd hcntRoom hx24 hx28 hw21 hw10 (fun heq => absurd heq hend) (fun _ hp => by omega) ?_)
        dsimp only
        intro _ _ rb1 hsp1 hx19_1 hx20_1 _ hw22_1 _ hx24_1 _ _ hsimd1
        let Rrest :=
          ptsTo ((rb0.sp - 0xe0#64) + 0x60#64) .full (AsmCore.leBytes64 ap ++ AsmCore.leBytes64 ((rb0.sp - 0xe0#64) + 0xa0#64)) ∗
          ptsTo ((rb0.sp - 0xe0#64) + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
          printfCoreScratch (rb0.sp - 0xe0#64) ∗
          ptsToUninit ((rb0.sp - 0xe0#64) + 0xb0#64) 0x10 ∗
          ptsToUninit ((rb0.sp - 0xe0#64) + 0xc0#64) 0x20 ∗ R
        refine reaches_pre ?_
          (pass1_spec_ok (R := Rrest) (dqFmt := dqFmt) hctx hfmtBound hlt heval
            (by rw [hsp1]; exact hspAlign) hx19_1 (hx20_1.trans hx20) hw22_1 hx24_1 ?_ ?_)
        · dsimp only [Rfr, Rrest]; unfold printfCoreFrame; rw [hsp1, hsp]; sep_perm
        · intro houtOk rb2 hsp2 _ hsimd2
          refine reaches_pre ?_
            (hok4c4 houtOk rb2 (hsp2.trans (hsp1.trans hsp))
              (simdCalleeSavedEq_trans (simdCalleeSavedEq_trans hsimd hsimd1) hsimd2))
          dsimp only [Rrest]; unfold printfCoreFrame; rw [hsp1, hsp]; sep_perm
        · intro houtFail rb2 hsp2 _ hsimd2
          refine reaches_pre ?_
            (hfail houtFail rb2 (hsp2.trans (hsp1.trans hsp))
              (simdCalleeSavedEq_trans (simdCalleeSavedEq_trans hsimd hsimd1) hsimd2))
          dsimp only [Rrest]; unfold printfCoreFrame; rw [hsp1, hsp]; sep_perm

/-- Closed `Reaches` theorem for `printf_core` Pass 1 success (`f = 0`, `evalPass1Fmt fmt = some .ok`,
    returns `0` without touching `va_list`, `nl_arg`, `nl_type`, or `errno`). -/
theorem printfCore_pass1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hnoNul : 0#8 ∉ fmt)
    (hfmtBound : fmt.length < 2 ^ 31)
    (heval : evalPass1Fmt fmt = some .ok)
    {rb0 : MachineRegs} {rem : Nat}
    (hspAlign : rb0.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 0#64)
    (hx1 : rb0.x1 = fmtPtr) :
    Reaches onExit (printfCoreAddr pl)
      (ctx ∗ regsOwn rb0 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ StackBelow rb0.sp (rem + 0xe0) ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = 0#32⌝ ∗
        regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ StackBelow rb0.sp (rem + 0xe0) ∗ R) := by
  let R0 := ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
  refine reaches_pre (by dsimp only [R0]; sep_perm)
    (printfCore_prologue_ok (R := R0) (rem := rem) hctx hspAlign hspBound ?_)
  intro rb hsp _ hx20 hx21 hx10 hx24 hx28 hsimd
  have hsp'Align : rb.sp.toNat % 16 = 0 := by rw [hsp]; bv_omega
  let Rloop := printfCoreSavedRegs (rb0.sp - 0xe0#64) rb0 ∗ StackBelow (rb0.sp - 0xe0#64) rem ∗ R
  refine reaches_pre (by dsimp only [R0, Rloop]; rw [hsp]; sep_perm)
    (printfCore_pass1_loop_ok (R := Rloop) (ap := rb0.x2) (nlType := rb0.x4) (nlArg := rb0.x3)
      (fmtPtr := fmtPtr) (dqFmt := dqFmt) (out := .ok) hctx hnoNul hfmtBound rb0 (fmt.length + 1) 0 0 0 rb
      (by omega) (by omega) heval hsp hsp'Align hx20 (by rw [hx21]; decide) (by rw [hx10]; decide)
      (hx24.trans hx0) (by rw [hx28, hx1, BitVec.add_zero]) hsimd ?_ ?_ (fun h => by cases h))
  · intro _ rb1 hsp1 hsimd1
    refine Reaches.conseq ?_ ?_
      (printfCore_pass1_ret0_ok (R := ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        (rb := rb1) (ap := rb0.x2) (nlType := rb0.x4) (nlArg := rb0.x3) (rem := rem)
        hctx hsp1 (by rw [hsp1, ← hsp]; exact hsp'Align) hspBound hsimd1)
    · dsimp only [Rloop]; rw [hsp1]; sep_perm
    · exact fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm)
  · intro _ rb1 hsp1 hx24_1 hsimd1
    refine Reaches.conseq ?_ ?_
      (printfCore_pass1_end_ok (R := ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        (rb := rb1) (ap := rb0.x2) (nlType := rb0.x4) (nlArg := rb0.x3) (rem := rem)
        hctx hsp1 (by rw [hsp1, ← hsp]; exact hsp'Align) hspBound hx24_1 hsimd1)
    · dsimp only [Rloop]; rw [hsp1]; sep_perm
    · exact fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm)

/-- Closed `Reaches` theorem for `printf_core` Pass 1 `EINVAL` failure (`f = 0`,
    `evalPass1Fmt fmt = some .failEinval`, stores `EINVAL (22)` to `*___errno_location()`, returns `-1`). -/
theorem printfCore_pass1_fail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    {fmtPtr errnoPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    {oldErrno : BitVec 32} {errnoStk : Nat}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (herrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (errnoLocCallSpec errnoPtr errnoStk))
    (hnoNul : 0#8 ∉ fmt)
    (hfmtBound : fmt.length < 2 ^ 31)
    (heval : evalPass1Fmt fmt = some .failEinval)
    {rb0 : MachineRegs} {rem : Nat}
    (hrem : errnoStk ≤ rem)
    (hspAlign : rb0.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 0#64)
    (hx1 : rb0.x1 = fmtPtr) :
    Reaches onExit (printfCoreAddr pl)
      (ctx ∗ regsOwn rb0 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
       ptsTo errnoPtr .full (AsmCore.leBytes32 oldErrno) ∗ StackBelow rb0.sp (rem + 0xe0) ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = 0xffffffff#32⌝ ∗
        regsOwn rb' ∗ ptsTo errnoPtr .full (AsmCore.leBytes32 ERRNO_EINVAL) ∗
        StackBelow rb0.sp (rem + 0xe0) ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R) := by
  let R0 := ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo errnoPtr .full (AsmCore.leBytes32 oldErrno) ∗ R
  refine reaches_pre (by dsimp only [R0]; sep_perm)
    (printfCore_prologue_ok (R := R0) (rem := rem) hctx hspAlign hspBound ?_)
  intro rb hsp _ hx20 hx21 hx10 hx24 hx28 hsimd
  have hsp'Align : rb.sp.toNat % 16 = 0 := by rw [hsp]; bv_omega
  let Rloop := printfCoreSavedRegs (rb0.sp - 0xe0#64) rb0 ∗
    ptsTo errnoPtr .full (AsmCore.leBytes32 oldErrno) ∗ StackBelow (rb0.sp - 0xe0#64) rem ∗ R
  refine reaches_pre (by dsimp only [R0, Rloop]; rw [hsp]; sep_perm)
    (printfCore_pass1_loop_ok (R := Rloop) (ap := rb0.x2) (nlType := rb0.x4) (nlArg := rb0.x3)
      (fmtPtr := fmtPtr) (dqFmt := dqFmt) (out := .failEinval) hctx hnoNul hfmtBound rb0 (fmt.length + 1) 0 0 0 rb
      (by omega) (by omega) heval hsp hsp'Align hx20 (by rw [hx21]; decide) (by rw [hx10]; decide)
      (hx24.trans hx0) (by rw [hx28, hx1, BitVec.add_zero]) hsimd
      (fun h => by cases h) (fun h => by cases h) ?_)
  intro _ rb1 hsp1 hsimd1
  refine reaches_pre (by dsimp only [Rloop]; rw [hsp1]; sep_perm)
    (printfCore_einval_ok (R := ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
      (rb := rb1) (ap := rb0.x2) (nlType := rb0.x4) (nlArg := rb0.x3) (oldErrno := oldErrno)
      hctx hPl herrno hrem hsp1 (by rw [hsp1, ← hsp]; exact hsp'Align) hspBound hsimd1)

end VerifiedLibraries.MuslRust.PrintfEngine
