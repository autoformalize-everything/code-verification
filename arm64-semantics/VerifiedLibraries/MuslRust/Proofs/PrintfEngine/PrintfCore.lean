/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Types
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Pure
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Plan
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Atoms
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ScanChunk
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Pass1
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Pass2Step

/-!
# End-to-End `printf_core` Contracts & Existential Interface (`PrintfEngine.PrintfCore`)

- **Layer / Role**: Untrusted machine-code proof public interface (`Role::Proof`, zero TCB cost).
- **Purpose**: Exports whole-function `AbiSpec` / `AbiCallOk` contracts and an opaque
  `PrintfCoreIface` bundle for musl's `printf_core`:
  - **Pass 1 (`f = NULL`)**: `printfCorePass1Spec` (returns `0` on valid non-positional format
    strings) and `printfCorePass1FailSpec` (sets `*___errno_location() := EINVAL` and returns `-1`
    on invalid conversion specifiers).
  - **Pass 2 (`f ≠ NULL`)**: `printfCorePass2Spec` (executes literal/`%%` chunks and all 17
    conversion specifiers `%d/%i/%u/%o/%x/%X/%p/%c/%s/%e/%E/%f/%F/%g/%G/%a/%A` with flags,
    inline/`*` width, inline/`.*` precision, and length modifiers, delegating floating-point
    conversions to an abstract `fmt_fp` callee contract).
- **Module Hygiene**: Keeps all sub-phase proof modules (`ScanChunk`, `Pass1`, `Pass2Step`)
  strictly private and exposes `PrintfCoreIface` for atom-agnostic downstream callers.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Internal `StackBelow` & Pure-Assertion Helpers -/

private theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  exact pure_sepConj_elim_left fun _ => by sep_cancel

private theorem reaches_stackBelow_ge {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {cap : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : cap ≤ sp.toNat → Reaches onExit pc (StackBelow sp cap ∗ P) post) :
    Reaches onExit pc (StackBelow sp cap ∗ P) post := by
  refine Reaches.assert_pure (φ := cap ≤ sp.toNat) ?_ h
  exact Entails.trans (sepConj_mono (stackBelow_dup_bound sp cap) (Entails.refl _)) (by sep_perm)

private theorem pure_and_entails {p q : Prop} {P Q : SepProp} (h : P ⊢ Q) :
    ⌜p ∧ q⌝ ∗ P ⊢ ⌜p⌝ ∗ ⌜q⌝ ∗ Q :=
  pure_sepConj_elim_left fun ⟨_, _⟩ => Entails.trans h (by sep_cancel)

/-! ## 2. Pass-2 End (`+0a68` → `ret`) & Outer Loop (`+00a0` → `ret`) -/

private theorem printfCore_pass2_end_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb0 rb : MachineRegs} {rem finalCnt : Nat} {f ap nlType nlArg : BitVec 64}
    (hfNe : f ≠ 0#64)
    (hsp : rb.sp = rb0.sp - 0xe0#64)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hw21 : rb.x21.truncate 32 = BitVec.ofNat 32 finalCnt)
    (hx24 : rb.x24 = f)
    (hsimd : SimdCalleeSavedEq rb0 rb) :
    Reaches onExit (printfCoreAddr pl + 0xa68#64)
      (ctx ∗ regsOwn rb ∗
       printfCoreSavedRegs (rb0.sp - 0xe0#64) rb0 ∗
       printfCoreFrame (rb0.sp - 0xe0#64) ap nlType nlArg 0#32 ∗
       StackBelow (rb0.sp - 0xe0#64) rem ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = BitVec.ofNat 32 finalCnt⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 0xe0) ∗ R) := by
  have hcode : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_branch hbrF
  · rw [← hsp]
    refine reaches_pre (by sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb ∗ CodeAtomLoaded VerifiedLibraries.MuslRust.printf_coreAtom pl ∗
              printfCoreSavedRegs rb.sp rb0 ∗ StackBelow rb.sp rem ∗ R)
        (printfCoreFrame_reclaim rb.sp ap nlType nlArg 0#32)
        (reaches_pre (by sep_cancel)
          (printfCore_epilogue_ok (R := R) (rb := rb) (retVal := BitVec.ofNat 32 finalCnt)
            hctx hsp hspAlign hspBound hw21 hsimd)))
  · exfalso; rw [hx24] at hbrF; exact hfNe (by simpa using hbrF)

private theorem evalPass2Steps_acc_length_le
    (f64ToF128 : BitVec 64 → BitVec 128)
    (fmtFpOut : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 8))
    (fmtFpPred : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Prop)
    (fmt : List (BitVec 8)) :
    ∀ (steps : List Pass2Step) (idx : Nat) (va : VaListState) (acc : List (BitVec 8)) (cnt : Nat),
      acc.length ≤ (evalPass2Steps f64ToF128 fmtFpOut fmtFpPred fmt idx va acc cnt steps).2.2.1.length
  | [], _, _, _, _ => Nat.le_refl _
  | .chunk :: rest, idx, va, acc, cnt => by
      dsimp only [evalPass2Steps]
      exact Nat.le_trans (by simp) (evalPass2Steps_acc_length_le f64ToF128 fmtFpOut fmtFpPred fmt rest _ _ _ _)
  | .conv wArg pArg dqArg rawArg kind :: rest, idx, va, acc, cnt => by
      dsimp only [evalPass2Steps]
      split
      · exact Nat.le_refl _
      · exact Nat.le_trans (by simp) (evalPass2Steps_acc_length_le f64ToF128 fmtFpOut fmtFpPred fmt rest _ _ _ _)

private theorem printfCore_pass2_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    {f fmtPtr ap nlType nlArg : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    {flags : BitVec 32}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (hnullBounds : 1 ≤ (nullStrAddr pl).toNat ∧ (nullStrAddr pl).toNat + 7 ≤ 2 ^ 64)
    (callees : PrintfCoreCalleesBounded onExit pl ctx (padPart0Addr pl) (popArgAddr pl) (fmtFpAddr pl) f)
    (hfNe : f ≠ 0#64)
    (hapAlign : ap.toNat % 8 = 0)
    (hnoNul : 0#8 ∉ fmt)
    (hfmtBound : fmt.length < 2 ^ 31)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (rb0 : MachineRegs) {rem : Nat}
    (hrem : max 48 (max callees.sink.fwritexStk
      (max callees.sink.padStk (max callees.strnlenStk callees.fmtFpStk))) ≤ rem)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (steps : List Pass2Step) :
    ∀ (idx cnt addCnt : Nat) (va : VaListState) (acc : List (BitVec 8)) (rb : MachineRegs),
      let res := evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt
        idx va acc (cnt + addCnt) steps
      idx ≤ fmt.length →
      cnt + addCnt ≤ 0x7fffffff →
      res.2.2.2.2.2 →
      outBoundOk callees.sink.outBound res.2.2.1.length →
      rb.sp = rb0.sp - 0xe0#64 →
      rb.sp.toNat % 16 = 0 →
      rb.x20 = statesTableAddr pl →
      rb.x21.truncate 32 = BitVec.ofNat 32 cnt →
      rb.x10.truncate 32 = BitVec.ofNat 32 addCnt →
      rb.x24 = f →
      rb.x28 = fmtPtr + BitVec.ofNat 64 idx →
      SimdCalleeSavedEq rb0 rb →
      Reaches onExit (printfCoreAddr pl + 0xa0#64)
        (ctx ∗ regsOwn rb ∗
         printfCoreSavedRegs (rb0.sp - 0xe0#64) rb0 ∗
         printfCoreFrame (rb0.sp - 0xe0#64) ap nlType nlArg 0#32 ∗
         vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         res.2.2.2.2.1 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
         StackBelow (rb0.sp - 0xe0#64) rem ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = BitVec.ofNat 32 res.2.2.2.1⌝ ∗
          regsOwn rb' ∗
          vaListPtsTo ap .full res.2.1.stackPtr res.2.1.grTop res.2.1.vrTop res.2.1.grOffs res.2.1.vrOffs ∗
          ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
          res.2.2.2.2.1 ∗
          ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest res.2.2.1 ∗
          StackBelow rb0.sp (rem + 0xe0) ∗ R) := by
  have hcode : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hremFw : callees.sink.fwritexStk ≤ rem := by
    have h1 := (Nat.max_le.mp hrem).2; exact (Nat.max_le.mp h1).1
  induction steps generalizing R with
  | nil =>
    intro idx cnt addCnt va acc rb; dsimp only [evalPass2Steps]
    intro hidx hcntAdd ⟨hend, hcntLe⟩ houtBd hsp hspAlign hx20 hw21 hw10 hx24 hx28 hsimd
    let Rsc :=
      printfCoreSavedRegs (rb0.sp - 0xe0#64) rb0 ∗
      ptsTo ((rb0.sp - 0xe0#64) + 0x60#64) .full (AsmCore.leBytes64 ap ++ AsmCore.leBytes64 ((rb0.sp - 0xe0#64) + 0xa0#64)) ∗
      ptsTo ((rb0.sp - 0xe0#64) + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
      ptsTo ((rb0.sp - 0xe0#64) + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
      ptsToUninit ((rb0.sp - 0xe0#64) + 0xb0#64) 0x10 ∗
      ptsToUninit ((rb0.sp - 0xe0#64) + 0xc0#64) 0x20 ∗
      vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗ R
    have hzero : scanLitLen (fmt.drop idx) = 0 ∧ countPercentPairs (fmt.drop (idx + 0)) = 0 := by
      simp [hend, scanLitLen, countPercentPairs]
    refine reaches_pre ?_
      (printfCore_scanChunk_pass2_ok (R := Rsc) (dqFmt := dqFmt) (acc := acc)
        hctx hPl callees.sink hnoNul hfmtBound hfNe hremFw hspAlign hidx hcntAdd
        (by dsimp only; rw [hzero.1, hzero.2]; omega) hnoErr
        (by dsimp only; rw [hzero.1, hzero.2]; simpa using houtBd) hx24 hx28 hw21 hw10 ?_
        (fun hlt _ => by omega) (fun hlt _ => by omega))
    · dsimp only [Rsc]; unfold printfCoreFrame; rw [hsp]; sep_perm
    intro _ rb1 hsp1 _ hw21_1 hx24_1 _ hsimd1
    let Rend :=
      vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
      ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
      ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗ R
    refine Reaches.conseq ?_ ?_
      (printfCore_pass2_end_ok (R := Rend) (rb0 := rb0) (rb := rb1) (rem := rem)
        (finalCnt := cnt + addCnt) (f := f) (ap := ap) (nlType := nlType) (nlArg := nlArg)
        hctx hfNe (hsp1.trans hsp) (by rw [hsp1]; exact hspAlign) hspBound hw21_1 hx24_1
        (simdCalleeSavedEq_trans hsimd hsimd1))
    · dsimp only [Rsc, Rend]; unfold printfCoreFrame; rw [hsp]; sep_perm
    · exact fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by dsimp only [Rend]; sep_perm)
  | cons step rest ih =>
    cases step with
    | chunk =>
      intro idx cnt addCnt va acc rb; dsimp only [evalPass2Steps]
      intro hidx hcntAdd ⟨hlt, hpos, hroom, hrestOk⟩ houtBd hsp hspAlign hx20 hw21 hw10 hx24 hx28 hsimd
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      let chunkBs := (fmt.drop idx).take litLen ++ List.replicate pctPairs 0x25#8
      let resRest := evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt
        (idx + litLen + 2 * pctPairs) va (acc ++ chunkBs) (cnt + addCnt + (litLen + pctPairs)) rest
      have hchunkBd : outBoundOk callees.sink.outBound (acc.length + (litLen + pctPairs)) := by
        have hlenRest := evalPass2Steps_acc_length_le callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt
          rest (idx + litLen + 2 * pctPairs) va (acc ++ chunkBs) (cnt + addCnt + (litLen + pctPairs))
        have hlitLe : litLen ≤ (fmt.drop idx).length := scanLitLen_le (fmt.drop idx)
        have hcbLen : chunkBs.length = litLen + pctPairs := by
          dsimp only [chunkBs]; rw [List.length_append, List.length_take_of_le hlitLe, List.length_replicate]
        exact outBoundOk_mono (by rw [List.length_append, hcbLen] at hlenRest; exact hlenRest) houtBd
      let Rsc :=
        printfCoreSavedRegs (rb0.sp - 0xe0#64) rb0 ∗
        ptsTo ((rb0.sp - 0xe0#64) + 0x60#64) .full (AsmCore.leBytes64 ap ++ AsmCore.leBytes64 ((rb0.sp - 0xe0#64) + 0xa0#64)) ∗
        ptsTo ((rb0.sp - 0xe0#64) + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
        ptsTo ((rb0.sp - 0xe0#64) + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
        ptsToUninit ((rb0.sp - 0xe0#64) + 0xb0#64) 0x10 ∗
        ptsToUninit ((rb0.sp - 0xe0#64) + 0xc0#64) 0x20 ∗
        vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
        resRest.2.2.2.2.1 ∗ R
      refine reaches_pre ?_
        (printfCore_scanChunk_pass2_ok (R := Rsc) (dqFmt := dqFmt) (acc := acc)
          hctx hPl callees.sink hnoNul hfmtBound hfNe hremFw hspAlign hidx hcntAdd hroom hnoErr hchunkBd
          hx24 hx28 hw21 hw10 (fun heq => by omega) ?_ (fun _ hz => by omega))
      · dsimp only [Rsc, resRest, litLen, pctPairs, chunkBs]; unfold printfCoreFrame; rw [hsp]; sep_perm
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
      refine reaches_pre ?_
        (ih (R := R) (idx + litLen + 2 * pctPairs) (cnt + addCnt) (litLen + pctPairs) va (acc ++ chunkBs) rb2
          hnextLe hroom hrestOk houtBd (hsp1.trans hsp) (by rw [hsp1]; exact hspAlign)
          (hx20_1.trans hx20) hw21_1 hw10_1 hx24_1 hx19_1
          (simdCalleeSavedEq_trans hsimd hsimd1))
      dsimp only [Rsc, resRest, litLen, pctPairs, chunkBs]; unfold printfCoreFrame; rw [hsp]; sep_cancel
    | conv wArg pArg dqArg rawArg kind =>
      intro idx cnt addCnt va acc rb; dsimp only [evalPass2Steps]
      intro hidx hcntAdd hvalid houtBd hsp hspAlign hx20 hw21 hw10 hx24 hx28 hsimd
      let litLen := scanLitLen (fmt.drop idx)
      let pctPairs := countPercentPairs (fmt.drop (idx + litLen))
      let resF := parseFlags 0#32 (fmt.drop (idx + 1))
      let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
      let wRes := evalWidthArg fmt idxW resF.1 va wArg
      let pRes := evalPrecArg fmt wRes.1 wRes.2.2.2.1 pArg
      cases hdfa : parseStateDfa 0 (fmt.drop pRes.1) with
      | none =>
        dsimp only [pRes, wRes, idxW, resF] at hdfa
        simp only [hdfa] at hvalid
      | some dfaOut =>
        rcases dfaOut with ⟨psOut, st, convChar, restD⟩
        have hdfa' : parseStateDfa 0 (fmt.drop pRes.1) = some (psOut, st, convChar, restD) := hdfa
        dsimp only [pRes, wRes, idxW, resF] at hdfa
        simp only [hdfa] at hvalid houtBd ⊢
        rcases hvalid with ⟨hlt, hz, hnoPos, hokW, hokP, hps, _hstNe27, hrawLen, hokArm, hrestOk⟩
        let idxEnd := pRes.1 + ((fmt.drop pRes.1).length - restD.length)
        let stepA := pRes.2.2.2.1.step st
        let armRes := evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st
          (adjustConvChar psOut convChar) (normalizeFlags wRes.2.2.1)
          wRes.2.1 pRes.2.1 pRes.2.2.1 (cnt + addCnt) rawArg kind
        let resRest := evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt
          idxEnd stepA.2 (acc ++ armRes.1) (cnt + addCnt + armRes.1.length) rest
        have harmBd : outBoundOk callees.sink.outBound (acc.length + armRes.1.length) := by
          have hlenRest := evalPass2Steps_acc_length_le callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt
            rest idxEnd stepA.2 (acc ++ armRes.1) (cnt + addCnt + armRes.1.length)
          exact outBoundOk_mono (by rw [List.length_append] at hlenRest; exact hlenRest) houtBd
        have hscanBd : outBoundOk callees.sink.outBound (acc.length + (litLen + pctPairs)) := by
          dsimp only [litLen, pctPairs]; rw [hz]
          exact outBoundOk_mono (by omega) harmBd
        have hidxEndLe : idxEnd ≤ fmt.length := by
          have hidxWLe : idxW ≤ fmt.length := by
            have hle := parseFlags_length_le 0#32 (fmt.drop (idx + 1))
            dsimp only [idxW, resF]; rw [List.length_drop] at hle ⊢; omega
          have hidxPLe : wRes.1 ≤ fmt.length := by
            cases wArg with
            | inline =>
              have hle := parseIntDigits_length_le 0#32 (fmt.drop idxW)
              dsimp only [wRes, evalWidthArg]; rw [List.length_drop] at hle ⊢; omega
            | star dqW rawW =>
              dsimp only [wRes, evalWidthArg] at hokW ⊢
              have := hokW.1; dsimp only [idxW, resF] at this ⊢; omega
          have hidxDLe : pRes.1 ≤ fmt.length := by
            cases pArg with
            | absent => exact hidxPLe
            | inline =>
              have hltP : wRes.1 < fmt.length := hokP.1
              have hle := parseIntDigits_length_le 0#32 (fmt.drop (wRes.1 + 1))
              dsimp only [pRes, evalPrecArg]
              rw [List.length_drop] at hle ⊢; omega
            | star dqP rawP =>
              dsimp only [pRes, evalPrecArg] at hokP ⊢
              have := hokP.1; dsimp only [wRes, idxW, resF] at this ⊢; omega
          have hle := parseStateDfa_length_le hdfa'
          dsimp only [idxEnd]; rw [List.length_drop] at hle ⊢; omega
        let Rsc :=
          printfCoreSavedRegs (rb0.sp - 0xe0#64) rb0 ∗
          ptsTo ((rb0.sp - 0xe0#64) + 0x60#64) .full (AsmCore.leBytes64 ap ++ AsmCore.leBytes64 ((rb0.sp - 0xe0#64) + 0xa0#64)) ∗
          ptsTo ((rb0.sp - 0xe0#64) + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
          ptsTo ((rb0.sp - 0xe0#64) + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
          ptsToUninit ((rb0.sp - 0xe0#64) + 0xb0#64) 0x10 ∗
          ptsToUninit ((rb0.sp - 0xe0#64) + 0xc0#64) 0x20 ∗
          vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
          wRes.2.2.2.2.1 ∗ pRes.2.2.2.2.1 ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
          resRest.2.2.2.2.1 ∗ R
        refine reaches_pre ?_
          (printfCore_scanChunk_pass2_ok (R := Rsc) (dqFmt := dqFmt) (acc := acc)
            hctx hPl callees.sink hnoNul hfmtBound hfNe hremFw hspAlign hidx hcntAdd
            (by omega) hnoErr hscanBd hx24 hx28 hw21 hw10 (fun heq => by omega) (fun _ hp => by omega) ?_)
        · dsimp only [Rsc, resRest, armRes, stepA, idxEnd, pRes, wRes, idxW, resF]
          unfold printfCoreFrame; rw [hsp]; sep_perm
        dsimp only
        intro _ _ rb1 hsp1 hx19_1 hx20_1 hw21_1 hw22_1 hw23_1 hx24_1 _ _ hsimd1
        let Rconv :=
          printfCoreSavedRegs (rb0.sp - 0xe0#64) rb0 ∗ resRest.2.2.2.2.1 ∗ R
        refine reaches_pre ?_
          (pass2_conv_step_ok (R := Rconv) (ap := ap) (nlType := nlType) (nlArg := nlArg)
            (dqFmt := dqFmt) (dqArg := dqArg) (rawArg := rawArg) (va := va) (flags := flags)
            (rb := rb1) (rem := rem) (idx := idx) (cnt := cnt + addCnt)
            (wArg := wArg) (pArg := pArg) (kind := kind) (acc := acc)
            hctx hPl hnullBounds callees hfNe hapAlign hfmtBound hrem
            (by rw [hsp1]; exact hspAlign) hnoErr hlt hnoPos hokW hokP hdfa' hps hrawLen hokArm harmBd
            hx19_1 (hx20_1.trans hx20) hw22_1 hw23_1 hx24_1 ?_)
        · dsimp only [Rsc, Rconv, resRest, armRes, stepA, idxEnd, pRes, wRes, idxW, resF]
          unfold printfCoreFrame; rw [hsp1, hsp]; sep_perm
        intro rb2; dsimp only
        intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 _ hw10_2 hroom2 hsimd2
        unfold printfCoreAddr
        refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
        sym_steps to 0xa0
        sym_bind_regs rb3
        let Rih := wRes.2.2.2.2.1 ∗ pRes.2.2.2.2.1 ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗ R
        refine Reaches.conseq ?_ ?_
          (ih (R := Rih) idxEnd (cnt + addCnt) armRes.1.length stepA.2 (acc ++ armRes.1) rb3
            hidxEndLe hroom2 hrestOk houtBd (hsp2.trans (hsp1.trans hsp))
            (by rw [hsp2, hsp1]; exact hspAlign) hx20_2 (by rw [hx21_2]; exact hw21_1)
            hw10_2 hx24_2 hx19_2
            (simdCalleeSavedEq_trans (simdCalleeSavedEq_trans hsimd hsimd1) hsimd2))
        · dsimp only [Rconv, Rih, resRest, armRes, stepA, idxEnd, pRes, wRes, idxW, resF]
          rw [hsp1, hsp]; sep_cancel
        · exact fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
            dsimp only [Rih, resRest, armRes, stepA, idxEnd, pRes, wRes, idxW, resF]; sep_perm)

private theorem printfCore_pass2_reaches_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    {f fmtPtr ap : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    {va : VaListState} {flags : BitVec 32} {acc : List (BitVec 8)}
    {steps : List Pass2Step}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (hnullBounds : 1 ≤ (nullStrAddr pl).toNat ∧ (nullStrAddr pl).toNat + 7 ≤ 2 ^ 64)
    (callees : PrintfCoreCalleesBounded onExit pl ctx (padPart0Addr pl) (popArgAddr pl) (fmtFpAddr pl) f)
    {rb0 : MachineRegs} {rem : Nat}
    (hrem : max 48 (max callees.sink.fwritexStk
      (max callees.sink.padStk (max callees.strnlenStk callees.fmtFpStk))) ≤ rem)
    (hspAlign : rb0.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = f)
    (hx1 : rb0.x1 = fmtPtr)
    (hx2 : rb0.x2 = ap)
    (hfNe : f ≠ 0#64)
    (hapAlign : ap.toNat % 8 = 0)
    (hnoNul : 0#8 ∉ fmt)
    (hfmtBound : fmt.length < 2 ^ 31)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (hvalid : (evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt
      0 va acc 0 steps).2.2.2.2.2)
    (houtBd : outBoundOk callees.sink.outBound
      (evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt
        0 va acc 0 steps).2.2.1.length) :
    let res := evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt
      0 va acc 0 steps
    Reaches onExit (printfCoreAddr pl)
      (ctx ∗ regsOwn rb0 ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
       vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
       res.2.2.2.2.1 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
       StackBelow rb0.sp (rem + 0xe0) ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = BitVec.ofNat 32 res.2.2.2.1⌝ ∗
        regsOwn rb' ∗
        ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
        vaListPtsTo ap .full res.2.1.stackPtr res.2.1.grTop res.2.1.vrTop res.2.1.grOffs res.2.1.vrOffs ∗
        res.2.2.2.2.1 ∗
        ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest res.2.2.1 ∗
        StackBelow rb0.sp (rem + 0xe0) ∗ R) := by
  let res := evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt 0 va acc 0 steps
  let R0 :=
    ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
    vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
    res.2.2.2.2.1 ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗ R
  refine reaches_pre (by dsimp only [R0]; sep_perm)
    (printfCore_prologue_ok (R := R0) (rem := rem) hctx hspAlign hspBound ?_)
  intro rb hsp _ hx20 hx21 hx10 hx24 hx28 hsimd
  have hsp'Align : rb.sp.toNat % 16 = 0 := by rw [hsp]; bv_omega
  refine Reaches.conseq ?_ ?_
    (printfCore_pass2_loop_ok (R := R) (nlType := rb0.x4) (nlArg := rb0.x3) (dqFmt := dqFmt)
      hctx hPl hnullBounds callees hfNe hapAlign hnoNul hfmtBound hnoErr rb0 hrem hspBound steps
      0 0 0 va acc rb (by omega) (by omega) hvalid houtBd hsp hsp'Align hx20
      (by rw [hx21]; decide) (by rw [hx10]; decide) (hx24.trans hx0)
      (by rw [hx28, hx1, BitVec.add_zero]) hsimd)
  · dsimp only [R0]; rw [hx2, hsp]; sep_perm
  · exact fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm)

/-! ## 3. Public `AbiSpec` Contracts (Atom-Agnostic) -/

/-- `AbiSpec` for `printf_core` Pass 1 (`f = NULL`) on valid non-positional format strings,
    returning `w0 = 0`. -/
@[expose] def printfCorePass1Spec (fmtPtr : BitVec 64) (dqFmt : Dfrac)
    (fmt : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre rb :=
    ⌜rb.x0 = 0#64 ∧ rb.x1 = fmtPtr ∧ 0#8 ∉ fmt ∧ fmt.length < 2 ^ 31 ∧
      evalPass1Fmt fmt = some .ok⌝ ∗
    ptsTo fmtPtr dqFmt (fmt ++ [0#8])
  post _ rb' :=
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ptsTo fmtPtr dqFmt (fmt ++ [0#8])

/-- `AbiSpec` for `printf_core` Pass 1 (`f = NULL`) on invalid format strings, setting
    `*___errno_location() := EINVAL (22)` and returning `w0 = -1`. -/
@[expose] def printfCorePass1FailSpec (fmtPtr errnoPtr : BitVec 64) (dqFmt : Dfrac)
    (fmt : List (BitVec 8)) (oldErrno : BitVec 32) (errnoStk : Nat) : AbiSpec where
  stackNeed := 224 + errnoStk
  pre rb :=
    ⌜rb.x0 = 0#64 ∧ rb.x1 = fmtPtr ∧ 0#8 ∉ fmt ∧ fmt.length < 2 ^ 31 ∧
      evalPass1Fmt fmt = some .failEinval⌝ ∗
    ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
    ptsTo errnoPtr .full (AsmCore.leBytes32 oldErrno)
  post _ rb' :=
    ⌜rb'.x0.truncate 32 = 0xffffffff#32⌝ ∗
    ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
    ptsTo errnoPtr .full (AsmCore.leBytes32 ERRNO_EINVAL)

/-- `AbiSpec` for `printf_core` Pass 2 (`f ≠ NULL`): executes `steps : List Pass2Step`,
    writing `res.2.2.1` bytes to `rest`, updating `va_list` to `res.2.1`, and returning
    `w0 = BitVec.ofNat 32 res.2.2.2.1`. -/
@[expose] def printfCorePass2Spec (f fmtPtr ap : BitVec 64) (dqFmt : Dfrac)
    (fmt : List (BitVec 8)) (va : VaListState) (flags : BitVec 32)
    (acc : List (BitVec 8)) (rest : List (BitVec 8) → SepProp)
    (f64ToF128 : BitVec 64 → BitVec 128)
    (fmtFpOut : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 8))
    (fmtFpPred : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Prop)
    (steps : List Pass2Step) (fwStk padStk strnlenStk fmtFpStk : Nat) : AbiSpec where
  stackNeed := printfCoreStackNeed fwStk padStk strnlenStk fmtFpStk
  pre rb :=
    let res := evalPass2Steps f64ToF128 fmtFpOut fmtFpPred fmt 0 va acc 0 steps
    ⌜rb.x0 = f ∧ rb.x1 = fmtPtr ∧ rb.x2 = ap ∧ f ≠ 0#64 ∧ ap.toNat % 8 = 0 ∧
      0#8 ∉ fmt ∧ fmt.length < 2 ^ 31 ∧ (flags &&& 0x20#32) = 0#32 ∧ res.2.2.2.2.2⌝ ∗
    ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
    vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
    res.2.2.2.2.1 ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest acc
  post _ rb' :=
    let res := evalPass2Steps f64ToF128 fmtFpOut fmtFpPred fmt 0 va acc 0 steps
    ⌜rb'.x0.truncate 32 = BitVec.ofNat 32 res.2.2.2.1⌝ ∗
    ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
    vaListPtsTo ap .full res.2.1.stackPtr res.2.1.grTop res.2.1.vrTop res.2.1.grOffs res.2.1.vrOffs ∗
    res.2.2.2.2.1 ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest res.2.2.1

/-- Bounded `AbiSpec` for `printf_core` Pass 2 (`f ≠ NULL`): identical to `printfCorePass2Spec`
    with an explicit output-length bound `outBoundOk outBound res.2.2.1.length` for finite-buffer
    sinks (`outBound = some M`). -/
@[expose] def printfCorePass2BoundedSpec (f fmtPtr ap : BitVec 64) (dqFmt : Dfrac)
    (fmt : List (BitVec 8)) (va : VaListState) (flags : BitVec 32)
    (acc : List (BitVec 8)) (rest : List (BitVec 8) → SepProp)
    (outBound : Option Nat)
    (f64ToF128 : BitVec 64 → BitVec 128)
    (fmtFpOut : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 8))
    (fmtFpPred : BitVec 128 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Prop)
    (steps : List Pass2Step) (fwStk padStk strnlenStk fmtFpStk : Nat) : AbiSpec where
  stackNeed := printfCoreStackNeed fwStk padStk strnlenStk fmtFpStk
  pre rb :=
    let res := evalPass2Steps f64ToF128 fmtFpOut fmtFpPred fmt 0 va acc 0 steps
    ⌜rb.x0 = f ∧ rb.x1 = fmtPtr ∧ rb.x2 = ap ∧ f ≠ 0#64 ∧ ap.toNat % 8 = 0 ∧
      0#8 ∉ fmt ∧ fmt.length < 2 ^ 31 ∧ (flags &&& 0x20#32) = 0#32 ∧ res.2.2.2.2.2 ∧
      outBoundOk outBound res.2.2.1.length⌝ ∗
    ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
    vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
    res.2.2.2.2.1 ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest acc
  post _ rb' :=
    let res := evalPass2Steps f64ToF128 fmtFpOut fmtFpPred fmt 0 va acc 0 steps
    ⌜rb'.x0.truncate 32 = BitVec.ofNat 32 res.2.2.2.1⌝ ∗
    ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
    vaListPtsTo ap .full res.2.1.stackPtr res.2.1.grTop res.2.1.vrTop res.2.1.grOffs res.2.1.vrOffs ∗
    res.2.2.2.2.1 ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ rest res.2.2.1

/-! ## 4. Opaque Atom Abstractions & Existential `PrintfCoreIface` -/

/-- Persistent code + `.rodata` context for `printf_core` in `MuslRustAtoms`. -/
@[expose] def printfCoreCodeCtx (pl : LinkPlacement) : SepProp :=
  printfCoreAtomsCtx pl

instance instSepPersistentPrintfCoreCodeCtx (pl : LinkPlacement) :
    SepPersistent (printfCoreCodeCtx pl) :=
  instSepPersistentPrintfCoreAtomsCtx pl

/-- Entry address of `printf_core` in `pl`. -/
@[expose] def printfCoreEntryAddr (pl : LinkPlacement) : BitVec 64 := printfCoreAddr pl

/-- Address of `pad.part.0` in `pl` (callee of `printf_core`). -/
@[expose] def printfCorePadAddr (pl : LinkPlacement) : BitVec 64 := padPart0Addr pl

/-- Address of `pop_arg` in `pl` (callee of `printf_core`). -/
@[expose] def printfCorePopArgAddr (pl : LinkPlacement) : BitVec 64 := popArgAddr pl

/-- Address of `fmt_fp` in `pl` (callee of `printf_core`). -/
@[expose] def printfCoreFmtFpAddr (pl : LinkPlacement) : BitVec 64 := fmtFpAddr pl

/-- Placement requirements for `printf_core`: no call veneers and non-wrapping `"(null)\0"` literal. -/
@[expose] def PrintfCorePlacement (pl : LinkPlacement) : Prop :=
  PrintfCoreAtomsPlacement pl ∧ 1 ≤ (nullStrAddr pl).toNat ∧ (nullStrAddr pl).toNat + 7 ≤ 2 ^ 64

/-- Top-level `AbiCallOk` theorem for `printf_core` Pass 1 success (`f = NULL`, returns `0`). -/
theorem printfCore_pass1_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreCodeCtx pl)
    (fmtPtr : BitVec 64) (dqFmt : Dfrac) (fmt : List (BitVec 8)) :
    AbiCallOk onExit (printfCoreEntryAddr pl) ctx (printfCorePass1Spec fmtPtr dqFmt fmt) := by
  intro rb rem hspAlign hrem
  dsimp only [printfCorePass1Spec] at hrem ⊢
  refine Reaches.assert_pure
    (φ := rb.x0 = 0#64 ∧ rb.x1 = fmtPtr ∧ 0#8 ∉ fmt ∧ fmt.length < 2 ^ 31 ∧ evalPass1Fmt fmt = some .ok)
    (by sep_cancel) (fun ⟨hx0, hx1, hnoNul, hfmtBound, heval⟩ => ?_)
  refine reaches_pre ?_ (reaches_stackBelow_ge (sp := rb.sp) (cap := rem)
    (P := ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8])) fun hspBound => ?_)
  · sep_perm
  have hremEq : rem = (rem - 224) + 0xe0 := by omega
  rw [hremEq]
  refine Reaches.conseq ?_ ?_
    (printfCore_pass1_ok (R := emp) (dqFmt := dqFmt) (rem := rem - 224)
      hctx hnoNul hfmtBound heval hspAlign (by omega) hx0 hx1)
  · sep_perm
  · intro _
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun _ => ?_)
    exact Entails.trans (pure_and_entails (Entails.refl _)) (by sep_perm)

/-- Top-level `AbiCallOk` theorem for `printf_core` Pass 1 `EINVAL` failure (`f = NULL`, returns `-1`). -/
theorem printfCore_pass1_fail_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreCodeCtx pl)
    (hPl : PrintfCorePlacement pl)
    (fmtPtr errnoPtr : BitVec 64) (dqFmt : Dfrac) (fmt : List (BitVec 8))
    (oldErrno : BitVec 32) (errnoStk : Nat)
    (herrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (errnoLocCallSpec errnoPtr errnoStk)) :
    AbiCallOk onExit (printfCoreEntryAddr pl) ctx
      (printfCorePass1FailSpec fmtPtr errnoPtr dqFmt fmt oldErrno errnoStk) := by
  intro rb rem hspAlign hrem
  dsimp only [printfCorePass1FailSpec] at hrem ⊢
  refine Reaches.assert_pure
    (φ := rb.x0 = 0#64 ∧ rb.x1 = fmtPtr ∧ 0#8 ∉ fmt ∧ fmt.length < 2 ^ 31 ∧ evalPass1Fmt fmt = some .failEinval)
    (by sep_cancel) (fun ⟨hx0, hx1, hnoNul, hfmtBound, heval⟩ => ?_)
  refine reaches_pre ?_ (reaches_stackBelow_ge (sp := rb.sp) (cap := rem)
    (P := ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo errnoPtr .full (AsmCore.leBytes32 oldErrno))
    fun hspBound => ?_)
  · sep_perm
  have hremEq : rem = (rem - 224) + 0xe0 := by omega
  rw [hremEq]
  refine Reaches.conseq ?_ ?_
    (printfCore_pass1_fail_ok (R := emp) (dqFmt := dqFmt) (oldErrno := oldErrno)
      hctx hPl.1 herrno hnoNul hfmtBound heval
      (rem := rem - 224) (by omega) hspAlign (by omega) hx0 hx1)
  · sep_perm
  · intro _
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun _ => ?_)
    exact Entails.trans (pure_and_entails (Entails.refl _)) (by sep_perm)

/-- Top-level `AbiCallOk` theorem for `printf_core` Pass 2 (`f ≠ NULL`) over a bounded sink. -/
theorem printfCore_pass2_bounded_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreCodeCtx pl)
    (hPl : PrintfCorePlacement pl)
    (f fmtPtr ap : BitVec 64) (dqFmt : Dfrac) (fmt : List (BitVec 8))
    (va : VaListState) (flags : BitVec 32) (acc : List (BitVec 8))
    (callees : PrintfCoreCalleesBounded onExit pl ctx
      (printfCorePadAddr pl) (printfCorePopArgAddr pl) (printfCoreFmtFpAddr pl) f)
    (steps : List Pass2Step) :
    AbiCallOk onExit (printfCoreEntryAddr pl) ctx
      (printfCorePass2BoundedSpec f fmtPtr ap dqFmt fmt va flags acc callees.sink.rest
        callees.sink.outBound callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred steps
        callees.sink.fwritexStk callees.sink.padStk callees.strnlenStk callees.fmtFpStk) := by
  intro rb rem hspAlign hrem
  dsimp only [printfCorePass2BoundedSpec, printfCoreStackNeed] at hrem ⊢
  refine Reaches.assert_pure
    (φ := rb.x0 = f ∧ rb.x1 = fmtPtr ∧ rb.x2 = ap ∧ f ≠ 0#64 ∧ ap.toNat % 8 = 0 ∧
      0#8 ∉ fmt ∧ fmt.length < 2 ^ 31 ∧ (flags &&& 0x20#32) = 0#32 ∧
      (evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt 0 va acc 0 steps).2.2.2.2.2 ∧
      outBoundOk callees.sink.outBound
        (evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt 0 va acc 0 steps).2.2.1.length)
    (by sep_cancel) (fun ⟨hx0, hx1, hx2, hfNe, hapAlign, hnoNul, hfmtBound, hnoErr, hvalid, houtBd⟩ => ?_)
  let res := evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt 0 va acc 0 steps
  refine reaches_pre ?_ (reaches_stackBelow_ge (sp := rb.sp) (cap := rem)
    (P := ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
          vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
          res.2.2.2.2.1 ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc)
    fun hspBound => ?_)
  · sep_perm
  have hremEq : rem = (rem - 224) + 0xe0 := by omega
  rw [hremEq]
  refine Reaches.conseq ?_ ?_
    (printfCore_pass2_reaches_ok (R := emp) (dqFmt := dqFmt) hctx hPl.1 hPl.2 callees
      (rem := rem - 224) (by omega) hspAlign (by omega) hx0 hx1 hx2 hfNe hapAlign
      hnoNul hfmtBound hnoErr hvalid houtBd)
  · sep_perm
  · intro _
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun _ => ?_)
    exact Entails.trans (pure_and_entails (Entails.refl _)) (by sep_perm)

/-- Top-level `AbiCallOk` theorem for `printf_core` Pass 2 (`f ≠ NULL`). -/
theorem printfCore_pass2_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreCodeCtx pl)
    (hPl : PrintfCorePlacement pl)
    (f fmtPtr ap : BitVec 64) (dqFmt : Dfrac) (fmt : List (BitVec 8))
    (va : VaListState) (flags : BitVec 32) (acc : List (BitVec 8))
    (callees : PrintfCoreCallees onExit pl ctx
      (printfCorePadAddr pl) (printfCorePopArgAddr pl) (printfCoreFmtFpAddr pl) f)
    (steps : List Pass2Step) :
    AbiCallOk onExit (printfCoreEntryAddr pl) ctx
      (printfCorePass2Spec f fmtPtr ap dqFmt fmt va flags acc callees.sink.rest
        callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred steps
        callees.sink.fwritexStk callees.sink.padStk callees.strnlenStk callees.fmtFpStk) := by
  intro rb0 cap hsp hcap
  have h := printfCore_pass2_bounded_abi_ok hctx hPl f fmtPtr ap dqFmt fmt va flags acc callees.toBounded steps rb0 cap hsp hcap
  refine Reaches.mono_pre ?_ h
  dsimp only [printfCorePass2Spec, printfCorePass2BoundedSpec, PrintfCoreCallees.toBounded, PrintfOutSink.toBounded]
  refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
  refine pure_sepConj_elim_left fun hP => ?_
  have hp' : rb0.x0 = f ∧ rb0.x1 = fmtPtr ∧ rb0.x2 = ap ∧ f ≠ 0#64 ∧ ap.toNat % 8 = 0 ∧
      0#8 ∉ fmt ∧ fmt.length < 2 ^ 31 ∧ (flags &&& 0x20#32) = 0#32 ∧
      (evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt 0 va acc 0 steps).2.2.2.2.2 ∧
      outBoundOk none (evalPass2Steps callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred fmt 0 va acc 0 steps).2.2.1.length :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.2.2, outBoundOk_none _⟩
  exact by sep_cancel

/-- Existential interface bundling `printf_core`'s code context and Pass 1 / Pass 2 contracts. -/
structure PrintfCoreIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  codeCtx : SepProp
  instPers : SepPersistent codeCtx
  entryAddr : BitVec 64
  padAddr : BitVec 64
  popArgAddr : BitVec 64
  fmtFpAddr : BitVec 64
  pass1_ok : ∀ {ctx : SepProp} [SepPersistent ctx], (ctx ⊢ codeCtx) →
    ∀ (fmtPtr : BitVec 64) (dqFmt : Dfrac) (fmt : List (BitVec 8)),
      AbiCallOk onExit entryAddr ctx (printfCorePass1Spec fmtPtr dqFmt fmt)
  pass1_fail_ok : ∀ {ctx : SepProp} [SepPersistent ctx], (ctx ⊢ codeCtx) →
    ∀ (fmtPtr errnoPtr : BitVec 64) (dqFmt : Dfrac) (fmt : List (BitVec 8))
      (oldErrno : BitVec 32) (errnoStk : Nat),
      AbiCallOk onExit (pl.symAddr "___errno_location") ctx (errnoLocCallSpec errnoPtr errnoStk) →
      AbiCallOk onExit entryAddr ctx
        (printfCorePass1FailSpec fmtPtr errnoPtr dqFmt fmt oldErrno errnoStk)
  pass2_ok : ∀ {ctx : SepProp} [SepPersistent ctx], (ctx ⊢ codeCtx) →
    ∀ (f fmtPtr ap : BitVec 64) (dqFmt : Dfrac) (fmt : List (BitVec 8))
      (va : VaListState) (flags : BitVec 32) (acc : List (BitVec 8))
      (callees : PrintfCoreCallees onExit pl ctx padAddr popArgAddr fmtFpAddr f)
      (steps : List Pass2Step),
      AbiCallOk onExit entryAddr ctx
        (printfCorePass2Spec f fmtPtr ap dqFmt fmt va flags acc callees.sink.rest
          callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred steps
          callees.sink.fwritexStk callees.sink.padStk callees.strnlenStk callees.fmtFpStk)
  pass2_bounded_ok : ∀ {ctx : SepProp} [SepPersistent ctx], (ctx ⊢ codeCtx) →
    ∀ (f fmtPtr ap : BitVec 64) (dqFmt : Dfrac) (fmt : List (BitVec 8))
      (va : VaListState) (flags : BitVec 32) (acc : List (BitVec 8))
      (callees : PrintfCoreCalleesBounded onExit pl ctx padAddr popArgAddr fmtFpAddr f)
      (steps : List Pass2Step),
      AbiCallOk onExit entryAddr ctx
        (printfCorePass2BoundedSpec f fmtPtr ap dqFmt fmt va flags acc callees.sink.rest
          callees.sink.outBound callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred steps
          callees.sink.fwritexStk callees.sink.padStk callees.strnlenStk callees.fmtFpStk)

/-- Construct the existential `PrintfCoreIface` for any placement satisfying `PrintfCorePlacement`. -/
def mkPrintfCoreIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : PrintfCorePlacement pl) : PrintfCoreIface onExit pl where
  codeCtx := printfCoreCodeCtx pl
  instPers := instSepPersistentPrintfCoreCodeCtx pl
  entryAddr := printfCoreEntryAddr pl
  padAddr := printfCorePadAddr pl
  popArgAddr := printfCorePopArgAddr pl
  fmtFpAddr := printfCoreFmtFpAddr pl
  pass1_ok hctx := printfCore_pass1_abi_ok hctx
  pass1_fail_ok hctx fmtPtr errnoPtr dqFmt fmt oldErrno errnoStk herrno :=
    printfCore_pass1_fail_abi_ok hctx hPl fmtPtr errnoPtr dqFmt fmt oldErrno errnoStk herrno
  pass2_ok hctx f fmtPtr ap dqFmt fmt va flags acc callees steps :=
    printfCore_pass2_abi_ok hctx hPl f fmtPtr ap dqFmt fmt va flags acc callees steps
  pass2_bounded_ok hctx f fmtPtr ap dqFmt fmt va flags acc callees steps :=
    printfCore_pass2_bounded_abi_ok hctx hPl f fmtPtr ap dqFmt fmt va flags acc callees steps

end VerifiedLibraries.MuslRust.PrintfEngine
