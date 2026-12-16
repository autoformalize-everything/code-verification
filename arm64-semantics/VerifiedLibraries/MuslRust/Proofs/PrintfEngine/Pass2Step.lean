/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Plan
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Atoms
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.IntTail
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParseFormat
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParseDfa
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParseWidth
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParsePrecContract
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.FormatIntLoops
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.FormatIntArms
import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.FormatStrFloat

/-!
# Single Pass-2 Conversion Specifier Step (`PrintfEngine.Pass2Step`)

- **Layer / Role**: Untrusted machine-code proof leaf (`Role::Proof`, zero TCB cost).
- **Purpose**: Composes flag/width/precision/DFA parsing, `pop_arg` argument fetching
  (`+0410` → `+043c`), jump-table dispatch (`+043c`), and all 8 conversion arms
  (`%x/%X`, `%p`, `%o`, `%d/%i`, `%u`, `%c`, `%s`, `%e/%E/%f/%F/%g/%G/%a/%A`)
  into a single Pass-2 conversion step lemma `pass2_conv_step_ok` (`+00e0` → `+009c`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pure BitVec, List, & Separation-Logic Helpers -/

private theorem getD_fmt_eq {fmt : List (BitVec 8)} {i : Nat} (hi : i < (fmt ++ [0#8]).length) :
    (fmt ++ [0#8]).getD i 0#8 = (fmt ++ [0#8])[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem startsWithPosArg_eq_pure (bs : List (BitVec 8)) :
    startsWithPosArg bs = startsWithPosArgPure bs := by
  cases bs with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t' =>
      unfold startsWithPosArg startsWithPosArgPure
      by_cases hb : b = 0x24#8
      · subst hb; rfl
      · simp [hb]

private theorem getLsbD31_eq_toInt_neg (w : BitVec 32) :
    w.getLsbD 31 = decide (w.toInt < 0) := by bv_solve

private theorem rawW_ne_intMin {w : BitVec 32}
    (h : (if w.toInt < 0 then (-w).toNat else w.toNat) < 2 ^ 31) :
    w ≠ 0x80000000#32 := by
  intro heq; subst heq; revert h; decide

private theorem normalizeFlags_no_both (fl : BitVec 32) :
    (normalizeFlags fl &&& FLAG_LEFT_ADJ) = 0#32 ∨
    (normalizeFlags fl &&& FLAG_ZERO_PAD) = 0#32 := by
  unfold normalizeFlags FLAG_LEFT_ADJ FLAG_ZERO_PAD
  by_cases h : (fl &&& 0x2000#32) = 0#32
  · left; simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  · right; simp only [bne_iff_ne, ne_eq, h, not_false_eq_true, ↓reduceIte]; bv_solve

private theorem normalizeFlags_alt_no_both (fl : BitVec 32) :
    ((normalizeFlags fl ||| FLAG_ALT_FORM) &&& FLAG_LEFT_ADJ) = 0#32 ∨
    ((normalizeFlags fl ||| FLAG_ALT_FORM) &&& FLAG_ZERO_PAD) = 0#32 := by
  rcases normalizeFlags_no_both fl with h | h
  · left; unfold FLAG_LEFT_ADJ at h ⊢; unfold FLAG_ALT_FORM; bv_solve
  · right; unfold FLAG_ZERO_PAD at h ⊢; unfold FLAG_ALT_FORM; bv_solve

private theorem parseStateDfa_last_char (fmt : List (BitVec 8)) :
    ∀ (bs : List (BitVec 8)) (idx ps psOut : Nat) (st : BitVec 32) (convChar : BitVec 8)
      (rest : List (BitVec 8)),
      idx ≤ fmt.length → bs = fmt.drop idx →
      parseStateDfa ps bs = some (psOut, st, convChar, rest) →
      rest.length < bs.length ∧
      let endIdx := idx + (bs.length - rest.length)
      0 < endIdx ∧ endIdx ≤ fmt.length ∧
      ∃ h : endIdx - 1 < fmt.length, fmt[endIdx - 1]'h = convChar := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; simp [parseStateDfa] at h
  | cons c bs' ih =>
    intro idx ps psOut st convChar rest hidx hdrop hdfa
    have hlt : idx < fmt.length := by
      have hlen : (fmt.drop idx).length = (c :: bs').length := by rw [← hdrop]
      rw [List.length_drop] at hlen; simp at hlen; omega
    have hcEq : fmt[idx]'hlt = c := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [← hdrop] at h1; exact (List.cons.inj h1).1.symm
    have hdrop' : bs' = fmt.drop (idx + 1) := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [← hdrop] at h1; exact (List.cons.inj h1).2
    unfold parseStateDfa at hdfa
    dsimp only at hdfa
    split at hdfa
    · split at hdfa
      · rcases ih (idx + 1) (muslStateTrans ps c).toNat psOut st convChar rest (by omega) hdrop' hdfa with
          ⟨hrestLt, hpos, hle, hltEnd, hch⟩
        have hlenEq : idx + ((c :: bs').length - rest.length) = idx + 1 + (bs'.length - rest.length) := by
          simp only [List.length_cons]; omega
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        simpa only [hlenEq] using And.intro hpos (And.intro hle ⟨hltEnd, hch⟩)
      · split at hdfa
        · cases hdfa
        · cases hdfa
          refine ⟨by simp, by simp only [List.length_cons]; omega,
            by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ?_⟩
          have heq : idx + ((c :: bs').length - bs'.length) - 1 = idx := by
            simp only [List.length_cons]; omega
          simp only [heq, hcEq]
    · cases hdfa

private theorem reclaim_scratch_popArg (sp : BitVec 64) (w12 w11 w10 : BitVec 32) :
    ptsTo (sp + 0x70#64) .full (AsmCore.leBytes32 w12) ∗ ptsToUninit (sp + 0x74#64) 4 ∗
    ptsTo (sp + 0x88#64) .full (AsmCore.leBytes32 w11) ∗ ptsToUninit (sp + 0x8c#64) 4 ∗
    ptsTo (sp + 0x94#64) .full (AsmCore.leBytes32 w10) ∗ ptsToUninit (sp + 0x98#64) 0x18 ⊢
      |==> printfCoreScratch sp := by
  unfold printfCoreScratch
  have h1 := ptsTo_reclaim_len (a := sp + 0x70#64) (bs := AsmCore.leBytes32 w12) (len := 4) (by simp)
  have h2 := ptsTo_reclaim_len (a := sp + 0x88#64) (bs := AsmCore.leBytes32 w11) (len := 4) (by simp)
  have h3 := ptsTo_reclaim_len (a := sp + 0x94#64) (bs := AsmCore.leBytes32 w10) (len := 4) (by simp)
  have ha := bupd_pair h1 (bupd_intro (ptsToUninit (sp + 0x74#64) 4))
  have hb := bupd_pair h2 (bupd_intro (ptsToUninit (sp + 0x8c#64) 4))
  have hc := bupd_pair h3 (bupd_intro (ptsToUninit (sp + 0x98#64) 0x18))
  have hall := bupd_pair ha (bupd_pair hb hc)
  refine Entails.trans (by sep_perm) (Entails.trans hall (bupd_mono ?_))
  have h70 : sp + 0x70#64 + BitVec.ofNat 64 4 = sp + 0x74#64 := by bv_solve
  have h88 : sp + 0x88#64 + BitVec.ofNat 64 4 = sp + 0x8c#64 := by bv_solve
  have h94 : sp + 0x94#64 + BitVec.ofNat 64 4 = sp + 0x98#64 := by bv_solve
  rw [ptsToUninit_merge_eq (tot := 8) h70 rfl (by omega)]
  rw [ptsToUninit_merge_eq (tot := 8) h88 rfl (by omega)]
  rw [ptsToUninit_merge_eq (tot := 0x1c) h94 rfl (by omega)]
  exact Entails.refl _

private theorem reclaim_arg_u64 (sp : BitVec 64) (v : BitVec 64) :
    ptsTo (sp + 0xb0#64) .full (AsmCore.leBytes64 v) ∗ ptsToUninit (sp + 0xb8#64) 8 ⊢
      |==> ptsToUninit (sp + 0xb0#64) 0x10 := by
  have h1 := ptsTo_reclaim_len (a := sp + 0xb0#64) (bs := AsmCore.leBytes64 v) (len := 8) (by simp)
  have hall := bupd_pair h1 (bupd_intro (ptsToUninit (sp + 0xb8#64) 8))
  refine Entails.trans hall (bupd_mono ?_)
  have hb8 : sp + 0xb0#64 + BitVec.ofNat 64 8 = sp + 0xb8#64 := by bv_solve
  rw [ptsToUninit_merge_eq (tot := 0x10) hb8 rfl (by omega)]
  exact Entails.refl _

private theorem reclaim_arg_f128 (sp : BitVec 64) (v : BitVec 128) :
    ptsTo (sp + 0xb0#64) .full (AsmCore.leBytes128 v) ⊢
      |==> ptsToUninit (sp + 0xb0#64) 0x10 :=
  ptsTo_reclaim_len (a := sp + 0xb0#64) (bs := AsmCore.leBytes128 v) (len := 16) (by simp)

private theorem split_scratch_popArg (sp : BitVec 64) :
    printfCoreScratch sp =
      (ptsToUninit (sp + 0x70#64) 4 ∗ ptsToUninit (sp + 0x74#64) 4) ∗
      (ptsToUninit (sp + 0x88#64) 4 ∗ ptsToUninit (sp + 0x8c#64) 4) ∗
      (ptsToUninit (sp + 0x94#64) 4 ∗ ptsToUninit (sp + 0x98#64) 0x18) := by
  unfold printfCoreScratch
  have h1 := ptsToUninit_split (sp + 0x70#64) 4 4 (by omega)
  have h2 := ptsToUninit_split (sp + 0x88#64) 4 4 (by omega)
  have h3 := ptsToUninit_split (sp + 0x94#64) 4 0x18 (by omega)
  have ha1 : sp + 0x70#64 + BitVec.ofNat 64 4 = sp + 0x74#64 := by bv_solve
  have ha2 : sp + 0x88#64 + BitVec.ofNat 64 4 = sp + 0x8c#64 := by bv_solve
  have ha3 : sp + 0x94#64 + BitVec.ofNat 64 4 = sp + 0x98#64 := by bv_solve
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  rw [h1, h2, h3]

private theorem split_arg_u64 (sp : BitVec 64) :
    ptsToUninit (sp + 0xb0#64) 0x10 =
      ptsToUninit (sp + 0xb0#64) 8 ∗ ptsToUninit (sp + 0xb8#64) 8 := by
  have h := ptsToUninit_split (sp + 0xb0#64) 8 8 (by omega)
  have ha : sp + 0xb0#64 + BitVec.ofNat 64 8 = sp + 0xb8#64 := by bv_solve
  simpa [ha] using h

private theorem popArg_sizes_int {st : BitVec 32} (hlo : 9#32 ≤ st) (hhi : st ≤ 24#32) :
    popArgWriteSize st = 8 ∧ popArgReadSize st ≠ 0 := by
  unfold popArgWriteSize popArgReadSize
  have hnotFp : (st == 25#32 || st == 26#32) = false := by bv_solve
  have hrange : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
  simp only [hnotFp, Bool.false_eq_true, ↓reduceIte, hrange, true_and]
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  exfalso; rename_i h1 h2 h3 h4; bv_solve

private theorem popArg_sizes_fp {st : BitVec 32} (hfp : st = 25#32 ∨ st = 26#32) :
    popArgWriteSize st = 16 ∧ popArgReadSize st ≠ 0 := by
  rcases hfp with rfl | rfl <;> decide

private def popArgNonEmptySpec (f64ToF128 : BitVec 64 → BitVec 128)
    (argPtr ap stackPtr grTop vrTop : BitVec 64)
    (ty grOffs vrOffs : BitVec 32) (dqSrc : Dfrac)
    (oldArg rawBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre rb :=
    let step := popArgVaStep ty stackPtr grTop vrTop grOffs vrOffs
    ⌜rb.x0 = argPtr ∧ rb.x1.truncate 32 = ty ∧ rb.x2 = ap ∧
      oldArg.length = popArgWriteSize ty ∧ rawBs.length = popArgReadSize ty⌝ ∗
    vaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
    ptsTo argPtr .full oldArg ∗
    ptsTo step.1 dqSrc rawBs
  post _ _ :=
    let step := popArgVaStep ty stackPtr grTop vrTop grOffs vrOffs
    vaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
    ptsTo argPtr .full (popArgEncode f64ToF128 ty rawBs) ∗
    ptsTo step.1 dqSrc rawBs

private theorem popArgNonEmpty_ok {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {f64ToF128 : BitVec 64 → BitVec 128}
    {argPtr ap stackPtr grTop vrTop : BitVec 64}
    {ty grOffs vrOffs : BitVec 32} {dqSrc : Dfrac} {oldArg rawBs : List (BitVec 8)}
    (hws : popArgWriteSize ty ≠ 0) (hrs : popArgReadSize ty ≠ 0)
    (h : AbiCallOk onExit addr ctx
      (popArgCallSpec f64ToF128 argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs)) :
    AbiCallOk onExit addr ctx
      (popArgNonEmptySpec f64ToF128 argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs) := by
  intro rb rem hspAlign hrem
  refine Reaches.conseq ?_ ?_ (h rb rem hspAlign hrem)
  · dsimp only [popArgNonEmptySpec, popArgCallSpec]; simp only [hws, hrs, ↓reduceIte]; exact Entails.refl _
  · intro _
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun _ => ?_)
    dsimp only [popArgNonEmptySpec, popArgCallSpec]; simp only [hws, hrs, ↓reduceIte]; exact Entails.refl _

/-! ## 2. `pop_arg` Invocation (`+0410` → `+043c`) -/

/-- Execute `+0410..+04c0`: checks `st ≠ 27`, `arg_pos < 0`, `f ≠ 0`, spills `w12/w11/w10`,
    calls `callees.popArg_ok` on `[sp + 0xb0]`, restores `w12/w11/w10`, and jumps to `+043c`. -/
private theorem popArg_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f ap : BitVec 64} {va : VaListState} {st : BitVec 32}
    {dqArg : Dfrac} {rawArg : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (callees : PrintfCoreCalleesBounded onExit pl ctx (padPart0Addr pl) (popArgAddr pl) (fmtFpAddr pl) f)
    {rb : MachineRegs} {rem : Nat}
    (hfNe : f ≠ 0#64)
    (hrem : 48 ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hstRange : (9#32 ≤ st ∧ st ≤ 24#32) ∨ (st = 25#32 ∨ st = 26#32))
    (hrawLen : rawArg.length = popArgReadSize st)
    (hw1 : rb.x1.truncate 32 = st)
    (hw2 : rb.x2.truncate 32 = 0xffffffff#32)
    (hx24 : rb.x24 = f)
    (hcont : ∀ rb' : MachineRegs,
      let step := va.step st
      let argMem :=
        if 9#32 ≤ st && st ≤ 24#32 then
          ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 (decodePopArgU64 st rawArg)) ∗
          ptsToUninit (rb.sp + 0xb8#64) 8
        else
          ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes128 (decodePopArgF128 callees.f64ToF128 st rawArg))
      rb'.sp = rb.sp →
      rb'.x11.truncate 32 = rb.x11.truncate 32 →
      rb'.x12.truncate 32 = rb.x12.truncate 32 →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = f → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
      rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x43c#64)
        (ctx ∗ regsOwn rb' ∗
         ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
         printfCoreScratch rb.sp ∗ argMem ∗
         vaListPtsTo ap .full step.2.stackPtr step.2.grTop step.2.vrTop step.2.grOffs step.2.vrOffs ∗
         ptsTo step.1 dqArg rawArg ∗ StackBelow rb.sp rem ∗ R) post) :
    let step := va.step st
    Reaches onExit (printfCoreAddr pl + 0x410#64)
      (ctx ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
       printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xb0#64) 0x10 ∗
       vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
       ptsTo step.1 dqArg rawArg ∗ StackBelow rb.sp rem ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hven : pl.veneerAt printf_coreAtom.id 0x4b0 = none :=
    veneer_none_at hPl 0x4b0 (by decide)
  have hstNe27 : st ≠ 27#32 := by rcases hstRange with ⟨h1, h2⟩ | rfl | rfl <;> bv_solve
  have hstep1 : (va.step st).1 = (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).1 := rfl
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x414
  sym_branch hbr27
  · exfalso; rw [hw1] at hbr27; exact hstNe27 (beq_iff_eq.mp hbr27)
  · sym_branch hbrPos
    · sym_branch hbrF0
      · exfalso; rw [hx24] at hbrF0; exact hfNe (beq_iff_eq.mp hbrF0)
      · rw [split_scratch_popArg rb.sp]
        sym_steps to 0x4b0
        rcases hstRange with ⟨hlo, hhi⟩ | hfp
        · have ⟨hws, hrs⟩ := popArg_sizes_int hlo hhi
          have hcond : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
          rw [split_arg_u64 rb.sp]
          refine reaches_pre (by sep_perm)
            (Reaches.materialize_uninit (addr := rb.sp + 0xb0#64) (len := 8) ?_)
          intro oldArg holdLen
          have hpop := popArgNonEmpty_ok (by omega : popArgWriteSize st ≠ 0) hrs
            (callees.popArg_ok (rb.sp + 0xb0#64) ap va.stackPtr va.grTop va.vrTop
              st va.grOffs va.vrOffs dqArg oldArg rawArg)
          unfold popArgAddr at hpop
          sym_call hpop
          sym_steps to 0x43c
          sym_bind_regs rb1
          have hsimd1 : SimdCalleeSavedEq rb rb1 :=
            ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
          have hw11_1 : rb1.x11.truncate 32 = rb.x11.truncate 32 := by dsimp only [rb1]; exact zext64_trunc32_eq _
          have hw12_1 : rb1.x12.truncate 32 = rb.x12.truncate 32 := by dsimp only [rb1]; exact zext64_trunc32_eq _
          have hpost0 := hcont rb1 rfl hw11_1 hw12_1 rfl rfl rfl rfl rfl hx24 rfl rfl rfl rfl rfl hsimd1
          simp only [hcond, ↓reduceIte, VaListState.step] at hpost0
          rw [popArgEncode_int_eq _ _ _ hlo hhi]
          refine reaches_pre (by sep_perm)
            (reaches_bupd_sub
              (R := ctx ∗ regsOwn rb1 ∗ CodeAtomLoaded printf_coreAtom pl ∗
                    ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
                    ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 (decodePopArgU64 st rawArg)) ∗
                    ptsToUninit (rb.sp + 0xb8#64) 8 ∗
                    vaListPtsTo ap .full (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).2.1
                      va.grTop va.vrTop
                      (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).2.2.1
                      (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).2.2.2 ∗
                    ptsTo (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).1 dqArg rawArg ∗
                    StackBelow rb.sp rem ∗ R)
              (reclaim_scratch_popArg rb.sp (rb.x12.truncate 32) (rb.x11.truncate 32) (rb.x10.truncate 32))
              (reaches_pre (by sep_cancel) hpost0))
        · have ⟨hws, hrs⟩ := popArg_sizes_fp hfp
          have hcond : (9#32 ≤ st && st ≤ 24#32) = false := by rcases hfp with rfl | rfl <;> decide
          refine reaches_pre (by sep_perm)
            (Reaches.materialize_uninit (addr := rb.sp + 0xb0#64) (len := 16) ?_)
          intro oldArg holdLen
          have hpop := popArgNonEmpty_ok (by omega : popArgWriteSize st ≠ 0) hrs
            (callees.popArg_ok (rb.sp + 0xb0#64) ap va.stackPtr va.grTop va.vrTop
              st va.grOffs va.vrOffs dqArg oldArg rawArg)
          unfold popArgAddr at hpop
          sym_call hpop
          sym_steps to 0x43c
          sym_bind_regs rb1
          have hsimd1 : SimdCalleeSavedEq rb rb1 :=
            ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
          have hw11_1 : rb1.x11.truncate 32 = rb.x11.truncate 32 := by dsimp only [rb1]; exact zext64_trunc32_eq _
          have hw12_1 : rb1.x12.truncate 32 = rb.x12.truncate 32 := by dsimp only [rb1]; exact zext64_trunc32_eq _
          have hpost0 := hcont rb1 rfl hw11_1 hw12_1 rfl rfl rfl rfl rfl hx24 rfl rfl rfl rfl rfl hsimd1
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, VaListState.step] at hpost0
          rw [popArgEncode_fp_eq _ _ _ hfp]
          refine reaches_pre (by sep_perm)
            (reaches_bupd_sub
              (R := ctx ∗ regsOwn rb1 ∗ CodeAtomLoaded printf_coreAtom pl ∗
                    ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
                    ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes128 (decodePopArgF128 callees.f64ToF128 st rawArg)) ∗
                    vaListPtsTo ap .full (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).2.1
                      va.grTop va.vrTop
                      (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).2.2.1
                      (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).2.2.2 ∗
                    ptsTo (popArgVaStep st va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs).1 dqArg rawArg ∗
                    StackBelow rb.sp rem ∗ R)
              (reclaim_scratch_popArg rb.sp (rb.x12.truncate 32) (rb.x11.truncate 32) (rb.x10.truncate 32))
              (reaches_pre (by sep_cancel) hpost0))
    · exfalso
      have h1 : rb.x2.getLsbD 31 = (rb.x2.truncate 32).getLsbD 31 := by bv_solve
      rw [h1, hw2] at hbrPos; revert hbrPos; decide

/-! ## 3. Conversion-Arm Dispatch (`+043c` → `+009c`) -/

/-- Dispatch at `+043c` across all 8 `Pass2ConvKind` arms, producing `out` bytes and returning
    to `+009c` with `w10 = out.length` and `[sp+0xb0..0xc0)` reclaimed to uninit. -/
private theorem pass2_arm_dispatch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt rawArg : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (hnullBounds : 1 ≤ (nullStrAddr pl).toNat ∧ (nullStrAddr pl).toNat + 7 ≤ 2 ^ 64)
    (callees : PrintfCoreCalleesBounded onExit pl ctx (padPart0Addr pl) (popArgAddr pl) (fmtFpAddr pl) f)
    {rb : MachineRegs} {rem endIdx ps w cnt : Nat}
    {st fl p flags : BitVec 32} {xp : Bool} {kind : Pass2ConvKind}
    {acc : List (BitVec 8)}
    (hrem : max callees.sink.fwritexStk (max callees.sink.padStk (max callees.strnlenStk callees.fmtFpStk)) ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hendPos : 0 < endIdx) (hendLe : endIdx ≤ fmt.length) (hps : ps < 8)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (hxpPrec : xp = true → 0 ≤ p.toInt)
    (hwBound : w < 2 ^ 31)
    (hokArm : (evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st
      (adjustConvChar ps (fmt[endIdx - 1]'(by omega))) (normalizeFlags fl) w p xp cnt rawArg kind).2.2)
    (houtBd : outBoundOk callees.sink.outBound (acc.length +
      (evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st
        (adjustConvChar ps (fmt[endIdx - 1]'(by omega))) (normalizeFlags fl) w p xp cnt rawArg kind).1.length))
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 endIdx)
    (hw11 : rb.x11.truncate 32 = BitVec.ofNat 32 ps)
    (hw12 : rb.x12.truncate 32 = if xp then 1#32 else 0#32)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw27 : rb.x27.truncate 32 = p)
    (hcont : ∀ rb' : MachineRegs,
      let t := adjustConvChar ps (fmt[endIdx - 1]'(by omega))
      let armRes := evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st t
        (normalizeFlags fl) w p xp cnt rawArg kind
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 endIdx →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 armRes.1.length →
      cnt + armRes.1.length ≤ 0x7fffffff →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsToUninit (rb.sp + 0xb0#64) 0x10 ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ armRes.2.1 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest (acc ++ armRes.1) ∗
         StackBelow rb.sp rem ∗ R) post) :
    let t := adjustConvChar ps (fmt[endIdx - 1]'(by omega))
    let armRes := evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st t
      (normalizeFlags fl) w p xp cnt rawArg kind
    let argMem :=
      if 9#32 ≤ st && st ≤ 24#32 then
        ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 (decodePopArgU64 st rawArg)) ∗
        ptsToUninit (rb.sp + 0xb8#64) 8
      else
        ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes128 (decodePopArgF128 callees.f64ToF128 st rawArg))
    Reaches onExit (printfCoreAddr pl + 0x43c#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗ argMem ∗
       ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ armRes.2.1 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  generalize htEq : adjustConvChar ps (fmt[endIdx - 1]'(by omega)) = t at hokArm houtBd hcont ⊢
  have htRange : 0x41#8 ≤ t ∧ t ≤ 0x78#8 := by
    cases kind <;> dsimp only [evalConvArm] at hokArm
    · rcases hokArm.2.1 with h | h <;> (rw [h]; decide)
    · rw [hokArm.2.1]; decide
    · rw [hokArm.2.1]; decide
    · rcases hokArm.2.1 with h | h <;> (rw [h]; decide)
    · rw [hokArm.2.1]; decide
    · rw [hokArm.2.1]; decide
    · rw [hokArm.2.1]; decide
    · rcases hokArm.2.1 with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
  let Rdisp :=
    printfCoreScratch rb.sp ∗
    (if 9#32 ≤ st && st ≤ 24#32 then
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes64 (decodePopArgU64 st rawArg)) ∗
       ptsToUninit (rb.sp + 0xb8#64) 8
     else
       ptsTo (rb.sp + 0xb0#64) .full (AsmCore.leBytes128 (decodePopArgF128 callees.f64ToF128 st rawArg))) ∗
    ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
    (evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st t
      (normalizeFlags fl) w p xp cnt rawArg kind).2.1 ∗
    callees.sink.rest acc ∗ StackBelow rb.sp rem ∗ R
  refine reaches_pre (by dsimp only [Rdisp]; sep_perm)
    (printfCore_dispatch_ok (R := Rdisp) (dqFmt := dqFmt) hctx hendPos hendLe hps hnoErr
      (by rw [htEq]; exact htRange) hx19 hw11 hx24 hw25 ?_)
  intro rb1; dsimp only
  rw [htEq]
  intro hsp1 hw4_1 _ hx12_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hw25_1 hx26_1 hx27_1 _ hx29_1 hsimd1
  have hremSink : max callees.sink.fwritexStk callees.sink.padStk ≤ rem := by omega
  cases kind with
  | hex =>
    dsimp only [evalConvArm] at hokArm houtBd hcont ⊢
    rcases hokArm with ⟨⟨hlo, hhi⟩, ht, hprefEff, hroom⟩
    have hcond : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
    have hjmp : printfCoreJumpOffset t = 0x4dc#64 := by rcases ht with h | h <;> (rw [h]; rfl)
    rw [hjmp]
    let argVal := decodePopArgU64 st rawArg
    have hlenOut : (formatHexSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp t argVal).length =
        max w ((if argVal != 0#64 && (normalizeFlags fl &&& FLAG_ALT_FORM) != 0#32 then 2 else 0) +
          intEffectivePrec argVal p (fmtHexDigits argVal (t &&& 0x20#8)).length) := by
      unfold formatHexSpec
      rw [formatIntCommon_length _ _ _ _ _ _ _ (normalizeFlags_no_both fl) hwBound
        (by dsimp only [argVal]; split at hprefEff <;> omega)]
      have hpl : (if (argVal != 0#64 && (normalizeFlags fl &&& FLAG_ALT_FORM) != 0#32) = true then
          (if t == 0x58#8 then [0x30#8, 0x58#8] else [0x30#8, 0x78#8]) else []).length =
          (if (argVal != 0#64 && (normalizeFlags fl &&& FLAG_ALT_FORM) != 0#32) = true then 2 else 0) := by
        split
        · split <;> rfl
        · rfl
      rw [hpl]; rfl
    let Rarm := ptsToUninit (rb.sp + 0xb8#64) 8 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
    refine reaches_pre (by dsimp only [Rdisp, Rarm, argVal]; simp only [hcond, ↓reduceIte, hsp1]; sep_perm)
      (formatHex_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (argVal := argVal)
        hctx hPl callees.sink ht hremSink (hsp1.symm ▸ hspAlign) hw4_1 (by rw [hx12_1]; exact hw12)
        (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
        (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) hxpPrec hwBound ⟨hprefEff, hroom⟩ hnoErr
        (by dsimp only; rw [← hlenOut]; exact houtBd) ?_)
    intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
    rw [hsp1] at hsp2 ⊢
    refine reaches_pre (by dsimp only [Rarm]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
              ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              callees.sink.rest (acc ++ formatHexSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp t argVal) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_arg_u64 rb.sp argVal)
        (reaches_pre (by sep_cancel)
          (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
            hx24_2 (hx29_2.trans hx29_1) (by rw [hlenOut]; exact hw10_2) (by rw [hlenOut]; exact hroom)
            (simdCalleeSavedEq_trans hsimd1 hsimd2))))
  | ptr =>
    dsimp only [evalConvArm] at hokArm houtBd hcont ⊢
    rcases hokArm with ⟨⟨hlo, hhi⟩, ht, hprefEff, hroom⟩
    have hcond : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
    have hjmp : printfCoreJumpOffset t = 0x574#64 := by rw [ht]; rfl
    rw [hjmp]
    let argVal := decodePopArgU64 st rawArg
    let p' := if 16#32 ≤ p then p else 16#32
    have hlenOut : (formatPtrSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp argVal).length =
        max w ((if argVal != 0#64 then 2 else 0) + intEffectivePrec argVal p' (fmtHexDigits argVal 0x20#8).length) := by
      unfold formatPtrSpec formatHexSpec
      have h32 : (0x78#8 &&& 0x20#8) = 0x20#8 := by decide
      rw [h32]
      rw [formatIntCommon_length _ _ _ _ _ _ _ (normalizeFlags_alt_no_both fl) hwBound
        (by dsimp only [argVal, p']; split at hprefEff <;> omega)]
      have halt : (((normalizeFlags fl ||| FLAG_ALT_FORM) &&& FLAG_ALT_FORM) != 0#32) = true := by
        unfold FLAG_ALT_FORM; bv_solve
      have hpl : (if (argVal != 0#64 && ((normalizeFlags fl ||| FLAG_ALT_FORM) &&& FLAG_ALT_FORM) != 0#32) = true then
          (if 0x78#8 == 0x58#8 then [0x30#8, 0x58#8] else [0x30#8, 0x78#8]) else []).length =
          (if (argVal != 0#64) = true then 2 else 0) := by
        rw [halt, Bool.and_true]; split <;> rfl
      rw [hpl]; rfl
    let Rarm := ptsToUninit (rb.sp + 0xb8#64) 8 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
    refine reaches_pre (by dsimp only [Rdisp, Rarm, argVal]; simp only [hcond, ↓reduceIte, hsp1]; sep_perm)
      (formatPtr_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (argVal := argVal)
        hctx hPl callees.sink hremSink (hsp1.symm ▸ hspAlign) (by rw [hx12_1]; exact hw12)
        (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
        (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) hxpPrec hwBound ⟨hprefEff, hroom⟩ hnoErr
        (by dsimp only; rw [← hlenOut]; exact houtBd) ?_)
    intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
    rw [hsp1] at hsp2 ⊢
    refine reaches_pre (by dsimp only [Rarm]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
              ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              callees.sink.rest (acc ++ formatPtrSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp argVal) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_arg_u64 rb.sp argVal)
        (reaches_pre (by sep_cancel)
          (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
            hx24_2 (hx29_2.trans hx29_1) (by rw [hlenOut]; exact hw10_2) (by rw [hlenOut]; exact hroom)
            (simdCalleeSavedEq_trans hsimd1 hsimd2))))
  | oct =>
    dsimp only [evalConvArm] at hokArm houtBd hcont ⊢
    rcases hokArm with ⟨⟨hlo, hhi⟩, ht, hpEffLt, hroom⟩
    have hcond : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
    have hjmp : printfCoreJumpOffset t = 0x5c8#64 := by rw [ht]; rfl
    rw [hjmp]
    let argVal := decodePopArgU64 st rawArg
    let bodyBs := fmtOctDigits argVal
    let p' := if (normalizeFlags fl &&& FLAG_ALT_FORM) != 0#32 && !(Int.ofNat bodyBs.length < p.toInt) then
                BitVec.ofNat 32 (bodyBs.length + 1) else p
    have hlenOut : (formatOctSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp argVal).length =
        max w (intEffectivePrec argVal p' bodyBs.length) := by
      unfold formatOctSpec
      rw [formatIntCommon_length _ _ _ _ _ _ _ (normalizeFlags_no_both fl) hwBound hpEffLt]
      rw [List.length_nil, Nat.zero_add]; rfl
    let Rarm := ptsToUninit (rb.sp + 0xb8#64) 8 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
    refine reaches_pre (by dsimp only [Rdisp, Rarm, argVal]; simp only [hcond, ↓reduceIte, hsp1]; sep_perm)
      (formatOct_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (argVal := argVal)
        hctx hPl callees.sink hremSink (hsp1.symm ▸ hspAlign) (by rw [hx12_1]; exact hw12)
        (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
        (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) hxpPrec hwBound ⟨hpEffLt, hroom⟩ hnoErr
        (by dsimp only; rw [← hlenOut]; exact houtBd) ?_)
    intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
    rw [hsp1] at hsp2 ⊢
    refine reaches_pre (by dsimp only [Rarm]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
              ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              callees.sink.rest (acc ++ formatOctSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp argVal) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_arg_u64 rb.sp argVal)
        (reaches_pre (by sep_cancel)
          (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
            hx24_2 (hx29_2.trans hx29_1) (by rw [hlenOut]; exact hw10_2) (by rw [hlenOut]; exact hroom)
            (simdCalleeSavedEq_trans hsimd1 hsimd2))))
  | sdec =>
    dsimp only [evalConvArm] at hokArm houtBd hcont ⊢
    rcases hokArm with ⟨⟨hlo, hhi⟩, ht, hprefEff, hroom⟩
    have hcond : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
    have hjmp : printfCoreJumpOffset t = 0x614#64 := by rcases ht with h | h <;> (rw [h]; rfl)
    rw [hjmp]
    let argVal := decodePopArgU64 st rawArg
    let absVal := if argVal.getLsbD 63 then -argVal else argVal
    have hlenOut : (formatSignedDecSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp argVal).length =
        max w ((if argVal.getLsbD 63 || (normalizeFlags fl &&& FLAG_MARK_POS) != 0#32 ||
                   (normalizeFlags fl &&& FLAG_PAD_POS) != 0#32 then 1 else 0) +
               intEffectivePrec absVal p (fmtDecDigits absVal).length) := by
      unfold formatSignedDecSpec
      dsimp only
      have hpEffLt : planIntEffPrec absVal p (fmtDecDigits absVal).length < 2 ^ 31 := by
        dsimp only [absVal, argVal]; split at hprefEff <;> omega
      rw [formatIntCommon_length _ _ _ _ _ _ _ (normalizeFlags_no_both fl) hwBound hpEffLt]
      have hpl : (if argVal.getLsbD 63 = true then [0x2d#8]
          else if ((normalizeFlags fl &&& FLAG_MARK_POS) != 0#32) = true then [0x2b#8]
          else if ((normalizeFlags fl &&& FLAG_PAD_POS) != 0#32) = true then [0x20#8]
          else []).length =
          (if (argVal.getLsbD 63 || (normalizeFlags fl &&& FLAG_MARK_POS) != 0#32 ||
               (normalizeFlags fl &&& FLAG_PAD_POS) != 0#32) = true then 1 else 0) := by
        cases h1 : argVal.getLsbD 63 <;>
        cases h2 : ((normalizeFlags fl &&& FLAG_MARK_POS) != 0#32) <;>
        cases h3 : ((normalizeFlags fl &&& FLAG_PAD_POS) != 0#32) <;> rfl
      rw [hpl]; rfl
    let Rarm := ptsToUninit (rb.sp + 0xb8#64) 8 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
    refine reaches_pre (by dsimp only [Rdisp, Rarm, argVal]; simp only [hcond, ↓reduceIte, hsp1]; sep_perm)
      (formatSignedDec_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (argVal := argVal)
        hctx hPl callees.sink hremSink (hsp1.symm ▸ hspAlign) (by rw [hx12_1]; exact hw12)
        (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
        (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) hxpPrec hwBound ⟨hprefEff, hroom⟩ hnoErr
        (by dsimp only; rw [← hlenOut]; exact houtBd) ?_)
    intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
    rw [hsp1] at hsp2 ⊢
    refine reaches_pre (by dsimp only [Rarm]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
              ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              callees.sink.rest (acc ++ formatSignedDecSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp argVal) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_arg_u64 rb.sp absVal)
        (reaches_pre (by sep_cancel)
          (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
            hx24_2 (hx29_2.trans hx29_1) (by rw [hlenOut]; exact hw10_2) (by rw [hlenOut]; exact hroom)
            (simdCalleeSavedEq_trans hsimd1 hsimd2))))
  | udec =>
    dsimp only [evalConvArm] at hokArm houtBd hcont ⊢
    rcases hokArm with ⟨⟨hlo, hhi⟩, ht, hpEffLt, hroom⟩
    have hcond : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
    have hjmp : printfCoreJumpOffset t = 0x660#64 := by rw [ht]; rfl
    rw [hjmp]
    let argVal := decodePopArgU64 st rawArg
    have hlenOut : (formatUnsignedDecSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp argVal).length =
        max w (intEffectivePrec argVal p (fmtDecDigits argVal).length) := by
      unfold formatUnsignedDecSpec
      rw [formatIntCommon_length _ _ _ _ _ _ _ (normalizeFlags_no_both fl) hwBound hpEffLt]
      rw [List.length_nil, Nat.zero_add]; rfl
    let Rarm := ptsToUninit (rb.sp + 0xb8#64) 8 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
    refine reaches_pre (by dsimp only [Rdisp, Rarm, argVal]; simp only [hcond, ↓reduceIte, hsp1]; sep_perm)
      (formatUnsignedDec_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (argVal := argVal)
        hctx hPl callees.sink hremSink (hsp1.symm ▸ hspAlign) (by rw [hx12_1]; exact hw12)
        (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
        (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) hxpPrec hwBound ⟨hpEffLt, hroom⟩ hnoErr
        (by dsimp only; rw [← hlenOut]; exact houtBd) ?_)
    intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
    rw [hsp1] at hsp2 ⊢
    refine reaches_pre (by dsimp only [Rarm]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
              ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              callees.sink.rest (acc ++ formatUnsignedDecSpec (normalizeFlags fl) (BitVec.ofNat 32 w) p xp argVal) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_arg_u64 rb.sp argVal)
        (reaches_pre (by sep_cancel)
          (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
            hx24_2 (hx29_2.trans hx29_1) (by rw [hlenOut]; exact hw10_2) (by rw [hlenOut]; exact hroom)
            (simdCalleeSavedEq_trans hsimd1 hsimd2))))
  | char =>
    dsimp only [evalConvArm] at hokArm houtBd hcont ⊢
    rcases hokArm with ⟨⟨hlo, hhi⟩, ht, hroom⟩
    have hcond : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
    have hjmp : printfCoreJumpOffset t = 0x4d4#64 := by rw [ht]; rfl
    rw [hjmp]
    let argVal := decodePopArgU64 st rawArg
    have hlenOut : (formatCharSpec (normalizeFlags fl) (BitVec.ofNat 32 w) argVal).length = max w 1 :=
      formatCharSpec_length _ w argVal hwBound
    let Rarm := ptsToUninit (rb.sp + 0xb8#64) 8 ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
    refine reaches_pre (by dsimp only [Rdisp, Rarm, argVal]; simp only [hcond, ↓reduceIte, hsp1]; sep_perm)
      (formatChar_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (argVal := argVal)
        hctx hPl callees.sink hremSink (hsp1.symm ▸ hspAlign)
        (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
        (by rw [hx26_1]; exact hw26) hwBound hroom hnoErr (by rw [← hlenOut]; exact houtBd) ?_)
    intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
    rw [hsp1] at hsp2 ⊢
    refine reaches_pre (by dsimp only [Rarm]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
              ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              callees.sink.rest (acc ++ formatCharSpec (normalizeFlags fl) (BitVec.ofNat 32 w) argVal) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_arg_u64 rb.sp argVal)
        (reaches_pre (by sep_cancel)
          (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
            hx24_2 (hx29_2.trans hx29_1) (by rw [hlenOut]; exact hw10_2) (by rw [hlenOut]; exact hroom)
            (simdCalleeSavedEq_trans hsimd1 hsimd2))))
  | str dqStr strBs strLen =>
    dsimp only [evalConvArm] at hokArm houtBd hcont ⊢
    rcases hokArm with ⟨⟨hlo, hhi⟩, ht, hstrLe, hstrLt, hroom, hnonNull, hstrSpec, hnegNul⟩
    have hcond : (9#32 ≤ st && st ≤ 24#32) = true := by bv_solve
    have hjmp : printfCoreJumpOffset t = 0x828#64 := by rw [ht]; rfl
    rw [hjmp]
    let argVal := decodePopArgU64 st rawArg
    have hremStr : max callees.sink.fwritexStk (max callees.sink.padStk callees.strnlenStk) ≤ rem := by omega
    by_cases hnull : argVal = 0#64
    · have hbeq : (decodePopArgU64 st rawArg == 0#64) = true := beq_iff_eq.mpr hnull
      have htakeLen : (nullStrBytes.take strLen).length = strLen := by
        rw [List.length_take]; simp only [hbeq, ↓reduceIte] at hstrLe; omega
      have hlenOut : (formatStrSpec (normalizeFlags fl) (BitVec.ofNat 32 w) (nullStrBytes.take strLen)).length =
          max w strLen := by
        rw [formatStrSpec_length _ w _ hwBound (by rw [htakeLen]; exact hstrLt), htakeLen]
      have hnullPers : ctx ⊢ ptsTo (nullStrAddr pl) .discarded nullStrBytes :=
        Entails.trans hctx (nullStr_ptsTo pl)
      let Rarm := ptsToUninit (rb.sp + 0xb8#64) 8 ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
        ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
      refine reaches_pre ?_
        (formatStr_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (argVal := argVal)
          (strPtr := nullStrAddr pl) (dqStr := .discarded) (strBs := nullStrBytes) (strLen := strLen)
          hctx hPl callees hremStr (hsp1.symm ▸ hspAlign)
          (by dsimp only [argVal]; simp only [hbeq, ↓reduceIte])
          ⟨hnullBounds.1, by simpa [nullStrBytes] using hnullBounds.2⟩
          (by
            simp only [hbeq, ↓reduceIte] at hstrSpec
            exact hstrSpec.imp_right fun ⟨h1, h2, h3, h4, h5⟩ =>
              ⟨h1, h2, h3, h4, h5.elim (fun ⟨hne, _⟩ => absurd hnull hne) Or.inr⟩)
          (by simpa only [hbeq, ↓reduceIte] using hnegNul)
          (by simpa only [hbeq, ↓reduceIte] using hstrLe) hstrLt
          (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
          (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) hwBound hroom hnoErr
          (by simp only [hbeq, ↓reduceIte, hlenOut] at houtBd; exact houtBd) ?_)
      · refine Entails.trans (sepConj_mono (pers_extract hnullPers) (Entails.refl _)) ?_
        dsimp only [Rdisp, Rarm, argVal, evalConvArm]; simp only [hcond, hbeq, ↓reduceIte, hsp1]; sep_cancel
      intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
      rw [hsp1] at hsp2 ⊢
      refine reaches_pre (by dsimp only [Rarm]; sep_perm)
        (reaches_bupd_sub
          (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
                ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo (nullStrAddr pl) .discarded nullStrBytes ∗
                ptsTo f .full (AsmCore.leBytes32 flags) ∗
                callees.sink.rest (acc ++ formatStrSpec (normalizeFlags fl) (BitVec.ofNat 32 w) (nullStrBytes.take strLen)) ∗
                StackBelow rb.sp rem ∗ R)
          (reclaim_arg_u64 rb.sp argVal)
          (reaches_pre (by simp only [hbeq, ↓reduceIte]; sep_cancel)
            (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
              hx24_2 (hx29_2.trans hx29_1) (by simp only [hbeq, ↓reduceIte, hlenOut]; exact hw10_2)
              (by simp only [hbeq, ↓reduceIte, hlenOut]; exact hroom)
              (simdCalleeSavedEq_trans hsimd1 hsimd2))))
    · have hbeq : (decodePopArgU64 st rawArg == 0#64) = false := beq_false_of_ne hnull
      have htakeLen : (strBs.take strLen).length = strLen := by
        rw [List.length_take]; simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstrLe; omega
      have hlenOut : (formatStrSpec (normalizeFlags fl) (BitVec.ofNat 32 w) (strBs.take strLen)).length =
          max w strLen := by
        rw [formatStrSpec_length _ w _ hwBound (by rw [htakeLen]; exact hstrLt), htakeLen]
      have hnn := hnonNull hnull
      let Rarm := ptsToUninit (rb.sp + 0xb8#64) 8 ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
        ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
      refine reaches_pre (by dsimp only [Rdisp, Rarm, argVal, evalConvArm]; simp only [hcond, hbeq, Bool.false_eq_true, ↓reduceIte, hsp1]; sep_perm)
        (formatStr_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (argVal := argVal)
          (strPtr := argVal) (dqStr := dqStr) (strBs := strBs) (strLen := strLen)
          hctx hPl callees hremStr (hsp1.symm ▸ hspAlign)
          (by dsimp only [argVal]; simp only [hbeq, Bool.false_eq_true, ↓reduceIte])
          ⟨hnn.2, hnn.1⟩
          (by
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstrSpec
            exact hstrSpec.imp_right fun ⟨h1, h2, h3, h4, h5⟩ =>
              ⟨h1, h2, h3, h4, h5.imp_left (fun ⟨_, hpad⟩ => hpad)⟩)
          (by simpa only [hbeq, Bool.false_eq_true, ↓reduceIte] using hnegNul)
          (by simpa only [hbeq, Bool.false_eq_true, ↓reduceIte] using hstrLe) hstrLt
          (by rw [hx22_1]; exact hw22) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
          (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) hwBound hroom hnoErr
          (by simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hlenOut] at houtBd; exact houtBd) ?_)
      intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
      rw [hsp1] at hsp2 ⊢
      refine reaches_pre (by dsimp only [Rarm]; sep_perm)
        (reaches_bupd_sub
          (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
                ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo argVal dqStr strBs ∗
                ptsTo f .full (AsmCore.leBytes32 flags) ∗
                callees.sink.rest (acc ++ formatStrSpec (normalizeFlags fl) (BitVec.ofNat 32 w) (strBs.take strLen)) ∗
                StackBelow rb.sp rem ∗ R)
          (reclaim_arg_u64 rb.sp argVal)
          (reaches_pre (by simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; sep_cancel)
            (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
              hx24_2 (hx29_2.trans hx29_1) (by simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hlenOut]; exact hw10_2)
              (by simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hlenOut]; exact hroom)
              (simdCalleeSavedEq_trans hsimd1 hsimd2))))
  | fp =>
    dsimp only [evalConvArm] at hokArm houtBd hcont ⊢
    rcases hokArm with ⟨hfp, ht, hpred, houtLt, hroom⟩
    have hcond : (9#32 ≤ st && st ≤ 24#32) = false := by rcases hfp with rfl | rfl <;> decide
    have hjmp : printfCoreJumpOffset t = 0x990#64 := by
      rcases ht with h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
    rw [hjmp]
    let y := decodePopArgF128 callees.f64ToF128 st rawArg
    let Rarm := printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
      ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R
    refine reaches_pre (by dsimp only [Rdisp, Rarm, y, evalConvArm]; simp only [hcond, Bool.false_eq_true, ↓reduceIte, hsp1]; sep_perm)
      (formatFloat_arm_ok (R := Rarm) (acc := acc) (rb := rb1) (rem := rem) (y := y)
        hctx hPl callees (by omega) (hsp1.symm ▸ hspAlign) hpred hw4_1
        (by rw [hx12_1]; exact hw12) (by rw [hx23_1]; exact hw23) hx24_1 hw25_1
        (by rw [hx26_1]; exact hw26) (by rw [hx27_1]; exact hw27) hxpPrec houtLt hroom hnoErr houtBd ?_)
    intro rb2; dsimp only; intro hsp2 hx19_2 hx20_2 hx21_2 hx24_2 hx29_2 hw10_2 hsimd2
    rw [hsp1] at hsp2 ⊢
    refine reaches_pre (by dsimp only [Rarm]; sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ printfCoreScratch rb.sp ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
              ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              callees.sink.rest (acc ++ callees.fmtFpOut y (BitVec.ofNat 32 w) p (normalizeFlags fl) (t.zeroExtend 32)) ∗
              StackBelow rb.sp rem ∗ R)
        (reclaim_arg_f128 rb.sp y)
        (reaches_pre (by sep_cancel)
          (hcont rb2 hsp2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1) (hx21_2.trans hx21_1)
            hx24_2 (hx29_2.trans hx29_1) hw10_2 hroom
            (simdCalleeSavedEq_trans hsimd1 hsimd2))))

/-! ## 4. Full Pass-2 Conversion Specifier Step (`+00e0` → `+009c`) -/

/-- Execute one full Pass-2 conversion specifier from `+00e0` (right after `ScanChunk` saw `%`)
    through flag/width/precision/DFA parsing, `pop_arg`, and the conversion arm back to `+009c`. -/
theorem pass2_conv_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr ap nlType nlArg : BitVec 64} {dqFmt dqArg : Dfrac}
    {fmt rawArg : List (BitVec 8)} {va : VaListState} {flags : BitVec 32}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (hnullBounds : 1 ≤ (nullStrAddr pl).toNat ∧ (nullStrAddr pl).toNat + 7 ≤ 2 ^ 64)
    (callees : PrintfCoreCalleesBounded onExit pl ctx (padPart0Addr pl) (popArgAddr pl) (fmtFpAddr pl) f)
    {rb : MachineRegs} {rem idx cnt : Nat}
    {wArg : Pass2WidthArg} {pArg : Pass2PrecArg} {kind : Pass2ConvKind}
    {psOut : Nat} {st : BitVec 32} {convChar : BitVec 8} {restD : List (BitVec 8)}
    {acc : List (BitVec 8)}
    (hfNe : f ≠ 0#64)
    (hapAlign : ap.toNat % 8 = 0)
    (hfmtBound : fmt.length < 2 ^ 31)
    (hrem : max 48 (max callees.sink.fwritexStk
      (max callees.sink.padStk (max callees.strnlenStk callees.fmtFpStk))) ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (hidx : idx < fmt.length)
    (hnoPos : startsWithPosArgPure (fmt.drop (idx + 1)) = false)
    (hokW :
      let resF := parseFlags 0#32 (fmt.drop (idx + 1))
      let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
      (evalWidthArg fmt idxW resF.1 va wArg).2.2.2.2.2)
    (hokP :
      let resF := parseFlags 0#32 (fmt.drop (idx + 1))
      let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
      let wRes := evalWidthArg fmt idxW resF.1 va wArg
      (evalPrecArg fmt wRes.1 wRes.2.2.2.1 pArg).2.2.2.2.2)
    (hdfa :
      let resF := parseFlags 0#32 (fmt.drop (idx + 1))
      let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
      let wRes := evalWidthArg fmt idxW resF.1 va wArg
      let pRes := evalPrecArg fmt wRes.1 wRes.2.2.2.1 pArg
      parseStateDfa 0 (fmt.drop pRes.1) = some (psOut, st, convChar, restD))
    (hps : psOut < 8)
    (hrawLen : rawArg.length = popArgReadSize st)
    (hokArm :
      let resF := parseFlags 0#32 (fmt.drop (idx + 1))
      let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
      let wRes := evalWidthArg fmt idxW resF.1 va wArg
      let pRes := evalPrecArg fmt wRes.1 wRes.2.2.2.1 pArg
      (evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st
        (adjustConvChar psOut convChar) (normalizeFlags wRes.2.2.1)
        wRes.2.1 pRes.2.1 pRes.2.2.1 cnt rawArg kind).2.2)
    (houtBd :
      let resF := parseFlags 0#32 (fmt.drop (idx + 1))
      let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
      let wRes := evalWidthArg fmt idxW resF.1 va wArg
      let pRes := evalPrecArg fmt wRes.1 wRes.2.2.2.1 pArg
      outBoundOk callees.sink.outBound (acc.length +
        (evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st
          (adjustConvChar psOut convChar) (normalizeFlags wRes.2.2.1)
          wRes.2.1 pRes.2.1 pRes.2.2.1 cnt rawArg kind).1.length))
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 idx)
    (hx20 : rb.x20 = statesTableAddr pl)
    (hw22 : rb.x22.truncate 32 = 0#32)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hx24 : rb.x24 = f)
    (hcont : ∀ rb' : MachineRegs,
      let resF := parseFlags 0#32 (fmt.drop (idx + 1))
      let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
      let wRes := evalWidthArg fmt idxW resF.1 va wArg
      let pRes := evalPrecArg fmt wRes.1 wRes.2.2.2.1 pArg
      let idxEnd := pRes.1 + ((fmt.drop pRes.1).length - restD.length)
      let stepA := pRes.2.2.2.1.step st
      let armRes := evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st
        (adjustConvChar psOut convChar) (normalizeFlags wRes.2.2.1)
        wRes.2.1 pRes.2.1 pRes.2.2.1 cnt rawArg kind
      rb'.sp = rb.sp →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 idxEnd →
      rb'.x20 = statesTableAddr pl →
      rb'.x21 = rb.x21 → rb'.x24 = f → rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 armRes.1.length →
      cnt + armRes.1.length ≤ 0x7fffffff →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗
         printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
         vaListPtsTo ap .full stepA.2.stackPtr stepA.2.grTop stepA.2.vrTop stepA.2.grOffs stepA.2.vrOffs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         wRes.2.2.2.2.1 ∗ pRes.2.2.2.2.1 ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest (acc ++ armRes.1) ∗
         StackBelow rb.sp rem ∗ R) post) :
    let resF := parseFlags 0#32 (fmt.drop (idx + 1))
    let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
    let wRes := evalWidthArg fmt idxW resF.1 va wArg
    let pRes := evalPrecArg fmt wRes.1 wRes.2.2.2.1 pArg
    let stepA := pRes.2.2.2.1.step st
    let armRes := evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st
      (adjustConvChar psOut convChar) (normalizeFlags wRes.2.2.1)
      wRes.2.1 pRes.2.1 pRes.2.2.1 cnt rawArg kind
    Reaches onExit (printfCoreAddr pl + 0xe0#64)
      (ctx ∗ regsOwn rb ∗
       printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
       vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
       ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
       wRes.2.2.2.2.1 ∗ pRes.2.2.2.2.1 ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
       StackBelow rb.sp rem ∗ R) post := by
  let resF := parseFlags 0#32 (fmt.drop (idx + 1))
  let idxW := idx + 1 + ((fmt.drop (idx + 1)).length - resF.2.length)
  let wRes := evalWidthArg fmt idxW resF.1 va wArg
  let idxP := wRes.1
  let w := wRes.2.1
  let flW := wRes.2.2.1
  let vaW := wRes.2.2.2.1
  let memW := wRes.2.2.2.2.1
  let pRes := evalPrecArg fmt idxP vaW pArg
  let idxD := pRes.1
  let p := pRes.2.1
  let xp := pRes.2.2.1
  let vaP := pRes.2.2.2.1
  let memP := pRes.2.2.2.2.1
  let idxEnd := idxD + ((fmt.drop idxD).length - restD.length)
  let stepA := vaP.step st
  let armRes := evalConvArm callees.f64ToF128 callees.fmtFpOut callees.fmtFpPred st
    (adjustConvChar psOut convChar) (normalizeFlags flW) w p xp cnt rawArg kind
  have hidxWLe : idxW ≤ fmt.length := by
    have hle := parseFlags_length_le 0#32 (fmt.drop (idx + 1))
    dsimp only [idxW, resF]; rw [List.length_drop] at hle ⊢; omega
  have hstRange : (9#32 ≤ st ∧ st ≤ 24#32) ∨ (st = 25#32 ∨ st = 26#32) := by
    cases kind <;> dsimp only [evalConvArm] at hokArm
    · exact Or.inl hokArm.1
    · exact Or.inl hokArm.1
    · exact Or.inl hokArm.1
    · exact Or.inl hokArm.1
    · exact Or.inl hokArm.1
    · exact Or.inl hokArm.1
    · exact Or.inl hokArm.1
    · exact Or.inr hokArm.1
  have h60Split : ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap ++ AsmCore.leBytes64 (rb.sp + 0xa0#64)) =
      ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
      ptsTo (rb.sp + 0x68#64) .full (AsmCore.leBytes64 (rb.sp + 0xa0#64)) := by
    have h := ptsTo_append (addr := rb.sp + 0x60#64) (dq := .full)
      (bs1 := AsmCore.leBytes64 ap) (bs2 := AsmCore.leBytes64 (rb.sp + 0xa0#64))
    have hlen8 : (AsmCore.leBytes64 ap).length = 8 := by simp
    have ha : rb.sp + 0x60#64 + BitVec.ofNat 64 (AsmCore.leBytes64 ap).length = rb.sp + 0x68#64 := by
      rw [hlen8]; bv_solve
    simpa [ha] using h
  -- Stage 1: flags (`+00e0` → `+014c`)
  let Rflags :=
    printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
    vaListPtsTo ap .full va.stackPtr va.grTop va.vrTop va.grOffs va.vrOffs ∗
    memW ∗ memP ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
    ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
    StackBelow rb.sp rem ∗ R
  refine reaches_pre (by dsimp only [Rflags]; sep_perm)
    (parseFlags_entry_ok (R := Rflags) (dqFmt := dqFmt) hctx hfmtBound hidx
      (by rw [startsWithPosArg_eq_pure]; exact hnoPos) hx19 ?_)
  intro rb1; dsimp only
  intro hsp1 hx19_1 hw0_1 hw2_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hw25_1 _ hx29_1 hsimd1
  -- Continuation after precision (`+03c8` → `+009c`): DFA + `pop_arg` + arm dispatch
  have hafterP : ∀ (rb3 : MachineRegs) (hidxDLe : idxD ≤ fmt.length),
      w < 2 ^ 31 →
      (xp = true → 0 ≤ p.toInt) →
      rb3.sp = rb.sp →
      rb3.x19 = fmtPtr + BitVec.ofNat 64 idxD →
      rb3.x0.truncate 32 = ((fmt ++ [0#8])[idxD]'(by simp; omega)).zeroExtend 32 →
      rb3.x2.truncate 32 = 0xffffffff#32 →
      rb3.x12.truncate 32 = (if xp then 1#32 else 0#32) →
      rb3.x20 = statesTableAddr pl →
      rb3.x21 = rb.x21 →
      rb3.x22.truncate 32 = 0#32 →
      rb3.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) →
      rb3.x24 = f →
      rb3.x25.truncate 32 = flW →
      rb3.x26.truncate 32 = BitVec.ofNat 32 w →
      rb3.x27.truncate 32 = p →
      rb3.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb3 →
      Reaches onExit (printfCoreAddr pl + 0x3c8#64)
        (ctx ∗ regsOwn rb3 ∗
         printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
         vaListPtsTo ap .full vaP.stackPtr vaP.grTop vaP.vrTop vaP.grOffs vaP.vrOffs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         memW ∗ memP ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
         StackBelow rb.sp rem ∗ R) post := by
    intro rb3 hidxDLe hwLt hxpP hsp3 hx19_3 hw0_3 hw2_3 hw12_3 hx20_3 hx21_3 hw22_3 hw23_3
      hx24_3 hw25_3 hw26_3 hw27_3 hx29_3 hsimd3
    have hlast := parseStateDfa_last_char fmt (fmt.drop idxD) idxD 0 psOut st convChar restD hidxDLe rfl hdfa
    rcases hlast with ⟨_, hendPos, hendLe, hltEnd, hcharEq⟩
    let Rdfa :=
      printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
      vaListPtsTo ap .full vaP.stackPtr vaP.grTop vaP.vrTop vaP.grOffs vaP.vrOffs ∗
      memW ∗ memP ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
      ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
      StackBelow rb.sp rem ∗ R
    refine reaches_pre (by dsimp only [Rdfa]; sep_perm)
      (parseDfa_entry_ok (R := Rdfa) (dqFmt := dqFmt) hctx hfmtBound hidxDLe hdfa hx19_3 hw0_3 hx20_3 ?_)
    intro rb4; dsimp only
    intro hsp4 hx19_4 hw11_4 hw1_4 hw2_4 hw12_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hx25_4 hx26_4 hx27_4 _ hx29_4 hsimd4
    have hsp4' : rb4.sp = rb.sp := hsp4.trans hsp3
    let Rpop :=
      ptsTo (rb.sp + 0x68#64) .full (AsmCore.leBytes64 (rb.sp + 0xa0#64)) ∗
      ptsTo (rb.sp + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
      ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
      ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
      ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
      memW ∗ memP ∗ armRes.2.1 ∗
      ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗ R
    refine reaches_pre ?_
      (popArg_step_ok (R := Rpop) (ap := ap) (va := vaP) (dqArg := dqArg) (rawArg := rawArg)
        hctx hPl callees hfNe (Nat.max_le.mp hrem).1 (hsp4'.symm ▸ hspAlign) hstRange hrawLen hw1_4
        (hw2_4.trans hw2_3) (hx24_4.trans hx24_3) ?_)
    · dsimp only [Rdfa, Rpop]; unfold printfCoreFrame; rw [h60Split, hsp4']; sep_perm
    intro rb5; dsimp only
    intro hsp5 hw11_5 hw12_5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx25_5 hx26_5 hx27_5 _ hx29_5 hsimd5
    have hsp5' : rb5.sp = rb.sp := hsp5.trans hsp4'
    let Rdisp2 :=
      ptsTo (rb.sp + 0x60#64) .full (AsmCore.leBytes64 ap) ∗
      ptsTo (rb.sp + 0x68#64) .full (AsmCore.leBytes64 (rb.sp + 0xa0#64)) ∗
      ptsTo (rb.sp + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
      ptsTo (rb.sp + 0x90#64) .full (AsmCore.leBytes32 0#32) ∗
      vaListPtsTo ap .full stepA.2.stackPtr stepA.2.grTop stepA.2.vrTop stepA.2.grOffs stepA.2.vrOffs ∗
      memW ∗ memP ∗ ptsTo stepA.1 dqArg rawArg ∗ R
    have hcharEq' : fmt[idxEnd - 1]'(by omega) = convChar := hcharEq
    refine reaches_pre ?_
      (pass2_arm_dispatch_ok (R := Rdisp2) (dqFmt := dqFmt) (rawArg := rawArg) (kind := kind) (acc := acc)
        hctx hPl hnullBounds callees (Nat.max_le.mp hrem).2 (hsp5'.symm ▸ hspAlign) hendPos hendLe hps hnoErr hxpP hwLt
        (by rw [hcharEq']; exact hokArm) (by rw [hcharEq']; exact houtBd) (hx19_5.trans hx19_4) (hw11_5.trans hw11_4)
        (hw12_5.trans (hw12_4.trans hw12_3)) (by rw [hx22_5, hx22_4]; exact hw22_3)
        (by rw [hx23_5, hx23_4]; exact hw23_3) hx24_5 (by rw [hx25_5, hx25_4]; exact hw25_3)
        (by rw [hx26_5, hx26_4]; exact hw26_3) (by rw [hx27_5, hx27_4]; exact hw27_3) ?_)
    · dsimp only [Rpop, Rdisp2, armRes]; rw [hsp4', hsp5', hcharEq']; sep_perm
    intro rb6; dsimp only
    intro hsp6 hx19_6 hx20_6 hx21_6 hx24_6 hx29_6 hw10_6 hroom6 hsimd6
    rw [hcharEq'] at hw10_6 hroom6 ⊢
    refine reaches_pre ?_
      (hcont rb6 (hsp6.trans hsp5') hx19_6 (hx20_6.trans (hx20_5.trans hx20_4))
        (hx21_6.trans (hx21_5.trans (hx21_4.trans hx21_3))) hx24_6
        (hx29_6.trans (hx29_5.trans (hx29_4.trans hx29_3))) hw10_6 hroom6
        (simdCalleeSavedEq_trans hsimd3 (simdCalleeSavedEq_trans hsimd4 (simdCalleeSavedEq_trans hsimd5 hsimd6))))
    dsimp only [Rdisp2, armRes]; unfold printfCoreFrame; rw [h60Split, hsp5']; sep_perm
  -- Continuation after width (`+0280` → `+009c`): precision parsing then `hafterP`
  have hafterW : ∀ (rb2 : MachineRegs) (hidxPLe : idxP ≤ fmt.length),
      w < 2 ^ 31 →
      rb2.sp = rb.sp →
      rb2.x19 = fmtPtr + BitVec.ofNat 64 idxP →
      rb2.x0.truncate 32 = ((fmt ++ [0#8])[idxP]'(by simp; omega)).zeroExtend 32 →
      rb2.x2.truncate 32 = 0xffffffff#32 →
      rb2.x20 = statesTableAddr pl →
      rb2.x21 = rb.x21 →
      rb2.x22.truncate 32 = 0#32 →
      rb2.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt) →
      rb2.x24 = f →
      rb2.x25.truncate 32 = flW →
      rb2.x26.truncate 32 = BitVec.ofNat 32 w →
      rb2.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb2 →
      Reaches onExit (printfCoreAddr pl + 0x280#64)
        (ctx ∗ regsOwn rb2 ∗
         printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
         vaListPtsTo ap .full vaW.stackPtr vaW.grTop vaW.vrTop vaW.grOffs vaW.vrOffs ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         memW ∗ memP ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
         StackBelow rb.sp rem ∗ R) post := by
    intro rb2 hidxPLe hwLt hsp2 hx19_2 hw0_2 hw2_2 hx20_2 hx21_2 hw22_2 hw23_2 hx24_2 hw25_2 hw26_2 hx29_2 hsimd2
    have hiP : idxP < (fmt ++ [0#8]).length := by simp; omega
    cases pArg with
    | absent =>
      dsimp only [evalPrecArg] at hokP
      have hneDot : (fmt ++ [0#8])[idxP]'hiP ≠ 0x2e#8 := by rw [← getD_fmt_eq hiP]; exact hokP
      let Rpa :=
        printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
        vaListPtsTo ap .full vaW.stackPtr vaW.grTop vaW.vrTop vaW.grOffs vaW.vrOffs ∗
        memW ∗ memP ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
        ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
        StackBelow rb.sp rem ∗ R
      refine reaches_pre (by dsimp only [Rpa]; sep_perm)
        (parsePrec_absent_ok (R := Rpa) (fmtPtr := fmtPtr) (dqFmt := dqFmt) hctx hidxPLe hneDot hw0_2 hw22_2 ?_)
      intro rb3 hsp3 hx19_3 hw0_3 hw2_3 hw12_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hx25_3 hx26_3 hw27_3 _ hx29_3 hsimd3
      exact reaches_pre (by dsimp only [Rpa]; sep_perm)
        (hafterP rb3 hidxPLe hwLt (fun h => by dsimp only [xp, pRes, evalPrecArg] at h; cases h)
          (hsp3.trans hsp2) (hx19_3.trans hx19_2) hw0_3
          (hw2_3.trans hw2_2) hw12_3 (hx20_3.trans hx20_2) (hx21_3.trans hx21_2)
          (by rw [hx22_3]; exact hw22_2) (by rw [hx23_3]; exact hw23_2) (hx24_3.trans hx24_2)
          (by rw [hx25_3]; exact hw25_2) (by rw [hx26_3]; exact hw26_2) hw27_3 (hx29_3.trans hx29_2)
          (simdCalleeSavedEq_trans hsimd2 hsimd3))
    | inline =>
      dsimp only [evalPrecArg] at hokP
      rcases hokP with ⟨hidxPLt, hdotD, hneStarD, hpNonNeg⟩
      have hdot : (fmt ++ [0#8])[idxP]'hiP = 0x2e#8 := by rw [← getD_fmt_eq hiP]; exact hdotD
      change idxP < fmt.length at hidxPLt
      have hiP1 : idxP + 1 < (fmt ++ [0#8]).length := by simp; omega
      have hneStar : (fmt ++ [0#8])[idxP + 1]'hiP1 ≠ 0x2a#8 := by rw [← getD_fmt_eq hiP1]; exact hneStarD
      let Rpi :=
        printfCoreFrame rb.sp ap nlType nlArg 0#32 ∗
        vaListPtsTo ap .full vaW.stackPtr vaW.grTop vaW.vrTop vaW.grOffs vaW.vrOffs ∗
        memW ∗ memP ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
        ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
        StackBelow rb.sp rem ∗ R
      refine reaches_pre (by dsimp only [Rpi]; sep_perm)
        (parsePrec_inline_ok (R := Rpi) (dqFmt := dqFmt) hctx hfmtBound hidxPLt hneStar hx19_2
          (by rw [hw0_2, hdot]) hw22_2 ?_)
      intro rb3; dsimp only
      intro hsp3 hx19_3 hw0_3 hw2_3 hw12_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hx25_3 hx26_3 hw27_3 _ hx29_3 hsimd3
      have hidxDLe : idxD ≤ fmt.length := by
        have hle := parseIntDigits_length_le 0#32 (fmt.drop (idxP + 1))
        dsimp only [idxD, pRes, evalPrecArg]
        change idxP < fmt.length at hidxPLt
        rw [List.length_drop] at hle ⊢; omega
      exact reaches_pre (by dsimp only [Rpi]; sep_perm)
        (hafterP rb3 hidxDLe hwLt (fun _ => hpNonNeg) (hsp3.trans hsp2) hx19_3 hw0_3
          (hw2_3.trans hw2_2) hw12_3 (hx20_3.trans hx20_2) (hx21_3.trans hx21_2)
          (by rw [hx22_3]; exact hw22_2) (by rw [hx23_3]; exact hw23_2) (hx24_3.trans hx24_2)
          (by rw [hx25_3]; exact hw25_2) (by rw [hx26_3]; exact hw26_2) hw27_3 (hx29_3.trans hx29_2)
          (simdCalleeSavedEq_trans hsimd2 hsimd3))
    | star dqP rawP =>
      dsimp only [evalPrecArg] at hokP
      rcases hokP with ⟨hidxP1Lt, hdotD, hstarD, hnoPosP, hrawPLen, hsrcPAlign⟩
      have hdot : (fmt ++ [0#8])[idxP]'hiP = 0x2e#8 := by rw [← getD_fmt_eq hiP]; exact hdotD
      change idxP + 1 < fmt.length at hidxP1Lt
      have hiP1 : idxP + 1 < (fmt ++ [0#8]).length := by simp; omega
      have hstar : (fmt ++ [0#8])[idxP + 1]'hiP1 = 0x2a#8 := by rw [← getD_fmt_eq hiP1]; exact hstarD
      let Rps :=
        ptsTo (rb.sp + 0x68#64) .full (AsmCore.leBytes64 (rb.sp + 0xa0#64)) ∗
        ptsTo (rb.sp + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
        printfCoreScratch rb.sp ∗
        ptsToUninit (rb.sp + 0xb0#64) 0x10 ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
        memW ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
        ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
        StackBelow rb.sp rem ∗ R
      refine reaches_pre ?_
        (parsePrec_star_pass2_ok (R := Rps) (ap := ap) (vrTop := vaW.vrTop) (vrOffs := vaW.vrOffs)
          (dqFmt := dqFmt) (dqSrc := dqP) (rawBs := rawP)
          hctx hfNe hidxP1Lt hstar (by rw [startsWithPosArg_eq_pure]; exact hnoPosP) hrawPLen
          (hsp2.symm ▸ hspAlign) hsrcPAlign hx19_2 (by rw [hw0_2, hdot]) hx24_2 ?_)
      · dsimp only [Rps, memP, pRes, evalPrecArg, VaListState.step]; unfold printfCoreFrame; rw [h60Split, hsp2]; sep_perm
      intro rb3; dsimp only
      intro hsp3 hx19_3 hw0_3 hw2_3 hw12_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hx25_3 hx26_3 hw27_3 _ hx29_3 hsimd3
      have hxpP : xp = true → 0 ≤ p.toInt := fun h => of_decide_eq_true h
      have hw12_3' : rb3.x12.truncate 32 = (if xp then 1#32 else 0#32) := by
        dsimp only [xp, pRes, evalPrecArg]; by_cases h0 : 0 ≤ (AsmCore.word32OfBytesLE rawP 0).toInt
        · simp only [h0, decide_true, ↓reduceIte] at hw12_3 ⊢; exact hw12_3
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hw12_3 ⊢; exact hw12_3
      refine reaches_pre ?_
        (hafterP rb3 (by dsimp only [idxD, pRes, evalPrecArg]; omega) hwLt hxpP
          (hsp3.trans hsp2) hx19_3 hw0_3 (hw2_3.trans hw2_2) hw12_3'
          (hx20_3.trans hx20_2) (hx21_3.trans hx21_2)
          (by rw [hx22_3]; exact hw22_2) (by rw [hx23_3]; exact hw23_2) hx24_3
          (by rw [hx25_3]; exact hw25_2) (by rw [hx26_3]; exact hw26_2) hw27_3 (hx29_3.trans hx29_2)
          (simdCalleeSavedEq_trans hsimd2 hsimd3))
      dsimp only [Rps, memP, vaP, pRes, evalPrecArg, VaListState.step]; unfold printfCoreFrame; rw [h60Split, hsp2]; sep_perm
  -- Stage 2: width (`+014c` → `+0280`), then `hafterW`
  have hiW : idxW < (fmt ++ [0#8]).length := by simp; omega
  cases wArg with
  | inline =>
    dsimp only [evalWidthArg] at hokW
    rcases hokW with ⟨hneStarD, hwLt⟩
    have hneStar : (fmt ++ [0#8])[idxW]'hiW ≠ 0x2a#8 := by rw [← getD_fmt_eq hiW]; exact hneStarD
    let resW := parseIntDigits 0#32 (fmt.drop idxW)
    have hparseW : parseIntDigits 0#32 (fmt.drop idxW) = (BitVec.ofNat 32 resW.1.toNat, resW.2) := by
      have h1 : BitVec.ofNat 32 resW.1.toNat = resW.1 := by apply BitVec.eq_of_toNat_eq; simp
      rw [h1]
    refine reaches_pre (by sep_perm)
      (parseWidth_inline_ok (R := Rflags) (dqFmt := dqFmt) hctx hfmtBound hidxWLe hneStar hparseW hwLt
        hx19_1 hw0_1 (by rw [hx22_1]; exact hw22) ?_)
    intro rb2; dsimp only
    intro hsp2 hx19_2 hw0_2 hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hw26_2 _ hx29_2 hsimd2
    have hidxPLe : idxP ≤ fmt.length := by
      have hle := parseIntDigits_length_le 0#32 (fmt.drop idxW)
      dsimp only [idxP, wRes, evalWidthArg]; rw [List.length_drop] at hle ⊢; omega
    exact reaches_pre (by dsimp only [Rflags]; sep_perm)
      (hafterW rb2 hidxPLe hwLt (hsp2.trans hsp1) hx19_2 hw0_2 (hw2_2.trans hw2_1)
        (hx20_2.trans (hx20_1.trans hx20)) (hx21_2.trans hx21_1)
        (by rw [hx22_2, hx22_1]; exact hw22) (by rw [hx23_2, hx23_1]; exact hw23)
        (hx24_2.trans (hx24_1.trans hx24)) (by rw [hx25_2]; exact hw25_1) hw26_2
        (hx29_2.trans hx29_1) (simdCalleeSavedEq_trans hsimd1 hsimd2))
  | star dqW rawW =>
    dsimp only [evalWidthArg] at hokW
    rcases hokW with ⟨hidxWLt, hstarD, hnoPosW, hrawWLen, hsrcWAlign, hwLt⟩
    have hstar : (fmt ++ [0#8])[idxW]'hiW = 0x2a#8 := by rw [← getD_fmt_eq hiW]; exact hstarD
    let Rws :=
      ptsTo (rb.sp + 0x68#64) .full (AsmCore.leBytes64 (rb.sp + 0xa0#64)) ∗
      ptsTo (rb.sp + 0x78#64) .full (AsmCore.leBytes64 nlType ++ AsmCore.leBytes64 nlArg) ∗
      printfCoreScratch rb.sp ∗
      ptsToUninit (rb.sp + 0xb0#64) 0x10 ∗ ptsToUninit (rb.sp + 0xc0#64) 0x20 ∗
      memP ∗ ptsTo stepA.1 dqArg rawArg ∗ armRes.2.1 ∗
      ptsTo f .full (AsmCore.leBytes32 flags) ∗ callees.sink.rest acc ∗
      StackBelow rb.sp rem ∗ R
    refine reaches_pre ?_
      (parseWidth_star_pass2_ok (R := Rws) (ap := ap) (vrTop := va.vrTop) (vrOffs := va.vrOffs)
        (dqFmt := dqFmt) (dqSrc := dqW) (rawBs := rawW)
        hctx hfmtBound hfNe hidxWLt hstar (by rw [startsWithPosArg_eq_pure]; exact hnoPosW)
        hrawWLen (rawW_ne_intMin hwLt) (hsp1.symm ▸ hspAlign) hapAlign hsrcWAlign hx19_1
        (by rw [hw0_1, hstar]) (by rw [hx22_1]; exact hw22) (hx24_1.trans hx24) hw25_1 ?_)
    · dsimp only [Rflags, Rws, memW, wRes, evalWidthArg, VaListState.step]; unfold printfCoreFrame; rw [h60Split, hsp1]; sep_perm
    intro rb2; dsimp only
    intro hsp2 hx19_2 hw0_2 hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hw25_2 hw26_2 _ hx29_2 hsimd2
    have hlsb := getLsbD31_eq_toInt_neg (AsmCore.word32OfBytesLE rawW 0)
    have hw25_2' : rb2.x25.truncate 32 = flW := by
      dsimp only [flW, wRes, evalWidthArg]
      rw [hlsb] at hw25_2
      by_cases hneg : (AsmCore.word32OfBytesLE rawW 0).toInt < 0
      · simp only [hneg, decide_true, ↓reduceIte] at hw25_2 ⊢; exact hw25_2
      · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte] at hw25_2 ⊢; exact hw25_2
    have hw26_2' : rb2.x26.truncate 32 = BitVec.ofNat 32 w := by
      dsimp only [w, wRes, evalWidthArg]
      rw [hlsb] at hw26_2
      by_cases hneg : (AsmCore.word32OfBytesLE rawW 0).toInt < 0
      · simp only [hneg, decide_true, ↓reduceIte] at hw26_2 ⊢; exact hw26_2
      · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte] at hw26_2 ⊢; exact hw26_2
    refine reaches_pre ?_
      (hafterW rb2 (by dsimp only [idxP, wRes, evalWidthArg]; change idxW < fmt.length at hidxWLt; omega) hwLt
        (hsp2.trans hsp1) hx19_2 hw0_2 (hw2_2.trans hw2_1)
        (hx20_2.trans (hx20_1.trans hx20)) (hx21_2.trans hx21_1)
        (by rw [hx22_2, hx22_1]; exact hw22) (by rw [hx23_2, hx23_1]; exact hw23)
        hx24_2 hw25_2' hw26_2' (hx29_2.trans hx29_1) (simdCalleeSavedEq_trans hsimd1 hsimd2))
    dsimp only [Rws, memW, vaW, wRes, evalWidthArg, VaListState.step]; unfold printfCoreFrame; rw [h60Split, hsp1]; sep_perm

end VerifiedLibraries.MuslRust.PrintfEngine
