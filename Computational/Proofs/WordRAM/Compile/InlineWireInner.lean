/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.CompileRegimeInline

/-! # Inline `wireInnerBytes` (`B 32 → .opt (B 32)`, lane L1b) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWireInner

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps e2eDecodePreKeyMsg e2eWireInnerBytes)
open _root_.CryptoVerification.E2E (PreKeyMessageFields wireWhisper)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp regFp Repr BlobAt)
open Compose (FinPost)
open Prims (exec execs)
open ExprCompile (Gen codeUn)
open CodeSize (wideSum)
open CodeSizeCompile (SmallF SmallP)
open MacroWord.Nav (fits_mono set_regs set_mem)
open MacroWord.Ser (sEnc)
open MacroExt (opReq)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow InlineOp.OKT InlineTbl.OKT)
open RamSymExec.DetBT4 (DetBT4 maxFields detBT4_straight_reflective)
open Templates.BitStream (sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop copyLoop_length
  fits_two_pow_le)
open Templates.BlobCopy (SegSt)
open Templates.BytesOps (enc_len blob_facts)
open Templates.SpqrAssemble (iteCode DetTAt DetTB detTAt_intro detTAt_reidx detTAt_step
  detTAt_step_detBT4 detTAt_step_detBT4_end detTAt_step_detBT4Ex detTAt_const_ite_cases
  seg_loop_detBT4 csym_reg_keep detTAt_csym detTAt_csym_end detTAt_csym_ns_end sTB sTBe)
open InlineSplitWhisperOps (whisper_flag_zero_iff whisperFinOpt whisperFinOpt_detBT4)
open Templates.PreKeyParse (eq_bytes_of_e2eDecodePreKeyMsg inner_len_lt_bytes PkSt runFrom
  runFrom_pk_decode_some runFrom_pk_decode_none PkPreEnd PkRealizes pkParse pkParse_length
  pkParse_detTB wideSum_pkParse)
open AutoCompileMiscInline (singleTbl_OK)
open CompileRegimeInline (unaryDetTB_both singleTbl_OKT singleTbl_bnd_un optBytesSlice_post)

theorem sb_slice_eq {w : Nat} (hw0 : 0 < w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false :=
  CompileRegimeInline.sb_slice_eq hw0 hBlob hle hslice hi

private theorem wireInnerBytes_eval_prekey (ℓ : Nat) (Pt : Type) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (h : e2eDecodePreKeyMsg bs = some m) :
    (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = some m.inner := by
  have hlt : m.inner.length < bs.length := eq_bytes_of_e2eDecodePreKeyMsg h ▸ inner_len_lt_bytes m
  change e2eWireInnerBytes bs = some m.inner
  simp [e2eWireInnerBytes, h, List.take_of_length_le (Nat.le_of_lt hlt)]

private theorem wireInnerBytes_eval_whisper (ℓ : Nat) (Pt : Type) (body : List (BitVec 8))
    (h : e2eDecodePreKeyMsg (wireWhisper :: body) = none) :
    (atomicPureOps ℓ Pt).eval .wireInnerBytes (wireWhisper :: body) = some body := by
  change e2eWireInnerBytes (wireWhisper :: body) = some body; simp [e2eWireInnerBytes, h]

private theorem wireInnerBytes_eval_none (ℓ : Nat) (Pt : Type) (bs : List (BitVec 8))
    (hpk : e2eDecodePreKeyMsg bs = none) (hwh : ¬ ∃ body, bs = wireWhisper :: body) :
    (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = none := by
  change e2eWireInnerBytes bs = none; unfold e2eWireInnerBytes; rw [hpk]
  cases bs with
  | nil => rfl
  | cons t body =>
    by_cases ht : t = wireWhisper
    · exact (hwh ⟨body, congrArg (· :: body) ht⟩).elim
    · simp [beq_iff_eq, ht]

@[expose] def wireInnerX (n : Nat) : Nat := 40 * n + 3500
@[expose] def wireInnerLd (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 u5, .load xA xA]
@[expose] def wireInnerWhisperChk : List (RAMInstr numRegs) :=
  [.load u4 xA, .bin .and u4 u4 xB, .const u5 5, .bin .xor u4 u4 u5, .const xS 9, .bin .sub u3 xS xE,
   .bin .add u3 u3 u4]
@[expose] def wireInnerPrekeySel : List (RAMInstr numRegs) :=
  [.const u1 4, .bin .add u1 regHp u1, .load xS u1, .const u4 5, .bin .add u4 regHp u4, .load u4 u4,
   .const u2 9, .bin .mul u2 u4 u2, .bin .add xE xS u2, .const u3 0]
@[expose] def wireInnerSel (o : Nat) : List (RAMInstr numRegs) :=
  [.const u2 22] ++ iteCode (.eq xD u2) wireInnerWhisperChk wireInnerPrekeySel (o + 1)
@[expose] def wireInnerNone (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .store u1 u4]
@[expose] def wireInnerOptSetup : List (RAMInstr numRegs) :=
  [.const u5 1, .copy xF regHp, .bin .add regHp regHp u5, .store xF regHp, .bin .sub u3 xE xS,
   .bin .add u3 u3 u5, .store regHp u3, .bin .add xD regHp u5, .const xP 0, .store xD xP]
@[expose] def wireInnerSome (dst oS : Nat) : List (RAMInstr numRegs) :=
  wireInnerOptSetup ++ (copyLoop (oS + 10) ++ whisperFinOpt dst)
@[expose] def wireInnerOut (dst o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++ iteCode (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1)
@[expose] def wireInnerFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  wireInnerLd dst ++ pkParse w (oF + 5) ++ wireInnerSel (oF + 176) ++ wireInnerOut dst (oF + 196)

@[simp] theorem wireInnerLd_length (dst : Nat) : (wireInnerLd dst).length = 5 := rfl
@[simp] theorem wireInnerSel_length (o : Nat) : (wireInnerSel o).length = 20 := rfl
@[simp] theorem wireInnerNone_length (dst : Nat) : (wireInnerNone dst).length = 3 := rfl
@[simp] theorem wireInnerOut_length (dst o : Nat) : (wireInnerOut dst o).length = 64 := rfl
@[simp] theorem wireInnerFin_length (w dst oF : Nat) : (wireInnerFin w dst oF).length = 260 := by
  simp [wireInnerFin, wireInnerSel, wireInnerOut, wireInnerSome, wireInnerOptSetup, wireInnerNone,
    wireInnerWhisperChk, wireInnerPrekeySel]

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

@[expose] def WireSelSt (w fp hp x S E flag : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xA = x + 1 ∧
  c.data.regs xS = S ∧ c.data.regs xE = E ∧ c.data.regs u3 = flag ∧ (∀ z, z < hp → c.data.mem z = m0 z)

private theorem wireSelSt_const_u4 {fp hp x S E flag v pc' : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {c : RAMCfg numRegs} (h : WireSelSt w fp hp x S E flag m0 q0 c) :
    WireSelSt w fp hp x S E flag m0 q0 (goto (exec (.const u4 v) c) pc') := h

set_option linter.unusedSimpArgs false in
theorem wireInnerLd_detBT4 (dst oF : Nat) (hb : BlockAt p oF (wireInnerLd dst))
    (q0 fp hp x extra B : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + extra))
    (hdst : fp + dst + 2 ≤ hp) (hB : hp ≤ B) :
    DetBT4 (spec := spec) w M p oF (wireInnerLd dst) (maxFields (wireInnerLd dst))
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (wireInnerLd dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.regs xA = x ∧ c'.data.mem = m0)
      5 (fun _ => B) := by
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  exact detBT4_straight_reflective (wireInnerLd dst) oF (maxFields (wireInnerLd dst)) hb rfl le_rfl
    (fun _ ⟨_, hfp, _, _, _⟩ => by exec_simp [wireInnerLd, hfp]; det_fits)
    (fun _ ⟨_, hfp, _, _, _⟩ => by
      simp +decide only [wireInnerLd, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, true_and, and_true]; omega)
    (fun _ _ ⟨hq, hfp, hhp, hm, hx0⟩ => by exec_simp [wireInnerLd, hq, hfp, hhp, hm, hfd1, hx0])

theorem wireInnerOut_some_raw_detTB (dst o : Nat) (hb : BlockAt p o (wireInnerOut dst o))
    (fp hp x pos len q0 B : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hdst : fp + dst < hp) (hsrc : ∀ i, i < 9 * pos + 9 * len → x + 1 + i / w < hp)
    (hfSE : Fits w (9 * pos + 9 * len)) (hfa : Fits w (x + 1 + (9 * pos + 9 * len) / w + 1))
    (hfLb : Fits w (9 * len + 1)) (hfd : Fits w (hp + 1 + (9 * len) / w + 2))
    (hB : hp + 1 + (9 * len) / w + 2 < B) :
    let Lb := 9 * len + 1
    DetTB (spec := spec) w M p o 64 (WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * len) 0 m0 q0)
      (fun _ c' => ∃ m1, c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = (hp + 1) + 1 + wordsFor w Lb ∧ c'.data.mem = Function.update m1 (fp + dst) hp ∧
        (∀ z, z < hp + 1 → m1 z = Function.update m0 hp (hp + 1) z) ∧ m1 (hp + 1) = Lb ∧
        (∀ i, i < 0 + 9 * len → sb w m1 ((hp + 1) + 1) i =
          if i < 0 then false else sb w (Function.update m0 hp (hp + 1)) (x + 1) (9 * pos + (i - 0))) ∧
        m1 ((hp + 1) + 1 + (0 + 9 * len) / w) < 2 ^ ((0 + 9 * len) % w)) (38 * len + 24) (fun _ => B) := by
  intro Lb; have hz := Nat.zero_le ((9 * len) / w)
  refine detTAt_intro fun c hc => detTAt_const_ite_cases True u4 0 hb (fits_two_pow_le hw (by decide))
    (by simp [condHolds, exec, set_regs, hc.2.2.2.2.2.2.2.2.2.1])
    (fun _ hbS => by
      have hc0 := wireSelSt_const_u4 (v := 0) (pc' := o + 1 + (wireInnerNone dst).length + 2) hc
      generalize goto (exec (.const u4 0) c) (o + 1 + (wireInnerNone dst).length + 2) = c0 at hc0 ⊢
      obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hS, hE, _, hlow⟩ := hc0
      have hbS' : BlockAt p (o + 6) (wireInnerOptSetup ++ (copyLoop (o + 6 + 10) ++ whisperFinOpt dst)) := by
        simpa only [wireInnerNone_length, wireInnerSome, show o + 1 + 3 + 2 = o + 6 by omega] using hbS
      refine detTAt_reidx (o' := o + 6) (L' := 58) (T' := 38 * len + 21) (by
        refine detTAt_csym 10 hbS'.left (by csym_run_d wireInnerOptSetup)
          (by csym_eval [hhp, hS, hE]
              (try repeat' refine ⟨?_, ?_⟩); all_goals first
                | exact True.intro | (apply fits_two_pow_le hw; omega)
                | (apply fits_mono hfd; omega) | (apply fits_mono hfLb; omega))
          (by csym_touch [hhp]) (fun c1 hq1 hr1 hm1 => ?_)
        csym_eval [hhp, hS, hE] at hm1
        have hseg : SegSt w fp (hp + 1) Lb (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 c1 :=
          ⟨hq1.trans hq, (csym_reg_keep hr1 regFp).trans hfp, by csym_reg hr1 [hhp],
           (csym_reg_keep hr1 xW).trans hW, (csym_reg_keep hr1 xMask).trans hM, (csym_reg_keep hr1 xB).trans hB',
           by csym_reg hr1 [hhp], by csym_reg hr1 [],
           fun z hz => by rw [hm1]; by_cases hzh : z = hp <;> [subst hzh; skip] <;> [upd_fast; (upd_fast; exact hlow z (by omega))],
           by rw [hm1]; upd_fast; dsimp only [Lb]; omega, fun _ hi => by omega,
           by rw [hm1, show hp + 1 + 1 + 0 / w = hp + 1 + 1 by simp, Function.update_self]; simp⟩
        refine detTAt_step_detBT4Ex (seg_loop_detBT4 (spec := spec) (M := M) (oL := o + 6 + 10)
            (Nbound := o + 6 + 10 + 38) hbS'.right.left fp (hp + 1) Lb B (Function.update m0 hp (hp + 1))
            q0 (fun _ => false) 0 (x + 1) (9 * pos) len hp hw hfSE hfa (fits_mono hfLb (by omega))
            (fits_mono hfd (by rw [Nat.zero_add]; omega)) (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
            (by rw [Nat.zero_add]; omega) le_rfl)
          ⟨hseg, (csym_reg_keep hr1 xA).trans hA, (csym_reg_keep hr1 xS).trans hS,
           (csym_reg_keep hr1 xE).trans hE, by csym_reg hr1 [hhp]⟩
          le_rfl (fun c2 ⟨⟨hq2, hF2, hH2, hW2, _, _, _, _, hlow2, hhd2, hbits2, hinv2⟩, hxF2⟩ => ?_)
          (by omega) (by simp only [copyLoop_length]; omega) (by omega)
        exact detTAt_step_detBT4_end (whisperFinOpt_detBT4 (o + 6 + 10 + 38) dst hbS'.right.right fp (hp + 1)
            Lb hp B hw (by dsimp only [Lb]; omega) hfLb (fits_mono hfd (by omega))
            (by simpa only [Lb, Nat.add_sub_cancel] using hfd) (by omega) (by omega))
          ⟨hF2, hH2, hW2, hxF2, hhd2⟩ le_rfl (fun _ ⟨hq3, hF3, hH3, hm3⟩ =>
            ⟨c2.data.mem, by rw [hq3, hq2], hF3, hH3, hm3, hlow2, hhd2, hbits2, hinv2⟩)
          (by simp only [copyLoop_length]) (by simp only [copyLoop_length, whisperFinOpt]; rfl) (by omega))
        (by simp) (by simp [wireInnerSome, wireInnerOptSetup, whisperFinOpt]) (by omega))
    (fun h => (h trivial).elim) (by simp [wireInnerSome, wireInnerOptSetup, whisperFinOpt]) (by omega)

theorem wireInnerOut_none_raw_detTB (dst o : Nat) (hb : BlockAt p o (wireInnerOut dst o))
    (fp hp x S E flag q0 B : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hnz : flag ≠ 0) (hdst : fp + dst < hp) (hfh : Fits w hp) (hB : hp ≤ B) :
    DetTB (spec := spec) w M p o 64 (WireSelSt w fp hp x S E flag m0 q0)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.mem (fp + dst) = 0 ∧ ∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) 6 (fun _ => B) :=
  detTAt_intro fun c hc => detTAt_const_ite_cases False u4 0 hb (fits_two_pow_le hw (by decide))
    (by simp only [condHolds, exec, set_regs, Function.update_apply, ite_true, hc.2.2.2.2.2.2.2.2.2.1,
      decide_eq_true_eq, iff_false]; exact hnz)
    (fun h => h.elim)
    (fun _ hbN => by
      have hc0 := wireSelSt_const_u4 (v := 0) (pc' := o + 1 + 1) hc
      have hu4' : (goto (exec (.const u4 0) c) (o + 1 + 1)).data.regs u4 = 0 := by simp [goto, exec, set_regs]
      generalize goto (exec (.const u4 0) c) (o + 1 + 1) = c0 at hc0 hu4' ⊢
      obtain ⟨hq, hfp, hhp, _, _, _, _, _, _, _, hlow⟩ := hc0
      refine detTAt_csym_end hbN (by csym_run_d wireInnerNone)
        (by csym_eval [hfp]; exact ⟨fits_mono hfh (by omega), fits_mono hfh (by omega)⟩)
        (by csym_touch [hfp]) (fun c1 hq1 hr1 hm1 => by
          csym_eval [hfp, hu4'] at hm1
          exact ⟨hq1.trans hq, (csym_reg_keep hr1 regFp).trans hfp, (csym_reg_keep hr1 regHp).trans hhp,
            by dsimp only [goto]; rw [hm1, Function.update_self],
            fun a ha hne => by dsimp only [goto]; rw [hm1, Function.update_of_ne hne]; exact hlow a ha⟩)
        rfl (by omega) (by simp))
    (by simp [wireInnerSome, wireInnerOptSetup, whisperFinOpt]) (by omega)

private theorem wireInnerFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (wireInnerFin w dst oF)) :
    DetTB (spec := spec) w M p oF 260
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + wireInnerX bs.length)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (c.data.regs regHp)
          c.data.mem (.base (.bytes 32)) bs (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c c' => c'.queries = c.queries ∧
        FinPost (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.opt (.base (.bytes 32)))
          hbase dst (wireInnerX bs.length) ((atomicPureOps ℓ Pt).eval .wireInnerBytes bs) c c')
      (wireInnerX bs.length) (fun c => c.data.regs regHp + wireInnerX bs.length) := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hb0 : BlockAt p oF (((wireInnerLd dst ++ pkParse w (oF + 5)) ++ wireInnerSel (oF + 176)) ++
      wireInnerOut dst (oF + 196)) := hblk
  have hbSel : BlockAt p (oF + 176) (wireInnerSel (oF + 176)) := by
    simpa only [List.length_append, wireInnerLd_length, pkParse_length] using hb0.left.right
  have hbOut : BlockAt p (oF + 196) (wireInnerOut dst (oF + 196)) := by
    simpa only [List.length_append, wireInnerLd_length, pkParse_length, wireInnerSel_length] using hb0.right
  refine detTAt_intro fun c ⟨⟨hdr, _, hbh, hfit⟩, _, _, hBlob⟩ => ?_
  set q0 := c.queries; set fp := c.data.regs regFp; set hp := c.data.regs regHp
  set m0 := c.data.mem; set x := m0 (fp + (dst + 1)); let B := hp + wireInnerX bs.length
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w); have hd_src := Nat.div_le_self (9 * bs.length) w
  have hfit' := hfit; unfold wireInnerX at hfit'
  refine detTAt_step_detBT4 (wireInnerLd_detBT4 dst oF hb0.left.left.left q0 fp hp x (wireInnerX bs.length)
      B m0 hw16 hfit (by omega) (by omega))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ le_rfl (fun c1 hc1 => ?_) rfl (by simp only [wireInnerLd_length]; omega)
    (by unfold wireInnerX; omega)
  refine sTB (pkParse_detTB (oF + 5) hb0.left.left.right hbase fp hp x q0 bs m0 B hw hBlob
      (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (by dsimp only [B]; unfold wireInnerX; omega))
    hc1 (fun c2 hc2 => ?_) (by simp only [wireInnerLd_length]) (by simp only [wireInnerLd_length]; omega)
    (by unfold wireInnerX; omega)
  let F := 43 + bs.length / 128; let sf := runFrom F bs.length bs (PkSt.init m0 hp)
  change PkRealizes w fp hp x bs.length m0 q0 sf c2 at hc2
  have runSome : ∀ (slice : List (BitVec 8)) (pos : Nat),
      (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = some slice →
      pos + slice.length ≤ bs.length → (bs.drop pos).take slice.length = slice →
      ∀ c3, WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 m0 q0 c3 →
      DetTAt (spec := spec) w M p (oF + 196) 64 c3
        (fun c' => c'.queries = q0 ∧
          FinPost (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.opt (.base (.bytes 32)))
            hbase dst (wireInnerX bs.length) ((atomicPureOps ℓ Pt).eval .wireInnerBytes bs) c c')
        (38 * slice.length + 24) B := fun slice pos heval hle hslice c3 hc3 => by
    have hd_sl := Nat.div_le_self (9 * slice.length) w
    have hsrc : ∀ i, i < 9 * pos + 9 * slice.length → x + 1 + i / w < hp := fun i hi => by
      have := Nat.div_le_div_right (c := w) (show i ≤ 9 * bs.length by omega); omega
    exact sTBe (wireInnerOut_some_raw_detTB dst (oF + 196) hbOut fp hp x pos slice.length q0 B m0 hw16
        (by omega) hsrc (fits_mono hfit' (by omega))
        (fits_mono hfit' (by have := Nat.div_le_div_right (c := w) (show 9 * pos + 9 * slice.length ≤ 9 * bs.length by omega); omega))
        (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (by dsimp only [B]; unfold wireInnerX; omega))
      hc3 (fun _ ⟨m1, hq4, hF4, hH4, hm4, hlow1, hhd1, hbits1, hinv1⟩ =>
        optBytesSlice_post (ℓ := ℓ) (Pt := Pt) hw0 heval (by omega) hbh (by unfold wireInnerX; omega)
          hfit hBlob hle hslice hsrc hq4 hF4 hH4 hm4 hlow1 hhd1 hbits1 hinv1)
      rfl rfl le_rfl
  have hc2' : ∀ pc', PkPreEnd w fp hp x bs.length m0 q0 sf (goto (exec (.const u2 22) c2) pc') := fun _ => hc2.1
  cases hdec : e2eDecodePreKeyMsg bs with
  | some m =>
    obtain ⟨hcore, hslots⟩ := runFrom_pk_decode_some (F := F) rfl hdec m0 hp le_rfl
    obtain ⟨innerPos, hs4, hle, hslice⟩ := hslots.2.2.2.2.1; have hs5 := hslots.2.2.2.2.2.1
    have hSel : DetTAt (spec := spec) w M p (oF + 176) 20 c2
        (WireSelSt w fp hp x (9 * innerPos) (9 * innerPos + 9 * m.inner.length) 0 m0 q0) 13 B :=
      detTAt_const_ite_cases True u2 22 hbSel (fits_two_pow_le hw16 (by decide))
        (by simp [condHolds, exec, set_regs, hc2.1.2.2.2.2.2.2.2.2.1]; show sf.core.st = 22; rw [hcore])
        (fun _ hbT => by
          have hc0 := hc2' (oF + 176 + 1 + wireInnerWhisperChk.length + 2)
          generalize goto (exec (.const u2 22) c2) (oF + 176 + 1 + wireInnerWhisperChk.length + 2) = c0 at hc0 ⊢
          obtain ⟨hq2, hfp2, hhp2, hW2, hM2, hB2, hA2, _, _, _, _, _, hlow2, hsl2⟩ := hc0
          have hm4 : c0.data.mem (hp + 4) = 9 * innerPos := (hsl2 4).trans hs4
          have hm5 : c0.data.mem (hp + 5) = m.inner.length := (hsl2 5).trans hs5
          have hf9m : Fits w (m.inner.length * 9) := fits_mono hfit' (by omega)
          have hf9e : Fits w (9 * innerPos + m.inner.length * 9) := fits_mono hfit' (by omega)
          refine detTAt_csym_ns_end hbT (by csym_run_d wireInnerPrekeySel)
            (by csym_safe [hhp2, hm4, hm5]) (by csym_touch [hhp2]; all_goals (dsimp only [B]; unfold wireInnerX; omega))
            (fun c3 hq3 hr3 hm3 =>
              ⟨hq3.trans hq2, (csym_reg_keep hr3 regFp).trans hfp2, (csym_reg_keep hr3 regHp).trans hhp2,
               (csym_reg_keep hr3 xW).trans hW2, (csym_reg_keep hr3 xMask).trans hM2,
               (csym_reg_keep hr3 xB).trans hB2, (csym_reg_keep hr3 xA).trans hA2,
               by csym_reg hr3 [hhp2, hm4], by csym_reg hr3 [hhp2, hm4, hm5]; omega, by csym_reg hr3 [],
               fun z hz => by rw [hm3]; exact hlow2 z hz⟩) rfl (by omega) (by simp [wireInnerPrekeySel]))
        (fun h => (h trivial).elim) (by simp [wireInnerWhisperChk, wireInnerPrekeySel]) (by omega)
    exact detTAt_step hSel rfl
      (fun c3 hc3 => detTAt_reidx (runSome m.inner innerPos (wireInnerBytes_eval_prekey ℓ Pt bs m hdec) hle hslice c3 hc3)
        rfl (by simp only [wireInnerLd_length]) (by unfold wireInnerX; omega))
      (by simp only [wireInnerLd_length]; omega) (by unfold wireInnerX; omega)
  | none =>
    let flag := (9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5)
    have hst23 : sf.core.st = 23 := runFrom_pk_decode_none (F := F) rfl hdec m0 hp le_rfl
    have hand : m0 (x + 1) &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hxor : (m0 (x + 1) &&& 511) ^^^ 5 < 512 := Nat.xor_lt_two_pow (n := 9) hand (by decide)
    have hSel : DetTAt (spec := spec) w M p (oF + 176) 20 c2 (WireSelSt w fp hp x 9 (9 * bs.length) flag m0 q0) 10 B :=
      detTAt_const_ite_cases False u2 22 hbSel (fits_two_pow_le hw16 (by decide))
        (by simp [condHolds, exec, set_regs, hc2.1.2.2.2.2.2.2.2.2.1, hst23]) (fun h => h.elim)
        (fun _ hbE => by
          have hc0 := hc2' (oF + 176 + 2)
          generalize goto (exec (.const u2 22) c2) (oF + 176 + 2) = c0 at hc0 ⊢
          obtain ⟨hq2, hfp2, hhp2, hW2, hM2, hB2, hA2, hE2, _, _, _, _, hlow2, _⟩ := hc0
          have hm1 : c0.data.mem (x + 1) = m0 (x + 1) := hlow2 (x + 1) (by omega)
          refine detTAt_csym_ns_end hbE (by csym_run_d wireInnerWhisperChk)
            (by csym_safe [hA2, hB2, hE2, hm1]) (by csym_touch [hA2])
            (fun c3 hq3 hr3 hm3 =>
              ⟨hq3.trans hq2, (csym_reg_keep hr3 regFp).trans hfp2, (csym_reg_keep hr3 regHp).trans hhp2,
               (csym_reg_keep hr3 xW).trans hW2, (csym_reg_keep hr3 xMask).trans hM2,
               (csym_reg_keep hr3 xB).trans hB2, (csym_reg_keep hr3 xA).trans hA2,
               by csym_reg hr3 [], (csym_reg_keep hr3 xE).trans hE2,
               by csym_reg hr3 [hA2, hB2, hE2, hm1]; rfl,
               fun z hz => by dsimp only [goto]; rw [hm3]; exact hlow2 z hz⟩)
            rfl (by omega) (by simp [wireInnerWhisperChk]))
        (by simp [wireInnerWhisperChk, wireInnerPrekeySel]) (by omega)
    have hflag_eq : flag = (10 - (BitCodec.encode bs).length) + ((m0 (x + 1) &&& 511) ^^^ 5) := by
      dsimp only [flag]; rw [enc_len]; omega
    exact detTAt_step hSel rfl (fun c3 hc3 => by
      by_cases hWh : ∃ body, bs = wireWhisper :: body
      · obtain ⟨body, hbe⟩ := hWh
        have hflag0 : flag = 0 := by rw [hflag_eq]; exact (whisper_flag_zero_iff hw16 m0 (x + 1) bs hBlob.2.2.2).mpr ⟨body, hbe⟩
        have hc3' : WireSelSt w fp hp x (9 * 1) (9 * 1 + 9 * body.length) 0 m0 q0 c3 := by
          rw [hflag0, show 9 * bs.length = 9 * 1 + 9 * body.length by rw [hbe]; simp [List.length_cons]; omega] at hc3; exact hc3
        exact detTAt_reidx (runSome body 1 (by rw [hbe]; exact wireInnerBytes_eval_whisper ℓ Pt body (hbe ▸ hdec))
          (by rw [hbe]; simp [List.length_cons]; omega) (by rw [hbe]; simp) c3 hc3')
          rfl (by simp only [wireInnerLd_length]) (by rw [hbe]; unfold wireInnerX; simp [List.length_cons]; omega)
      · have hflag_nz : flag ≠ 0 := by rw [hflag_eq]; exact fun hz => hWh ((whisper_flag_zero_iff hw16 m0 (x + 1) bs hBlob.2.2.2).mp hz)
        exact detTAt_reidx (sTBe
          (wireInnerOut_none_raw_detTB dst (oF + 196) hbOut fp hp x 9 (9 * bs.length) flag q0 B m0 hw16 hflag_nz
            (by omega) (fits_mono hfit' (by omega)) (by dsimp only [B]; unfold wireInnerX; omega))
          hc3 (fun _ ⟨hq4, hF4, hH4, hm0, hlo4⟩ => ⟨hq4, hF4, by rw [hH4], by rw [hH4]; omega, hlo4, by
            rw [wireInnerBytes_eval_none ℓ Pt bs hdec hWh, hm0]; rfl⟩) rfl rfl le_rfl)
          rfl (by simp only [wireInnerLd_length]) (by unfold wireInnerX; omega))
      (by simp only [wireInnerLd_length]; omega) (by unfold wireInnerX; omega)

end Det

section Table

set_option linter.unusedSimpArgs false in
theorem sp_wireInnerOut {N dst o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : o + 64 ≤ N) :
    SmallP N (wireInnerOut dst o) := by smallp_auto

set_option linter.unusedSimpArgs false in
private theorem wideSum_wireInnerFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst ≤ N) (ho : oF + 260 ≤ N) : wideSum N (wireInnerFin w dst oF) ≤ 800 := by
  widesum_auto [wideSum_pkParse]

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeWireInner (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => wireInnerFin w dst oF)

@[expose] def wireInnerBytesOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .wireInnerBytes where
  code := codeWireInner w; len := (· + 260); req := opReq; x v := wireInnerX v.length

private theorem wireInner_both [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (wireInnerBytesOp ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B ∧
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (wireInnerBytesOp ℓ Pt w) :=
  unaryDetTB_both (wireInnerFin w) 260 (wireInnerFin_length w) (fun v => wireInnerX v.length)
    fun _ dst room oF hb bs hrm hblk => wireInnerFin_detTB ℓ Pt bs hb dst room oF hrm hw hblk

@[expose] def atomicWireInnerTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .wireInnerBytes => some (wireInnerBytesOp ℓ Pt w)
  | _ => none

private theorem atomicWireInnerTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicWireInnerTbl ℓ Pt w o = some io) :
    ∃ heq : o = .wireInnerBytes, heq ▸ io = wireInnerBytesOp ℓ Pt w := by
  cases o with | wireInnerBytes => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicWireInnerTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicWireInnerTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicWireInnerTbl_supp ℓ Pt w) (wireInner_both ℓ Pt w B hw).1

theorem atomicWireInnerTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicWireInnerTbl ℓ Pt w) :=
  singleTbl_OKT (atomicWireInnerTbl_supp ℓ Pt w) (wireInner_both ℓ Pt w B hw).2

theorem atomicWireInnerTbl_covers_wireInnerBytes (w : Nat) :
    (atomicWireInnerTbl ℓ Pt w).Covers AtomicPureOp.wireInnerBytes := Option.some_ne_none _

theorem atomicWireInnerTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .wireInnerBytes v ≤ s .wireInnerBytes v) :
    TblBnd (atomicWireInnerTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 260 N (fun _ => 800) :=
  singleTbl_bnd_un (atomicWireInnerTbl_supp ℓ Pt w)
    (fun v => by
      have hcost : (atomicPureOps ℓ Pt).cost .wireInnerBytes = 96 := rfl
      have hio : v.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .wireInnerBytes v := by
        show v.length / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega
      have := hs v; show wireInnerX v.length ≤ 1377 * (atomicPureOps ℓ Pt).cost .wireInnerBytes + 1377 * s _ v
      unfold wireInnerX; rw [hcost]; omega)
    (by omega) le_rfl le_rfl (wireInnerFin_length w)
    (fun _ _ hd ho => wideSum_wireInnerFin hN hwN (by omega) ho)

end Table

end Computational.Proofs.WordRAM.Compile.InlineWireInner
