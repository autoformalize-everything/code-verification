/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.CompileRegimeInline

/-! # Inline whisper-wire header strip (`splitWhisperWire`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor unpackWords)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps)
open _root_.CryptoVerification.E2E (wireWhisper)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp regFp Repr BlobAt)
open Prims (exec execs execs_cons execs_nil)
open ExprCompile (Gen codeUn)
open CodeSize (wideSum)
open MacroWord.Nav (fits_mono set_regs set_mem)
open MacroWord.Ser (sEnc)
open MacroExt (opReq)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow InlineOp.OKT InlineTbl.OKT)
open Templates.BlobEqW (shift_mask_full shift_mask_full_lt shift_one_lt)
open Templates.BitStream (sb unpackWords_eq_iff_sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop fits_two_pow_le)
open Templates.ConvFin (encode_bv_length)
open Templates.BlobCopy (wordsFor_eq SegSt)
open Templates.BytesOps (enc_len blob_facts)
open Templates.SpqrAssemble (DetTB detTAt_intro detTAt_straight_end detTAt_step_detBT4
  detTAt_step_detBT4Ex detTAt_step_detBT4_end detTAt_rawIte_true detTAt_rawIte_false seg_loop_detBT4)
open InlineBytesOps (bx bx_le_io)
open RamSymExec.DetBT4 (DetBT4 maxFields)
open AutoCompileMiscInline (det_straight_both singleTbl_OK)
open CompileRegimeInline (unaryDetTB_both singleTbl_OKT singleTbl_bnd_un nat_xor_eq_zero_iff
  optBytesSlice_post)

theorem word0_and_511 {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat)
    (t : BitVec 8) (rest : List (BitVec 8))
    (hunp : unpackWords w m0 a (BitCodec.encode (t :: rest)).length = BitCodec.encode (t :: rest)) :
    m0 a &&& 511 = 1 + 2 * t.toNat := by
  have hw0 : 0 < w := by omega
  have hlen : 9 ≤ (BitCodec.encode (t :: rest)).length := by
    change 9 ≤ (true :: (BitCodec.encode t ++ BitCodec.encode rest)).length
    rw [List.length_cons, List.length_append, encode_bv_length]; omega
  have hsb := (unpackWords_eq_iff_sb hw0 m0 a (BitCodec.encode (t :: rest))).mp hunp
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi9 : i < 9
  · simp only [hi9, decide_true, Bool.and_true]
    have hbit := hsb i (by omega)
    unfold sb at hbit
    rw [Nat.div_eq_of_lt (by omega : i < w), Nat.mod_eq_of_lt (by omega : i < w), Nat.add_zero] at hbit
    rw [hbit]; cases i with
    | zero =>
      change (true :: (BitCodec.encode t ++ BitCodec.encode rest))[0] = _
      simp [Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_succ, show (1 + 2 * t.toNat) / 2 = t.toNat by omega]
      change (BitCodec.encode t ++ BitCodec.encode rest)[k]'(by rw [List.length_append, encode_bv_length]; omega) =
        t.toNat.testBit k
      rw [List.getElem_append_left (by rw [encode_bv_length]; omega)]
      change (List.ofFn fun j : Fin 8 => t.getLsbD j.val)[k]'(by simp; omega) = _
      rw [List.getElem_ofFn]; rfl
  · simp only [hi9, decide_false, Bool.and_false]
    have ht := t.isLt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 ≤ i by omega)
    exact (Nat.testBit_lt_two_pow (by omega)).symm

theorem whisper_flag_zero_iff {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat)
    (bs : List (BitVec 8)) (hunp : unpackWords w m0 a (BitCodec.encode bs).length = BitCodec.encode bs) :
    (10 - (BitCodec.encode bs).length) + ((m0 a &&& 511) ^^^ 5) = 0 ↔ ∃ body, bs = wireWhisper :: body := by
  have hlen := enc_len bs
  constructor
  · intro hz; have h2' : m0 a &&& 511 = 5 := nat_xor_eq_zero_iff.mp (by omega)
    cases bs with
    | nil => simp at hlen; omega
    | cons t body =>
      rw [word0_and_511 hw m0 a t body hunp] at h2'
      exact ⟨body, congrArg (· :: body) (BitVec.eq_of_toNat_eq (by change t.toNat = 2; omega))⟩
  · rintro ⟨body, rfl⟩
    rw [word0_and_511 hw m0 a wireWhisper body hunp, show wireWhisper.toNat = 2 from rfl]
    have hxor : (1 + 2 * 2) ^^^ 5 = 0 := by decide
    simp at hlen; omega

private theorem splitWhisperWire_eval_invalid (ℓ : Nat) (Pt : Type) (bs : List (BitVec 8))
    (h : ¬ ∃ body, bs = wireWhisper :: body) : AtomicPureOp.eval ℓ Pt .splitWhisperWire bs = none := by
  cases bs with
  | nil => rfl
  | cons t body =>
    by_cases ht : t = wireWhisper
    · exact (h ⟨body, congrArg (· :: body) ht⟩).elim
    · change (if t == wireWhisper then some body else none) = none; simp [ht]

@[expose] def whisperCheckCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .load u2 xA, .bin .add xA xA xB, .load u4 xA, .const xB 511, .bin .and u4 u4 xB,
   .const u5 5, .bin .xor u4 u4 u5, .const u3 10, .bin .sub u3 u3 u2, .bin .add u3 u3 u4, .const u4 0]

@[expose] def whisperValidSetup (w : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .copy xF regHp, .bin .add regHp regHp u5, .store xF regHp, .bin .sub xE u2 u5,
   .const xS 9, .bin .sub u3 u2 xS, .store regHp u3, .bin .add xD regHp u5, .const xP 0,
   .store xD xP, .const xW w, .bin .sub xMask xW u5, .bin .shiftLeft u2 u5 xMask,
   .bin .sub xMask u2 u5, .bin .add xMask u2 xMask]

@[expose] def whisperFinOpt (dst : Nat) : List (RAMInstr numRegs) :=
  [.load u1 regHp, .const u2 1, .bin .sub u1 u1 u2, .bin .div u1 u1 xW, .const u3 dst,
   .bin .add u3 regFp u3, .store u3 xF, .bin .add regHp regHp u1, .bin .add regHp regHp u2,
   .bin .add regHp regHp u2]

@[expose] def whisperValidArm (w dst oF : Nat) : List (RAMInstr numRegs) :=
  whisperValidSetup w ++ (copyLoop (oF + 35) ++ whisperFinOpt dst)

@[expose] def splitWhisperFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  whisperCheckCode dst ++
    (.branch (.eq u3 u4) (oF + 19) :: .store u1 u4 :: .jump (oF + 83) :: whisperValidArm w dst oF)

@[simp] theorem whisperFinOpt_length (dst : Nat) : (whisperFinOpt dst).length = 10 := rfl
@[simp] theorem whisperCheckCode_length (dst : Nat) : (whisperCheckCode dst).length = 16 := rfl
@[simp] theorem whisperValidSetup_length (w : Nat) : (whisperValidSetup w).length = 16 := rfl
@[simp] theorem whisperValidArm_length (w dst oF : Nat) : (whisperValidArm w dst oF).length = 64 := rfl
@[simp] theorem splitWhisperFin_length (w dst oF : Nat) : (splitWhisperFin w dst oF).length = 83 := rfl

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private abbrev WhisperCheckPost (fp hp dst x : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs u1 = fp + dst ∧ c.data.regs u2 = m0 x ∧ c.data.regs xA = x + 1 ∧
  c.data.regs xB = 511 ∧ c.data.regs u4 = 0 ∧
  c.data.regs u3 = (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5)

private theorem whisperCheck_detBT4 (dst oF : Nat) (hb : BlockAt p oF (whisperCheckCode dst))
    (q0 fp hp x extra B : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + extra))
    (hdst : fp + dst + 2 ≤ hp) (hx : x + 2 ≤ hp) (hB : hp ≤ B) :
    DetBT4 (spec := spec) w M p oF (whisperCheckCode dst) (maxFields (whisperCheckCode dst))
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (whisperCheckCode dst)) (fun _ c' => WhisperCheckPost fp hp dst x m0 q0 c')
      16 (fun _ => B) := by
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hand : m0 (x + 1) &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have hxor : (m0 (x + 1) &&& 511) ^^^ 5 < 512 := Nat.xor_lt_two_pow (n := 9) hand (by decide)
  ram_symexec using hb [whisperCheckCode] unfolding [WhisperCheckPost]
  all_goals try simp only [hfd1] at *
  all_goals simp only [*]
  all_goals first | rfl | omega | exact fits_mono hfit (by omega) | exact fits_two_pow_le hw (by omega)

set_option linter.unusedSimpArgs false in
private theorem whisperSetup_detBT4 (oS : Nat) (hb : BlockAt p oS (whisperValidSetup w))
    (q0 fp hp dst x Lx B : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hLx : m0 x = Lx) (hfLx : Fits w Lx) (hfh : Fits w (hp + 2)) (hB : hp + 2 < B) :
    DetBT4 (spec := spec) w M p oS (whisperValidSetup w) (maxFields (whisperValidSetup w))
      (WhisperCheckPost fp hp dst x m0 q0) (execs (whisperValidSetup w))
      (fun _ c' => SegSt w fp (hp + 1) (Lx - 9) (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 c' ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = 9 ∧ c'.data.regs xE = Lx - 1 ∧ c'.data.regs xF = hp)
      16 (fun _ => B) := by
  have hw1 : 1 ≤ w := by omega
  have hwfit : Fits w w := Nat.lt_two_pow_self
  refine ⟨hb, det_straight_both (whisperValidSetup w) oS hb
    fun c ⟨hq, hfp, hhp, hm, _, hu2, hxA, hxB, _, _⟩ => ?_,
    by ram_smallp [whisperValidSetup], by ram_qfree [whisperValidSetup]⟩
  rw [hLx] at hu2
  refine ⟨?_, ?_, execs_touchedBelow (by
    simp +decide only [whisperValidSetup, InstrsTouchedBelow, InstrTouchedBelow, exec,
      RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
      hhp, true_and, and_true]; omega)⟩
  · exec_simp [whisperValidSetup, hhp, hu2]
    exact ⟨fits_two_pow_le hw (by decide), fits_mono hfh (by omega), fits_mono hfLx (by omega),
      fits_two_pow_le hw (by decide), fits_mono hfLx (by omega), fits_mono hfh (by omega),
      fits_two_pow_le hw (by decide), hwfit, fits_mono hwfit (Nat.sub_le _ _),
      shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1⟩
  · exec_simp [SegSt, whisperValidSetup, hq, hfp, hhp, hm, hu2, hxA, hxB, shift_mask_full hw1]
    exact ⟨fun z hz => by rw [ite_eq_right (by omega), ite_eq_right (by omega)], by simp,
      fun _ hi => by omega, by simp⟩

theorem whisperFinOpt_detBT4 (o dst : Nat) (hb : BlockAt p o (whisperFinOpt dst))
    (fp hp1 Lb f B : Nat) (hw : 16 ≤ w) (hL : 1 ≤ Lb) (hfL : Fits w Lb)
    (hfd : Fits w (fp + dst)) (hfh : Fits w (hp1 + (Lb - 1) / w + 1 + 1))
    (hB : hp1 < B) (hfdB : fp + dst < B) :
    DetBT4 (spec := spec) w M p o (whisperFinOpt dst) (maxFields (whisperFinOpt dst))
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp1 ∧ c.data.regs xW = w ∧
        c.data.regs xF = f ∧ c.data.mem hp1 = Lb)
      (execs (whisperFinOpt dst))
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp1 + 1 + wordsFor w Lb ∧
        c'.data.mem = Function.update c.data.mem (fp + dst) f)
      10 (fun _ => B) := by
  have h1 : Fits w 1 := fits_two_pow_le hw (by decide)
  have hdstF : Fits w dst := fits_mono hfd (by omega)
  have hwf : wordsFor w Lb = (Lb - 1) / w + 1 := wordsFor_eq (by omega) hL
  ram_symexec using hb [whisperFinOpt]
  all_goals simp only [*]
  all_goals first
    | rfl | omega | exact fits_mono hfh (by omega) | exact fits_mono hfL (Nat.sub_le _ _)

private theorem splitWhisperFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (splitWhisperFin w dst oF)) :
    DetTB (spec := spec) w M p oF 83
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + bx bs.length)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (c.data.regs regHp)
          c.data.mem (.base (.bytes 32)) bs (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c c' => c'.queries = c.queries ∧
        Compose.FinPost (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.opt (.base (.bytes 32)))
          hbase dst (bx bs.length) ((atomicPureOps ℓ Pt).eval .splitWhisperWire bs) c c')
      (bx bs.length) (fun c => c.data.regs regHp + bx bs.length) := by
  have h' : BlockAt p oF (whisperCheckCode dst ++ ([RAMInstr.branch (.eq u3 u4) (oF + 19)] ++
      ([RAMInstr.store u1 u4] ++ ([RAMInstr.jump (oF + 83)] ++ whisperValidArm w dst oF)))) := hblk
  have hBr : p[oF + 16]? = some (.branch (.eq u3 u4) (oF + 16 + 1 + 2)) := h'.right.left.singleton
  have hJmp : p[oF + 16 + 1 + 1]? = some (.jump (oF + 16 + (1 + 2 + 64))) :=
    h'.right.right.right.left.singleton
  have hArm : BlockAt p (oF + 19) (whisperValidSetup w ++ (copyLoop (oF + 35) ++ whisperFinOpt dst)) :=
    h'.right.right.right.right
  have hw0 : 0 < w := by omega
  refine detTAt_intro fun c0 ⟨⟨hdr, _, hbh, hfit⟩, _, _, hBlob⟩ => ?_
  set q0 := c0.queries; set fp := c0.data.regs regFp; set hp := c0.data.regs regHp
  set m0 := c0.data.mem; set x := m0 (fp + (dst + 1)); let Bnd := hp + bx bs.length
  obtain ⟨hLx, _, hxh⟩ := blob_facts hw0 hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w)
  refine detTAt_step_detBT4
    (whisperCheck_detBT4 dst oF h'.left q0 fp hp x (bx bs.length) Bnd m0 hw hfit (by omega)
      (by omega) (by dsimp only [Bnd]; omega))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ le_rfl (fun c1 hChk => ?_) rfl (by simp) (by unfold bx; omega)
  simp only [whisperCheckCode_length]
  by_cases hOk : ∃ body, bs = wireWhisper :: body
  · obtain ⟨body, rfl⟩ := hOk
    have hflag0 : (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5) = 0 := by
      rw [hBlob.1]; exact (whisper_flag_zero_iff hw m0 (x + 1) _ hBlob.2.2.2).mpr ⟨body, rfl⟩
    have hfit' := hfit; have hlen_cons : (wireWhisper :: body).length = body.length + 1 := rfl
    rw [hlen_cons] at hLx hxh hfit'; unfold bx at hfit'
    let Lb := 9 * body.length + 1
    have hd_src := Nat.div_le_self (9 * (body.length + 1)) w; have hd_dst := Nat.div_le_self (9 * body.length) w
    refine detTAt_rawIte_true hBr hJmp (by simp [condHolds, hChk.2.2.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.2.2, hflag0])
      ?_ (by simp) (by unfold bx; omega)
    have hSet := whisperSetup_detBT4 (spec := spec) (M := M) (oF + 19) hArm.left q0 fp hp dst x
      (9 * (body.length + 1) + 1) Bnd m0 hw hLx (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
      (by dsimp only [Bnd]; rw [hlen_cons]; unfold bx; omega)
    rw [show 9 * (body.length + 1) + 1 - 9 = Lb by omega,
        show 9 * (body.length + 1) + 1 - 1 = 9 + 9 * body.length by omega] at hSet
    refine detTAt_step_detBT4 hSet (by simpa [WhisperCheckPost, goto] using hChk) le_rfl
      (fun c2 ⟨hSeg2, hxA2, hxS2, hxE2, hxF2⟩ => ?_) rfl (by simp) (by unfold bx; omega)
    have hsrc : ∀ i, i < 9 + 9 * body.length → x + 1 + i / w < hp := fun i hi => by
      have := Nat.div_le_div_right (c := w) (show i ≤ 9 * (body.length + 1) by omega); omega
    refine detTAt_step_detBT4Ex
      (seg_loop_detBT4 (oL := oF + 35) (Nbound := oF + 35 + 38) hArm.right.left fp (hp + 1) Lb Bnd
        (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 (x + 1) 9 body.length hp hw
        (fits_mono hfit' (by omega))
        (fits_mono hfit' (by rw [show 9 + 9 * body.length = 9 * (body.length + 1) by omega]; omega))
        (fits_mono hfit' (by omega))
        (fits_mono hfit' (by rw [Nat.zero_add]; omega)) (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
        (by rw [Nat.zero_add]; dsimp only [Bnd]; rw [hlen_cons]; unfold bx; omega) le_rfl)
      ⟨hSeg2, hxA2, hxS2, hxE2, hxF2⟩ le_rfl
      (fun c3 ⟨⟨hq1, hF', hH', hW', _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩, hxF'⟩ => ?_)
      (by simp) (by simp) (by rw [hlen_cons]; unfold bx; omega)
    exact detTAt_step_detBT4_end
      (whisperFinOpt_detBT4 (spec := spec) (M := M) (oF + 35 + 38) dst hArm.right.right fp (hp + 1) Lb hp Bnd hw
        (by omega) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
        (fits_mono hfit' (by show (hp + 1) + (9 * body.length) / w + 1 + 1 ≤ _; omega))
        (by dsimp only [Bnd]; rw [hlen_cons]; unfold bx; omega)
        (by dsimp only [Bnd]; rw [hlen_cons]; unfold bx; omega))
      ⟨hF', hH', hW', hxF', hhd1⟩ le_rfl
      (fun _ ⟨hq2, hF2, hH2, hm2⟩ =>
        optBytesSlice_post (ℓ := ℓ) (Pt := Pt) (pos := 1) hw0 (by show (if wireWhisper == wireWhisper then some body else none) = some body; simp)
          (by omega) hbh (by rw [hlen_cons]; unfold bx; omega) hfit hBlob
          (by rw [hlen_cons]; omega) (by simp) (fun i hi => hsrc i (by omega))
          (hq2.trans hq1) hF2 hH2 hm2 hlow1 hhd1 hbits1 hinv1)
      (by simp) (by simp) (by rw [hlen_cons]; unfold bx; omega)
  · have hflag_nz : (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5) ≠ 0 := by
      rw [hBlob.1]; exact fun hz => hOk ((whisper_flag_zero_iff hw m0 (x + 1) bs hBlob.2.2.2).mp hz)
    refine detTAt_rawIte_false hBr hJmp
      (by simp only [condHolds, hChk.2.2.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.2.2, decide_eq_false_iff_not]; exact hflag_nz)
      ?_ (by simp) (by unfold bx; omega)
    obtain ⟨hq1, hfp1, hhp1, hm1, hu1, _, _, _, hu4, _⟩ := hChk
    refine detTAt_straight_end h'.right.right.left ⟨trivial, trivial⟩
      ⟨by simp only [InstrTouchedBelow, goto, hu1]; omega, trivial⟩
      ⟨by simp [goto, execs_cons, execs_nil, exec, hq1, q0],
       by simp [goto, execs_cons, execs_nil, exec, hfp1, fp],
       by simp [goto, execs_cons, execs_nil, exec, hhp1, hp],
       by simp [goto, execs_cons, execs_nil, exec, hhp1, hp],
       fun a _ hne => by simp [goto, execs_cons, execs_nil, exec, hm1, hu1, fp, m0, hne], ?_⟩
      rfl rfl (by unfold bx; omega)
    change Repr w (@sEnc (atomicSig ℓ Pt) _) hbase _ _ (.opt (.base (.bytes 32)))
      (AtomicPureOp.eval ℓ Pt .splitWhisperWire bs) _
    rw [splitWhisperWire_eval_invalid ℓ Pt bs hOk]
    simp only [goto, execs_cons, execs_nil, exec, hu1, hu4, fp, Function.update_self]; rfl

end Det

section Table

variable (ℓ : Nat) (Pt : Type)

set_option linter.unusedSimpArgs false in
private theorem wideSum_splitWhisperFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst ≤ N) (ho : oF + 83 ≤ N) : wideSum N (splitWhisperFin w dst oF) ≤ 22 := by widesum_auto

@[expose] def codeSplitWhisper (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => splitWhisperFin w dst oF)

@[expose] def splitWhisperWireOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .splitWhisperWire where
  code := codeSplitWhisper w; len := (· + 83); req := opReq; x v := bx v.length

private theorem splitWhisper_both [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    (splitWhisperWireOp ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B ∧
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (splitWhisperWireOp ℓ Pt w) :=
  unaryDetTB_both (splitWhisperFin w) 83 (splitWhisperFin_length w) (fun v => bx v.length)
    fun _ dst room oF hb bs hrm hblk => splitWhisperFin_detTB ℓ Pt bs hb dst room oF hrm hw hblk

@[expose] def atomicSplitWhisperTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .splitWhisperWire => some (splitWhisperWireOp ℓ Pt w)
  | _ => none

private theorem atomicSplitWhisperTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicSplitWhisperTbl ℓ Pt w o = some io) :
    ∃ heq : o = .splitWhisperWire, heq ▸ io = splitWhisperWireOp ℓ Pt w := by
  cases o with | splitWhisperWire => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicSplitWhisperTbl_OK [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    (atomicSplitWhisperTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSplitWhisperTbl_supp ℓ Pt w) (splitWhisper_both ℓ Pt w B hw).1

theorem atomicSplitWhisperTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSplitWhisperTbl ℓ Pt w) :=
  singleTbl_OKT (atomicSplitWhisperTbl_supp ℓ Pt w) (splitWhisper_both ℓ Pt w B hw).2

theorem atomicSplitWhisperTbl_covers_splitWhisperWire (w : Nat) :
    (atomicSplitWhisperTbl ℓ Pt w).Covers AtomicPureOp.splitWhisperWire := Option.some_ne_none _

theorem atomicSplitWhisperTbl_bnd22 (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .splitWhisperWire v ≤ s .splitWhisperWire v) :
    TblBnd (atomicSplitWhisperTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 83 N (fun _ => 22) :=
  singleTbl_bnd_un (atomicSplitWhisperTbl_supp ℓ Pt w)
    (fun v => bx_le_io (by show 1 ≤ 2; omega)
      (by show (v.length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega) (hs v))
    (by omega) le_rfl le_rfl (splitWhisperFin_length w)
    (fun _ _ hd ho => wideSum_splitWhisperFin hN hwN (by omega) ho)

end Table

end Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
