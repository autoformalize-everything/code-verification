/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink2  -- proof-setup: allow-public-import

/-!
# Tight Linear Bank-Relocation & Linker Program-Size Bounds (`PqMFTightReloc`)

Untrusted, proofs only. Sharp linear raw-program, `relocProg`, `Link1Params.prog`, and
`linkProg1`/`linkProg2` size bounds for `numRegs = 16` phase programs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightReloc

open OracleSpec
open CodeSize (fmax wideBits wideSum wideSum_cons)
open DescBits (natFieldBits_mono natFieldBits_two_pow natToBits_length_le_iff)
open Interface (numRegs)
open Link.NativePhaseReloc (CapMode clampBootHeader clampBootHeader_length clampCapCode
  concatPackToACode constBootHeader constBootHeader_length fA fR linkRegs natFieldBits_add_le
  natFieldBits_sysReg_le packBits_length packBits_mem_lt queryDispatchLen ramInstrBits_ge_six
  ramLoadAtBankCode regALen regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr
  regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero relocHaltCode
  relocInstr relocInstrLen relocInstr_length relocInstr_ramInstrBits_le relocOff relocProg
  relocProgAux relocProg_length relocProg_length_eq_relocOff relocQueryLen relocTarget
  streamAppendCode sysReg)
open Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Link.TransducerLink1 (FallbackSpec Link1Params boolLoadAtBankCode embA1 zeroWordsCode
  zeroWordsCode_length)
open Link.TransducerLink2 (Link2Params advDispBasePC advHaltSitesAux advQuerySitesAux
  bitSliceAppendCode compileAdvUnit compileAdvUnit_instrSum_le_gen compileAdvUnit_length_le
  copyWordsCode copyWordsCode_length copyWordsLoop embA2 linkProg1 linkProg1_segments linkProg2
  linkProg2_segments packBoolBitCode segHAndFinPrep2 segHAndFinPrep2_length segHPre1
  segHPre1_length segPostInit1 segPostPost2 segPostPost2_length segPostPre1 segPostPre1_length
  segPostRes2 segPostRes2_length segPre2 segPre2_length segPreInit1 segPreInit1_length segQPre1
  segQPre1_length segQPre2 segQPre2_length shift1WordCode wordShiftRight1Code writeConstWordsCode)
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMInstr RAMProgram TwoStageRAMTransducer
  natFieldBits packBits ramInstrBits ramProgramBits wordsFor)

/-! ## §1. Instruction-Class Counters (`countQuery`, `countHalt`, `countMacro`, `NoQHM`) -/

@[expose] def countQuery {r : ℕ} : RAMProgram r → ℕ
  | [] => 0 | .query _ _ _ _ :: tl => countQuery tl + 1 | _ :: tl => countQuery tl

@[expose] def countHalt {r : ℕ} : RAMProgram r → ℕ
  | [] => 0 | .halt _ _ :: tl => countHalt tl + 1 | _ :: tl => countHalt tl

@[expose] def countMacro {r : ℕ} : RAMProgram r → ℕ
  | [] => 0 | .macro _ _ _ _ _ :: tl => countMacro tl + 1 | _ :: tl => countMacro tl

@[expose] def isQHM {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ | .halt _ _ | .macro _ _ _ _ _ => true | _ => false

@[expose] def NoQHM {r : ℕ} (p : RAMProgram r) : Prop :=
  countQuery p = 0 ∧ countHalt p = 0 ∧ countMacro p = 0

@[simp] theorem countQuery_nil {r : ℕ} : countQuery ([] : RAMProgram r) = 0 := rfl
@[simp] theorem countHalt_nil {r : ℕ} : countHalt ([] : RAMProgram r) = 0 := rfl
@[simp] theorem countMacro_nil {r : ℕ} : countMacro ([] : RAMProgram r) = 0 := rfl

theorem countQuery_append {r : ℕ} (p q : RAMProgram r) :
    countQuery (p ++ q) = countQuery p + countQuery q := by
  induction p with | nil => simp [countQuery] | cons hd _ ih => cases hd <;> simp only [List.cons_append, countQuery, ih]; omega

theorem countHalt_append {r : ℕ} (p q : RAMProgram r) :
    countHalt (p ++ q) = countHalt p + countHalt q := by
  induction p with | nil => simp [countHalt] | cons hd _ ih => cases hd <;> simp only [List.cons_append, countHalt, ih]; omega

theorem countMacro_append {r : ℕ} (p q : RAMProgram r) :
    countMacro (p ++ q) = countMacro p + countMacro q := by
  induction p with | nil => simp [countMacro] | cons hd _ ih => cases hd <;> simp only [List.cons_append, countMacro, ih]; omega

theorem noQHM_nil {r : ℕ} : NoQHM ([] : RAMProgram r) := ⟨rfl, rfl, rfl⟩

theorem noQHM_cons {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isQHM i = false) (hp : NoQHM p) : NoQHM (i :: p) := by
  cases i <;> simp [isQHM] at hi; all_goals exact ⟨hp.1, hp.2.1, hp.2.2⟩

theorem noQHM_append {r : ℕ} {p q : RAMProgram r} (hp : NoQHM p) (hq : NoQHM q) :
    NoQHM (p ++ q) :=
  ⟨by rw [countQuery_append, hp.1, hq.1], by rw [countHalt_append, hp.2.1, hq.2.1],
   by rw [countMacro_append, hp.2.2, hq.2.2]⟩

theorem noQHM_of_all {r : ℕ} :
    ∀ {p : RAMProgram r}, p.all (fun i => !isQHM i) = true → NoQHM p
  | [], _ => noQHM_nil
  | _ :: _, h => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact noQHM_cons h.1 (noQHM_of_all h.2)

/-! ## §2. Sharp Raw `RAMProgram 16` & `relocProg` Bounds -/

theorem natFieldBits_fin16 (d : Fin numRegs) : natFieldBits d.val ≤ 10 ∧ d.val ≤ 15 := by
  have hd : d.val < 16 := by simpa [numRegs] using d.isLt
  have := (natToBits_length_le_iff d.val 4).2 hd; unfold natFieldBits; omega

private theorem natFieldBits_fR_fin16 {r_A : ℕ} (d : Fin numRegs) :
    natFieldBits (fR (r_R := numRegs) (r_A := r_A) d).val ≤ 14 := by
  have hd : d.val < 16 := by simpa [numRegs] using d.isLt
  exact le_trans (natFieldBits_le_of_lt_pow (k := 6) (by simp [fR]; omega)) (by decide)

private theorem wideBits_bound {N : ℕ} {i : RAMInstr numRegs} {v : ℕ} (h : v ≤ fmax i) :
    natFieldBits v ≤ natFieldBits N + wideBits N i := by
  unfold wideBits; split_ifs with hf
  · have := natFieldBits_mono (le_trans h hf); omega
  · have := natFieldBits_mono h; omega

private theorem ramProgramBits16_le_tight {N : ℕ} (_hN : 15 ≤ N) {p : RAMProgram numRegs}
    (hlen : p.length ≤ N) :
    ramProgramBits p ≤
      12 + natFieldBits N + p.length * max 44 (25 + natFieldBits N) + wideSum N p +
        19 * countMacro p := by
  have hIns : ∀ i : RAMInstr numRegs, ramInstrBits i ≤
      max 44 (25 + natFieldBits N) + wideBits N i +
        (match i with | .macro _ _ _ _ _ => 19 | _ => 0) := fun i => by
    have hf := natFieldBits_fin16
    rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, a, b⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t |
        ⟨⟨a, b⟩ | ⟨a, b⟩, t⟩ | ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩
    · have := hf d; have := wideBits_bound (N := N) (i := .const d v) (Nat.le_max_right _ _)
      dsimp only [ramInstrBits]; omega
    · have := hf d; have := hf s; dsimp only [ramInstrBits]; omega
    · have := hf d; have := hf a; have := hf b; dsimp only [ramInstrBits]; omega
    · have := hf d; have := hf a; dsimp only [ramInstrBits]; omega
    · have := hf a; have := hf s; dsimp only [ramInstrBits]; omega
    · have hwb := wideBits_bound (N := N) (i := .jump t) le_rfl
      dsimp only [ramInstrBits]; dsimp only [fmax] at hwb; omega
    · have := hf a; have := hf b
      have := wideBits_bound (N := N) (i := .branch (.eq a b) t)
        (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)); dsimp only [ramInstrBits]; omega
    · have := hf a; have := hf b
      have := wideBits_bound (N := N) (i := .branch (.lt a b) t)
        (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)); dsimp only [ramInstrBits]; omega
    · have := hf d; have := hf s; dsimp only [ramInstrBits]; omega
    · have := hf p; have := hf l; have := hf o; have := hf n; dsimp only [ramInstrBits]; omega
    · have := hf p; have := hf l; have := hf o; have := hf n
      have := wideBits_bound (N := N) (i := .macro m p l o n) (Nat.le_max_left _ _)
      dsimp only [ramInstrBits]; omega
    · have := hf p; have := hf l; dsimp only [ramInstrBits]; omega
  have hSum : ∀ q : RAMProgram numRegs, (q.map ramInstrBits).sum ≤
      q.length * max 44 (25 + natFieldBits N) + wideSum N q + 19 * countMacro q := fun q => by
    induction q with
    | nil => simp [wideSum, countMacro]
    | cons hd _ ih =>
        have hi := hIns hd
        simp only [List.map_cons, List.sum_cons, List.length_cons, wideSum_cons, Nat.succ_mul]
        cases hd <;> simp only [countMacro] at hi ⊢ <;> omega
  have hr : natFieldBits numRegs = 12 := by simpa [numRegs] using natFieldBits_two_pow 4
  have hl := natFieldBits_mono hlen; have hs := hSum p; unfold ramProgramBits; omega

private theorem relocProg_length_le_tight {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (p_R : RAMProgram r_R) (basePC exitPC abortPC : ℕ) :
    (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length ≤
      2 * p_R.length + 32 * countQuery p_R + 3 * countHalt p_R := by
  rw [relocProg_length]; induction p_R with
  | nil => simp [countQuery, countHalt]
  | cons hd _ ih =>
      have hi : relocInstrLen mode hd ≤
          2 + (match hd with | .query _ _ _ _ => 32 | .halt _ _ => 3 | _ => 0) := by
        cases hd <;> cases mode <;> simp [relocInstrLen, relocQueryLen, queryDispatchLen]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      cases hd <;> simp only [countQuery, countHalt] at hi ⊢ <;> omega

private theorem relocOff_le_sum_local {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R) (t : ℕ) :
    relocOff mode p_R t ≤ (p_R.map (relocInstrLen mode)).sum := by
  unfold relocOff
  have h := congrArg (fun xs => (xs.map (relocInstrLen mode)).sum) (List.take_append_drop t p_R)
  simp only [List.map_append, List.sum_append] at h; omega

private theorem relocOff_le_tight {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R) (t : ℕ) :
    relocOff mode p_R t ≤ 2 * p_R.length + 32 * countQuery p_R + 3 * countHalt p_R :=
  le_trans (by rw [relocProg_length (r_A := 0) 0 0 mode p_R 0 0 0]; exact relocOff_le_sum_local mode p_R t)
    (relocProg_length_le_tight (r_A := 0) 0 0 mode p_R 0 0 0)

private theorem relocInstr_ramInstrBits_le_tight {r_A : ℕ} (w n_q N₀ B_pc : ℕ) (mode : CapMode)
    (p_R : RAMProgram numRegs) (basePC exitPC abortPC curPC : ℕ) (instr : RAMInstr numRegs)
    (hExitB : natFieldBits exitPC ≤ B_pc) (hAbB : natFieldBits abortPC ≤ B_pc)
    (hCurB : ∀ u ≤ 34, natFieldBits (curPC + u) ≤ B_pc)
    (hOffB : ∀ t < p_R.length, natFieldBits (basePC + relocOff mode p_R t) ≤ B_pc) :
    ((relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC instr).map
        ramInstrBits).sum ≤
      max (max 76 (18 + natFieldBits N₀)) (33 + B_pc) + wideBits N₀ instr +
      (match instr with
        | .query _ _ _ _ => 1500 + 2 * w + 15 * B_pc | .halt _ _ => 140 + 2 * B_pc
        | .macro _ _ _ _ _ => 60 + natFieldBits N₀ | _ => 0) := by
  have hz : natFieldBits (regZero (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hb : natFieldBits (regBank (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have ho : natFieldBits (regOutPtr (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hl : natFieldBits (regOutLen (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have ht1 : natFieldBits (regTmp1 (r_R := numRegs) (r_A := r_A)).val ≤ 12 := natFieldBits_sysReg_le (by decide)
  have hf := @natFieldBits_fR_fin16 r_A
  have hTargB : ∀ t, natFieldBits (relocTarget mode p_R basePC abortPC t) ≤ B_pc := fun t => by
    unfold relocTarget; split_ifs with ht; exact hOffB t ht; exact hAbB
  cases instr with
  | const d v =>
      have := hf d; have := wideBits_bound (N := N₀) (i := .const d v) (Nat.le_max_right _ _)
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | copy d s | load d s | store d s | rand d s =>
      have := hf d; have := hf s
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | bin _ d i1 i2 =>
      have := hf d; have := hf i1; have := hf i2
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | jump t =>
      have := hTargB t
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | branch cnd t =>
      have := hTargB t; cases cnd with | eq i1 i2 | lt i1 i2 =>
        have := hf i1; have := hf i2
        simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | «macro» m p1 p2 p3 p4 =>
      have := hf p1; have := hf p2; have := hf p3; have := hf p4
      have := wideBits_bound (N := N₀) (i := .macro m p1 p2 p3 p4) (Nat.le_max_left _ _)
      simp only [relocInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | halt ptr len =>
      have := hf ptr; have := hf len; have := hCurB 3 (by decide)
      simp only [relocInstr, relocHaltCode, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ramInstrBits]; omega
  | query ptr len outR outLen =>
      have hq := (relocInstr_ramInstrBits_le (r_A := r_A) w n_q B_pc mode p_R basePC exitPC
        abortPC curPC (.query ptr len outR outLen) hExitB hAbB hCurB hOffB).1
      have := (natFieldBits_fin16 ptr).1; have := (natFieldBits_fin16 len).1
      have := (natFieldBits_fin16 outR).1; have := (natFieldBits_fin16 outLen).1
      have : ramInstrBits (.query ptr len outR outLen) ≤ 44 := by simp only [ramInstrBits]; omega
      dsimp only; omega

private theorem relocProg_ramInstrBits_le_tight {r_A : ℕ} (w n_q N₀ B_pc : ℕ) (mode : CapMode)
    (p_R : RAMProgram numRegs) (basePC exitPC abortPC : ℕ)
    (hExitB : natFieldBits exitPC ≤ B_pc) (hAbB : natFieldBits abortPC ≤ B_pc)
    (hMaxB : ∀ t ≤ basePC + (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length + 34,
      natFieldBits t ≤ B_pc) :
    ((relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).map ramInstrBits).sum ≤
      max (max 76 (18 + natFieldBits N₀)) (33 + B_pc) * p_R.length + wideSum N₀ p_R +
      (1500 + 2 * w + 15 * B_pc) * countQuery p_R + (140 + 2 * B_pc) * countHalt p_R +
      (60 + natFieldBits N₀) * countMacro p_R := by
  have hOffB : ∀ t < p_R.length, natFieldBits (basePC + relocOff mode p_R t) ≤ B_pc := fun t _ =>
    hMaxB _ (by have := relocOff_le_sum_local mode p_R t; rw [relocProg_length]; omega)
  have hAux : ∀ (curPC : ℕ) (rem : RAMProgram numRegs),
      curPC + (rem.map (relocInstrLen mode)).sum ≤
        basePC + (relocProg (r_A := r_A) w n_q mode p_R basePC exitPC abortPC).length →
      ((relocProgAux (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC rem).map
        ramInstrBits).sum ≤
        max (max 76 (18 + natFieldBits N₀)) (33 + B_pc) * rem.length + wideSum N₀ rem +
        (1500 + 2 * w + 15 * B_pc) * countQuery rem + (140 + 2 * B_pc) * countHalt rem +
        (60 + natFieldBits N₀) * countMacro rem := fun curPC rem => by
    induction rem generalizing curPC with
    | nil => intro _; simp [relocProgAux, wideSum, countQuery, countHalt, countMacro]
    | cons hd tl ih =>
        intro hBound
        have hSegLen := relocInstr_length (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC hd
        have hHead := relocInstr_ramInstrBits_le_tight (r_A := r_A) w n_q N₀ B_pc mode p_R
          basePC exitPC abortPC curPC hd hExitB hAbB
          (fun u hu => hMaxB _ (by simp only [List.map_cons, List.sum_cons] at hBound; omega)) hOffB
        have hTail := ih (curPC + (relocInstr (r_A := r_A) w n_q mode p_R basePC exitPC abortPC curPC hd).length)
          (by rw [hSegLen]; simp only [List.map_cons, List.sum_cons] at hBound; omega)
        simp only [relocProgAux, List.map_append, List.sum_append, List.length_cons,
          wideSum_cons, Nat.mul_succ]
        cases hd <;> simp only [countQuery, countHalt, countMacro, Nat.mul_succ] at hHead ⊢ <;> omega
  exact hAux basePC p_R (by rw [relocProg_length])

/-! ## §3. Raw Transducer Statistics Structures (`RawStats1`, `RawStats2`) -/

structure RawStats1 (N₀ L1 L2 L3 W Q H M : ℕ) (R : OracleRAMTransducer) : Prop where
  r_eq : R.r = numRegs
  len1_le : R.initP.length ≤ L1
  len2_le : R.handleP.length ≤ L2
  len3_le : R.finishP.length ≤ L3
  wide_le : wideSum N₀ R.initP + wideSum N₀ R.handleP + wideSum N₀ R.finishP ≤ W
  qrys_le : countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ Q
  hlts_le : countHalt R.initP + countHalt R.handleP + countHalt R.finishP ≤ H
  macs_le : countMacro R.initP + countMacro R.handleP + countMacro R.finishP ≤ M

structure RawStats2 (N₀ L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 M : ℕ)
    (R : TwoStageRAMTransducer) : Prop where
  r_eq : R.r = numRegs
  len1_le : R.initP.length ≤ L1
  len2_le : R.handlePreP.length ≤ L2
  len3_le : R.chDoneP.length ≤ L3
  len4_le : R.resumeP.length ≤ L4
  len5_le : R.handlePostP.length ≤ L5
  len6_le : R.finishP.length ≤ L6
  wide_le : wideSum N₀ R.initP + wideSum N₀ R.handlePreP + wideSum N₀ R.chDoneP +
      wideSum N₀ R.resumeP + wideSum N₀ R.handlePostP + wideSum N₀ R.finishP ≤ W
  qrys1_le : countQuery R.initP + countQuery R.handlePreP + countQuery R.chDoneP ≤ Q1
  qrys2_le : countQuery R.resumeP + countQuery R.handlePostP + countQuery R.finishP ≤ Q2
  hlts1_le : countHalt R.initP + countHalt R.handlePreP + countHalt R.chDoneP ≤ H1
  hlts2_le : countHalt R.resumeP + countHalt R.handlePostP + countHalt R.finishP ≤ H2
  macs_le : countMacro R.initP + countMacro R.handlePreP + countMacro R.chDoneP +
      countMacro R.resumeP + countMacro R.handlePostP + countMacro R.finishP ≤ M

theorem RawStats1.descBits_le {N₀ L1 L2 L3 W Q H M : ℕ} {R : OracleRAMTransducer}
    (hN₀ : 15 ≤ N₀) (hL1 : L1 ≤ N₀) (hL2 : L2 ≤ N₀) (hL3 : L3 ≤ N₀)
    (hs : RawStats1 N₀ L1 L2 L3 W Q H M R) :
    R.descBits ≤
      3 * (12 + natFieldBits N₀) + (L1 + L2 + L3) * max 44 (25 + natFieldBits N₀) + W + 19 * M := by
  cases R with | mk _ p1 p2 p3 _ _ _ _ =>
    obtain ⟨rfl, h1, h2, h3, hW, _, _, hM⟩ := hs; dsimp only at h1 h2 h3 hW hM
    have b1 := ramProgramBits16_le_tight hN₀ (le_trans h1 hL1)
    have b2 := ramProgramBits16_le_tight hN₀ (le_trans h2 hL2)
    have b3 := ramProgramBits16_le_tight hN₀ (le_trans h3 hL3)
    have hm := Nat.mul_le_mul_right (max 44 (25 + natFieldBits N₀))
      (show p1.length + p2.length + p3.length ≤ L1 + L2 + L3 by omega)
    dsimp only [OracleRAMTransducer.descBits]; simp only [Nat.add_mul] at hm ⊢; omega

theorem RawStats2.descBits_le {N₀ L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 M : ℕ}
    {R : TwoStageRAMTransducer} (hN₀ : 15 ≤ N₀) (hL1 : L1 ≤ N₀) (hL2 : L2 ≤ N₀) (hL3 : L3 ≤ N₀)
    (hL4 : L4 ≤ N₀) (hL5 : L5 ≤ N₀) (hL6 : L6 ≤ N₀)
    (hs : RawStats2 N₀ L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 M R) :
    R.descBits ≤
      6 * (12 + natFieldBits N₀) +
        (L1 + L2 + L3 + L4 + L5 + L6) * max 44 (25 + natFieldBits N₀) + W + 19 * M := by
  cases R with | mk _ p1 p2 p3 p4 p5 p6 _ _ _ _ _ _ _ _ =>
    obtain ⟨rfl, h1, h2, h3, h4, h5, h6, hW, _, _, _, _, hM⟩ := hs
    dsimp only at h1 h2 h3 h4 h5 h6 hW hM
    have b1 := ramProgramBits16_le_tight hN₀ (le_trans h1 hL1)
    have b2 := ramProgramBits16_le_tight hN₀ (le_trans h2 hL2)
    have b3 := ramProgramBits16_le_tight hN₀ (le_trans h3 hL3)
    have b4 := ramProgramBits16_le_tight hN₀ (le_trans h4 hL4)
    have b5 := ramProgramBits16_le_tight hN₀ (le_trans h5 hL5)
    have b6 := ramProgramBits16_le_tight hN₀ (le_trans h6 hL6)
    have hm := Nat.mul_le_mul_right (max 44 (25 + natFieldBits N₀))
      (show p1.length + p2.length + p3.length + p4.length + p5.length + p6.length ≤
        L1 + L2 + L3 + L4 + L5 + L6 by omega)
    dsimp only [TwoStageRAMTransducer.descBits]; simp only [Nat.add_mul] at hm ⊢; omega

/-! ## §4. Shared Bit-Bound Helpers for Link1 & Link2 Glue -/

section SharedGlueHelpers

private theorem natFieldBits_le_398_K {K x : ℕ} (hK : K ≤ 198) (hx : x < 2 ^ K) :
    natFieldBits x ≤ 398 := le_trans (natFieldBits_le_of_lt_pow hx) (by omega)

private theorem natFieldBits_add_small {a b : ℕ} (ha : a < 64) :
    natFieldBits (a + b) ≤ 14 + natFieldBits b :=
  le_trans (natFieldBits_add_le a b)
    (Nat.add_le_add_right (le_trans (natFieldBits_le_of_lt_pow (k := 6) ha) (by decide)) _)

private theorem p_length_mul_six_le_local {r : ℕ} (p : RAMProgram r) :
    6 * p.length ≤ (p.map ramInstrBits).sum := by
  induction p with
  | nil => simp
  | cons hd _ ih => have := ramInstrBits_ge_six hd; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem advQuerySitesAux_len_le {r_A : ℕ} (k : ℕ) (xs : RAMProgram r_A) :
    (advQuerySitesAux k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [advQuerySitesAux]
  | cons hd _ ih => have := ih (k + 1); cases hd <;> simp [advQuerySitesAux] <;> omega

private theorem advHaltSitesAux_len_le {r_A : ℕ} (k : ℕ) (xs : RAMProgram r_A) :
    (advHaltSitesAux k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [advHaltSitesAux]
  | cons hd _ ih => have := ih (k + 1); cases hd <;> simp [advHaltSitesAux] <;> omega

private def InstrLtB {r : ℕ} (regCap? : Option ℕ) (M : ℕ) : RAMInstr r → Bool :=
  let okR (x : Fin r) : Bool := match regCap? with | some c => decide (x.val < c) | none => true
  fun
  | .const d v => okR d && decide (v < M)
  | .copy d s | .load d s | .store d s | .rand d s | .halt d s => okR d && okR s
  | .bin _ d i j => okR d && okR i && okR j
  | .jump t => decide (t < M)
  | .branch (.eq i j) t | .branch (.lt i j) t => okR i && okR j && decide (t < M)
  | _ => false

private theorem ramInstrBits_sum_le_of_ltAll {r M regB C : ℕ} {regCap? : Option ℕ}
    (hM : M ≤ 2 ^ 198) (hC : 408 + 3 * regB ≤ C)
    (hR : ∀ x : Fin r, (match regCap? with | some c => decide (x.val < c) | none => true) = true →
      natFieldBits x.val ≤ regB) :
    ∀ (seg : RAMProgram r), seg.all (InstrLtB regCap? M) = true →
      (seg.map ramInstrBits).sum ≤ C * seg.length
  | [], _ => by simp
  | instr :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have h2 := ramInstrBits_sum_le_of_ltAll hM hC hR rest h.2
      have h1 : ramInstrBits instr ≤ C := by
        cases instr with
        | const d v =>
            simp only [InstrLtB, Bool.and_eq_true, decide_eq_true_eq] at h
            have := hR d h.1.1; have := natFieldBits_le_398_K le_rfl (lt_of_lt_of_le h.1.2 hM)
            simp only [ramInstrBits]; omega
        | copy d s | load d s | store d s | rand d s | halt d s =>
            simp only [InstrLtB, Bool.and_eq_true] at h
            have := hR d h.1.1; have := hR s h.1.2; simp only [ramInstrBits]; omega
        | bin _ d i j =>
            simp only [InstrLtB, Bool.and_eq_true] at h
            have := hR d h.1.1.1; have := hR i h.1.1.2; have := hR j h.1.2
            simp only [ramInstrBits]; omega
        | jump t =>
            simp only [InstrLtB, decide_eq_true_eq] at h
            have := natFieldBits_le_398_K le_rfl (lt_of_lt_of_le h.1 hM)
            simp only [ramInstrBits]; omega
        | branch cnd t =>
            cases cnd with | eq i j | lt i j =>
              simp only [InstrLtB, Bool.and_eq_true, decide_eq_true_eq] at h
              have := hR i h.1.1.1; have := hR j h.1.1.2
              have := natFieldBits_le_398_K le_rfl (lt_of_lt_of_le h.1.2 hM)
              simp only [ramInstrBits]; omega
        | query _ _ _ _ | «macro» _ _ _ _ _ => simp [InstrLtB] at h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

private theorem ramInstrBits_sum_le_of_sysAll {r M : ℕ} (hM : M ≤ 2 ^ 198) (seg : RAMProgram r)
    (h : seg.all (InstrLtB (some 32) M) = true) :
    (seg.map ramInstrBits).sum ≤ 450 * seg.length :=
  ramInstrBits_sum_le_of_ltAll (regB := 12) hM (by decide)
    (fun _ hx => le_trans (natFieldBits_le_of_lt_pow (k := 5) (by simpa using hx)) (by decide))
    seg h

private theorem ramInstrBits_sum_le_of_glueAll {r_R r_A M : ℕ} (hrR : r_R = numRegs)
    (hM : M ≤ 2 ^ 198) (seg : RAMProgram (linkRegs r_R (r_A + 2)))
    (h : seg.all (InstrLtB none M) = true) :
    (seg.map ramInstrBits).sum ≤ (704 + 3 * natFieldBits r_A) * seg.length :=
  ramInstrBits_sum_le_of_ltAll (regB := 14 + natFieldBits r_A) hM (by omega)
    (fun x _ => by
      have hx : x.val < 24 + numRegs + r_A := by have := x.isLt; simp only [linkRegs, hrR] at this; omega
      exact le_trans (natFieldBits_mono (Nat.le_of_lt hx)) (natFieldBits_add_small (by decide)))
    seg h

private theorem writeConstWordsCode_all {r : ℕ} (P : RAMInstr r → Bool)
    (regAddr regVal : Fin r) (M : ℕ)
    (hStep : ∀ a v, a < M → v < M →
      P (.const regAddr a) = true ∧ P (.const regVal v) = true ∧ P (.store regAddr regVal) = true) :
    ∀ (dstCur : ℕ) (ws : List ℕ), (∀ v ∈ ws, v < M) → dstCur + ws.length ≤ M →
      (writeConstWordsCode regAddr regVal dstCur ws).all P = true
  | _, [], _, _ => rfl
  | dstCur, v :: rest, hV, hD => by
      simp only [List.length_cons] at hD
      have hR := writeConstWordsCode_all P regAddr regVal M hStep (dstCur + 1) rest
        (fun u hu => hV u (List.mem_cons_of_mem _ hu)) (by omega)
      have hS := hStep dstCur v (by omega) (hV v List.mem_cons_self)
      simp [writeConstWordsCode, hS, hR]

private theorem packBits_lt_M {w M : ℕ} (hw : 2 ^ w ≤ M) (bs : List Bool) :
    ∀ v ∈ packBits w bs, v < M := fun _ hv => lt_of_lt_of_le (packBits_mem_lt bs hv) hw

end SharedGlueHelpers

local macro "lt_all" : tactic => `(tactic| (
  simp only [sysReg, List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true,
    InstrLtB, decide_eq_true_eq]
  (repeat' apply And.intro)
  all_goals first | exact trivial | omega))

/-! ## §5. Tight Link1 (`Link1Params.prog`) `ramProgramBits` Bound -/

theorem link1_ramProgramBits_le_tight {r_A : ℕ} (P : Link1Params numRegs r_A)
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode)
    (N₀ K_pc : ℕ) (_hN₀ : 15 ≤ N₀) (hK47 : K_pc ≤ 47)
    (hw192 : P.w ≤ 192) (hFbLen : P.fallbackLen ≤ 2 ^ 16)
    (hABits : ramProgramBits P.p_A < 2 ^ 192)
    (hConsts : P.bankBase < 2 ^ 192 ∧ P.bankSize < 2 ^ 192 ∧ P.stageBase < 2 ^ 192 ∧
      P.dfltBase < 2 ^ 192 ∧ P.abortOutBase < 2 ^ 192 ∧ P.abortOutLen < 2 ^ 192 ∧
      P.abortWordVal < 2 ^ 192 ∧ P.initWords < 2 ^ 192)
    (hRelocBound :
      2 * (P.p_init.length + P.p_handle.length + P.p_fin.length) +
      32 * (countQuery P.p_init + countQuery P.p_handle + countQuery P.p_fin) +
      3 * (countHalt P.p_init + countHalt P.p_handle + countHalt P.p_fin) +
      P.fallbackLen + 200 < 2 ^ K_pc) :
    let B_pc := 2 * K_pc + 2
    let cInstr := max (max 76 (18 + natFieldBits N₀)) (33 + B_pc)
    ramProgramBits P.prog ≤
      cInstr * (P.p_init.length + P.p_handle.length + P.p_fin.length) +
      (wideSum N₀ P.p_init + wideSum N₀ P.p_handle + wideSum N₀ P.p_fin) +
      (1500 + 2 * P.w + 15 * B_pc) *
        (countQuery P.p_init + countQuery P.p_handle + countQuery P.p_fin) +
      (140 + 2 * B_pc) * (countHalt P.p_init + countHalt P.p_handle + countHalt P.p_fin) +
      (60 + natFieldBits N₀) *
        (countMacro P.p_init + countMacro P.p_handle + countMacro P.p_fin) +
      516 * ramProgramBits P.p_A + 70000 := by
  intro B_pc cInstr
  have hFb := hFbSpec.len_eq P.fallbackPC
  have hP192 : (2 : ℕ) ^ 192 ≤ 2 ^ 198 := Nat.pow_le_pow_right (by decide) (by decide)
  have hPw : 2 ^ P.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hPowK47 : 2 ^ K_pc ≤ 2 ^ 47 := Nat.pow_le_pow_right (by decide) hK47
  have hO1 := relocOff_le_tight P.mode P.p_init P.p_init.length
  have hO2 := relocOff_le_tight P.mode P.p_handle P.p_handle.length
  have hO3 := relocOff_le_tight P.mode P.p_fin P.p_fin.length
  have hRL1 := relocProg_length_eq_relocOff (r_A := r_A + 1) P.w P.n_q P.mode P.p_init
    P.initBasePC P.initExitPC P.abortPC
  have hRL2 := relocProg_length_eq_relocOff (r_A := r_A + 1) P.w P.n_q P.mode P.p_handle
    P.handleBasePC P.handleExitPC P.abortPC
  have hRL3 := relocProg_length_eq_relocOff (r_A := r_A + 1) P.w P.n_q P.mode P.p_fin
    P.finBasePC P.finExitPC P.abortPC
  have hPCOrd : P.initExitPC ≤ P.advBasePC ∧ P.handleExitPC ≤ P.advBasePC ∧
      P.finExitPC ≤ P.advBasePC ∧ P.abortPC < P.advBasePC ∧ P.qHandlerPC < P.advBasePC ∧
      P.hHandlerPC < P.advBasePC ∧ P.loadQPC + 25 ≤ P.advBasePC ∧ P.qHandlerPC + 23 ≤ P.loadQPC ∧
      P.packBasePC + 46 ≤ P.advBasePC ∧ P.fallbackPC + P.fallbackLen ≤ P.advBasePC ∧
      P.initBasePC + relocOff P.mode P.p_init P.p_init.length = P.initExitPC ∧
      P.handleBasePC + relocOff P.mode P.p_handle P.p_handle.length = P.handleExitPC ∧
      P.finBasePC + relocOff P.mode P.p_fin P.p_fin.length = P.finExitPC ∧
      P.advBasePC + 34 < 2 ^ K_pc := by
    dsimp [Link1Params.abortPC, Link1Params.loadQPC, Link1Params.advBasePC, Link1Params.finExitPC,
      Link1Params.finBasePC, Link1Params.hHandlerPC, Link1Params.packBasePC, Link1Params.fallbackPC,
      Link1Params.handleExitPC, Link1Params.handleBasePC, Link1Params.qHandlerPC,
      Link1Params.initExitPC, Link1Params.initBasePC]; omega
  have hAdv47 : P.advBasePC + 34 < 2 ^ 47 := lt_of_lt_of_le hPCOrd.2.2.2.2.2.2.2.2.2.2.2.2.2 hPowK47
  have hPC : ∀ x < 2 ^ K_pc, natFieldBits x ≤ B_pc := fun _ hx => natFieldBits_le_of_lt_pow hx
  have hAbB := hPC P.abortPC (by omega)
  have hRel1 := relocProg_ramInstrBits_le_tight (r_A := r_A + 1) P.w P.n_q N₀ B_pc P.mode
    P.p_init P.initBasePC P.initExitPC P.abortPC (hPC _ (by omega)) hAbB
    (fun t ht => hPC t (by rw [hRL1] at ht; omega))
  have hRel2 := relocProg_ramInstrBits_le_tight (r_A := r_A + 1) P.w P.n_q N₀ B_pc P.mode
    P.p_handle P.handleBasePC P.handleExitPC P.abortPC (hPC _ (by omega)) hAbB
    (fun t ht => hPC t (by rw [hRL2] at ht; omega))
  have hRel3 := relocProg_ramInstrBits_le_tight (r_A := r_A + 1) P.w P.n_q N₀ B_pc P.mode
    P.p_fin P.finBasePC P.finExitPC P.abortPC (hPC _ (by omega)) hAbB
    (fun t ht => hPC t (by rw [hRL3] at ht; omega))
  have hPAL : P.p_A.length < 2 ^ 192 := by
    have := p_length_mul_six_le_local P.p_A; unfold ramProgramBits at hABits; omega
  have hAdvL : P.advSeg.length ≤ 15 * P.p_A.length + 2 := by
    have := compileAdvUnit_length_le (embA1 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB P.advBasePC P.qHandlerPC P.hHandlerPC P.abortPC P.p_A
    have := advQuerySitesAux_len_le 0 P.p_A; have := advHaltSitesAux_len_le 0 P.p_A
    dsimp only [Link1Params.advSeg]; omega
  have hEnd198 : P.advBasePC + P.advSeg.length < 2 ^ 198 := by omega
  have hEmbB : ∀ j : Fin r_A, natFieldBits (embA1 (r_R := numRegs) j).val ≤ 98 + natFieldBits j.val :=
    fun j => by
      have := natFieldBits_add_small (a := 22 + numRegs) (b := j.val) (by decide)
      rw [show (embA1 (r_R := numRegs) j).val = (22 + numRegs) + j.val by simp [embA1, fA]]; omega
  have hAbPtrB : natFieldBits (Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A)).val ≤
      14 + natFieldBits r_A := by
    rw [show (Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A)).val = (22 + numRegs) + r_A
      by simp [Link.TransducerLink1.regAbortPtr, fA]]
    exact natFieldBits_add_small (by decide)
  have hLRB : natFieldBits (linkRegs numRegs (r_A + 1)) ≤ 14 + natFieldBits r_A := by
    rw [show linkRegs numRegs (r_A + 1) = (23 + numRegs) + r_A by simp [linkRegs]; omega]
    exact natFieldBits_add_small (by decide)
  have hAdvBits : (P.advSeg.map ramInstrBits).sum ≤ 512 * ramProgramBits P.p_A :=
    Link1Params.compileAdvUnit_ramInstrBits_le_gen embA1 regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB P.advBasePC P.qHandlerPC P.hHandlerPC P.abortPC 198 P.p_A le_rfl
      (by simp [sysReg]) hEmbB (Nat.le_of_lt hEnd198) (by omega) (by omega)
      (by dsimp [Link1Params.abortPC]; decide)
  have hBoot : (P.bootAndAbortSeg.map ramInstrBits).sum ≤ 15000 + 3 * natFieldBits r_A := by
    have hB := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      (constBootHeader (r_R := numRegs) (r_A := r_A + 1) P.w (P.caps 0) (P.caps 1) (P.caps 2)
        (P.caps 3)) (by unfold constBootHeader; lt_all)
    have hC := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      (copyWordsCode (r := linkRegs numRegs (r_A + 1)) regOne regTmp1 regTmp2 regTmp3 regCur
        0 P.bankBase P.initWords 14) (by unfold copyWordsCode copyWordsLoop; lt_all)
    have hZ := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      (zeroWordsCode (r_R := numRegs) (r_A := r_A) 23 P.initWords) (by unfold zeroWordsCode; lt_all)
    have hM := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      ([.const regW P.w, .const regBank P.bankBase, .const regBankSz P.bankSize,
        .const regStage P.stageBase, .const Link.TransducerLink1.regAbortLen P.abortOutLen,
        .const regTmp1 P.abortWordVal, .jump 31] : RAMProgram (linkRegs numRegs (r_A + 1))) (by lt_all)
    have hA1 : ramInstrBits (.const (Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A))
        P.abortOutBase) ≤ 500 + natFieldBits r_A := by
      have := natFieldBits_le_398_K le_rfl (show P.abortOutBase < 2 ^ 198 by omega)
      simp only [ramInstrBits]; omega
    have hA2 : ramInstrBits (.store (Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A))
        (regTmp1 (r_R := numRegs) (r_A := r_A + 1))) ≤ 120 + natFieldBits r_A := by
      have : natFieldBits (regTmp1 (r_R := numRegs) (r_A := r_A + 1)).val ≤ 12 :=
        natFieldBits_sysReg_le (by decide)
      simp only [ramInstrBits]; omega
    have hA3 : ramInstrBits (.halt (Link.TransducerLink1.regAbortPtr (r_R := numRegs) (r_A := r_A))
        (Link.TransducerLink1.regAbortLen (r_R := numRegs) (r_A := r_A))) ≤ 120 + natFieldBits r_A := by
      have : natFieldBits (Link.TransducerLink1.regAbortLen (r_R := numRegs) (r_A := r_A)).val ≤ 12 :=
        natFieldBits_sysReg_le (by decide)
      simp only [ramInstrBits]; omega
    simp only [constBootHeader_length, copyWordsCode_length, zeroWordsCode_length,
      List.length_cons, List.length_nil] at hB hC hZ hM
    dsimp only [Link1Params.bootAndAbortSeg]
    simp only [List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil] at hM ⊢; omega
  have hQPre : (P.qPreSeg.map ramInstrBits).sum ≤ 21600 := by
    have := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl P.qPreSeg
      (by unfold Link1Params.qPreSeg ramLoadAtBankCode streamAppendCode; lt_all)
    have : P.qPreSeg.length = 48 := by unfold Link1Params.qPreSeg ramLoadAtBankCode streamAppendCode; rfl
    omega
  have hQPost : (P.qPostSeg.map ramInstrBits).sum ≤ 26146 := by
    have hDisp : advDispBasePC P.advBasePC P.p_A < 2 ^ 198 := by
      have : advDispBasePC P.advBasePC P.p_A ≤ P.advBasePC + P.advSeg.length := by
        simp [Link1Params.advSeg, compileAdvUnit, advDispBasePC]; omega
      omega
    have hFbB := hFbSpec.bits_le P.fallbackPC hw192 hConsts.2.2.2.1 (by omega)
    have pPre := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      ([.const regTmp1 (min P.nAns_A (2 ^ P.w - 1)), .branch (.lt regTmp1 regOutLen) P.fallbackPC,
        .jump P.packBasePC] : RAMProgram (linkRegs numRegs (r_A + 1))) (by lt_all)
    have pPost := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
      (concatPackToACode (r_R := numRegs) (r_A := r_A + 1) P.packBasePC ++
        [.jump (advDispBasePC P.advBasePC P.p_A)])
      (by unfold concatPackToACode streamAppendCode; lt_all)
    have hLen : (concatPackToACode (r_R := numRegs) (r_A := r_A + 1) P.packBasePC ++
        [RAMInstr.jump (advDispBasePC P.advBasePC P.p_A)]).length = 46 := by
      unfold concatPackToACode streamAppendCode; rfl
    dsimp only [Link1Params.qPostSeg]
    simp only [List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil] at pPre pPost ⊢; omega
  have hTail := ramInstrBits_sum_le_of_sysAll (M := 2 ^ 198) le_rfl
    (boolLoadAtBankCode (r_R := numRegs) (r_A := r_A) ++
      [RAMInstr.jump P.advBasePC, RAMInstr.halt regOutPtr regOutLen])
    (by unfold boolLoadAtBankCode; lt_all)
  have hTailL : (boolLoadAtBankCode (r_R := numRegs) (r_A := r_A) ++
      [RAMInstr.jump P.advBasePC, RAMInstr.halt regOutPtr regOutLen]).length = 7 := rfl
  have hPLenB : natFieldBits P.prog.length ≤ 398 := by
    rw [P.prog_length_eq hFb]; exact natFieldBits_le_398_K le_rfl hEnd198
  have hrAB : natFieldBits r_A ≤ ramProgramBits P.p_A := by unfold ramProgramBits; omega
  have hSumEq : (P.prog.map ramInstrBits).sum =
      (P.bootAndAbortSeg.map ramInstrBits).sum +
      ((relocProg (r_A := r_A + 1) P.w P.n_q P.mode P.p_init P.initBasePC P.initExitPC P.abortPC).map
        ramInstrBits).sum + (P.qPreSeg.map ramInstrBits).sum +
      ((relocProg (r_A := r_A + 1) P.w P.n_q P.mode P.p_handle P.handleBasePC P.handleExitPC
        P.abortPC).map ramInstrBits).sum + (P.qPostSeg.map ramInstrBits).sum +
      ((relocProg (r_A := r_A + 1) P.w P.n_q P.mode P.p_fin P.finBasePC P.finExitPC P.abortPC).map
        ramInstrBits).sum +
      ((boolLoadAtBankCode (r_R := numRegs) (r_A := r_A) ++
        [RAMInstr.jump P.advBasePC, RAMInstr.halt regOutPtr regOutLen]).map ramInstrBits).sum +
      (P.advSeg.map ramInstrBits).sum := by
    dsimp only [Link1Params.prog]
    simp only [List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil]; omega
  change natFieldBits (linkRegs numRegs (r_A + 1)) + natFieldBits P.prog.length +
    (P.prog.map ramInstrBits).sum ≤ _
  rw [hSumEq]; dsimp only [cInstr]; simp only [Nat.mul_add]; omega

/-! ## §6. Tight Link2 (`linkProg1`, `linkProg2`) `ramProgramBits` Bound -/

section Link2Tight

private theorem linkProg12_glue_bits_le_local (P : Link2Params) (R : TwoStageRAMTransducer)
    (hRr : R.r = numRegs) {r_A : ℕ} (p_A : RAMProgram r_A)
    (M : ℕ) (hM : M ≤ 2 ^ 198) (hM100 : 100 ≤ M) (hwM : 2 ^ P.w ≤ M) (hwLtM : P.w < M)
    (hBS2 : 2 ≤ P.bankSize) (hMemM : P.memTop < M) (hNIOM : P.nIO < M) (hNAnsM : P.nAns + 1 < M)
    (hQF1M : P.qFuel₁ < M) (hQF2M : P.qFuel₂ < M)
    (hDef : P.dChBits.length ≤ 64 ∧ P.dOutBits.length ≤ 64 ∧ P.dAnsBits.length ≤ 64)
    (hwCh : P.wCh ≤ 2) (hwOut : P.wOut ≤ 2) (hwAns1 : P.wAns1 ≤ 2) (hwAns2 : P.wAns2 ≤ 2)
    (hAdv1M : P.advBasePC₁ R < M) (hAdv2M : P.advBasePC₂ R < M)
    (hDisp1M : advDispBasePC (P.advBasePC₁ R) p_A < M)
    (hDisp2M : advDispBasePC (P.advBasePC₂ R) p_A < M)
    (hOrd1 : P.qHandlerPC₁ R < P.advBasePC₁ R ∧ P.hHandlerPC₁ R < P.advBasePC₁ R ∧
      P.abortPC₁ R < P.advBasePC₁ R)
    (hOrd2 : P.qHandlerPC₂ R < P.advBasePC₂ R ∧ P.hHandlerPC₂ R < P.advBasePC₂ R ∧
      P.abortPC₂ R < P.advBasePC₂ R) :
    let rL := linkRegs R.r (r_A + 2)
    let abH : RAMProgram rL := [.halt Link.TransducerLink2.regAbortPtr Link.TransducerLink2.regAbortLen]
    ((constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3) : RAMProgram rL).map
        ramInstrBits).sum +
      ((segPreInit1 P R r_A).map ramInstrBits).sum + ((segPostInit1 P R r_A).map ramInstrBits).sum +
      ((segQPre1 P R r_A).map ramInstrBits).sum + ((segPostPre1 P R p_A).map ramInstrBits).sum +
      ((segHPre1 P R r_A).map ramInstrBits).sum +
      (([ (.const regPaused 0 : RAMInstr rL), .halt regOutPtr regOutLen ]).map ramInstrBits).sum +
      (abH.map ramInstrBits).sum +
      ((clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3) : RAMProgram rL).map
        ramInstrBits).sum +
      ((segPre2 P R r_A).map ramInstrBits).sum + ((segPostRes2 P R p_A).map ramInstrBits).sum +
      ((segQPre2 P R r_A).map ramInstrBits).sum + ((segPostPost2 P R p_A).map ramInstrBits).sum +
      ((segHAndFinPrep2 P R r_A).map ramInstrBits).sum +
      (([ (.halt regOutPtr regOutLen : RAMInstr rL) ]).map ramInstrBits).sum +
      (abH.map ramInstrBits).sum ≤ 300000 + 300 * natFieldBits r_A := by
  intro rL abH
  have hMaskLt : 2 ^ P.w - 1 < M := by have := Nat.two_pow_pos P.w; omega
  have hMemSub : P.abortOutBase + 2 < M ∧ P.saveBase + P.saveWords + 2 < M ∧
      P.x2SaveBase + P.saveWords < M ∧ P.bSaveBase + 2 < M ∧ P.qSaveBase + P.saveWords < M ∧
      P.ioOutBase + P.bankSize < M ∧ P.bankBase + P.bankSize < M ∧ P.saveWords < M ∧
      2 ≤ P.saveWords := by
    simp only [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
      Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase,
      Link2Params.ioOutBase, Link2Params.bankBase, Link2Params.saveWords] at hMemM ⊢
    repeat' constructor <;> omega
  have hOrdAll : P.finPrepPC₂ R < P.advBasePC₂ R ∧ P.resRelocPC₂ ≤ P.advBasePC₂ R ∧
      71 + 3 * P.wOut = P.resRelocPC₂ ∧ P.qHandlerPC₁ R + 62 = P.preRelocPC₁ R ∧
      P.preRelocPC₁ R ≤ P.chDoneRelocPC₁ R ∧ P.chDoneRelocPC₁ R < P.advBasePC₁ R ∧
      P.postPrePC₁ R + (105 + 3 * P.wAns1) = P.hHandlerPC₁ R ∧
      P.postResPC₂ R + (53 + 3 * P.wAns2) = P.qHandlerPC₂ R ∧
      P.qHandlerPC₂ R + 56 = P.postRelocPC₂ R ∧ P.postRelocPC₂ R ≤ P.finPrepPC₂ R ∧
      P.postPostPC₂ R + (54 + 3 * P.wAns2) = P.hHandlerPC₂ R ∧
      P.finPrepPC₂ R + 52 = P.finRelocPC₂ R ∧ P.finRelocPC₂ R ≤ P.advBasePC₂ R := by
    simp [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁,
      Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁,
      Link2Params.preRelocPC₁, Link2Params.advBasePC₂, Link2Params.abortPC₂,
      Link2Params.finExitPC₂, Link2Params.finRelocPC₂, Link2Params.finPrepPC₂,
      Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
      Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂]; omega
  have mkWCg := fun (r1 r2 : Fin rL) =>
    writeConstWordsCode_all (InstrLtB none M) r1 r2 M (fun _ _ ha hv => by simp [InstrLtB, ha, hv])
  have mkWCs := fun (r1 r2 : Fin rL) (h1 : r1.val < 32) (h2 : r2.val < 32) =>
    writeConstWordsCode_all (InstrLtB (some 32) M) r1 r2 M
      (fun _ _ ha hv => by simp [InstrLtB, h1, h2, ha, hv])
  have hGP1 := ramInstrBits_sum_le_of_glueAll hRr hM (segPreInit1 P R r_A) (by
    unfold segPreInit1; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨mkWCg _ _ _ _ (packBits_lt_M hwM _) (by change P.abortOutBase + P.wCh ≤ M; omega),
      by lt_all⟩, by unfold copyWordsCode copyWordsLoop; lt_all⟩,
      by unfold Link.TransducerLink2.zeroWordsCode; lt_all⟩)
  have hGPre2 := ramInstrBits_sum_le_of_glueAll hRr hM (segPre2 P R r_A) (by
    unfold segPre2; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨mkWCg _ _ _ _ (packBits_lt_M hwM _) (by change P.abortOutBase + P.wOut ≤ M; omega),
      ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      ((try unfold copyWordsCode copyWordsLoop); (try unfold ramLoadAtBankCode);
       (try unfold streamAppendCode); lt_all))
  have hGAb := ramInstrBits_sum_le_of_glueAll hRr hM abH (by simp [abH, InstrLtB])
  have hGB1 := ramInstrBits_sum_le_of_sysAll hM
    (constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3) : RAMProgram rL)
    (by unfold constBootHeader; simp only [sysReg, List.all_cons, List.all_nil, Bool.and_eq_true,
          InstrLtB, decide_eq_true_eq]
        (repeat' apply And.intro)
        all_goals first | exact trivial | exact min_lt_iff.2 (Or.inr hMaskLt) | omega)
  have hGPostI1 := ramInstrBits_sum_le_of_sysAll hM (segPostInit1 P R r_A)
    (by unfold segPostInit1; lt_all)
  have hGQ1 := ramInstrBits_sum_le_of_sysAll hM (segQPre1 P R r_A) (by
    unfold segQPre1; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨by lt_all, mkWCs _ _ (by simp [sysReg]) (by simp [sysReg]) _ _
      (by intro v hv; simp at hv; subst hv; split_ifs <;> omega) (by simp; omega)⟩,
      mkWCs _ _ (by simp [sysReg]) (by simp [sysReg]) _ _
        (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> (try split_ifs) <;> omega)
        (by simp; omega)⟩, by lt_all⟩, by unfold streamAppendCode; lt_all⟩,
      by unfold ramLoadAtBankCode streamAppendCode; lt_all⟩)
  have hGPostPre1 := ramInstrBits_sum_le_of_sysAll hM (segPostPre1 P R p_A) (by
    unfold segPostPre1; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by lt_all, by unfold wordShiftRight1Code shift1WordCode; lt_all⟩,
      by lt_all⟩, by unfold copyWordsCode copyWordsLoop; lt_all⟩, by lt_all⟩,
      mkWCs _ _ (by simp [sysReg]) (by simp [sysReg]) _ _ (packBits_lt_M hwM _)
        (by change P.ioOutBase + P.wAns1 ≤ M; omega)⟩, by lt_all⟩,
      by unfold streamAppendCode; lt_all⟩, by lt_all⟩, by unfold bitSliceAppendCode; lt_all⟩,
      by simp [InstrLtB, hDisp1M]⟩)
  have hGH1 := ramInstrBits_sum_le_of_sysAll hM (segHPre1 P R r_A)
    (by unfold segHPre1 packBoolBitCode; lt_all)
  have hGCDEx := ramInstrBits_sum_le_of_sysAll hM
    ([.const regPaused 0, .halt regOutPtr regOutLen] : RAMProgram rL) (by lt_all)
  have hGB2 := ramInstrBits_sum_le_of_sysAll hM
    (clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3) : RAMProgram rL)
    (by unfold clampBootHeader clampCapCode; simp only [sysReg, List.all_append, List.all_cons,
          List.all_nil, Bool.and_eq_true, InstrLtB, decide_eq_true_eq]
        (repeat' apply And.intro)
        all_goals first | exact trivial | exact min_lt_iff.2 (Or.inr hMaskLt) | omega)
  have hGPostRes2 := ramInstrBits_sum_le_of_sysAll hM (segPostRes2 P R p_A) (by
    unfold segPostRes2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨by lt_all, mkWCs _ _ (by simp [sysReg]) (by simp [sysReg]) _ _
      (packBits_lt_M hwM _) (by change P.ioOutBase + P.wAns2 ≤ M; omega)⟩, by lt_all⟩,
      by unfold concatPackToACode streamAppendCode; lt_all⟩, by lt_all⟩)
  have hGQ2 := ramInstrBits_sum_le_of_sysAll hM (segQPre2 P R r_A) (by
    unfold segQPre2; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨by lt_all, mkWCs _ _ (by simp [sysReg]) (by simp [sysReg]) _ _
      (by intro v hv; simp at hv; subst hv; split_ifs <;> omega) (by simp; omega)⟩, by lt_all⟩,
      by unfold streamAppendCode; lt_all⟩, by unfold ramLoadAtBankCode streamAppendCode; lt_all⟩)
  have hGPostPost2 := ramInstrBits_sum_le_of_sysAll hM (segPostPost2 P R p_A) (by
    unfold segPostPost2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨by lt_all, mkWCs _ _ (by simp [sysReg]) (by simp [sysReg]) _ _
      (packBits_lt_M hwM _) (by change P.ioOutBase + P.wAns2 ≤ M; omega)⟩, by lt_all⟩,
      by unfold concatPackToACode streamAppendCode; lt_all⟩, by lt_all⟩)
  have hGHFin2 := ramInstrBits_sum_le_of_sysAll hM (segHAndFinPrep2 P R r_A)
    (by unfold segHAndFinPrep2 packBoolBitCode streamAppendCode; dsimp only; lt_all)
  have hGFinEx := ramInstrBits_sum_le_of_sysAll hM
    ([.halt regOutPtr regOutLen] : RAMProgram rL) (by simp [sysReg, InstrLtB])
  have hPostI1Len : (segPostInit1 P R r_A).length = 2 := rfl; rw [hPostI1Len] at hGPostI1
  have hAbLen : abH.length = 1 := rfl; rw [hAbLen] at hGAb
  simp only [constBootHeader_length, segQPre1_length, segPostPre1_length, segHPre1_length,
    List.length_cons, List.length_nil] at hGB1 hGQ1 hGPostPre1 hGH1 hGCDEx
  simp only [clampBootHeader_length, segPostRes2_length, segQPre2_length, segPostPost2_length,
    segHAndFinPrep2_length, List.length_cons, List.length_nil] at hGB2 hGPostRes2 hGQ2 hGPostPost2 hGHFin2 hGFinEx
  have hS1 : ((segPreInit1 P R r_A).map ramInstrBits).sum ≤ 704 * 30 + 3 * 30 * natFieldBits r_A := by
    have h1 := le_trans hGP1 (Nat.mul_le_mul_left _
      (show (segPreInit1 P R r_A).length ≤ 30 by rw [segPreInit1_length]; omega))
    rw [Nat.add_mul] at h1; omega
  have hS2 : ((segPre2 P R r_A).map ramInstrBits).sum ≤ 704 * 63 + 3 * 63 * natFieldBits r_A := by
    have h1 := le_trans hGPre2 (Nat.mul_le_mul_left _
      (show (segPre2 P R r_A).length ≤ 63 by rw [segPre2_length]; omega))
    rw [Nat.add_mul] at h1; omega
  omega

theorem linkProg12_ramProgramBits_le_tight (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A)
    (N₀ K_pc1 K_pc2 : ℕ) (_hN₀ : 15 ≤ N₀) (hK1 : K_pc1 ≤ 47) (hK2 : K_pc2 ≤ 47)
    (hRr : R.r = numRegs) (hw64 : 64 ≤ P.w) (hw192 : P.w ≤ 192) (hBS2 : 2 ≤ P.bankSize)
    (hMem : P.memTop < 2 ^ 192) (hNIO : P.nIO < 2 ^ 192) (hNAns : P.nAns + 1 < 2 ^ 192)
    (hQF1 : P.qFuel₁ < 2 ^ 192) (hQF2 : P.qFuel₂ < 2 ^ 192)
    (hDef : P.dChBits.length ≤ 64 ∧ P.dOutBits.length ≤ 64 ∧ P.dAnsBits.length ≤ 64)
    (hABits : ramProgramBits p_A < 2 ^ 192)
    (hStage1Bound :
      2 * (R.initP.length + R.handlePreP.length + R.chDoneP.length) +
      32 * (countQuery R.initP + countQuery R.handlePreP + countQuery R.chDoneP) +
      3 * (countHalt R.initP + countHalt R.handlePreP + countHalt R.chDoneP) + 400 < 2 ^ K_pc1)
    (hStage2Bound :
      2 * (R.resumeP.length + R.handlePostP.length + R.finishP.length) +
      32 * (countQuery R.resumeP + countQuery R.handlePostP + countQuery R.finishP) +
      3 * (countHalt R.resumeP + countHalt R.handlePostP + countHalt R.finishP) + 400 < 2 ^ K_pc2) :
    let B1 := 2 * K_pc1 + 2
    let B2 := 2 * K_pc2 + 2
    let c1 := max (max 76 (18 + natFieldBits N₀)) (33 + B1)
    let c2 := max (max 76 (18 + natFieldBits N₀)) (33 + B2)
    ramProgramBits (linkProg1 P R p_A) + ramProgramBits (linkProg2 P R p_A) +
      P.dChBits.length + P.dOutBits.length ≤
      1024 * ramProgramBits p_A +
      c1 * (R.initP.length + R.handlePreP.length + R.chDoneP.length) +
      c2 * (R.resumeP.length + R.handlePostP.length + R.finishP.length) +
      (wideSum N₀ R.initP + wideSum N₀ R.handlePreP + wideSum N₀ R.chDoneP +
        wideSum N₀ R.resumeP + wideSum N₀ R.handlePostP + wideSum N₀ R.finishP) +
      (1500 + 2 * P.w + 15 * B1) *
        (countQuery R.initP + countQuery R.handlePreP + countQuery R.chDoneP) +
      (1500 + 2 * P.w + 15 * B2) *
        (countQuery R.resumeP + countQuery R.handlePostP + countQuery R.finishP) +
      (140 + 2 * B1) * (countHalt R.initP + countHalt R.handlePreP + countHalt R.chDoneP) +
      (140 + 2 * B2) * (countHalt R.resumeP + countHalt R.handlePostP + countHalt R.finishP) +
      (60 + natFieldBits N₀) *
        (countMacro R.initP + countMacro R.handlePreP + countMacro R.chDoneP +
          countMacro R.resumeP + countMacro R.handlePostP + countMacro R.finishP) + 2 ^ 20 := by
  intro B1 B2 c1 c2
  cases R with
  | mk _ initP handlePreP chDoneP resumeP handlePostP finishP tInit tPre tPreK tChDone tRes tPost
      tPostK tFin =>
    dsimp only at hRr hStage1Bound hStage2Bound ⊢; subst hRr
    let R : TwoStageRAMTransducer := ⟨numRegs, initP, handlePreP, chDoneP, resumeP, handlePostP,
      finishP, tInit, tPre, tPreK, tChDone, tRes, tPost, tPostK, tFin⟩
    let M : ℕ := 2 ^ 198
    have hPow192_M : (2 : ℕ) ^ 192 ≤ M := Nat.pow_le_pow_right (by decide) (by decide)
    have hw1 : 1 ≤ P.w := by omega
    have hwFor2 : ∀ k ≤ 65, wordsFor P.w k ≤ 2 := fun k hk => by
      unfold wordsFor; split_ifs with hw0; omega; exact Nat.div_le_of_le_mul (by omega)
    have hwCh : P.wCh ≤ 2 := by unfold Link2Params.wCh; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
    have hwOut : P.wOut ≤ 2 := by unfold Link2Params.wOut; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
    have hwAns1 : P.wAns1 ≤ 2 := by
      unfold Link2Params.wAns1; rw [packBits_length hw1]; exact hwFor2 _ (by simp; omega)
    have hwAns2 : P.wAns2 ≤ 2 := by unfold Link2Params.wAns2; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
    have hPAL : p_A.length < 2 ^ 192 := by
      have := p_length_mul_six_le_local p_A; unfold ramProgramBits at hABits; omega
    have hRelLenEq : ∀ mode (q : RAMProgram numRegs) bp ep ap,
        (relocProg (r_A := r_A + 2) P.w (2 ^ P.w - 1) mode q bp ep ap).length =
          Link2Params.relocLen mode q := fun _ _ _ _ _ => by rw [relocProg_length]; rfl
    have hRelL : ∀ mode (q : RAMProgram numRegs),
        Link2Params.relocLen mode q ≤ 2 * q.length + 32 * countQuery q + 3 * countHalt q :=
      fun mode q => by
        rw [← hRelLenEq mode q 0 0 0]
        exact relocProg_length_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) mode q 0 0 0
    have hL1 := hRelL P.mode₁ initP; have hL2 := hRelL P.mode₁ handlePreP; have hL3 := hRelL P.mode₁ chDoneP
    have hL4 := hRelL P.mode₂ resumeP; have hL5 := hRelL P.mode₂ handlePostP; have hL6 := hRelL P.mode₂ finishP
    have hPC1 : P.postInitPC₁ R ≤ P.advBasePC₁ R ∧ P.postPrePC₁ R ≤ P.advBasePC₁ R ∧
        P.chDoneExitPC₁ R ≤ P.advBasePC₁ R ∧ P.qHandlerPC₁ R < P.advBasePC₁ R ∧
        P.hHandlerPC₁ R < P.advBasePC₁ R ∧ P.abortPC₁ R < P.advBasePC₁ R ∧
        P.initRelocPC₁ + Link2Params.relocLen P.mode₁ initP ≤ P.advBasePC₁ R ∧
        P.preRelocPC₁ R + Link2Params.relocLen P.mode₁ handlePreP ≤ P.advBasePC₁ R ∧
        P.chDoneRelocPC₁ R + Link2Params.relocLen P.mode₁ chDoneP ≤ P.advBasePC₁ R ∧
        P.advBasePC₁ R + 34 < 2 ^ K_pc1 := by
      simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁,
        Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁,
        Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁,
        Link2Params.initRelocPC₁, R]; omega
    have hPC2 : P.postResPC₂ R ≤ P.advBasePC₂ R ∧ P.postPostPC₂ R ≤ P.advBasePC₂ R ∧
        P.finExitPC₂ R ≤ P.advBasePC₂ R ∧ P.qHandlerPC₂ R < P.advBasePC₂ R ∧
        P.hHandlerPC₂ R < P.advBasePC₂ R ∧ P.abortPC₂ R < P.advBasePC₂ R ∧
        P.resRelocPC₂ + Link2Params.relocLen P.mode₂ resumeP ≤ P.advBasePC₂ R ∧
        P.postRelocPC₂ R + Link2Params.relocLen P.mode₂ handlePostP ≤ P.advBasePC₂ R ∧
        P.finRelocPC₂ R + Link2Params.relocLen P.mode₂ finishP ≤ P.advBasePC₂ R ∧
        P.advBasePC₂ R + 34 < 2 ^ K_pc2 := by
      simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂,
        Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂,
        Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
        Link2Params.postResPC₂, Link2Params.resRelocPC₂, R]; omega
    have hAdv1_47 : P.advBasePC₁ R < 2 ^ 47 :=
      lt_of_lt_of_le (show P.advBasePC₁ R < 2 ^ K_pc1 by omega) (Nat.pow_le_pow_right (by decide) hK1)
    have hAdv2_47 : P.advBasePC₂ R < 2 ^ 47 :=
      lt_of_lt_of_le (show P.advBasePC₂ R < 2 ^ K_pc2 by omega) (Nat.pow_le_pow_right (by decide) hK2)
    have hAdv1M : P.advBasePC₁ R < M := lt_trans hAdv1_47 (by decide)
    have hAdv2M : P.advBasePC₂ R < M := lt_trans hAdv2_47 (by decide)
    have hQS := advQuerySitesAux_len_le 0 p_A; have hHS := advHaltSitesAux_len_le 0 p_A
    have hEmbB : ∀ j : Fin r_A, natFieldBits (embA2 (r_R := numRegs) j).val ≤ 386 + natFieldBits j.val :=
      fun j => by
        have := natFieldBits_add_small (a := 22 + numRegs) (b := j.val) (by decide)
        rw [show (embA2 (r_R := numRegs) j).val = (22 + numRegs) + j.val by simp [embA2, fA]]; omega
    have hOrd1 : P.qHandlerPC₁ R < P.advBasePC₁ R ∧ P.hHandlerPC₁ R < P.advBasePC₁ R ∧
        P.abortPC₁ R < P.advBasePC₁ R := ⟨hPC1.2.2.2.1, hPC1.2.2.2.2.1, hPC1.2.2.2.2.2.1⟩
    have hOrd2 : P.qHandlerPC₂ R < P.advBasePC₂ R ∧ P.hHandlerPC₂ R < P.advBasePC₂ R ∧
        P.abortPC₂ R < P.advBasePC₂ R := ⟨hPC2.2.2.2.1, hPC2.2.2.2.2.1, hPC2.2.2.2.2.2.1⟩
    have mkAdv : ∀ advPC qPC hPC aPC, advPC < 2 ^ 47 → qPC < advPC → hPC < advPC → aPC < advPC →
        let seg := compileAdvUnit (embA2 (r_R := numRegs)) regAPtr regALen regAOut regRetIdx
          regTmp1 regSrcB advPC qPC hPC aPC p_A
        advPC + seg.length < M ∧ (seg.map ramInstrBits).sum ≤ 512 * (p_A.map ramInstrBits).sum + 456 :=
      fun advPC qPC hPC aPC hA47 hq hh ha => by
        have hAM : advPC < M := lt_trans hA47 (by decide)
        have hL := compileAdvUnit_length_le (embA2 (r_R := numRegs)) regAPtr regALen regAOut
          regRetIdx regTmp1 regSrcB advPC qPC hPC aPC p_A
        have hE : advPC + (compileAdvUnit (embA2 (r_R := numRegs)) regAPtr regALen regAOut
            regRetIdx regTmp1 regSrcB advPC qPC hPC aPC p_A).length < M := by dsimp only [M]; omega
        exact ⟨hE, compileAdvUnit_instrSum_le_gen (embA2 (r_R := numRegs)) regAPtr regALen regAOut
          regRetIdx regTmp1 regSrcB advPC qPC hPC aPC 198 p_A le_rfl (by simp [sysReg]) hEmbB
          (Nat.le_of_lt hE) (lt_trans hq hAM) (lt_trans hh hAM) (lt_trans ha hAM)⟩
    obtain ⟨hEnd1, hAdvB1⟩ := mkAdv _ _ _ _ hAdv1_47 hOrd1.1 hOrd1.2.1 hOrd1.2.2
    obtain ⟨hEnd2, hAdvB2⟩ := mkAdv _ _ _ _ hAdv2_47 hOrd2.1 hOrd2.2.1 hOrd2.2.2
    have hDisp1M : advDispBasePC (P.advBasePC₁ R) p_A < M := by unfold advDispBasePC; dsimp only [M]; omega
    have hDisp2M : advDispBasePC (P.advBasePC₂ R) p_A < M := by unfold advDispBasePC; dsimp only [M]; omega
    have mkRel := fun K B mode q bp ep ap (hB : B = 2 * K + 2)
        (h1 : ep < 2 ^ K) (h2 : ap < 2 ^ K) (h3 : bp + Link2Params.relocLen mode q + 34 < 2 ^ K) =>
      relocProg_ramInstrBits_le_tight (r_A := r_A + 2) P.w (2 ^ P.w - 1) N₀ B mode q bp ep ap
        (hB ▸ natFieldBits_le_of_lt_pow h1) (hB ▸ natFieldBits_le_of_lt_pow h2)
        (fun t ht => hB ▸ natFieldBits_le_of_lt_pow (by rw [hRelLenEq] at ht; omega))
    have hRel1 := mkRel K_pc1 B1 P.mode₁ initP P.initRelocPC₁ (P.postInitPC₁ R) (P.abortPC₁ R) rfl
      (by omega) (by omega) (by omega)
    have hRel2 := mkRel K_pc1 B1 P.mode₁ handlePreP (P.preRelocPC₁ R) (P.postPrePC₁ R) (P.abortPC₁ R) rfl
      (by omega) (by omega) (by omega)
    have hRel3 := mkRel K_pc1 B1 P.mode₁ chDoneP (P.chDoneRelocPC₁ R) (P.chDoneExitPC₁ R) (P.abortPC₁ R) rfl
      (by omega) (by omega) (by omega)
    have hRel4 := mkRel K_pc2 B2 P.mode₂ resumeP P.resRelocPC₂ (P.postResPC₂ R) (P.abortPC₂ R) rfl
      (by omega) (by omega) (by omega)
    have hRel5 := mkRel K_pc2 B2 P.mode₂ handlePostP (P.postRelocPC₂ R) (P.postPostPC₂ R) (P.abortPC₂ R) rfl
      (by omega) (by omega) (by omega)
    have hRel6 := mkRel K_pc2 B2 P.mode₂ finishP (P.finRelocPC₂ R) (P.finExitPC₂ R) (P.abortPC₂ R) rfl
      (by omega) (by omega) (by omega)
    have hGlue := linkProg12_glue_bits_le_local P R rfl p_A M le_rfl (by decide)
      (le_trans (Nat.pow_le_pow_right (by decide) hw192) hPow192_M)
      (lt_of_le_of_lt hw192 (by decide)) hBS2 (lt_of_lt_of_le hMem hPow192_M)
      (lt_of_lt_of_le hNIO hPow192_M) (lt_of_lt_of_le hNAns hPow192_M)
      (lt_of_lt_of_le hQF1 hPow192_M) (lt_of_lt_of_le hQF2 hPow192_M) hDef hwCh hwOut hwAns1
      hwAns2 hAdv1M hAdv2M hDisp1M hDisp2M hOrd1 hOrd2
    have hLRB : natFieldBits (linkRegs numRegs (r_A + 2)) ≤ 14 + natFieldBits r_A := by
      rw [show linkRegs numRegs (r_A + 2) = (24 + numRegs) + r_A by simp [linkRegs]; omega]
      exact natFieldBits_add_small (by decide)
    have hFB_len1 : natFieldBits (linkProg1 P R p_A).length ≤ 398 := by
      rw [(linkProg1_segments P R p_A).2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_398_K le_rfl hEnd1
    have hFB_len2 : natFieldBits (linkProg2 P R p_A).length ≤ 398 := by
      rw [(linkProg2_segments P R p_A).2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_398_K le_rfl hEnd2
    have hPB1 : ramProgramBits (linkProg1 P R p_A) = natFieldBits (linkRegs numRegs (r_A + 2)) +
        natFieldBits (linkProg1 P R p_A).length + ((linkProg1 P R p_A).map ramInstrBits).sum := rfl
    have hPB2 : ramProgramBits (linkProg2 P R p_A) = natFieldBits (linkRegs numRegs (r_A + 2)) +
        natFieldBits (linkProg2 P R p_A).length + ((linkProg2 P R p_A).map ramInstrBits).sum := rfl
    have hPB_A : ramProgramBits p_A =
        natFieldBits r_A + natFieldBits p_A.length + (p_A.map ramInstrBits).sum := rfl
    change ramProgramBits (linkProg1 P R p_A) + ramProgramBits (linkProg2 P R p_A) +
      P.dChBits.length + P.dOutBits.length ≤ _
    rw [hPB1, hPB2]
    generalize (linkProg1 P R p_A).length = L1 at hFB_len1 ⊢
    generalize (linkProg2 P R p_A).length = L2 at hFB_len2 ⊢
    simp only [linkProg1, linkProg2, List.map_append, List.sum_append]
    rw [show R.initP = initP from rfl, show R.handlePreP = handlePreP from rfl,
      show R.chDoneP = chDoneP from rfl, show R.resumeP = resumeP from rfl,
      show R.handlePostP = handlePostP from rfl, show R.finishP = finishP from rfl]
    dsimp only [c1, c2]; simp only [Nat.mul_add]; omega

end Link2Tight

end Computational.Proofs.WordRAM.Compile.PqMFTightReloc
