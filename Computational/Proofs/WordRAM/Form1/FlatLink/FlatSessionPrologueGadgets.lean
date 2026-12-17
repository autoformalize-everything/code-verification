/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import FlatHybMPrimEnv, flatRShift, flatCtrl, flatSlot, fc*, flatHybCallCode appear in public definitions and signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-! # Shared Bank-`0..3` Prologue & Stage-2 Coroutine Gadgets (`FlatSessionPrologueGadgets`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMProgram RAMSnapshot
  decodeOrDefault packBits ramLoad unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (StreamAppendRegs capReg
  concatPackToACode concatPackToACode_exec concatPackToACode_length exec_branch_eq_true
  exec_const exec_copy exec_jump isProtectedCapReg linkRegs packBits_nil ramLoadAtBankCode
  ramLoadAtBankCode_exec ramLoadAtBankCode_length regALen regAOut regAPtr regBank regCur regOne
  regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  streamAppendCode streamAppendCode_exec streamAppendCode_length sysReg sysReg_ne
  unpackWords_getElem unpackWords_length wordsFor_mono writeWords_cons writeWords_nil)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed
  concatPackToACode_progAllowed progAllowed_append ramLoadAtBankCode_progAllowed
  streamAppendCode_progAllowed unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed idxTableCode
  idxTableCode_exec idxTableCode_length idxTableCode_progAllowed loadBoolAtBankCode
  loadBoolAtBankCode_exec loadBoolAtBankCode_length loadBoolAtBankCode_progAllowed
  wordShiftRight1PackCode wordShiftRight1PackCode_exec wordShiftRight1PackCode_length
  wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  ProgSmallC bankSz concatPackToACode_progSmallC extractBoolBitCode_progSmallC
  idxTableCode_progSmallC immCapC loadBoolAtBankCode_progSmallC progSmallC_append rChain
  ramLoadAtBankCode_progSmallC slotBase streamAppendCode_progSmallC
  wordShiftRight1PackCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (upGQSlot)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (fcAdvSaveOut
  fcAdvSaveQLen fcAdvSaveRet fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet
  fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl flatCtrl_ne_sys flatRShift flatSlot
  flatSlot_end_le_four_bank flatSlot_ge_three_bank flatSlot_lt_immCapC
  not_isProtectedCapReg_flatCtrl regSmall_flatCtrl)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery
  dnq_branch_eq_false dnq_branch_eq_true instrWrittenRegs straightCfgRun straightCfgRun_dnq
  straightCfgRun_dnq_jump straightCfgRun_mem straightCfgRun_pc straightCfgRun_queries
  straightCfgRun_reg_frame straightCfgRun_time straightCfgRun_touched straightCfgStep
  straightStepOK writtenRegs)
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r_A : ℕ}
local notation "FG" => Fin (linkRegs rChain (flatRShift + r_A))
local notation "FCfg" => RAMCfg (linkRegs rChain (flatRShift + r_A))
local notation "FProg" => RAMProgram (linkRegs rChain (flatRShift + r_A))
set_option quotPrecheck false in
local notation "AdvQPost(" w ", " sW ", " dst ", " ph ", " mT ", " bPC ", " fl ", " p ", " fR ", " pR ", " c ")" =>
  let qBits := unpackWords w (c).data.mem ((c).data.regs regAPtr) ((c).data.regs regALen)
  ∃ c' : FCfg,
    ramExec (spec := spec) w p mT c = ramExec (spec := spec) w p mT c' ∧
    GlobalStateInv w c' ∧ c'.pc = bPC + 56 ∧ c'.data.regs fR = fl ∧
    c'.data.regs fcAdvSaveOut = (c).data.regs regAOut ∧
    c'.data.regs fcAdvSaveRet = (c).data.regs regRetIdx ∧
    c'.data.regs fcAdvSaveQLen = (c).data.regs regALen ∧ c'.data.regs pR = ph ∧
    c'.data.mem = writeWords
      (writeWords (c).data.mem (flatSlot w sW 0) (packBits w qBits))
      dst (qBits.length :: packBits w qBits) ∧
    c'.queries = (c).queries ∧ c'.time ≤ (c).time + (42 * (c).data.regs regALen + 17) ∧
    ∀ rg : FG, rg ∉ ([fR, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, pR,
      regOutPtr, regOutLen, regBank, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = (c).data.regs rg
set_option quotPrecheck false in
local notation "AdvHaltPost(" w ", " dst ", " dSz ", " ph ", " mT ", " bPC ", " dt ", " p ", " bR ", " pR ", " sn ", " b ", " bV ", " c ", " W ")" =>
  ∃ (c₀ : RAMCfg _) (c' : FCfg),
    ramLoad w sn [b] = some c₀ ∧
    ramExec (spec := spec) w p mT c = ramExec (spec := spec) w p mT c' ∧
    GlobalStateInv w c' ∧ c'.pc = bPC + 12 ∧ c₀.pc = 0 ∧ c₀.time = 0 ∧
    c₀.queries = 0 ∧ c₀.data.regs = (sn).data.regs ∧
    c'.data.regs bR = bV ∧ c'.data.regs pR = ph ∧
    (∀ u < dSz, c'.data.mem (dst + u) = c₀.data.mem u) ∧
    (∀ addr, (addr < dst ∨ dst + 2 ≤ addr) → c'.data.mem addr = (c).data.mem addr) ∧
    c'.queries = (c).queries ∧ c'.time ≤ (c).time + dt ∧
    ∀ rg : FG, rg ∉ (W : List _) → c'.data.regs rg = (c).data.regs rg
set_option quotPrecheck false in
local notation "R1RetPost(" w ", " sW ", " mT ", " d0 ", " d1 ", " d2 ", " p ", " ph ", " c ")" =>
  let rawQBits := unpackWords w (c).data.mem (flatSlot w sW 2) ((c).data.regs fcR1SaveQLen)
  let respBits := unpackWords w (c).data.mem ((c).data.regs regAPtr) ((c).data.regs regALen)
  ∃ c' : FCfg,
    ramExec (spec := spec) w p mT c = ramExec (spec := spec) w p mT c' ∧
    GlobalStateInv w c' ∧
    c'.pc = ([d0, d1, d2][(ph).val]'(by simp [(ph).isLt])) ∧
    c'.data.regs regOutLen = (rawQBits ++ respBits).length ∧
    c'.data.regs regRetIdx = (c).data.regs fcR1SaveRet ∧
    c'.data.mem = writeWords (c).data.mem ((c).data.regs fcR1SaveOut)
      (packBits w (rawQBits ++ respBits)) ∧
    c'.queries = (c).queries ∧
    c'.time ≤ (c).time + (21 * ((c).data.regs fcR1SaveQLen + (c).data.regs regALen) + 18) ∧
    ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
      c'.data.regs rg = (c).data.regs rg

/-! ## §0. Shared Private Stepping, Register-Frame & Gadget Helpers -/

private abbrev WRet (r_A : ℕ) : List (Fin (linkRegs rChain (flatRShift + r_A))) :=
  [regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB, regCur, regTmp1, regTmp2, regTmp3]
private abbrev WShift (r_A : ℕ) : List (Fin (linkRegs rChain (flatRShift + r_A))) :=
  [regOutPtr, regOutLen, regStage, regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3]
private abbrev WSa (r_A : ℕ) : List (Fin (linkRegs rChain (flatRShift + r_A))) :=
  [regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3]
private abbrev WLd (r_A : ℕ) (phReg : Fin (linkRegs rChain (flatRShift + r_A))) :
    List (Fin (linkRegs rChain (flatRShift + r_A))) :=
  [regBank, phReg, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3]
private theorem sysReg_eq_iff {a b : ℕ} {ha : a < 22} {hb : b < 22} :
    (sysReg (r_R := rChain) (r_A := flatRShift + r_A) a ha = sysReg b hb) ↔ a = b :=
  ⟨fun h => by by_contra hne; exact sysReg_ne hne h, fun h => by subst h; rfl⟩
private theorem sys_eq_flatCtrl_false {c k : ℕ} {hc : c < 32} {hk : k < 22} :
    (sysReg k hk = flatCtrl (r_A := r_A) c hc) ↔ False :=
  ⟨(flatCtrl_ne_sys c hc k hk).symm, False.elim⟩
private def NotCore (rg : FG) : Prop :=
  rg ≠ regZero ∧ rg ≠ regOne ∧ rg ≠ regW ∧ ∀ cls : Fin 4, rg ≠ capReg cls
private theorem notCore_sys {k : ℕ} {hk : k < 22}
    (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) :
    NotCore (r_A := r_A) (sysReg k hk) :=
  ⟨sysReg_ne h.1, sysReg_ne h.2.1, sysReg_ne h.2.2.1,
    fun cls => by fin_cases cls <;> exact sysReg_ne (hb := by decide) (by omega)⟩
private theorem notCore_of_ne_sys {rg : FG} (h : ∀ k hk, rg ≠ sysReg k hk) : NotCore rg :=
  ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide),
    fun cls => by fin_cases cls <;> exact h _ (by decide)⟩
private theorem notCore_flatCtrl {k : ℕ} (hk : k < 32) : NotCore (r_A := r_A) (flatCtrl k hk) :=
  notCore_of_ne_sys fun j hj => flatCtrl_ne_sys k hk j hj
local macro "fg_nc" : tactic =>
  `(tactic| (
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' (with_reducible apply And.intro)
    all_goals first
      | apply notCore_flatCtrl
      | (apply notCore_sys; decide)
      | (apply notCore_of_ne_sys; assumption)))
local macro "fg_sub" : tactic =>
  `(tactic| (
    simp only [WRet, WShift, WSa, WLd, List.forall_mem_cons, List.forall_mem_nil,
      List.forall_mem_append, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    all_goals simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      eq_self, true_or, or_true, and_true, true_and, and_self]))
local macro "fg_sregs" : tactic =>
  `(tactic| (simp only [straightCfgRun, straightCfgStep]; fsp_upd))
private theorem mkGInv {w : ℕ} {c c' : FCfg} {W : List FG}
    (hG : GlobalStateInv w c) (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hNotW : ∀ rg ∈ W, NotCore rg) (hMem : ∀ a, c'.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) : GlobalStateInv w c' :=
  { hZero := (hFr regZero fun h => (hNotW _ h).1 rfl).trans hG.hZero
    hOne := (hFr regOne fun h => (hNotW _ h).2.1 rfl).trans hG.hOne
    hW := (hFr regW fun h => (hNotW _ h).2.2.1 rfl).trans hG.hW
    hMemFits := hMem, hTouched := hTc
    hCapsFit := fun cls => by
      rw [hFr (capReg cls) fun h => (hNotW _ h).2.2.2 cls rfl]; exact hG.hCapsFit cls }
private theorem fr_c2 {α : Type} {f g h : α → ℕ} {W W₁ W₂ : List α}
    (h1 : ∀ x, x ∉ W₁ → h x = g x) (h2 : ∀ x, x ∉ W₂ → g x = f x)
    (s1 : ∀ x ∈ W₁, x ∈ W) (s2 : ∀ x ∈ W₂, x ∈ W) : ∀ x, x ∉ W → h x = f x :=
  fun x hx => (h1 x fun m => hx (s1 x m)).trans (h2 x fun m => hx (s2 x m))
private theorem fr_c3 {α : Type} {f g h k : α → ℕ} {W W₁ W₂ W₃ : List α}
    (h1 : ∀ x, x ∉ W₁ → k x = h x) (h2 : ∀ x, x ∉ W₂ → h x = g x)
    (h3 : ∀ x, x ∉ W₃ → g x = f x)
    (s1 : ∀ x ∈ W₁, x ∈ W) (s2 : ∀ x ∈ W₂, x ∈ W) (s3 : ∀ x ∈ W₃, x ∈ W) :
    ∀ x, x ∉ W → k x = f x :=
  fun x hx => (h1 x fun m => hx (s1 x m)).trans
    ((h2 x fun m => hx (s2 x m)).trans (h3 x fun m => hx (s3 x m)))
private theorem writeWords_cons_packBits_lt {w dst head : ℕ} {mem : ℕ → ℕ} {bs : List Bool}
    (hMem : ∀ a, mem a < 2 ^ w) (hHead : Fits w head) (a : ℕ) :
    writeWords mem dst (head :: packBits w bs) a < 2 ^ w := by
  rw [writeWords_cons]
  exact writeWords_packBits_lt (fun x => by
    by_cases hx : x = dst
    · subst hx; rw [Function.update_self]; exact hHead
    · rw [Function.update_of_ne hx]; exact hMem x) _ _ a
private theorem bit0_of_unpackWords_cons {w addr len : ℕ} {mem : ℕ → ℕ}
    {b : Bool} {tl : List Bool} (hw : 0 < w)
    (h : unpackWords w mem addr len = b :: tl) :
    mem addr % 2 = if b then 1 else 0 := by
  have hLen : len = tl.length + 1 := by
    have := unpackWords_length hw mem addr len; rw [h] at this; simp at this; omega
  have h0 := congrArg (fun l => l[0]?) h
  rw [List.getElem?_eq_getElem (by rw [unpackWords_length hw]; omega),
    unpackWords_getElem hw mem addr len 0 (by omega)] at h0
  simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_div, Nat.add_zero,
    Nat.zero_mod] at h0
  cases b <;> simp at h0 ⊢ <;> omega
private theorem isProt_sys_nonCap {k : ℕ} {hk : k < 22}
    (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) :
    isProtectedCapReg (r_R := rChain) (r_A := flatRShift + r_A) (sysReg k hk) = false := by
  simp [isProtectedCapReg, sysReg_eq_iff, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

private theorem flatSAR :
    StreamAppendRegs (r := linkRegs rChain (flatRShift + r_A))
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
  ⟨by simp [sysReg_ne], fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysReg_ne]⟩

private theorem flatSA_progAllowed {tgtOK : ℕ → Prop} (pc : ℕ)
    (hIn : ∀ t, pc ≤ t → t ≤ pc + 22 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 pc) :=
  streamAppendCode_progAllowed regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 pc rfl rfl rfl rfl rfl
    (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
    (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))

private theorem flatSA_progSmallC {pc : ℕ} (hEnd : pc + 23 < immCapC) :
    ProgSmallC (streamAppendCode (r := linkRegs rChain (flatRShift + r_A))
      regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 pc) :=
  streamAppendCode_progSmallC regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 pc (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
    (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
    (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) hEnd

private theorem fg_unp_len_aptr {w slotWords n : ℕ} {mem : ℕ → ℕ} {ptr len : ℕ} {tag : Bool}
    {tl : List Bool} (G_geom : BankGeom w slotWords) (hUnp : unpackWords w mem ptr len = tag :: tl)
    (hEnd : ptr + wordsFor w len ≤ n) : len = tl.length + 1 ∧ ptr < n := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have h1 := unpackWords_length hw0 mem ptr len; rw [hUnp] at h1; simp only [List.length_cons] at h1
  have : 1 ≤ wordsFor w len := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
  exact ⟨h1.symm, by omega⟩

private theorem fg_ctrl3_ne_sys {a b c : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    ∀ s ∈ ([flatCtrl (r_A := r_A) a ha, flatCtrl b hb, flatCtrl c hc] : List FG),
      ∀ k hk, s ≠ sysReg k hk := fun s hs k hk => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact flatCtrl_ne_sys _ _ k hk

local macro "fg_ld_ne" : tactic =>
  `(tactic| (
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h <;> subst h <;> exact ⟨by fsp_ne, by fsp_ne⟩))

local macro "fg_pa_step" : tactic =>
  `(tactic| simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap, not_isProtectedCapReg_flatCtrl,
    fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, fcPaused, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen,
    fcR2SavePh, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, *])

local macro "fg_psc_step" : tactic =>
  `(tactic| simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl,
    fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, fcPaused, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen,
    fcR2SavePh, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, *])

private theorem step_tagBit0 {w maxTime basePC zeroPC : ℕ} {p : FProg} (hw0 : 0 < w)
    (hProg : ProgAt p basePC
      [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
       .branch (.eq regTmp1 regZero) zeroPC])
    (tag : Bool) (tl : List Bool) (c : FCfg) (hG : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = tag :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = (if tag then basePC + 3 else zeroPC) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 3 ∧
      ∀ rg : FG, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have hAnd : (c.data.mem (c.data.regs regAPtr) &&& 1) = (if tag then 1 else 0) :=
    (Nat.and_one_is_mod _).trans (bit0_of_unpackWords_cons hw0 hUnp)
  have hFit : Fits w (if tag then 1 else 0) := by
    cases tag <;> (simp only [↓reduceIte, Bool.false_eq_true]; unfold Fits; have := Nat.lt_two_pow_self (n := w); omega)
  let pre : FProg := [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
  obtain ⟨hPre, hBr⟩ := ProgAt.split_append (s₁ := pre) hProg
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hPre hpc (by simp [pre]; omega)
    ⟨trivial, by dsimp [straightStepOK]; fg_sregs; rw [hG.hOne, hAnd]; exact hFit, trivial⟩
  let s2 := straightCfgRun pre c
  have hpc2 : s2.pc = basePC + 2 := by rw [straightCfgRun_pc pre c rfl, hpc]; rfl
  have ht2 : s2.time = c.time + 2 := straightCfgRun_time pre c rfl
  have hFr2 : ∀ rg : FG, rg ≠ regTmp1 → s2.data.regs rg = c.data.regs rg := fun rg hne =>
    straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, hne])
  have hT1 : s2.data.regs regTmp1 = if tag then 1 else 0 := by dsimp [s2, pre]; fg_sregs; rw [hG.hOne, hAnd]
  have hZ2 : s2.data.regs regZero = 0 := (hFr2 _ (sysReg_ne (by decide))).trans hG.hZero
  have dBr : DetNonQuery w p maxTime s2 ⟨if tag then basePC + 3 else zeroPC, s2.data, s2.time + 1, s2.queries, s2.touched⟩ := by
    cases tag with
    | true =>
        simpa [hpc2, Nat.add_assoc] using dnq_branch_eq_false (w := w) (maxTime := maxTime) s2
          (hpc2 ▸ hBr 0 (by simp)) (by rw [hT1, hZ2]; decide) (by omega)
    | false =>
        simpa using dnq_branch_eq_true (w := w) (maxTime := maxTime) s2
          (hpc2 ▸ hBr 0 (by simp)) (by rw [hT1, hZ2]; rfl) (by omega)
  refine ⟨_, (dPre.trans dBr).ramExec_eq,
    mkGInv (W := [regTmp1]) hG (fun _ h => hFr2 _ (by simpa using h)) (by fg_nc) hG.hMemFits
      (fun a ha => by dsimp [s2, pre, straightCfgRun, straightCfgStep] at ha
                      exact (Finset.mem_insert.1 ha).elim (fun h => h ▸ hAPtrLt) (hG.hTouched a)),
    rfl, rfl, rfl, by dsimp; omega, hFr2⟩

private theorem step_saveFuel3 {w maxTime basePC fuelZeroPC fuel : ℕ} {p : FProg}
    (fuelReg saveOut saveRet saveQLen : FG) (hFNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFNeS : fuelReg ≠ saveOut ∧ fuelReg ≠ saveRet ∧ fuelReg ≠ saveQLen)
    (hSNeSys : ∀ s ∈ ([saveOut, saveRet, saveQLen] : List FG), ∀ k hk, s ≠ sysReg k hk)
    (hSDist : saveOut ≠ saveRet ∧ saveOut ≠ saveQLen ∧ saveRet ≠ saveQLen)
    (hProg : ProgAt p basePC
      [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
       .copy saveOut regAOut, .copy saveRet regRetIdx, .copy saveQLen regALen])
    (c : FCfg) (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0)
    (h1 : c.data.regs regOne = 1) (hFuel : c.data.regs fuelReg = fuel + 1)
    (hFitFuel : Fits w fuel) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 5 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time = c.time + 5 ∧
      c'.data.regs fuelReg = fuel ∧ c'.data.regs saveOut = c.data.regs regAOut ∧
      c'.data.regs saveRet = c.data.regs regRetIdx ∧
      c'.data.regs saveQLen = c.data.regs regALen ∧
      ∀ rg : FG, rg ∉ ([fuelReg, saveOut, saveRet, saveQLen] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  let pre : FProg := [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
    .copy saveOut regAOut, .copy saveRet regRetIdx, .copy saveQLen regALen]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hProg hpc (by simp [pre]; omega)
    ⟨by simp [straightStepOK, hFuel, hZ],
     by simpa [straightStepOK, straightCfgStep, RAMBinOp.eval, hFuel, h1] using hFitFuel,
     trivial, trivial, trivial, trivial⟩
  have hSO := hSNeSys saveOut (by simp); have hSR := hSNeSys saveRet (by simp)
  exact ⟨straightCfgRun pre c, dPre.ramExec_eq, by rw [straightCfgRun_pc pre c rfl, hpc]; rfl,
    straightCfgRun_mem pre c rfl, straightCfgRun_queries pre c, straightCfgRun_touched pre c rfl,
    straightCfgRun_time pre c rfl,
    by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval, hFuel, h1, hFNeS],
    by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, hSDist.1, hSDist.2.1, (hFNeSys 12 (by decide)).symm],
    by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, hSDist.2.2, (hSO 13 (by decide)).symm, (hFNeSys 13 (by decide)).symm],
    by simp [pre, straightCfgRun, straightCfgStep, RAMData.set, (hSR 11 (by decide)).symm, (hSO 11 (by decide)).symm, (hFNeSys 11 (by decide)).symm],
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by simpa [pre, writtenRegs, instrWrittenRegs] using hrg)⟩

private theorem step_streamToSlot {w maxTime basePC saveSlot : ℕ} {p : FProg} (hw0 : 0 < w)
    (hProg : ProgAt p basePC ([.const regOutPtr saveSlot, .const regSrcB 0] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (basePC + 2)))
    (c : FCfg) (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0)
    (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ saveSlot ∨
      saveSlot + wordsFor w (c.data.regs regALen) ≤ c.data.regs regAPtr)
    (hFitLen : Fits w (c.data.regs regALen))
    (hFitSrcEnd : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hFitDstEnd : Fits w (saveSlot + wordsFor w (c.data.regs regALen)))
    (hTime : c.time + (21 * c.data.regs regALen + 4) ≤ maxTime) :
    let bits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 24 ∧ c'.data.regs regOutPtr = saveSlot ∧
      c'.data.mem = writeWords c.data.mem saveSlot (packBits w bits) ∧ c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico saveSlot (saveSlot + wordsFor w (c.data.regs regALen)) ∧
      c'.time ≤ c.time + (21 * c.data.regs regALen + 4) ∧
      ∀ rg : FG, rg ∉ WSa r_A → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : FProg := [.const regOutPtr saveSlot, .const regSrcB 0]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨by simp [straightStepOK, Fits] at hFitDstEnd ⊢; omega, Nat.two_pow_pos w, trivial⟩
  let s2 := straightCfgRun pre c
  have hS2_t : s2.time = c.time + 2 := straightCfgRun_time pre c rfl
  have hS2_fr : ∀ rg : FG, rg ∉ ([regOutPtr, regSrcB] : List _) → s2.data.regs rg = c.data.regs rg :=
    fun rg h => straightCfgRun_reg_frame pre c rg (by simpa [pre, writtenRegs, instrWrittenRegs] using h)
  have hS2_OP : s2.data.regs regOutPtr = saveSlot := by dsimp [s2, pre]; fg_sregs
  have hS2_AP := hS2_fr regAPtr (by fsp_nm); have hS2_AL := hS2_fr regALen (by fsp_nm)
  obtain ⟨c', eSA, hpc', _, hmem', hq', htc', ht', hFr'⟩ :=
    streamAppendCode_exec (spec := spec) (w := w) (maxTime := maxTime) hw0 flatSAR hP1 c.data.mem [] s2
      (by rw [straightCfgRun_pc pre c rfl, hpc]) ((hS2_fr _ (by fsp_nm)).trans hZ)
      ((hS2_fr _ (by fsp_nm)).trans h1) ((hS2_fr _ (by fsp_nm)).trans hW) (by dsimp [s2, pre]; fg_sregs)
      (by change c.data.mem = _; rw [packBits_nil, writeWords_nil])
      (by rw [hS2_OP, hS2_AP, hS2_AL]; simpa using hDisj) (hS2_AL ▸ hFitLen)
      (by rw [hS2_AP, hS2_AL]; exact hFitSrcEnd) (by rw [hS2_AL]; simpa using hFitLen)
      (by rw [hS2_OP, hS2_AL]; simpa using hFitDstEnd) (by rw [hS2_AL, hS2_t]; omega)
  rw [hS2_AP, hS2_AL, hS2_OP] at hmem' htc'; rw [hS2_AL, hS2_t] at ht'
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmem' htc'
  exact ⟨c', dPre.ramExec_eq.trans eSA, by omega, (hFr' regOutPtr (by fsp_nm)).trans hS2_OP,
    hmem', hq', htc', by omega, fr_c2 hFr' hS2_fr (by fg_sub) (by fg_sub)⟩

private theorem step_streamShift {w maxTime basePC midSlot dstSlot : ℕ} {p : FProg}
    (lenReg : FG) (hLenNeSys : ∀ k hk, lenReg ≠ sysReg k hk) (hw2 : 2 ≤ w)
    (hP1 : ProgAt p basePC ([.const regOutPtr midSlot, .const regSrcB 0] ++
      streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (basePC + 2)))
    (hP2 : ProgAt p (basePC + 24)
      ([.const regOutPtr midSlot, .copy regOutLen lenReg, .const regStage dstSlot] ++
        wordShiftRight1PackCode (basePC + 27)))
    (tl : List Bool) (c : FCfg) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: tl)
    (hLenEq : c.data.regs regALen = tl.length + 1) (hLR : c.data.regs lenReg = c.data.regs regALen)
    (hFitLen : Fits w (c.data.regs regALen))
    (hDisj1 : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ midSlot ∨
      midSlot + wordsFor w (c.data.regs regALen) ≤ c.data.regs regAPtr)
    (hDisj2 : midSlot + wordsFor w (c.data.regs regALen) ≤ dstSlot)
    (hFitSrc : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hFitMid : Fits w (midSlot + wordsFor w (c.data.regs regALen)))
    (hFitDst : Fits w (dstSlot + wordsFor w tl.length))
    (hTime : c.time + (21 * (tl.length + 1) + 11 * (tl.length / w) + 21) ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 51 ∧ c'.data.regs regStage = dstSlot ∧ c'.data.regs regSrcB = tl.length ∧
      c'.data.mem = writeWords (writeWords c.data.mem midSlot (packBits w (true :: tl)))
        dstSlot (packBits w tl) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico midSlot (midSlot + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico dstSlot (dstSlot + wordsFor w tl.length) ∧
      c'.time ≤ c.time + (21 * (tl.length + 1) + 11 * (tl.length / w) + 21) ∧
      ∀ rg : FG, rg ∉ WShift r_A → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  obtain ⟨s24, eSA, hpc24, _, hmem24, hq24, htc24, ht24, hFr24⟩ :=
    step_streamToSlot (spec := spec) (maxTime := maxTime) hw0 hP1 c hpc hZ h1 hW
      hDisj1 hFitLen hFitSrc hFitMid (by rw [hLenEq]; omega)
  rw [hUnp] at hmem24
  have hLR24 : s24.data.regs lenReg = tl.length + 1 := (hFr24 lenReg (by simp [WSa, hLenNeSys])).trans (hLR.trans hLenEq)
  obtain ⟨hP2a, hP2b⟩ := ProgAt.split_append hP2
  let pre : FProg := [.const regOutPtr midSlot, .copy regOutLen lenReg, .const regStage dstSlot]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre s24 hP2a hpc24 (by simp [pre]; omega)
    ⟨by simp [straightStepOK, Fits] at hFitMid ⊢; omega, trivial,
     by simp [straightStepOK, Fits] at hFitDst ⊢; omega, trivial⟩
  let s27 := straightCfgRun pre s24
  have hS27_t : s27.time = s24.time + 3 := straightCfgRun_time pre s24 rfl
  have hS27_fr : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage] : List _) → s27.data.regs rg = s24.data.regs rg :=
    fun rg h => straightCfgRun_reg_frame pre s24 rg (by simpa [pre, writtenRegs, instrWrittenRegs] using h)
  have hS27_OP : s27.data.regs regOutPtr = midSlot := by dsimp [s27, pre]; fg_sregs
  have hS27_OL : s27.data.regs regOutLen = tl.length + 1 := by
    simp [s27, pre, straightCfgRun, straightCfgStep, RAMData.set, hLenNeSys 14 (by decide), sysReg_eq_iff, regOutLen, regStage, hLR24]
  have hS27_St : s27.data.regs regStage = dstSlot := by dsimp [s27, pre]; fg_sregs
  obtain ⟨c', eShr, hpc', hSt', hSB', hmem', hq', htc', ht', hFr'⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) hw2 hP2b s27
      (by rw [straightCfgRun_pc pre s24 rfl, hpc24])
      ((hS27_fr _ (by fsp_nm)).trans ((hFr24 _ (by fsp_nm)).trans hZ))
      ((hS27_fr _ (by fsp_nm)).trans ((hFr24 _ (by fsp_nm)).trans h1))
      ((hS27_fr _ (by fsp_nm)).trans ((hFr24 _ (by fsp_nm)).trans hW))
      (by rw [hS27_OL]; omega) (by rw [hS27_OL, ← hLenEq]; exact hFitLen)
      (fun _ _ => by change s24.data.mem _ < 2 ^ w; rw [hmem24]; exact writeWords_packBits_lt hMemFits _ _ _)
      (by rw [hS27_OP, hS27_OL, hS27_St, ← hLenEq]; left; exact hDisj2)
      (by rw [hS27_OP, hS27_OL, ← hLenEq]; exact hFitMid)
      (by rw [hS27_St, hS27_OL, Nat.add_sub_cancel]; exact hFitDst)
      (by rw [hS27_OL, Nat.add_sub_cancel, hS27_t]; omega)
  rw [hS27_St] at hSt'; rw [hS27_OL, Nat.add_sub_cancel] at hSB' ht'
  change c'.data.mem = writeWords s24.data.mem _ (packBits w (List.drop 1 (unpackWords w s24.data.mem _ _))) at hmem'
  rw [hS27_OP, hS27_OL, hS27_St, hmem24, ← List.length_cons (a := true) (as := tl), unpackWords_writeWords_packBits hw0] at hmem'
  rw [hS27_OP, hS27_OL, hS27_St, Nat.add_sub_cancel, ← hLenEq] at htc'
  simp only [List.drop_succ_cons, List.drop_zero] at hmem'
  refine ⟨c', eSA.trans (dPre.ramExec_eq.trans eShr), by omega, hSt', hSB', hmem', hq'.trans hq24,
    fun a ha => by
      have h1 := htc' ha; simp only [Finset.mem_union] at h1 ⊢
      rcases h1 with (ha24 | haM) | haD
      · have h2 := htc24 ha24; simp only [Finset.mem_union] at h2; tauto
      · exact Or.inl (Or.inr haM)
      · exact Or.inr haD,
    by rw [hS27_t] at ht'; omega, fr_c3 hFr' hS27_fr hFr24 (by fg_sub) (by fg_sub) (by fg_sub)⟩

private theorem step_loadBankSetPh {w maxTime basePC dstBank phVal : ℕ} {p : FProg}
    (ptrReg lenReg phReg : FG) (hPtrNeBk : ptrReg ≠ regBank) (hLenNeBk : lenReg ≠ regBank)
    (hDisjRegs : ∀ x ∈ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List FG),
      ptrReg ≠ x ∧ lenReg ≠ x)
    (hw0 : 0 < w)
    (hProg : ProgAt p basePC ([.const regBank dstBank] ++
      ramLoadAtBankCode ptrReg lenReg (basePC + 1) ++ [.const phReg phVal]))
    (c : FCfg) (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0)
    (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hFitDst : Fits w dstBank) (hFitPh : Fits w phVal)
    (hDisj : c.data.regs ptrReg + wordsFor w (c.data.regs lenReg) ≤ dstBank ∨
      dstBank + 1 + wordsFor w (c.data.regs lenReg) ≤ c.data.regs ptrReg)
    (hFitLen : Fits w (c.data.regs lenReg))
    (hFitSrcEnd : Fits w (c.data.regs ptrReg + wordsFor w (c.data.regs lenReg)))
    (hFitDstEnd : Fits w (dstBank + 1 + wordsFor w (c.data.regs lenReg)))
    (hTime : c.time + (21 * c.data.regs lenReg + 7) ≤ maxTime) :
    let bits := unpackWords w c.data.mem (c.data.regs ptrReg) (c.data.regs lenReg)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 27 ∧ c'.data.regs phReg = phVal ∧
      c'.data.mem = writeWords c.data.mem dstBank (c.data.regs lenReg :: packBits w bits) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert dstBank c.touched ∪
        Finset.Ico (c.data.regs ptrReg) (c.data.regs ptrReg + wordsFor w (c.data.regs lenReg)) ∪
        Finset.Ico (dstBank + 1) (dstBank + 1 + wordsFor w (c.data.regs lenReg)) ∧
      c'.time ≤ c.time + (21 * c.data.regs lenReg + 7) ∧
      ∀ rg : FG, rg ∉ WLd r_A phReg → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg; obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  let s1 := RAMCfg.mk (basePC + 1) (c.data.set regBank dstBank) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc] using exec_const (spec := spec) (maxTime := maxTime) c (hpc ▸ hP0 0 (by simp)) hFitDst (by omega)
  have hS1_ptr : s1.data.regs ptrReg = c.data.regs ptrReg := Function.update_of_ne hPtrNeBk _ _
  have hS1_len : s1.data.regs lenReg = c.data.regs lenReg := Function.update_of_ne hLenNeBk _ _
  have hS1_bk : s1.data.regs regBank = dstBank := by dsimp [s1]; fsp_upd
  obtain ⟨s26, eLoad, hpc26, hmem26, hq26, htc26, ht26, hFr26⟩ :=
    ramLoadAtBankCode_exec (spec := spec) (w := w) (maxTime := maxTime) ptrReg lenReg (basePC + 1)
      hw0 hDisjRegs hP1 s1 rfl (by dsimp [s1]; fsp_upd; exact hZ) (by dsimp [s1]; fsp_upd; exact h1)
      (by dsimp [s1]; fsp_upd; exact hW) (by rw [hS1_ptr, hS1_len, hS1_bk]; exact hDisj)
      (hS1_len ▸ hFitLen) (by rw [hS1_ptr, hS1_len]; exact hFitSrcEnd)
      (by rw [hS1_bk, hS1_len]; exact hFitDstEnd) (by rw [hS1_len]; dsimp [s1]; omega)
  rw [hS1_ptr, hS1_len, hS1_bk] at hmem26 htc26; rw [hS1_len] at ht26
  let c' := RAMCfg.mk (basePC + 27) (s26.data.set phReg phVal) (s26.time + 1) s26.queries s26.touched
  have ePh : ramExec (spec := spec) w p maxTime s26 = ramExec w p maxTime c' := by
    simpa [c', hpc26, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) s26
      (by rw [hpc26]; simpa [ramLoadAtBankCode_length, Nat.add_assoc] using hP2 0 (by simp)) hFitPh (by dsimp [s1] at ht26; omega)
  exact ⟨c', e0.trans (eLoad.trans ePh), rfl, by simp [c', RAMData.set],
    by simpa [c', s1, unpackWords_length hw0] using hmem26, hq26, htc26, by dsimp [c', s1] at ht26 ⊢; omega,
    fr_c3 (W₁ := [phReg]) (W₃ := [regBank]) (fun _ h => Function.update_of_ne (by simpa using h) _ _)
      hFr26 (fun _ h => Function.update_of_ne (by simpa using h) _ _) (by fg_sub) (by fg_sub) (by fg_sub)⟩

private theorem flatRetConcatCore_exec {w slotWords maxTime basePC slotIdx : ℕ}
    {p : FProg} (G_geom : BankGeom w slotWords) (hSlotLt : slotIdx < 5) (qLenReg outReg : FG)
    (hQNeSys : ∀ k hk, qLenReg ≠ sysReg k hk) (hONeSys : ∀ k hk, outReg ≠ sysReg k hk)
    (hProg : ProgAt p basePC ([.copy regOutPtr regAPtr, .copy regOutLen regALen,
      .const regStage (flatSlot w slotWords slotIdx),
      .copy regALen qLenReg, .copy regAOut outReg] ++ concatPackToACode (basePC + 5)))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs qLenReg) ≤ slotWords)
    (hDisjSlot : flatSlot w slotWords slotIdx + wordsFor w (c.data.regs qLenReg) ≤ c.data.regs outReg ∨
      c.data.regs outReg + wordsFor w (c.data.regs qLenReg + c.data.regs regALen) ≤ flatSlot w slotWords slotIdx)
    (hDisjResp : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ c.data.regs outReg ∨
      c.data.regs outReg + wordsFor w (c.data.regs qLenReg + c.data.regs regALen) ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 15 * bankSz w)
    (hOutEnd : c.data.regs outReg + wordsFor w (c.data.regs qLenReg + c.data.regs regALen) ≤ 15 * bankSz w)
    (hFitTot : Fits w (c.data.regs qLenReg + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs qLenReg + c.data.regs regALen) + 10) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (flatSlot w slotWords slotIdx) (c.data.regs qLenReg)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 50 ∧ c'.data.regs regSrcB = (qBits ++ respBits).length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs outReg) (packBits w (qBits ++ respBits)) ∧
      c'.queries = c.queries ∧ (∀ a, c'.data.mem a < 2 ^ w) ∧
      (∀ a ∈ c'.touched, a < 15 * bankSz w) ∧
      c'.time ≤ c.time + (21 * (c.data.regs qLenReg + c.data.regs regALen) + 10) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hSlotGe := flatSlot_ge_three_bank w slotWords slotIdx
  have hSlotEnd : flatSlot w slotWords slotIdx + wordsFor w (c.data.regs qLenReg) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := slotIdx) (by omega); omega
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : FProg := [.copy regOutPtr regAPtr, .copy regOutLen regALen,
    .const regStage (flatSlot w slotWords slotIdx), .copy regALen qLenReg, .copy regAOut outReg]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc (by simp [pre]; omega)
    ⟨trivial, trivial, by simp [straightStepOK, Fits]; omega, trivial, trivial, trivial⟩
  let s5 := straightCfgRun pre c
  have hS5_t : s5.time = c.time + 5 := straightCfgRun_time pre c rfl
  have hS5_fr : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut] : List _) →
      s5.data.regs rg = c.data.regs rg := fun rg h =>
    straightCfgRun_reg_frame pre c rg (by simpa [pre, writtenRegs, instrWrittenRegs] using h)
  have hS5_St : s5.data.regs regStage = flatSlot w slotWords slotIdx := by dsimp [s5, pre]; fg_sregs
  have hS5_OP : s5.data.regs regOutPtr = c.data.regs regAPtr := by dsimp [s5, pre]; fg_sregs
  have hS5_OL : s5.data.regs regOutLen = c.data.regs regALen := by dsimp [s5, pre]; fg_sregs
  have hS5_AL : s5.data.regs regALen = c.data.regs qLenReg := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regALen, regAOut, regStage, regOutLen, regOutPtr, hQNeSys]
  have hS5_AO : s5.data.regs regAOut = c.data.regs outReg := by
    simp [s5, pre, straightCfgRun, straightCfgStep, RAMData.set, sysReg_eq_iff, regAOut, regALen, regStage, regOutLen, regOutPtr, hONeSys]
  have hWLe := wordsFor_mono w (Nat.le_add_right (c.data.regs qLenReg) (c.data.regs regALen))
  obtain ⟨s50, eCat, hpc50, hSB50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
    concatPackToACode_exec (spec := spec) (w := w) (maxTime := maxTime) hw0 hP1 s5
      (by rw [straightCfgRun_pc pre c rfl, hpc]) ((hS5_fr regZero (by fsp_nm)).trans hGInv.hZero)
      ((hS5_fr regOne (by fsp_nm)).trans hGInv.hOne) ((hS5_fr regW (by fsp_nm)).trans hGInv.hW)
      (by rw [hS5_St, hS5_AL, hS5_AO]; rcases hDisjSlot with h | h <;> [left; right] <;> omega)
      (by rw [hS5_OP, hS5_OL, hS5_AL, hS5_AO]; exact hDisjResp)
      (by rw [hS5_AL]; unfold Fits at hFitTot ⊢; omega) (by rw [hS5_St, hS5_AL]; unfold Fits; omega)
      (by rw [hS5_OL]; unfold Fits at hFitTot ⊢; omega) (by rw [hS5_OP, hS5_OL]; unfold Fits; omega)
      (by rw [hS5_AL, hS5_OL]; exact hFitTot) (by rw [hS5_AO, hS5_AL, hS5_OL]; unfold Fits; omega)
      (by rw [hS5_AL, hS5_OL, hS5_t]; omega)
  rw [hS5_St, hS5_AL, hS5_OP, hS5_OL] at hSB50; rw [hS5_St, hS5_AL, hS5_OP, hS5_OL, hS5_AO] at hmem50 htc50
  rw [hS5_AL, hS5_OL, hS5_t] at ht50
  exact ⟨s50, dPre.ramExec_eq.trans eCat, by omega, hSB50, hmem50, hq50,
    fun a => by rw [hmem50]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a,
    fun a ha => by
      have h1 := htc50 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with ((ha0 | haQ) | haR) | haO; exact hGInv.hTouched a ha0; all_goals omega,
    by omega, fr_c2 hFr50 hS5_fr (by fg_sub) (by fg_sub)⟩

private theorem flatRetConcatCore_progAllowed {tgtOK : ℕ → Prop} (w slotWords basePC slotIdx : ℕ)
    (qLenReg outReg : FG) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 50 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      ([.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords slotIdx),
        .copy regALen qLenReg, .copy regAOut outReg] ++ concatPackToACode (basePC + 5)) :=
  progAllowed_append (by simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap])
    (concatPackToACode_progAllowed (basePC + 5) rfl rfl rfl rfl rfl fun t h1 h2 => hIn t (by omega) (by omega))

private theorem flatRetConcatCore_progSmallC {w slotWords basePC slotIdx : ℕ}
    (G_geom : BankGeom w slotWords) (hSlot : slotIdx ≤ 32) (qLenReg outReg : FG)
    (hQSm : RegSmall qLenReg = true) (hOSm : RegSmall outReg = true) (hEnd : basePC + 51 < immCapC) :
    ProgSmallC ([.copy regOutPtr regAPtr, .copy regOutLen regALen,
      .const regStage (flatSlot w slotWords slotIdx), .copy regALen qLenReg, .copy regAOut outReg] ++
      concatPackToACode (basePC + 5)) :=
  progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hQSm, hOSm, flatSlot_lt_immCapC G_geom hSlot])
    (concatPackToACode_progSmallC (basePC := basePC + 5) (by omega))

/-! ## §1. Bank-`0` Adversary Query Bridge, Return & Halt -/

section AdvQGadgets

/-- `56`-instruction Bank-`0` adversary query bridge. -/
@[expose] def flatAdvQBridgeCode (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ)
    (fuelReg phaseReg : FG) : FProg :=
  [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
   .copy fcAdvSaveOut regAOut, .copy fcAdvSaveRet regRetIdx, .copy fcAdvSaveQLen regALen] ++
  ([.const regOutPtr (flatSlot w slotWords 0), .const regSrcB 0] ++
    streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 7)) ++
  ([.const regBank dstBank] ++ ramLoadAtBankCode regOutPtr fcAdvSaveQLen (basePC + 30) ++
    [.const phaseReg phaseVal])

@[simp] theorem flatAdvQBridgeCode_length
    (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ) (fuelReg phaseReg : FG) :
    (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC
      fuelReg phaseReg).length = 56 := by
  simp [flatAdvQBridgeCode, streamAppendCode_length, ramLoadAtBankCode_length]

theorem flatAdvQBridgeCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ) (fuelReg phaseReg : FG)
    (hFuel : isProtectedCapReg fuelReg = false) (hPh : isProtectedCapReg phaseReg = false)
    (hFZ : tgtOK fuelZeroPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 56 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg) := by
  unfold flatAdvQBridgeCode; repeat' (with_reducible apply progAllowed_append)
  all_goals first
    | exact flatSA_progAllowed (basePC + 7) fun t h1 h2 => hIn t (by omega) (by omega)
    | exact ramLoadAtBankCode_progAllowed regOutPtr fcAdvSaveQLen (basePC + 30)
        rfl rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
    | fg_pa_step

theorem flatAdvQBridgeCode_progSmallC {w slotWords dstBank phaseVal basePC fuelZeroPC : ℕ}
    (G_geom : BankGeom w slotWords) (fuelReg phaseReg : FG)
    (hFuelSm : RegSmall fuelReg = true) (hPhSm : RegSmall phaseReg = true)
    (hDst : dstBank < immCapC) (hPhVal : phaseVal < immCapC)
    (hFZ : fuelZeroPC < immCapC) (hEnd : basePC + 56 < immCapC) :
    ProgSmallC (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC
      fuelReg phaseReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS0 := flatSlot_lt_immCapC G_geom (s := 0) (by decide)
  unfold flatAdvQBridgeCode; repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl,
      fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, hFuelSm, hFZ]
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hS0, c0]
  · exact flatSA_progSmallC (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hDst]
  · exact ramLoadAtBankCode_progSmallC regOutPtr fcAdvSaveQLen (basePC + 30)
      (regSmall_sys _) (regSmall_flatCtrl _ _) (by omega)
  · simp [ProgSmallC, InstrSmallC, hPhSm, hPhVal]

theorem flatAdvQBridgeCode_exec_zero {w slotWords dstBank phaseVal maxTime basePC fuelZeroPC : ℕ}
    {p : FProg} {fuelReg phaseReg : FG}
    (hProg : ProgAt p basePC
      (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg))
    (c : FCfg) (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0)
    (hF0 : c.data.regs fuelReg = 0) (hTime : c.time + 1 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = fuelZeroPC ∧ c'.data = c.data ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time = c.time + 1 :=
  ⟨⟨fuelZeroPC, c.data, c.time + 1, c.queries, c.touched⟩,
    by
      simpa [hpc] using exec_branch_eq_true (spec := spec) (maxTime := maxTime) c
        (by rw [hpc]; exact hProg 0 (by simp [flatAdvQBridgeCode])) (by rw [hF0, hZ]) hTime,
    rfl, rfl, rfl, rfl, rfl⟩

theorem flatAdvQBridgeCode_exec_pos_bank
    {w slotWords dstBank dstSz phaseVal maxTime basePC fuelZeroPC fuel advEnd : ℕ}
    {p : FProg} {fuelReg phaseReg : FG} (G_geom : BankGeom w slotWords)
    (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hFuelNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFuelNeSave : fuelReg ≠ fcAdvSaveOut ∧ fuelReg ≠ fcAdvSaveRet ∧ fuelReg ≠ fcAdvSaveQLen)
    (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
    (hPhNeSave : phaseReg ≠ fcAdvSaveOut ∧ phaseReg ≠ fcAdvSaveRet ∧ phaseReg ≠ fcAdvSaveQLen)
    (hPhNeFuel : phaseReg ≠ fuelReg) (hDstEnd : dstBank + dstSz ≤ 4 * bankSz w)
    (hDstDisj : flatSlot w slotWords 0 + slotWords ≤ dstBank ∨
      dstBank + dstSz ≤ flatSlot w slotWords 0)
    (hProg : ProgAt p basePC
      (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hFuel : c.data.regs fuelReg = fuel + 1) (hFitFuel : Fits w fuel) (hFitPh : Fits w phaseVal)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ advEnd)
    (hQLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords)
    (hQLenBank : 1 + wordsFor w (c.data.regs regALen) ≤ dstSz)
    (hFitQLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (42 * c.data.regs regALen + 17) ≤ maxTime) :
    AdvQPost(w, slotWords, dstBank, phaseVal, maxTime, basePC, fuel, p, fuelReg, phaseReg, c) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  have hS0Ge := flatSlot_ge_three_bank w slotWords 0
  have hS0End : flatSlot w slotWords 0 + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg; obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  obtain ⟨s5, ePre, hS5_pc, hS5_m, hS5_q, hS5_tc, hS5_t, hS5_F, hS5_SO, hS5_SR, hS5_SQ, hS5_fr⟩ :=
    step_saveFuel3 (spec := spec) (maxTime := maxTime) fuelReg fcAdvSaveOut fcAdvSaveRet fcAdvSaveQLen
      hFuelNeSys hFuelNeSave (fg_ctrl3_ne_sys (by decide) (by decide) (by decide))
      ⟨by fsp_ne, by fsp_ne, by fsp_ne⟩ hP0 c hpc hGInv.hZero hGInv.hOne hFuel hFitFuel (by omega)
  have hS5_sys : ∀ k hk, s5.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk =>
    hS5_fr _ (by simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, (hFuelNeSys k hk).symm, sys_eq_flatCtrl_false])
  have hS5_AP : s5.data.regs regAPtr = c.data.regs regAPtr := hS5_sys 10 (by decide)
  have hS5_AL : s5.data.regs regALen = c.data.regs regALen := hS5_sys 11 (by decide)
  obtain ⟨s29, eSA, hpc29, hOP29, hmem29, hq29, htc29, ht29, hFr29⟩ :=
    step_streamToSlot (spec := spec) (maxTime := maxTime) hw0 (by simpa using hP1) s5 hS5_pc
      ((hS5_sys 0 (by decide)).trans hGInv.hZero) ((hS5_sys 1 (by decide)).trans hGInv.hOne)
      ((hS5_sys 2 (by decide)).trans hGInv.hW) (by rw [hS5_AP, hS5_AL]; left; omega)
      (hS5_AL ▸ hFitQLen) (by rw [hS5_AP, hS5_AL]; unfold Fits; omega)
      (by rw [hS5_AL]; unfold Fits; omega) (by rw [hS5_AL, hS5_t]; omega)
  rw [hS5_AP, hS5_AL, hS5_m] at hmem29; rw [hS5_AP, hS5_AL, hS5_tc] at htc29; rw [hS5_AL, hS5_t] at ht29
  have hS29_SQ : s29.data.regs fcAdvSaveQLen = c.data.regs regALen := (hFr29 _ (by fsp_nm)).trans hS5_SQ
  obtain ⟨c', eLd, hpc', hPh', hmem', hq', htc', ht', hFr'⟩ :=
    step_loadBankSetPh (spec := spec) (maxTime := maxTime) regOutPtr fcAdvSaveQLen phaseReg
      (by fsp_ne) (by fsp_ne) (by fg_ld_ne) hw0 (by simpa [streamAppendCode_length, Nat.add_assoc] using hP2)
      s29 (by omega) ((hFr29 regZero (by fsp_nm)).trans ((hS5_sys 0 (by decide)).trans hGInv.hZero))
      ((hFr29 regOne (by fsp_nm)).trans ((hS5_sys 1 (by decide)).trans hGInv.hOne))
      ((hFr29 regW (by fsp_nm)).trans ((hS5_sys 2 (by decide)).trans hGInv.hW))
      (by unfold Fits; omega) hFitPh (by rw [hOP29, hS29_SQ]; rcases hDstDisj with h | h <;> [left; right] <;> omega)
      (hS29_SQ ▸ hFitQLen) (by rw [hOP29, hS29_SQ]; unfold Fits; omega)
      (by rw [hS29_SQ]; unfold Fits; omega) (by rw [hS29_SQ]; omega)
  rw [hOP29, hS29_SQ] at hmem' htc'; rw [hS29_SQ] at ht'
  let qBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
  have hLenQ : qBits.length = c.data.regs regALen := unpackWords_length hw0 _ _ _
  have hUnp29 : unpackWords w s29.data.mem (flatSlot w slotWords 0) qBits.length = qBits :=
    hmem29 ▸ unpackWords_writeWords_packBits hw0 _ _ qBits
  rw [← hLenQ, hUnp29, hmem29] at hmem'
  have hFrAll := fr_c3 (W := [fuelReg, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, phaseReg,
      regOutPtr, regOutLen, regBank, regSrcB, regCur, regTmp1, regTmp2, regTmp3])
    hFr' hFr29 hS5_fr (by fg_sub) (by fg_sub) (by fg_sub)
  have hKeep : ∀ rg : FG, (∀ k hk, rg ≠ sysReg k hk) → rg ≠ phaseReg → c'.data.regs rg = s29.data.regs rg :=
    fun rg hne hnePh => hFr' rg (by simp [WLd, hne, hnePh])
  exact ⟨c', (ePre.trans eSA).trans eLd,
    mkGInv hGInv hFrAll (by fg_nc)
      (fun a => by rw [hmem']; exact writeWords_cons_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) (hLenQ.symm ▸ hFitQLen) a)
      (fun a ha => by
        have h1 := htc' ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
        rcases h1 with ((rfl | ha29) | haS) | haD
        · omega
        · have h2 := htc29 ha29; simp only [Finset.mem_union, Finset.mem_Ico] at h2
          rcases h2 with (ha0 | haA) | haB; exact hGInv.hTouched a ha0; all_goals omega
        all_goals omega),
    by omega, (hKeep fuelReg hFuelNeSys hPhNeFuel.symm).trans ((hFr29 fuelReg (by simp [WSa, hFuelNeSys])).trans hS5_F),
    (hKeep _ (flatCtrl_ne_sys 10 (by decide)) hPhNeSave.1.symm).trans ((hFr29 _ (by fsp_nm)).trans hS5_SO),
    (hKeep _ (flatCtrl_ne_sys 11 (by decide)) hPhNeSave.2.1.symm).trans ((hFr29 _ (by fsp_nm)).trans hS5_SR),
    (hKeep _ (flatCtrl_ne_sys 12 (by decide)) hPhNeSave.2.2.symm).trans hS29_SQ,
    hPh', hmem', by rw [hq', hq29, hS5_q], by omega, hFrAll⟩

theorem flatAdvQBridgeCode_exec_pos_at
    {w slotWords dstBank phaseVal maxTime basePC fuelZeroPC fuel advEnd : ℕ}
    {p : FProg} {fuelReg phaseReg : FG} (G_geom : BankGeom w slotWords)
    (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hFuelNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFuelNeSave : fuelReg ≠ fcAdvSaveOut ∧ fuelReg ≠ fcAdvSaveRet ∧ fuelReg ≠ fcAdvSaveQLen)
    (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
    (hPhNeSave : phaseReg ≠ fcAdvSaveOut ∧ phaseReg ≠ fcAdvSaveRet ∧ phaseReg ≠ fcAdvSaveQLen)
    (hPhNeFuel : phaseReg ≠ fuelReg) (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC
      (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC fuelReg phaseReg))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hFuel : c.data.regs fuelReg = fuel + 1) (hFitFuel : Fits w fuel) (hFitPh : Fits w phaseVal)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ advEnd)
    (hQLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords)
    (hQLenBank : 1 + wordsFor w (c.data.regs regALen) ≤ bankSz w)
    (hFitQLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (42 * c.data.regs regALen + 17) ≤ maxTime) :
    AdvQPost(w, slotWords, dstBank, phaseVal, maxTime, basePC, fuel, p, fuelReg, phaseReg, c) :=
  flatAdvQBridgeCode_exec_pos_bank (dstSz := bankSz w) G_geom hAdvEnd hFuelNeSys hFuelNeSave
    hPhNeSys hPhNeSave hPhNeFuel (by omega)
    (Or.inr (by have := flatSlot_ge_three_bank w slotWords 0; omega))
    hProg c hGInv hpc hFuel hFitFuel hFitPh hSrcEnd hQLenSlot hQLenBank hFitQLen hTime

/-- `52`-instruction Bank-`0` adversary answer bridge. -/
@[expose] def flatAdvQRetCode (w slotWords basePC advDispPC : ℕ) : FProg :=
  [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 0),
   .copy regALen fcAdvSaveQLen, .copy regAOut fcAdvSaveOut] ++
  concatPackToACode (basePC + 5) ++ [.copy regRetIdx fcAdvSaveRet, .jump advDispPC]

@[simp] theorem flatAdvQRetCode_length (w slotWords basePC advDispPC : ℕ) :
    (flatAdvQRetCode (r_A := r_A) w slotWords basePC advDispPC).length = 52 := by
  simp [flatAdvQRetCode, concatPackToACode_length]

theorem flatAdvQRetCode_progAllowed {tgtOK : ℕ → Prop} (w slotWords basePC advDispPC : ℕ)
    (hDisp : tgtOK advDispPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 52 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatAdvQRetCode w slotWords basePC advDispPC) :=
  progAllowed_append (flatRetConcatCore_progAllowed w slotWords basePC 0 _ _ fun t h1 h2 => hIn t h1 (by omega))
    (by simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap, hDisp])

theorem flatAdvQRetCode_progSmallC {w slotWords basePC advDispPC : ℕ}
    (G_geom : BankGeom w slotWords) (hDisp : advDispPC < immCapC) (hEnd : basePC + 52 < immCapC) :
    ProgSmallC (flatAdvQRetCode (r_A := r_A) w slotWords basePC advDispPC) :=
  progSmallC_append
    (flatRetConcatCore_progSmallC G_geom (by decide) _ _ (regSmall_flatCtrl _ _) (regSmall_flatCtrl _ _) (by omega))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcAdvSaveRet, hDisp])

theorem flatAdvQRetCode_exec_at {w slotWords maxTime basePC advDispPC advEnd : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords) (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hProg : ProgAt p basePC (flatAdvQRetCode w slotWords basePC advDispPC))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs fcAdvSaveQLen) ≤ slotWords)
    (hRespGe : advEnd ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hOutEnd : c.data.regs fcAdvSaveOut +
      wordsFor w (c.data.regs fcAdvSaveQLen + c.data.regs regALen) ≤ advEnd)
    (hFitTot : Fits w (c.data.regs fcAdvSaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcAdvSaveQLen + c.data.regs regALen) + 12) ≤ maxTime) :
    let qBits := unpackWords w c.data.mem (flatSlot w slotWords 0) (c.data.regs fcAdvSaveQLen)
    let respBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = advDispPC ∧
      c'.data.regs regSrcB = (qBits ++ respBits).length ∧
      c'.data.regs regRetIdx = c.data.regs fcAdvSaveRet ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcAdvSaveOut)
        (packBits w (qBits ++ respBits)) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (c.data.regs fcAdvSaveQLen + c.data.regs regALen) + 12) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, hMF50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide)
      fcAdvSaveQLen fcAdvSaveOut (flatCtrl_ne_sys 12 (by decide)) (flatCtrl_ne_sys 10 (by decide))
      hP01 c hGInv hpc hQLenSlot
      (Or.inr (by have := flatSlot_ge_three_bank w slotWords 0; omega))
      (Or.inr (by omega)) (by omega) (by omega) hFitTot (by omega)
  have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime)
    [.copy regRetIdx fcAdvSaveRet] s50
    (by simpa [concatPackToACode_length, Nat.add_assoc] using hP2) hpc50 (by simp; omega)
    ⟨trivial, trivial⟩
  let s51 := straightCfgRun [.copy regRetIdx fcAdvSaveRet] s50
  let c' : FCfg := ⟨advDispPC, s51.data, s51.time + 1, s51.queries, s51.touched⟩
  have hFrAll : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
      c'.data.regs rg = c.data.regs rg :=
    fr_c2 (W₁ := [regRetIdx]) (fun rg h => straightCfgRun_reg_frame [.copy regRetIdx fcAdvSaveRet]
      s50 rg (by simpa [writtenRegs, instrWrittenRegs] using h)) hFr50 (by fg_sub) (by fg_sub)
  exact ⟨c', eCore.trans dSuf.ramExec_eq, mkGInv hGInv hFrAll (by fg_nc) hMF50 htc50,
    rfl, by dsimp [c', s51]; fg_sregs; exact hSB50,
    by dsimp [c', s51]; fg_sregs; exact hFr50 fcAdvSaveRet (by fsp_nm),
    hmem50, hq50, by dsimp [c', s51, straightCfgRun, straightCfgStep]; omega, hFrAll⟩

/-- `12`-instruction adversary-halt / fuel-zero bool loader. -/
@[expose] def flatAdvHaltCode (dstBank phaseVal basePC : ℕ) (bitReg phaseReg : FG) : FProg :=
  extractBoolBitCode bitReg basePC ++ [.jump (basePC + 7), .const bitReg 0, .const regBank dstBank] ++
  loadBoolAtBankCode bitReg ++ [.const phaseReg phaseVal]

@[simp] theorem flatAdvHaltCode_length (dstBank phaseVal basePC : ℕ) (bitReg phaseReg : FG) :
    (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg).length = 12 := by
  simp [flatAdvHaltCode, extractBoolBitCode_length, loadBoolAtBankCode_length]

theorem flatAdvHaltCode_progAllowed {tgtOK : ℕ → Prop} (dstBank phaseVal basePC : ℕ)
    (bitReg phaseReg : FG) (hBit : isProtectedCapReg bitReg = false)
    (hPh : isProtectedCapReg phaseReg = false)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 12 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg) := by
  unfold flatAdvHaltCode; repeat' (with_reducible apply progAllowed_append)
  · exact extractBoolBitCode_progAllowed bitReg basePC (by simp [hBit])
      (hIn (basePC + 5) (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hBit, isProt_sys_nonCap, hIn (basePC + 7) (by omega) (by omega)]
  · exact loadBoolAtBankCode_progAllowed bitReg
  · simp [ProgAllowed, InstrAllowed, hPh]

theorem flatAdvHaltCode_progSmallC {dstBank phaseVal basePC : ℕ} (bitReg phaseReg : FG)
    (hBitSm : RegSmall bitReg = true) (hPhSm : RegSmall phaseReg = true)
    (hDst : dstBank < immCapC) (hPhVal : phaseVal < immCapC) (hEnd : basePC + 12 < immCapC) :
    ProgSmallC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  unfold flatAdvHaltCode; repeat' (with_reducible apply progSmallC_append)
  · exact extractBoolBitCode_progSmallC bitReg basePC hBitSm (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hBitSm, c0, hDst,
      show basePC + 7 < immCapC by omega]
  · exact loadBoolAtBankCode_progSmallC bitReg hBitSm
  · simp [ProgSmallC, InstrSmallC, hPhSm, hPhVal]

section AdvHaltExec

variable {r₀ w slotWords dstBank dstSz phaseVal maxTime basePC : ℕ}
  {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
  {bitReg phaseReg : Fin (linkRegs rChain (flatRShift + r_A))} (G_geom : BankGeom w slotWords)
  (hBitNeSys : ∀ k hk, bitReg ≠ sysReg k hk) (hPhNeSys : ∀ k hk, phaseReg ≠ sysReg k hk)
  (hPhNeBit : phaseReg ≠ bitReg) (hDst2 : 2 ≤ dstSz) (hDstEnd : dstBank + dstSz ≤ 4 * bankSz w)
  (hProg : ProgAt p basePC (flatAdvHaltCode dstBank phaseVal basePC bitReg phaseReg))
  (snap : RAMSnapshot r₀)

include G_geom hBitNeSys hPhNeSys hPhNeBit hDst2 hDstEnd hProg in
private theorem flatAdvHaltCode_exec_load (b : Bool) (c : FCfg) (hGInv : GlobalStateInv w c)
    (hpc : c.pc = basePC + 7) (hBit : c.data.regs bitReg = if b then 1 else 0)
    (hFitPh : Fits w phaseVal)
    (hMemSnap : ∀ u < dstSz, c.data.mem (dstBank + u) = snap.data.mem u)
    (hTime : c.time + 5 ≤ maxTime) :
    AdvHaltPost(w, dstBank, dstSz, phaseVal, maxTime, basePC, 5, p, bitReg, phaseReg, snap, b,
      (if b then 1 else 0), c, [regBank, regTmp1, phaseReg]) := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  obtain ⟨hP02, hP3⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
  obtain ⟨_, hP1⟩ := ProgAt.split_append hP01
  let s1 := RAMCfg.mk (basePC + 8) (c.data.set regBank dstBank) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; simpa [extractBoolBitCode_length, Nat.add_assoc] using hP1 2 (by simp))
      (by unfold Fits; omega) (by omega)
  obtain ⟨c₀, s4, hLoad, eLoad, hpc4, hpc0, ht0, hq0, hregs0, hMemIn, hMemOut, hMemFits,
      hFr4, hq4, htc4, ht4⟩ :=
    loadBoolAtBankCode_exec (spec := spec) (w := w) (maxTime := maxTime) (bankSize := dstSz)
      hw2 (hBitNeSys 16 (by decide)) hDst2 (by omega)
      (by simpa [extractBoolBitCode_length, Nat.add_assoc] using hP2) snap b s1 rfl
      (by dsimp [s1]; fsp_upd; exact hGInv.hOne) (by dsimp [s1]; fsp_upd)
      (by simp [s1, RAMData.set, Function.update_of_ne (hBitNeSys 3 (by decide)), hBit])
      hMemSnap (by dsimp [s1]; omega)
  let c' := RAMCfg.mk (basePC + 12) (s4.data.set phaseReg phaseVal) (s4.time + 1) s4.queries s4.touched
  have ePh : ramExec (spec := spec) w p maxTime s4 = ramExec w p maxTime c' := by
    simpa [c', hpc4, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) s4
      (by rw [hpc4]; simpa [extractBoolBitCode_length, loadBoolAtBankCode_length, Nat.add_assoc] using hP3 0 (by simp))
      hFitPh (by dsimp [s1] at ht4; omega)
  have hFrAll : ∀ rg : FG, rg ∉ ([regBank, regTmp1, phaseReg] : List _) → c'.data.regs rg = c.data.regs rg :=
    fr_c3 (W₁ := [phaseReg]) (W₂ := [regTmp1]) (W₃ := [regBank])
      (fun _ h => Function.update_of_ne (by simpa using h) _ _)
      (fun _ h => hFr4 _ (by simpa using h)) (fun _ h => Function.update_of_ne (by simpa using h) _ _)
      (by fg_sub) (by fg_sub) (by fg_sub)
  exact ⟨c₀, c', hLoad, e0.trans (eLoad.trans ePh),
    mkGInv hGInv hFrAll (by fg_nc) (fun a => hMemFits a (hGInv.hMemFits a))
      (fun a ha => (Finset.mem_union.1 (htc4 ha)).elim (hGInv.hTouched a) fun h => by simp at h; omega),
    rfl, hpc0, ht0, hq0, hregs0,
    (hFrAll bitReg (by simp [hBitNeSys, hPhNeBit.symm])).trans hBit,
    by simp [c', RAMData.set], hMemIn, hMemOut, hq4, by dsimp [c', s1] at ht4 ⊢; omega, hFrAll⟩

include G_geom hBitNeSys hPhNeSys hPhNeBit hDst2 hDstEnd hProg in
private theorem flatAdvHalt_wrap {dt : ℕ} (b : Bool) (c s : FCfg) (hGInv : GlobalStateInv w c)
    (hFitPh : Fits w phaseVal) (hMemSnap : ∀ u < dstSz, c.data.mem (dstBank + u) = snap.data.mem u)
    (ePre : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s)
    (hS_pc : s.pc = basePC + 7) (hS_bit : s.data.regs bitReg = if b then 1 else 0)
    (hS_mem : s.data.mem = c.data.mem) (hS_q : s.queries = c.queries)
    (hS_tc : ∀ a ∈ s.touched, a < 15 * bankSz w) (hS_t : s.time ≤ c.time + dt)
    (hS_fr : ∀ rg : FG, rg ≠ bitReg → s.data.regs rg = c.data.regs rg)
    (hTime : c.time + (dt + 5) ≤ maxTime) :
    AdvHaltPost(w, dstBank, dstSz, phaseVal, maxTime, basePC, dt + 5, p, bitReg, phaseReg, snap, b,
      (if b then 1 else 0), c, [bitReg, regBank, regTmp1, phaseReg]) := by
  have hGS : GlobalStateInv w s :=
    mkGInv (W := [bitReg]) hGInv (fun _ h => hS_fr _ (by simpa using h)) (by fg_nc)
      (fun a => by rw [hS_mem]; exact hGInv.hMemFits a) hS_tc
  obtain ⟨c₀, c', hLoad, eTail, hG', hpc', hpc0, ht0, hq0, hregs0, hBit', hPh',
      hMemIn, hMemOut, hq', ht', hFr'⟩ :=
    flatAdvHaltCode_exec_load (spec := spec) (maxTime := maxTime) G_geom hBitNeSys hPhNeSys
      hPhNeBit hDst2 hDstEnd hProg snap b s hGS hS_pc hS_bit hFitPh
      (fun u hu => by rw [hS_mem]; exact hMemSnap u hu) (by omega)
  exact ⟨c₀, c', hLoad, ePre.trans eTail, hG', hpc', hpc0, ht0, hq0, hregs0, hBit', hPh',
    hMemIn, fun a ha => (hMemOut a ha).trans (congrFun hS_mem a), hq'.trans hS_q, by omega,
    fr_c2 hFr' (W₂ := [bitReg]) (fun _ h => hS_fr _ (by simpa using h)) (by fg_sub) (by fg_sub)⟩

include G_geom hBitNeSys hPhNeSys hPhNeBit hDst2 hDstEnd hProg in
theorem flatAdvHaltCode_exec_halt_bank (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hFitPh : Fits w phaseVal)
    (hMemSnap : ∀ u < dstSz, c.data.mem (dstBank + u) = snap.data.mem u)
    (hTime : c.time + 11 ≤ maxTime) :
    let b := decodeOrDefault false (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))
    AdvHaltPost(w, dstBank, dstSz, phaseVal, maxTime, basePC, 11, p, bitReg, phaseReg, snap, b,
      (if b then 1 else 0), c, [bitReg, regBank, regTmp1, phaseReg]) := by
  obtain ⟨hP02, _⟩ := ProgAt.split_append hProg; obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  obtain ⟨s5, eExt, hpc5, hBit5, hFr5, hmem5, hq5, _, htc5, ht5⟩ :=
    extractBoolBitCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      (by have := G_geom.hw_lo; omega) (hBitNeSys 0 (by decide)).symm (hBitNeSys 1 (by decide)).symm
      (hBitNeSys 10 (by decide)).symm (hBitNeSys 11 (by decide)).symm hP0 c hpc
      hGInv.hZero hGInv.hOne (by omega)
  let s6 := RAMCfg.mk (basePC + 7) s5.data (s5.time + 1) s5.queries s5.touched
  have eJmp : ramExec (spec := spec) w p maxTime s5 = ramExec w p maxTime s6 := by
    simpa [s6, hpc5] using exec_jump (spec := spec) (maxTime := maxTime) s5
      (by rw [hpc5]; simpa [extractBoolBitCode_length] using hP1 0 (by simp)) (by omega)
  exact flatAdvHalt_wrap (dt := 6) G_geom hBitNeSys hPhNeSys hPhNeBit hDst2 hDstEnd hProg snap _
    c s6 hGInv hFitPh hMemSnap (eExt.trans eJmp) rfl hBit5 hmem5 hq5
    (fun a ha => (Finset.mem_insert.1 (htc5 ha)).elim (fun h => h ▸ hAPtrLt) (hGInv.hTouched a))
    (by dsimp [s6]; omega) hFr5 hTime

include G_geom hBitNeSys hPhNeSys hPhNeBit hDst2 hDstEnd hProg in
theorem flatAdvHaltCode_exec_fuelZero_bank (c : FCfg) (hGInv : GlobalStateInv w c)
    (hpc : c.pc = basePC + 6) (hFitPh : Fits w phaseVal)
    (hMemSnap : ∀ u < dstSz, c.data.mem (dstBank + u) = snap.data.mem u)
    (hTime : c.time + 6 ≤ maxTime) :
    AdvHaltPost(w, dstBank, dstSz, phaseVal, maxTime, basePC, 6, p, bitReg, phaseReg, snap, false,
      0, c, [bitReg, regBank, regTmp1, phaseReg]) := by
  obtain ⟨hP02, _⟩ := ProgAt.split_append hProg; obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
  obtain ⟨_, hP1⟩ := ProgAt.split_append hP01
  let s1 := RAMCfg.mk (basePC + 7) (c.data.set bitReg 0) (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; simpa [extractBoolBitCode_length, Nat.add_assoc] using hP1 1 (by simp))
      (Nat.two_pow_pos w) (by omega)
  simpa using flatAdvHalt_wrap (dt := 1) G_geom hBitNeSys hPhNeSys hPhNeBit hDst2 hDstEnd hProg snap
    false c s1 hGInv hFitPh hMemSnap e0 rfl (by simp [s1, RAMData.set]) rfl rfl hGInv.hTouched
    (by dsimp [s1]; omega) (fun _ h => Function.update_of_ne h _ _) hTime

end AdvHaltExec

end AdvQGadgets

/-! ## §2. `R_pref.handlePreP` Tag Splitter (`flatPreExitCode`) -/

section PreExitGadget

/-- `64`-instruction `R_pref.handlePreP` output tag splitter. -/
@[expose] def flatPreExitCode (w slotWords basePC extractCtxPC contPC : ℕ) : FProg :=
  [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
   .branch (.eq regTmp1 regZero) (basePC + 34)] ++
  [.const fcPaused 1] ++
  ([.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)] ++
    wordShiftRight1PackCode (basePC + 7) ++
    [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump extractCtxPC]) ++
  ([.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)] ++
    wordShiftRight1PackCode (basePC + 37) ++
    [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump contPC])

@[simp] theorem flatPreExitCode_length (w slotWords basePC extractCtxPC contPC : ℕ) :
    (flatPreExitCode (r_A := r_A) w slotWords basePC extractCtxPC contPC).length = 64 := by
  simp [flatPreExitCode, wordShiftRight1PackCode_length]

theorem flatPreExitCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords basePC extractCtxPC contPC : ℕ)
    (hExt : tgtOK extractCtxPC) (hCont : tgtOK contPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 64 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatPreExitCode w slotWords basePC extractCtxPC contPC) := by
  have hIn34 := hIn (basePC + 34) (by omega) (by omega)
  unfold flatPreExitCode; repeat' (with_reducible apply progAllowed_append)
  all_goals first
    | exact wordShiftRight1PackCode_progAllowed _
        (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
    | fg_pa_step

theorem flatPreExitCode_progSmallC {w slotWords basePC extractCtxPC contPC : ℕ}
    (G_geom : BankGeom w slotWords) (hExt : extractCtxPC < immCapC)
    (hCont : contPC < immCapC) (hEnd : basePC + 64 < immCapC) :
    ProgSmallC (flatPreExitCode (r_A := r_A) w slotWords basePC extractCtxPC contPC) := by
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have hS3 := flatSlot_lt_immCapC G_geom (s := 3) (by decide)
  have h34 : basePC + 34 < immCapC := by omega
  unfold flatPreExitCode; repeat' (with_reducible apply progSmallC_append)
  all_goals first | exact wordShiftRight1PackCode_progSmallC (by omega) | fg_psc_step

theorem flatPreExitCode_exec {w slotWords maxTime basePC extractCtxPC contPC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatPreExitCode w slotWords basePC extractCtxPC contPC))
    (tag : Bool) (tl : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = tag :: tl)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 3 * bankSz w)
    (hTlSlot : wordsFor w tl.length ≤ slotWords) (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (11 * (tl.length / w) + 24) ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = (if tag then extractCtxPC else contPC) ∧
      c'.data.regs regAPtr = flatSlot w slotWords 3 ∧ c'.data.regs regALen = tl.length ∧
      (tag = true → c'.data.regs fcPaused = 1) ∧
      (tag = false → c'.data.regs fcPaused = c.data.regs fcPaused) ∧
      c'.data.mem = writeWords c.data.mem (flatSlot w slotWords 3) (packBits w tl) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (11 * (tl.length / w) + 24) ∧
      ∀ rg : FG, rg ∉ ([fcPaused, regAPtr, regALen, regOutPtr, regOutLen, regStage,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  obtain ⟨hLenEq, hAPtrLt3⟩ := fg_unp_len_aptr G_geom hUnp hSrcEnd
  have hS3Ge := flatSlot_ge_three_bank w slotWords 3
  have hS3End : flatSlot w slotWords 3 + wordsFor w tl.length ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega
  have hFitS3 : Fits w (flatSlot w slotWords 3) := by unfold Fits; omega
  obtain ⟨hP02, hPF⟩ := ProgAt.split_append hProg; obtain ⟨hP01, hPT⟩ := ProgAt.split_append hP02
  obtain ⟨hPTag, hPSet⟩ := ProgAt.split_append hP01
  obtain ⟨s3, eTag, hGS3, hpc3, hmem3, hq3, ht3, hFr3⟩ :=
    step_tagBit0 (spec := spec) (maxTime := maxTime) hw0 hPTag tag tl c hGInv hpc hUnp (by omega) (by omega)
  have hStepTail : ∀ (subPC jmpPC : ℕ) (s : FCfg),
      ProgAt p subPC ([.copy regOutPtr regAPtr, .copy regOutLen regALen,
        .const regStage (flatSlot w slotWords 3)] ++ wordShiftRight1PackCode (subPC + 3) ++
        [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB, .jump jmpPC]) →
      GlobalStateInv w s → s.pc = subPC → s.data.mem = c.data.mem → s.queries = c.queries →
      s.time ≤ c.time + 4 → s.data.regs regAPtr = c.data.regs regAPtr →
      s.data.regs regALen = c.data.regs regALen →
      ∃ c' : FCfg, ramExec (spec := spec) w p maxTime s = ramExec w p maxTime c' ∧
        GlobalStateInv w c' ∧ c'.pc = jmpPC ∧ c'.data.regs regAPtr = flatSlot w slotWords 3 ∧
        c'.data.regs regALen = tl.length ∧
        c'.data.mem = writeWords c.data.mem (flatSlot w slotWords 3) (packBits w tl) ∧
        c'.queries = c.queries ∧ c'.time ≤ c.time + (11 * (tl.length / w) + 24) ∧
        ∀ rg : FG, rg ∉ ([regAPtr, regALen, regOutPtr, regOutLen, regStage, regSrcB,
          regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = s.data.regs rg := by
    intro subPC jmpPC s hTail hGS hpcS hmemS hqS htS hSAP hSAL
    obtain ⟨hP01', hP2'⟩ := ProgAt.split_append hTail; obtain ⟨hP0', hP1'⟩ := ProgAt.split_append hP01'
    let pre : FProg := [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 3)]
    have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre s hP0' hpcS (by simp [pre]; omega)
      ⟨trivial, trivial, hFitS3, trivial⟩
    let sP := straightCfgRun pre s
    have hSP_t : sP.time = s.time + 3 := straightCfgRun_time pre s rfl
    have hSP_fr : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage] : List _) → sP.data.regs rg = s.data.regs rg :=
      fun rg h => straightCfgRun_reg_frame pre s rg (by simpa [pre, writtenRegs, instrWrittenRegs] using h)
    have hSP_OP : sP.data.regs regOutPtr = c.data.regs regAPtr := by dsimp [sP, pre]; fg_sregs; exact hSAP
    have hSP_OL : sP.data.regs regOutLen = c.data.regs regALen := by dsimp [sP, pre]; fg_sregs; exact hSAL
    have hSP_St : sP.data.regs regStage = flatSlot w slotWords 3 := by dsimp [sP, pre]; fg_sregs
    obtain ⟨s27, eShr, hpc27, _, hSB27, hmem27, hq27, htc27, ht27, hFr27⟩ :=
      wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) hw2 hP1' sP
        (by rw [straightCfgRun_pc pre s rfl, hpcS]) ((hSP_fr _ (by fsp_nm)).trans hGS.hZero)
        ((hSP_fr _ (by fsp_nm)).trans hGS.hOne) ((hSP_fr _ (by fsp_nm)).trans hGS.hW)
        (by rw [hSP_OL, hLenEq]; omega) (hSP_OL ▸ hFitLen) (fun _ _ => hGS.hMemFits _)
        (by rw [hSP_OP, hSP_OL, hSP_St]; left; omega) (by rw [hSP_OP, hSP_OL]; unfold Fits; omega)
        (by rw [hSP_St, hSP_OL, hLenEq, Nat.add_sub_cancel]; unfold Fits; omega)
        (by rw [hSP_OL, hLenEq, Nat.add_sub_cancel, hSP_t]; omega)
    rw [hSP_OL, hLenEq, Nat.add_sub_cancel] at hSB27 ht27
    change s27.data.mem = writeWords s.data.mem _ (packBits w (List.drop 1 (unpackWords w s.data.mem _ _))) at hmem27
    rw [hSP_OP, hSP_OL, hSP_St, hmemS, hUnp] at hmem27; rw [hSP_OP, hSP_OL, hSP_St] at htc27; rw [hSP_t] at ht27
    simp only [List.drop_succ_cons, List.drop_zero] at hmem27
    let suf : FProg := [.const regAPtr (flatSlot w slotWords 3), .copy regALen regSrcB]
    have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) suf s27
      (by simpa [suf, wordShiftRight1PackCode_length, Nat.add_assoc] using hP2') (by omega)
      (by simp [suf]; omega) ⟨hFitS3, trivial, trivial⟩
    let s29 := straightCfgRun suf s27
    let c' : FCfg := ⟨jmpPC, s29.data, s29.time + 1, s29.queries, s29.touched⟩
    have hFrT := fr_c3 (W := [regAPtr, regALen, regOutPtr, regOutLen, regStage, regSrcB,
        regPaused, regCur, regTmp1, regTmp2, regTmp3]) (W₁ := [regAPtr, regALen])
      (fun rg h => straightCfgRun_reg_frame suf s27 rg (by simpa [suf, writtenRegs, instrWrittenRegs] using h))
      hFr27 hSP_fr (by fg_sub) (by fg_sub) (by fg_sub)
    exact ⟨c', (dPre.ramExec_eq.trans eShr).trans dSuf.ramExec_eq,
      mkGInv hGS hFrT (by fg_nc) (fun a => by change s27.data.mem a < 2 ^ w; rw [hmem27]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
        (fun a ha => by
          have h1 := htc27 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
          rcases h1 with (ha0 | haS) | haD; exact hGS.hTouched a ha0; omega; · rw [hLenEq, Nat.add_sub_cancel] at haD; omega),
      rfl, by dsimp [c', s29, suf]; fg_sregs, by dsimp [c', s29, suf]; fg_sregs; exact hSB27, hmem27,
      by change s27.queries = _; rw [hq27]; exact hqS,
      by dsimp [c']; rw [straightCfgRun_time suf s27 rfl]; simp [suf]; omega, hFrT⟩
  cases tag with
  | true =>
      let s4 := RAMCfg.mk (basePC + 4) (s3.data.set fcPaused 1) (s3.time + 1) s3.queries s3.touched
      have eSet : ramExec (spec := spec) w p maxTime s3 = ramExec w p maxTime s4 := by
        simpa [s4, hpc3, Nat.add_assoc] using exec_const (spec := spec) (maxTime := maxTime) s3
          (hpc3 ▸ hPSet 0 (by simp)) (by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega) (by omega)
      have hFr4 : ∀ rg : FG, rg ∉ ([fcPaused, regTmp1] : List _) → s4.data.regs rg = c.data.regs rg :=
        fr_c2 (W₁ := [fcPaused]) (W₂ := [regTmp1]) (h := s4.data.regs) (g := s3.data.regs) (f := c.data.regs)
          (fun _ h => Function.update_of_ne (by simpa using h) _ _)
          (fun _ h => hFr3 _ (by simpa using h)) (by fg_sub) (by fg_sub)
      have hGS4 := mkGInv (c' := s4) (W := [fcPaused]) hGS3
        (fun _ h => Function.update_of_ne (by simpa using h) _ _)
        (by fg_nc) hGS3.hMemFits hGS3.hTouched
      obtain ⟨c', eT, hG', hpc', hAP', hAL', hmem', hq', ht', hFr'⟩ :=
        hStepTail (basePC + 4) extractCtxPC s4 (by simpa [Nat.add_assoc] using hPT) hGS4 rfl
          hmem3 hq3 (by dsimp [s4]; omega) (hFr4 regAPtr (by fsp_nm)) (hFr4 regALen (by fsp_nm))
      exact ⟨c', eTag.trans (eSet.trans eT), hG', hpc', hAP', hAL',
        fun _ => (hFr' fcPaused (by fsp_nm)).trans (by dsimp [s4]; fsp_upd),
        fun h => Bool.noConfusion h, hmem', hq', ht', fr_c2 hFr' hFr4 (by fg_sub) (by fg_sub)⟩
  | false =>
      obtain ⟨c', eT, hG', hpc', hAP', hAL', hmem', hq', ht', hFr'⟩ :=
        hStepTail (basePC + 34) contPC s3 (by simpa [wordShiftRight1PackCode_length, Nat.add_assoc] using hPF)
          hGS3 hpc3 hmem3 hq3 (by omega) (hFr3 _ (by fsp_ne)) (hFr3 _ (by fsp_ne))
      exact ⟨c', eTag.trans eT, hG', hpc', hAP', hAL', fun h => Bool.noConfusion h,
        fun _ => (hFr' fcPaused (by fsp_nm)).trans (hFr3 fcPaused (by fsp_ne)), hmem', hq', ht',
        fr_c2 hFr' (W₂ := [regTmp1]) (fun _ h => hFr3 _ (by simpa using h)) (by fg_sub) (by fg_sub)⟩

end PreExitGadget

/-! ## §3. Stage-2 `R_pref` `MPrimGA + SessGA` Router & Return -/

section R2SessGadgets

/-- `60`-instruction Stage-2 `R_pref` query router (`MPrimGA + SessGA`). -/
@[expose] def flatR2SessBridgeCode (w slotWords basePC primCallPC qUpPC : ℕ) : FProg :=
  ([.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut] ++
   [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) primCallPC]) ++
  [.copy fcR2SaveQLen regALen] ++
  ([.const regOutPtr (flatSlot w slotWords 1), .const regSrcB 0] ++
    streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 8)) ++
  ([.const regOutPtr (flatSlot w slotWords 1), .copy regOutLen fcR2SaveQLen,
    .const regStage (upGQSlot w slotWords 0)] ++ wordShiftRight1PackCode (basePC + 33)) ++
  [.const regOutPtr (upGQSlot w slotWords 0), .copy regOutLen regSrcB, .jump qUpPC]

@[simp] theorem flatR2SessBridgeCode_length (w slotWords basePC primCallPC qUpPC : ℕ) :
    (flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC).length = 60 := by
  simp [flatR2SessBridgeCode, streamAppendCode_length, wordShiftRight1PackCode_length]

theorem flatR2SessBridgeCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords basePC primCallPC qUpPC : ℕ) (hPrim : tgtOK primCallPC) (hQUp : tgtOK qUpPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 60 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC) := by
  unfold flatR2SessBridgeCode; repeat' (with_reducible apply progAllowed_append)
  all_goals first
    | exact flatSA_progAllowed (basePC + 8) fun t h1 h2 => hIn t (by omega) (by omega)
    | exact wordShiftRight1PackCode_progAllowed (basePC + 33)
        (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
    | fg_pa_step

theorem flatR2SessBridgeCode_progSmallC {w slotWords basePC primCallPC qUpPC : ℕ}
    (G_geom : BankGeom w slotWords) (hPrim : primCallPC < immCapC) (hQUp : qUpPC < immCapC)
    (hEnd : basePC + 60 < immCapC) :
    ProgSmallC (flatR2SessBridgeCode (r_A := r_A) w slotWords basePC primCallPC qUpPC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS1 := flatSlot_lt_immCapC G_geom (s := 1) (by decide)
  have hUp : upGQSlot w slotWords 0 < immCapC := G_geom.slot_lt_immCap (by decide)
  unfold flatR2SessBridgeCode; repeat' (with_reducible apply progSmallC_append)
  all_goals first
    | exact flatSA_progSmallC (by omega)
    | exact wordShiftRight1PackCode_progSmallC (by omega)
    | fg_psc_step

private theorem flatR2SessBridge_pre {w maxTime basePC primCallPC : ℕ} {p : FProg} (hw0 : 0 < w)
    (hProg : ProgAt p basePC ([.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut] ++
      [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
       .branch (.eq regTmp1 regZero) primCallPC]))
    (tag : Bool) (tl : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = tag :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = (if tag then basePC + 5 else primCallPC) ∧
      c'.data.regs fcR2SaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcR2SaveOut = c.data.regs regAOut ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 5 ∧
      ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, regTmp1] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let pre : FProg := [.copy fcR2SaveRet regRetIdx, .copy fcR2SaveOut regAOut]
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP0 hpc
    (by simp [pre]; omega) ⟨trivial, trivial, trivial⟩
  let s2 := straightCfgRun pre c
  have hS2_fr : ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut] : List _) →
      s2.data.regs rg = c.data.regs rg := fun rg h =>
    straightCfgRun_reg_frame pre c rg (by simpa [pre, writtenRegs, instrWrittenRegs] using h)
  have hGS2 := mkGInv hGInv hS2_fr (by fg_nc) hGInv.hMemFits hGInv.hTouched
  obtain ⟨c', eTag, hG', hpc', hmem', hq', ht', hFr'⟩ :=
    step_tagBit0 (spec := spec) (maxTime := maxTime) hw0 hP1 tag tl s2 hGS2
      (by rw [straightCfgRun_pc pre c rfl, hpc])
      (by rw [hS2_fr regAPtr (by fsp_nm), hS2_fr regALen (by fsp_nm)]; exact hUnp)
      (by rw [hS2_fr regAPtr (by fsp_nm)]; exact hAPtrLt)
      (by rw [straightCfgRun_time pre c rfl]; simp [pre]; omega)
  exact ⟨c', dPre.ramExec_eq.trans eTag, hG', by rw [hpc']; cases tag <;> simp [Nat.add_assoc],
    (hFr' fcR2SaveRet (by fsp_ne)).trans (by dsimp [s2, pre]; fg_sregs),
    (hFr' fcR2SaveOut (by fsp_ne)).trans (by dsimp [s2, pre]; fg_sregs),
    hmem', hq', by rw [ht', straightCfgRun_time pre c rfl]; simp [pre],
    fr_c2 (W₁ := [regTmp1]) (fun _ h => hFr' _ (by simpa using h)) hS2_fr (by fg_sub) (by fg_sub)⟩

theorem flatR2SessBridgeCode_exec_mprim {w slotWords maxTime basePC primCallPC qUpPC : ℕ}
    {p : FProg} (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC))
    (tl : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = primCallPC ∧
      c'.data.regs fcR2SaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcR2SaveOut = c.data.regs regAOut ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 5 ∧
      ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, regTmp1] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP03, _⟩ := ProgAt.split_append hProg; obtain ⟨hP02, _⟩ := ProgAt.split_append hP03
  obtain ⟨hP01, _⟩ := ProgAt.split_append hP02; obtain ⟨hP0, _⟩ := ProgAt.split_append hP01
  simpa using flatR2SessBridge_pre (spec := spec) (maxTime := maxTime)
    (by have := G_geom.hw_lo; omega) hP0 false tl c hGInv hpc hUnp hAPtrLt hTime

theorem flatR2SessBridgeCode_exec_sess {w slotWords maxTime basePC primCallPC qUpPC : ℕ}
    {p : FProg} (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR2SessBridgeCode w slotWords basePC primCallPC qUpPC))
    (sqBits : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: sqBits)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 3 * bankSz w)
    (hLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords) (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (21 * (sqBits.length + 1) + 11 * (sqBits.length / w) + 32) ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = qUpPC ∧
      c'.data.regs fcR2SaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcR2SaveOut = c.data.regs regAOut ∧
      c'.data.regs fcR2SaveQLen = sqBits.length + 1 ∧
      c'.data.regs regOutPtr = upGQSlot w slotWords 0 ∧
      c'.data.regs regOutLen = sqBits.length ∧
      c'.data.mem = writeWords
        (writeWords c.data.mem (flatSlot w slotWords 1) (packBits w (true :: sqBits)))
        (upGQSlot w slotWords 0) (packBits w sqBits) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (sqBits.length + 1) + 11 * (sqBits.length / w) + 32) ∧
      ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regOutPtr, regOutLen, regStage,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  obtain ⟨hLenEq, hAPtrLt3⟩ := fg_unp_len_aptr G_geom hUnp hSrcEnd
  have hS1Ge := flatSlot_ge_three_bank w slotWords 1
  have hS1End : flatSlot w slotWords 1 + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 1) (by decide); omega
  have hUpGe : 14 * bankSz w ≤ upGQSlot w slotWords 0 := by unfold upGQSlot slotBase; omega
  have hUpEnd : upGQSlot w slotWords 0 + wordsFor w sqBits.length ≤ 15 * bankSz w := by
    have := G_geom.hSlot_fit; have := wordsFor_mono w (show sqBits.length ≤ c.data.regs regALen by omega)
    unfold upGQSlot slotBase; omega
  obtain ⟨hP03, hP3⟩ := ProgAt.split_append hProg; obtain ⟨hP02, hP2⟩ := ProgAt.split_append hP03
  obtain ⟨hP01, hP1⟩ := ProgAt.split_append hP02; obtain ⟨hP0, hPCopy⟩ := ProgAt.split_append hP01
  obtain ⟨s5, ePre, hGS5, hpc5, hS5_SR, hS5_SO, hmem5, hq5, ht5, hFr5⟩ :=
    flatR2SessBridge_pre (spec := spec) (maxTime := maxTime) hw0 hP0 true sqBits c hGInv hpc hUnp (by omega) (by omega)
  let s6 := RAMCfg.mk (basePC + 6) (s5.data.set fcR2SaveQLen (c.data.regs regALen)) (s5.time + 1) s5.queries s5.touched
  have e6 : ramExec (spec := spec) w p maxTime s5 = ramExec w p maxTime s6 := by
    simpa [s6, hpc5, Nat.add_assoc] using exec_copy (spec := spec) (maxTime := maxTime) s5
      (hpc5 ▸ hPCopy 0 (by simp)) (hFr5 _ (by fsp_nm)) (by omega)
  have hS6_fr : ∀ rg : FG, rg ∉ ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regTmp1] : List _) →
      s6.data.regs rg = c.data.regs rg :=
    fr_c2 (W₁ := [fcR2SaveQLen]) (h := s6.data.regs) (g := s5.data.regs) (f := c.data.regs)
      (fun _ h => Function.update_of_ne (by simpa using h) _ _) hFr5 (by fg_sub) (by fg_sub)
  have hS6_AP := hS6_fr regAPtr (by fsp_nm); have hS6_AL := hS6_fr regALen (by fsp_nm)
  obtain ⟨s57, eSS, hpc57, _, hSB57, hmem57, hq57, htc57, ht57, hFr57⟩ :=
    step_streamShift (spec := spec) (maxTime := maxTime) fcR2SaveQLen (flatCtrl_ne_sys 19 (by decide))
      hw2 (by simpa [Nat.add_assoc] using hP1) (by simpa [streamAppendCode_length, Nat.add_assoc] using hP2)
      sqBits s6 rfl ((hS6_fr regZero (by fsp_nm)).trans hGInv.hZero)
      ((hS6_fr regOne (by fsp_nm)).trans hGInv.hOne) ((hS6_fr regW (by fsp_nm)).trans hGInv.hW)
      (fun a => by change s5.data.mem a < 2 ^ w; rw [hmem5]; exact hGInv.hMemFits a)
      (by change unpackWords w s5.data.mem _ _ = _; rw [hS6_AP, hS6_AL, hmem5]; exact hUnp)
      (hS6_AL.trans hLenEq) (by rw [hS6_AL]; dsimp [s6]; fsp_upd) (hS6_AL ▸ hFitLen)
      (by rw [hS6_AP, hS6_AL]; left; omega) (by rw [hS6_AL]; omega)
      (by rw [hS6_AP, hS6_AL]; unfold Fits; omega) (by rw [hS6_AL]; unfold Fits; omega)
      (by unfold Fits; omega) (by dsimp [s6]; omega)
  change s57.data.mem = writeWords (writeWords s5.data.mem _ _) _ _ at hmem57
  rw [hmem5] at hmem57; rw [hS6_AP, hS6_AL] at htc57
  let suf : FProg := [.const regOutPtr (upGQSlot w slotWords 0), .copy regOutLen regSrcB]
  have dSuf := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) suf s57
    (by simpa [suf, streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP3)
    (by omega) (by simp [suf]; dsimp [s6] at ht57; omega) ⟨by simp [straightStepOK, Fits]; omega, trivial, trivial⟩
  let s59 := straightCfgRun suf s57
  let c' : FCfg := ⟨qUpPC, s59.data, s59.time + 1, s59.queries, s59.touched⟩
  have hS59_fr : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen] : List _) → c'.data.regs rg = s57.data.regs rg :=
    fun rg h => straightCfgRun_reg_frame suf s57 rg (by simpa [suf, writtenRegs, instrWrittenRegs] using h)
  have hFrAll := fr_c3 (W := [fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regOutPtr, regOutLen,
      regStage, regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3])
    hS59_fr hFr57 hS6_fr (by fg_sub) (by fg_sub) (by fg_sub)
  have hKeepC : ∀ (k : ℕ) (hk : k < 32), c'.data.regs (flatCtrl k hk) = s6.data.regs (flatCtrl k hk) :=
    fun k hk => (hS59_fr _ (by fsp_nm)).trans (hFr57 _ (by fsp_nm))
  exact ⟨c', ((ePre.trans e6).trans eSS).trans dSuf.ramExec_eq,
    mkGInv hGInv hFrAll (by fg_nc)
      (fun a => by change s57.data.mem a < 2 ^ w; rw [hmem57]
                   exact writeWords_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) _ _ a)
      (fun a ha => by
        have h1 := htc57 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
        rcases h1 with ((ha6 | haA) | haS1) | haUp; exact hGS5.hTouched a ha6; all_goals omega),
    rfl, (hKeepC 18 (by decide)).trans (by dsimp [s6]; rw [Function.update_of_ne (by fsp_ne)]; exact hS5_SR),
    (hKeepC 17 (by decide)).trans (by dsimp [s6]; rw [Function.update_of_ne (by fsp_ne)]; exact hS5_SO),
    (hKeepC 19 (by decide)).trans (by dsimp [s6]; fsp_upd; exact hLenEq),
    by dsimp [c', s59, suf]; fg_sregs, by dsimp [c', s59, suf]; fg_sregs; exact hSB57,
    hmem57, by rw [show c'.queries = s57.queries from straightCfgRun_queries suf s57, hq57]; exact hq5,
    by dsimp [c']; rw [straightCfgRun_time suf s57 rfl]; simp [suf]; dsimp [s6] at ht57; omega, hFrAll⟩

/-- `51`-instruction Stage-2 `SessGA` answer return bridge (`qRetOff`). -/
@[expose] def flatR2SessRetCode (w slotWords basePC : ℕ) : FProg :=
  [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 1),
   .copy regALen fcR2SaveQLen, .copy regAOut fcR2SaveOut] ++
  concatPackToACode (basePC + 5) ++ [.copy regOutLen regSrcB]

@[simp] theorem flatR2SessRetCode_length (w slotWords basePC : ℕ) :
    (flatR2SessRetCode (r_A := r_A) w slotWords basePC).length = 51 := by
  simp [flatR2SessRetCode, concatPackToACode_length]

theorem flatR2SessRetCode_progAllowed {tgtOK : ℕ → Prop} (w slotWords basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 51 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatR2SessRetCode w slotWords basePC) :=
  progAllowed_append (flatRetConcatCore_progAllowed w slotWords basePC 1 _ _ fun t h1 h2 => hIn t h1 (by omega))
    (by simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap])

theorem flatR2SessRetCode_progSmallC {w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hEnd : basePC + 51 < immCapC) :
    ProgSmallC (flatR2SessRetCode (r_A := r_A) w slotWords basePC) :=
  progSmallC_append
    (flatRetConcatCore_progSmallC G_geom (by decide) _ _ (regSmall_flatCtrl _ _) (regSmall_flatCtrl _ _) (by omega))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys])

theorem flatR2SessRetCode_exec {w slotWords maxTime basePC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR2SessRetCode w slotWords basePC))
    (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hQLenSlot : wordsFor w (c.data.regs fcR2SaveQLen) ≤ slotWords)
    (hAnsGe : 4 * bankSz w ≤ c.data.regs regAPtr)
    (hAnsEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 15 * bankSz w)
    (hOutEnd : c.data.regs fcR2SaveOut +
      wordsFor w (c.data.regs fcR2SaveQLen + c.data.regs regALen) ≤ 3 * bankSz w)
    (hFitTot : Fits w (c.data.regs fcR2SaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcR2SaveQLen + c.data.regs regALen) + 11) ≤ maxTime) :
    let rawQBits := unpackWords w c.data.mem (flatSlot w slotWords 1) (c.data.regs fcR2SaveQLen)
    let ansBits := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 51 ∧
      c'.data.regs regOutLen = (rawQBits ++ ansBits).length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs fcR2SaveOut)
        (packBits w (rawQBits ++ ansBits)) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (c.data.regs fcR2SaveQLen + c.data.regs regALen) + 11) ∧
      ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, hMF50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide)
      fcR2SaveQLen fcR2SaveOut (flatCtrl_ne_sys 19 (by decide)) (flatCtrl_ne_sys 17 (by decide))
      hP01 c hGInv hpc hQLenSlot
      (Or.inr (by have := flatSlot_ge_three_bank w slotWords 1; omega))
      (Or.inr (by omega)) hAnsEnd (by omega) hFitTot (by omega)
  have dSuf := straightCfgRun_dnq (w := w) (maxTime := maxTime) [.copy regOutLen regSrcB] s50
    (by simpa [concatPackToACode_length, Nat.add_assoc] using hP2) hpc50 (by simp; omega)
    ⟨trivial, trivial⟩
  let c' := straightCfgRun [.copy regOutLen regSrcB] s50
  have hFrAll : ∀ rg : FG, rg ∉ WRet r_A → c'.data.regs rg = c.data.regs rg :=
    fr_c2 (W₁ := [regOutLen]) (fun rg h => straightCfgRun_reg_frame [.copy regOutLen regSrcB] s50
      rg (by simpa [writtenRegs, instrWrittenRegs] using h)) hFr50 (by fg_sub) (by fg_sub)
  exact ⟨c', eCore.trans dSuf.ramExec_eq, mkGInv hGInv hFrAll (by fg_nc) hMF50 htc50,
    by rw [straightCfgRun_pc _ s50 rfl, hpc50]; rfl, by dsimp [c']; fg_sregs; exact hSB50,
    hmem50, hq50, by rw [straightCfgRun_time _ s50 rfl]; simp; omega, hFrAll⟩

end R2SessGadgets

/-! ## §4. CLI `R_adapt` `G₁` Query Bridge & Return -/

section R1GameGadgets

/-- `87`-instruction CLI `R_adapt` query router & `G₁` bridge. -/
@[expose] def flatR1GameQCode (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ)
    (fuelReg : FG) : FProg :=
  [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
   .branch (.eq regTmp1 regZero) primCallPC] ++
  [.branch (.eq fuelReg regZero) fuelZeroPC, .bin .sub fuelReg fuelReg regOne,
   .copy fcR1SaveOut regAOut, .copy fcR1SaveRet regRetIdx, .copy fcR1SaveQLen regALen] ++
  ([.const regOutPtr (flatSlot w slotWords 2), .const regSrcB 0] ++
    streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 10)) ++
  ([.const regOutPtr (flatSlot w slotWords 2), .copy regOutLen fcR1SaveQLen,
    .const regStage (flatSlot w slotWords 4)] ++ wordShiftRight1PackCode (basePC + 35)) ++
  [.copy regALen regSrcB] ++
  ([.const regBank (2 * bankSz w)] ++ ramLoadAtBankCode regStage regALen (basePC + 61) ++
    [.const fcR2SavePh r2PhVal])

@[simp] theorem flatR1GameQCode_length (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ)
    (fuelReg : FG) :
    (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg).length = 87 := by
  simp [flatR1GameQCode, streamAppendCode_length, wordShiftRight1PackCode_length,
    ramLoadAtBankCode_length]

theorem flatR1GameQCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ) (fuelReg : FG)
    (hFuel : isProtectedCapReg fuelReg = false) (hPrim : tgtOK primCallPC)
    (hFZ : tgtOK fuelZeroPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 87 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg) := by
  unfold flatR1GameQCode; repeat' (with_reducible apply progAllowed_append)
  all_goals first
    | exact flatSA_progAllowed (basePC + 10) fun t h1 h2 => hIn t (by omega) (by omega)
    | exact wordShiftRight1PackCode_progAllowed (basePC + 35)
        (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
    | exact ramLoadAtBankCode_progAllowed regStage regALen (basePC + 61)
        rfl rfl rfl rfl rfl rfl (fun t h1 h2 => hIn t (by omega) (by omega))
    | fg_pa_step

theorem flatR1GameQCode_progSmallC {w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ}
    (G_geom : BankGeom w slotWords) (fuelReg : FG) (hFuelSm : RegSmall fuelReg = true)
    (hPhVal : r2PhVal < immCapC) (hPrim : primCallPC < immCapC) (hFZ : fuelZeroPC < immCapC)
    (hEnd : basePC + 87 < immCapC) :
    ProgSmallC (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hS2 := flatSlot_lt_immCapC G_geom (s := 2) (by decide)
  have hS4 := flatSlot_lt_immCapC G_geom (s := 4) (by decide)
  have hB2 : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
  unfold flatR1GameQCode; repeat' (with_reducible apply progSmallC_append)
  all_goals first
    | exact flatSA_progSmallC (by omega)
    | exact wordShiftRight1PackCode_progSmallC (by omega)
    | exact ramLoadAtBankCode_progSmallC regStage regALen (basePC + 61) (regSmall_sys _) (regSmall_sys _) (by omega)
    | fg_psc_step

private theorem flatR1GameQ_progAt_tag {w slotWords r2PhVal basePC primCallPC fuelZeroPC : ℕ}
    {p : FProg} {fuelReg : FG}
    (hProg : ProgAt p basePC
      (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg)) :
    ProgAt p basePC [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
      .branch (.eq regTmp1 regZero) primCallPC] ∧
    p[basePC + 3]? = some (.branch (.eq fuelReg regZero) fuelZeroPC) := by
  obtain ⟨hP04, _⟩ := ProgAt.split_append hProg; obtain ⟨hP03, _⟩ := ProgAt.split_append hP04
  obtain ⟨hP02, _⟩ := ProgAt.split_append hP03; obtain ⟨hP01, _⟩ := ProgAt.split_append hP02
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01; exact ⟨hP0, hP1 0 (by simp)⟩

theorem flatR1GameQCode_exec_mprim {w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC : ℕ}
    {p : FProg} {fuelReg : FG} (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC
      (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (tl : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : FCfg, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = primCallPC ∧ c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧ c'.time = c.time + 3 ∧
      ∀ rg : FG, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  simpa using step_tagBit0 (spec := spec) (maxTime := maxTime) (by have := G_geom.hw_lo; omega)
    (flatR1GameQ_progAt_tag hProg).1 false tl c hGInv hpc hUnp hAPtrLt hTime

theorem flatR1GameQCode_exec_fuelZero {w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC : ℕ}
    {p : FProg} {fuelReg : FG} (G_geom : BankGeom w slotWords) (hFuelNeT1 : fuelReg ≠ regTmp1)
    (hProg : ProgAt p basePC
      (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (g1Bits : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: g1Bits)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hF0 : c.data.regs fuelReg = 0)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c' : FCfg, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = fuelZeroPC ∧ c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧ c'.time = c.time + 4 ∧
      ∀ rg : FG, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have ⟨hPTag, hpBr⟩ := flatR1GameQ_progAt_tag hProg
  obtain ⟨s3, eTag, hGS3, hpc3, hmem3, hq3, ht3, hFr3⟩ :=
    step_tagBit0 (spec := spec) (maxTime := maxTime) (by have := G_geom.hw_lo; omega) hPTag
      true g1Bits c hGInv hpc hUnp hAPtrLt (by omega)
  let c' : FCfg := ⟨fuelZeroPC, s3.data, s3.time + 1, s3.queries, s3.touched⟩
  have eBr : ramExec (spec := spec) w p maxTime s3 = ramExec w p maxTime c' := by
    simpa [c', hpc3] using exec_branch_eq_true (spec := spec) (maxTime := maxTime) s3
      (by rw [hpc3]; exact hpBr) (by rw [hFr3 fuelReg hFuelNeT1, hF0, hGS3.hZero]) (by omega)
  exact ⟨c', eTag.trans eBr, { hGS3 with }, rfl, hmem3, hq3, by dsimp [c']; omega, hFr3⟩

theorem flatR1GameQCode_exec_pos_at
    {w slotWords r2PhVal maxTime basePC primCallPC fuelZeroPC fuel : ℕ}
    {p : FProg} {fuelReg : FG} (G_geom : BankGeom w slotWords)
    (hFuelNeSys : ∀ k hk, fuelReg ≠ sysReg k hk)
    (hFuelNeCtrl : fuelReg ≠ fcR1SaveOut ∧ fuelReg ≠ fcR1SaveRet ∧
      fuelReg ≠ fcR1SaveQLen ∧ fuelReg ≠ fcR2SavePh)
    (hProg : ProgAt p basePC
      (flatR1GameQCode w slotWords r2PhVal basePC primCallPC fuelZeroPC fuelReg))
    (g1Bits : List Bool) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hFuel : c.data.regs fuelReg = fuel + 1) (hFitFuel : Fits w fuel) (hFitPh : Fits w r2PhVal)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: g1Bits)
    (hSrcDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ flatSlot w slotWords 2 ∨
      flatSlot w slotWords 2 + wordsFor w (c.data.regs regALen) ≤ c.data.regs regAPtr)
    (hSrcEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hLenSlot : wordsFor w (c.data.regs regALen) ≤ slotWords)
    (hLenBank : 1 + wordsFor w g1Bits.length ≤ bankSz w) (hFitLen : Fits w (c.data.regs regALen))
    (hTime : c.time + (42 * g1Bits.length + 11 * (g1Bits.length / w) + 58) ≤ maxTime) :
    ∃ c' : FCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 87 ∧ c'.data.regs fuelReg = fuel ∧
      c'.data.regs fcR1SaveOut = c.data.regs regAOut ∧
      c'.data.regs fcR1SaveRet = c.data.regs regRetIdx ∧
      c'.data.regs fcR1SaveQLen = g1Bits.length + 1 ∧ c'.data.regs fcR2SavePh = r2PhVal ∧
      c'.data.mem = writeWords
        (writeWords (writeWords c.data.mem (flatSlot w slotWords 2) (packBits w (true :: g1Bits)))
          (flatSlot w slotWords 4) (packBits w g1Bits))
        (2 * bankSz w) (g1Bits.length :: packBits w g1Bits) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * g1Bits.length + 11 * (g1Bits.length / w) + 58) ∧
      ∀ rg : FG, rg ∉ ([fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
        regOutPtr, regOutLen, regStage, regALen, regBank,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := by have := Nat.two_pow_pos w; omega
  obtain ⟨hLenEq, hAPtrLt4⟩ := fg_unp_len_aptr G_geom hUnp hSrcEnd
  have hS2Ge := flatSlot_ge_three_bank w slotWords 2
  have hS2End : flatSlot w slotWords 2 + wordsFor w (c.data.regs regALen) ≤ flatSlot w slotWords 4 := by
    unfold flatSlot; omega
  have hS4Ge := flatSlot_ge_three_bank w slotWords 4
  have hWLe := wordsFor_mono w (show g1Bits.length ≤ c.data.regs regALen by omega)
  have hS4End : flatSlot w slotWords 4 + wordsFor w g1Bits.length ≤ 4 * bankSz w := by
    have := flatSlot_end_le_four_bank G_geom (s := 4) (by decide); omega
  have hFitG1 : Fits w g1Bits.length := by unfold Fits at hFitLen ⊢; omega
  obtain ⟨hP04, hP4⟩ := ProgAt.split_append hProg; obtain ⟨hP03, hP3⟩ := ProgAt.split_append hP04
  obtain ⟨hP02, hP2⟩ := ProgAt.split_append hP03; obtain ⟨hP01, hP1⟩ := ProgAt.split_append hP02
  obtain ⟨hPTag, hPSave⟩ := ProgAt.split_append hP01
  obtain ⟨s3, eTag, hGS3, hpc3, hmem3, hq3, ht3, hFr3⟩ :=
    step_tagBit0 (spec := spec) (maxTime := maxTime) hw0 hPTag true g1Bits c hGInv hpc hUnp (by omega) (by omega)
  simp only [↓reduceIte] at hpc3
  obtain ⟨s8, eSave, hS8_pc, hS8_m, hS8_q, hS8_tc, hS8_t, hS8_F, hS8_SO0, hS8_SR0, hS8_SQ0, hS8_fr0⟩ :=
    step_saveFuel3 (spec := spec) (maxTime := maxTime) fuelReg fcR1SaveOut fcR1SaveRet fcR1SaveQLen
      hFuelNeSys ⟨hFuelNeCtrl.1, hFuelNeCtrl.2.1, hFuelNeCtrl.2.2.1⟩
      (fg_ctrl3_ne_sys (by decide) (by decide) (by decide)) ⟨by fsp_ne, by fsp_ne, by fsp_ne⟩
      hPSave s3 hpc3 hGS3.hZero hGS3.hOne ((hFr3 fuelReg (hFuelNeSys 16 (by decide))).trans hFuel)
      hFitFuel (by omega)
  have hS8_SO := hS8_SO0.trans (hFr3 regAOut (by fsp_ne))
  have hS8_SR := hS8_SR0.trans (hFr3 regRetIdx (by fsp_ne))
  have hS8_SQ := hS8_SQ0.trans (hFr3 regALen (by fsp_ne))
  have hS8_fr := fr_c2 (W := [fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, regTmp1])
    hS8_fr0 (W₂ := [regTmp1]) (fun _ h => hFr3 _ (by simpa using h)) (by fg_sub) (by fg_sub)
  have hS8_sys : ∀ k hk, k ≠ 16 → s8.data.regs (sysReg k hk) = c.data.regs (sysReg k hk) := fun k hk h16 =>
    hS8_fr _ (by simp [fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, (hFuelNeSys k hk).symm, sys_eq_flatCtrl_false, sysReg_ne h16])
  have hS8_AP : s8.data.regs regAPtr = c.data.regs regAPtr := hS8_sys 10 (by decide) (by decide)
  have hS8_AL : s8.data.regs regALen = c.data.regs regALen := hS8_sys 11 (by decide) (by decide)
  obtain ⟨s59, eSS, hpc59, hSt59, hSB59, hmem59, hq59, htc59, ht59, hFr59⟩ :=
    step_streamShift (spec := spec) (maxTime := maxTime) fcR1SaveQLen (flatCtrl_ne_sys 15 (by decide))
      hw2 (by simpa [Nat.add_assoc] using hP1) (by simpa [streamAppendCode_length, Nat.add_assoc] using hP2)
      g1Bits s8 hS8_pc ((hS8_sys 0 (by decide) (by decide)).trans hGInv.hZero)
      ((hS8_sys 1 (by decide) (by decide)).trans hGInv.hOne) ((hS8_sys 2 (by decide) (by decide)).trans hGInv.hW)
      (fun a => by rw [hS8_m, hmem3]; exact hGInv.hMemFits a)
      (by rw [hS8_AP, hS8_AL, hS8_m, hmem3]; exact hUnp) (hS8_AL.trans hLenEq) (hS8_SQ.trans hS8_AL.symm)
      (hS8_AL ▸ hFitLen) (by rw [hS8_AP, hS8_AL]; exact hSrcDisj) (by rw [hS8_AL]; omega)
      (by rw [hS8_AP, hS8_AL]; unfold Fits; omega) (by rw [hS8_AL]; unfold Fits; omega)
      (by unfold Fits; omega) (by rw [hS8_t, ht3]; omega)
  rw [hS8_m, hmem3] at hmem59; rw [hS8_AP, hS8_AL, hS8_tc] at htc59
  let s60 := RAMCfg.mk (basePC + 60) (s59.data.set regALen g1Bits.length) (s59.time + 1) s59.queries s59.touched
  have e59 : ramExec (spec := spec) w p maxTime s59 = ramExec w p maxTime s60 := by
    simpa [s60, hpc59, Nat.add_assoc] using exec_copy (spec := spec) (maxTime := maxTime) s59
      (by rw [hpc59]; simpa [streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP3 0 (by simp))
      hSB59 (by rw [hS8_t, ht3] at ht59; omega)
  have hS60_St : s60.data.regs regStage = flatSlot w slotWords 4 := by dsimp [s60]; fsp_upd; exact hSt59
  have hS60_AL : s60.data.regs regALen = g1Bits.length := by dsimp [s60]; fsp_upd
  obtain ⟨c', eLd, hpc', hPh', hmem', hq', htc', ht', hFr'⟩ :=
    step_loadBankSetPh (spec := spec) (maxTime := maxTime) regStage regALen fcR2SavePh
      (by fsp_ne) (by fsp_ne) (by fg_ld_ne) hw0
      (by simpa [streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hP4) s60 rfl
      (by dsimp [s60]; fsp_upd; exact (hFr59 regZero (by fsp_nm)).trans ((hS8_sys 0 (by decide) (by decide)).trans hGInv.hZero))
      (by dsimp [s60]; fsp_upd; exact (hFr59 regOne (by fsp_nm)).trans ((hS8_sys 1 (by decide) (by decide)).trans hGInv.hOne))
      (by dsimp [s60]; fsp_upd; exact (hFr59 regW (by fsp_nm)).trans ((hS8_sys 2 (by decide) (by decide)).trans hGInv.hW))
      (by unfold Fits; omega) hFitPh (by rw [hS60_St, hS60_AL]; right; omega)
      (hS60_AL ▸ hFitG1) (by rw [hS60_St, hS60_AL]; unfold Fits; omega)
      (by rw [hS60_AL]; unfold Fits; omega) (by rw [hS60_AL]; dsimp [s60]; rw [hS8_t, ht3] at ht59; omega)
  rw [hS60_St, hS60_AL] at hmem' htc'; rw [hS60_AL] at ht'
  have hmem'' : c'.data.mem = writeWords
      (writeWords (writeWords c.data.mem (flatSlot w slotWords 2) (packBits w (true :: g1Bits)))
        (flatSlot w slotWords 4) (packBits w g1Bits)) (2 * bankSz w) (g1Bits.length :: packBits w g1Bits) := by
    rw [hmem']; change writeWords s59.data.mem _ (_ :: packBits w (unpackWords w s59.data.mem _ _)) = _
    rw [hmem59, unpackWords_writeWords_packBits hw0]
  have hFr60 : ∀ rg : FG, rg ∉ regALen :: WShift r_A → s60.data.regs rg = s8.data.regs rg :=
    fr_c2 (W₁ := [regALen]) (h := s60.data.regs) (g := s59.data.regs) (f := s8.data.regs)
      (fun _ h => Function.update_of_ne (by simpa using h) _ _) hFr59 (by fg_sub) (by fg_sub)
  have hFrAll := fr_c3 (W := [fuelReg, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
      regOutPtr, regOutLen, regStage, regALen, regBank, regSrcB, regPaused, regCur,
      regTmp1, regTmp2, regTmp3]) hFr' hFr60 hS8_fr (by fg_sub) (by fg_sub) (by fg_sub)
  have hKeep : ∀ rg : FG, (∀ k hk, rg ≠ sysReg k hk) → rg ≠ fcR2SavePh → c'.data.regs rg = s8.data.regs rg :=
    fun rg hne hnePh => (hFr' rg (by simp [WLd, hne, hnePh])).trans (hFr60 rg (by simp [WShift, hne]))
  exact ⟨c', (((eTag.trans eSave).trans eSS).trans e59).trans eLd,
    mkGInv hGInv hFrAll (by fg_nc)
      (fun a => by
        rw [hmem'']
        exact writeWords_cons_packBits_lt
          (writeWords_packBits_lt (writeWords_packBits_lt hGInv.hMemFits _ _) _ _) hFitG1 a)
      (fun a ha => by
        have h1 := htc' ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
        rcases h1 with ((rfl | ha59) | haS4) | haB2
        · omega
        · have h2 := htc59 ha59; simp only [Finset.mem_union, Finset.mem_Ico] at h2
          rcases h2 with ((ha8 | haA) | haS2) | haD4; exact hGS3.hTouched a ha8; all_goals omega
        all_goals omega),
    by omega, (hKeep fuelReg hFuelNeSys hFuelNeCtrl.2.2.2).trans hS8_F,
    (hKeep _ (flatCtrl_ne_sys 13 (by decide)) (by fsp_ne)).trans hS8_SO,
    (hKeep _ (flatCtrl_ne_sys 14 (by decide)) (by fsp_ne)).trans hS8_SR,
    (hKeep _ (flatCtrl_ne_sys 15 (by decide)) (by fsp_ne)).trans (hS8_SQ.trans hLenEq),
    hPh', hmem'', by rw [hq', show s60.queries = s59.queries from rfl, hq59, hS8_q, hq3],
    by dsimp [s60] at ht'; rw [hS8_t, ht3] at ht59; omega, hFrAll⟩

/-- `59`-instruction CLI `R_adapt` `G₁` answer return bridge. -/
@[expose] def flatR1GameRetCode
    (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ) : FProg :=
  [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (flatSlot w slotWords 2),
   .copy regALen fcR1SaveQLen, .copy regAOut fcR1SaveOut] ++
  concatPackToACode (basePC + 5) ++ [.copy regOutLen regSrcB, .copy regRetIdx fcR1SaveRet] ++
  idxTableCode fcR1SavePh regTmp1 0 [r1InitDisp, r1HandleDisp, r1FinDisp] faultPC

@[simp] theorem flatR1GameRetCode_length
    (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ) :
    (flatR1GameRetCode (r_A := r_A) w slotWords basePC
      r1InitDisp r1HandleDisp r1FinDisp faultPC).length = 59 := by
  simp [flatR1GameRetCode, concatPackToACode_length, idxTableCode_length]

theorem flatR1GameRetCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ)
    (hD0 : tgtOK r1InitDisp) (hD1 : tgtOK r1HandleDisp) (hD2 : tgtOK r1FinDisp)
    (hFlt : tgtOK faultPC) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 59 → tgtOK t) :
    ProgAllowed (fun rg : FG => !isProtectedCapReg rg) tgtOK
      (flatR1GameRetCode w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC) :=
  progAllowed_append
    (progAllowed_append
      (flatRetConcatCore_progAllowed w slotWords basePC 2 _ _ fun t h1 h2 => hIn t h1 (by omega))
      (by simp [ProgAllowed, InstrAllowed, isProt_sys_nonCap]))
    (idxTableCode_progAllowed fcR1SavePh regTmp1 rfl hFlt 0 [r1InitDisp, r1HandleDisp, r1FinDisp]
      fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> assumption)

theorem flatR1GameRetCode_progSmallC
    {w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ}
    (G_geom : BankGeom w slotWords) (hD0 : r1InitDisp < immCapC)
    (hD1 : r1HandleDisp < immCapC) (hD2 : r1FinDisp < immCapC)
    (hFlt : faultPC < immCapC) (hEnd : basePC + 59 < immCapC) :
    ProgSmallC (flatR1GameRetCode (r_A := r_A) w slotWords basePC
      r1InitDisp r1HandleDisp r1FinDisp faultPC) :=
  progSmallC_append
    (progSmallC_append
      (flatRetConcatCore_progSmallC G_geom (by decide) _ _ (regSmall_flatCtrl _ _) (regSmall_flatCtrl _ _) (by omega))
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR1SaveRet]))
    (idxTableCode_progSmallC fcR1SavePh regTmp1 (regSmall_flatCtrl _ _) (regSmall_sys _) 0
      [r1InitDisp, r1HandleDisp, r1FinDisp] faultPC (by simp; unfold immCapC; decide) hFlt
      fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> assumption)

theorem flatR1GameRetCode_exec_at
    {w slotWords maxTime basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC
      (flatR1GameRetCode w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC))
    (ph : Fin 3) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hPh : c.data.regs fcR1SavePh = ph.val)
    (hQLenSlot : wordsFor w (c.data.regs fcR1SaveQLen) ≤ slotWords)
    (hDisjSlot : flatSlot w slotWords 2 + wordsFor w (c.data.regs fcR1SaveQLen) ≤
      c.data.regs fcR1SaveOut ∨
      c.data.regs fcR1SaveOut + wordsFor w (c.data.regs fcR1SaveQLen + c.data.regs regALen) ≤
        flatSlot w slotWords 2)
    (hDisjResp : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ c.data.regs fcR1SaveOut ∨
      c.data.regs fcR1SaveOut + wordsFor w (c.data.regs fcR1SaveQLen + c.data.regs regALen) ≤
        c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hOutEnd : c.data.regs fcR1SaveOut +
      wordsFor w (c.data.regs fcR1SaveQLen + c.data.regs regALen) ≤ 4 * bankSz w)
    (hFitTot : Fits w (c.data.regs fcR1SaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcR1SaveQLen + c.data.regs regALen) + 18) ≤ maxTime) :
    R1RetPost(w, slotWords, maxTime, r1InitDisp, r1HandleDisp, r1FinDisp, p, ph, c) := by
  obtain ⟨hP02, hP3⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
  obtain ⟨s50, eCore, hpc50, hSB50, hmem50, hq50, hMF50, htc50, ht50, hFr50⟩ :=
    flatRetConcatCore_exec (spec := spec) (maxTime := maxTime) G_geom (by decide)
      fcR1SaveQLen fcR1SaveOut (flatCtrl_ne_sys 15 (by decide)) (flatCtrl_ne_sys 13 (by decide))
      hP01 c hGInv hpc hQLenSlot hDisjSlot hDisjResp (by omega) (by omega) hFitTot (by omega)
  let mid : FProg := [.copy regOutLen regSrcB, .copy regRetIdx fcR1SaveRet]
  have dMid := straightCfgRun_dnq (w := w) (maxTime := maxTime) mid s50
    (by simpa [concatPackToACode_length, Nat.add_assoc] using hP2) hpc50 (by simp [mid]; omega)
    ⟨trivial, trivial, trivial⟩
  let s52 := straightCfgRun mid s50
  have hS52_fr : ∀ rg : FG, rg ∉ ([regOutLen, regRetIdx] : List _) →
      s52.data.regs rg = s50.data.regs rg := fun rg h =>
    straightCfgRun_reg_frame mid s50 rg (by simpa [mid, writtenRegs, instrWrittenRegs] using h)
  obtain ⟨c', eIdx, hpc', hFrIdx, hmemIdx, hqIdx, htcIdx, htIdx⟩ :=
    idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      (show fcR1SavePh ≠ regTmp1 from flatCtrl_ne_sys 16 (by decide) 16 (by decide)) 0 ph.val
      (basePC + 52) faultPC [r1InitDisp, r1HandleDisp, r1FinDisp] (by simp [ph.isLt])
      (by simpa [concatPackToACode_length, Nat.add_assoc] using hP3) s52
      (by rw [straightCfgRun_pc mid s50 rfl, hpc50]; rfl)
      ((hS52_fr fcR1SavePh (by fsp_nm)).trans
        ((hFr50 fcR1SavePh (by fsp_nm)).trans (by rw [Nat.zero_add]; exact hPh)))
      (by have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
          unfold Fits; omega)
      (by rw [straightCfgRun_time mid s50 rfl]; simp [mid]; have := ph.isLt; omega)
  have hFrAll : ∀ rg : FG, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
      c'.data.regs rg = c.data.regs rg :=
    fr_c3 (W₁ := [regTmp1]) (fun _ h => hFrIdx _ (by simpa using h)) hS52_fr hFr50
      (by fg_sub) (by fg_sub) (by fg_sub)
  exact ⟨c', (eCore.trans dMid.ramExec_eq).trans eIdx,
    mkGInv hGInv hFrAll (by fg_nc) (fun a => by rw [hmemIdx]; exact hMF50 a)
      (fun a ha => by rw [htcIdx] at ha; exact htc50 a ha),
    hpc', by rw [hFrIdx regOutLen (by fsp_ne)]; dsimp [s52, mid]; fg_sregs; exact hSB50,
    by rw [hFrIdx regRetIdx (by fsp_ne)]; dsimp [s52, mid]; fg_sregs
       exact hFr50 fcR1SaveRet (by fsp_nm),
    by rw [hmemIdx]; exact hmem50, by rw [hqIdx]; exact hq50,
    by rw [htIdx, straightCfgRun_time mid s50 rfl]; simp [mid]; have := ph.isLt; omega, hFrAll⟩

theorem flatR1GameRetCode_exec
    {w slotWords maxTime basePC r1InitDisp r1HandleDisp r1FinDisp faultPC : ℕ} {p : FProg}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC
      (flatR1GameRetCode w slotWords basePC r1InitDisp r1HandleDisp r1FinDisp faultPC))
    (ph : Fin 3) (c : FCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hPh : c.data.regs fcR1SavePh = ph.val)
    (hQLenSlot : wordsFor w (c.data.regs fcR1SaveQLen) ≤ slotWords)
    (hRespGe : 2 * bankSz w ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hOutEnd : c.data.regs fcR1SaveOut +
      wordsFor w (c.data.regs fcR1SaveQLen + c.data.regs regALen) ≤ 2 * bankSz w)
    (hFitTot : Fits w (c.data.regs fcR1SaveQLen + c.data.regs regALen))
    (hTime : c.time + (21 * (c.data.regs fcR1SaveQLen + c.data.regs regALen) + 18) ≤ maxTime) :
    R1RetPost(w, slotWords, maxTime, r1InitDisp, r1HandleDisp, r1FinDisp, p, ph, c) :=
  flatR1GameRetCode_exec_at G_geom hProg ph c hGInv hpc hPh hQLenSlot
    (Or.inr (by have := flatSlot_ge_three_bank w slotWords 2; omega))
    (Or.inr (by omega)) hRespEnd (by omega) hFitTot hTime

end R1GameGadgets

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
