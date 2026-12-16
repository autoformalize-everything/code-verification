/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight, relocTransducer1BitsTight, relocTransducer2BitsTight, fAShift, step2MkCodeG_instrBits_tight, advSubWhere_withTightBits appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybS0CapBudget, hybAmbEnv_adv, hybCoinTopEnv, hybImpl, hybPrimQueryGlue appear in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-! # Flat Bank-`0..3` Session Prologue Core Infrastructure (`FlatSessionPrologueCore`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore
open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum bitsToNat
  natFieldBits packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits
  ramQueryPreOK ramRunHaltsAt ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt
  supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (encode_prefixCtx_eq_take_768)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  binTreeAux_length_le liftPred natFieldBits_le_of_lt_pow ramExec ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec
  RAMDataFits ShortAnsNonemptyAt StreamAppendRegs capReg capReg_ne_fA capReg_ne_sys clsPredOne
  clsPredTwoSum copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem exec_jump fA
  fA_injective fR isProtectedCapReg linkRegs modeNumClasses not_isProtectedCapReg_fA
  not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_getElem packBits_length
  packBits_nil queryDispatchLen ramInstrBits_ge_six regALen regAOut regAPtr regBank regCur
  regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW
  regZero streamAppendCode streamAppendCode_exec supportAnsAt_subset_support sysReg sysReg_ne
  sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length
  wordsFor_le_self wordsFor_mono wordsFor_succ wordsFor_zero writeWords_cons writeWords_in
  writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispFuel
  advHaltSitesAux advQuerySitesAux le_two_pow_advDispFuel mapCond pc_lt_length_of_ramRunHaltsAt
  progAllowed_append progAllowed_cons progAllowed_nil streamAppendCode_progAllowed
  unpackWords_writeWords_packBits zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (hubStripFalsePairCode
  packBits_singleton_bool regHubCaller regHubWrap shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  wordShiftLeft1Code wordShiftLeft1Code_exec wordShiftLeft1Code_length
  wordShiftLeft1Code_progAllowed wordShiftRight1PackCode wordShiftRight1PackCode_exec
  wordShiftRight1PackCode_length wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_of_pre_post hubPostTargets isHubSavedReg_fA isHubSavedReg_otherCap
  isHubSavedReg_regOne isHubSavedReg_regW isHubSavedReg_regZero regSmall_sys
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  IsSavedAbove ProgSmallC bankSz copyWordsCode_progSmallC ctxSlotAddr foldSub hrChain
  hubBuf1Addr hubBuf2Addr immCapC isSavedAbove_ne_fA progSmallC_append rChain regSmall_fR_chain
  slotBase streamAppendCode_progSmallC wordShiftLeft1Code_progSmallC
  wordShiftRight1PackCode_progSmallC zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv CoupPureQB PassAInMode
  StageInMode foldSub_bind foldSub_pure isQueryBoundP_inr_step)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callInstrLen2 callOff2 callOff2_le_sum
  callOff2_succ relocCallDispPC2 sum_callInstrLen2_le)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere PhaseQSpec Step2Spec
  passAInCodeLen stageInCodeLen step2AdvSubShared)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (topSlot28)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0
  decode_hybAdv_zero_word_false decode_hybCoin_zero_word encode_hybAdv_sigma_inl_inl
  encode_hybCoin_sigma_inl hybAmbEnv_adv hybCoinTopEnv hybPrimQueryGlue hybS0CapBudget
  packBits_replicate_false_append shortAnsAt_hybAdv_inl_inl_iff shortAnsAt_hybCoin_inl_iff
  unpackWords_zero_word_cons wordsFor_add_w)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (advHaltSitesAux_len_shift
  advQuerySitesAux_len_shift advSubWhere_withTightBits binTreeAux_instrSum_le_param fAShift
  fAShift_injective natFieldBits_of_regSmall relocPhaseBitsTight relocTransducer1BitsTight
  relocTransducer2BitsTight step2MkCodeG_instrBits_tight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery
  dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_jump isDetRAMInstr
  reg_update_apply relocDetCode relocDetCode_length_le relocDetStep_dnq straightCfgRun
  straightCfgRun_dnq straightCfgRun_dnq_jump straightCfgRun_reg_frame straightCfgStep
  straightRunOK straightStepOK sysReg_val)

/-! ## §1. Unified Low-`fA` Register Map & Bank-`3` Scratch Slots -/

section FlatLayout
/-- Number of low `fA` registers reserved for Bank-`0..3` flat prologues:
`0..255` (`R_adapt`), `256..511` (`R_pref`), `512..543` (`32` control regs). -/
abbrev flatRShift : ℕ := 544
theorem flatRShift_off_lt : 22 + rChain + flatRShift < 2 ^ 12 := by decide
variable {r₁ r₂ r_A : ℕ}
local notation "FReg" => Fin (linkRegs rChain (flatRShift + r_A))
/-- Register embedding for `R_adapt` (`r₁ ≤ 256`) into `fA 0..255`. -/
@[expose] def embFlatR1 (hr₁ : r₁ ≤ 256) (i : Fin r₁) : FReg :=
  fA ⟨i.val, by unfold flatRShift; omega⟩
/-- Register embedding for `R_pref` (`r₂ ≤ 256`) into `fA 256..511`. -/
@[expose] def embFlatR2 (hr₂ : r₂ ≤ 256) (i : Fin r₂) : FReg :=
  fA ⟨256 + i.val, by unfold flatRShift; omega⟩
/-- Bank-`0..3` control register `k < 32` at `fA (512 + k)`. -/
@[expose] def flatCtrl (k : ℕ) (hk : k < 32) : FReg :=
  fA ⟨512 + k, by unfold flatRShift; omega⟩
/-- Shifted register embedding for adversary `p_A : RAMProgram r_A` into `fA (544 + k)`. -/
@[expose] def fAAdv (k : Fin r_A) : FReg := fAShift (r_R := rChain) (shift := flatRShift) k
/-- Named Bank-`0..3` control registers (`fA 512..532`). -/
@[expose] def fcHybSaveOut  : FReg := flatCtrl 0 (by decide)
@[expose] def fcHybOwner    : FReg := flatCtrl 1 (by decide)
@[expose] def fcPaused      : FReg := flatCtrl 2 (by decide)
@[expose] def fcBit2        : FReg := flatCtrl 3 (by decide)
@[expose] def fcBit1        : FReg := flatCtrl 4 (by decide)
@[expose] def fcBank1       : FReg := flatCtrl 5 (by decide)
@[expose] def fcBank2       : FReg := flatCtrl 6 (by decide)
@[expose] def fcFuel1A      : FReg := flatCtrl 7 (by decide)
@[expose] def fcFuel1P      : FReg := flatCtrl 8 (by decide)
@[expose] def fcFuel2P      : FReg := flatCtrl 9 (by decide)
@[expose] def fcAdvSaveOut  : FReg := flatCtrl 10 (by decide)
@[expose] def fcAdvSaveRet  : FReg := flatCtrl 11 (by decide)
@[expose] def fcAdvSaveQLen : FReg := flatCtrl 12 (by decide)
@[expose] def fcR1SaveOut   : FReg := flatCtrl 13 (by decide)
@[expose] def fcR1SaveRet   : FReg := flatCtrl 14 (by decide)
@[expose] def fcR1SaveQLen  : FReg := flatCtrl 15 (by decide)
@[expose] def fcR1SavePh    : FReg := flatCtrl 16 (by decide)
@[expose] def fcR2SaveOut   : FReg := flatCtrl 17 (by decide)
@[expose] def fcR2SaveRet   : FReg := flatCtrl 18 (by decide)
@[expose] def fcR2SaveQLen  : FReg := flatCtrl 19 (by decide)
@[expose] def fcR2SavePh    : FReg := flatCtrl 20 (by decide)
private theorem fA_low_inj {a b : Fin (flatRShift + r_A)} (h : fA (r_R := rChain) a = fA b) :
    a.val = b.val := Fin.ext_iff.1 (fA_injective h)
private theorem regSmall_fA_low (k : Fin (flatRShift + r_A)) (hk : k.val < flatRShift) :
    RegSmall (fA (r_R := rChain) k) = true := by
  unfold flatRShift at hk
  unfold RegSmall fA rChain flatRShift
  dsimp only
  rw [decide_eq_true_eq]
  omega
theorem regSmall_embFlatR1 (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    RegSmall (embFlatR1 (r_A := r_A) hr₁ i) = true :=
  regSmall_fA_low _ (by dsimp; have := i.isLt; unfold flatRShift; omega)
theorem regSmall_embFlatR2 (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    RegSmall (embFlatR2 (r_A := r_A) hr₂ i) = true :=
  regSmall_fA_low _ (by dsimp; have := i.isLt; unfold flatRShift; omega)
theorem regSmall_flatCtrl (k : ℕ) (hk : k < 32) :
    RegSmall (flatCtrl (r_A := r_A) k hk) = true :=
  regSmall_fA_low _ (by dsimp; unfold flatRShift; omega)
theorem embFlatR1_injective (hr₁ : r₁ ≤ 256) : Function.Injective (embFlatR1 (r_A := r_A) hr₁) :=
  fun _ _ h => Fin.ext (by have := fA_low_inj h; dsimp at this; omega)
theorem embFlatR2_injective (hr₂ : r₂ ≤ 256) : Function.Injective (embFlatR2 (r_A := r_A) hr₂) :=
  fun _ _ h => Fin.ext (by have := fA_low_inj h; dsimp at this; omega)
theorem fAAdv_injective : Function.Injective (fAAdv (r_A := r_A)) := fAShift_injective
theorem embFlatR1_ne_sys (hr₁ : r₁ ≤ 256) (i : Fin r₁) (k : ℕ) (hk : k < 22) :
    embFlatR1 (r_A := r_A) hr₁ i ≠ sysReg k hk := (sysReg_ne_fA k hk _).symm
theorem embFlatR2_ne_sys (hr₂ : r₂ ≤ 256) (i : Fin r₂) (k : ℕ) (hk : k < 22) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ sysReg k hk := (sysReg_ne_fA k hk _).symm
theorem flatCtrl_ne_sys (c : ℕ) (hc : c < 32) (k : ℕ) (hk : k < 22) :
    flatCtrl (r_A := r_A) c hc ≠ sysReg k hk := (sysReg_ne_fA k hk _).symm
theorem embFlatR1_ne_embFlatR2 (hr₁ : r₁ ≤ 256) (hr₂ : r₂ ≤ 256) (i₁ : Fin r₁) (i₂ : Fin r₂) :
    embFlatR1 (r_A := r_A) hr₁ i₁ ≠ embFlatR2 hr₂ i₂ :=
  fun h => by have := fA_low_inj h; dsimp at this; omega
theorem embFlatR1_ne_flatCtrl (hr₁ : r₁ ≤ 256) (i : Fin r₁) (c : ℕ) (hc : c < 32) :
    embFlatR1 (r_A := r_A) hr₁ i ≠ flatCtrl c hc :=
  fun h => by have := fA_low_inj h; dsimp at this; omega
theorem embFlatR2_ne_flatCtrl (hr₂ : r₂ ≤ 256) (i : Fin r₂) (c : ℕ) (hc : c < 32) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ flatCtrl c hc :=
  fun h => by have := fA_low_inj h; dsimp at this; omega
theorem embFlatR1_ne_fAAdv (hr₁ : r₁ ≤ 256) (i : Fin r₁) (k : Fin r_A) :
    embFlatR1 (r_A := r_A) hr₁ i ≠ fAAdv k :=
  fun h => by have := fA_low_inj h; dsimp [flatRShift] at this; omega
theorem embFlatR2_ne_fAAdv (hr₂ : r₂ ≤ 256) (i : Fin r₂) (k : Fin r_A) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ fAAdv k :=
  fun h => by have := fA_low_inj h; dsimp [flatRShift] at this; omega
theorem flatCtrl_ne_fAAdv (c : ℕ) (hc : c < 32) (k : Fin r_A) :
    flatCtrl (r_A := r_A) c hc ≠ fAAdv k :=
  fun h => by have := fA_low_inj h; dsimp [flatRShift] at this; omega
theorem flatCtrl_ne_flatCtrl {c₁ c₂ : ℕ} (h₁ : c₁ < 32) (h₂ : c₂ < 32) (hne : c₁ ≠ c₂) :
    flatCtrl (r_A := r_A) c₁ h₁ ≠ flatCtrl c₂ h₂ :=
  fun h => by have := fA_low_inj h; dsimp at this; omega
theorem not_isProtectedCapReg_embFlatR1 (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    isProtectedCapReg (embFlatR1 (r_A := r_A) hr₁ i) = false := not_isProtectedCapReg_fA _
theorem not_isProtectedCapReg_embFlatR2 (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    isProtectedCapReg (embFlatR2 (r_A := r_A) hr₂ i) = false := not_isProtectedCapReg_fA _
theorem not_isProtectedCapReg_flatCtrl (c : ℕ) (hc : c < 32) :
    isProtectedCapReg (flatCtrl (r_A := r_A) c hc) = false := not_isProtectedCapReg_fA _
theorem isHubSavedReg_flatCtrl (cls : Fin 4) (c : ℕ) (hc : c < 32) :
    IsHubSavedReg hrChain cls (flatCtrl (r_A := r_A) c hc) := isHubSavedReg_fA hrChain cls _
theorem isSavedAbove_ne_flatCtrl {primCls : Fin 4} {depth : ℕ} {rg : FReg}
    (h : IsSavedAbove primCls depth rg) (c : ℕ) (hc : c < 32) : rg ≠ flatCtrl c hc :=
  isSavedAbove_ne_fA h _
theorem reg_ne_of_val {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)
theorem fsp_sysReg_val {r : ℕ} (k : ℕ) (hk : k < 22) :
    (sysReg (r_R := rChain) (r_A := r) k hk).val = k := rfl
theorem fsp_capReg_val {r : ℕ} (cls : Fin 4) :
    (capReg (r_R := rChain) (r_A := r) cls).val = 6 + cls.val := by fin_cases cls <;> rfl
theorem fsp_fR_val {r : ℕ} (i : Fin rChain) :
    (fR (r_R := rChain) (r_A := r) i).val = 22 + i.val := rfl
theorem fsp_fA_val {r : ℕ} (i : Fin r) :
    (fA (r_R := rChain) (r_A := r) i).val = 22 + rChain + i.val := rfl
theorem fsp_reg_update_apply {r : ℕ} (f : Fin r → ℕ) (i j : Fin r) (v : ℕ) :
    Function.update f i v j = if j.val = i.val then v else f j := by
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [show j.val ≠ i.val from fun hv => h (Fin.ext hv)]
theorem flatCtrl_val (k : ℕ) (hk : k < 32) :
    (flatCtrl (r_A := r_A) k hk).val = 22 + rChain + (512 + k) := rfl
theorem embFlatR1_val (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    (embFlatR1 (r_A := r_A) hr₁ i).val = 22 + rChain + i.val := rfl
theorem embFlatR2_val (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    (embFlatR2 (r_A := r_A) hr₂ i).val = 22 + rChain + (256 + i.val) := rfl
theorem fAAdv_val (k : Fin r_A) :
    (fAAdv (r_A := r_A) k).val = 22 + rChain + (flatRShift + k.val) := rfl
theorem fcHybSaveOut_val : (fcHybSaveOut (r_A := r_A)).val = 22 + rChain + 512 := rfl
theorem regHubCaller_val : (regHubCaller (r_A := r_A) hrChain).val = 22 := rfl
theorem regHubWrap_val : (regHubWrap (r_A := r_A) hrChain).val = 23 := rfl
private theorem globalStateInv_of_frameList {r w : ℕ}
    {c c' : RAMCfg (linkRegs rChain r)} {W : List (Fin (linkRegs rChain r))}
    (hG : GlobalStateInv w c) (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ W) (hO : regOne ∉ W) (hW : regW ∉ W) (hC : ∀ cls : Fin 4, capReg cls ∉ W)
    (hMem : ∀ a, c'.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  { hZero := (hFr _ hZ).trans hG.hZero, hOne := (hFr _ hO).trans hG.hOne
    hW := (hFr _ hW).trans hG.hW, hMemFits := hMem, hTouched := hTc
    hCapsFit := fun cls => by rw [hFr _ (hC cls)]; exact hG.hCapsFit cls }
/-- Bank-`3` scratch slot `s` (`0 ≤ s < 32`): strictly inside Bank `3` by `G_geom.hSlot_fit`. -/
@[expose] def flatSlot (w slotWords s : ℕ) : ℕ := 3 * bankSz w + s * slotWords
theorem flatSlot_ge_three_bank (w slotWords s : ℕ) :
    3 * bankSz w ≤ flatSlot w slotWords s := Nat.le_add_right _ _
theorem flatSlot_end_le_four_bank {w slotWords : ℕ} (G : BankGeom w slotWords)
    {s : ℕ} (hs : s + 1 ≤ 32) : flatSlot w slotWords s + slotWords ≤ 4 * bankSz w := by
  have hFit := G.hSlot_fit
  have hMul := Nat.mul_le_mul_right slotWords hs
  rw [Nat.add_mul, Nat.one_mul] at hMul; unfold flatSlot; omega
theorem flatSlot_lt_immCapC {w slotWords : ℕ} (G : BankGeom w slotWords)
    {s : ℕ} (hs : s ≤ 32) : flatSlot w slotWords s < immCapC := by
  have hFit := G.hSlot_fit; have := Nat.mul_le_mul_right slotWords hs
  have := G.bank_lt_immCap (k := 4) (by decide); unfold flatSlot; omega
end FlatLayout

theorem reg_not_mem_of_val {n : ℕ} {a : Fin n} {l : List (Fin n)}
    (h : a.val ∉ l.map Fin.val) : a ∉ l :=
  fun hm => h (List.mem_map_of_mem hm)
/-- Prove `Fin.val` arithmetic goals on Bank-`0..3` flat registers. -/
macro "fsp_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      fcHybSaveOut_val, regHubCaller_val, regHubWrap_val, flatCtrl_val,
      embFlatR1_val, embFlatR2_val, fAAdv_val, fsp_capReg_val, fsp_sysReg_val,
      fsp_fR_val, fsp_fA_val,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBit1, fcBank1, fcBank2,
      fcFuel1A, fcFuel1P, fcFuel2P, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh,
      fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
      flatCtrl, embFlatR1, embFlatR2, fAAdv, flatRShift, fAShift,
      regHubCaller, regHubWrap, regZero, regOne, regW, regBank, regStage, regPaused, regCur,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regSrcB, rChain,
      Fin.val_zero, Nat.add_zero, Nat.reduceAdd]
    try omega))
/-- Close any disequality `r₁ ≠ r₂` between distinct Bank-`0..3` flat registers. -/
macro "fsp_ne" : tactic =>
  `(tactic| exact reg_ne_of_val (by fsp_val))
/-- Close any non-membership `r ∉ [r₁, ...]` on distinct Bank-`0..3` flat registers. -/
macro "fsp_nm" : tactic =>
  `(tactic| exact reg_not_mem_of_val (by fsp_val))
/-- Simplify register-update chains on Bank-`0..3` flat registers. -/
macro "fsp_upd" : tactic =>
  `(tactic| simp only [RAMData.set, RAMBinOp.eval, fsp_reg_update_apply,
    fsp_sysReg_val, fsp_capReg_val, fsp_fR_val, fsp_fA_val, flatCtrl_val, fcHybSaveOut_val,
    regHubCaller_val, regHubWrap_val,
    fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBit1, fcBank1, fcBank2,
    fcFuel1A, fcFuel1P, fcFuel2P, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
    fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh,
    fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
    regZero, regOne, regW, regBank, regStage, regPaused, regCur,
    regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
    regTmp1, regTmp2, regTmp3, regSrcB,
    rChain, Fin.val_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte])
local macro "fsp_simp_regs" : tactic =>
  `(tactic| (simp only [straightCfgRun, straightCfgStep]; fsp_upd))

/-! ## §2. General Low-`fA` Phase Relocation Unit (`relocCallUnit2A`) & `RAMPhaseHaltsFlat` -/

section RelocCallUnit2A

section CompileDefs
variable {r₀ r_A : ℕ}
local notation "RReg" => Fin (linkRegs rChain r_A)
local notation "RProg" => RAMProgram (linkRegs rChain r_A)
/-- Inline instruction translation for `relocCallUnit2A`, addressing the bank through `bankReg`
and mapping phase registers via an arbitrary register embedding `regOf`. -/
@[expose] def compileCallInstr2A (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀)
    (qOrd hOrd : ℕ) (instr : RAMInstr r₀) : RProg :=
  let safeT : ℕ → ℕ := fun t => if t < p.length then basePC + callOff2 p t else faultPC
  match instr with
  | .const d v => [.const (regOf d) v]
  | .copy d s => [.copy (regOf d) (regOf s)]
  | .bin op d j₁ j₂ => [.bin op (regOf d) (regOf j₁) (regOf j₂)]
  | .load d a => [.bin .add regTmp1 (regOf a) bankReg, .load (regOf d) regTmp1]
  | .store a s => [.bin .add regTmp1 (regOf a) bankReg, .store regTmp1 (regOf s)]
  | .jump t => [.jump (safeT t)]
  | .branch cnd t => [.branch (mapCond regOf cnd) (safeT t)]
  | .rand d s => [.rand (regOf d) (regOf s)]
  | .macro _ _ _ _ _ => [.jump faultPC]
  | .query _ _ _ _ => [.jump (qStubsBase + 11 * qOrd)]
  | .halt _ _ => [.jump (hStubsBase + 5 * hOrd)]
@[simp] private theorem compileCallInstr2A_length (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) (qOrd hOrd : ℕ)
    (instr : RAMInstr r₀) :
    (compileCallInstr2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd instr).length =
      callInstrLen2 instr := by cases instr <;> rfl
/-- Compile `xs` inline via `regOf` + `bankReg`. -/
@[expose] def compileCallBodyAux2A (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ℕ → ℕ → List (RAMInstr r₀) → RProg
  | _, _, [] => [.jump faultPC]
  | qOrd, hOrd, instr :: rest =>
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      compileCallInstr2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd instr ++
        compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd' hOrd' rest
@[simp] theorem compileCallBodyAux2A_length (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      (compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd xs).length =
        (xs.map callInstrLen2).sum + 1
  | _, _, [] => rfl
  | qOrd, hOrd, instr :: rest => by
      simp [compileCallBodyAux2A,
        compileCallBodyAux2A_length regOf bankReg basePC qStubsBase hStubsBase faultPC p _ _ rest,
        Nat.add_assoc]
/-- 11-instruction bank-relocated `.query` stub parameterized by `regOf`. -/
@[expose] def compileCallQStubA (regOf : Fin r₀ → RReg) (bankBase bankSize qCallPC off k : ℕ)
    (site : ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀) : RProg :=
  let (_, ptr, len, outR, _) := site
  [.const regAPtr bankBase, .copy regALen (regOf len),
   .branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr),
   .const regAOut bankBase, .const regTmp1 bankSize,
   .branch (.lt (regOf outR) regTmp1) (off + 8), .jump (off + 9),
   .bin .add regAOut regAOut (regOf outR), .const regRetIdx k, .jump qCallPC]
@[expose] def compileCallQStubsAuxA (regOf : Fin r₀ → RReg) (bankBase bankSize qCallPC : ℕ) :
    ℕ → ℕ → List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀) → RProg
  | _, _, [] => []
  | off, k₀, site :: rest =>
      compileCallQStubA regOf bankBase bankSize qCallPC off k₀ site ++
        compileCallQStubsAuxA regOf bankBase bankSize qCallPC (off + 11) (k₀ + 1) rest
@[simp] theorem compileCallQStubsAuxA_length (regOf : Fin r₀ → RReg)
    (bankBase bankSize qCallPC : ℕ) :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      (compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites).length = 11 * sites.length
  | _, _, [] => rfl
  | off, k₀, _ :: rest => by
      simp [compileCallQStubsAuxA, compileCallQStubA,
        compileCallQStubsAuxA_length regOf bankBase bankSize qCallPC (off + 11) (k₀ + 1) rest]; omega
/-- 5-instruction bank-relocated `.halt` stub parameterized by `regOf`. -/
@[expose] def compileCallHStubA (regOf : Fin r₀ → RReg) (bankBase exitPC off : ℕ)
    (site : ℕ × Fin r₀ × Fin r₀) : RProg :=
  let (_, ptr, len) := site
  [.const regAPtr bankBase, .copy regALen (regOf len),
   .branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr), .jump exitPC]
@[expose] def compileCallHStubsAuxA (regOf : Fin r₀ → RReg) (bankBase exitPC : ℕ) :
    ℕ → List (ℕ × Fin r₀ × Fin r₀) → RProg
  | _, [] => []
  | off, site :: rest =>
      compileCallHStubA regOf bankBase exitPC off site ++
        compileCallHStubsAuxA regOf bankBase exitPC (off + 5) rest
@[simp] theorem compileCallHStubsAuxA_length (regOf : Fin r₀ → RReg) (bankBase exitPC : ℕ) :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      (compileCallHStubsAuxA regOf bankBase exitPC off sites).length = 5 * sites.length
  | _, [] => rfl
  | off, _ :: rest => by
      simp [compileCallHStubsAuxA, compileCallHStubA,
        compileCallHStubsAuxA_length regOf bankBase exitPC (off + 5) rest]; omega
/-- Return-dispatch leaves for `relocCallUnit2A`. -/
@[expose] def callDispLeaves2A (regOf : Fin r₀ → RReg) (basePC : ℕ) (p : RAMProgram r₀)
    (qSites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)) : List (RReg × ℕ) :=
  qSites.map fun (pc, _, _, _, outLen) => (regOf outLen, basePC + callOff2 p (pc + 1))
/-- Complete bank-relocated phase unit over arbitrary low-`fA` register embedding `regOf` and
bank-base register `bankReg`. -/
@[expose] def relocCallUnit2A (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) : RProg :=
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  (((compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p 0 0 p ++
      compileCallQStubsAuxA regOf bankBase bankSize qCallPC qStubsBase 0 qSites) ++
    compileCallHStubsAuxA regOf bankBase exitPC hStubsBase hSites) ++
    binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase
      (callDispLeaves2A regOf basePC p qSites))
/-- Static length of `relocCallUnit2A`. -/
@[expose] def relocCallUnit2ALen (p : RAMProgram r₀) : ℕ :=
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  (p.map callInstrLen2).sum + 1 + 11 * qSites.length + 5 * hSites.length +
    (binTreeAux (r := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      (advDispFuel qSites.length) 0 0 (qSites.map fun _ => (⟨0, by decide⟩, 0))).length
private theorem binTreeAux_length_cross {r₁ r₂ : ℕ}
    (ret₁ tmp₁ val₁ : Fin r₁) (ret₂ tmp₂ val₂ : Fin r₂) :
    ∀ (fuel idx₁ base₁ idx₂ base₂ : ℕ) (ls₁ : List (Fin r₁ × ℕ)) (ls₂ : List (Fin r₂ × ℕ)),
      ls₁.length = ls₂.length →
      (binTreeAux ret₁ tmp₁ val₁ fuel idx₁ base₁ ls₁).length =
        (binTreeAux ret₂ tmp₂ val₂ fuel idx₂ base₂ ls₂).length
  | 0, _, _, _, _, [], [], _ | 0, _, _, _, _, [_], [_], _ | 0, _, _, _, _, _ :: _ :: _, _ :: _ :: _, _
  | _ + 1, _, _, _, _, [], [], _ | _ + 1, _, _, _, _, [_], [_], _ => rfl
  | fuel + 1, idx₁, base₁, idx₂, base₂, a₁ :: b₁ :: t₁, a₂ :: b₂ :: t₂, hLen => by
      simp only [List.length_cons] at hLen
      have hLen' : (a₁ :: b₁ :: t₁).length = (a₂ :: b₂ :: t₂).length := by simp; omega
      let m := (a₁ :: b₁ :: t₁).length / 2
      have ihR := binTreeAux_length_cross ret₁ tmp₁ val₁ ret₂ tmp₂ val₂ fuel
        (idx₁ + m) (base₁ + 2) (idx₂ + m) (base₂ + 2)
        ((a₁ :: b₁ :: t₁).drop m) ((a₂ :: b₂ :: t₂).drop m) (by simp [m, hLen'])
      have ihL := binTreeAux_length_cross ret₁ tmp₁ val₁ ret₂ tmp₂ val₂ fuel
        idx₁ (base₁ + 2 + (binTreeAux ret₁ tmp₁ val₁ fuel (idx₁ + m) (base₁ + 2) ((a₁ :: b₁ :: t₁).drop m)).length)
        idx₂ (base₂ + 2 + (binTreeAux ret₂ tmp₂ val₂ fuel (idx₂ + m) (base₂ + 2) ((a₂ :: b₂ :: t₂).drop m)).length)
        ((a₁ :: b₁ :: t₁).take m) ((a₂ :: b₂ :: t₂).take m) (by simp [m, hLen'])
      rcases a₁ with ⟨r₁', p₁'⟩; rcases a₂ with ⟨r₂', p₂'⟩
      have hm₁ : (t₁.length + 1 + 1) / 2 = m := rfl
      have hm₂ : (t₂.length + 1 + 1) / 2 = m := by dsimp [m]; omega
      change (binTreeAux ret₁ tmp₁ val₁ (fuel + 1) idx₁ base₁ (⟨r₁', p₁'⟩ :: b₁ :: t₁)).length =
        (binTreeAux ret₂ tmp₂ val₂ (fuel + 1) idx₂ base₂ (⟨r₂', p₂'⟩ :: b₂ :: t₂)).length
      dsimp only [binTreeAux]; simp only [List.length_append, List.length_cons, List.length_nil, hm₁, hm₂]; omega
  | _, _, _, _, _, [], _ :: _, hLen | _, _, _, _, _, _ :: _, [], hLen
  | _, _, _, _, _, [_], _ :: _ :: _, hLen | _, _, _, _, _, _ :: _ :: _, [_], hLen => by simp at hLen

@[simp] theorem relocCallUnit2A_length (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length =
      relocCallUnit2ALen p := by
  dsimp only [relocCallUnit2A, relocCallUnit2ALen]
  simp only [List.length_append, compileCallBodyAux2A_length, compileCallQStubsAuxA_length,
    compileCallHStubsAuxA_length]
  have hBT := binTreeAux_length_cross (r₁ := linkRegs rChain r_A) (r₂ := 3)
    regRetIdx regTmp1 regOutLen ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (advDispFuel (advQuerySitesAux 0 p).length) 0
    (basePC + (p.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
      5 * (advHaltSitesAux 0 p).length) 0 0
    (callDispLeaves2A regOf basePC p (advQuerySitesAux 0 p))
    ((advQuerySitesAux 0 p).map fun _ => (⟨0, by decide⟩, 0)) (by simp [callDispLeaves2A])
  omega

private theorem advQuerySitesAux_len_le_c :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advQuerySitesAux]
  | pc, x :: rest => by have := advQuerySitesAux_len_le_c (pc + 1) rest; cases x <;> simp [advQuerySitesAux] <;> omega

private theorem advHaltSitesAux_len_le_c :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advHaltSitesAux]
  | pc, x :: rest => by have := advHaltSitesAux_len_le_c (pc + 1) rest; cases x <;> simp [advHaltSitesAux] <;> omega

theorem relocCallUnit2ALen_le_linear (p : RAMProgram r₀) :
    relocCallUnit2ALen p ≤ 24 * p.length + 2 := by
  dsimp only [relocCallUnit2ALen]
  have := sum_callInstrLen2_le p; have := advQuerySitesAux_len_le_c 0 p
  have := advHaltSitesAux_len_le_c 0 p
  have hbt := binTreeAux_length_le (r := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (advDispFuel (advQuerySitesAux 0 p).length) 0 0
    ((advQuerySitesAux 0 p).map fun _ => (⟨0, by decide⟩, 0))
  simp only [List.length_map] at hbt; omega

/-- Exact site-aware `< immCapC` description-bit bound for `relocCallUnit2A`, matching
`RelocTight.relocPhaseBitsTight p` verbatim. -/
theorem relocCallUnit2A_instrSum_le_sites_immCapC (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (regOf i) = true) (hBankReg : RegSmall bankReg = true)
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + relocCallUnit2ALen p < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p := by
  have hPC : ∀ v, v < immCapC → natFieldBits v ≤ 392 := fun v hv =>
    le_trans (natFieldBits_le_of_lt_pow (by unfold immCapC at hv; exact hv)) (by decide)
  have hBankB := hPC _ hBank; have hBankSzB := hPC _ hBankSz
  have hQCB := hPC _ hQC; have hExB := hPC _ hEx; have hFlB := hPC _ hFl
  let qSites := advQuerySitesAux 0 p; let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves2A regOf basePC p qSites
  have hLenEq : (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length =
      ((p.map callInstrLen2).sum + 1) + 11 * qSites.length + 5 * hSites.length +
        (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves).length := by
    simp [relocCallUnit2A, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves]; omega
  rw [← relocCallUnit2A_length regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p, hLenEq] at hEnd
  have hSysB : ∀ k (hk : k < 22), natFieldBits (sysReg (r_R := rChain) (r_A := r_A) k hk).val ≤ 26 :=
    fun _ hk => natFieldBits_of_regSmall (regSmall_sys hk)
  have hBk := natFieldBits_of_regSmall hBankReg
  have hRegB : ∀ i : Fin r₀, natFieldBits (regOf i).val ≤ 26 := fun i => natFieldBits_of_regSmall (hReg i)
  have hT1 : natFieldBits (regTmp1 (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSysB 16 (by decide)
  have hZ : natFieldBits (regZero (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSysB 0 (by decide)
  have hAP : natFieldBits (regAPtr (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSysB 10 (by decide)
  have hAL : natFieldBits (regALen (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSysB 11 (by decide)
  have hAO : natFieldBits (regAOut (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSysB 12 (by decide)
  have hRT : natFieldBits (regRetIdx (r_R := rChain) (r_A := r_A)).val ≤ 26 := hSysB 13 (by decide)
  have hBody : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      qStubsBase + 11 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ hStubsBase →
      hStubsBase + 5 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ dispBase →
      ((compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd xs).map
          ramInstrBits).sum ≤ (xs.map ramInstrBits).sum + 443 * xs.length + 396 := by
    intro qOrd hOrd xs; induction xs generalizing qOrd hOrd with
    | nil =>
        intro _ _; simp only [compileCallBodyAux2A, List.map, List.sum_cons, List.sum_nil,
          List.length_nil, Nat.mul_zero, ramInstrBits]; omega
    | cons instr rest ih =>
        intro hQB hHB
        have hSafeB : ∀ t, natFieldBits (if t < p.length then basePC + callOff2 p t else faultPC) ≤ 392 :=
          fun t => by split_ifs; exact hPC _ (by have := callOff2_le_sum p t; omega); exact hFlB
        have h6 := ramInstrBits_ge_six instr
        let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
        let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
        have ih' := ih qOrd' hOrd'
          (by have := advQuerySitesAux_len_shift 1 0 rest
              cases instr <;> simp only [qOrd', advQuerySitesAux, Nat.zero_add, List.length_cons] at hQB ⊢ <;> omega)
          (by have := advHaltSitesAux_len_shift 1 0 rest
              cases instr <;> simp only [hOrd', advHaltSitesAux, Nat.zero_add, List.length_cons] at hHB ⊢ <;> omega)
        have hIns : ((compileCallInstr2A regOf bankReg basePC qStubsBase hStubsBase faultPC p
            qOrd hOrd instr).map ramInstrBits).sum ≤ ramInstrBits instr + 443 := by
          cases instr with
          | const d _ => have := hRegB d; simp [compileCallInstr2A, ramInstrBits] at h6 ⊢; omega
          | copy d s | load d s | store d s | rand d s =>
              have := hRegB d; have := hRegB s; simp [compileCallInstr2A, ramInstrBits] at h6 ⊢; omega
          | bin _ d j₁ j₂ =>
              have := hRegB d; have := hRegB j₁; have := hRegB j₂
              simp [compileCallInstr2A, ramInstrBits] at h6 ⊢; omega
          | jump t => have := hSafeB t; simp [compileCallInstr2A, ramInstrBits] at h6 ⊢; omega
          | branch cnd t =>
              have := hSafeB t
              cases cnd with | eq i j | lt i j =>
                have := hRegB i; have := hRegB j; simp [compileCallInstr2A, mapCond, ramInstrBits] at h6 ⊢; omega
          | «macro» _ _ _ _ _ => simp [compileCallInstr2A, ramInstrBits] at h6 ⊢; omega
          | query _ _ _ _ =>
              simp only [advQuerySitesAux, Nat.zero_add, advQuerySitesAux_len_shift 1 0 rest,
                List.length_cons] at hQB
              have := hPC (qStubsBase + 11 * qOrd) (by omega)
              simp [compileCallInstr2A, ramInstrBits] at h6 ⊢; omega
          | halt _ _ =>
              simp only [advHaltSitesAux, Nat.zero_add, advHaltSitesAux_len_shift 1 0 rest,
                List.length_cons] at hHB
              have := hPC (hStubsBase + 5 * hOrd) (by omega)
              simp [compileCallInstr2A, ramInstrBits] at h6 ⊢; omega
        simp only [compileCallBodyAux2A, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons, Nat.mul_succ]
        cases instr <;> (dsimp only [qOrd', hOrd'] at ih' ⊢; omega)
  have hQStubs : ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      off + 11 * sites.length ≤ immCapC → k₀ + sites.length ≤ immCapC →
      ((compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites).map ramInstrBits).sum ≤
        3606 * sites.length := by
    intro off k₀ sites; induction sites generalizing off k₀ with
    | nil => intro _ _; simp [compileCallQStubsAuxA]
    | cons site rest ih =>
        intro hO hK; rcases site with ⟨_, ptr, len, outR, _⟩; simp only [List.length_cons] at hO hK
        have := hRegB ptr; have := hRegB len; have := hRegB outR
        have := hPC (off + 4) (by omega); have := hPC (off + 8) (by omega)
        have := hPC (off + 9) (by omega); have := hPC k₀ (by omega)
        have hT := ih (off + 11) (k₀ + 1) (by omega) (by omega)
        simp only [compileCallQStubsAuxA, compileCallQStubA, List.map_append, List.sum_append,
          List.map, List.sum_cons, List.sum_nil, List.length_cons, Nat.mul_succ, ramInstrBits] at hT ⊢
        omega
  have hHStubs : ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      off + 5 * sites.length ≤ immCapC →
      ((compileCallHStubsAuxA regOf bankBase exitPC off sites).map ramInstrBits).sum ≤
        1409 * sites.length := by
    intro off sites; induction sites generalizing off with
    | nil => intro _; simp [compileCallHStubsAuxA]
    | cons site rest ih =>
        intro hO; rcases site with ⟨_, ptr, len⟩; simp only [List.length_cons] at hO
        have := hRegB ptr; have := hRegB len; have := hPC (off + 4) (by omega)
        have hT := ih (off + 5) (by omega)
        simp only [compileCallHStubsAuxA, compileCallHStubA, List.map_append, List.sum_append,
          List.map, List.sum_cons, List.sum_nil, List.length_cons, Nat.mul_succ, ramInstrBits] at hT ⊢
        omega
  have hLeavesLen : leaves.length = qSites.length := by simp [leaves, callDispLeaves2A]
  have hLeavesOK : ∀ l ∈ leaves, RegSmall l.1 = true ∧ natFieldBits l.2 ≤ 392 := by
    intro l hl; rcases List.mem_map.1 hl with ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩
    exact ⟨hReg outLen,
      hPC (basePC + callOff2 p (pc + 1)) (by have := callOff2_le_sum p (pc + 1); omega)⟩
  have hBT := binTreeAux_instrSum_le_param regRetIdx regTmp1 regOutLen
    (regSmall_sys (k := 13) (by decide)) (regSmall_sys (k := 16) (by decide))
    (regSmall_sys (k := 15) (by decide)) 392 immCapC hPC (advDispFuel qSites.length) 0 dispBase
    leaves (by rw [hLeavesLen]; omega) (by omega) hLeavesOK
  rw [hLeavesLen] at hBT
  have hB0 := hBody 0 0 p (by simp [qStubsBase, hStubsBase, qSites])
    (by simp [hStubsBase, dispBase, hSites])
  have hQS := hQStubs qStubsBase 0 qSites (by omega) (by omega)
  have hHS := hHStubs hStubsBase hSites (by omega)
  have hSumLe : (p.map ramInstrBits).sum ≤ ramProgramBits p := by unfold ramProgramBits; omega
  dsimp only [relocCallUnit2A, relocPhaseBitsTight]; simp only [List.map_append, List.sum_append]
  dsimp only [qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves] at hB0 hQS hHS hBT; omega

end CompileDefs

/-! ### Execution Semantics (`relocCallUnit2A_exec_cps` / `_foldQB`) & `RAMPhaseHaltsFlat` -/

/-- 4-counter step-inductive halting certificate for a single phase `p₀` over `MPrim + G`. -/
@[expose] def ramRunHaltsFlat {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop) :
    ℕ → ℕ → ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _, _, _ => False
  | fuel + 1, qP, qG, wP, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' =>
            let isP : Bool := match p[c.pc]? with
              | some (.query ptr len _ _) =>
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? == some false
              | _ => false
            let isQ : Bool := match p[c.pc]? with | some (.query _ _ _ _) => true | _ => false
            let qP' := if isP then qP + 1 else qP
            let qG' := if isQ && !isP then qG + 1 else qG
            let wP' := if isP then wP + (c'.time - c.time - 1) else wP
            ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP' qG' wP' c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ c'.time qP qG wP

/-- Phase-level counterpart of `ramRunHaltsFlat` starting at `(qP, qG, wP) = (0, 0, 0)`. -/
@[expose] def RAMPhaseHaltsFlat {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsFlat spec w p T Q S ansBudget memOK post T 0 0 0 c₀

section HaltsFlatLemmas

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w maxTime Q S : ℕ} {p : RAMProgram r}
  {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}

theorem ramRunHaltsFlat_to_at
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK
        (fun out snap => ∃ t qP' qG' wP', post out snap t qP' qG' wP') fuel c
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, _, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsFlat_to_at h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, _, _, _, _, h.2.2.2.2⟩⟩

theorem ramRunHaltsFlat_mono
    {post₁ post₂ : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hImp : ∀ o sn t qP qG wP, post₁ o sn t qP qG wP → post₂ o sn t qP qG wP) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post₁ fuel qP qG wP c →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post₂ fuel qP qG wP c
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, _, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsFlat_mono hImp h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hImp _ _ _ _ _ _ h.2.2.2.2⟩⟩

private theorem supportAnsAt_nonempty_f (hNE : ShortAnsNonemptyAt spec ansBudget) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    ∃ a, a ∈ supportAnsAt (spec := spec) ansBudget oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp [supportAnsAt]⟩
  | query_bind q _ ih =>
      rcases q with u | sq
      · obtain ⟨a, ha⟩ := ih ⟨0, Nat.succ_pos u⟩
        exact ⟨a, Set.mem_iUnion.2 ⟨⟨0, Nat.succ_pos u⟩, ha⟩⟩
      · obtain ⟨r, hr⟩ := hNE sq; obtain ⟨a, ha⟩ := ih r
        refine ⟨a, by unfold supportAnsAt; rw [simulateQ_bind]
                      exact (mem_support_bind_iff _ _ _).2 ⟨r, by
                        simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image]
                        exact ⟨⟨r, hr⟩, by simp, rfl⟩, ha⟩⟩

private theorem ramStepWithin_time_ge_f {c : RAMCfg r} {st : RAMStep r}
    (hMem : st ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    match st with | .next c' => c.time ≤ c'.time | .halt _ c' => c.time ≤ c'.time | .fault => True := by
  unfold ramStepWithin at hMem
  cases hp : p[c.pc]? with
  | none => simp [hp] at hMem; subst hMem; trivial
  | some instr =>
      rw [hp] at hMem; dsimp only at hMem; split_ifs at hMem with hPre
      · obtain ⟨st₀, hst₀, hPost⟩ := (mem_support_bind_iff _ _ _).1 hMem
        have hStepGe : match st₀ with | .next c₁ => c.time ≤ c₁.time | .halt _ c₁ => c.time ≤ c₁.time | .fault => True := by
          unfold ramStep at hst₀; rw [hp] at hst₀
          cases instr with
          | copy _ _ | load _ _ | store _ _ | jump _ => simp at hst₀; subst hst₀; simp
          | const _ _ | bin _ _ _ _ | halt _ _ =>
              dsimp only at hst₀; split_ifs at hst₀ <;> (simp at hst₀; subst hst₀; simp; try omega)
          | branch cnd _ => cases cnd <;> (simp at hst₀; subst hst₀; simp)
          | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hst₀; subst hst₀; trivial
          | rand _ _ =>
              obtain ⟨_, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hst₀
              dsimp only at hv; split_ifs at hv <;> (simp at hv; subst hv; simp)
          | query ptr len _ _ =>
              dsimp only at hst₀; split_ifs at hst₀
              · cases hD : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                | none => rw [hD] at hst₀; simp at hst₀; subst hst₀; trivial
                | some _ =>
                    rw [hD] at hst₀; obtain ⟨_, _, ha⟩ := (mem_support_bind_iff _ _ _).1 hst₀
                    split_ifs at ha <;> (simp at ha; subst ha; simp; try omega)
              · simp at hst₀; subst hst₀; trivial
        cases st₀ <;> (dsimp only at hPost; try split_ifs at hPost) <;>
          (simp at hPost; subst hPost; first | exact hStepGe | trivial)
      · simp at hMem; subst hMem; trivial

theorem ramRunHaltsFlat_counters_le {T_b Q_Pb Q_Gb W_Pb : ℕ}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hPostB : ∀ o sn tU qP' qG' wP', post o sn tU qP' qG' wP' →
      tU ≤ T_b ∧ qP' ≤ Q_Pb ∧ qG' ≤ Q_Gb ∧ wP' ≤ W_Pb) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c →
      c.time ≤ T_b ∧ qP ≤ Q_Pb ∧ qG ≤ Q_Gb ∧ wP ≤ W_Pb
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, c, ⟨_, _, _, _, _, hst⟩ => by
      obtain ⟨st, hMem⟩ := supportAnsAt_nonempty_f hNE
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)
      have hGe := ramStepWithin_time_ge_f (supportAnsAt_subset_support ansBudget _ hMem)
      have hNext := hst st hMem
      cases st with
      | fault => exact False.elim hNext
      | halt _ _ =>
          have hB := hPostB _ _ _ _ _ _ hNext.2.2.2.2
          exact ⟨le_trans hGe hB.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩
      | next _ =>
          rcases ramRunHaltsFlat_counters_le hNE hPostB hNext with ⟨h1, h2, h3, h4⟩
          split_ifs at h2 h3 h4 <;> exact ⟨le_trans hGe h1, by omega, by omega, by omega⟩

private theorem mem_supportAnsAt_pure_f (ansBudget : spec.Domain → ℕ) {α : Type} (x : α) :
    x ∈ supportAnsAt (spec := spec) ansBudget (pure x) := by simp [supportAnsAt]

private theorem mem_supportAnsAt_inl_f {α : Type}
    (n : ℕ) (k : Fin (n + 1) → OracleComp (unifSpec + spec) α) (v : Fin (n + 1)) {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) ansBudget (k v)) :
    x ∈ supportAnsAt (spec := spec) ansBudget
      ((OracleSpec.query (spec := unifSpec + spec) (.inl n) :
        OracleComp (unifSpec + spec) (Fin (n + 1))) >>= k) := by
  unfold supportAnsAt at hx ⊢; rw [simulateQ_bind, mem_support_bind_iff]
  exact ⟨v, by simp [restrictAnsAt], hx⟩

private theorem mem_supportAnsAt_inr_f {α : Type}
    (q : spec.Domain) (k : spec.Range q → OracleComp (unifSpec + spec) α)
    (a : spec.Range q) (hSh : ShortAnsAt spec ansBudget q a) {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) ansBudget (k a)) :
    x ∈ supportAnsAt (spec := spec) ansBudget
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= k) := by
  unfold supportAnsAt at hx ⊢; rw [simulateQ_bind, mem_support_bind_iff]
  exact ⟨a, by simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image]
               exact ⟨⟨a, hSh⟩, by simp, rfl⟩, hx⟩

end HaltsFlatLemmas

/-- Next `RAMCfg` after a `.query` answer bitstring `bits` is written to `outR`/`outLen`. -/
@[expose] def relocQNextCfg {r₀ : ℕ} (w : ℕ) (c₀ : RAMCfg r₀) (ptr len outR outLen : Fin r₀)
    (bits : List Bool) : RAMCfg r₀ :=
  let ws := packBits w bits
  { pc := c₀.pc + 1
    data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
    time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
    queries := c₀.queries + 1
    touched := c₀.touched ∪
      Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
      Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }

section RelocExec

section RelocLow

variable {r₀ r_A : ℕ}

local notation "RReg" => Fin (linkRegs rChain r_A)
local notation "RCfg" => RAMCfg (linkRegs rChain r_A)
local notation "RProg" => RAMProgram (linkRegs rChain r_A)

private theorem compileCallBodyAux2A_progAt (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p₀ : RAMProgram r₀) {p : RProg} :
    ∀ (off pc qOrd hOrd : ℕ) (xs : List (RAMInstr r₀))
      (_hP : ProgAt p off
        (compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ qOrd hOrd xs))
      (i : ℕ) (hi : i < xs.length),
      let curOff := off + ((xs.take i).map callInstrLen2).sum
      match xs[i] with
      | .query ptr len outR outLen =>
          ∃ (k : ℕ) (hk : k < (advQuerySitesAux pc xs).length),
            ProgAt p curOff [.jump (qStubsBase + 11 * (qOrd + k))] ∧
            (advQuerySitesAux pc xs)[k] = (pc + i, ptr, len, outR, outLen)
      | .halt ptr len =>
          ∃ (m : ℕ) (hm : m < (advHaltSitesAux pc xs).length),
            ProgAt p curOff [.jump (hStubsBase + 5 * (hOrd + m))] ∧
            (advHaltSitesAux pc xs)[m] = (pc + i, ptr, len)
      | instr =>
          ProgAt p curOff
            (compileCallInstr2A regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ 0 0 instr)
  | _, _, _, _, [], _, _, hi => by simp at hi
  | off, pc, qOrd, hOrd, instr :: rest, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP
      dsimp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      cases instr with
      | query _ _ _ _ => exact ⟨0, Nat.zero_lt_succ _, by simpa [compileCallInstr2A] using hHead, by simp [advQuerySitesAux]⟩
      | halt _ _ => exact ⟨0, Nat.zero_lt_succ _, by simpa [compileCallInstr2A] using hHead, by simp [advHaltSitesAux]⟩
      | _ => simpa [compileCallInstr2A] using hHead
  | off, pc, qOrd, hOrd, instr :: rest, hP, i + 1, hi => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have hTail' : ProgAt p (off + callInstrLen2 instr)
          (compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ qOrd' hOrd' rest) := by
        rw [← compileCallInstr2A_length regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ qOrd hOrd instr]
        exact hTail
      have ih := compileCallBodyAux2A_progAt regOf bankReg basePC qStubsBase hStubsBase faultPC p₀
        (off + callInstrLen2 instr) (pc + 1) qOrd' hOrd' rest hTail' i (by simp at hi; omega)
      have hOffEq : off + ((List.take (i + 1) (instr :: rest)).map callInstrLen2).sum =
          (off + callInstrLen2 instr) + ((rest.take i).map callInstrLen2).sum := by simp [Nat.add_assoc]
      dsimp only at ih ⊢; simp only [List.getElem_cons_succ, hOffEq]
      cases hxi : rest[i]'(by simp at hi; omega) with
      | query _ _ _ _ =>
          rw [hxi] at ih; obtain ⟨k', hk', hPr, hSite⟩ := ih
          cases instr with
          | query _ _ _ _ =>
              refine ⟨k' + 1, Nat.succ_lt_succ hk', ?_, by simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
              convert hPr using 3; dsimp [qOrd']; omega
          | _ => exact ⟨k', hk', hPr, by simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
      | halt _ _ =>
          rw [hxi] at ih; obtain ⟨m', hm', hPr, hSite⟩ := ih
          cases instr with
          | halt _ _ =>
              refine ⟨m' + 1, Nat.succ_lt_succ hm', ?_, by simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
              convert hPr using 3; dsimp [hOrd']; omega
          | _ => exact ⟨m', hm', hPr, by simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
      | _ => rw [hxi] at ih; exact ih

private theorem compileCallQStubsAuxA_progAt (regOf : Fin r₀ → RReg) (bankBase bankSize qCallPC : ℕ)
    {p : RProg} :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀))
      (_hP : ProgAt p off (compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites))
      (k : ℕ) (hk : k < sites.length),
      ProgAt p (off + 11 * k)
        (compileCallQStubA regOf bankBase bankSize qCallPC (off + 11 * k) (k₀ + k) sites[k])
  | _, _, [], _, _, hk => by simp at hk
  | off, k₀, _ :: _, hP, 0, _ => by obtain ⟨hHead, -⟩ := ProgAt.split_append hP; simpa using hHead
  | off, k₀, _ :: rest, hP, k + 1, hk => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hSub := compileCallQStubsAuxA_progAt regOf bankBase bankSize qCallPC (off + 11) (k₀ + 1)
        rest (by simpa [compileCallQStubA] using hTail) k (by simp at hk; omega)
      rw [show off + 11 + 11 * k = off + 11 * (k + 1) by omega,
          show k₀ + 1 + k = k₀ + (k + 1) by omega] at hSub; exact hSub

private theorem compileCallHStubsAuxA_progAt (regOf : Fin r₀ → RReg) (bankBase exitPC : ℕ)
    {p : RProg} :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀))
      (_hP : ProgAt p off (compileCallHStubsAuxA regOf bankBase exitPC off sites))
      (m : ℕ) (hm : m < sites.length),
      ProgAt p (off + 5 * m) (compileCallHStubA regOf bankBase exitPC (off + 5 * m) sites[m])
  | _, [], _, _, hm => by simp at hm
  | off, _ :: _, hP, 0, _ => by obtain ⟨hHead, -⟩ := ProgAt.split_append hP; simpa using hHead
  | off, _ :: rest, hP, m + 1, hm => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hSub := compileCallHStubsAuxA_progAt regOf bankBase exitPC (off + 5)
        rest (by simpa [compileCallHStubA] using hTail) m (by simp at hm; omega)
      rw [show off + 5 + 5 * m = off + 5 * (m + 1) by omega] at hSub; exact hSub

section RelocLowExec

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w maxTime : ℕ} {p : RAMProgram (linkRegs rChain r_A)}

/-- Execute `relocCallUnit2A`'s `binTreeAux` return dispatcher. -/
theorem relocCallDisp2A_exec (regOf : Fin r₀ → RReg) (bankReg : RReg)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hProg : ProgAt p basePC (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    {k pc_k : ℕ} {ptr len outR outLen : Fin r₀} (hk : k < (advQuerySitesAux 0 p₀).length)
    (hSite : (advQuerySitesAux 0 p₀)[k] = (pc_k, ptr, len, outR, outLen))
    (hFitsN : Fits w (advQuerySitesAux 0 p₀).length) (c : RCfg)
    (hpc : c.pc = relocCallDispPC2 basePC p₀) (hRet : c.data.regs regRetIdx = k)
    (hTime : c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime) :
    ∃ c' : RCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + callOff2 p₀ (pc_k + 1) ∧ c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ∧
      c'.data.regs (regOf outLen) = c.data.regs regOutLen ∧
      ∀ rg : RReg, rg ≠ regTmp1 → rg ≠ regOf outLen → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨_, hTree0⟩ := ProgAt.split_append hProg
  let qSites := advQuerySitesAux 0 p₀; let leaves := callDispLeaves2A regOf basePC p₀ qSites
  have hDispOff : basePC +
      (((compileCallBodyAux2A regOf bankReg basePC
            (basePC + (p₀.map callInstrLen2).sum + 1)
            (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * qSites.length) faultPC p₀ 0 0 p₀ ++
          compileCallQStubsAuxA regOf bankBase bankSize qCallPC
            (basePC + (p₀.map callInstrLen2).sum + 1) 0 qSites) ++
        compileCallHStubsAuxA regOf bankBase exitPC
          (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * qSites.length)
          (advHaltSitesAux 0 p₀))).length = relocCallDispPC2 basePC p₀ := by
    simp [relocCallDispPC2, qSites]; omega
  have hTree : ProgAt p (relocCallDispPC2 basePC p₀)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0
        (relocCallDispPC2 basePC p₀) leaves) := by
    simpa only [hDispOff, relocCallDispPC2, qSites, leaves] using hTree0
  have hLL : leaves.length = qSites.length := by simp [leaves, callDispLeaves2A]
  have hkL : k < leaves.length := hLL ▸ hk
  have hLeafEq : leaves[k]'hkL = (regOf outLen, basePC + callOff2 p₀ (pc_k + 1)) := by
    simp only [leaves, callDispLeaves2A, List.getElem_map]; rw [hSite]
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩ :=
    binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regOutLen (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel qSites.length) 0 (relocCallDispPC2 basePC p₀) leaves k hkL
      (hLL ▸ le_two_pow_advDispFuel qSites.length) (by simpa [hLL] using hFitsN)
      hTree c hpc (by simpa using hRet) hTime
  rw [hLeafEq] at hpc' hval' hfr'; exact ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩

private theorem exec_callStubPrefix (regOf : Fin r₀ → RReg) (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    {bankBase bankSize off : ℕ} {ptr len : Fin r₀}
    (hPre : ProgAt p off [.const regAPtr bankBase, .copy regALen (regOf len),
      .branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr)])
    (hFitBase : Fits w bankBase) (hFitEnd : bankBase + bankSize ≤ 2 ^ w)
    (c : RCfg) (hpc : c.pc = off) (hZero : c.data.regs regZero = 0)
    (hPtrLt : c.data.regs (regOf len) ≠ 0 → c.data.regs (regOf ptr) < bankSize)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c₄ : RCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₄ ∧
      c₄.pc = off + 4 ∧ c₄.data.mem = c.data.mem ∧ c₄.queries = c.queries ∧
      c₄.touched = c.touched ∧ c₄.time ≤ c.time + 4 ∧
      c₄.data.regs regAPtr = (if c.data.regs (regOf len) = 0 then bankBase
                              else bankBase + c.data.regs (regOf ptr)) ∧
      c₄.data.regs regALen = c.data.regs (regOf len) ∧
      ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c₄.data.regs rg = c.data.regs rg := by
  have neP : ∀ i, (regOf i).val ≠ 10 := fun i h => hNotSys i 10 (by decide) (Fin.ext h)
  let b0 : RProg := [.const regAPtr bankBase, .copy regALen (regOf len)]
  obtain ⟨hP0, hP23⟩ := ProgAt.split_append (s₁ := b0) hPre
  have d0 := straightCfgRun_dnq (w := w) (maxTime := maxTime) b0 c hP0 hpc (by dsimp [b0]; omega)
    ⟨hFitBase, trivial, trivial⟩
  set c₂ := straightCfgRun b0 c
  have hpc2 : c₂.pc = off + 2 := by simp [c₂, b0, straightCfgRun, straightCfgStep, hpc]
  have ht2 : c₂.time = c.time + 2 := by simp [c₂, b0, straightCfgRun, straightCfgStep]
  have hAL2 : c₂.data.regs regALen = c.data.regs (regOf len) := by dsimp [c₂, b0]; fsp_simp_regs; simp [neP]
  have hAP2 : c₂.data.regs regAPtr = bankBase := by dsimp [c₂, b0]; fsp_simp_regs
  have hZ2 : c₂.data.regs regZero = 0 := by dsimp [c₂, b0]; fsp_simp_regs; exact hZero
  have hFr2 : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c₂.data.regs rg = c.data.regs rg := fun rg n1 n2 =>
    straightCfgRun_reg_frame b0 c rg (by simp [b0, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, n1, n2])
  by_cases hLen0 : c.data.regs (regOf len) = 0
  · have d1 := dnq_branch_eq_true (w := w) (maxTime := maxTime) c₂
      (by rw [hpc2]; exact hPre 2 (by simp)) (by rw [hAL2, hZ2, hLen0]) (by omega)
    exact ⟨_, (d0.trans d1).ramExec_eq, rfl, rfl, rfl, rfl, by dsimp; omega,
      by simpa [hLen0] using hAP2, hAL2, hFr2⟩
  · have hPtr2 := hFr2 _ (hNotSys ptr 10 (by decide)) (hNotSys ptr 11 (by decide))
    have d1 := straightCfgRun_dnq (w := w) (maxTime := maxTime) _ c₂ hP23 hpc2 (by dsimp; omega)
      ⟨by dsimp [straightStepOK]; rw [hAL2, hZ2]; exact hLen0,
       by dsimp [straightStepOK, straightCfgStep, RAMBinOp.eval]; rw [hAP2, hPtr2]
          have := hPtrLt hLen0; unfold Fits; omega, trivial⟩
    exact ⟨_, (d0.trans d1).ramExec_eq, by simp [straightCfgRun, straightCfgStep, hpc2], rfl, rfl, rfl,
      by simp [straightCfgRun, straightCfgStep, ht2],
      by simp [straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval, hAP2, hPtr2, hLen0],
      by simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte]; exact hAL2,
      fun rg n1 n2 => by simp only [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne n1]; exact hFr2 rg n1 n2⟩

private theorem exec_callQStubA (regOf : Fin r₀ → RReg) (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    {bankBase bankSize qCallPC off k pc_k : ℕ} {ptr len outR outLen : Fin r₀}
    (hStub : ProgAt p off (compileCallQStubA regOf bankBase bankSize qCallPC off k (pc_k, ptr, len, outR, outLen)))
    (hFitBase : Fits w bankBase) (hFitSz : Fits w bankSize) (hFitEnd : bankBase + bankSize ≤ 2 ^ w)
    (hFitK : Fits w k) (c : RCfg) (hpc : c.pc = off) (hZero : c.data.regs regZero = 0)
    (hPtrLt : c.data.regs (regOf len) ≠ 0 → c.data.regs (regOf ptr) < bankSize)
    (hTime : c.time + 10 ≤ maxTime) :
    ∃ c' : RCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = qCallPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 10 ∧
      c'.data.regs regAPtr = (if c.data.regs (regOf len) = 0 then bankBase else bankBase + c.data.regs (regOf ptr)) ∧
      c'.data.regs regALen = c.data.regs (regOf len) ∧
      c'.data.regs regAOut = (if c.data.regs (regOf outR) < bankSize then bankBase + c.data.regs (regOf outR) else bankBase) ∧
      c'.data.regs regRetIdx = k ∧
      ∀ rg : RReg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  let pre : RProg := [.const regAPtr bankBase, .copy regALen (regOf len),
    .branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr)]
  obtain ⟨hPre, hRest⟩ := ProgAt.split_append (s₁ := pre) (by simpa [pre, compileCallQStubA] using hStub)
  obtain ⟨c₄, e04, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    exec_callStubPrefix (spec := spec) (maxTime := maxTime) regOf hNotSys hPre hFitBase hFitEnd c hpc hZero hPtrLt (by omega)
  let mid : RProg := [.const regAOut bankBase, .const regTmp1 bankSize]
  have d46 := straightCfgRun_dnq (w := w) (maxTime := maxTime) mid c₄ (ProgAt.split_append (s₁ := mid) hRest).1
    hpc4 (by dsimp [mid]; omega) ⟨hFitBase, hFitSz, trivial⟩
  set c₆ := straightCfgRun mid c₄
  have hpc6 : c₆.pc = off + 6 := by simp [c₆, mid, straightCfgRun, straightCfgStep, hpc4]
  have ht6 : c₆.time = c₄.time + 2 := by simp [c₆, mid, straightCfgRun, straightCfgStep]
  have hFr6 : ∀ rg, rg ≠ regAOut → rg ≠ regTmp1 → c₆.data.regs rg = c₄.data.regs rg := fun rg n1 n2 =>
    straightCfgRun_reg_frame mid c₄ rg (by simp [mid, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, n1, n2])
  have hOR6 : c₆.data.regs (regOf outR) = c.data.regs (regOf outR) :=
    (hFr6 _ (hNotSys outR 12 (by decide)) (hNotSys outR 16 (by decide))).trans
      (hFr4 _ (hNotSys outR 10 (by decide)) (hNotSys outR 11 (by decide)))
  have hT1_6 : c₆.data.regs regTmp1 = bankSize := by dsimp [c₆, mid]; fsp_simp_regs
  have hAO6 : c₆.data.regs regAOut = bankBase := by dsimp [c₆, mid]; fsp_simp_regs
  have hAt9 : ∃ c₉ : RCfg, DetNonQuery w p maxTime c₆ c₉ ∧ c₉.pc = off + 9 ∧
      c₉.data.mem = c.data.mem ∧ c₉.queries = c.queries ∧ c₉.touched = c.touched ∧ c₉.time ≤ c.time + 8 ∧
      c₉.data.regs regAOut = (if c.data.regs (regOf outR) < bankSize then bankBase + c.data.regs (regOf outR) else bankBase) ∧
      ∀ rg, rg ≠ regAOut → rg ≠ regTmp1 → c₉.data.regs rg = c₄.data.regs rg := by
    by_cases hOutLt : c.data.regs (regOf outR) < bankSize
    · have d6 := dnq_branch_lt_true (w := w) (maxTime := maxTime) c₆
        (by rw [hpc6]; exact hStub 6 (by simp [compileCallQStubA])) (by rw [hOR6, hT1_6]; exact hOutLt) (by omega)
      have d8 := AutoFlatlinkStep.dnq_bin (w := w) (maxTime := maxTime)
        ⟨off + 8, c₆.data, c₆.time + 1, c₆.queries, c₆.touched⟩ (v := bankBase + c.data.regs (regOf outR))
        (hStub 8 (by simp [compileCallQStubA])) (by dsimp [RAMBinOp.eval]; rw [hAO6, hOR6]) (by unfold Fits; omega) (by dsimp; omega)
      exact ⟨_, d6.trans d8, rfl, hmem4, hq4, htc4, by dsimp; omega, by simp [RAMData.set, hOutLt],
        fun rg n1 n2 => by simp [RAMData.set, Function.update_of_ne n1, hFr6 rg n1 n2]⟩
    · have d6 := dnq_branch_lt_false (w := w) (maxTime := maxTime) c₆
        (by rw [hpc6]; exact hStub 6 (by simp [compileCallQStubA])) (by rw [hOR6, hT1_6]; exact hOutLt) (by omega)
      have d7 := dnq_jump (w := w) (maxTime := maxTime) ⟨c₆.pc + 1, c₆.data, c₆.time + 1, c₆.queries, c₆.touched⟩
        (by rw [show c₆.pc + 1 = off + 7 by omega]; exact hStub 7 (by simp [compileCallQStubA])) (by dsimp; omega)
      exact ⟨_, d6.trans d7, rfl, hmem4, hq4, htc4, by dsimp; omega, by simpa [hOutLt] using hAO6, hFr6⟩
  obtain ⟨c₉, d69, hpc9, hmem9, hq9, htc9, ht9, hAO9, hFr9⟩ := hAt9
  have hEnd : ProgAt p (off + 9) ([.const regRetIdx k] ++ [.jump qCallPC]) := fun i hi => by
    have hS := hStub (9 + i) (by simp [compileCallQStubA] at hi ⊢; omega)
    rcases i with _ | _ | i <;> [simpa [compileCallQStubA, Nat.add_assoc] using hS; simpa [compileCallQStubA, Nat.add_assoc] using hS; simp at hi]
  have d9 := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.const regRetIdx k] c₉ hEnd hpc9 (by simp; omega) ⟨hFitK, trivial⟩
  refine ⟨_, e04.trans (d46.trans (d69.trans d9)).ramExec_eq, rfl, hmem9, hq9, htc9, by simp [straightCfgRun, straightCfgStep]; omega,
    by fsp_simp_regs; rw [hFr9 regAPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)), hAP4],
    by fsp_simp_regs; rw [hFr9 regALen (sysReg_ne (by decide)) (sysReg_ne (by decide)), hAL4],
    by fsp_simp_regs; exact hAO9, by dsimp; fsp_simp_regs, fun rg hrg => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
  rcases hrg with ⟨nAP, nAL, nAO, nRT, nT1⟩
  simp only [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne nRT]; rw [hFr9 rg nAO nT1, hFr4 rg nAP nAL]

private theorem exec_callHStubA (regOf : Fin r₀ → RReg) (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    {bankBase bankSize exitPC off pc_m : ℕ} {ptr len : Fin r₀}
    (hStub : ProgAt p off (compileCallHStubA regOf bankBase exitPC off (pc_m, ptr, len)))
    (hFitBase : Fits w bankBase) (hFitEnd : bankBase + bankSize ≤ 2 ^ w)
    (c : RCfg) (hpc : c.pc = off) (hZero : c.data.regs regZero = 0)
    (hPtrLt : c.data.regs (regOf len) ≠ 0 → c.data.regs (regOf ptr) < bankSize)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = exitPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 5 ∧
      c'.data.regs regAPtr = (if c.data.regs (regOf len) = 0 then bankBase else bankBase + c.data.regs (regOf ptr)) ∧
      c'.data.regs regALen = c.data.regs (regOf len) ∧
      ∀ rg : RReg, rg ≠ regAPtr → rg ≠ regALen → c'.data.regs rg = c.data.regs rg := by
  let pre : RProg := [.const regAPtr bankBase, .copy regALen (regOf len),
    .branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr)]
  obtain ⟨hPre, hJ⟩ := ProgAt.split_append (s₁ := pre) (by simpa [pre, compileCallHStubA] using hStub)
  obtain ⟨c₄, e04, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    exec_callStubPrefix (spec := spec) (maxTime := maxTime) regOf hNotSys hPre hFitBase hFitEnd c hpc hZero hPtrLt (by omega)
  have d4 := dnq_jump (w := w) (maxTime := maxTime) c₄ (by rw [hpc4]; exact hJ 0 (by simp)) (by omega)
  exact ⟨_, e04.trans d4.ramExec_eq, rfl, hmem4, hq4, htc4, by dsimp; omega, hAP4, hAL4, hFr4⟩

private theorem relocCallDisp2A_step_after (regOf : Fin r₀ → RReg) (hInj : Function.Injective regOf)
    (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk) (bankReg : RReg)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hProg : ProgAt p basePC (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    {c₀ : RAMCfg r₀} {ptr len outR outLen : Fin r₀} {k : ℕ}
    (hk : k < (advQuerySitesAux 0 p₀).length)
    (hSite : (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen))
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hFits0 : RAMDataFits w c₀.data) {bits : List Bool} (hFitB : Fits w bits.length)
    {c_d : RCfg} (hpcD : c_d.pc = relocCallDispPC2 basePC p₀)
    (hOLD : c_d.data.regs regOutLen = bits.length) (hRTD : c_d.data.regs regRetIdx = k)
    (hRegsD : ∀ i : Fin r₀, c_d.data.regs (regOf i) = c₀.data.regs i)
    (hMemD : ∀ u < bankSize, c_d.data.mem (bankBase + u) = writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits) u)
    (hTimeD : c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime) :
    let c₀' := relocQNextCfg w c₀ ptr len outR outLen bits
    ∃ c_after : RCfg,
      ramExec (spec := spec) w p maxTime c_d = ramExec (spec := spec) w p maxTime c_after ∧
      RAMDataFits w c₀'.data ∧ c_after.pc = basePC + callOff2 p₀ c₀'.pc ∧
      c_after.data.mem = c_d.data.mem ∧ c_after.queries = c_d.queries ∧ c_after.touched = c_d.touched ∧
      c_after.time ≤ c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ∧
      c_after.data.regs (regOf outLen) = bits.length ∧
      (∀ rg, rg ≠ regTmp1 → rg ≠ regOf outLen → c_after.data.regs rg = c_d.data.regs rg) ∧
      (∀ i : Fin r₀, c_after.data.regs (regOf i) = c₀'.data.regs i) ∧
      (∀ u < bankSize, c_after.data.mem (bankBase + u) = c₀'.data.mem u) := by
  obtain ⟨c_after, eDisp, hpcA, hmemA, hqA, htcA, htA, hOutLenA, hFrA⟩ :=
    relocCallDisp2A_exec (spec := spec) regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀
      hProg hk hSite hSitesLt c_d hpcD hRTD hTimeD
  refine ⟨c_after, eDisp, ⟨fun i => ?_, writeWords_packBits_lt hFits0.2 _ _⟩,
    hpcA, hmemA, hqA, htcA, htA, hOutLenA.trans hOLD, hFrA,
    fun i => by
      by_cases hi : i = outLen
      · subst hi; simp [relocQNextCfg, hOutLenA, hOLD]
      · simp only [relocQNextCfg, Function.update_of_ne hi]
        exact (hFrA (regOf i) (hNotSys i 16 (by decide)) (hInj.ne hi)).trans (hRegsD i),
    fun u hu => by rw [hmemA]; exact hMemD u hu⟩
  by_cases hi : i = outLen
  · subst hi; simpa [relocQNextCfg, Fits] using hFitB
  · simp [relocQNextCfg, hi, hFits0.1 i]

end RelocLowExec

private theorem relocCall_ptrLt {w bankSize : ℕ} {regOf : Fin r₀ → RReg} (hw0 : 0 < w)
    {c₀ : RAMCfg r₀} {c_L : RCfg} {ptr len : Fin r₀}
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i)
    (hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize)
    (hne : c_L.data.regs (regOf len) ≠ 0) : c_L.data.regs (regOf ptr) < bankSize := by
  rw [hRegs len] at hne; rw [hRegs ptr]
  have hPos : 0 < wordsFor w (c₀.data.regs len) := by
    cases hL : c₀.data.regs len with
    | zero => exact absurd hL hne | succ n => exact (wordsFor_succ hw0 n).symm ▸ Nat.succ_pos _
  exact hIco _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)

private theorem relocCall_stub_buf {w bankBase bankSize : ℕ} (regOf : Fin r₀ → RReg) (hw0 : 0 < w)
    {c₀ : RAMCfg r₀} {c_L c_s : RCfg} {ptr len : Fin r₀}
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i)
    (hMem : ∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u)
    (hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize)
    (hmemS : c_s.data.mem = c_L.data.mem)
    (hAPS : c_s.data.regs regAPtr = if c_L.data.regs (regOf len) = 0 then bankBase else bankBase + c_L.data.regs (regOf ptr))
    (hALS : c_s.data.regs regALen = c_L.data.regs (regOf len)) :
    c_s.data.regs regAPtr + wordsFor w (c_s.data.regs regALen) ≤ bankBase + bankSize ∧
    unpackWords w c_s.data.mem (c_s.data.regs regAPtr) (c_s.data.regs regALen) =
      unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) := by
  have hWPos : c₀.data.regs len ≠ 0 → 0 < wordsFor w (c₀.data.regs len) := fun hne => by
    cases hL : c₀.data.regs len with
    | zero => exact absurd hL hne | succ n => exact (wordsFor_succ hw0 n).symm ▸ Nat.succ_pos _
  refine ⟨?_, ?_⟩
  · rw [hAPS, hALS, hRegs len]; by_cases hL0 : c₀.data.regs len = 0
    · simp [hL0, wordsFor_zero]
    · simp only [hL0, ↓reduceIte]
      have hLast := hIco (c₀.data.regs ptr + wordsFor w (c₀.data.regs len) - 1)
        (Finset.mem_Ico.2 ⟨by have := hWPos hL0; omega, by have := hWPos hL0; omega⟩)
      rw [hRegs ptr]; omega
  · rw [hmemS, hAPS, hALS, hRegs len]; by_cases hL0 : c₀.data.regs len = 0
    · simp [hL0, unpackWords]
    · simp only [hL0, ↓reduceIte]; unfold unpackWords; congr 1
      refine List.flatMap_congr fun j hj => ?_; rw [List.mem_range] at hj
      rw [hRegs ptr, Nat.add_assoc, hMem _ (hIco _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))]

/-- Shared curried halt-entry predicate for `relocCallUnit2A_exec_{cps,foldQB}` (reducible). -/
abbrev RelocHaltHyp {σ_ext : Type} (regOf : Fin r₀ → RReg) (bankBase bankSize exitPC w : ℕ)
    (post₀ : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop)
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_ext → RCfg → Prop)
    (tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (outBits : List Bool)
    (c₀' : RAMCfg r₀) (c_ex : RCfg) (Goal : Prop) : Prop :=
  post₀ outBits ⟨c₀'.data, c₀'.touched⟩ (tU + 1 + wordsFor w outBits.length) qP qG wP →
  c_ex.pc = exitPC → c_ex.data.regs regALen = outBits.length →
  bankBase ≤ c_ex.data.regs regAPtr → c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ bankBase + bankSize →
  unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
  (∀ i : Fin r₀, c_ex.data.regs (regOf i) = c₀'.data.regs i) →
  (∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀'.data.mem u) →
  (∃ c_pre : RCfg, Inv_ext tU qP qG wP cap0 cap1 st c_pre ∧ c_ex.time ≤ c_pre.time + 6 ∧
    c_ex.queries = c_pre.queries ∧ c_ex.touched = c_pre.touched ∧ c_ex.data.mem = c_pre.data.mem ∧
    ∀ rg : RReg, rg ≠ regAPtr → rg ≠ regALen → c_ex.data.regs rg = c_pre.data.regs rg) → Goal

/-- Shared curried query-entry state predicate for `relocCallUnit2A_exec_{cps,foldQB}` (reducible). -/
abbrev RelocQCfgHyp {σ_ext : Type} (regOf : Fin r₀ → RReg) (bankBase bankSize qCallPC w : ℕ)
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_ext → RCfg → Prop)
    (tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
    (c_q : RCfg) (ptr len outR : Fin r₀) (k : ℕ) (Goal : Prop) : Prop :=
  c_q.pc = qCallPC → c_q.data.regs regZero = 0 → c_q.data.regs regALen = c₀.data.regs len →
  bankBase ≤ c_q.data.regs regAPtr → c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
  unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
  c_q.data.regs regAOut = (if c₀.data.regs outR < bankSize then bankBase + c₀.data.regs outR else bankBase) →
  c_q.data.regs regRetIdx = k → (∀ i : Fin r₀, c_q.data.regs (regOf i) = c₀.data.regs i) →
  (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
  (∃ c_pre : RCfg, Inv_ext tU qP qG wP cap0 cap1 st c_pre ∧ c_q.time ≤ c_pre.time + 11 ∧
    c_q.queries = c_pre.queries ∧ c_q.touched = c_pre.touched ∧ c_q.data.mem = c_pre.data.mem ∧
    ∀ rg : RReg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) → c_q.data.regs rg = c_pre.data.regs rg) → Goal

end RelocLow

/-- Shared curried post-query return-dispatch continuation hypothesis (reducible). -/
abbrev RelocQDispHyp {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankBase bankSize basePC w maxTime : ℕ)
    (p₀ : RAMProgram r₀) (c₀ : RAMCfg r₀) (outR outLen : Fin r₀) (k : ℕ) (bits : List Bool)
    (c_d : RAMCfg (linkRegs rChain r_A)) (InvAfter : RAMCfg (linkRegs rChain r_A) → Prop) (Goal : Prop) : Prop :=
  c_d.pc = relocCallDispPC2 basePC p₀ → c_d.data.regs regOutLen = bits.length → c_d.data.regs regRetIdx = k →
  (∀ i : Fin r₀, c_d.data.regs (regOf i) = c₀.data.regs i) →
  (∀ u < bankSize, c_d.data.mem (bankBase + u) = writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits) u) →
  c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime →
  (∀ c_after : RAMCfg (linkRegs rChain r_A),
    c_after.pc = basePC + callOff2 p₀ (c₀.pc + 1) → c_after.data.mem = c_d.data.mem →
    c_after.queries = c_d.queries → c_after.touched = c_d.touched →
    c_after.time ≤ c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) →
    c_after.data.regs (regOf outLen) = bits.length →
    (∀ rg, rg ≠ regTmp1 → rg ≠ regOf outLen → c_after.data.regs rg = c_d.data.regs rg) →
    InvAfter c_after) →
  Goal

variable {ιP ιG ιOut : Type}
  {Prim : OracleSpec ιP} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
  {clsP : Fin 4 → spec_out.Domain → Bool}
  {r₀ r_A : ℕ} {σ_ext β : Type}

section RelocStepHelpers

variable {regOf : Fin r₀ → Fin (linkRegs rChain r_A)}
  {bankBase bankSize basePC w T₀ Q₀ Sp₀ maxTime : ℕ}
  {qBufOK : ℕ → List Bool → Prop}
  {post₀ : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop}
  {p₀ : RAMProgram r₀} {p : RAMProgram (linkRegs rChain r_A)}

local notation "RReg" => Fin (linkRegs rChain r_A)
local notation "RCfg" => RAMCfg (linkRegs rChain r_A)
local notation "OOut" => OracleComp (unifSpec + specAnsAt spec_out ansOut)
local notation "cQB" => CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1))
local notation "simO" => simulateQ (restrictAnsAt (spec := spec_out) ansOut)
local notation "bSum" => ansBudgetSum bPrim ansG
private abbrev memLtBank (bankSize : ℕ) : Finset ℕ → Prop := fun s => ∀ x ∈ s, x < bankSize

local notation "HFlat" =>
  ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ bSum (memLtBank bankSize) post₀
local notation "CFlat" => ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ bSum
local notation "stepPG" => ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀

private theorem relocCallUnit2A_rand_step
    (hInj : Function.Injective regOf)
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_ext → RCfg → Prop)
    (Rel_final : Option (List Bool × RCfg) → β → Prop)
    (RHS : ℕ → σ_ext → RAMCfg r₀ → OOut β)
    (hInvStep : ∀ {tU qP qG wP cap0 cap1 : ℕ} {st : σ_ext} {c₁ c₂ : RCfg},
      Inv_ext tU qP qG wP cap0 cap1 st c₁ →
      (∃ (f' : ℕ) (c₀' : RAMCfg r₀), c₀'.time = tU + 1 ∧ HFlat f' qP qG wP c₀') →
      c₂.time ≤ c₁.time + 2 → c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : RReg, rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ regOf i) →
        c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext (tU + 1) qP qG wP cap0 cap1 st c₂)
    (hRHS_rand : ∀ (f : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀) (_d s : Fin r₀)
        (c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀),
      (∀ a b c d', p₀[c₀.pc]? ≠ some (.query a b c d')) →
      stepPG c₀ =
        ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + (Prim + G)) (Fin (c₀.data.regs s + 1))) >>=
          fun v => pure (.next (c₀_next v))) →
      RHS (f + 1) st c₀ =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c₀.data.regs s)) :
          OOut (Fin (c₀.data.regs s + 1))) >>= fun v => RHS f st (c₀_next v)))
    {f qP qG wP cap0 cap1 : ℕ} {st : σ_ext} {c₀ : RAMCfg r₀} {c_L : RCfg} {d s : Fin r₀}
    (hp0_some : p₀[c₀.pc]? = some (.rand d s))
    (hpL : p[c_L.pc]? = some (.rand (regOf d) (regOf s)))
    (hCallSucc : callOff2 p₀ (c₀.pc + 1) = callOff2 p₀ c₀.pc + 1)
    (hNotFault : RAMStep.fault ∉ supportAnsAt (spec := Prim + G) bSum (stepPG c₀))
    (hStep : ∀ st' ∈ supportAnsAt (spec := Prim + G) bSum (stepPG c₀),
      match st' with | .fault => False | .halt _ _ => True | .next c' => HFlat f qP qG wP c')
    (hFits0 : RAMDataFits w c₀.data) (hCanon : CFlat (f + 1) c₀)
    (hpcL : c_L.pc = basePC + callOff2 p₀ c₀.pc)
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i)
    (hMem : ∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u)
    (hInv : Inv_ext c₀.time qP qG wP cap0 cap1 st c_L) (hTime12 : c_L.time + 12 ≤ maxTime)
    (ih : ∀ (c₀' : RAMCfg r₀) (c_L' : RCfg), RAMDataFits w c₀'.data →
      HFlat f qP qG wP c₀' → CFlat f c₀' → c_L'.pc = basePC + callOff2 p₀ c₀'.pc →
      (∀ i : Fin r₀, c_L'.data.regs (regOf i) = c₀'.data.regs i) →
      (∀ u < bankSize, c_L'.data.mem (bankBase + u) = c₀'.data.mem u) →
      Inv_ext c₀'.time qP qG wP cap0 cap1 st c_L' →
      cQB Rel_final cap0 cap1 (simO (ramExec (spec := spec_out) w p maxTime c_L')) (RHS f st c₀')) :
    cQB Rel_final cap0 cap1
      (simO (ramExec (spec := spec_out) w p maxTime c_L)) (RHS (f + 1) st c₀) := by
  have hPre0 : c₀.time + 1 ≤ T₀ := by
    by_contra hNP; apply hNotFault; unfold ramStepWithin
    simp [hp0_some, ramInstrPreCost, hNP, supportAnsAt]
  let c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀ :=
    fun v => { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 }
  have hRandEq : stepPG c₀ =
      ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl (c₀.data.regs s)) :
          OracleComp (unifSpec + (Prim + G)) (Fin (c₀.data.regs s + 1))) >>=
        fun v => if Fits w v.val then pure (.next (c₀_next v)) else pure .fault) := by
    unfold ramStepWithin ramStep
    simp only [hp0_some, ramInstrPreCost, hPre0, ↓reduceIte, bind_assoc]
    exact OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by
      by_cases hF : Fits w v.val <;> simp [hF, hPre0, c₀_next]
  have hFitV : ∀ v : Fin (c₀.data.regs s + 1), Fits w v.val := fun v => by
    by_contra hNF; apply hStep .fault; rw [hRandEq]
    exact mem_supportAnsAt_inl_f _ _ v (by simp [hNF, mem_supportAnsAt_pure_f])
  have hSW : stepPG c₀ =
      ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl (c₀.data.regs s)) :
          OracleComp (unifSpec + (Prim + G)) (Fin (c₀.data.regs s + 1))) >>=
        fun v => pure (.next (c₀_next v))) := by
    rw [hRandEq]; exact OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by simp [hFitV v]
  let c_L_next : Fin (c₀.data.regs s + 1) → RCfg := fun v =>
    RAMCfg.mk (basePC + callOff2 p₀ (c₀.pc + 1)) (c_L.data.set (regOf d) v.val)
      (c_L.time + 1) c_L.queries c_L.touched
  have eR : ramExec (spec := spec_out) w p maxTime c_L =
      ((OracleSpec.query (spec := unifSpec + spec_out) (.inl (c₀.data.regs s)) :
          OracleComp (unifSpec + spec_out) (Fin (c₀.data.regs s + 1))) >>=
        fun v => ramExec (spec := spec_out) w p maxTime (c_L_next v)) := by
    rw [ramExec_step w p maxTime c_L (by omega)]; unfold ramStepWithin ramStep
    simp only [hpL, ramInstrPreCost, show c_L.time + 1 ≤ maxTime by omega, ↓reduceIte, bind_assoc]
    generalize hRs : c_L.data.regs (regOf s) = nS
    have hNsEq : nS = c₀.data.regs s := hRs.symm.trans (hRegs s); subst hNsEq
    refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
    simp only [hFitV v, ↓reduceIte, pure_bind, show c_L.time + 1 ≤ maxTime by omega]
    congr 1; dsimp [c_L_next]; congr 1; omega
  rw [eR, hRHS_rand f st c₀ d s c₀_next (fun _ _ _ _ h => by rw [hp0_some] at h; cases h) hSW,
    simulateQ_bind]
  simp only [restrictAnsAt, simulateQ_spec_query]
  refine CoupPureQB.query_inl (c₀.data.regs s) (by simp [liftPred]) (by simp [liftPred]) _ _ fun v => ?_
  have hMemV := mem_supportAnsAt_inl_f (spec := Prim + G) (ansBudget := bSum)
    (c₀.data.regs s) (fun v => pure (RAMStep.next (c₀_next v))) v (mem_supportAnsAt_pure_f _ _)
  have hHv := hStep (.next (c₀_next v)) (by rw [hSW]; exact hMemV)
  exact ih (c₀_next v) (c_L_next v)
    ⟨fun i => by
      by_cases hi : i = d
      · subst hi; simpa [c₀_next, RAMData.set, Fits] using hFitV v
      · simp [c₀_next, RAMData.set, hi, hFits0.1 i], hFits0.2⟩
    hHv (hCanon.2 (.next (c₀_next v)) (by rw [hSW]; exact hMemV)) rfl
    (fun i => by
      by_cases hi : i = d
      · subst hi; simp [c_L_next, c₀_next, RAMData.set]
      · simp [c_L_next, c₀_next, RAMData.set, hi, Function.update_of_ne (hInj.ne hi), hRegs i])
    hMem (hInvStep hInv ⟨f, c₀_next v, rfl, hHv⟩ (by dsimp [c_L_next]; omega) rfl
      Finset.subset_union_left
      (fun rg _ hrg => by simp [c_L_next, RAMData.set, Function.update_of_ne (hrg d)])
      (fun _ _ => rfl))

private theorem relocCallUnit2A_query_ansProps
    {f qP qG wP : ℕ} {c₀ : RAMCfg r₀} {ptr len outR outLen : Fin r₀}
    {qSum : (Prim + G).Domain} {rem : List Bool}
    (hp0_some : p₀[c₀.pc]? = some (.query ptr len outR outLen))
    (hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀)
    (hFitQ : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
    (hDec : BitCodec.decode (α := (Prim + G).Domain)
      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (qSum, rem))
    (hStep : ∀ st' ∈ supportAnsAt (spec := Prim + G) bSum (stepPG c₀),
      match st' with
      | .fault => False | .halt _ _ => True
      | .next c' => HFlat f (if qSum.isRight then qP else qP + 1)
          (if qSum.isRight then qG + 1 else qG)
          (if qSum.isRight then wP else wP + (c'.time - c₀.time - 1)) c')
    (hCanon : CFlat (f + 1) c₀) :
    (∀ (a : (Prim + G).Range qSum), ShortAnsAt (Prim + G) bSum qSum a →
      let bits := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
      let ws := packBits w bits; let c₀' := relocQNextCfg w c₀ ptr len outR outLen bits
      Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) ∧ c₀'.time ≤ T₀ ∧
      (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
      HFlat f (if qSum.isRight then qP else qP + 1) (if qSum.isRight then qG + 1 else qG)
        (if qSum.isRight then wP else wP + (wordsFor w (c₀.data.regs len) + ws.length)) c₀' ∧
      CFlat f c₀') ∧
    simulateQ (restrictAnsAt (spec := Prim + G) bSum) (stepPG c₀) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + G) bSum) (.inr qSum) :
        OracleComp (unifSpec + specAnsAt (Prim + G) bSum)
          { a : (Prim + G).Range qSum // ShortAnsAt (Prim + G) bSum qSum a }) >>=
        fun ans => pure (.next (relocQNextCfg w c₀ ptr len outR outLen
          (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q'))))) := by
  let kAns : (Prim + G).Range qSum → OracleComp (unifSpec + (Prim + G)) (RAMStep r₀) := fun a =>
    let b := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
    let cN := relocQNextCfg w c₀ ptr len outR outLen b
    if Fits w b.length ∧ Fits w (c₀.data.regs outR + (packBits w b).length) then
      if cN.time ≤ T₀ then pure (.next cN) else pure .fault
    else pure .fault
  have hQSW : stepPG c₀ =
      ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inr qSum) :
          OracleComp (unifSpec + (Prim + G)) ((Prim + G).Range qSum)) >>= kAns) := by
    unfold ramStepWithin ramStep
    simp only [hp0_some, ramInstrPreCost,
      show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega,
      ↓reduceIte, hFitQ, hDec, bind_assoc]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
    dsimp only [kAns, relocQNextCfg]
    split_ifs <;> simp only [pure_bind, Finset.union_assoc, Nat.add_assoc] <;>
      try (split_ifs <;> first | rfl | (exfalso; omega))
  have hFull : ∀ (a : (Prim + G).Range qSum), ShortAnsAt (Prim + G) bSum qSum a →
      let bits := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
      let ws := packBits w bits; let c₀' := relocQNextCfg w c₀ ptr len outR outLen bits
      Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) ∧ c₀'.time ≤ T₀ ∧
      (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
      kAns a = pure (.next c₀') ∧
      HFlat f (if qSum.isRight then qP else qP + 1) (if qSum.isRight then qG + 1 else qG)
        (if qSum.isRight then wP else wP + (wordsFor w (c₀.data.regs len) + ws.length)) c₀' ∧
      CFlat f c₀' := by
    intro a hSh
    let bits := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
    let ws := packBits w bits; let c₀' := relocQNextCfg w c₀ ptr len outR outLen bits
    have hNotF : kAns a ≠ pure .fault := fun hEq =>
      hStep .fault (hQSW ▸ mem_supportAnsAt_inr_f qSum kAns a hSh (hEq ▸ mem_supportAnsAt_pure_f _ _))
    have hFitB : Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) := by
      by_contra hNF; exact hNotF (by dsimp [kAns]; exact ite_eq_right_iff.2 fun h => absurd h hNF)
    have hTB : c₀'.time ≤ T₀ := by
      by_contra hNT; exact hNotF (by
        dsimp [kAns]; rw [ite_eq_left_iff.2 fun h => absurd hFitB h]
        exact ite_eq_right_iff.2 fun h => absurd h hNT)
    have hkN : kAns a = pure (.next c₀') := by
      dsimp [kAns]; rw [ite_eq_left_iff.2 fun h => absurd hFitB h,
        ite_eq_left_iff.2 fun h => absurd hTB h]
    have hMemNext : RAMStep.next c₀' ∈ supportAnsAt (spec := Prim + G) bSum (stepPG c₀) := by
      rw [hQSW]; exact mem_supportAnsAt_inr_f qSum kAns a hSh (by rw [hkN]; exact mem_supportAnsAt_pure_f _ _)
    have hHA := hStep (.next c₀') hMemNext; dsimp only at hHA
    rw [show c₀'.time - c₀.time - 1 = wordsFor w (c₀.data.regs len) + ws.length by
      dsimp [c₀', relocQNextCfg, ws]; omega] at hHA
    have hOutIco : ∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize := by
      cases f with
      | zero => exact False.elim hHA
      | succ _ => exact fun x hx => hHA.2.2.2.1 x (Finset.mem_union_right _ hx)
    exact ⟨hFitB.1, hFitB.2, hTB, hOutIco, hkN, hHA, hCanon.2 (.next c₀') hMemNext⟩
  refine ⟨fun a hSh => let h := hFull a hSh; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩, ?_⟩
  rw [hQSW, simulateQ_bind]
  simp only [restrictAnsAt, simulateQ_spec_query, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_def, pure_bind]
  exact bind_congr fun ans => by rw [(hFull ans.1 ans.2).2.2.2.2.1, simulateQ_pure]

end RelocStepHelpers

section RelocMainEngines

local notation "RReg" => Fin (linkRegs rChain r_A)
local notation "RCfg" => RAMCfg (linkRegs rChain r_A)
local notation "RProg" => RAMProgram (linkRegs rChain r_A)
local notation "OOut" => OracleComp (unifSpec + specAnsAt spec_out ansOut)
local notation "cQB" => CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1))
local notation "simO" => simulateQ (restrictAnsAt (spec := spec_out) ansOut)
local notation "bSum" => ansBudgetSum bPrim ansG
local notation "simPG" => simulateQ (restrictAnsAt (spec := Prim + G) bSum)

set_option quotPrecheck false in
local notation "HFlat(" w ", " p₀ ", " T₀ ", " Q₀ ", " Sp₀ ", " bSz ", " post₀ ")" =>
  ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ bSum (fun s => ∀ x ∈ s, x < bSz) post₀

set_option quotPrecheck false in
local notation "CFlat(" w ", " qBufOK ", " p₀ ", " T₀ ")" =>
  ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ bSum

set_option quotPrecheck false in
local notation "stepPG(" w ", " T₀ ", " p₀ ")" =>
  ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀

set_option quotPrecheck false in
local notation "rwPG(" w ", " p₀ ", " T₀ ")" =>
  ramRunWithin (spec := Prim + G) w RAMMacros.none p₀ T₀

private theorem relocCall_preT_fit {w T₀ : ℕ} {p₀ : RAMProgram r₀} {c₀ : RAMCfg r₀}
    {len : Fin r₀} {instr : RAMInstr r₀}
    (hI : p₀[c₀.pc]? = some instr)
    (hPreCost : ramInstrPreCost w RAMMacros.none instr c₀.data.regs = 1 + wordsFor w (c₀.data.regs len))
    (hNotFault : RAMStep.fault ∉ supportAnsAt (spec := Prim + G) bSum (stepPG(w, T₀, p₀) c₀)) :
    c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
  by_contra hNP; apply hNotFault; unfold ramStepWithin
  simp [hI, hPreCost, show ¬ c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega,
    supportAnsAt]

/-- **Unified Generic CPS Execution Engine for `relocCallUnit2A` over `ramRunHaltsFlat`.** -/
theorem relocCallUnit2A_exec_cps
    (regOf : Fin r₀ → RReg) (hInj : Function.Injective regOf)
    (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk) (bankReg : RReg)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w T₀ Q₀ Sp₀ maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop} {p : RProg}
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_ext → RCfg → Prop)
    (Rel_final : Option (List Bool × RCfg) → β → Prop)
    (RHS : ℕ → σ_ext → RAMCfg r₀ → OOut β)
    (hw : 1 ≤ w) (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase) (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvBank : ∀ {tU qP qG wP cap0 cap1 : ℕ} {st : σ_ext} {c_L : RCfg},
      Inv_ext tU qP qG wP cap0 cap1 st c_L →
      (∃ (f' : ℕ) (c₀ : RAMCfg r₀), c₀.time = tU ∧ HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) f' qP qG wP c₀) →
      c_L.data.regs regZero = 0 ∧ c_L.data.regs bankReg = bankBase ∧ c_L.time + 12 ≤ maxTime)
    (hInvStep : ∀ {tU qP qG wP cap0 cap1 : ℕ} {st : σ_ext} {c₁ c₂ : RCfg},
      Inv_ext tU qP qG wP cap0 cap1 st c₁ →
      (∃ (f' : ℕ) (c₀' : RAMCfg r₀), c₀'.time = tU + 1 ∧ HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) f' qP qG wP c₀') →
      c₂.time ≤ c₁.time + 2 → c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : RReg, rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ regOf i) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext (tU + 1) qP qG wP cap0 cap1 st c₂)
    (hRHS_det : ∀ (f : ℕ) (st : σ_ext) (c₀ c₀' : RAMCfg r₀),
      (∀ a b c d, p₀[c₀.pc]? ≠ some (.query a b c d)) →
      stepPG(w, T₀, p₀) c₀ = pure (.next c₀') → RHS (f + 1) st c₀ = RHS f st c₀')
    (hRHS_rand : ∀ (f : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀) (_d s : Fin r₀)
        (c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀),
      (∀ a b c d', p₀[c₀.pc]? ≠ some (.query a b c d')) →
      stepPG(w, T₀, p₀) c₀ =
        ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl (c₀.data.regs s)) :
          OracleComp (unifSpec + (Prim + G)) (Fin (c₀.data.regs s + 1))) >>=
          fun v => pure (.next (c₀_next v))) →
      RHS (f + 1) st c₀ =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c₀.data.regs s)) :
          OOut (Fin (c₀.data.regs s + 1))) >>= fun v => RHS f st (c₀_next v)))
    (hHalt : ∀ (f tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (ptr len : Fin r₀) (outBits : List Bool)
        (c₀ c₀' : RAMCfg r₀) (c_ex : RCfg),
      p₀[c₀.pc]? = some (.halt ptr len) → stepPG(w, T₀, p₀) c₀ = pure (.halt outBits c₀') →
      RelocHaltHyp regOf bankBase bankSize exitPC w post₀ Inv_ext tU qP qG wP cap0 cap1 st outBits c₀' c_ex
        (cQB Rel_final cap0 cap1 (simO (ramExec (spec := spec_out) w p maxTime c_ex)) (RHS (f + 1) st c₀)))
    (hQuery : ∀ (f tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀) (c_q : RCfg)
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (qSum : (Prim + G).Domain) (rem : List Bool),
      RAMDataFits w c₀.data → (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) → c₀.time = tU →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ → c₀.queries + 1 ≤ Q₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      BitCodec.decode (α := (Prim + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (qSum, rem) →
      qBufOK (c₀.data.regs len) (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? = some qSum.isRight →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      simPG (stepPG(w, T₀, p₀) c₀) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + G) bSum) (.inr qSum) :
          OracleComp (unifSpec + specAnsAt (Prim + G) bSum)
            { a : (Prim + G).Range qSum // ShortAnsAt (Prim + G) bSum qSum a }) >>=
          fun ans => pure (.next (relocQNextCfg w c₀ ptr len outR outLen
            (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q'))))) →
      (∀ a : (Prim + G).Range qSum, ShortAnsAt (Prim + G) bSum qSum a →
        let bits := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits; let c₀' := relocQNextCfg w c₀ ptr len outR outLen bits
        Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) ∧ c₀'.time ≤ T₀ ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
        HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) f
          (if qSum.isRight then qP else qP + 1) (if qSum.isRight then qG + 1 else qG)
          (if qSum.isRight then wP else wP + (wordsFor w (c₀.data.regs len) + ws.length)) c₀' ∧
        CFlat(w, qBufOK, p₀, T₀) f c₀') →
      RelocQCfgHyp regOf bankBase bankSize qCallPC w Inv_ext tU qP qG wP cap0 cap1 st c₀ c_q ptr len outR k
        ((∀ (a : (Prim + G).Range qSum) (_ : ShortAnsAt (Prim + G) bSum qSum a)
            (st' : σ_ext) (cap0' cap1' : ℕ) (c_d : RCfg),
          let bits := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
          let dw := wordsFor w (c₀.data.regs len) + (packBits w bits).length
          RelocQDispHyp regOf bankBase bankSize basePC w maxTime p₀ c₀ outR outLen k bits c_d
            (Inv_ext (tU + 1 + dw) (if qSum.isRight then qP else qP + 1)
              (if qSum.isRight then qG + 1 else qG)
              (if qSum.isRight then wP else wP + dw) cap0' cap1' st')
            (cQB Rel_final cap0' cap1' (simO (ramExec (spec := spec_out) w p maxTime c_d))
              (RHS f st' (relocQNextCfg w c₀ ptr len outR outLen bits)))) →
        cQB Rel_final cap0 cap1 (simO (ramExec (spec := spec_out) w p maxTime c_q)) (RHS (f + 1) st c₀))) :
    ∀ (fuel qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀) (c_L : RCfg),
      RAMDataFits w c₀.data →
      HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) fuel qP qG wP c₀ →
      CFlat(w, qBufOK, p₀, T₀) fuel c₀ →
      c_L.pc = basePC + callOff2 p₀ c₀.pc →
      (∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext c₀.time qP qG wP cap0 cap1 st c_L →
      cQB Rel_final cap0 cap1 (simO (ramExec (spec := spec_out) w p maxTime c_L)) (RHS fuel st c₀) := by
  have hw0 : 0 < w := by omega
  let qSites := advQuerySitesAux 0 p₀; let hSites := advHaltSitesAux 0 p₀
  let qStubsBase := basePC + (p₀.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  obtain ⟨hPBodyQH, _⟩ := ProgAt.split_append hProg
  obtain ⟨hPBodyQ, hPHStubs0⟩ := ProgAt.split_append hPBodyQH
  obtain ⟨hPBody, hPQStubs0⟩ := ProgAt.split_append hPBodyQ
  have hPQStubs : ProgAt p qStubsBase (compileCallQStubsAuxA regOf bankBase bankSize qCallPC qStubsBase 0 qSites) := by
    simpa [qStubsBase, compileCallBodyAux2A_length, Nat.add_assoc] using hPQStubs0
  have hPHStubs : ProgAt p hStubsBase (compileCallHStubsAuxA regOf bankBase exitPC hStubsBase hSites) := by
    have hL : (compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ 0 0 p₀ ++
        compileCallQStubsAuxA regOf bankBase bankSize qCallPC qStubsBase 0 qSites).length =
        (p₀.map callInstrLen2).sum + 1 + 11 * qSites.length := by
      simp [compileCallBodyAux2A_length, compileCallQStubsAuxA_length]
    simpa [hL, hStubsBase, qStubsBase, Nat.add_assoc] using hPHStubs0
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hH _; exact False.elim hH
  | succ f ih =>
      intro qP qG wP cap0 cap1 st c₀ c_L hFits0 hH hCanon hpcL hRegs hMem hInv
      obtain ⟨hZ_L, hBk_L, hTime12⟩ := hInvBank hInv ⟨f + 1, c₀, rfl, hH⟩
      obtain ⟨hT0, hQ0, hSp0, hMem0, hPreQ, hStep⟩ := hH
      have hNotFault : RAMStep.fault ∉ supportAnsAt (spec := Prim + G) bSum (stepPG(w, T₀, p₀) c₀) :=
        fun hf => hStep .fault hf
      have hpc0_lt : c₀.pc < p₀.length := by
        by_contra hGe; apply hNotFault; unfold ramStepWithin
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt]
      have hp0_some : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hpc0_lt
      have hCallSucc : callOff2 p₀ (c₀.pc + 1) = callOff2 p₀ c₀.pc + callInstrLen2 p₀[c₀.pc] :=
        callOff2_succ p₀ hpc0_lt
      have hBodyAt := compileCallBodyAux2A_progAt regOf bankReg basePC qStubsBase hStubsBase
        faultPC p₀ basePC 0 0 0 p₀ hPBody c₀.pc hpc0_lt
      by_cases hDet : isDetRAMInstr p₀[c₀.pc] = true
      · have hCode : ProgAt p c_L.pc
            (relocDetCode regOf (some (regTmp1, bankReg)) p₀.length basePC faultPC (callOff2 p₀) p₀[c₀.pc]) := by
          rw [hpcL]; cases hI : p₀[c₀.pc] with
          | branch cnd _ => rw [hI] at hBodyAt; cases cnd <;> exact hBodyAt
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rw [hI] at hBodyAt; exact hBodyAt
          | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
        have hLenEq : (relocDetCode regOf (some (regTmp1, bankReg)) p₀.length basePC faultPC
            (callOff2 p₀) p₀[c₀.pc]).length = callInstrLen2 p₀[c₀.pc] := by
          cases hI : p₀[c₀.pc] with
          | branch cnd _ => cases cnd <;> rfl
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rfl
          | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
        have hLenLe := relocDetCode_length_le regOf (some (regTmp1, bankReg)) p₀.length basePC faultPC (callOff2 p₀) _ hDet
        simp only [Option.isSome_some, ↓reduceIte] at hLenLe
        have hNotQ : ∀ a b c d, p₀[c₀.pc]? ≠ some (.query a b c d) := fun _ _ _ _ h => by
          rw [hp0_some] at h; rw [Option.some.inj h] at hDet; simp [isDetRAMInstr] at hDet
        have hStepNext : ∀ c', stepPG(w, T₀, p₀) c₀ = pure (.next c') →
            HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) f qP qG wP c' := fun c' hS => by
          have hH' := hStep (.next c') (by rw [hS]; exact mem_supportAnsAt_pure_f _ _)
          dsimp only at hH'; rw [hp0_some] at hH'
          cases hI : p₀[c₀.pc] <;> simp [hI, isDetRAMInstr] at hDet hH' ⊢; all_goals exact hH'
        obtain ⟨c₀', c_L', hSW, d0, dL, hpcL', hTimeL', hT0', _, hQL', hRegs', hFrR', hMem', hMemO', hTc'⟩ :=
          relocDetStep_dnq (G := Prim + G) (maxTime_L := maxTime) regOf hInj (some (regTmp1, bankReg)) (callOff2 p₀)
            hp0_some hDet hCode hpcL (by rw [hLenEq]; exact hCallSucc) hRegs hMem
            (fun _ hp => by cases hp; exact hBk_L) (fun _ i hp => by cases hp; exact hNotSys i 16 (by decide))
            (fun h => by cases h) hEndBank (by omega)
            (fun hF => hNotFault (by rw [hF]; exact mem_supportAnsAt_pure_f _ _))
            (fun c' hS => by rcases f with _ | _; exact False.elim (hStepNext c' hS); exact (hStepNext c' hS).2.2.2.1)
            (fun c' hS => pc_lt_length_of_ramRunHaltsAt (Prim + G) (ramRunHaltsFlat_to_at (hStepNext c' hS)))
        rw [dL.ramExec_eq (spec := spec_out), hRHS_det f st c₀ c₀' hNotQ hSW]
        exact ih qP qG wP cap0 cap1 st c₀' c_L' (d0.preserves_ramDataFits hFits0) (hStepNext c₀' hSW)
          (hCanon.2 (.next c₀') (by rw [hSW]; exact mem_supportAnsAt_pure_f _ _)) hpcL' hRegs' hMem'
          (hT0' ▸ hInvStep hInv ⟨f, c₀', hT0', hStepNext c₀' hSW⟩ (by omega) hQL' hTc'
            (fun rg hnT hrg => hFrR' rg hrg (fun _ hp => by cases hp; exact hnT)) hMemO')
      cases hInstr : p₀[c₀.pc] with
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
          simp [hInstr, isDetRAMInstr] at hDet
      | «macro» _ _ _ _ _ =>
          rw [hInstr] at hp0_some; exfalso; apply hNotFault
          unfold ramStepWithin ramStep; rw [hp0_some]; dsimp; split_ifs <;> simp [RAMMacros.none, supportAnsAt]
      | rand d s =>
          rw [hInstr] at hBodyAt hp0_some hCallSucc
          exact relocCallUnit2A_rand_step (regOf := regOf) (bankBase := bankBase) (bankSize := bankSize)
            (basePC := basePC) (p₀ := p₀) hInj Inv_ext Rel_final RHS hInvStep hRHS_rand hp0_some
            (by rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2A])) (by simpa [callInstrLen2] using hCallSucc)
            hNotFault (fun st' hst' => by
              have hS := hStep st' hst'
              cases st' with | fault => exact hS | halt _ _ => trivial | next _ => simpa [hp0_some] using hS)
            hFits0 hCanon hpcL hRegs hMem hInv hTime12 (ih qP qG wP cap0 cap1 st)
      | halt ptr len =>
          rw [hInstr] at hBodyAt hp0_some
          obtain ⟨m, hm, hOutJump, hSiteEq⟩ := hBodyAt; simp only [Nat.zero_add] at hOutJump hSiteEq
          have hPreT := relocCall_preT_fit (len := len) hp0_some rfl hNotFault
          have hFitH : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
            by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
            simp [hp0_some, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, hNF, supportAnsAt]
          let outBits := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
          let c₀' : RAMCfg r₀ := RAMCfg.mk c₀.pc c₀.data (c₀.time + 1 + wordsFor w (c₀.data.regs len))
            c₀.queries (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
          have hSW : stepPG(w, T₀, p₀) c₀ = pure (.halt outBits c₀') := by
            unfold ramStepWithin ramStep
            simp [hp0_some, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega,
              hFitH, outBits, c₀', Nat.add_assoc]
          have hHaltStep := hStep (.halt outBits c₀') (by rw [hSW]; exact mem_supportAnsAt_pure_f _ _)
          have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
            fun x hx => hHaltStep.2.2.2.1 x (Finset.mem_union_right _ hx)
          have hOutLen : outBits.length = c₀.data.regs len := unpackWords_length hw0 _ _ _
          have hStubM := compileCallHStubsAuxA_progAt regOf bankBase exitPC hStubsBase hSites hPHStubs m hm
          rw [hSiteEq] at hStubM
          let c_j := RAMCfg.mk (hStubsBase + 5 * m) c_L.data (c_L.time + 1) c_L.queries c_L.touched
          have eJ : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_j :=
            exec_jump c_L (by rw [hpcL]; exact hOutJump 0 (by simp)) (by omega)
          obtain ⟨c_ex, eStub, hpcE, hmemE, hqE, htcE, htE, hAPE, hALE, hFrE⟩ :=
            exec_callHStubA (spec := spec_out) (maxTime := maxTime) regOf hNotSys hStubM
              hBankFit hEndBank c_j rfl hZ_L (relocCall_ptrLt hw0 hRegs hIco) (by dsimp [c_j]; omega)
          obtain ⟨hBankEndE, hUnpE⟩ := relocCall_stub_buf regOf hw0 hRegs hMem hIco hmemE hAPE hALE
          have hALE' : c_ex.data.regs regALen = outBits.length := by rw [hALE, hRegs len, hOutLen]
          rw [hALE'] at hBankEndE hUnpE; rw [eJ.trans eStub]
          exact hHalt f c₀.time qP qG wP cap0 cap1 st ptr len outBits c₀ c₀' c_ex hp0_some hSW
            (by rw [hOutLen]; exact hHaltStep.2.2.2.2) hpcE hALE' (by rw [hAPE]; split_ifs <;> omega) hBankEndE hUnpE
            (fun i => (hFrE (regOf i) (hNotSys i 10 (by decide)) (hNotSys i 11 (by decide))).trans (hRegs i))
            (fun u hu => by rw [hmemE]; exact hMem u hu)
            ⟨c_L, hInv, by dsimp [c_j] at htE; omega, hqE, htcE, hmemE, hFrE⟩
      | query ptr len outR outLen =>
          rw [hInstr] at hBodyAt hp0_some
          obtain ⟨k, hk, hOutJump, hSiteEq⟩ := hBodyAt; simp only [Nat.zero_add] at hOutJump hSiteEq
          unfold ramQueryPreOK at hPreQ; rw [hp0_some] at hPreQ; obtain ⟨hQA, _, hMemPre⟩ := hPreQ
          have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
            fun x hx => hMemPre x (Finset.mem_union_right _ hx)
          have hPreT := relocCall_preT_fit (len := len) hp0_some rfl hNotFault
          have hFitQ : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
            by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
            simp [hp0_some, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, hNF, supportAnsAt]
          rcases hDec : BitCodec.decode (α := (Prim + G).Domain)
              (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with _ | ⟨qSum, rem⟩
          · exfalso; apply hNotFault; unfold ramStepWithin ramStep
            simp [hp0_some, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, hFitQ, hDec, supportAnsAt]
          · have hStubK := compileCallQStubsAuxA_progAt regOf bankBase bankSize qCallPC qStubsBase 0 qSites hPQStubs k hk
            simp only [Nat.zero_add] at hStubK; rw [hSiteEq] at hStubK
            let c_j := RAMCfg.mk (qStubsBase + 11 * k) c_L.data (c_L.time + 1) c_L.queries c_L.touched
            have eJ : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_j :=
              exec_jump c_L (by rw [hpcL]; exact hOutJump 0 (by simp)) (by omega)
            obtain ⟨c_q, eStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRTQ, hFrQ⟩ :=
              exec_callQStubA (spec := spec_out) (maxTime := maxTime) regOf hNotSys hStubK hBankFit hBankSzFit hEndBank
                (lt_trans hk hSitesLt) c_j rfl hZ_L (relocCall_ptrLt hw0 hRegs hIco) (by dsimp [c_j]; omega)
            obtain ⟨hQEnd, hUnpQ⟩ := relocCall_stub_buf regOf hw0 hRegs hMem hIco hmemQ hAPQ hALQ
            have hQBuf := by have hC0 := hCanon.1; rw [hp0_some] at hC0; exact hC0 hPreT
            have hQHead : (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? = some qSum.isRight := by
              generalize unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) = bs at hDec ⊢
              cases bs with | nil => simp [BitCodec.decode] at hDec | cons b tl => cases b <;> cases qSum <;> simp [BitCodec.decode] at hDec ⊢
            obtain ⟨hAnsProps, hSimStep⟩ :=
              relocCallUnit2A_query_ansProps (Prim := Prim) (G := G) (bPrim := bPrim) (ansG := ansG)
                (bankSize := bankSize) (post₀ := post₀) (qBufOK := qBufOK) hp0_some hPreT hFitQ hDec
                (fun st' hst' => by
                  have hS := hStep st' hst'
                  cases st' with
                  | fault => exact hS | halt _ _ => trivial
                  | next _ => dsimp only at hS ⊢; simp only [hp0_some, hQHead] at hS; cases qSum <;> simpa [Sum.isRight] using hS)
                hCanon
            rw [eJ.trans eStub]
            refine hQuery f c₀.time qP qG wP cap0 cap1 st c₀ c_q ptr len outR outLen k hk qSum rem
              hFits0 hSiteEq hp0_some rfl hPreT hQA hFitQ hDec hQBuf hQHead hIco hSimStep hAnsProps
              hpcQ ((hFrQ regZero (by fsp_nm)).trans hZ_L) (by rw [hALQ, hRegs len])
              (by rw [hAPQ]; split_ifs <;> omega) hQEnd hUnpQ (by rw [hAOQ, hRegs outR]) hRTQ
              (fun i => (hFrQ (regOf i) (by simp [hNotSys i 10 (by decide), hNotSys i 11 (by decide),
                hNotSys i 12 (by decide), hNotSys i 13 (by decide), hNotSys i 16 (by decide)])).trans (hRegs i))
              (fun u hu => by rw [hmemQ]; exact hMem u hu)
              ⟨c_L, hInv, by dsimp [c_j] at htQ; omega, hqQ, htcQ, hmemQ, hFrQ⟩
              fun a hSh st' cap0' cap1' c_d hpcD hOLD hRTD hRegsD hMemD hTimeD hInvAfter => ?_
            have hP := hAnsProps a hSh
            obtain ⟨c_after, eDisp, hFits', hpcA, hmemA, hqA, htcA, htA, hOutLenA, hFrA, hRegsA, hMemA⟩ :=
              relocCallDisp2A_step_after (spec := spec_out) regOf hInj hNotSys bankReg bankBase bankSize basePC
                qCallPC exitPC faultPC p₀ hProg hk hSiteEq hSitesLt hFits0 hP.1 hpcD hOLD hRTD hRegsD hMemD hTimeD
            rw [eDisp]
            have hInvA := hInvAfter c_after hpcA hmemA hqA htcA htA hOutLenA hFrA
            rw [← (show (relocQNextCfg w c₀ ptr len outR outLen (BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q'))).time =
              c₀.time + 1 + (wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q'))).length) by dsimp [relocQNextCfg]; omega)] at hInvA
            exact ih _ _ _ cap0' cap1' st' _ c_after hFits' hP.2.2.2.2.1 hP.2.2.2.2.2 hpcA hRegsA hMemA hInvA

/-- Shared curried query-site preconditions for `relocCallUnit2A_exec_foldQB` (reducible). -/
abbrev RelocQPre {w T₀ Q₀ bankSize : ℕ} (p₀ : RAMProgram r₀) (qBufOK : ℕ → List Bool → Prop)
    (tU : ℕ) (c₀ : RAMCfg r₀) (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
    (qSum : (Prim + G).Domain) (rem : List Bool) (Goal : Prop) : Prop :=
  RAMDataFits w c₀.data → (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
  p₀[c₀.pc]? = some (.query ptr len outR outLen) → c₀.time = tU →
  c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ → c₀.queries + 1 ≤ Q₀ →
  BitCodec.decode (α := (Prim + G).Domain) (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
    some (qSum, rem) →
  qBufOK (c₀.data.regs len) (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
  (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) → Goal

/-- **CPS + Query-Bounded Execution Engine for `relocCallUnit2A` over `ramRunHaltsFlat`:**
specialization of `relocCallUnit2A_exec_cps` to `foldSub`. -/
theorem relocCallUnit2A_exec_foldQB
    (regOf : Fin r₀ → RReg) (hInj : Function.Injective regOf)
    (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk) (bankReg : RReg)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w T₀ Q₀ Sp₀ maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop} {p : RProg}
    (simPrim : (pq : Prim.Domain) → OOut { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext → OOut β) → OOut β))
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_ext → RCfg → Prop)
    (Rel_final : Option (List Bool × RCfg) → β → Prop)
    (K_cont : List Bool → RAMCfg r₀ → σ_ext → OOut β) (K_none : σ_ext → OOut β)
    (hw : 1 ≤ w) (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase) (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvBank : ∀ {tU qP qG wP cap0 cap1 : ℕ} {st : σ_ext} {c_L : RCfg},
      Inv_ext tU qP qG wP cap0 cap1 st c_L →
      (∃ (f' : ℕ) (c₀ : RAMCfg r₀), c₀.time = tU ∧ HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) f' qP qG wP c₀) →
      c_L.data.regs regZero = 0 ∧ c_L.data.regs bankReg = bankBase ∧ c_L.time + 12 ≤ maxTime)
    (hInvStep : ∀ {tU qP qG wP cap0 cap1 : ℕ} {st : σ_ext} {c₁ c₂ : RCfg},
      Inv_ext tU qP qG wP cap0 cap1 st c₁ → c₂.time ≤ c₁.time + 2 → c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : RReg, rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ regOf i) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext (tU + 1) qP qG wP cap0 cap1 st c₂)
    (hQueryPrim : ∀ (tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀) (c_q : RCfg)
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (pq : Prim.Domain) (rem : List Bool)
        (K_after : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } → OOut β),
      RelocQPre (Prim := Prim) (G := G) (w := w) (T₀ := T₀) (Q₀ := Q₀) (bankSize := bankSize)
        p₀ qBufOK tU c₀ ptr len outR outLen k hk (.inl pq) rem
        ((∀ ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a },
          let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
          let ws := packBits w bits
          c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧ Fits w bits.length ∧
          (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
          ∃ f', HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) f' (qP + 1) qG
            (wP + (wordsFor w (c₀.data.regs len) + ws.length)) (relocQNextCfg w c₀ ptr len outR outLen bits)) →
        RelocQCfgHyp regOf bankBase bankSize qCallPC w Inv_ext tU qP qG wP cap0 cap1 st c₀ c_q ptr len outR k
          ((∀ (ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a }) (c_d : RCfg),
            let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
            let dw := wordsFor w (c₀.data.regs len) + (packBits w bits).length
            RelocQDispHyp regOf bankBase bankSize basePC w maxTime p₀ c₀ outR outLen k bits c_d
              (Inv_ext (tU + 1 + dw) (qP + 1) qG (wP + dw) (cap0 - 1) cap1 st)
              (cQB Rel_final (cap0 - 1) cap1 (simO (ramExec (spec := spec_out) w p maxTime c_d)) (K_after ans))) →
          cQB Rel_final cap0 cap1 (simO (ramExec (spec := spec_out) w p maxTime c_q)) (simPrim pq >>= K_after))))
    (hQueryGame : ∀ (tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀) (c_q : RCfg)
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (gq : G.Domain) (rem : List Bool)
        (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext → OOut β),
      RelocQPre (Prim := Prim) (G := G) (w := w) (T₀ := T₀) (Q₀ := Q₀) (bankSize := bankSize)
        p₀ qBufOK tU c₀ ptr len outR outLen k hk (.inr gq) rem
        ((∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
          let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
          let ws := packBits w bits
          c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧ Fits w bits.length ∧
          (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
          ∃ f', HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) f' qP (qG + 1) wP
            (relocQNextCfg w c₀ ptr len outR outLen bits)) →
        RelocQCfgHyp regOf bankBase bankSize qCallPC w Inv_ext tU qP qG wP cap0 cap1 st c₀ c_q ptr len outR k
          ((∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a }) (st' : σ_ext) (cap0' cap1' : ℕ) (c_d : RCfg),
            let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
            let dt := 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
            RelocQDispHyp regOf bankBase bankSize basePC w maxTime p₀ c₀ outR outLen k bits c_d
              (Inv_ext (tU + dt) qP (qG + 1) wP cap0' cap1' st')
              (cQB Rel_final cap0' cap1' (simO (ramExec (spec := spec_out) w p maxTime c_d)) (K_after ans st'))) →
          cQB Rel_final cap0 cap1 (simO (ramExec (spec := spec_out) w p maxTime c_q)) (stepGame gq st K_after))))
    (hHalt : ∀ (tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (outBits : List Bool) (c₀' : RAMCfg r₀) (c_ex : RCfg),
      RelocHaltHyp regOf bankBase bankSize exitPC w post₀ Inv_ext tU qP qG wP cap0 cap1 st outBits c₀' c_ex
        (cQB Rel_final cap0 cap1 (simO (ramExec (spec := spec_out) w p maxTime c_ex)) (K_cont outBits c₀' st))) :
    ∀ (fuel qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀) (c_L : RCfg),
      RAMDataFits w c₀.data →
      HFlat(w, p₀, T₀, Q₀, Sp₀, bankSize, post₀) fuel qP qG wP c₀ →
      CFlat(w, qBufOK, p₀, T₀) fuel c₀ →
      c_L.pc = basePC + callOff2 p₀ c₀.pc →
      (∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext c₀.time qP qG wP cap0 cap1 st c_L →
      cQB Rel_final cap0 cap1 (simO (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub simPrim stepGame
          (fun res st' => match res with | some (out, c₀') => K_cont out c₀' st' | none => K_none st')
          (simPG (rwPG(w, p₀, T₀) fuel c₀)) st) := by
  have hRwSim : ∀ f c₀, simPG (rwPG(w, p₀, T₀) (f + 1) c₀) =
      (simPG (stepPG(w, T₀, p₀) c₀) >>= fun st' =>
        match st' with | .next c' => simPG (rwPG(w, p₀, T₀) f c') | .halt out c' => pure (some (out, c')) | .fault => pure none) :=
    fun f c₀ => by rw [ramRunWithin, simulateQ_bind]; exact bind_congr fun st' => by cases st' <;> simp
  exact relocCallUnit2A_exec_cps (Prim := Prim) (G := G) (spec_out := spec_out) (bPrim := bPrim)
    (ansG := ansG) (ansOut := ansOut) (clsP := clsP) regOf hInj hNotSys bankReg bankBase bankSize
    basePC qCallPC exitPC faultPC p₀ Inv_ext Rel_final
    (fun f st c₀ => foldSub simPrim stepGame
      (fun res st' => match res with | some (out, c₀') => K_cont out c₀' st' | none => K_none st')
      (simPG (rwPG(w, p₀, T₀) f c₀)) st)
    hw hEndBank hBankFit hBankSzFit hSitesLt hProg hInvBank (fun hI _ => hInvStep hI)
    (fun f st c₀ c₀' _ hSW => by rw [hRwSim, hSW, simulateQ_pure, foldSub_bind, foldSub_pure])
    (fun f st c₀ d s c₀_next _ hSW => by
      rw [hRwSim, hSW, simulateQ_bind, foldSub_bind]
      simp only [restrictAnsAt, simulateQ_spec_query, simulateQ_pure, foldSub_bind, foldSub_pure]; rfl)
    (fun f tU qP qG wP cap0 cap1 st _ _ outBits c₀ c₀' c_ex _ hSW hP hpcE hALE hAPlo hAPhi
        hUnpE hRE hME hPre => by
      rw [hRwSim, hSW, simulateQ_pure, foldSub_bind, foldSub_pure]
      exact hHalt tU qP qG wP cap0 cap1 st outBits c₀' c_ex hP hpcE hALE hAPlo hAPhi hUnpE hRE hME hPre)
    (fun f tU qP qG wP cap0 cap1 st c₀ c_q ptr len outR outLen k hk qSum rem hF0 hSite hp0 hTm
        hPreT hQA _ hDec hQB _ hIco hSim hAP hpcQ hZq hALQ hAPlo hAPhi hUnpQ hAOQ hRTQ hRQ hMQ hPre hIH => by
      rw [hRwSim, hSim, foldSub_bind]
      cases qSum with
      | inl pq =>
          change cQB _ _ _ _ (simPrim pq >>= fun ans => _)
          exact hQueryPrim tU qP qG wP cap0 cap1 st c₀ c_q ptr len outR outLen k hk pq rem _
            hF0 hSite hp0 hTm hPreT hQA hDec hQB hIco
            (fun ans => let h := hAP ans.1 ((shortAnsAt_sum_inl_iff bPrim ansG pq ans.1).2 ans.2)
              ⟨h.2.2.1, h.1, h.2.2.2.1, f, h.2.2.2.2.1⟩)
            hpcQ hZq hALQ hAPlo hAPhi hUnpQ hAOQ hRTQ hRQ hMQ hPre
            fun ans c_d => hIH ans.1 ((shortAnsAt_sum_inl_iff bPrim ansG pq ans.1).2 ans.2) st (cap0 - 1) cap1 c_d
      | inr gq =>
          change cQB _ _ _ _ (stepGame gq st fun ans st' => _)
          exact hQueryGame tU qP qG wP cap0 cap1 st c₀ c_q ptr len outR outLen k hk gq rem _
            hF0 hSite hp0 hTm hPreT hQA hDec hQB hIco
            (fun ans => let h := hAP ans.1 ((shortAnsAt_sum_inr_iff bPrim ansG gq ans.1).2 ans.2)
              ⟨h.2.2.1, h.1, h.2.2.2.1, f, h.2.2.2.2.1⟩)
            hpcQ hZq hALQ hAPlo hAPhi hUnpQ hAOQ hRTQ hRQ hMQ hPre
            fun ans st' cap0' cap1' c_d h1 h2 h3 h4 h5 h6 hI =>
              hIH ans.1 ((shortAnsAt_sum_inr_iff bPrim ansG gq ans.1).2 ans.2) st' cap0' cap1' c_d h1 h2 h3 h4 h5 h6
                (fun cA a1 a2 a3 a4 a5 a6 a7 => by simpa only [Sum.isRight, ↓reduceIte, Nat.add_assoc] using hI cA a1 a2 a3 a4 a5 a6 a7))

end RelocMainEngines

end RelocExec

end RelocCallUnit2A

/-! ## §3. 1-Caller Hybrid `MPrimGA` Call Shim (`flatHybCallCode`) & `FlatHybMPrimEnv` -/

section FlatHybCallShim

/-- `68`-instruction hybrid `MPrimGA` call/return shim (`primRetOff = 34` for both `isCoin = false`
and `isCoin = true`), using low-`fA` save register `fcHybSaveOut`. -/
@[expose] def flatHybCallCode {r_A : ℕ} (isCoin : Bool) (w afterDPC primCallPC retPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  if isCoin then
    [ .copy fcHybSaveOut regAOut, .const (regHubWrap hrChain) 0, .const regAOut (hubBuf2Addr w),
      .const regTmp1 (hubBuf1Addr w), .store regTmp1 regZero,
      .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (hubBuf1Addr w + 1) ] ++
    wordShiftRight1PackCode (primCallPC + 8) ++
    [ .bin .add regSrcB regSrcB regW, .jump (afterDPC + 45),
      .const regOutPtr (hubBuf2Addr w + 1), .bin .sub regOutLen regOutLen regW,
      .copy regStage fcHybSaveOut, .copy regAOut fcHybSaveOut,
      .const fcHybSaveOut 0, .const regPaused 0 ] ++
    wordShiftLeft1Code (primCallPC + 40) ++
    [ .copy regOutLen regSrcB, .jump retPC ]
  else
    [ .copy fcHybSaveOut regAOut, .const (regHubWrap hrChain) 0, .const regAOut (hubBuf2Addr w),
      .const regTmp1 (hubBuf1Addr w), .store regTmp1 regZero,
      .const regOutPtr (hubBuf1Addr w + 1), .bin .add regSrcB regALen regW,
      .bin .sub regALen regALen regOne, .bin .div regALen regALen regW,
      .bin .add regALen regALen regOne, .copy regStage regAPtr ] ++
    copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 11) ++
    [ .jump (afterDPC + 45) ] ++ List.replicate 14 (.const regTmp1 0) ++
    [ .bin .sub regOutLen regOutLen regW, .const regStage (hubBuf2Addr w + 1),
      .copy regOutPtr fcHybSaveOut, .copy regAOut fcHybSaveOut, .const fcHybSaveOut 0,
      .bin .sub regALen regOutLen regOne, .bin .div regALen regALen regW,
      .bin .add regALen regALen regOne ] ++
    copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 42) ++
    [ .jump retPC ] ++ List.replicate 17 (.const regTmp1 0)

@[simp] theorem flatHybCallCode_length {r_A : ℕ} (isCoin : Bool) (w afterDPC primCallPC retPC : ℕ) :
    (flatHybCallCode (r_A := r_A) isCoin w afterDPC primCallPC retPC).length = 68 := by
  cases isCoin <;>
    simp [flatHybCallCode, wordShiftRight1PackCode_length, wordShiftLeft1Code_length, copyWordsCode_length]

private theorem progAllowed_replicate_const_f {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {rg : Fin r} (hRg : regOK rg = true) (v : ℕ) :
    ∀ k : ℕ, ProgAllowed regOK tgtOK (List.replicate k (.const rg v))
  | 0 => progAllowed_nil _ _
  | k + 1 => progAllowed_cons.2 ⟨by simp [InstrAllowed, hRg], progAllowed_replicate_const_f hRg v k⟩

private theorem progSmallC_replicate_const_f {r : ℕ} {rg : Fin r} (hRg : RegSmall rg = true)
    {v : ℕ} (hv : v < immCapC) :
    ∀ k : ℕ, ProgSmallC (List.replicate k (RAMInstr.const rg v))
  | 0 => by simp [ProgSmallC]
  | k + 1 => by
      simpa only [List.replicate_succ, List.singleton_append] using
        progSmallC_append (by simp [ProgSmallC, InstrSmallC, hRg, hv] : ProgSmallC ([RAMInstr.const rg v] : RAMProgram r))
          (progSmallC_replicate_const_f hRg hv k)

theorem flatHybCallCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (isCoin : Bool) (w afterDPC primCallPC retPC : ℕ)
    (hAfter45 : tgtOK (afterDPC + 45)) (hRet : tgtOK retPC)
    (hIn : ∀ t, primCallPC ≤ t → t ≤ primCallPC + 68 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatHybCallCode isCoin w afterDPC primCallPC retPC) := by
  have pSO : isProtectedCapReg (fcHybSaveOut (r_A := r_A)) = false := not_isProtectedCapReg_flatCtrl 0 (by decide)
  have pHW : isProtectedCapReg (regHubWrap (r_A := flatRShift + r_A) hrChain) = false := by simp [regHubWrap, not_isProtectedCapReg_fR]
  cases isCoin with
  | true =>
      dsimp only [flatHybCallCode]; simp only [↓reduceIte]
      exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (by simp [ProgAllowed, InstrAllowed, pSO, pHW, not_isProtectedCapReg_sys])
        (wordShiftRight1PackCode_progAllowed (primCallPC + 8) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))))
        (by simp [ProgAllowed, InstrAllowed, pSO, not_isProtectedCapReg_sys, hAfter45]))
        (wordShiftLeft1Code_progAllowed (primCallPC + 40) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))))
        (by simp [ProgAllowed, InstrAllowed, not_isProtectedCapReg_sys, hRet])
  | false =>
      dsimp only [flatHybCallCode]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hCW : ∀ pc, primCallPC ≤ pc → pc + 8 ≤ primCallPC + 68 →
          ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
            (copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 pc) := fun pc h1 h2 => by
        simp [copyWordsCode, ProgAllowed, InstrAllowed, not_isProtectedCapReg_sys, hIn (pc + 1) (by omega) (by omega), hIn (pc + 8) (by omega) (by omega)]
      exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append (progAllowed_append (progAllowed_append
          (by simp [ProgAllowed, InstrAllowed, pSO, pHW, not_isProtectedCapReg_sys])
          (hCW (primCallPC + 11) (by omega) (by omega)))
          (by simp [ProgAllowed, InstrAllowed, hAfter45]))
          (progAllowed_replicate_const_f (by simp [not_isProtectedCapReg_sys]) 0 14))
          (by simp [ProgAllowed, InstrAllowed, pSO, not_isProtectedCapReg_sys]))
          (hCW (primCallPC + 42) (by omega) (by omega)))
          (by simp [ProgAllowed, InstrAllowed, hRet]))
          (progAllowed_replicate_const_f (by simp [not_isProtectedCapReg_sys]) 0 17)

theorem flatHybCallCode_progSmallC {r_A w slotWords afterDPC primCallPC retPC : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool)
    (hAfter45 : afterDPC + 45 < immCapC) (hEnd : primCallPC + 70 < immCapC) (hRet : retPC < immCapC) :
    ProgSmallC (flatHybCallCode (r_A := r_A) isCoin w afterDPC primCallPC retPC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hb1 : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hb1p : hubBuf1Addr w + 1 < immCapC := by have := G_geom.bank_lt_immCap (k := 13) (by decide); unfold hubBuf1Addr; omega
  have hb2 : hubBuf2Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hb2p : hubBuf2Addr w + 1 < immCapC := by have := G_geom.bank_lt_immCap (k := 14) (by decide); unfold hubBuf2Addr; omega
  have rsSO : RegSmall (fcHybSaveOut (r_A := r_A)) = true := regSmall_flatCtrl 0 (by decide)
  have rsHW : RegSmall (regHubWrap (r_A := flatRShift + r_A) hrChain) = true := regSmall_fR_chain _
  cases isCoin with
  | true =>
      dsimp only [flatHybCallCode]; simp only [↓reduceIte]
      exact progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, rsHW, c0, hb2, hb1, hb1p])
        (wordShiftRight1PackCode_progSmallC (basePC := primCallPC + 8) (by omega)))
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, c0, hb2p, hAfter45]))
        (wordShiftLeft1Code_progSmallC (basePC := primCallPC + 40) (by omega)))
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hRet])
  | false =>
      dsimp only [flatHybCallCode]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hCW : ∀ pc, pc + 9 < immCapC →
          ProgSmallC (copyWordsCode (r := linkRegs rChain (flatRShift + r_A)) regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 pc) :=
        fun pc hpc => copyWordsCode_progSmallC _ _ _ _ _ _ _ pc (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) hpc
      exact progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
        (progSmallC_append (progSmallC_append (progSmallC_append
          (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, rsHW, c0, hb2, hb1, hb1p])
          (hCW (primCallPC + 11) (by omega)))
          (by simp [ProgSmallC, InstrSmallC, hAfter45]))
          (progSmallC_replicate_const_f (regSmall_sys _) c0 14))
          (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, c0, hb2p]))
          (hCW (primCallPC + 42) (by omega)))
          (by simp [ProgSmallC, InstrSmallC, hRet]))
          (progSmallC_replicate_const_f (regSmall_sys _) c0 17)

/-- Postcondition of `FlatHybMPrimEnv.exec_mprim` (reducible). -/
abbrev FlatHybEndPost {r_A : ℕ} (w callerID retPC : ℕ)
    (c c_end : RAMCfg (linkRegs rChain (flatRShift + r_A))) (bits : List Bool) : Prop :=
  GlobalStateInv w c_end ∧ c_end.pc = retPC ∧ c_end.data.regs regOutLen = bits.length ∧
  c_end.data.regs regAOut = c.data.regs regAOut ∧ c_end.data.regs fcHybSaveOut = 0 ∧
  c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
  (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), IsHubSavedReg hrChain 0 rg →
    rg ≠ fcHybSaveOut → c_end.data.regs rg = c.data.regs rg) ∧
  (∀ j (hj : j < (packBits w bits).length),
    c_end.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
  (∀ x, (x < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ x) →
    (x < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ x) →
    c_end.data.mem x = c.data.mem x) ∧
  c_end.queries = c.queries + 1 ∧
  c_end.time ≤ c.time + 62 + 2 * (callerID + 1) +
    12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length

/-- Shared `simMPrim` oracle-embedding query wrapper for `flatHybMPrimEnv_{adv,coin}`. -/
abbrev flatHybSimMPrim {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ}
    (qEmbed : (MPrimGA ℓ Pt).Domain → spec_out.Domain)
    (toMP : ∀ pq, spec_out.Range (qEmbed pq) → (MPrimGA ℓ Pt).Range pq)
    (hShort : ∀ pq a, ShortAnsAt spec_out ansOut (qEmbed pq) a →
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq (toMP pq a))
    (pq : (MPrimGA ℓ Pt).Domain) :
    OracleComp (unifSpec + specAnsAt spec_out ansOut)
      { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } :=
  (fun ans : { a : spec_out.Range (qEmbed pq) // ShortAnsAt spec_out ansOut (qEmbed pq) a } =>
    ⟨toMP pq ans.1, hShort pq ans.1 ans.2⟩) <$>
    (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inr (qEmbed pq)) :
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : spec_out.Range (qEmbed pq) // ShortAnsAt spec_out ansOut (qEmbed pq) a })

/-- Shared `exec_mprim` statement for `FlatHybMPrimEnv` and `flatHyb_{adv,coin}_exec`. -/
abbrev FlatHybExecProp {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιOut : Type} (spec_out : OracleSpec ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    (isCoin : Bool)
    (simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }) :
    Prop :=
  ∀ {ιG : Type} {G_other : OracleSpec ιG}
    [BitCodec G_other.Domain] [BitCodec (Σ q : G_other.Domain, G_other.Range q)]
    {r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (_G_geom : BankGeom w slotWords) (_hMode : ModeSpec mode spec_out w clsP)
    (hCaller : callerID < retTargets.length) (_hRetTarget : retTargets[callerID]'hCaller = primCallPC + 34)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) retTargets faultPC p)
    (_hProgCall : ProgAt p primCallPC (flatHybCallCode isCoin w (dPC + queryDispatchLen mode) primCallPC retPC))
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool) (c : RAMCfg (linkRegs rChain (flatRShift + r_A))),
    GlobalStateInv w c → c.pc = primCallPC → c.data.regs (regHubCaller hrChain) = callerID →
    0 < c.data.regs (capReg 0) → c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w →
    Fits w (w + c.data.regs regALen) → 1 + wordsFor w (c.data.regs regALen) ≤ bankSz w →
    BitCodec.decode (α := (MPrimGA ℓ Pt + G_other).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem) →
    (∀ a : (MPrimGA ℓ Pt).Range pq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode (⟨.inl pq, a⟩ :
        Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w ∧
      c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
        12 * (packBits w bits).length ≤ maxTime) →
    c.time + 45 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime →
    ∃ nextC : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain (flatRShift + r_A)),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c) =
        (simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
        FlatHybEndPost w callerID retPC c (nextC ans)
          (BitCodec.encode (⟨.inl pq, ans.1⟩ :
            Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q'))

/-- Unified polymorphic hybrid `MPrimGA ℓ Pt` call environment over `spec_out`. -/
structure FlatHybMPrimEnv {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιOut : Type} (spec_out : OracleSpec ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode)
    (clsP : Fin 4 → spec_out.Domain → Bool) where
  isCoin : Bool
  simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
    OracleComp (unifSpec + specAnsAt spec_out ansOut)
      { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }
  hSimQB : ∀ {β : Type} (pq : (MPrimGA ℓ Pt).Domain)
      (K : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
      (cap0 cap1 : ℕ),
    IsQueryBoundP (simMPrim pq >>= K) (fun q => liftPred (clsP 0) q = true) cap0 →
    IsQueryBoundP (simMPrim pq >>= K) (fun q => liftPred (clsP 1) q = true) cap1 →
    0 < cap0 ∧
    ∀ a, IsQueryBoundP (K a) (fun q => liftPred (clsP 0) q = true) (cap0 - 1) ∧
         IsQueryBoundP (K a) (fun q => liftPred (clsP 1) q = true) cap1
  exec_mprim : FlatHybExecProp w ℓ spec_out ansOut mode clsP isCoin simMPrim

private theorem head_false_of_decode_inl_f {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    ∃ tl : List Bool, bs = false :: tl ∧ BitCodec.decode (α := α) tl = some (a, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨a', r'⟩, ha, heq⟩ := h; cases heq; exact ⟨tl, rfl, ha⟩
    · simp [BitCodec.decode] at h

private structure FlatHybPreOut {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A : ℕ} (w maxTime dPC : ℕ) (mode : CapMode) (p : RAMProgram (linkRegs rChain r_A))
    (q_hyb : spec_out.Domain) (rem : List Bool) (qRawLen : ℕ)
    (c₁ c_sh : RAMCfg (linkRegs rChain r_A)) : Prop where
  hPreEq : ramExec (spec := spec_out) w p maxTime c₁ = ramExec (spec := spec_out) w p maxTime c_sh
  hpc : c_sh.pc = (dPC + queryDispatchLen mode) + 45
  hHW : c_sh.data.regs (regHubWrap hrChain) = 0
  hSB : c_sh.data.regs regSrcB = qRawLen
  hAO : c_sh.data.regs regAOut = c₁.data.regs regAOut
  hCap : c_sh.data.regs (capReg 0) = c₁.data.regs (capReg 0)
  hSaved : ∀ rg : Fin (linkRegs rChain r_A), IsHubSavedReg hrChain 0 rg →
    c_sh.data.regs rg = c₁.data.regs rg
  hLenFit : Fits w qRawLen
  hInBuf : wordsFor w qRawLen ≤ bankSz w
  hMemFits : ∀ a, c_sh.data.mem a < 2 ^ w
  hMemOut : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
    c_sh.data.mem a = c₁.data.mem a
  hDec : BitCodec.decode (α := spec_out.Domain)
    (unpackWords w c_sh.data.mem (hubBuf1Addr w) qRawLen) = some (q_hyb, rem)
  hq : c_sh.queries = c₁.queries
  hTc : c_sh.touched ⊆ insert (c₁.data.regs regAPtr) c₁.touched ∪
    Finset.Ico (c₁.data.regs regAPtr) (c₁.data.regs regAPtr + wordsFor w (c₁.data.regs regALen)) ∪
    Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w)
  hPreTime : c_sh.time + 16 + wordsFor w qRawLen ≤ maxTime

private structure FlatHybMidOut {r_A : ℕ} (w callerID primCallPC qRawLen : ℕ)
    (s3 c_sh m : RAMCfg (linkRegs rChain r_A)) (rawBits : List Bool) : Prop where
  hpc : m.pc = primCallPC + 34
  hOL : m.data.regs regOutLen = rawBits.length
  hCap : m.data.regs (capReg 0) = s3.data.regs (capReg 0) - 1
  hSaved : ∀ rg : Fin (linkRegs rChain r_A), IsHubSavedReg hrChain 0 rg →
    m.data.regs rg = s3.data.regs rg
  hMemAns : ∀ j (hj : j < (packBits w rawBits).length),
    m.data.mem (hubBuf2Addr w + j) = (packBits w rawBits)[j]
  hMemOut : ∀ x, (x < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ x) →
    m.data.mem x = s3.data.mem x
  hMemFits : ∀ x, m.data.mem x < 2 ^ w
  hq : m.queries = s3.queries + 1
  hTc : ∀ x ∈ m.touched, x < 15 * bankSz w
  ht : m.time ≤ c_sh.time + 18 + 2 * (callerID + 1) +
    wordsFor w qRawLen + (packBits w rawBits).length

local macro "fsp_hub_nm" : tactic =>
  `(tactic| (
    intro hm
    simp only [AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs,
      List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    have hHub := ‹IsHubSavedReg _ _ _›
    simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hHub
    first
    | (clear * - hm hHub; tauto)
    | (have hNe := ‹_ ≠ fcHybSaveOut›; clear * - hm hHub hNe; tauto)))

private theorem flatHybHubMid_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {r_A w maxTime abortPC dPC faultPC callerID primCallPC qRawLen : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP) (hCaller : callerID < retTargets.length)
    (hRetTarget : retTargets[callerID]'hCaller = primCallPC + 34)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w)
      (bankSz w) retTargets faultPC p)
    {q_hyb : spec_out.Domain} {rem : List Bool}
    (hCls : (0 : Fin 4).val < modeNumClasses mode) (hPred : clsP 0 q_hyb = true)
    (c₁ c_sh : RAMCfg (linkRegs rChain r_A))
    (hZ1 : c₁.data.regs regZero = 0) (hO1 : c₁.data.regs regOne = 1)
    (hHC1 : c₁.data.regs (regHubCaller hrChain) = callerID)
    (hAO1 : c₁.data.regs regAOut = hubBuf2Addr w)
    (hAPEnd1 : c₁.data.regs regAPtr + wordsFor w (c₁.data.regs regALen) ≤ hubBuf1Addr w)
    (hTc1 : ∀ a ∈ c₁.touched, a < 15 * bankSz w)
    (hCapPos : 0 < c₁.data.regs (capReg 0)) (hCapFit : Fits w (c₁.data.regs (capReg 0)))
    (hPre : FlatHybPreOut w maxTime dPC mode p q_hyb rem qRawLen c₁ c_sh)
    (hAnsFitSh : ∀ ans : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a },
      let rawBits := BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q')
      Fits w rawBits.length ∧ (packBits w rawBits).length ≤ bankSz w ∧
      c_sh.time + 20 + 2 * (callerID + 1) + wordsFor w qRawLen +
        (packBits w rawBits).length ≤ maxTime) :
    ∃ nextM : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c₁) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inr q_hyb) :
          OracleComp (unifSpec + specAnsAt spec_out ansOut)
            { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a }) >>=
          fun ans => simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextM ans))) ∧
      ∀ ans : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a },
        FlatHybMidOut w callerID primCallPC qRawLen c₁ c_sh (nextM ans)
          (BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q')) := by
  obtain ⟨-, -, hPair, -, -, -, -, -⟩ := H.subProgs
  unfold hubStripFalsePairCode at hPair
  obtain ⟨hPreAll, _⟩ := ProgAt.split_append hPair
  obtain ⟨_, hPreTail0⟩ := ProgAt.split_append hPreAll
  let bTail : RAMProgram (linkRegs rChain r_A) :=
    [.const regTmp1 (hubBuf1Addr w), .copy regALen regSrcB, .const regTmp2 (hubBuf2Addr w)]
  have hPreTail : ProgAt p ((dPC + queryDispatchLen mode) + 45) (bTail ++ [.jump dPC]) := by
    simpa [bTail, List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPreTail0
  have hFitB1 : Fits w (hubBuf1Addr w) := by have := H.hFitBuf1End; unfold Fits at this ⊢; omega
  have hFitB2 : Fits w (hubBuf2Addr w) := by have := H.hFitBuf2End; unfold Fits at this ⊢; omega
  have dTail := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) bTail c_sh hPreTail hPre.hpc
    (by have := hPre.hPreTime; dsimp [bTail]; omega) ⟨hFitB1, trivial, hFitB2, trivial⟩
  set c_d := RAMCfg.mk dPC (straightCfgRun bTail c_sh).data ((straightCfgRun bTail c_sh).time + 1)
    (straightCfgRun bTail c_sh).queries (straightCfgRun bTail c_sh).touched
  have hFrT : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regTmp1, regALen, regTmp2] : List _) → c_d.data.regs rg = c_sh.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame bTail c_sh rg
      (by simpa [bTail, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs] using hrg)
  have hCdT1 : c_d.data.regs regTmp1 = hubBuf1Addr w := by dsimp [c_d, bTail]; fsp_simp_regs
  have hCdT2 : c_d.data.regs regTmp2 = hubBuf2Addr w := by dsimp [c_d, bTail]; fsp_simp_regs
  have hCdAL : c_d.data.regs regALen = qRawLen := by dsimp [c_d, bTail]; fsp_simp_regs; exact hPre.hSB
  have hSavedCd : ∀ rg : Fin (linkRegs rChain r_A), IsHubSavedReg hrChain 0 rg →
      c_d.data.regs rg = c₁.data.regs rg := fun rg hS =>
    (hFrT rg (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                 rcases hm with rfl | rfl | rfl <;> exact hS (by simp))).trans (hPre.hSaved rg hS)
  obtain ⟨nextM, hSimM, hPropsM⟩ :=
    hubExec_of_pre_post hMode hCaller H ⟨0, by decide⟩ hCls hPred
      (fun ans => BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q'))
      (fun ans => c_sh.time + 18 + 2 * (callerID + 1) + wordsFor w qRawLen +
        (packBits w (BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q'))).length)
      c₁ c_d hZ1 hO1 hHC1 hCapPos hCapFit (hPre.hPreEq.trans dTail.ramExec_eq) rfl
      ((hFrT (regHubWrap hrChain) (by simp [regHubWrap, (sysReg_ne_fR _ _ _).symm])).trans hPre.hHW)
      ((hSavedCd regZero (isHubSavedReg_regZero hrChain 0)).trans hZ1)
      ((hSavedCd regOne (isHubSavedReg_regOne hrChain 0)).trans hO1)
      ((hFrT (capReg 0) (by simp [capReg_ne_sys])).trans hPre.hCap)
      hSavedCd (hCdAL ▸ hPre.hLenFit)
      (by rw [hCdT1, hCdAL]; have hF1 := H.hFitBuf1End; have hIB := hPre.hInBuf; unfold Fits at hF1 ⊢; omega)
      hPre.hMemFits hPre.hMemOut (by rw [hCdT1, hCdAL]; exact hPre.hDec) hPre.hq hPre.hTc
      (by rw [hCdAL]; have := hPre.hPreTime; dsimp [c_d, bTail, straightCfgRun, straightCfgStep]; omega)
      (fun ans => by
        obtain ⟨hF1, hFB, hAT⟩ := hAnsFitSh ans
        exact ⟨hF1, by rw [hCdT2]; have := H.hFitBuf2End; unfold Fits at this ⊢; omega,
          by rw [hCdAL]; dsimp [c_d, bTail, straightCfgRun, straightCfgStep]; omega⟩)
      (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
        obtain ⟨_, hFB, hAT⟩ := hAnsFitSh ans
        have htW' : c_w.time + 2 * (callerID + 1) ≤
            c_sh.time + 18 + 2 * (callerID + 1) + wordsFor w qRawLen +
              (packBits w (BitCodec.encode
                (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q'))).length := by
          rw [hCdAL] at htW; dsimp [c_d, bTail, straightCfgRun, straightCfgStep] at htW; omega
        refine ⟨c_w, rfl, ⟨by simpa [hubPostTargets] using hpcW, hOLW,
          (hFrW regAOut (by simp [sysReg_ne,
            (capReg_ne_sys 0 (k := 12) (by decide) (by decide) (by decide) (by decide)).symm])).trans
            ((hFrT regAOut (by simp [sysReg_ne])).trans hPre.hAO),
          hCapW,
          fun rg hS => (hFrW rg (by
            intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact hS (by simp))).trans
            (hSavedCd rg hS),
          fun j hj => by rw [hMemW, hCdT2, hAO1]; exact writeWords_in _ _ _ j hj,
          fun a hOutH _ => by
            rw [hMemW, hCdT2, writeWords_out _ _ _ a
              (by have := H.hBufDisj; rcases hOutH with h1 | h2 <;> [left; right] <;> omega)]
            exact hPre.hMemOut a hOutH,
          hMemFitsW, hqW,
          fun x hx => by
            have hx' := hTcW hx; rw [hCdT1, hCdAL, hCdT2] at hx'
            dsimp [c_d, bTail, straightCfgRun, straightCfgStep] at hx'
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
            have := H.hBufPos; have := H.hBufDisj; have := hPre.hInBuf
            rcases hx' with ((rfl | hx0) | hx1) | hx2
            · exact Or.inr ⟨le_rfl, by omega⟩
            · have h0 := hPre.hTc hx0
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h0; tauto
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩,
          by omega⟩, by omega, htW'⟩)
  refine ⟨nextM, hSimM, fun ans => ?_⟩
  obtain ⟨hpcM, hOLM, _, hCapM, hSavedM, hMemAnsM, hMemOutM, hMemFitsM, hqM, hTcM, htM⟩ :=
    hPropsM ans
  obtain ⟨_, hFB, _⟩ := hAnsFitSh ans
  refine ⟨hRetTarget ▸ hpcM, hOLM, hCapM, hSavedM, fun j hj => hAO1 ▸ hMemAnsM j hj,
    fun a hOut => hMemOutM a hOut (by
      rw [hAO1]; unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf2Addr
      rcases hOut with h1 | h2 <;> [left; right] <;> omega),
    hMemFitsM, hqM, fun a ha => ?_, htM⟩
  have h1 := hTcM ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
  have hPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  rcases h1 with (((rfl | ha0) | ha1) | ha2) | ha3
  · unfold hubBuf1Addr at hAPEnd1; omega
  · exact hTc1 a ha0
  · unfold hubBuf1Addr at hAPEnd1; omega
  · rw [hAO1] at ha2; unfold hubBuf2Addr at ha2; omega
  · unfold hubBuf1Addr hubBuf2Addr at ha3; omega

section FlatHybCore

section HybS3Defs
variable {r_A : ℕ}
local notation "FReg" => Fin (linkRegs rChain (flatRShift + r_A))
local notation "FCfg" => RAMCfg (linkRegs rChain (flatRShift + r_A))
local notation "FProg" => RAMProgram (linkRegs rChain (flatRShift + r_A))

private structure FlatHybS3 (w primCallPC callerID : ℕ) (c s3 : FCfg) : Prop where
  hpc : s3.pc = primCallPC + 3
  ht : s3.time = c.time + 3
  hmem : s3.data.mem = c.data.mem
  hq : s3.queries = c.queries
  htc : s3.touched = c.touched
  hAO : s3.data.regs regAOut = hubBuf2Addr w
  hHW : s3.data.regs (regHubWrap hrChain) = 0
  hZ : s3.data.regs regZero = 0
  hO : s3.data.regs regOne = 1
  hW : s3.data.regs regW = w
  hHC : s3.data.regs (regHubCaller hrChain) = callerID
  hCap0 : s3.data.regs (capReg 0) = c.data.regs (capReg 0)
  hAP : s3.data.regs regAPtr = c.data.regs regAPtr
  hAL : s3.data.regs regALen = c.data.regs regALen
  hFr : ∀ rg : FReg, IsHubSavedReg hrChain 0 rg →
    s3.data.regs rg = if rg = fcHybSaveOut then c.data.regs regAOut else c.data.regs rg

private abbrev flatHybPre0 (w : ℕ) : FProg :=
  [.copy fcHybSaveOut regAOut, .const (regHubWrap hrChain) 0, .const regAOut (hubBuf2Addr w)]

private theorem flatHyb_s3_prefix {w maxTime primCallPC callerID : ℕ} {p : FProg}
    (hP03 : ProgAt p primCallPC (flatHybPre0 w)) (hFit0 : Fits w 0)
    (hFitB2 : Fits w (hubBuf2Addr w)) (c : FCfg) (hGInv : GlobalStateInv w c)
    (hpc : c.pc = primCallPC) (hCallerR : c.data.regs (regHubCaller hrChain) = callerID)
    (hTime : c.time + 3 ≤ maxTime) :
    let s3 := straightCfgRun (flatHybPre0 w) c
    DetNonQuery w p maxTime c s3 ∧ FlatHybS3 w primCallPC callerID c s3 := by
  refine ⟨straightCfgRun_dnq (w := w) (maxTime := maxTime) _ c hP03 hpc (by simp; omega)
    ⟨trivial, hFit0, hFitB2, trivial⟩,
    ⟨by simp [straightCfgRun, straightCfgStep, hpc],
     by simp [straightCfgRun, straightCfgStep], rfl, rfl, rfl,
     by dsimp [flatHybPre0]; fsp_simp_regs, by dsimp [flatHybPre0]; fsp_simp_regs,
     by dsimp [flatHybPre0]; fsp_simp_regs; exact hGInv.hZero,
     by dsimp [flatHybPre0]; fsp_simp_regs; exact hGInv.hOne,
     by dsimp [flatHybPre0]; fsp_simp_regs; exact hGInv.hW,
     by dsimp [flatHybPre0]; fsp_simp_regs; exact hCallerR,
     by dsimp [flatHybPre0]; fsp_simp_regs, by dsimp [flatHybPre0]; fsp_simp_regs,
     by dsimp [flatHybPre0]; fsp_simp_regs, fun rg hS => by
       have hne1 : rg ≠ regAOut := fun h => hS (by subst h; simp)
       have hne2 : rg ≠ regHubWrap hrChain := fun h => hS (by subst h; simp)
       simp only [straightCfgRun, straightCfgStep, RAMData.set,
         Function.update_of_ne hne1, Function.update_of_ne hne2]
       by_cases hSO : rg = fcHybSaveOut <;> simp [hSO]⟩⟩

end HybS3Defs

private theorem flatHyb_copyWordsRegs {r_A : ℕ} :
    CopyWordsRegs (r := linkRegs rChain (flatRShift + r_A))
      regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 :=
  ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩

private theorem flatHyb_mkGEnd {r_A w : ℕ}
    {c c_end : RAMCfg (linkRegs rChain (flatRShift + r_A))} (hGInv : GlobalStateInv w c)
    (hEndCap0 : c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1)
    (hFrEnd : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → c_end.data.regs rg = c.data.regs rg)
    (hMemFits : ∀ a, c_end.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c_end.touched, a < 15 * bankSz w) :
    GlobalStateInv w c_end :=
  { hZero := (hFrEnd regZero (isHubSavedReg_regZero hrChain 0) (by fsp_ne)).trans hGInv.hZero
    hOne := (hFrEnd regOne (isHubSavedReg_regOne hrChain 0) (by fsp_ne)).trans hGInv.hOne
    hW := (hFrEnd regW (isHubSavedReg_regW hrChain 0) (by fsp_ne)).trans hGInv.hW
    hMemFits := hMemFits, hTouched := hTouched
    hCapsFit := fun cls => by
      by_cases h0 : cls = 0
      · subst h0; rw [hEndCap0]; have := hGInv.hCapsFit 0; unfold Fits at this ⊢; omega
      · rw [hFrEnd (capReg cls) (isHubSavedReg_otherCap hrChain h0) (capReg_ne_fA cls _)]
        exact hGInv.hCapsFit cls }

theorem flatHyb_hSimQB {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {β : Type} (qEmbed : (MPrimGA ℓ Pt).Domain → spec_out.Domain)
    (toMP : ∀ pq, spec_out.Range (qEmbed pq) → (MPrimGA ℓ Pt).Range pq)
    (ofMP : ∀ pq, (MPrimGA ℓ Pt).Range pq → spec_out.Range (qEmbed pq))
    (hRL : ∀ pq a, toMP pq (ofMP pq a) = a)
    (hShortIff : ∀ pq a, ShortAnsAt spec_out ansOut (qEmbed pq) a ↔
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq (toMP pq a))
    (hCls0 : ∀ pq, clsP 0 (qEmbed pq) = true) (hCls1 : ∀ pq, clsP 1 (qEmbed pq) = false)
    (pq : (MPrimGA ℓ Pt).Domain)
    (K : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (cap0 cap1 : ℕ)
    (h0 : IsQueryBoundP (flatHybSimMPrim qEmbed toMP (fun pq a => (hShortIff pq a).1) pq >>= K)
      (fun q => liftPred (clsP 0) q = true) cap0)
    (h1 : IsQueryBoundP (flatHybSimMPrim qEmbed toMP (fun pq a => (hShortIff pq a).1) pq >>= K)
      (fun q => liftPred (clsP 1) q = true) cap1) :
    0 < cap0 ∧
    ∀ a, IsQueryBoundP (K a) (fun q => liftPred (clsP 0) q = true) (cap0 - 1) ∧
         IsQueryBoundP (K a) (fun q => liftPred (clsP 1) q = true) cap1 := by
  dsimp only [flatHybSimMPrim] at h0 h1; rw [map_eq_bind_pure_comp, bind_assoc] at h0 h1
  obtain ⟨hPos0, hN0⟩ := isQueryBoundP_inr_step (spec := specAnsAt spec_out ansOut)
    (liftPred (clsP 0)) (qEmbed pq) _ cap0 h0
  obtain ⟨_, hN1⟩ := isQueryBoundP_inr_step (spec := specAnsAt spec_out ansOut)
    (liftPred (clsP 1)) (qEmbed pq) _ cap1 h1
  have hT0 : liftPred (clsP 0) (.inr (qEmbed pq)) = true := hCls0 pq
  have hT1 : liftPred (clsP 1) (.inr (qEmbed pq)) = false := hCls1 pq
  simp only [hT0, ↓reduceIte, Function.comp_def, pure_bind] at hPos0 hN0
  simp only [hT1, Bool.false_eq_true, ↓reduceIte, Function.comp_def, pure_bind] at hN1
  refine ⟨hPos0 trivial, fun a => ?_⟩
  have hSh : ShortAnsAt spec_out ansOut (qEmbed pq) (ofMP pq a.1) :=
    (hShortIff pq (ofMP pq a.1)).2 (by rw [hRL]; exact a.2)
  have hEq : (⟨toMP pq (ofMP pq a.1), (hShortIff pq (ofMP pq a.1)).1 hSh⟩ :
      { x // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq x }) = a := Subtype.ext (hRL pq a.1)
  exact ⟨hEq ▸ hN0 ⟨ofMP pq a.1, hSh⟩, hEq ▸ hN1 ⟨ofMP pq a.1, hSh⟩⟩

private theorem flatHyb_bufFits {w slotWords : ℕ} (G_geom : BankGeom w slotWords) :
    0 < w ∧ 1 ≤ w ∧ 2 ≤ w ∧ 16 * bankSz w = 2 ^ w ∧ 0 < bankSz w ∧
    Fits w (hubBuf1Addr w) ∧ Fits w (hubBuf1Addr w + 1) ∧
    Fits w (hubBuf2Addr w) ∧ Fits w (hubBuf2Addr w + 1) ∧ Fits w 0 := by
  have hw := G_geom.hw_lo; have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  exact ⟨by omega, by omega, by omega, hPow, hBPos,
    by unfold Fits hubBuf1Addr; omega, by unfold Fits hubBuf1Addr; omega,
    by unfold Fits hubBuf2Addr; omega, by unfold Fits hubBuf2Addr; omega, Nat.two_pow_pos w⟩

private abbrev mpBits {Pt : Type} [BitCodec Pt] {ℓ : ℕ} {ιG : Type} {G_other : OracleSpec ιG}
    [BitCodec (Σ q : G_other.Domain, G_other.Range q)]
    (pq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range pq) : List Bool :=
  BitCodec.encode (⟨.inl pq, a⟩ :
    Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q')

private theorem flatHyb_exec_core {Pt : Type} [BitCodec Pt] {w ℓ slotWords : ℕ}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (qEmbed : (MPrimGA ℓ Pt).Domain → spec_out.Domain)
    (toMP : ∀ pq, spec_out.Range (qEmbed pq) → (MPrimGA ℓ Pt).Range pq)
    (ofMP : ∀ pq, (MPrimGA ℓ Pt).Range pq → spec_out.Range (qEmbed pq))
    (hLR : ∀ pq x, ofMP pq (toMP pq x) = x) (hRL : ∀ pq y, toMP pq (ofMP pq y) = y)
    (hCls : (0 : Fin 4).val < modeNumClasses mode) (hCls0 : ∀ pq, clsP 0 (qEmbed pq) = true)
    (hShortIff : ∀ pq a, ShortAnsAt spec_out ansOut (qEmbed pq) a ↔
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq (toMP pq a))
    {ιG : Type} {G_other : OracleSpec ιG}
    [BitCodec G_other.Domain] [BitCodec (Σ q : G_other.Domain, G_other.Range q)]
    {r_A maxTime abortPC dPC faultPC callerID primCallPC retPC : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hCaller : callerID < retTargets.length) (hRetTarget : retTargets[callerID]'hCaller = primCallPC + 34)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w)
      (bankSz w) retTargets faultPC p)
    (hP0a : ProgAt p primCallPC (flatHybPre0 w))
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool) (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGInv : GlobalStateInv w c) (hpc : c.pc = primCallPC)
    (hCallerR : c.data.regs (regHubCaller hrChain) = callerID)
    (hCapPos : 0 < c.data.regs (capReg 0))
    (hInEnd : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G_other).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem))
    (hAnsOK : ∀ a : (MPrimGA ℓ Pt).Range pq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := mpBits (G_other := G_other) pq a
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w ∧
      c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
        12 * (packBits w bits).length ≤ maxTime)
    (hPreTime : c.time + 45 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime)
    (hStepPrePost : ∀ tl : List Bool,
      unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl →
      BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) tl = some (pq, rem) →
      let s3 := straightCfgRun (flatHybPre0 w) c
      FlatHybS3 w primCallPC callerID c s3 →
      ∃ (qRawLen : ℕ) (c_sh : RAMCfg (linkRegs rChain (flatRShift + r_A))),
        FlatHybPreOut w maxTime dPC mode p (qEmbed pq) rem qRawLen s3 c_sh ∧
        (∀ a : (MPrimGA ℓ Pt).Range pq,
          let bits := mpBits (G_other := G_other) pq a
          let rawBits := BitCodec.encode
            (⟨qEmbed pq, ofMP pq a⟩ : Σ q' : spec_out.Domain, spec_out.Range q')
          Fits w (w + bits.length) → 1 + (packBits w bits).length ≤ bankSz w →
          c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
            12 * (packBits w bits).length ≤ maxTime →
          Fits w rawBits.length ∧ (packBits w rawBits).length ≤ bankSz w ∧
          c_sh.time + 20 + 2 * (callerID + 1) + wordsFor w qRawLen +
            (packBits w rawBits).length ≤ maxTime) ∧
        (∀ (a : (MPrimGA ℓ Pt).Range pq) (m : RAMCfg (linkRegs rChain (flatRShift + r_A))),
          let bits := mpBits (G_other := G_other) pq a
          let rawBits := BitCodec.encode
            (⟨qEmbed pq, ofMP pq a⟩ : Σ q' : spec_out.Domain, spec_out.Range q')
          Fits w (w + bits.length) → 1 + (packBits w bits).length ≤ bankSz w →
          c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w →
          c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
            12 * (packBits w bits).length ≤ maxTime →
          FlatHybMidOut w callerID primCallPC qRawLen s3 c_sh m rawBits →
          ∃ c_end : RAMCfg (linkRegs rChain (flatRShift + r_A)),
            ramExec (spec := spec_out) w p maxTime m = ramExec (spec := spec_out) w p maxTime c_end ∧
            FlatHybEndPost w callerID retPC c c_end bits)) :
    ∃ nextC : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain (flatRShift + r_A)),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c) =
        (flatHybSimMPrim qEmbed toMP (fun pq a => (hShortIff pq a).1) pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
        FlatHybEndPost w callerID retPC c (nextC ans) (mpBits (G_other := G_other) pq ans.1) := by
  obtain ⟨_, _, _, _, _, _, _, hFitB2, _, hFit0⟩ := flatHyb_bufFits G_geom
  obtain ⟨d03, hS3⟩ := flatHyb_s3_prefix (maxTime := maxTime) hP0a hFit0 hFitB2 c hGInv hpc
    hCallerR (by omega)
  obtain ⟨tl, hBsEq, hDecMP⟩ := head_false_of_decode_inl_f hDec
  obtain ⟨qRawLen, c_sh, hPreOut, hAnsFit, hPostStep⟩ := hStepPrePost tl hBsEq hDecMP hS3
  set s3 := straightCfgRun (flatHybPre0 w) c
  obtain ⟨nextM, hSimM, hPropsM⟩ :=
    flatHybHubMid_exec (ansOut := ansOut) hMode hCaller hRetTarget H hCls (hCls0 pq) s3 c_sh
      hS3.hZ hS3.hO hS3.hHC hS3.hAO (by rw [hS3.hAP, hS3.hAL]; unfold hubBuf1Addr; omega)
      (hS3.htc ▸ hGInv.hTouched) (hS3.hCap0 ▸ hCapPos) (hS3.hCap0 ▸ hGInv.hCapsFit 0) hPreOut
      (fun ans => by
        obtain ⟨hFWB, hPB, _, hAT⟩ := hAnsOK (toMP pq ans.1) ((hShortIff pq ans.1).1 ans.2)
        have hEq := hAnsFit (toMP pq ans.1) hFWB hPB hAT; rwa [hLR pq ans.1] at hEq)
  have hPost : ∀ ans : { a : (MPrimGA ℓ Pt).Range pq //
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
      ∃ c_end : RAMCfg (linkRegs rChain (flatRShift + r_A)),
        let aHyb : { a : spec_out.Range (qEmbed pq) // ShortAnsAt spec_out ansOut (qEmbed pq) a } :=
          ⟨ofMP pq ans.1, (hShortIff pq (ofMP pq ans.1)).2 (by rw [hRL]; exact ans.2)⟩
        ramExec (spec := spec_out) w p maxTime (nextM aHyb) =
          ramExec (spec := spec_out) w p maxTime c_end ∧
        FlatHybEndPost w callerID retPC c c_end (mpBits (G_other := G_other) pq ans.1) := fun ans => by
    let aHyb : { a : spec_out.Range (qEmbed pq) // ShortAnsAt spec_out ansOut (qEmbed pq) a } :=
      ⟨ofMP pq ans.1, (hShortIff pq (ofMP pq ans.1)).2 (by rw [hRL]; exact ans.2)⟩
    obtain ⟨hFWB, hPB, hOutEnd, hAT⟩ := hAnsOK ans.1 ans.2
    exact hPostStep ans.1 (nextM aHyb) hFWB hPB hOutEnd hAT (hPropsM aHyb)
  let nextC := fun ans => Classical.choose (hPost ans)
  refine ⟨nextC, ?_, fun ans => (Classical.choose_spec (hPost ans)).2⟩
  dsimp only [flatHybSimMPrim]; rw [d03.ramExec_eq, hSimM, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun aHyb => ?_; simp only [Function.comp_def, pure_bind]
  have hSpec := (Classical.choose_spec (hPost ⟨toMP pq aHyb.1, (hShortIff pq aHyb.1).1 aHyb.2⟩)).1
  have hSubEq : (⟨ofMP pq (toMP pq aHyb.1),
      (hShortIff pq _).2 (by rw [hRL]; exact (hShortIff pq aHyb.1).1 aHyb.2)⟩ :
      { a : spec_out.Range (qEmbed pq) // ShortAnsAt spec_out ansOut (qEmbed pq) a }) = aHyb :=
    Subtype.ext (hLR pq aHyb.1)
  exact congrArg (simulateQ (restrictAnsAt (spec := spec_out) ansOut))
    ((congrArg (fun x => ramExec w p maxTime (nextM x)) hSubEq.symm).trans hSpec)

private theorem flatHyb_mRegs {w r_A callerID primCallPC qRawLen : ℕ} {rawBits : List Bool}
    {c s3 c_sh m : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hS3 : FlatHybS3 w primCallPC callerID c s3)
    (hM : FlatHybMidOut w callerID primCallPC qRawLen s3 c_sh m rawBits) :
    m.data.regs regZero = 0 ∧ m.data.regs regOne = 1 ∧ m.data.regs regW = w ∧
    m.data.regs fcHybSaveOut = c.data.regs regAOut :=
  ⟨(hM.hSaved regZero (isHubSavedReg_regZero hrChain 0)).trans hS3.hZ,
   (hM.hSaved regOne (isHubSavedReg_regOne hrChain 0)).trans hS3.hO,
   (hM.hSaved regW (isHubSavedReg_regW hrChain 0)).trans hS3.hW,
   (hM.hSaved fcHybSaveOut (isHubSavedReg_flatCtrl 0 0 (by decide))).trans
     (by rw [hS3.hFr fcHybSaveOut (isHubSavedReg_flatCtrl 0 0 (by decide))]; simp)⟩

private theorem flatHyb_tc_pre {w r_A callerID primCallPC n : ℕ}
    {c s3 : RAMCfg (linkRegs rChain (flatRShift + r_A))} {t : Finset ℕ}
    (hS3 : FlatHybS3 w primCallPC callerID c s3) (hBPos : 0 < bankSz w)
    (hSub : t ⊆ insert (hubBuf1Addr w) c.touched ∪
      Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
      Finset.Ico (hubBuf1Addr w + 1) (hubBuf1Addr w + 1 + n))
    (hn : n ≤ bankSz w - 1) :
    t ⊆ insert (s3.data.regs regAPtr) s3.touched ∪
      Finset.Ico (s3.data.regs regAPtr) (s3.data.regs regAPtr + wordsFor w (s3.data.regs regALen)) ∪
      Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w) := fun x hx => by
  have hx' := hSub hx
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
  rcases hx' with ((rfl | hx0) | hx1) | hx2
  · exact Or.inr ⟨le_rfl, by unfold hubBuf1Addr hubBuf2Addr; omega⟩
  · exact Or.inl (Or.inl (Or.inr (hS3.htc ▸ hx0)))
  · exact Or.inl (Or.inr (by rw [hS3.hAP, hS3.hAL]; exact hx1))
  · exact Or.inr ⟨by omega, by unfold hubBuf1Addr at hx2; unfold hubBuf2Addr; omega⟩

private theorem flatHyb_finish_post {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {w r_A maxTime callerID primCallPC retPC qRawLen : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {c s3 c_sh m c_end : RAMCfg (linkRegs rChain (flatRShift + r_A))} {rawBits bits : List Bool}
    (hGInv : GlobalStateInv w c) (hS3 : FlatHybS3 w primCallPC callerID c s3)
    (hM : FlatHybMidOut w callerID primCallPC qRawLen s3 c_sh m rawBits)
    (eEnd : ramExec (spec := spec_out) w p maxTime m = ramExec (spec := spec_out) w p maxTime c_end)
    (hpc : c_end.pc = retPC) (hOL : c_end.data.regs regOutLen = bits.length)
    (hAO : c_end.data.regs regAOut = c.data.regs regAOut) (hSO : c_end.data.regs fcHybSaveOut = 0)
    (hCap0 : c_end.data.regs (capReg 0) = m.data.regs (capReg 0))
    (hFrM : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → c_end.data.regs rg = m.data.regs rg)
    (hMemAns : ∀ j (hj : j < (packBits w bits).length),
      c_end.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j])
    (hMemOut : ∀ x, (x < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ x) →
      c_end.data.mem x = m.data.mem x)
    (hMemFits : ∀ a, c_end.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c_end.touched, a < 15 * bankSz w)
    (hq : c_end.queries = m.queries)
    (ht : c_end.time ≤ c.time + 62 + 2 * (callerID + 1) +
      12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length) :
    ∃ c_end : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime m = ramExec (spec := spec_out) w p maxTime c_end ∧
      FlatHybEndPost w callerID retPC c c_end bits := by
  have hFrEnd : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → c_end.data.regs rg = c.data.regs rg :=
    fun rg hS hneSO => by rw [hFrM rg hS hneSO, hM.hSaved rg hS, hS3.hFr rg hS]; simp [hneSO]
  have hEndCap0 : c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 := by
    rw [hCap0, hM.hCap, hS3.hCap0]
  exact ⟨c_end, eEnd, flatHyb_mkGEnd hGInv hEndCap0 hFrEnd hMemFits hTc,
    hpc, hOL, hAO, hSO, hEndCap0, hFrEnd, hMemAns,
    fun x hOutH hOutA => (hMemOut x hOutA).trans ((hM.hMemOut x hOutH).trans (congrFun hS3.hmem x)),
    by rw [hq, hM.hq, hS3.hq], ht⟩

private theorem flatHyb_ansFit_of {w maxTime callerID qRawLen cTime qLen cShTime : ℕ}
    {rawBits ansTail bits : List Bool} (hw0 : 0 < w)
    (hRawEq : rawBits = List.replicate w false ++ ansTail)
    (hLenLe : ansTail.length ≤ bits.length)
    (hWLe : wordsFor w qRawLen ≤ 1 + wordsFor w qLen)
    (hCShT : cShTime ≤ cTime + 22 + 11 * wordsFor w qLen)
    (hFWB : Fits w (w + bits.length)) (hPB : 1 + (packBits w bits).length ≤ bankSz w)
    (hAT : cTime + 70 + 2 * (callerID + 1) + 12 * wordsFor w qLen + 12 * (packBits w bits).length ≤ maxTime) :
    Fits w rawBits.length ∧ (packBits w rawBits).length ≤ bankSz w ∧
    cShTime + 20 + 2 * (callerID + 1) + wordsFor w qRawLen + (packBits w rawBits).length ≤ maxTime := by
  have hPLLe : (packBits w ansTail).length ≤ (packBits w bits).length := by
    rw [packBits_length hw0, packBits_length hw0]; exact wordsFor_mono w hLenLe
  rw [hRawEq, List.length_append, List.length_replicate,
    packBits_replicate_false_append hw0, List.length_cons]
  exact ⟨by unfold Fits at hFWB ⊢; omega, by omega, by omega⟩

private theorem flatHyb_mUnpack {w r_A callerID primCallPC qRawLen : ℕ}
    {s3 c_sh m : RAMCfg (linkRegs rChain (flatRShift + r_A))} {rawBits ansTail : List Bool}
    (hw0 : 0 < w) (hRawEq : rawBits = List.replicate w false ++ ansTail)
    (hM : FlatHybMidOut w callerID primCallPC qRawLen s3 c_sh m rawBits) :
    m.data.regs regOutLen = w + ansTail.length ∧
    (∀ j (hj : j < (packBits w ansTail).length),
      m.data.mem (hubBuf2Addr w + 1 + j) = (packBits w ansTail)[j]) ∧
    m.time ≤ c_sh.time + 18 + 2 * (callerID + 1) + wordsFor w qRawLen +
      ((packBits w ansTail).length + 1) := by
  have hOL := hM.hOL; have hMA := hM.hMemAns; have ht := hM.ht
  rw [hRawEq, List.length_append, List.length_replicate] at hOL
  rw [hRawEq, packBits_replicate_false_append hw0] at hMA ht
  simp only [List.length_cons] at ht
  refine ⟨hOL, fun j hj => ?_, ht⟩
  have hm := hMA (j + 1) (by simp; omega)
  simp only [List.getElem_cons_succ] at hm
  rwa [show hubBuf2Addr w + (j + 1) = hubBuf2Addr w + 1 + j by omega] at hm

private theorem flatHyb_zero_mem_fits {w : ℕ} {mem : ℕ → ℕ}
    (hMF : ∀ a, mem a < 2 ^ w) (addr a : ℕ) :
    Function.update mem addr 0 a < 2 ^ w := by
  simp only [Function.update_apply]; split_ifs
  · exact Nat.two_pow_pos w
  · exact hMF a

theorem flatHyb_adv_exec_body {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} :
    FlatHybExecProp (Pt := Pt) w ℓ (HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) .twoSum clsPredTwoSum false
      (flatHybSimMPrim (fun pq => .inl (.inl ⟨pq⟩)) (fun _ x => x)
        (fun pq a => (shortAnsAt_hybAdv_inl_inl_iff pq a).1)) := by
  intro ιG G_other _ _ r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC
    retTargets p G_geom hMode hCaller hRetTarget H hProgCall pq rem c hGInv hpc hCallerR
    hCapPos hInEnd hFitWLen hInWords hDec hAnsOK hPreTime
  dsimp only [flatHybCallCode] at hProgCall; simp only [Bool.false_eq_true, ↓reduceIte] at hProgCall
  obtain ⟨hP06, _⟩ := ProgAt.split_append hProgCall; obtain ⟨hP05, hP6⟩ := ProgAt.split_append hP06
  obtain ⟨hP04, hP5⟩ := ProgAt.split_append hP05; obtain ⟨hP03, hP4⟩ := ProgAt.split_append hP04
  obtain ⟨hP02, _⟩ := ProgAt.split_append hP03; obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  let bPre1 : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regTmp1 (hubBuf1Addr w), .store regTmp1 regZero, .const regOutPtr (hubBuf1Addr w + 1),
     .bin .add regSrcB regALen regW, .bin .sub regALen regALen regOne,
     .bin .div regALen regALen regW, .bin .add regALen regALen regOne, .copy regStage regAPtr]
  let bPost : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.bin .sub regOutLen regOutLen regW, .const regStage (hubBuf2Addr w + 1),
     .copy regOutPtr fcHybSaveOut, .copy regAOut fcHybSaveOut, .const fcHybSaveOut 0,
     .bin .sub regALen regOutLen regOne, .bin .div regALen regALen regW, .bin .add regALen regALen regOne]
  obtain ⟨hP0a, hP0b⟩ := ProgAt.split_append (s₁ := flatHybPre0 w) (by simpa [flatHybPre0, bPre1] using hP0)
  have hP1' : ProgAt p (primCallPC + 11) (copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 11)) := by simpa using hP1
  have hP2' : ProgAt p (primCallPC + 19) [.jump (dPC + queryDispatchLen .twoSum + 45)] := by simpa [copyWordsCode_length, Nat.add_assoc] using hP2
  have hP4' : ProgAt p (primCallPC + 34) bPost := by simpa [bPost, copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hP4
  have hP5' : ProgAt p (primCallPC + 42) (copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 42)) := by
    simpa [copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hP5
  have hP6' : ProgAt p (primCallPC + 50) [.jump retPC] := by simpa [copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hP6
  exact flatHyb_exec_core (fun pq => (.inl (.inl ⟨pq⟩) : (HybS0 w ℓ Pt + W_leaf).Domain))
    (fun _ x => x) (fun _ x => x) (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (fun _ => rfl)
    (fun pq a => shortAnsAt_hybAdv_inl_inl_iff pq a) G_geom hMode hCaller hRetTarget H hP0a
    pq rem c hGInv hpc hCallerR hCapPos hInEnd hDec hAnsOK hPreTime fun tl hBsEq hDecMP hS3 => by
      obtain ⟨hw0, hw1, _, hPow, hBPos, hFitB1, hFitB1p, _, hFitB2p, hFit0⟩ := flatHyb_bufFits G_geom
      have hLenPos : 1 ≤ c.data.regs regALen := by
        have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
        rw [hBsEq] at h1; simp at h1; omega
      have hNW : (c.data.regs regALen - 1) / w + 1 = wordsFor w (c.data.regs regALen) := by
        have h := wordsFor_succ hw0 (c.data.regs regALen - 1); rw [Nat.sub_add_cancel hLenPos] at h; exact h.symm
      set s3 := straightCfgRun (flatHybPre0 w) c
      have d311 := straightCfgRun_dnq (w := w) (maxTime := maxTime) bPre1 s3 hP0b hS3.hpc
        (by have := hS3.ht; dsimp [bPre1]; omega)
        (by dsimp [bPre1, straightRunOK, straightStepOK]; fsp_simp_regs; rw [hS3.hAL, hS3.hW, hS3.hO, hNW]
            exact ⟨hFitB1, trivial, hFitB1p, by simpa [Nat.add_comm] using hFitWLen, by unfold Fits at hFitWLen ⊢; omega,
              by have := Nat.div_le_self (c.data.regs regALen - 1) w; unfold Fits at hFitWLen ⊢; omega,
              by have := wordsFor_le_self w (c.data.regs regALen); unfold Fits at hFitWLen ⊢; omega, trivial, trivial⟩)
      set s11 := straightCfgRun bPre1 s3
      have hS11_t : s11.time = c.time + 11 := by simp [s11, bPre1, straightCfgRun, straightCfgStep, hS3.ht]
      have hS11_St : s11.data.regs regStage = c.data.regs regAPtr := by dsimp [s11, bPre1]; fsp_simp_regs; exact hS3.hAP
      have hS11_OP : s11.data.regs regOutPtr = hubBuf1Addr w + 1 := by dsimp [s11, bPre1]; fsp_simp_regs
      have hS11_AL : s11.data.regs regALen = wordsFor w (c.data.regs regALen) := by
        dsimp [s11, bPre1]; fsp_simp_regs; rw [hS3.hAL, hS3.hO, hS3.hW, hNW]
      have hS11_mem : s11.data.mem = Function.update c.data.mem (hubBuf1Addr w) 0 := by
        dsimp [s11, bPre1]; fsp_simp_regs; rw [hS3.hZ, hS3.hmem]
      have hS11_tc : s11.touched = insert (hubBuf1Addr w) c.touched := by dsimp [s11, bPre1]; fsp_simp_regs; rw [hS3.htc]
      obtain ⟨s19, eCopy1, hpc19, hmem19, hq19, htc19, ht19, hFr19⟩ :=
        copyWordsCode_exec (spec := HybS0 w ℓ Pt + W_leaf) (w := w) (maxTime := maxTime)
          flatHyb_copyWordsRegs hP1' s11 (by simp [s11, bPre1, straightCfgRun, straightCfgStep, hS3.hpc])
          (by dsimp [s11, bPre1]; fsp_simp_regs; exact hS3.hO)
          (by rw [hS11_St, hS11_OP, hS11_AL]; left; unfold hubBuf1Addr; omega)
          (by rw [hS11_St, hS11_AL]; unfold Fits; omega) (by rw [hS11_OP, hS11_AL]; unfold Fits hubBuf1Addr; omega)
          (by rw [hS11_AL, hS11_t]; omega)
      let c_sh := RAMCfg.mk (dPC + queryDispatchLen .twoSum + 45) s19.data (s19.time + 1) s19.queries s19.touched
      have eJump : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s19 = ramExec w p maxTime c_sh :=
        (dnq_jump (w := w) (maxTime := maxTime) s19 (by rw [hpc19]; exact hP2' 0 (by simp))
          (by rw [hS11_AL, hS11_t] at ht19; omega)).ramExec_eq
      have hCSh_T : c_sh.time ≤ c.time + 19 + 8 * wordsFor w (c.data.regs regALen) := by
        rw [hS11_AL, hS11_t] at ht19; dsimp [c_sh]; omega
      refine ⟨w + c.data.regs regALen, c_sh,
        ⟨d311.ramExec_eq.trans (eCopy1.trans eJump), rfl,
         by change s19.data.regs _ = 0; rw [hFr19 _ (by fsp_ne) (by fsp_ne) (by fsp_ne)]
            dsimp [s11, bPre1]; fsp_simp_regs; exact hS3.hHW,
         by change s19.data.regs _ = _; rw [hFr19 _ (by fsp_ne) (by fsp_ne) (by fsp_ne)]
            dsimp [s11, bPre1]; fsp_simp_regs; rw [hS3.hAL, hS3.hW, Nat.add_comm],
         by change s19.data.regs _ = _; rw [hFr19 _ (by fsp_ne) (by fsp_ne) (by fsp_ne)]
            dsimp [s11, bPre1]; fsp_simp_regs,
         by change s19.data.regs _ = _; rw [hFr19 _ (by fsp_ne) (by fsp_ne) (by fsp_ne)]
            dsimp [s11, bPre1]; fsp_simp_regs,
         fun rg hS => by
           change s19.data.regs rg = s3.data.regs rg
           rw [hFr19 rg (fun h => hS (by subst h; simp)) (fun h => hS (by subst h; simp))
             (fun h => hS (by subst h; simp))]
           exact straightCfgRun_reg_frame bPre1 s3 rg (by dsimp only [bPre1]; fsp_hub_nm),
         hFitWLen, by rw [wordsFor_add_w hw0]; exact hInWords,
         fun a => by
           change s19.data.mem a < 2 ^ w; rw [hmem19, hS11_St, hS11_OP, hS11_AL, hS11_mem]
           dsimp [copyWordsMem]
           split_ifs <;> exact flatHyb_zero_mem_fits hGInv.hMemFits _ _,
         fun a hOut => by
           change s19.data.mem a = s3.data.mem a
           rw [hmem19, hS11_St, hS11_OP, hS11_AL, hS11_mem, hS3.hmem]
           simp only [copyWordsMem, show ¬ (hubBuf1Addr w + 1 ≤ a ∧
               a < hubBuf1Addr w + 1 + wordsFor w (c.data.regs regALen)) by
               unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf1Addr; omega, ↓reduceIte,
             Function.update_of_ne (show a ≠ hubBuf1Addr w by
               unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf1Addr; omega)],
         by have h0 : c_sh.data.mem (hubBuf1Addr w) = 0 := by
              change s19.data.mem (hubBuf1Addr w) = 0; rw [hmem19, hS11_OP, hS11_mem]; simp [copyWordsMem]
            rw [unpackWords_zero_word_cons hw0 _ _ _ h0]
            have hUnp1 : unpackWords w c_sh.data.mem (hubBuf1Addr w + 1) (c.data.regs regALen) =
                unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) := by
              unfold unpackWords; congr 1; refine List.flatMap_congr fun j hj => ?_
              rw [List.mem_range] at hj; congr 1
              change s19.data.mem (hubBuf1Addr w + 1 + j) = c.data.mem (c.data.regs regAPtr + j)
              rw [hmem19, hS11_St, hS11_OP, hS11_AL, hS11_mem]
              simp only [copyWordsMem, show hubBuf1Addr w + 1 ≤ hubBuf1Addr w + 1 + j ∧
                hubBuf1Addr w + 1 + j < hubBuf1Addr w + 1 + wordsFor w (c.data.regs regALen) by omega,
                and_self, ↓reduceIte, Nat.add_sub_cancel_left]
              exact Function.update_of_ne (by unfold hubBuf1Addr; omega) _ _
            rw [hUnp1, hBsEq, decode_hybAdv_zero_word_false hw1 tl, hDecMP]; rfl,
         by dsimp [c_sh]; exact hq19,
         flatHyb_tc_pre hS3 hBPos (by rw [hS11_St, hS11_OP, hS11_AL, hS11_tc] at htc19; exact htc19) (by omega),
         by rw [wordsFor_add_w hw0]; omega⟩,
        fun a hFWB hPB hAT =>
          flatHyb_ansFit_of hw0
            (by simpa [mpBits, BitCodec.encode] using encode_hybAdv_sigma_inl_inl (W_leaf := W_leaf) hw1 pq a)
            le_rfl (by rw [wordsFor_add_w hw0]) (by omega) hFWB hPB hAT,
        fun a m hFWB hPB hOutEnd hAT hM => by
          set bits := mpBits (G_other := G_other) pq a
          have hRawEq : BitCodec.encode (⟨.inl (.inl ⟨pq⟩), a⟩ :
              Σ q' : (HybS0 w ℓ Pt + W_leaf).Domain, (HybS0 w ℓ Pt + W_leaf).Range q') =
              List.replicate w false ++ bits := by
            simpa [bits, mpBits, BitCodec.encode] using encode_hybAdv_sigma_inl_inl (W_leaf := W_leaf) hw1 pq a
          obtain ⟨hOLM, hMemAnsM, htM⟩ := flatHyb_mUnpack hw0 hRawEq hM
          rw [wordsFor_add_w hw0] at htM
          have hNW_B : (bits.length - 1) / w + 1 = (packBits w bits).length := by
            rw [packBits_length hw0]; have h := wordsFor_succ hw0 (bits.length - 1)
            have hPos : 1 ≤ bits.length := by change 1 ≤ (false :: _).length; simp
            rw [Nat.sub_add_cancel hPos] at h; exact h.symm
          obtain ⟨_, hM_O, hM_W, hM_SO⟩ := flatHyb_mRegs hS3 hM
          have dPost := straightCfgRun_dnq (w := w) (maxTime := maxTime) bPost m hP4' hM.hpc
            (by dsimp [bPost]; omega)
            (by dsimp [bPost, straightRunOK, straightStepOK]; fsp_simp_regs
                rw [hOLM, hM_W, hM_O, Nat.add_sub_cancel_left, hNW_B]
                exact ⟨by unfold Fits at hFWB ⊢; omega, hFitB2p, trivial, trivial, hFit0,
                  by unfold Fits at hFWB ⊢; omega,
                  by have := Nat.div_le_self (bits.length - 1) w; unfold Fits at hFWB ⊢; omega,
                  by unfold Fits; omega, trivial⟩)
          set p8 := straightCfgRun bPost m
          have hP8_t : p8.time = m.time + 8 := by simp [p8, bPost, straightCfgRun, straightCfgStep]
          have hP8_St : p8.data.regs regStage = hubBuf2Addr w + 1 := by dsimp [p8, bPost]; fsp_simp_regs
          have hP8_OP : p8.data.regs regOutPtr = c.data.regs regAOut := by dsimp [p8, bPost]; fsp_simp_regs; exact hM_SO
          have hP8_AL : p8.data.regs regALen = (packBits w bits).length := by
            dsimp [p8, bPost]; fsp_simp_regs; rw [hOLM, hM_W, hM_O, Nat.add_sub_cancel_left, hNW_B]
          obtain ⟨p16, eCopy2, hpc50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
            copyWordsCode_exec (spec := HybS0 w ℓ Pt + W_leaf) (w := w) (maxTime := maxTime)
              flatHyb_copyWordsRegs hP5' p8 (by simp [p8, bPost, straightCfgRun, straightCfgStep, hM.hpc])
              (by dsimp [p8, bPost]; fsp_simp_regs; exact hM_O)
              (by rw [hP8_St, hP8_OP, hP8_AL]; right; unfold hubBuf2Addr; omega)
              (by rw [hP8_St, hP8_AL]; unfold Fits hubBuf2Addr; omega) (by rw [hP8_OP, hP8_AL]; unfold Fits; omega)
              (by rw [hP8_AL, hP8_t]; omega)
          let c_end := RAMCfg.mk retPC p16.data (p16.time + 1) p16.queries p16.touched
          have eRet : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p16 = ramExec w p maxTime c_end :=
            (dnq_jump (w := w) (maxTime := maxTime) p16 (by rw [hpc50]; exact hP6' 0 (by simp))
              (by rw [hP8_AL, hP8_t] at ht50; omega)).ramExec_eq
          exact flatHyb_finish_post hGInv hS3 hM (dPost.ramExec_eq.trans (eCopy2.trans eRet)) rfl
            (by change p16.data.regs regOutLen = bits.length; rw [hFr50 _ (by fsp_ne) (by fsp_ne) (by fsp_ne)]
                dsimp [p8, bPost]; fsp_simp_regs; rw [hOLM, hM_W, Nat.add_sub_cancel_left])
            (by change p16.data.regs regAOut = _; rw [hFr50 _ (by fsp_ne) (by fsp_ne) (by fsp_ne)]
                dsimp [p8, bPost]; fsp_simp_regs; exact hM_SO)
            (by change p16.data.regs fcHybSaveOut = 0; rw [hFr50 _ (by fsp_ne) (by fsp_ne) (by fsp_ne)]
                dsimp [p8, bPost]; fsp_simp_regs)
            (by change p16.data.regs (capReg 0) = _; rw [hFr50 _ (by fsp_ne) (by fsp_ne) (by fsp_ne)]
                dsimp [p8, bPost]; fsp_simp_regs)
            (fun rg hS hneSO => by
              change p16.data.regs rg = m.data.regs rg
              rw [hFr50 rg (fun h => hS (by subst h; simp)) (fun h => hS (by subst h; simp)) (fun h => hS (by subst h; simp))]
              exact straightCfgRun_reg_frame bPost m rg (by dsimp only [bPost]; fsp_hub_nm))
            (fun j hj => by
              change p16.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]
              rw [hmem50, hP8_St, hP8_OP, hP8_AL]
              simp only [copyWordsMem, show c.data.regs regAOut ≤ c.data.regs regAOut + j ∧
                c.data.regs regAOut + j < c.data.regs regAOut + (packBits w bits).length by omega,
                and_self, ↓reduceIte, Nat.add_sub_cancel_left]
              exact hMemAnsM j hj)
            (fun x hOutA => by
              change p16.data.mem x = m.data.mem x; rw [hmem50, hP8_St, hP8_OP, hP8_AL]
              simp only [copyWordsMem, show ¬ (c.data.regs regAOut ≤ x ∧
                x < c.data.regs regAOut + (packBits w bits).length) by omega, ↓reduceIte]; rfl)
            (fun a' => by change p16.data.mem a' < 2 ^ w; rw [hmem50, hP8_St, hP8_OP, hP8_AL]
                          dsimp [copyWordsMem]; split_ifs <;> exact hM.hMemFits _)
            (fun a' ha => by
              have h1 := htc50 ha; rw [hP8_St, hP8_OP, hP8_AL] at h1
              simp only [Finset.mem_union, Finset.mem_Ico] at h1
              rcases h1 with (ha0 | ha1) | ha2; exact hM.hTc a' ha0; (unfold hubBuf2Addr at ha1; omega); omega)
            (by dsimp [c_end]; exact hq50) (by rw [hP8_AL, hP8_t] at ht50; dsimp [c_end] at ht50 ⊢; omega)⟩

theorem flatHyb_coin_exec_body {Pt : Type} [BitCodec Pt] {w ℓ : ℕ} :
    FlatHybExecProp (Pt := Pt) w ℓ (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne true
      (flatHybSimMPrim (fun pq => .inl ⟨pq⟩) (fun _ x => x)
        (fun pq a => (shortAnsAt_hybCoin_inl_iff pq a).1)) := by
  intro ιG G_other _ _ r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC
    retTargets p G_geom hMode hCaller hRetTarget H hProgCall pq rem c hGInv hpc hCallerR
    hCapPos hInEnd hFitWLen hInWords hDec hAnsOK hPreTime
  dsimp only [flatHybCallCode] at hProgCall; simp only [↓reduceIte] at hProgCall
  obtain ⟨hP03, hP4⟩ := ProgAt.split_append hProgCall; obtain ⟨hP02, hP3⟩ := ProgAt.split_append hP03
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02; obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  let bPre1 : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regTmp1 (hubBuf1Addr w), .store regTmp1 regZero,
     .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (hubBuf1Addr w + 1)]
  obtain ⟨hP0a, hP0b⟩ := ProgAt.split_append (s₁ := flatHybPre0 w) (by simpa [flatHybPre0, bPre1] using hP0)
  have hP1' : ProgAt p (primCallPC + 8) (wordShiftRight1PackCode (primCallPC + 8)) := by simpa using hP1
  let bPost : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
    [.const regOutPtr (hubBuf2Addr w + 1), .bin .sub regOutLen regOutLen regW,
     .copy regStage fcHybSaveOut, .copy regAOut fcHybSaveOut, .const fcHybSaveOut 0, .const regPaused 0]
  have hP2' : ProgAt p (primCallPC + 32)
      ([.bin .add regSrcB regSrcB regW, .jump (dPC + queryDispatchLen .one + 45)] ++ bPost) := by
    simpa [bPost, wordShiftRight1PackCode_length, Nat.add_assoc] using hP2
  obtain ⟨hP2a, hP2b⟩ := ProgAt.split_append hP2'
  have hP2b' : ProgAt p (primCallPC + 34) bPost := by simpa [Nat.add_assoc] using hP2b
  have hP3' : ProgAt p (primCallPC + 40) (wordShiftLeft1Code (primCallPC + 40)) := by
    simpa [wordShiftRight1PackCode_length, Nat.add_assoc] using hP3
  have hP4' : ProgAt p (primCallPC + 66) ([.copy regOutLen regSrcB] ++ [.jump retPC]) := by
    simpa [wordShiftRight1PackCode_length, wordShiftLeft1Code_length, Nat.add_assoc] using hP4
  exact flatHyb_exec_core (fun pq => (.inl ⟨pq⟩ : (HybS0 w ℓ Pt).Domain))
    (fun _ x => x) (fun _ x => x) (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (fun _ => rfl)
    (fun pq a => shortAnsAt_hybCoin_inl_iff pq a) G_geom hMode hCaller hRetTarget H hP0a
    pq rem c hGInv hpc hCallerR hCapPos hInEnd hDec hAnsOK hPreTime fun tl hBsEq hDecMP hS3 => by
      obtain ⟨hw0, hw1, hw2, hPow, hBPos, hFitB1, hFitB1p, _, hFitB2p, hFit0⟩ := flatHyb_bufFits G_geom
      have hLenEq : c.data.regs regALen = tl.length + 1 := by
        have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
        rw [hBsEq] at h1; simp at h1; omega
      have hDivLe : (c.data.regs regALen - 1) / w + 1 = wordsFor w (c.data.regs regALen) := by
        rw [hLenEq, Nat.add_sub_cancel]; exact (wordsFor_succ hw0 tl.length).symm
      set s3 := straightCfgRun (flatHybPre0 w) c
      have d38 := straightCfgRun_dnq (w := w) (maxTime := maxTime) bPre1 s3 hP0b hS3.hpc
        (by have := hS3.ht; dsimp [bPre1]; omega) ⟨hFitB1, trivial, trivial, trivial, hFitB1p, trivial⟩
      set s8 := straightCfgRun bPre1 s3
      have hS8_t : s8.time = c.time + 8 := by simp [s8, bPre1, straightCfgRun, straightCfgStep, hS3.ht]
      have hS8_W : s8.data.regs regW = w := by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3.hW
      have hS8_OP : s8.data.regs regOutPtr = c.data.regs regAPtr := by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3.hAP
      have hS8_OL : s8.data.regs regOutLen = c.data.regs regALen := by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3.hAL
      have hS8_St : s8.data.regs regStage = hubBuf1Addr w + 1 := by dsimp [s8, bPre1]; fsp_simp_regs
      have hS8_mem : s8.data.mem = Function.update c.data.mem (hubBuf1Addr w) 0 := by
        dsimp [s8, bPre1]; fsp_simp_regs; rw [hS3.hZ, hS3.hmem]
      have hS8_tc : s8.touched = insert (hubBuf1Addr w) c.touched := by dsimp [s8, bPre1]; fsp_simp_regs; rw [hS3.htc]
      have hS8_Unp : unpackWords w s8.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl :=
        (unpackWords_congr w _ _ fun j _ => by
          rw [hS8_mem]; exact Function.update_of_ne (by unfold hubBuf1Addr; omega) _ _).trans hBsEq
      have hS8_MF : ∀ a, s8.data.mem a < 2 ^ w := fun a => by
        rw [hS8_mem]; exact flatHyb_zero_mem_fits hGInv.hMemFits _ a
      have hWFTlLe : wordsFor w tl.length ≤ wordsFor w (c.data.regs regALen) := wordsFor_mono w (by omega)
      obtain ⟨s32, eShr, hpc32, hSt32, hSB32, hmem32, hq32, htc32, ht32, hFr32⟩ :=
        wordShiftRight1PackCode_exec (spec := HybS0 w ℓ Pt) (maxTime := maxTime) hw2 hP1' s8
          (by simp [s8, bPre1, straightCfgRun, straightCfgStep, hS3.hpc])
          (by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3.hZ)
          (by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3.hO) hS8_W
          (by rw [hS8_OL, hLenEq]; omega) (by rw [hS8_OL]; unfold Fits at hFitWLen ⊢; omega)
          (fun j _ => hS8_MF _) (by rw [hS8_OP, hS8_OL, hS8_St]; left; unfold hubBuf1Addr; omega)
          (by rw [hS8_OP, hS8_OL]; unfold Fits; omega)
          (by rw [hS8_St, hS8_OL, hLenEq, Nat.add_sub_cancel]; unfold Fits hubBuf1Addr; omega)
          (by rw [hS8_OL, hS8_t]; omega)
      rw [hS8_St] at hSt32; rw [hS8_OL] at hSB32 ht32
      rw [hS8_OP, hS8_OL, hS8_St, hS8_Unp] at hmem32; rw [hS8_OP, hS8_OL, hS8_St] at htc32
      simp only [List.drop_succ_cons, List.drop_zero] at hmem32; rw [hLenEq, Nat.add_sub_cancel] at hSB32
      have hW32 : s32.data.regs regW = w := (hFr32 regW (by fsp_nm)).trans hS8_W
      have dAddJ := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.bin .add regSrcB regSrcB regW]
        s32 (by simpa using hP2a) hpc32 (by simp; rw [hS8_t] at ht32; omega)
        ⟨by dsimp [straightStepOK, RAMBinOp.eval]; rw [hSB32, hW32]; unfold Fits at hFitWLen ⊢; omega, trivial⟩
      set c_sh := RAMCfg.mk (dPC + queryDispatchLen .one + 45)
        (straightCfgRun [.bin .add regSrcB regSrcB regW] s32).data
        ((straightCfgRun [.bin .add regSrcB regSrcB regW] s32).time + 1)
        (straightCfgRun [.bin .add regSrcB regSrcB regW] s32).queries
        (straightCfgRun [.bin .add regSrcB regSrcB regW] s32).touched
      have hCSh_T : c_sh.time ≤ c.time + 22 + 11 * wordsFor w (c.data.regs regALen) := by
        dsimp [c_sh, straightCfgRun, straightCfgStep]; rw [hS8_t] at ht32; omega
      refine ⟨w + tl.length, c_sh,
        ⟨d38.ramExec_eq.trans (eShr.trans dAddJ.ramExec_eq), rfl,
         by dsimp [c_sh]; fsp_simp_regs; rw [hFr32 (regHubWrap hrChain) (by fsp_nm)]
            dsimp [s8, bPre1]; fsp_simp_regs; exact hS3.hHW,
         by dsimp [c_sh]; fsp_simp_regs; rw [hSB32, hW32, Nat.add_comm],
         by dsimp [c_sh]; fsp_simp_regs; rw [hFr32 regAOut (by fsp_nm)]; dsimp [s8, bPre1]; fsp_simp_regs,
         by dsimp [c_sh]; fsp_simp_regs; rw [hFr32 (capReg 0) (by fsp_nm)]; dsimp [s8, bPre1]; fsp_simp_regs,
         fun rg hS => by
           dsimp [c_sh]
           simp only [straightCfgRun, straightCfgStep, RAMData.set,
             Function.update_of_ne (fun h => hS (by subst h; simp) : rg ≠ regSrcB)]
           rw [hFr32 rg (by fsp_hub_nm)]
           exact straightCfgRun_reg_frame bPre1 s3 rg (by dsimp only [bPre1]; fsp_hub_nm),
         by unfold Fits at hFitWLen ⊢; omega, by rw [wordsFor_add_w hw0]; omega,
         fun a => by change s32.data.mem a < 2 ^ w; rw [hmem32]; exact writeWords_packBits_lt hS8_MF _ _ a,
         fun a hOut => by
           change s32.data.mem a = s3.data.mem a
           rw [hmem32, writeWords_out _ _ _ a (by
             rw [packBits_length hw0]; unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf1Addr; omega),
             hS8_mem, hS3.hmem]
           exact Function.update_of_ne (by
             unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf1Addr; omega) _ _,
         by have h0 : c_sh.data.mem (hubBuf1Addr w) = 0 := by
              change s32.data.mem (hubBuf1Addr w) = 0
              rw [hmem32, writeWords_out _ _ _ _ (Or.inl (by omega)), hS8_mem]; simp
            rw [unpackWords_zero_word_cons hw0 _ _ _ h0,
              show unpackWords w c_sh.data.mem (hubBuf1Addr w + 1) tl.length = tl by
                change unpackWords w s32.data.mem _ _ = _; rw [hmem32]
                exact unpackWords_writeWords_packBits hw0 _ _ tl,
              decode_hybCoin_zero_word hw1 tl, hDecMP]; rfl,
         by dsimp [c_sh, straightCfgRun, straightCfgStep]; exact hq32,
         flatHyb_tc_pre hS3 hBPos
           (by dsimp [c_sh, straightCfgRun, straightCfgStep]
               rw [hS8_tc, show c.data.regs regALen - 1 = tl.length by omega] at htc32; exact htc32)
           (by omega),
         by rw [wordsFor_add_w hw0]; omega⟩,
        fun a hFWB hPB hAT =>
          flatHyb_ansFit_of hw0 (encode_hybCoin_sigma_inl hw1 pq a)
            (Nat.le_succ _)
            (by rw [wordsFor_add_w hw0]; omega) hCSh_T hFWB hPB hAT,
        fun a m hFWB hPB hOutEnd hAT hM => by
          set ansTail := BitCodec.encode (⟨pq, a⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
          set bits := mpBits (G_other := G_other) pq a
          have hBitsEq : bits = false :: ansTail := rfl
          have hDivP1 : ansTail.length / w + 1 = (packBits w bits).length := by
            rw [packBits_length hw0, hBitsEq, List.length_cons]; exact (wordsFor_succ hw0 ansTail.length).symm
          obtain ⟨hOLM, hMemAnsM, htM⟩ :=
            flatHyb_mUnpack (ansTail := ansTail) hw0 (encode_hybCoin_sigma_inl hw1 pq a) hM
          rw [wordsFor_add_w hw0] at htM
          have hPLLe : (packBits w ansTail).length ≤ (packBits w bits).length := by
            rw [packBits_length hw0, packBits_length hw0, hBitsEq]; exact wordsFor_mono w (by simp)
          obtain ⟨hM_Z, hM_O, hM_W, hM_SO⟩ := flatHyb_mRegs hS3 hM
          have dPost := straightCfgRun_dnq (w := w) (maxTime := maxTime) bPost m hP2b' hM.hpc
            (by dsimp [bPost]; omega)
            (by dsimp [bPost, straightRunOK, straightStepOK]; fsp_simp_regs
                rw [hOLM, hM_W, Nat.add_sub_cancel_left]
                exact ⟨hFitB2p, by have : ansTail.length ≤ bits.length := (by rw [hBitsEq]; simp); unfold Fits at hFWB ⊢; omega,
                  trivial, trivial, hFit0, hFit0, trivial⟩)
          set p6 := straightCfgRun bPost m
          have hP6_t : p6.time = m.time + 6 := by simp [p6, bPost, straightCfgRun, straightCfgStep]
          have hP6_OP : p6.data.regs regOutPtr = hubBuf2Addr w + 1 := by dsimp [p6, bPost]; fsp_simp_regs
          have hP6_OL : p6.data.regs regOutLen = ansTail.length := by
            dsimp [p6, bPost]; fsp_simp_regs; rw [hOLM, hM_W, Nat.add_sub_cancel_left]
          have hP6_St : p6.data.regs regStage = c.data.regs regAOut := by dsimp [p6, bPost]; fsp_simp_regs; exact hM_SO
          have hP6_Unp : unpackWords w p6.data.mem (hubBuf2Addr w + 1) ansTail.length = ansTail :=
            (unpackWords_congr w _ _ fun j hj => by
              have hj' : j < (packBits w ansTail).length := by rw [packBits_length hw0]; exact hj
              rw [writeWords_in _ _ _ j hj']; exact hMemAnsM j hj').trans
              (unpackWords_writeWords_packBits hw0 (fun _ => 0) (hubBuf2Addr w + 1) ansTail)
          obtain ⟨p32, eShl, hpc66, hSt66, hSB66, hmem66, hq66, htc66, ht66, hFr66⟩ :=
            wordShiftLeft1Code_exec (spec := HybS0 w ℓ Pt) (maxTime := maxTime) hw2 hP3' false p6
              (by simp [p6, bPost, straightCfgRun, straightCfgStep, hM.hpc])
              (by dsimp [p6, bPost]; fsp_simp_regs; exact hM_Z) (by dsimp [p6, bPost]; fsp_simp_regs; exact hM_O)
              (by dsimp [p6, bPost]; fsp_simp_regs; exact hM_W) (by dsimp [p6, bPost]; fsp_simp_regs)
              (by rw [hP6_OL]; have : ansTail.length + 1 = bits.length := (by rw [hBitsEq]; simp)
                  unfold Fits at hFWB ⊢; omega)
              (fun j _ => hM.hMemFits _) (by rw [hP6_OP, hP6_OL, hP6_St, hDivP1]; right; unfold hubBuf2Addr; omega)
              (by rw [hP6_OP, hP6_OL, ← packBits_length hw0]; unfold Fits hubBuf2Addr; omega)
              (by rw [hP6_St, hP6_OL, hDivP1]; unfold Fits; omega) (by rw [hP6_OL, hP6_t]; omega)
          rw [hP6_St] at hSt66; rw [hP6_OL] at hSB66 ht66
          rw [hP6_OP, hP6_OL, hP6_St, hP6_Unp] at hmem66; rw [hP6_OP, hP6_OL, hP6_St] at htc66
          have dEnd := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.copy regOutLen regSrcB] p32
            hP4' hpc66 (by simp; rw [hP6_t] at ht66; omega) ⟨trivial, trivial⟩
          set c_end := RAMCfg.mk retPC (straightCfgRun [.copy regOutLen regSrcB] p32).data
            ((straightCfgRun [.copy regOutLen regSrcB] p32).time + 1)
            (straightCfgRun [.copy regOutLen regSrcB] p32).queries
            (straightCfgRun [.copy regOutLen regSrcB] p32).touched
          exact flatHyb_finish_post hGInv hS3 hM (dPost.ramExec_eq.trans (eShl.trans dEnd.ramExec_eq)) rfl
            (by dsimp [c_end]; fsp_simp_regs; rw [hSB66]; change ansTail.length + 1 = (false :: ansTail).length; simp)
            (by dsimp [c_end]; fsp_simp_regs; rw [hFr66 regAOut (by fsp_nm)]; dsimp [p6, bPost]; fsp_simp_regs; exact hM_SO)
            (by dsimp [c_end]; fsp_simp_regs; rw [hFr66 _ (by fsp_nm)]; dsimp [p6, bPost]; fsp_simp_regs)
            (by dsimp [c_end]; fsp_simp_regs; rw [hFr66 (capReg 0) (by fsp_nm)]; dsimp [p6, bPost]; fsp_simp_regs)
            (fun rg hS hneSO => by
              dsimp [c_end]
              simp only [straightCfgRun, straightCfgStep, RAMData.set,
                Function.update_of_ne (fun h => hS (by subst h; simp) : rg ≠ regOutLen)]
              rw [hFr66 rg (by fsp_hub_nm)]
              exact straightCfgRun_reg_frame bPost m rg (by dsimp only [bPost]; fsp_hub_nm))
            (fun j hj => by change p32.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]
                            rw [hmem66, ← hBitsEq]; exact writeWords_in _ _ _ j hj)
            (fun x hOutA => by change p32.data.mem x = m.data.mem x
                               rw [hmem66, ← hBitsEq, writeWords_out _ _ _ x hOutA]; rfl)
            (fun a' => by change p32.data.mem a' < 2 ^ w; rw [hmem66]; exact writeWords_packBits_lt hM.hMemFits _ _ a')
            (fun a' ha => by
              have h1 := htc66 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
              rcases h1 with (ha0 | ha1) | ha2; exact hM.hTc a' ha0
              · rw [← packBits_length hw0] at ha1; unfold hubBuf2Addr at ha1; omega
              · rw [hDivP1] at ha2; omega)
            (by dsimp [c_end, straightCfgRun, straightCfgStep]; exact hq66)
            (by dsimp [c_end, straightCfgRun, straightCfgStep]; rw [hP6_t] at ht66; omega)⟩

end FlatHybCore

/-- Challenger-mode (`.twoSum`, `isCoin = false`) `FlatHybMPrimEnv` for `HybS0 w ℓ Pt + W_leaf`. -/
@[expose] def flatHybMPrimEnv_adv {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    FlatHybMPrimEnv (Pt := Pt) w ℓ (HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) .twoSum clsPredTwoSum where
  isCoin := false
  simMPrim := flatHybSimMPrim (fun pq => .inl (.inl ⟨pq⟩)) (fun _ x => x)
    (fun pq a => (shortAnsAt_hybAdv_inl_inl_iff pq a).1)
  hSimQB pq K cap0 cap1 h0 h1 :=
    flatHyb_hSimQB (fun pq => .inl (.inl ⟨pq⟩)) (fun _ x => x) (fun _ x => x) (fun _ _ => rfl)
      (fun pq a => shortAnsAt_hybAdv_inl_inl_iff pq a) (fun _ => rfl) (fun _ => rfl) pq K cap0 cap1 h0 h1
  exec_mprim := flatHyb_adv_exec_body

/-- PRG-coin-mode (`.one`, `isCoin = true`) `FlatHybMPrimEnv` for `HybS0 w ℓ Pt`. -/
@[expose] def flatHybMPrimEnv_coin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) :
    FlatHybMPrimEnv (Pt := Pt) w ℓ (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne where
  isCoin := true
  simMPrim := flatHybSimMPrim (fun pq => .inl ⟨pq⟩) (fun _ x => x)
    (fun pq a => (shortAnsAt_hybCoin_inl_iff pq a).1)
  hSimQB pq K cap0 cap1 h0 h1 :=
    flatHyb_hSimQB (fun pq => .inl ⟨pq⟩) (fun _ x => x) (fun _ x => x) (fun _ _ => rfl)
      (fun pq a => shortAnsAt_hybCoin_inl_iff pq a) (fun _ => rfl) (fun _ => rfl) pq K cap0 cap1 h0 h1
  exec_mprim := flatHyb_coin_exec_body

end FlatHybCallShim

/-! ## §4. Bank-`0..3` Shared Glue Gadgets & Tight `step2AdvSubSharedTight` -/

section SharedGadgetsAndStep2

variable {r_A : ℕ}

local notation "RReg" => Fin (linkRegs rChain r_A)
local notation "RCfg" => RAMCfg (linkRegs rChain r_A)
local notation "RProg" => RAMProgram (linkRegs rChain r_A)

/-- `2`-instruction empty-input loader for `ramLoad w snap []`: sets `mem[bankBase] := 0`. -/
@[expose] def flatLoadEmptyCode (bankBase : ℕ) : RProg :=
  [.const regTmp1 bankBase, .store regTmp1 regZero]

@[simp] theorem flatLoadEmptyCode_length (bankBase : ℕ) :
    (flatLoadEmptyCode (r_A := r_A) bankBase).length = 2 := rfl

theorem flatLoadEmptyCode_progAllowed {tgtOK : ℕ → Prop} (bankBase : ℕ) :
    ProgAllowed (fun rg : RReg => !isProtectedCapReg rg) tgtOK (flatLoadEmptyCode bankBase) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [flatLoadEmptyCode, ProgAllowed, InstrAllowed, p16]

theorem flatLoadEmptyCode_progSmallC {bankBase : ℕ} (hB : bankBase < immCapC) :
    ProgSmallC (flatLoadEmptyCode (r_A := r_A) bankBase) := by
  simp [flatLoadEmptyCode, ProgSmallC, InstrSmallC, regSmall_sys, hB]

theorem flatLoadEmptyCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w maxTime bankBase basePC : ℕ} {p : RProg}
    (hProg : ProgAt p basePC (flatLoadEmptyCode bankBase)) (hFitB : Fits w bankBase)
    (c : RCfg) (hpc : c.pc = basePC) (hZero : c.data.regs regZero = 0)
    (hTime : c.time + 2 ≤ maxTime) :
    ∃ c' : RCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 2 ∧ c'.data.mem = Function.update c.data.mem bankBase 0 ∧
      c'.queries = c.queries ∧ c'.touched = insert bankBase c.touched ∧ c'.time = c.time + 2 ∧
      ∀ rg, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have d := straightCfgRun_dnq (w := w) (maxTime := maxTime) (flatLoadEmptyCode bankBase) c hProg hpc
    (by simp; omega) ⟨hFitB, trivial, trivial⟩
  exact ⟨_, d.ramExec_eq, by simp [flatLoadEmptyCode, straightCfgRun, straightCfgStep, hpc],
    by dsimp [flatLoadEmptyCode]; fsp_simp_regs; rw [hZero], rfl,
    by simp [flatLoadEmptyCode, straightCfgRun, straightCfgStep, RAMData.set],
    by simp [flatLoadEmptyCode, straightCfgRun, straightCfgStep],
    fun rg hne => straightCfgRun_reg_frame _ c rg
      (by simp [flatLoadEmptyCode, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, hne])⟩

/-- `5`-instruction 1-bit static-`flip` loader for `R_pref.resumeP`. -/
@[expose] def flatLoadFlipCode (bankBase : ℕ) (flip : Bool) : RProg :=
  [.const regTmp1 bankBase, .store regTmp1 regOne, .bin .add regTmp1 regTmp1 regOne,
   .const regTmp2 (if flip then 1 else 0), .store regTmp1 regTmp2]

@[simp] theorem flatLoadFlipCode_length (bankBase : ℕ) (flip : Bool) :
    (flatLoadFlipCode (r_A := r_A) bankBase flip).length = 5 := rfl

theorem flatLoadFlipCode_progAllowed {tgtOK : ℕ → Prop} (bankBase : ℕ) (flip : Bool) :
    ProgAllowed (fun rg : RReg => !isProtectedCapReg rg) tgtOK (flatLoadFlipCode bankBase flip) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [flatLoadFlipCode, ProgAllowed, InstrAllowed, p16, p17]

theorem flatLoadFlipCode_progSmallC {bankBase : ℕ} (flip : Bool) (hB : bankBase < immCapC) :
    ProgSmallC (flatLoadFlipCode (r_A := r_A) bankBase flip) := by
  have cF : (if flip then 1 else 0) < immCapC := by cases flip <;> (unfold immCapC; decide)
  simp [flatLoadFlipCode, ProgSmallC, InstrSmallC, regSmall_sys, hB, cF]

theorem flatLoadFlipCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w maxTime bankBase basePC : ℕ} {p : RProg}
    (flip : Bool) (hw : 1 ≤ w) (hProg : ProgAt p basePC (flatLoadFlipCode bankBase flip))
    (hFitB1 : Fits w (bankBase + 1)) (c : RCfg) (hpc : c.pc = basePC)
    (hOne : c.data.regs regOne = 1) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 5 ∧ c'.data.mem = writeWords c.data.mem bankBase (1 :: packBits w [flip]) ∧
      c'.queries = c.queries ∧ c'.touched = insert (bankBase + 1) (insert bankBase c.touched) ∧
      c'.time = c.time + 5 ∧ ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg := by
  have hFitF : Fits w (if flip then 1 else 0) := by
    have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
    cases flip <;> (simp only [↓reduceIte, Bool.false_eq_true]; unfold Fits; omega)
  have d := straightCfgRun_dnq (w := w) (maxTime := maxTime) (flatLoadFlipCode bankBase flip) c hProg hpc
    (by simp; omega) (by dsimp [flatLoadFlipCode, straightRunOK, straightStepOK]; fsp_simp_regs; rw [hOne]
                         exact ⟨by unfold Fits at hFitB1 ⊢; omega, trivial, hFitB1, hFitF, trivial, trivial⟩)
  exact ⟨_, d.ramExec_eq, by simp [flatLoadFlipCode, straightCfgRun, straightCfgStep, hpc],
    by rw [packBits_singleton_bool hw flip]; dsimp [flatLoadFlipCode]; fsp_simp_regs
       simp only [hOne, writeWords_cons, writeWords_nil],
    rfl, by dsimp [flatLoadFlipCode]; fsp_simp_regs; rw [hOne],
    by simp [flatLoadFlipCode, straightCfgRun, straightCfgStep],
    fun rg n1 n2 => straightCfgRun_reg_frame _ c rg
      (by simp [flatLoadFlipCode, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, n1, n2])⟩

/-- `7`-instruction 2-bit `[b, flip]` loader for `R_pref.finishP`. -/
@[expose] def flatLoadBoolPairCode (bankBase : ℕ) (bReg : RReg) (flip : Bool) : RProg :=
  [.const regTmp1 bankBase, .const regTmp2 2, .store regTmp1 regTmp2,
   .bin .add regTmp1 regTmp1 regOne, .const regTmp2 (if flip then 2 else 0),
   .bin .add regTmp2 bReg regTmp2, .store regTmp1 regTmp2]

@[simp] theorem flatLoadBoolPairCode_length (bankBase : ℕ) (bReg : RReg) (flip : Bool) :
    (flatLoadBoolPairCode bankBase bReg flip).length = 7 := rfl

theorem flatLoadBoolPairCode_progAllowed {tgtOK : ℕ → Prop} (bankBase : ℕ)
    (bReg : RReg) (flip : Bool) :
    ProgAllowed (fun rg : RReg => !isProtectedCapReg rg) tgtOK (flatLoadBoolPairCode bankBase bReg flip) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [flatLoadBoolPairCode, ProgAllowed, InstrAllowed, p16, p17]

theorem flatLoadBoolPairCode_progSmallC {bankBase : ℕ}
    (bReg : RReg) (hBReg : RegSmall bReg = true) (flip : Bool) (hB : bankBase < immCapC) :
    ProgSmallC (flatLoadBoolPairCode bankBase bReg flip) := by
  have c2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have cF : (if flip then 2 else 0) < immCapC := by cases flip <;> (unfold immCapC; decide)
  simp [flatLoadBoolPairCode, ProgSmallC, InstrSmallC, regSmall_sys, hBReg, hB, c2, cF]

private theorem packBits_two_bools {w : ℕ} (hw : 2 ≤ w) (b flip : Bool) :
    packBits w [b, flip] = [(if b then 1 else 0) + (if flip then 2 else 0)] := by
  have hw0 : 0 < w := by omega
  have hLen : (packBits w [b, flip]).length = 1 := by
    rw [packBits_length hw0]; unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte, List.length_cons, List.length_nil]
    rw [show 2 + w - 1 = 1 + w by omega, Nat.add_div_right 1 hw0, Nat.div_eq_of_lt (by omega)]
  apply List.ext_getElem (by rw [hLen]; rfl)
  intro j hj1 hj2; have hj0 : j = 0 := by simp at hj2; exact hj2
  subst hj0; rw [packBits_getElem [b, flip] 0 hj1]
  simp only [Nat.zero_mul, List.drop_zero,
    List.take_of_length_le (show ([b, flip] : List Bool).length ≤ w by simp; omega), List.getElem_singleton]
  cases b <;> cases flip <;> simp [bitsToNat]

theorem flatLoadBoolPairCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w maxTime bankBase basePC : ℕ} {p : RProg}
    (bReg : RReg) (hNe1 : bReg ≠ regTmp1) (hNe2 : bReg ≠ regTmp2)
    (b flip : Bool) (hw : 2 ≤ w) (hProg : ProgAt p basePC (flatLoadBoolPairCode bankBase bReg flip))
    (hFitB1 : Fits w (bankBase + 1)) (c : RCfg) (hpc : c.pc = basePC)
    (hOne : c.data.regs regOne = 1) (hBVal : c.data.regs bReg = if b then 1 else 0)
    (hTime : c.time + 7 ≤ maxTime) :
    ∃ c' : RCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 7 ∧ c'.data.mem = writeWords c.data.mem bankBase (2 :: packBits w [b, flip]) ∧
      c'.queries = c.queries ∧ c'.touched = insert (bankBase + 1) (insert bankBase c.touched) ∧
      c'.time = c.time + 7 ∧ ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg := by
  have h2pow : 4 ≤ 2 ^ w := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
  have hb1 : bReg.val ≠ 16 := fun h => hNe1 (Fin.ext h)
  have hb2 : bReg.val ≠ 17 := fun h => hNe2 (Fin.ext h)
  have d := straightCfgRun_dnq (w := w) (maxTime := maxTime) (flatLoadBoolPairCode bankBase bReg flip) c hProg hpc
    (by simp; omega)
    (by dsimp [flatLoadBoolPairCode, straightRunOK, straightStepOK]; fsp_simp_regs
        simp only [hb1, hb2, ↓reduceIte, hOne, hBVal]
        exact ⟨by unfold Fits at hFitB1 ⊢; omega, by unfold Fits; omega, trivial, hFitB1,
          by cases flip <;> (simp only [↓reduceIte, Bool.false_eq_true]; unfold Fits; omega),
          by cases b <;> cases flip <;> (simp only [↓reduceIte, Bool.false_eq_true]; unfold Fits; omega),
          trivial, trivial⟩)
  exact ⟨_, d.ramExec_eq, by simp [flatLoadBoolPairCode, straightCfgRun, straightCfgStep, hpc],
    by rw [packBits_two_bools hw b flip]; dsimp [flatLoadBoolPairCode]; fsp_simp_regs
       simp only [hb1, hb2, ↓reduceIte, hOne, hBVal, writeWords_cons, writeWords_nil],
    rfl, by dsimp [flatLoadBoolPairCode]; fsp_simp_regs; rw [hOne],
    by simp [flatLoadBoolPairCode, straightCfgRun, straightCfgStep],
    fun rg n1 n2 => straightCfgRun_reg_frame _ c rg
      (by simp [flatLoadBoolPairCode, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, n1, n2])⟩

/-- `26`-instruction `768`-bit `PrefixCtx` extractor into `ctxSlotAddr w slotWords`. -/
@[expose] def flatExtractCtx768Code (w slotWords basePC : ℕ) : RProg :=
  [.copy regStage regAPtr, .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0] ++
  streamAppendCode regStage regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 4)

@[simp] theorem flatExtractCtx768Code_length (w slotWords basePC : ℕ) :
    (flatExtractCtx768Code (r_A := r_A) w slotWords basePC).length = 26 := rfl

theorem flatExtractCtx768Code_progAllowed {tgtOK : ℕ → Prop} (w slotWords basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 26 → tgtOK t) :
    ProgAllowed (fun rg : RReg => !isProtectedCapReg rg) tgtOK (flatExtractCtx768Code w slotWords basePC) := by
  exact progAllowed_append (by simp [ProgAllowed, InstrAllowed, not_isProtectedCapReg_sys])
    (streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 4) rfl rfl rfl rfl rfl
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)))

theorem flatExtractCtx768Code_progSmallC {w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hEnd : basePC + 28 < immCapC) :
    ProgSmallC (flatExtractCtx768Code (r_A := r_A) w slotWords basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c768 : (768 : ℕ) < immCapC := by unfold immCapC; decide
  have hCtx : ctxSlotAddr w slotWords < immCapC := by
    have := G_geom.bank_lt_immCap (k := 15) (by decide); have := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  exact progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c0, c768, hCtx])
    (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (basePC + 4)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega))

theorem flatExtractCtx768Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w slotWords maxTime basePC : ℕ} {p : RProg}
    (G_geom : BankGeom w slotWords) (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hProg : ProgAt p basePC (flatExtractCtx768Code w slotWords basePC))
    (c : RCfg) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hSrcLt : c.data.regs regAPtr + wordsFor w 768 ≤ 4 * bankSz w)
    (ctx : PrefixCtx) (rem : List Bool) (nLen : ℕ)
    (hDec : BitCodec.decode (α := PrefixCtx) (unpackWords w c.data.mem (c.data.regs regAPtr) nLen) = some (ctx, rem))
    (hTime : c.time + 16136 ≤ maxTime) :
    ∃ c' : RCfg,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 26 ∧
      c'.data.mem = writeWords c.data.mem (ctxSlotAddr w slotWords) (packBits w (BitCodec.encode ctx)) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + 16136 ∧
      ∀ rg : RReg,
        rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFit768 : Fits w 768 := by
    have : 768 < 2 ^ 64 := by decide
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; unfold Fits; omega
  have hCtxEnd : ctxSlotAddr w slotWords + wordsFor w 768 ≤ 15 * bankSz w := by
    have := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  obtain ⟨hGe768, hEncEq⟩ := encode_prefixCtx_eq_take_768 hDec
  have hUnp768 : unpackWords w c.data.mem (c.data.regs regAPtr) 768 = BitCodec.encode ctx := by
    rw [hEncEq]; refine List.ext_getElem (by rw [unpackWords_length hw0, List.length_take_of_le hGe768]) fun i hi1 _ => ?_
    have hi768 : i < 768 := by rw [unpackWords_length hw0] at hi1; exact hi1
    have hiN : i < nLen := by have := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) nLen; omega
    rw [unpackWords_getElem hw0 _ _ _ i hi768, List.getElem_take, unpackWords_getElem hw0 _ _ _ i hiN]
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let b0 : RProg :=
    [.copy regStage regAPtr, .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0]
  have d0 := straightCfgRun_dnq (w := w) (maxTime := maxTime) b0 c hP0 hpc (by dsimp [b0]; omega)
    ⟨trivial, hFit768, by dsimp [straightStepOK]; unfold Fits; omega, Nat.two_pow_pos w, trivial⟩
  set s4 := straightCfgRun b0 c
  have hS4_t : s4.time = c.time + 4 := by simp [s4, b0, straightCfgRun, straightCfgStep]
  have hSAR : StreamAppendRegs (r := linkRegs rChain r_A)
      regStage regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
    ⟨by simp [sysReg_ne], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysReg_ne]⟩
  have hS4_St : s4.data.regs regStage = c.data.regs regAPtr := by dsimp [s4, b0]; fsp_simp_regs
  have hS4_AL : s4.data.regs regALen = 768 := by dsimp [s4, b0]; fsp_simp_regs
  have hS4_OP : s4.data.regs regOutPtr = ctxSlotAddr w slotWords := by dsimp [s4, b0]; fsp_simp_regs
  obtain ⟨c', eSA, hpc', _, hmem', hq', htc', ht', hFr'⟩ :=
    streamAppendCode_exec (spec := spec) (maxTime := maxTime) hw0 hSAR (by simpa using hP1) c.data.mem [] s4
      (by simp [s4, b0, straightCfgRun, straightCfgStep, hpc])
      (by dsimp [s4, b0]; fsp_simp_regs; exact hGInv.hZero)
      (by dsimp [s4, b0]; fsp_simp_regs; exact hGInv.hOne)
      (by dsimp [s4, b0]; fsp_simp_regs; exact hGInv.hW)
      (by dsimp [s4, b0]; fsp_simp_regs)
      (by simp [s4, b0, straightCfgRun, straightCfgStep, RAMData.set, packBits_nil, writeWords_nil])
      (by rw [hS4_St, hS4_AL, hS4_OP]; left; unfold ctxSlotAddr slotBase; omega)
      (by rw [hS4_AL]; exact hFit768) (by rw [hS4_St, hS4_AL]; unfold Fits; omega)
      (by rw [hS4_AL]; simpa using hFit768)
      (by rw [hS4_OP, hS4_AL]; unfold Fits; simp only [List.length_nil, Nat.zero_add]; omega)
      (by rw [hS4_AL, hS4_t]; omega)
  rw [hS4_OP, List.nil_append,
    show unpackWords w s4.data.mem (s4.data.regs regStage) (s4.data.regs regALen) = BitCodec.encode ctx by
      rw [hS4_St, hS4_AL]; exact hUnp768] at hmem'
  rw [hS4_St, hS4_AL, hS4_OP] at htc'; rw [hS4_AL, hS4_t] at ht'
  have hFrAll : ∀ rg : RReg,
      rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nSt, nAL, nOP, nSB, nCu, nT1, nT2, nT3⟩
    rw [hFr' rg (by simp [nSB, nCu, nT1, nT2, nT3])]
    exact straightCfgRun_reg_frame b0 c rg
      (by simp [b0, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, nSt, nAL, nOP, nSB])
  exact ⟨c', d0.ramExec_eq.trans eSA,
    globalStateInv_of_frameList hGInv hFrAll (by fsp_nm) (by fsp_nm) (by fsp_nm)
      (fun cls => by fin_cases cls <;> fsp_nm)
      (fun a => by rw [hmem']; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
      (fun a ha => by
        have h1 := htc' ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
        rcases h1 with (ha0 | ha1) | ha2; exact hGInv.hTouched a ha0; omega
        simp only [List.length_nil, Nat.zero_add] at ha2; omega),
    by omega, hmem', hq', by omega, hFrAll⟩

/-- Tight-description-budget wrapper around `BankedChainStages.step2AdvSubShared`. -/
@[expose] def step2AdvSubSharedTight {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  advSubWhere_withTightBits
    (step2AdvSubShared j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S)
    (sub.instrBitsBound + relocTransducer2BitsTight R +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000)
    (fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      step2MkCodeG_instrBits_tight true j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits R hr₀
        inMode paMode qFuel qFuel S.hQFuel1Small S.hQFuel2Small S.hInSmall basePC qUpPC hDonePC
        midPrimPC faultPC hEnd hQUp hHD hMid hFlt)

/-- Optional `17`-instruction top-input saver (`saveTopSlot28 = true`). -/
@[expose] def flatProlPreCode (w slotWords inBitLen basePC : ℕ) (saveTopSlot28 : Bool) : RProg :=
  if saveTopSlot28 then
    [.const regAPtr 1, .const regOutPtr (slotBase w slotWords 28), .const regALen (wordsFor w inBitLen)] ++
    copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
    zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11)
  else []

@[simp] theorem flatProlPreCode_length (w slotWords inBitLen basePC : ℕ) (saveTopSlot28 : Bool) :
    (flatProlPreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28).length =
      if saveTopSlot28 then 17 else 0 := by
  cases saveTopSlot28 <;> simp [flatProlPreCode, copyWordsCode_length, zeroWordsCode_length]

theorem flatProlPreCode_progAllowed {tgtOK : ℕ → Prop}
    (w slotWords inBitLen basePC : ℕ) (saveTopSlot28 : Bool)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + (if saveTopSlot28 then 17 else 0) → tgtOK t) :
    ProgAllowed (fun rg : RReg => !isProtectedCapReg rg) tgtOK
      (flatProlPreCode w slotWords inBitLen basePC saveTopSlot28) := by
  cases saveTopSlot28 with
  | false => simp [flatProlPreCode, ProgAllowed]
  | true =>
      dsimp only [flatProlPreCode]; simp only [↓reduceIte] at hIn ⊢
      exact progAllowed_append (progAllowed_append
        (by simp [ProgAllowed, InstrAllowed, not_isProtectedCapReg_sys])
        (by simp [copyWordsCode, ProgAllowed, InstrAllowed, not_isProtectedCapReg_sys,
              hIn (basePC + 4) (by omega) (by omega), hIn (basePC + 11) (by omega) (by omega)]))
        (zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen)
          (basePC + 11) (by simp [not_isProtectedCapReg_sys]) (by simp [not_isProtectedCapReg_sys])
          (hIn (basePC + 11 + 2) (by omega) (by omega)) (hIn (basePC + 11 + 6) (by omega) (by omega)))

theorem flatProlPreCode_progSmallC {w slotWords inBitLen basePC : ℕ}
    (G_geom : BankGeom w slotWords) (saveTopSlot28 : Bool)
    (hNw : 1 + wordsFor w inBitLen < immCapC) (hEnd : basePC + 18 < immCapC) :
    ProgSmallC (flatProlPreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28) := by
  cases saveTopSlot28 with
  | false => simp [flatProlPreCode, ProgSmallC]
  | true =>
      dsimp only [flatProlPreCode]; simp only [↓reduceIte]
      have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
      have hT28 : slotBase w slotWords 28 < immCapC := G_geom.slot_lt_immCap (by decide)
      exact progSmallC_append (progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c1, hT28, show wordsFor w inBitLen < immCapC by omega])
        (copyWordsCode_progSmallC _ _ _ _ _ _ _ (basePC + 3) (regSmall_sys _) (regSmall_sys _)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
        (zeroWordsCode_progSmallC _ _ _ _ 0 (1 + wordsFor w inBitLen) (basePC + 11) (regSmall_sys _)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega) (by omega))

theorem flatProlPreCode_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {w slotWords inBitLen maxTime basePC cap0 cap1 : ℕ} {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords) (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w) {p : RProg}
    (hProgPre : ProgAt p basePC (flatProlPreCode w slotWords inBitLen basePC saveTopSlot28))
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (c_prol : RCfg) (hGProl : GlobalStateInv w c_prol) (hpcProl : c_prol.pc = basePC)
    (hCap0Prol : c_prol.data.regs (capReg 0) = cap0) (hCap1Prol : c_prol.data.regs (capReg 1) = cap1)
    (hFR0 : ∀ i : Fin rChain, c_prol.data.regs (fR i) = 0)
    (hFA0 : ∀ k : Fin r_A, c_prol.data.regs (fA k) = 0) (hM0 : c_prol.data.mem 0 = inBitLen)
    (hMIn : ∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j])
    (hMZero : ∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0) (hQ0 : c_prol.queries = 0)
    (hTimePre : c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) ≤ maxTime) :
    ∃ c_p1 : RCfg,
      ramExec (spec := spec_out) w p maxTime c_prol = ramExec (spec := spec_out) w p maxTime c_p1 ∧
      GlobalStateInv w c_p1 ∧ c_p1.pc = basePC + (if saveTopSlot28 then 17 else 0) ∧
      c_p1.data.regs (capReg 0) = cap0 ∧ c_p1.data.regs (capReg 1) = cap1 ∧
      (∀ i : Fin rChain, c_p1.data.regs (fR i) = 0) ∧ (∀ k : Fin r_A, c_p1.data.regs (fA k) = 0) ∧
      (∀ a < 12 * bankSz w, c_p1.data.mem a = 0) ∧
      (saveTopSlot28 = true → unpackWords w c_p1.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_p1.queries = 0 ∧
      c_p1.time ≤ c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  cases saveTopSlot28 with
  | false =>
      have hIB0 : inBitLen = 0 := hInZeroFalse rfl
      exact ⟨c_prol, rfl, hGProl, by simp [hpcProl], hCap0Prol, hCap1Prol, hFR0, hFA0,
        fun a _ => by by_cases ha0 : a = 0; subst ha0; rw [hM0, hIB0]
                      exact hMZero a (by rw [hIB0, wordsFor_zero]; omega),
        fun h => Bool.noConfusion h, hQ0, by simp⟩
  | true =>
      dsimp only [flatProlPreCode] at hProgPre; simp only [↓reduceIte] at hProgPre hTimePre
      obtain ⟨hPre01, hPreZero0⟩ := ProgAt.split_append hProgPre
      obtain ⟨hPreConsts, hPreCopy0⟩ := ProgAt.split_append hPre01
      let nw := wordsFor w inBitLen; have hNwSlot : nw ≤ 2 * slotWords := hInSlot rfl
      let t28 := slotBase w slotWords 28
      have hT28Ge : 14 * bankSz w + 28 * slotWords ≤ t28 := by unfold t28 slotBase; omega
      have hT28End : t28 + nw ≤ 15 * bankSz w := by have := G_geom.hSlot_fit; unfold t28 slotBase; omega
      let b0 : RProg := [.const regAPtr 1, .const regOutPtr t28, .const regALen nw]
      have d0 := straightCfgRun_dnq (w := w) (maxTime := maxTime) b0 c_prol hPreConsts hpcProl
        (by dsimp [b0]; omega)
        (by dsimp [b0, straightRunOK, straightStepOK]
            exact ⟨by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega,
              by unfold Fits; omega, by unfold Fits; dsimp [nw]; omega, trivial⟩)
      set s3 := straightCfgRun b0 c_prol
      have hS3_t : s3.time = c_prol.time + 3 := by simp [s3, b0, straightCfgRun, straightCfgStep]
      have hCWR : CopyWordsRegs (r := linkRegs rChain r_A)
          regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 :=
        ⟨by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne,
         by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne, by fsp_ne⟩
      have hAP3 : s3.data.regs regAPtr = 1 := by dsimp [s3, b0]; fsp_simp_regs
      have hOP3 : s3.data.regs regOutPtr = t28 := by dsimp [s3, b0]; fsp_simp_regs
      have hAL3 : s3.data.regs regALen = nw := by dsimp [s3, b0]; fsp_simp_regs
      have hO3 : s3.data.regs regOne = 1 := by dsimp [s3, b0]; fsp_simp_regs; exact hGProl.hOne
      obtain ⟨s4, e3, hpc4, hmem4, hq4, htc4, ht4, hfr4⟩ :=
        copyWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hCWR
          (by simpa [Nat.add_assoc] using hPreCopy0) s3
          (by simp [s3, b0, straightCfgRun, straightCfgStep, hpcProl]) hO3
          (by rw [hAP3, hAL3, hOP3]; exact Or.inl (by dsimp [nw]; omega))
          (by rw [hAP3, hAL3]; unfold Fits; dsimp [nw]; omega)
          (by rw [hOP3, hAL3]; unfold Fits; omega) (by rw [hAL3, hS3_t]; dsimp [nw]; omega)
      rw [hAP3, hOP3, hAL3] at hmem4 htc4; rw [hAL3, hS3_t] at ht4
      obtain ⟨s5, e4, hpc5, hmem5, hq5, htc5, ht5, hfr5⟩ :=
        zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) regZero regOne regTmp1
          regTmp2 (by simp [sysReg_ne]) 0 (1 + nw) (basePC + 11)
          (by unfold Fits; rw [Nat.zero_add]; dsimp [nw]; omega)
          (by simpa [copyWordsCode_length, Nat.add_assoc] using hPreZero0) s4 (by omega)
          ((hfr4 regZero (by fsp_ne) (by fsp_ne) (by fsp_ne)).trans (by dsimp [s3, b0]; fsp_simp_regs; exact hGProl.hZero))
          ((hfr4 regOne (by fsp_ne) (by fsp_ne) (by fsp_ne)).trans hO3) (by dsimp [nw] at ht4 ⊢; omega)
      have hFr5 : ∀ rg : RReg, rg ∉ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List _) →
          s5.data.regs rg = c_prol.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nAP, nOP, nAL, nCu, nT1, nT2⟩
        rw [hfr5 rg nT1 nT2, hfr4 rg nCu nT1 nT2]
        exact straightCfgRun_reg_frame b0 c_prol rg
          (by simp [b0, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, nAP, nOP, nAL])
      have hUnpT28 : unpackWords w s5.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x := by
        change unpackWords w s5.data.mem t28 inBitLen = BitCodec.encode x; rw [← hInEq]
        refine (unpackWords_congr w t28 _ fun j hj => ?_).trans
          (unpackWords_writeWords_packBits hw0 (fun _ => 0) t28 (BitCodec.encode x))
        rw [hInEq] at hj
        have hjP : j < (packBits w (BitCodec.encode x)).length := by rw [packBits_length hw0, hInEq]; exact hj
        rw [hmem5]; unfold zeroMemRange; simp only [show ¬ (0 ≤ t28 + j ∧ t28 + j < 0 + (1 + nw)) by omega, ↓reduceIte]
        rw [hmem4]; dsimp [s3, b0, straightCfgRun, straightCfgStep, RAMData.set]; unfold copyWordsMem
        simp only [show t28 ≤ t28 + j ∧ t28 + j < t28 + nw by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [hMIn j hjP, writeWords_in _ _ _ j hjP]
      exact ⟨s5, d0.ramExec_eq.trans (e3.trans e4),
        globalStateInv_of_frameList hGProl hFr5 (by fsp_nm) (by fsp_nm) (by fsp_nm)
          (fun cls => by fin_cases cls <;> fsp_nm)
          (fun a => by
            rw [hmem5]; unfold zeroMemRange; split_ifs; exact Nat.two_pow_pos w
            rw [hmem4]; dsimp [s3, b0, straightCfgRun, straightCfgStep, RAMData.set]; unfold copyWordsMem
            split_ifs <;> exact hGProl.hMemFits _)
          (fun a ha => by
            rw [htc5] at ha; rcases Finset.mem_union.1 ha with ha4 | haZ
            · rcases Finset.mem_union.1 (htc4 ha4) with ha0S | haD
              · rcases Finset.mem_union.1 ha0S with ha0 | haS
                · exact hGProl.hTouched a ha0
                · simp only [Finset.mem_Ico] at haS; dsimp [nw] at haS; omega
              · simp only [Finset.mem_Ico] at haD; omega
            · simp only [Finset.mem_Ico] at haZ; dsimp [nw] at haZ; omega),
        by simp only [↓reduceIte]; omega,
        (hFr5 (capReg 0) (by fsp_nm)).trans hCap0Prol, (hFr5 (capReg 1) (by fsp_nm)).trans hCap1Prol,
        fun i => (hFr5 (fR i) (by fsp_nm)).trans (hFR0 i),
        fun k => (hFr5 (fA k) (by fsp_nm)).trans (hFA0 k),
        fun a ha => by
          rw [hmem5]; unfold zeroMemRange; split_ifs with hZ; rfl
          rw [hmem4]; dsimp [s3, b0, straightCfgRun, straightCfgStep, RAMData.set]; unfold copyWordsMem
          simp only [show ¬ (t28 ≤ a ∧ a < t28 + nw) by omega, ↓reduceIte]; exact hMZero a (by omega),
        fun _ => hUnpT28, by rw [hq5, hq4]; exact hQ0,
        by simp only [↓reduceIte]; change s5.time ≤ c_prol.time + (11 * nw + 20); omega⟩

end SharedGadgetsAndStep2

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore
