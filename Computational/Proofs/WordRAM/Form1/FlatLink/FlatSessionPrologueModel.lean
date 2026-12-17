/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop -- proof-setup: allow-public-import RAMKindBudgetAt, GlobalStateInv, BankGeom, IsSavedAbove, IsSavedMemAbove, ProgAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import FlatHybMPrimEnv, flatRShift, flatCtrl, flatSlot, fc*, embFlatR2, fAAdv, ramRunHaltsFlat, RAMPhaseHaltsFlat, relocCallUnit2ALen, relocPhaseBitsTight, relocTransducer2BitsTight appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import foldSub, bankSz, rChain, ProgSmallC appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import topSlot28 appears in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import capReg, sysReg, fA, fR, linkRegs, unpackWords, wordsFor appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt appears in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-! # Flat Bank-`0..3` Model → Session Prologue & Stage-2 Coroutine (`FlatSessionPrologueModel`) -/

public section
set_option autoImplicit false
namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt TwoStageRAMTransducer
  TwoStageWireSpec ansBudgetSum decodeOrDefault evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrPreCost ramLoad ramRunHaltsAt ramRunWithin ramStep ramStepWithin
  restrictAnsAt specAnsAt unpackWords wordsFor writeWords)
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (encode_prefixCtx_eq_take_768)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CoupPure ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_sys exec_branch_eq_false exec_const exec_jump
  fA fR fR_ne_fA isProtectedCapReg linkRegs packBits_length packBits_mem_lt packBits_nil
  queryDispatchLen ramDataFits_ramLoad regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_mono writeWords_cons writeWords_in
  writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advDispLeaves advHaltSitesAux advQuerySitesAux compileAdvBodyAux
  compileAdvBodyAux_length compileAdvUnit compileAdvUnit_length_le compileHaltStub
  compileHaltStubs compileHaltStubs_length compileQueryStub compileQueryStubsAux
  compileQueryStubsAux_length progAllowed_append progAllowed_cons progAllowed_nil
  unpackWords_writeWords_packBits zeroMemRange zeroWordsCode zeroWordsCode_exec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_exec
  regHubCaller)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_fA
  isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regRetIdx)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv IsSavedAbove
  IsSavedMemAbove ProgSmallC bankSz ctxSlotAddr foldSub hrChain hubBuf1Addr hubBuf2Addr
  isHubSavedReg_of_isSavedAbove isSavedAbove_ne_fA isSavedAbove_ne_low_fR
  isSavedAbove_ne_sys_work isSavedMemAbove_not_hub rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB IsSavedBelow IsSavedMemBelow
  foldSub_bind foldSub_pure upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callInstrLen2 callOff2 callOff2_zero
  relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (binTreeAux_length_of_eq_len)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (shortAnsNonemptyAt_sum topSlot28)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (fAAdv_ne_capReg
  fAAdv_ne_sysReg flatEvalRAMPhase_eq_runWithin flatRamLoad_props fsp_bank_outEnd_le
  fsp_bank_outGe fsp_bank_writeWords_mem fsp_isSavedAbove0_ne_fA_or_sys
  fsp_isSavedMemAbove0_not_lt4 fsp_mkGInv_bank fsp_mkGInv_frame fsp_notMem5_cap fsp_notMem5_fA
  ramDataFits_of_stepWithin_halt_fl ramDataFits_of_stepWithin_next_fl)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat callDispLeaves2A compileCallBodyAux2A compileCallBodyAux2A_length
  compileCallHStubA compileCallHStubsAuxA compileCallHStubsAuxA_length compileCallInstr2A
  compileCallQStubA compileCallQStubsAuxA compileCallQStubsAuxA_length embFlatR1
  embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl embFlatR1_ne_sys embFlatR1_val
  embFlatR2 embFlatR2_injective embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl embFlatR2_ne_sys
  embFlatR2_val fAAdv fAAdv_val fcBank2 fcBit2 fcFuel2P fcHybOwner fcHybSaveOut fcPaused
  fcR1SaveOut fcR1SaveQLen fcR1SaveRet fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl
  flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatCtrl_val flatExtractCtx768Code
  flatExtractCtx768Code_exec flatHybCallCode flatHybCallCode_length flatLoadBoolPairCode
  flatLoadEmptyCode flatLoadEmptyCode_exec flatLoadFlipCode flatLoadFlipCode_exec flatRShift
  flatSlot flatSlot_end_le_four_bank flatSlot_ge_three_bank isHubSavedReg_flatCtrl
  isSavedAbove_ne_flatCtrl ramRunHaltsFlat ramRunHaltsFlat_counters_le regHubCaller_val
  reg_ne_of_val reg_not_mem_of_val relocCallUnit2A relocCallUnit2ALen
  relocCallUnit2A_exec_foldQB relocCallUnit2A_length relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatR1GameQCode)
local macro "fre_val" : tactic =>
  `(tactic| (
    have _ : rChain = 2176 := rfl
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regSrcB, regTmp1, regTmp2, regTmp3, regStage, regPaused, regCur,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBank2, fcFuel2P,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))
/-- Shorthand for the flat Bank-`0..3` linked RAM configuration type. -/
abbrev FlatCfg (r_A : ℕ) := RAMCfg (linkRegs rChain (flatRShift + r_A))
/-- Parametric bank register + memory embedding invariant for `R₁` at `[r1Base, r1Base + r1Sz)`. -/
abbrev FlatR1BAt (r1Base r1Sz : ℕ) {r_A r₁ : ℕ} (hr₁ : r₁ ≤ 256) (d : RAMData r₁)
    (c : FlatCfg r_A) : Prop :=
  (∀ i : Fin r₁, c.data.regs (embFlatR1 hr₁ i) = d.regs i) ∧
  (∀ u < r1Sz, c.data.mem (r1Base + u) = d.mem u)
/-- Bank-`2` register + memory embedding invariant for `R₂`. -/
abbrev FlatR2B (w : ℕ) {r_A r₂ : ℕ} (hr₂ : r₂ ≤ 256) (d : RAMData r₂) (c : FlatCfg r_A) : Prop :=
  (∀ i : Fin r₂, c.data.regs (embFlatR2 hr₂ i) = d.regs i) ∧
  (∀ u < bankSz w, c.data.mem (2 * bankSz w + u) = d.mem u)
/-- Parent preservation predicate at depth `0` for `FlatCfg r_A`. -/
abbrev ParentPres0 {r_A : ℕ} (w slotWords : ℕ) {σ_ext : Type}
    (parentInv : σ_ext → FlatCfg r_A → Prop) : Prop :=
  ∀ {st : σ_ext} {c₁ c₂ : FlatCfg r_A}, parentInv st c₁ →
    (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
    parentInv st c₂
section RegLists
variable {r_A : ℕ}
local notation "FReg" => Fin (linkRegs rChain (flatRShift + r_A))
abbrev QRegs : List FReg := [regAPtr, regALen, regAOut, regRetIdx, regTmp1]
abbrev PreExitRegs : List FReg :=
  [fcPaused, regAPtr, regALen, regOutPtr, regOutLen, regStage,
   regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3]
abbrev GameRetRegs : List FReg :=
  [regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
   regCur, regTmp1, regTmp2, regTmp3, regRetIdx]
abbrev R1GameQRegs (fuelIdx : ℕ) (hf : fuelIdx < 32) : List FReg :=
  [flatCtrl fuelIdx hf, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
   regOutPtr, regOutLen, regStage, regALen, regBank,
   regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3]
abbrev AdvRetRegs (outLen : Fin r_A) : List FReg :=
  [regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
   regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv outLen]
abbrev AdvHaltRegs (bIdx phIdx : ℕ) (hb : bIdx < 32) (hp : phIdx < 32) : List FReg :=
  [flatCtrl bIdx hb, regBank, regTmp1, flatCtrl phIdx hp]
abbrev Adv4Regs : List FReg := [regAPtr, regALen, regAOut, regRetIdx]
end RegLists
/-! ## §1. Pre-Proved Register Disjointness & Membership Lemmas -/
section RegDisj
variable {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
local notation "FReg" => Fin (linkRegs rChain (flatRShift + r_A))
local notation "CapR" => capReg (r_R := rChain) (r_A := flatRShift + r_A)
local notation "FA" => fA (r_R := rChain) (r_A := flatRShift + r_A)
local notation "FR" => fR (r_R := rChain) (r_A := flatRShift + r_A)
local notation "FC" => flatCtrl (r_A := r_A)
theorem flatSys_ne_tmp1 (k : ℕ) (hk : k < 22 := by decide) (hNe : k ≠ 16 := by decide) :
    sysReg (r_R := rChain) (r_A := flatRShift + r_A) k hk ≠ regTmp1 := sysReg_ne hNe
theorem flatCap_ne_sys (cls : Fin 4) (k : ℕ) (hk : k < 22 := by decide)
    (hNe : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 := by decide) : CapR cls ≠ sysReg k hk :=
  capReg_ne_sys cls hNe.1 hNe.2.1 hNe.2.2.1 hNe.2.2.2
theorem flatCap_ne_r1 (cls : Fin 4) (i : Fin r₁) : CapR cls ≠ embFlatR1 hr₁ i := capReg_ne_fA cls _
theorem flatCap_ne_ctrl (cls : Fin 4) (ci : ℕ) (hci : ci < 32 := by decide) :
    CapR cls ≠ FC ci hci := capReg_ne_fA cls _
theorem flatCap_ne_hubCaller (cls : Fin 4) : CapR cls ≠ regHubCaller hrChain :=
  reg_ne_of_val (by fre_val)
theorem flatCtrl_ne_hubCaller (ci : ℕ) (hci : ci < 32 := by decide) :
    FC ci hci ≠ regHubCaller hrChain := reg_ne_of_val (by fre_val)
theorem embFlatR1_ne_hubCaller (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    embFlatR1 (r_A := r_A) hr₁ i ≠ regHubCaller hrChain := reg_ne_of_val (by fre_val)
theorem embFlatR2_ne_hubCaller (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ regHubCaller hrChain := reg_ne_of_val (by fre_val)
theorem fAAdv_ne_hubCaller (j : Fin r_A) : fAAdv j ≠ regHubCaller hrChain := reg_ne_of_val (by fre_val)
theorem flatFR_ne_r1 (i : Fin rChain) (j : Fin r₁) : FR i ≠ embFlatR1 hr₁ j := fR_ne_fA i _
theorem flatFR_ne_sys (i : Fin rChain) (k : ℕ) (hk : k < 22 := by decide) :
    FR i ≠ sysReg k hk := (sysReg_ne_fR k hk i).symm
theorem flatFR_ne_ctrl (i : Fin rChain) (ci : ℕ) (hci : ci < 32 := by decide) :
    FR i ≠ FC ci hci := fR_ne_fA i _
theorem flatFR_ne_fAAdv (i : Fin rChain) (j : Fin r_A) : FR i ≠ fAAdv j := fR_ne_fA i _
theorem flatFA_ne_of_val {k₁ k₂ : Fin (flatRShift + r_A)} (h : k₁.val ≠ k₂.val) :
    FA k₁ ≠ FA k₂ := reg_ne_of_val (by fre_val)
theorem flatFA_ne_sys (k : Fin (flatRShift + r_A)) (s : ℕ) (hs : s < 22 := by decide) :
    FA k ≠ sysReg s hs := (sysReg_ne_fA s hs k).symm
theorem flatCtrl_ne_sys_all (ci : ℕ) (hci : ci < 32 := by decide) (k : ℕ) (hk : k < 22 := by decide) :
    FC ci hci ≠ sysReg k hk := (sysReg_ne_fA k hk _).symm
theorem flatCtrl_ne {c₁ c₂ : ℕ} (h₁ : c₁ < 32 := by decide) (h₂ : c₂ < 32 := by decide)
    (hne : c₁ ≠ c₂ := by decide) : FC c₁ h₁ ≠ FC c₂ h₂ := flatCtrl_ne_flatCtrl h₁ h₂ hne
theorem flatCtrl_ne_s {ci k : ℕ} (hci : ci < 32 := by decide) (hk : k < 22 := by decide) :
    FC ci hci ≠ sysReg k hk := (sysReg_ne_fA k hk _).symm
theorem embFlatR2_ne_ctrl (i : Fin r₂) {ci : ℕ} (hci : ci < 32 := by decide) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ FC ci hci := embFlatR2_ne_flatCtrl hr₂ i ci hci
theorem embFlatR2_ne_s (i : Fin r₂) {k : ℕ} (hk : k < 22 := by decide) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ sysReg k hk := embFlatR2_ne_sys hr₂ i k hk
theorem flatSys_notMem_qRegs (k : ℕ) (hk : k < 22 := by decide)
    (h : k ∉ ([10, 11, 12, 13, 16] : List ℕ) := by decide) :
    sysReg (r_R := rChain) (r_A := flatRShift + r_A) k hk ∉ (QRegs : List FReg) :=
  reg_not_mem_of_val (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; fre_val)
theorem flatFA_notMem_qRegs (k : Fin (flatRShift + r_A)) :
    FA k ∉ (QRegs : List FReg) := reg_not_mem_of_val (by fre_val)
theorem flatCap_notMem_qRegs (cls : Fin 4) :
    CapR cls ∉ (QRegs : List FReg) := reg_not_mem_of_val (by fre_val)
theorem flatCap_notMem_preExit (cls : Fin 4) :
    CapR cls ∉ (PreExitRegs : List FReg) := reg_not_mem_of_val (by fre_val)
theorem flatFA_notMem_preExit (k : Fin (flatRShift + r_A)) (hk : FA k ≠ fcPaused) :
    FA k ∉ (PreExitRegs : List FReg) := by simp [List.mem_cons, hk, (sysReg_ne_fA _ _ _).symm]
private theorem isSavedAbove0_ne_elem {rg x : FReg} (hAbv : IsSavedAbove 0 0 rg)
    (hx : (∃ k : Fin (flatRShift + r_A), x = fA k) ∨
      ∃ (k : ℕ) (hk : k < 22), x = sysReg k hk ∧ k ∉ ([0, 1, 2, 6, 7, 8, 9] : List ℕ)) :
    rg ≠ x := by
  rcases hx with ⟨k, rfl⟩ | ⟨k, hk, rfl, hN⟩
  · exact isSavedAbove_ne_fA hAbv k
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hN
    exact isSavedAbove_ne_sys_work hAbv hk ⟨hN.1, hN.2.1, hN.2.2.1⟩
      ⟨hN.2.2.2.1, hN.2.2.2.2.1, hN.2.2.2.2.2.1, hN.2.2.2.2.2.2⟩
local macro "fre_saved_nm" : tactic =>
  `(tactic| (
    simp only [GameRetRegs, R1GameQRegs, AdvRetRegs, AdvHaltRegs, QRegs, Adv4Regs,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    repeat' apply And.intro
    all_goals first
      | exact isSavedAbove0_ne_elem ‹IsSavedAbove 0 0 _› (Or.inl ⟨_, rfl⟩)
      | exact isSavedAbove0_ne_elem ‹IsSavedAbove 0 0 _› (Or.inr ⟨_, _, rfl, by decide⟩)))
theorem flatCap_notMem_gameRet (cls : Fin 4) :
    CapR cls ∉ (GameRetRegs : List FReg) := reg_not_mem_of_val (by fre_val)
theorem flatFA_notMem_gameRet (k : Fin (flatRShift + r_A)) :
    FA k ∉ (GameRetRegs : List FReg) := reg_not_mem_of_val (by fre_val)
theorem flatCap_notMem_r1GameQ (fuelIdx : ℕ) (hFuelIdx : fuelIdx < 32 := by decide) (cls : Fin 4) :
    CapR cls ∉ R1GameQRegs fuelIdx hFuelIdx := reg_not_mem_of_val (by fre_val)
theorem flatFA_notMem_r1GameQ (fuelIdx : ℕ) (hFuelIdx : fuelIdx < 32 := by decide)
    (k : Fin (flatRShift + r_A))
    (hk : k.val ≠ 512 + fuelIdx ∧ k.val ≠ 525 ∧ k.val ≠ 526 ∧ k.val ≠ 527 ∧ k.val ≠ 532) :
    FA k ∉ R1GameQRegs fuelIdx hFuelIdx := reg_not_mem_of_val (by fre_val)
theorem flatCap_notMem_advRet (cls : Fin 4) (outLen : Fin r_A) :
    CapR cls ∉ AdvRetRegs outLen := reg_not_mem_of_val (by fre_val)
theorem flatFA_notMem_advRet (k : Fin (flatRShift + r_A)) (hk : k.val < flatRShift)
    (outLen : Fin r_A) : FA k ∉ AdvRetRegs outLen := by
  dsimp only [flatRShift] at hk; exact reg_not_mem_of_val (by fre_val)
theorem flatCtrl_notMem_advRet (ci : ℕ) (hci : ci < 32 := by decide) (outLen : Fin r_A) :
    FC ci hci ∉ AdvRetRegs outLen :=
  flatFA_notMem_advRet _ (by dsimp [flatRShift]; omega) outLen
theorem flatFR_notMem_advRet (i : Fin rChain) (outLen : Fin r_A) :
    FR i ∉ AdvRetRegs outLen := reg_not_mem_of_val (by fre_val)
theorem flatCap_notMem_advHalt (bIdx phIdx : ℕ) (hb : bIdx < 32 := by decide)
    (hp : phIdx < 32 := by decide) (cls : Fin 4) :
    CapR cls ∉ AdvHaltRegs bIdx phIdx hb hp := reg_not_mem_of_val (by fre_val)
theorem flatFA_notMem_advHalt (bIdx phIdx : ℕ) (hb : bIdx < 32 := by decide)
    (hp : phIdx < 32 := by decide) (k : Fin (flatRShift + r_A))
    (h1 : k.val ≠ 512 + bIdx) (h2 : k.val ≠ 512 + phIdx) :
    FA k ∉ AdvHaltRegs bIdx phIdx hb hp := reg_not_mem_of_val (by fre_val)
theorem flatCtrl_notMem_advHalt (bIdx phIdx ci : ℕ) (hb : bIdx < 32 := by decide)
    (hp : phIdx < 32 := by decide) (hci : ci < 32 := by decide)
    (h1 : ci ≠ bIdx := by decide) (h2 : ci ≠ phIdx := by decide) :
    FC ci hci ∉ AdvHaltRegs bIdx phIdx hb hp :=
  flatFA_notMem_advHalt bIdx phIdx hb hp _ (by dsimp; omega) (by dsimp; omega)
theorem flatFR_notMem_advHalt (bIdx phIdx : ℕ) (hb : bIdx < 32 := by decide)
    (hp : phIdx < 32 := by decide) (i : Fin rChain) :
    FR i ∉ AdvHaltRegs bIdx phIdx hb hp := reg_not_mem_of_val (by fre_val)
theorem flatCap_notMem_adv4 (cls : Fin 4) :
    CapR cls ∉ (Adv4Regs : List FReg) := reg_not_mem_of_val (by fre_val)
theorem flatFA_notMem_adv4 (k : Fin (flatRShift + r_A)) :
    FA k ∉ (Adv4Regs : List FReg) := reg_not_mem_of_val (by fre_val)
theorem flatFR_notMem_adv4 (i : Fin rChain) :
    FR i ∉ (Adv4Regs : List FReg) := reg_not_mem_of_val (by fre_val)
theorem flatFA_ne_r2Work (k : Fin (flatRShift + r_A))
    (hk : k.val < 256 ∨ (512 ≤ k.val ∧ k.val ≠ 512 ∧ k.val ≠ 513 ∧
      k.val ≠ 529 ∧ k.val ≠ 530 ∧ k.val ≠ 531 ∧ k.val ≠ 532 ∧ k.val ≠ 533)) :
    FA k ≠ fcHybSaveOut ∧ FA k ≠ fcHybOwner ∧ FA k ≠ FC 21 (by decide) ∧ FA k ≠ fcR2SaveOut ∧
    FA k ≠ fcR2SaveRet ∧ FA k ≠ fcR2SaveQLen ∧ FA k ≠ fcR2SavePh ∧ ∀ i : Fin r₂, FA k ≠ embFlatR2 hr₂ i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => flatFA_ne_of_val (by dsimp [embFlatR2]; have := i.isLt; omega)⟩
  all_goals exact flatFA_ne_of_val (by dsimp [fcHybSaveOut, fcHybOwner, fcR2SaveOut, fcR2SaveRet,
    fcR2SaveQLen, fcR2SavePh, flatCtrl]; omega)
end RegDisj
local macro "fre_saved_nm" : tactic =>
  `(tactic| (
    simp only [GameRetRegs, R1GameQRegs, AdvRetRegs, AdvHaltRegs, QRegs, Adv4Regs,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    repeat' apply And.intro
    all_goals first
      | exact isSavedAbove0_ne_elem ‹IsSavedAbove 0 0 _› (Or.inl ⟨_, rfl⟩)
      | exact isSavedAbove0_ne_elem ‹IsSavedAbove 0 0 _› (Or.inr ⟨_, _, rfl, by decide⟩)))
/-- Fast O(1) flat Bank-`0..3` register disequality & non-membership tactic shared across
Model and CLI Bank-`0..3` execution proofs. -/
macro "fsp_fne" : tactic => `(tactic|
  first
  | exact flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)
  | exact flatCap_ne_ctrl _ _ (by decide)
  | exact flatCap_ne_sys _ _ (by decide)
  | exact flatCap_ne_r1 _ _
  | exact flatCtrl_ne_sys _ (by decide) _ (by decide)
  | exact flatCtrl_ne_sys _ _ _ (by decide)
  | exact flatCtrl_ne_hubCaller _ (by decide)
  | exact fAAdv_ne_sysReg _ _ (by decide)
  | exact fAAdv_ne_hubCaller _
  | exact flatCtrl_ne_fAAdv _ (by decide) _
  | exact (flatCtrl_ne_fAAdv _ (by decide) _).symm
  | exact (fAAdv_ne_capReg _ _).symm
  | exact embFlatR1_ne_sys _ _ _ (by decide)
  | exact embFlatR2_ne_sys _ _ _ (by decide)
  | exact embFlatR1_ne_flatCtrl _ _ _ (by decide)
  | exact embFlatR2_ne_flatCtrl _ _ _ (by decide)
  | exact (embFlatR1_ne_flatCtrl _ _ _ (by decide)).symm
  | exact (embFlatR1_ne_flatCtrl _ _ _ _).symm
  | exact (embFlatR2_ne_flatCtrl _ _ _ (by decide)).symm
  | exact embFlatR1_ne_fAAdv _ _ _
  | exact (embFlatR1_ne_fAAdv _ _ _).symm
  | exact embFlatR2_ne_fAAdv _ _ _
  | exact (embFlatR2_ne_fAAdv _ _ _).symm
  | exact (embFlatR1_ne_embFlatR2 _ _ _ _).symm
  | exact flatFR_ne_sys _ _ (by decide)
  | exact flatFR_ne_ctrl _ _ (by decide)
  | exact flatFR_ne_r1 _ _
  | exact flatFR_ne_fAAdv _ _
  | exact flatFA_notMem_gameRet _
  | exact flatCap_notMem_gameRet _
  | exact flatFA_notMem_qRegs _
  | exact flatCap_notMem_qRegs _
  | exact flatCap_notMem_advHalt _ _ (by decide) (by decide) _
  | exact flatFR_notMem_advHalt _ _ (by decide) (by decide) _
  | exact flatCap_notMem_r1GameQ 8 (by decide) _
  | exact flatCap_notMem_r1GameQ 9 (by decide) _
  | exact flatCap_notMem_preExit _
  | exact flatCap_notMem_adv4 _
  | exact flatFR_notMem_adv4 _
  | exact flatCap_notMem_advRet _ _
  | exact flatFR_notMem_advRet _ _
  | exact flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) _
  | exact fsp_notMem5_cap _
  | exact fsp_notMem5_fA _
  | fsp_ne
  | fsp_nm)
/-! ## §2. Shared `ProgAt`, `foldSub`, Arithmetic, & Frame Helpers -/
section BasicExec
theorem mul_sub_succ_split (c n k : ℕ) (h : k + 1 ≤ n) :
    c * (n - k) = c + c * (n - (k + 1)) := by
  rw [show n - k = 1 + (n - (k + 1)) by omega, Nat.mul_add, Nat.mul_one]
theorem flatCli_t28_congr {In_top : Type} [BitCodec In_top]
    {w slotWords inBitLen : ℕ} {saveTopSlot28 : Bool} {x : In_top} {mem₁ mem₂ : ℕ → ℕ}
    (h1 : saveTopSlot28 = true →
      unpackWords w mem₁ (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hEq : ∀ j, j < wordsFor w inBitLen →
      mem₂ (topSlot28 w slotWords + j) = mem₁ (topSlot28 w slotWords + j)) :
    saveTopSlot28 = true →
      unpackWords w mem₂ (topSlot28 w slotWords) inBitLen = BitCodec.encode x := fun hS =>
  (unpackWords_congr w (topSlot28 w slotWords) inBitLen hEq).trans (h1 hS)
theorem progAt_append_eq {r : ℕ} {p a b : RAMProgram r} {off off' : ℕ}
    (ha : ProgAt p off a) (hb : ProgAt p off' b) (hOff : off + a.length = off') :
    ProgAt p off (a ++ b) := by
  intro i hi; rw [List.length_append] at hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h]; exact ha i h
  · rw [List.getElem_append_right (Nat.not_lt.mp h), show off + i = off' + (i - a.length) by omega]
    exact hb (i - a.length) (by omega)
theorem progAt_fl_cons {r : ℕ} {p seg : RAMProgram r} {rest : List (RAMProgram r)} {off : ℕ}
    (off' : ℕ) (h : ProgAt p off (seg :: rest).flatten) (hEq : off + seg.length = off') :
    ProgAt p off seg ∧ ProgAt p off' rest.flatten := by
  rw [List.flatten_cons] at h; obtain ⟨h1, h2⟩ := ProgAt.split_append h; exact ⟨h1, hEq ▸ h2⟩
end BasicExec
section FoldSubHelpers
variable {ιP ιG ιOut : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
  {spec_out : OracleSpec ιOut}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {bP : Prim.Domain → ℕ} {bG : G.Domain → ℕ} {bOut : spec_out.Domain → ℕ}
  {σ α β : Type}
variable
  {simP : (q : Prim.Domain) →
    OracleComp (unifSpec + specAnsAt spec_out bOut) { a : Prim.Range q // ShortAnsAt Prim bP q a }}
  {stepG : (q : G.Domain) → σ →
    ({ a : G.Range q // ShortAnsAt G bG q a } → σ →
      OracleComp (unifSpec + specAnsAt spec_out bOut) β) →
    OracleComp (unifSpec + specAnsAt spec_out bOut) β}
local notation "OOut" => OracleComp (unifSpec + specAnsAt spec_out bOut)
local notation "simPG" => simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bP bG))
theorem foldSub_congr_halt {K₁ K₂ : α → σ → OOut β}
    {mx : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bP bG)) α} {st : σ}
    (hK : ∀ a st', K₁ a st' = K₂ a st') :
    foldSub simP stepG K₁ mx st = foldSub simP stepG K₂ mx st := by
  have : K₁ = K₂ := funext fun a => funext (hK a); rw [this]
/-- Unfolds `foldSub` across a uniform-coin `unifSpec` query bind. -/
theorem foldSub_step_rand {K : α → σ → OOut β}
    {mx : OracleComp (unifSpec + (Prim + G)) α} {n : ℕ}
    {cont : Fin (n + 1) → OracleComp (unifSpec + (Prim + G)) α} {st : σ}
    (hEq : mx = ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl n) :
        OracleComp (unifSpec + (Prim + G)) (Fin (n + 1))) >>= cont)) :
    foldSub simP stepG K (simPG mx) st =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out bOut) (.inl n) :
        OOut (Fin (n + 1))) >>= fun v => foldSub simP stepG K (simPG (cont v)) st) := by
  rw [hEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl
/-- Unfolds `foldSub` across a primitive `Prim` query bind (`.inr (.inl pq)`). -/
theorem foldSub_step_prim {K : α → σ → OOut β}
    {mx : OracleComp (unifSpec + (Prim + G)) α} {pq : Prim.Domain}
    {cont : Prim.Range pq → OracleComp (unifSpec + (Prim + G)) α}
    {rhs : { a : Prim.Range pq // ShortAnsAt Prim bP pq a } → OOut β} {st : σ}
    (hEq : mx = ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inr (.inl pq)) :
        OracleComp (unifSpec + (Prim + G)) (Prim.Range pq)) >>= cont))
    (hCont : ∀ ans : { a : Prim.Range pq // ShortAnsAt Prim bP pq a },
      foldSub simP stepG K (simPG (cont ans.1)) st = rhs ans) :
    foldSub simP stepG K (simPG mx) st = (simP pq >>= rhs) := by
  rw [hEq]
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_apply, HasQuery.instOfMonadLift_query]
  conv_lhs => unfold foldSub; rw [OracleComp.construct_query_bind]
  exact bind_congr hCont
end FoldSubHelpers
section FrameLifters
variable {r_A w slotWords : ℕ} {σ_ext : Type} {parentInv : σ_ext → FlatCfg r_A → Prop}
  {st : σ_ext} {c₁ c₂ c₃ c₄ : FlatCfg r_A}
private theorem fsp_pp_lt4 (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hR : ∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, 4 * bankSz w ≤ a → c₂.data.mem a = c₁.data.mem a) : parentInv st c₂ :=
  hPP hPar hR fun a h => hMem a (fsp_isSavedMemAbove0_not_lt4 h)
theorem fsp_mkGInv_ctrl1 {ci : ℕ} (hci : ci < 32 := by decide) (hG : GlobalStateInv w c₁)
    (hFr : ∀ rg, rg ≠ flatCtrl ci hci → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, c₂.data.mem a < 2 ^ w) (hT : ∀ a ∈ c₂.touched, a < 15 * bankSz w) :
    GlobalStateInv w c₂ :=
  fsp_mkGInv_frame (W := [flatCtrl ci hci]) hG (fun _ h => hFr _ (by simpa using h))
    (by simp [(flatCtrl_ne_sys_all ci hci 0).symm]) (by simp [(flatCtrl_ne_sys_all ci hci 1).symm])
    (by simp [(flatCtrl_ne_sys_all ci hci 2).symm]) (fun cls => by simp [flatCap_ne_ctrl cls ci hci])
    hMem hT
theorem fsp_mkGInv_tmp1 (hG : GlobalStateInv w c₁)
    (hFr : ∀ rg, rg ≠ regTmp1 → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, c₂.data.mem a < 2 ^ w) (hT : ∀ a ∈ c₂.touched, a < 15 * bankSz w) :
    GlobalStateInv w c₂ :=
  fsp_mkGInv_frame (W := [regTmp1]) hG (fun _ h => hFr _ (by simpa using h))
    (by simp [sysReg_ne]) (by simp [sysReg_ne]) (by simp [sysReg_ne])
    (fun _ => by simp [flatCap_ne_sys]) hMem hT
theorem fsp_mkGInv_ctrl1_tmp2 {ci : ℕ} (hci : ci < 32 := by decide) (hG : GlobalStateInv w c₁)
    (hFr : ∀ rg, rg ≠ flatCtrl ci hci → rg ≠ regTmp1 → rg ≠ regTmp2 →
      c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, c₂.data.mem a < 2 ^ w) (hT : ∀ a ∈ c₂.touched, a < 15 * bankSz w) :
    GlobalStateInv w c₂ :=
  fsp_mkGInv_frame (W := [flatCtrl ci hci, regTmp1, regTmp2]) hG
    (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFr _ h.1 h.2.1 h.2.2)
    (by simp [(flatCtrl_ne_sys_all ci hci 0).symm, sysReg_ne])
    (by simp [(flatCtrl_ne_sys_all ci hci 1).symm, sysReg_ne])
    (by simp [(flatCtrl_ne_sys_all ci hci 2).symm, sysReg_ne])
    (fun cls => by simp [flatCap_ne_ctrl cls ci hci, flatCap_ne_sys]) hMem hT
theorem fsp_parentPres_refl (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hD : c₂.data = c₁.data := by rfl) : parentInv st c₂ :=
  hPP hPar (fun _ _ => by rw [hD]) (fun _ _ => by rw [hD])
theorem fsp_parentPres_ctrl1 {ci : ℕ} (hci : ci < 32 := by decide)
    (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr : ∀ rg, rg ≠ flatCtrl ci hci → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, 4 * bankSz w ≤ a → c₂.data.mem a = c₁.data.mem a) : parentInv st c₂ :=
  fsp_pp_lt4 hPar hPP (fun rg h => hFr rg (isSavedAbove_ne_flatCtrl h ci hci)) hMem
theorem fsp_parentPres_tmp1 (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr : ∀ rg, rg ≠ regTmp1 → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, 4 * bankSz w ≤ a → c₂.data.mem a = c₁.data.mem a) : parentInv st c₂ :=
  fsp_pp_lt4 hPar hPP (fun rg h => hFr rg (fsp_isSavedAbove0_ne_fA_or_sys h).2.2.2.2.2.2.2.2.1) hMem
theorem fsp_parentPres_ctrl1_tmp2 {ci : ℕ} (hci : ci < 32 := by decide)
    (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr : ∀ rg, rg ≠ flatCtrl ci hci → rg ≠ regTmp1 → rg ≠ regTmp2 →
      c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, 4 * bankSz w ≤ a → c₂.data.mem a = c₁.data.mem a) : parentInv st c₂ :=
  fsp_pp_lt4 hPar hPP (fun rg h => by
    obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys h
    exact hFr rg (hFA _) hS.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.1) hMem
theorem fsp_parentPres_fAAdv (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr : ∀ rg, (∀ j : Fin r_A, rg ≠ fAAdv j) → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, 4 * bankSz w ≤ a → c₂.data.mem a = c₁.data.mem a) : parentInv st c₂ :=
  fsp_pp_lt4 hPar hPP (fun rg h => hFr rg fun _ => isSavedAbove_ne_fA h _) hMem
theorem fsp_parentPres_advHalt {bIdx phIdx : ℕ} (hb : bIdx < 32 := by decide)
    (hp : phIdx < 32 := by decide) (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr1 : ∀ rg, rg ∉ (Adv4Regs : List _) → c₂.data.regs rg = c₁.data.regs rg)
    (hFr2 : ∀ rg, rg ∉ AdvHaltRegs bIdx phIdx hb hp → c₃.data.regs rg = c₂.data.regs rg)
    (hM1 : c₂.data.mem = c₁.data.mem)
    (hM2 : ∀ a, 4 * bankSz w ≤ a → c₃.data.mem a = c₂.data.mem a) : parentInv st c₃ :=
  fsp_pp_lt4 hPar hPP (fun rg h => (hFr2 rg (by fre_saved_nm)).trans (hFr1 rg (by fre_saved_nm)))
    (fun a ha => (hM2 a ha).trans (by rw [hM1]))
theorem fsp_parentPres_r1GameQ {fuelIdx : ℕ} (hf : fuelIdx < 32 := by decide)
    (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr1 : ∀ rg, rg ∉ (QRegs : List _) → c₂.data.regs rg = c₁.data.regs rg)
    (hFr2 : ∀ rg, rg ∉ R1GameQRegs fuelIdx hf → c₃.data.regs rg = c₂.data.regs rg)
    (hM1 : c₂.data.mem = c₁.data.mem)
    (hM2 : ∀ a, 4 * bankSz w ≤ a → c₃.data.mem a = c₂.data.mem a) : parentInv st c₃ :=
  fsp_pp_lt4 hPar hPP (fun rg h => (hFr2 rg (by fre_saved_nm)).trans (hFr1 rg (by fre_saved_nm)))
    (fun a ha => (hM2 a ha).trans (by rw [hM1]))
theorem fsp_parentPres_gameRet {r₁ : ℕ} {hr₁ : r₁ ≤ 256} {outLen : Fin r₁}
    (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr1 : ∀ rg, rg ∉ (GameRetRegs : List _) → c₂.data.regs rg = c₁.data.regs rg)
    (hFr2 : ∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen → c₃.data.regs rg = c₂.data.regs rg)
    (hM1 : ∀ a, 4 * bankSz w ≤ a → c₂.data.mem a = c₁.data.mem a)
    (hM2 : c₃.data.mem = c₂.data.mem) : parentInv st c₃ :=
  fsp_pp_lt4 hPar hPP (fun rg h => by
    obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys h
    exact (hFr2 rg hS.2.2.2.2.2.2.2.1 (hFA _)).trans (hFr1 rg (by fre_saved_nm)))
    (fun a ha => by rw [hM2, hM1 a ha])
theorem fsp_parentPres_mprim {r₁ : ℕ} {hr₁ : r₁ ≤ 256} (G_geom : BankGeom w slotWords)
    {outLen : Fin r₁} (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr1 : ∀ rg, rg ∉ (QRegs : List _) → c₂.data.regs rg = c₁.data.regs rg)
    (hFr2 : ∀ rg, IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
      rg ≠ regHubCaller hrChain → c₃.data.regs rg = c₂.data.regs rg)
    (hFr3 : ∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen → c₄.data.regs rg = c₃.data.regs rg)
    (hM1 : c₂.data.mem = c₁.data.mem)
    (hM2 : ∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) →
      (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c₃.data.mem a = c₂.data.mem a)
    (hM3 : c₄.data.mem = c₃.data.mem) : parentInv st c₄ :=
  hPP hPar (fun rg h => by
      obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys h
      rw [hFr3 rg hS.2.2.2.2.2.2.2.1 (hFA _),
        hFr2 rg (isHubSavedReg_of_isSavedAbove h) (hFA _) (hFA _)
          (isSavedAbove_ne_low_fR h _ (by decide)),
        hFr1 rg (by fre_saved_nm)])
    (fun a h => by
      have h4 := fsp_isSavedMemAbove0_not_lt4 h
      rw [hM3, hM2 a (Or.inr (by omega)) (isSavedMemAbove_not_hub G_geom h), hM1])
theorem fsp_parentPres_advRet {outLen : Fin r_A}
    (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hFr : ∀ rg, rg ∉ AdvRetRegs outLen → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, 4 * bankSz w ≤ a → c₂.data.mem a = c₁.data.mem a) : parentInv st c₂ :=
  fsp_pp_lt4 hPar hPP (fun rg h => hFr rg (by fre_saved_nm)) hMem
theorem flatBankSz_mkGInv {r_A w bankBase bankLen : ℕ} {mem₀ : ℕ → ℕ}
    {c : FlatCfg r_A} (hMemFits₀ : ∀ a, mem₀ a < 2 ^ w)
    (hMemBank : ∀ u < bankLen, c.data.mem (bankBase + u) = mem₀ u)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hMF : ∀ a, (a < bankBase ∨ bankBase + bankLen ≤ a) → c.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c.touched, a < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, Fits w (c.data.regs (capReg cls))) :
    GlobalStateInv w c :=
  ⟨hZ, hO, hW, fun a => by
    by_cases ha : bankBase ≤ a ∧ a < bankBase + bankLen
    · rw [show a = bankBase + (a - bankBase) by omega, hMemBank _ (by omega)]; exact hMemFits₀ _
    · exact hMF a (by omega), hTc, hCF⟩
theorem fsp_parentPres_bridge_lt4 (hPar : parentInv st c₁) (hPP : ParentPres0 w slotWords parentInv)
    (hG₁ : GlobalStateInv w c₁) (hG₂ : GlobalStateInv w c₂)
    (hFrCap : ∀ cls : Fin 4, c₂.data.regs (capReg cls) = c₁.data.regs (capReg cls))
    (hFrFR : ∀ i : Fin rChain, c₂.data.regs (fR i) = c₁.data.regs (fR i))
    (hMem : ∀ a, 4 * bankSz w ≤ a → c₂.data.mem a = c₁.data.mem a) :
    parentInv st c₂ :=
  fsp_pp_lt4 hPar hPP (fun _ hAbv => by
    rcases hAbv with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact hG₂.hZero.trans hG₁.hZero.symm
    · exact hG₂.hOne.trans hG₁.hOne.symm
    · exact hG₂.hW.trans hG₁.hW.symm
    · exact hFrCap cls
    · exact hFrFR i) hMem
end FrameLifters
section R2FrameHelpers
variable {r_A r₁ r₂ w : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256} {c₁ c₂ : FlatCfg r_A}
abbrev R2P2Frame (hr₂ : r₂ ≤ 256) (c₁ c₂ : FlatCfg r_A) : Prop :=
  ∀ k : Fin (flatRShift + r_A), fA (r_R := rChain) k ≠ fcHybSaveOut →
    fA (r_R := rChain) k ≠ fcHybOwner →
    fA (r_R := rChain) k ≠ flatCtrl 21 (by decide) → fA (r_R := rChain) k ≠ fcR2SaveOut →
    fA (r_R := rChain) k ≠ fcR2SaveRet → fA (r_R := rChain) k ≠ fcR2SaveQLen →
    (∀ i : Fin r₂, fA (r_R := rChain) k ≠ embFlatR2 hr₂ i) →
    c₂.data.regs (fA k) = c₁.data.regs (fA k)
abbrev R2S1Frame (hr₂ : r₂ ≤ 256) (c₁ c₂ : FlatCfg r_A) : Prop :=
  ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
    IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
    rg ≠ regAPtr → rg ≠ regHubCaller hrChain → rg ≠ regRetIdx →
    (∀ i : Fin r₂, rg ≠ embFlatR2 hr₂ i) → c₂.data.regs rg = c₁.data.regs rg
private theorem fsp_r2s1_fr_fA (hFr : R2S1Frame hr₂ c₁ c₂) (k : Fin (flatRShift + r_A))
    (hk : k.val < 256 ∨ 514 ≤ k.val) :
    c₂.data.regs (fA (r_R := rChain) k) = c₁.data.regs (fA (r_R := rChain) k) :=
  hFr _ (isHubSavedReg_fA hrChain 0 _) (flatFA_ne_of_val (by dsimp [fcHybSaveOut, flatCtrl]; omega))
    (flatFA_ne_of_val (by dsimp [fcHybOwner, flatCtrl]; omega)) (flatFA_ne_sys k 10)
    (reg_ne_of_val (by fre_val)) (flatFA_ne_sys k 13)
    (fun i => flatFA_ne_of_val (by dsimp [embFlatR2]; have := i.isLt; omega))
theorem fsp_r2s1_fr_ctrl (hFr : R2S1Frame hr₂ c₁ c₂)
    (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([0, 1] : List ℕ) := by decide) :
    c₂.data.regs (flatCtrl ci hci) = c₁.data.regs (flatCtrl ci hci) :=
  fsp_r2s1_fr_fA hFr _ (Or.inr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot; dsimp; omega))
theorem fsp_r2s1_fr_fAAdv (hFr : R2S1Frame hr₂ c₁ c₂) (j : Fin r_A) :
    c₂.data.regs (fAAdv j) = c₁.data.regs (fAAdv j) :=
  fsp_r2s1_fr_fA hFr _ (Or.inr (by dsimp [flatRShift]; omega))
theorem fsp_r2s1_fr_r1 (hFr : R2S1Frame hr₂ c₁ c₂) (i : Fin r₁) :
    c₂.data.regs (embFlatR1 hr₁ i) = c₁.data.regs (embFlatR1 hr₁ i) :=
  fsp_r2s1_fr_fA hFr _ (Or.inl (by dsimp; have := i.isLt; omega))
theorem fsp_r2s1_fr_fR (hFr : R2S1Frame hr₂ c₁ c₂) (i : Fin rChain) (h1 : 128 ≤ i.val) :
    c₂.data.regs (fR i) = c₁.data.regs (fR i) :=
  hFr _ (isHubSavedReg_fR hrChain 0 i (by omega) (by omega)) (flatFR_ne_ctrl i 0 (by decide))
    (flatFR_ne_ctrl i 1 (by decide)) (flatFR_ne_sys i 10 (by decide))
    (reg_ne_of_val (by rw [fR_val, regHubCaller_val]; omega)) (flatFR_ne_sys i 13 (by decide))
    (fun _ => fR_ne_fA i _)
theorem fsp_advRet_r1At {advEnd r1Base r1Sz : ℕ} {d : RAMData r₁} {outLen : Fin r_A}
    (hDisj : advEnd ≤ r1Base) (hR1 : FlatR1BAt r1Base r1Sz hr₁ d c₁)
    (hFr : ∀ rg, rg ∉ AdvRetRegs outLen → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, advEnd ≤ a → c₂.data.mem a = c₁.data.mem a) : FlatR1BAt r1Base r1Sz hr₁ d c₂ :=
  ⟨fun i => (hFr _ (flatFA_notMem_advRet _ (by have := i.isLt; dsimp [flatRShift]; omega) outLen)).trans (hR1.1 i),
   fun u hu => (hMem _ (by omega)).trans (hR1.2 u hu)⟩
theorem fsp_advRet_r2 {advEnd : ℕ} {d : RAMData r₂} {outLen : Fin r_A}
    (hEnd : advEnd ≤ 2 * bankSz w) (hR2 : FlatR2B w hr₂ d c₁)
    (hFr : ∀ rg, rg ∉ AdvRetRegs outLen → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, advEnd ≤ a → c₂.data.mem a = c₁.data.mem a) : FlatR2B w hr₂ d c₂ :=
  ⟨fun i => (hFr _ (flatFA_notMem_advRet _ (by have := i.isLt; dsimp [flatRShift]; omega) outLen)).trans (hR2.1 i),
   fun u hu => (hMem _ (by omega)).trans (hR2.2 u hu)⟩
end R2FrameHelpers
section ExecSpecs
set_option quotPrecheck false in
local notation "OOut(" s ", " a ")" => OracleComp (unifSpec + specAnsAt s a)
set_option quotPrecheck false in
local notation "simO(" s ", " a ")" => simulateQ (restrictAnsAt (spec := s) a)
set_option quotPrecheck false in
local notation "cQB(" cp ")" => CoupPureQB (liftPred (cp 0)) (liftPred (cp 1))
set_option quotPrecheck false in
local notation "FProg(" rA ")" => RAMProgram (linkRegs rChain (flatRShift + rA))
/-- Shared `hStepGame` obligation at depth `0` for `FlatAdvSubExec0` and `flatCliSubCode_progs`. -/
abbrev FlatStepGame0 {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {σ_ext β : Type} (ansG : G.Domain → ℕ) (ansOut : spec_out.Domain → ℕ)
    (clsP : Fin 4 → spec_out.Domain → Bool) (n_G : ℕ) (qPred : G.Domain → Prop)
    (r_A w slotWords maxTime basePC qUpPC qRetOff queryBudget : ℕ) (p : FProg(r_A))
    (Rel_final : Option (List Bool × FlatCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → FlatCfg r_A → Prop)
    (stepGame : (gq : G.Domain) → σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext → OOut(spec_out, ansOut) β) →
        OOut(spec_out, ansOut) β)) : Prop :=
  ∀ (gq : G.Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ) (c_up : FlatCfg r_A)
    (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext → OOut(spec_out, ansOut) β),
    qPred gq → (BitCodec.encode gq).length ≤ n_G → GlobalStateInv w c_up → parentInv st c_up →
    c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 → c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
    c_up.data.regs regOutLen = (BitCodec.encode gq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode gq).length =
      BitCodec.encode gq →
    c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ queryBudget →
    (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a }) (ansBits : List Bool) (st' : σ_ext)
      (cap0' cap1' qParent : ℕ) (cRet : FlatCfg r_A),
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG gq → GlobalStateInv w cRet → parentInv st' cRet →
      cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
      cRet.pc = basePC + qRetOff → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      4 * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords 4 ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow 0 rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords 0 addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime → cRet.queries = c_up.queries + qParent →
      cQB(clsP) Rel_final cap0' cap1' (simO(spec_out, ansOut) (ramExec (spec := spec_out) w p maxTime cRet))
        (K_after ans st')) →
    cQB(clsP) Rel_final cap0 cap1 (simO(spec_out, ansOut) (ramExec (spec := spec_out) w p maxTime c_up))
      (stepGame gq st K_after)
/-- Shared `hExit` obligation at depth `0` for `FlatAdvSubExec0` and `flatCliSubCode_progs`. -/
abbrev FlatExitH0 {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {σ_ext β : Type} (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    (r_A w maxTime hDonePC queryBudget : ℕ) (p : FProg(r_A))
    (Rel_final : Option (List Bool × FlatCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → FlatCfg r_A → Prop)
    (K_halt : Bool → σ_ext → OOut(spec_out, ansOut) β) : Prop :=
  ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ) (c_done : FlatCfg r_A),
    GlobalStateInv w c_done → parentInv st c_done →
    c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 → c_done.pc = hDonePC →
    Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
    (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
      (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < 4 * bankSz w) →
    decodeOrDefault false
      (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
    c_done.time + parentReserve st ≤ maxTime → qUsed ≤ queryBudget →
    cQB(clsP) Rel_final cap0 cap1 (simO(spec_out, ansOut) (ramExec (spec := spec_out) w p maxTime c_done))
      (K_halt b st)
/-- Shared Bank-2 2-word `writeWords` frame lemma (`flatLoadFlipCode` & `flatLoadBoolPairCode`). -/
theorem fsp_bank2_write2_ok {r_A r₂ w slotWords : ℕ} {σ_ext : Type}
    {parentInv : σ_ext → FlatCfg r_A → Prop} {st : σ_ext} {snap : RAMSnapshot r₂}
    {c₀ : RAMCfg r₂} {c_in c_u : FlatCfg r_A} {bs : List Bool}
    (G_geom : BankGeom w slotWords) (hP1 : (packBits w bs).length = 1)
    (hFitLen : Fits w bs.length) (hLoad : ramLoad w snap bs = some c₀)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st c_in)
    (hPP : ParentPres0 w slotWords parentInv)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap.data.mem u)
    (hMemU : c_u.data.mem = writeWords c_in.data.mem (2 * bankSz w) (bs.length :: packBits w bs))
    (hTcU : c_u.touched = insert (2 * bankSz w + 1) (insert (2 * bankSz w) c_in.touched))
    (hFrU : ∀ rg, rg ≠ fcR2SavePh → rg ≠ regTmp1 → rg ≠ regTmp2 → c_u.data.regs rg = c_in.data.regs rg) :
    GlobalStateInv w c_u ∧ parentInv st c_u ∧
    (∀ u < bankSz w, c_u.data.mem (2 * bankSz w + u) = c₀.data.mem u) ∧
    (∀ a, a < 2 * bankSz w ∨ 2 * bankSz w + 2 ≤ a → c_u.data.mem a = c_in.data.mem a) := by
  have hBGe2 : 2 ≤ bankSz w :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega))
  have hL2 : (bs.length :: packBits w bs).length = 2 := by simp [hP1]
  have hMemOut : ∀ a, a < 2 * bankSz w ∨ 2 * bankSz w + 2 ≤ a → c_u.data.mem a = c_in.data.mem a :=
    fun a ha => hMemU ▸ writeWords_out _ (2 * bankSz w) _ a (ha.imp id fun h => by omega)
  obtain ⟨_, _, _, _, hMemC0⟩ := flatRamLoad_props hLoad
  refine ⟨fsp_mkGInv_ctrl1_tmp2 (ci := 20) (by decide) hGIn hFrU
      (fun a => by
        rw [hMemU]; by_cases h0 : a = 2 * bankSz w
        · subst h0; simpa using (writeWords_in c_in.data.mem (2 * bankSz w) (bs.length :: packBits w bs) 0 (by simp)).symm ▸ hFitLen
        · by_cases h1 : a = 2 * bankSz w + 1
          · subst h1; rw [writeWords_in c_in.data.mem (2 * bankSz w) _ 1 (by simp [hP1])]
            simp only [List.getElem_cons_succ]
            exact packBits_mem_lt bs (List.getElem_mem (by omega))
          · rw [writeWords_out _ (2 * bankSz w) _ a (by omega)]; exact hGIn.hMemFits a)
      (fun a ha => by
        rw [hTcU] at ha; simp only [Finset.mem_insert] at ha
        rcases ha with rfl | rfl | h0; omega; omega; exact hGIn.hTouched a h0),
    fsp_parentPres_ctrl1_tmp2 (ci := 20) (by decide) hParIn hPP hFrU (fun a h4 => hMemOut a (Or.inr (by omega))),
    fun u hu => by
      rw [hMemU, hMemC0]; by_cases hIn : u < (bs.length :: packBits w bs).length
      · simpa using (writeWords_in c_in.data.mem (2 * bankSz w) _ u hIn).trans (writeWords_in snap.data.mem 0 _ u hIn).symm
      · rw [writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by omega)), writeWords_out _ 0 _ u (Or.inr (by omega))]; exact hMem2In u hu,
    hMemOut⟩
/-- Shared Stage-2 `flatLoadFlipCode` + `fcR2SavePh := 0` step (`pausedEntryPC → uResPC`). -/
theorem fsp_resume_loadFlip {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A r₂ w slotWords maxTime pausedPC uResPC : ℕ} {σ_ext : Type} {flip : Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {parentInv : σ_ext → FlatCfg r_A → Prop} {snap₂ : RAMSnapshot r₂} {c₀_res : RAMCfg r₂}
    {st₀ : σ_ext} {c_in : FlatCfg r_A}
    (G_geom : BankGeom w slotWords) (hUResEq : pausedPC + 6 = uResPC)
    (hPFlip : ProgAt p pausedPC (flatLoadFlipCode (2 * bankSz w) flip))
    (hpResPh : p[pausedPC + 5]? = some (.const fcR2SavePh 0))
    (hLoadRes : ramLoad w snap₂ [flip] = some c₀_res)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hPP : ParentPres0 w slotWords parentInv) (hpcIn : c_in.pc = pausedPC)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap₂.data.mem u)
    (hTime : c_in.time + 6 ≤ maxTime) :
    ∃ c_u : FlatCfg r_A,
      ramExec (spec := spec_out) w p maxTime c_in = ramExec w p maxTime c_u ∧
      GlobalStateInv w c_u ∧ parentInv st₀ c_u ∧ c_u.pc = uResPC ∧
      c_u.data.regs fcR2SavePh = 0 ∧ c_u.time = c_in.time + 6 ∧
      (∀ u < bankSz w, c_u.data.mem (2 * bankSz w + u) = c₀_res.data.mem u) ∧
      (∀ a, a < 2 * bankSz w ∨ 2 * bankSz w + 2 ≤ a → c_u.data.mem a = c_in.data.mem a) ∧
      (∀ rg, rg ≠ fcR2SavePh → rg ≠ regTmp1 → rg ≠ regTmp2 →
        c_u.data.regs rg = c_in.data.regs rg) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  obtain ⟨c_lf, eLF, hpcLF, hmemLF, _, htcLF, htLF, hFrLF⟩ :=
    flatLoadFlipCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) flip hw0 hPFlip
      (by have := G_geom.pow_eq; unfold Fits; omega) c_in hpcIn hGIn.hOne (by omega)
  let c_u : FlatCfg r_A := ⟨uResPC, c_lf.data.set fcR2SavePh 0, c_lf.time + 1, c_lf.queries, c_lf.touched⟩
  have ePh0 : ramExec (spec := spec_out) w p maxTime c_lf = ramExec w p maxTime c_u := by
    simpa [c_u, hpcLF, hUResEq] using exec_const (spec := spec_out) (maxTime := maxTime) c_lf
      (hpcLF ▸ hpResPh) (Nat.two_pow_pos w) (by rw [htLF]; omega)
  have hFrU : ∀ rg, rg ≠ fcR2SavePh → rg ≠ regTmp1 → rg ≠ regTmp2 → c_u.data.regs rg = c_in.data.regs rg :=
    fun rg nPh n1 n2 => by dsimp only [c_u, RAMData.set]; rw [Function.update_of_ne nPh]; exact hFrLF rg n1 n2
  have hPackFlipLen : (packBits w [flip]).length = 1 := by
    rw [packBits_length hw0]; unfold wordsFor
    simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.length_cons, List.length_nil]
    rw [show 1 + w - 1 = w by omega, Nat.div_self hw0]
  obtain ⟨hGU, hParU, hMem2U, hMemOut⟩ := fsp_bank2_write2_ok G_geom hPackFlipLen
    (Nat.one_lt_two_pow (Nat.ne_of_gt hw0)) hLoadRes hGIn hParIn hPP hMem2In
    (by simpa [c_u] using hmemLF) (by simpa [c_u] using htcLF) hFrU
  exact ⟨c_u, eLF.trans ePh0, hGU, hParU, rfl, by simp [c_u, RAMData.set], by dsimp [c_u]; omega,
    hMem2U, hMemOut, hFrU⟩
/-- Shared memory-frame lemma for `flatR1GameQCode` writes (Slots `2, 4` and Bank `2`). -/
theorem flatR1GameQ_mem_out_hi3 {w slotWords n_1 nAns_1 : ℕ}
    (G_geom : BankGeom w slotWords) (hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords)
    (hBankG1 : 1 + wordsFor w n_1 ≤ bankSz w)
    (bs : List Bool) (hLen : bs.length ≤ n_1) (mem₁ : ℕ → ℕ) :
    let m := writeWords (writeWords (writeWords mem₁ (flatSlot w slotWords 2)
      (packBits w (true :: bs))) (flatSlot w slotWords 4) (packBits w bs))
      (2 * bankSz w) (bs.length :: packBits w bs)
    ∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 2) ∨
        flatSlot w slotWords 4 + slotWords ≤ a) →
      m a = mem₁ a := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hL1 : (packBits w (true :: bs)).length ≤ slotWords :=
    (packBits_length hw0 _).symm ▸ (wordsFor_mono w (by simp; omega)).trans hSlotG1
  have hL0 : (packBits w bs).length ≤ slotWords :=
    (packBits_length hw0 _).symm ▸ (wordsFor_mono w (by omega)).trans hSlotG1
  have hL2 : (bs.length :: packBits w bs).length ≤ bankSz w := by
    simp only [List.length_cons, packBits_length hw0]
    exact (Nat.add_le_add_right (wordsFor_mono w hLen) 1).trans (by omega)
  have := flatSlot_ge_three_bank w slotWords 2; have := flatSlot_ge_three_bank w slotWords 4
  have : flatSlot w slotWords 2 + slotWords ≤ flatSlot w slotWords 4 := by unfold flatSlot; omega
  have := flatSlot_end_le_four_bank G_geom (s := 4) (by decide)
  intro m a ha; dsimp only [m]
  rcases ha with h1 | ⟨h1, h2⟩ | h1 <;>
    rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega),
      writeWords_out _ _ _ a (by omega)]
theorem flatR1BAt_of_fr {r1Base r1Sz r_A r₁ : ℕ} {hr₁ : r₁ ≤ 256} {d : RAMData r₁}
    {c₁ c₂ : FlatCfg r_A} (h : FlatR1BAt r1Base r1Sz hr₁ d c₁)
    (hR : ∀ i : Fin r₁, c₂.data.regs (embFlatR1 hr₁ i) = c₁.data.regs (embFlatR1 hr₁ i))
    (hM : ∀ u < r1Sz, c₂.data.mem (r1Base + u) = c₁.data.mem (r1Base + u)) :
    FlatR1BAt r1Base r1Sz hr₁ d c₂ :=
  ⟨fun i => (hR i).trans (h.1 i), fun u hu => (hM u hu).trans (h.2 u hu)⟩
theorem flatR2B_of_fr {w r_A r₂ : ℕ} {hr₂ : r₂ ≤ 256} {d : RAMData r₂} {c₁ c₂ : FlatCfg r_A}
    (h : FlatR2B w hr₂ d c₁) (hR : ∀ i : Fin r₂, c₂.data.regs (embFlatR2 hr₂ i) = c₁.data.regs (embFlatR2 hr₂ i))
    (hM : ∀ u < bankSz w, c₂.data.mem (2 * bankSz w + u) = c₁.data.mem (2 * bankSz w + u)) :
    FlatR2B w hr₂ d c₂ :=
  ⟨fun i => (hR i).trans (h.1 i), fun u hu => (hM u hu).trans (h.2 u hu)⟩
end ExecSpecs
/-! ## §1. Wire Axioms, Amortized 4-Counter Spec, Context, & `flatModelInitP0` -/
section ModelSpecAndCtx
/-- Stage-2 hardware `SessGA` query cap register (`flatCtrl 21`, unused in Stage 1). -/
@[expose] def fcSessCap {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) :=
  flatCtrl 21 (by decide)
/-- Canonical all-zero `PrefixCtx` (`768` zero bits), used as the Catch-C early-abort handoff
context without touching Bank-`14` beyond `zeroWordsCode` on `ctxSlotAddr`. -/
@[expose] def zeroPrefixCtx : PrefixCtx :=
  (⟨⟨List.Vector.replicate 32 0⟩⟩, ⟨⟨List.Vector.replicate 32 0⟩⟩, 0)
theorem encode_zeroPrefixCtx : BitCodec.encode zeroPrefixCtx = List.replicate 768 false := by
  have hBV : ∀ m : ℕ, BitCodec.encode (0 : BitVec m) = List.replicate m false := fun m =>
    List.ext_getElem (by simp [BitCodec.encode]) fun i hi _ => by simp [BitCodec.encode]
  have hVec : ∀ k : ℕ, (List.Vector.replicate k (0 : BitVec 8)).toList.flatMap BitCodec.encode =
      List.replicate (8 * k) false := fun k => by
    induction k with
    | zero => simp [List.Vector.replicate]
    | succ k ih =>
        rw [show (List.Vector.replicate (k + 1) (0 : BitVec 8)).toList =
            (0 : BitVec 8) :: (List.Vector.replicate k (0 : BitVec 8)).toList by
          simp [List.Vector.replicate, List.replicate_succ],
          List.flatMap_cons, hBV 8, ih, ← List.replicate_add]; congr 1; omega
  change (List.Vector.replicate 32 (0 : BitVec 8)).toList.flatMap BitCodec.encode ++
    ((List.Vector.replicate 32 (0 : BitVec 8)).toList.flatMap BitCodec.encode ++
      BitCodec.encode (0 : BitVec 256)) = List.replicate 768 false
  rw [hVec 32, hBV 256, ← List.replicate_add, ← List.replicate_add]
theorem unpackWords_zero_eq_replicate {w base n : ℕ} (hw0 : 0 < w) {mem : ℕ → ℕ}
    (hZ : ∀ j < wordsFor w n, mem (base + j) = 0) :
    unpackWords w mem base n = List.replicate n false := by
  refine List.ext_getElem (by rw [unpackWords_length hw0, List.length_replicate]) fun i hi _ => ?_
  have hiN : i < n := by rw [unpackWords_length hw0] at hi; exact hi
  rw [unpackWords_getElem hw0 mem base n i hiN, List.getElem_replicate]
  have hj : i / w < wordsFor w n := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have := Nat.div_mul_le_self i w
    exact Nat.lt_iff_add_one_le.2 ((Nat.le_div_iff_mul_le hw0).2 (by rw [Nat.add_mul, Nat.one_mul]; omega))
  rw [hZ (i / w) hj]; simp
/-- Inductive per-kind query budget along `ramRunWithin`. -/
abbrev RAMKindBudgetAt := @AutoFlatlinkAdvLoop.RAMKindBudgetAt
section AdvSpecHelpers
variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
private theorem ramStepWithin_det_pure_next {r w T_A : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (hDet : (∀ a b d e, instr ≠ .query a b d e) ∧ (∀ d l, instr ≠ .rand d l))
    (hc' : .next c' ∈ support (ramStepWithin (spec := G) w RAMMacros.none T_A p c)) :
    ramStepWithin (spec := G) w RAMMacros.none T_A p c = pure (.next c') := by
  unfold ramStepWithin ramStep at hc' ⊢; rw [hp] at hc' ⊢
  cases instr with
  | query a b d e => exact absurd rfl (hDet.1 a b d e)
  | rand d l => exact absurd rfl (hDet.2 d l)
  | branch cnd _ =>
      cases cnd <;> (dsimp only [ramInstrPreCost] at hc' ⊢; split_ifs at hc' ⊢ <;> simp_all)
  | _ =>
      dsimp only [ramInstrPreCost, RAMMacros.none] at hc' ⊢
      repeat' (split_ifs at hc' ⊢ <;> simp_all)
/-- Derive `RAMKindBudgetAt` directly from syntactic `IsQueryBoundP` on `ramRunWithin`. -/
theorem ramKindBudgetAt_of_isQueryBoundP {r_A K w T_A : ℕ} {p_A : RAMProgram r_A}
    {ansG : G.Domain → ℕ} {kindOf : G.Domain → Fin K} :
    ∀ (fuel : ℕ) (rem : Fin K → ℕ) (c : RAMCfg r_A),
      (∀ k : Fin K, IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c))
        (fun q => (match q with | .inl _ => false | .inr gq => decide (kindOf gq = k)) = true)
        (rem k)) →
      RAMKindBudgetAt G w p_A T_A ansG kindOf fuel rem c
  | 0, _, _, _ => trivial
  | fuel + 1, rem, c, hQB => by
      unfold RAMKindBudgetAt AutoFlatlinkAdvLoop.RAMKindBudgetAt
      cases hp : p_A[c.pc]? with
      | none => intro c' hc'; simp [ramStepWithin, hp] at hc'
      | some instr =>
          cases instr with
          | query ptr len outR outLen =>
              dsimp only; split_ifs with hPre hFit
              cases hDec : BitCodec.decode (α := G.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none => trivial
              | some p =>
                  rcases p with ⟨gq, _⟩; dsimp only
                  let qBody (a : G.Range gq) :=
                    let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
                    let c' := relocQNextCfg w c ptr len outR outLen bits
                    if Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length) then
                      if c'.time ≤ T_A then ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c'
                      else pure none
                    else pure none
                  have hStepQ : ramRunWithin (spec := G) w RAMMacros.none p_A T_A (fuel + 1) c =
                      ((liftM (OracleSpec.query (spec := unifSpec + G) (.inr gq)) :
                          OracleComp (unifSpec + G) (G.Range gq)) >>= qBody) := by
                    conv_lhs => unfold ramRunWithin ramStepWithin ramStep; rw [hp]
                    simp only [ramInstrPreCost, show c.time + (1 + wordsFor w (c.data.regs len)) ≤ T_A by omega,
                      ↓reduceIte, hFit, hDec, bind_assoc]
                    exact bind_congr fun a => by
                      dsimp only [qBody, relocQNextCfg]
                      split_ifs <;> simp [*, pure_bind, Finset.union_assoc]
                  have hRunEq : simulateQ (restrictAnsAt (spec := G) ansG)
                        (ramRunWithin (spec := G) w RAMMacros.none p_A T_A (fuel + 1) c) =
                      (liftM (OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inr gq)) :
                        OracleComp _ _) >>= fun ans =>
                        simulateQ (restrictAnsAt (spec := G) ansG) (qBody ans.1) := by
                    rw [hStepQ, simulateQ_bind, simulateQ_spec_query]
                    simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
                      Function.comp_apply, pure_bind]; rfl
                  have hPos : 0 < rem (kindOf gq) :=
                    ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hRunEq ▸ hQB (kindOf gq))).1.resolve_left (by simp)
                  refine ⟨hPos, fun ans hSh hFitB hFitO hTA' => ramKindBudgetAt_of_isQueryBoundP fuel
                    (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) _ fun k => ?_⟩
                  have hCont := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hRunEq ▸ hQB k)).2 ⟨ans, hSh⟩
                  simp only [qBody, relocQNextCfg, hFitB, hFitO, and_self, ↓reduceIte, hTA'] at hCont
                  by_cases hk : k = kindOf gq
                  · subst hk; simpa [Function.update_self] using hCont
                  · simpa [Function.update_of_ne hk, decide_eq_false (Ne.symm hk)] using hCont
          | rand dst lim =>
              intro c' hc'
              unfold ramStepWithin ramStep at hc'; rw [hp] at hc'; dsimp only [ramInstrPreCost] at hc'
              by_cases hPre : c.time + 1 ≤ T_A
              · simp only [hPre, ↓reduceIte, bind_assoc] at hc'
                obtain ⟨v, _, hPost⟩ := (mem_support_bind_iff _ _ _).1 hc'
                simp only [pure_bind] at hPost
                by_cases hFit : Fits w v.val
                · simp only [hFit, hPre, ↓reduceIte, support_pure, Set.mem_singleton_iff,
                    RAMStep.next.injEq] at hPost; subst hPost
                  let rBody (u : Fin (c.data.regs lim + 1)) :=
                    if Fits w u.val then ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel
                      { c with pc := c.pc + 1, data := c.data.set dst u.val, time := c.time + 1 }
                    else pure none
                  have hStepR : ramRunWithin (spec := G) w RAMMacros.none p_A T_A (fuel + 1) c =
                      ((liftM (OracleSpec.query (spec := unifSpec + G) (.inl (c.data.regs lim))) :
                          OracleComp _ _) >>= rBody) := by
                    conv_lhs => unfold ramRunWithin ramStepWithin ramStep; rw [hp]
                    simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc]
                    exact bind_congr fun u => by dsimp only [rBody]; split_ifs <;> simp [pure_bind, hPre]
                  refine ramKindBudgetAt_of_isQueryBoundP fuel rem _ fun k => ?_
                  have hK := hQB k; rw [hStepR, simulateQ_bind] at hK
                  change IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt G ansG)
                    (.inl (c.data.regs lim))) : OracleComp _ _) >>= fun u =>
                      simulateQ (restrictAnsAt (spec := G) ansG) (rBody u)) _ _ at hK
                  simpa [rBody, hFit] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hK).2 v
                · simp [hFit] at hPost
              · simp [hPre] at hc'
          | _ =>
              intro c' hc'
              have hStepEq := ramStepWithin_det_pure_next hp
                ⟨(fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩ hc'
              refine ramKindBudgetAt_of_isQueryBoundP fuel rem c' fun k => ?_
              have hK := hQB k; unfold ramRunWithin at hK; rw [hStepEq, pure_bind] at hK; exact hK
/-- Continuation of `evalOracleRAM w RAMMacros.none p_A dOut T_A ()` from an arbitrary `RAMCfg`. -/
@[expose] def advContOfCfg {r_A : ℕ} (w T_A : ℕ) (p_A : RAMProgram r_A) (dOut : Bool)
    (fuel : ℕ) (c_A : RAMCfg r_A) : OracleComp (unifSpec + G) Bool :=
  ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c_A >>= fun res =>
    match res with
    | some (out, _) =>
        match BitCodec.decode (α := Bool) out with
        | some (y, _) => pure y
        | none => pure dOut
    | none => pure dOut
/-- Single-query continuation of `p_A` at `.query ptr len outR outLen` site `c_A` for query `gq`. -/
@[expose] def advQueryCont {r_A : ℕ} (w T_A : ℕ) (p_A : RAMProgram r_A) (dOut : Bool)
    (fuel : ℕ) (c_A : RAMCfg r_A) (ptr len outR outLen : Fin r_A) (gq : G.Domain)
    (ans : G.Range gq) : OracleComp (unifSpec + G) Bool :=
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
  let c_A' := relocQNextCfg w c_A ptr len outR outLen bits
  if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) then
    if c_A'.time ≤ T_A then advContOfCfg w T_A p_A dOut fuel c_A' else pure dOut
  else pure dOut
/-- Adversary continuation obligations at a paused Stage-1 → Stage-2 handoff site. -/
@[expose] def FlatModelPausedAdvOKAt (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K : ℕ} (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G.Domain → ℕ) (addrBound : ℕ) (p_A : RAMProgram r_A)
    (kindOf : G.Domain → Fin K) (gq : G.Domain) (c_A : RAMCfg r_A) (fuelA : ℕ)
    (ptr len outR outLen : Fin r_A) (rem : Fin K → ℕ) : Prop :=
  ∀ ans : G.Range gq, ShortAnsAt G ans_A gq ans →
    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
    let ws := packBits w bits
    let c_A' := relocQNextCfg w c_A ptr len outR outLen bits
    Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
    (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < addrBound) ∧
    ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < addrBound)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A' ∧
    ramCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ans_A fuelA c_A' ∧
    RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A'
end AdvSpecHelpers
/-- Pure wire-codec properties satisfied definitionally (`rfl`) by `prefixWire S ℓ Pt`. -/
structure FlatModelWireOK {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {ℓ : ℕ} {Pt : Type} [BitCodec G.Domain]
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) : Prop where
  hIn1Enc : ws.cIn₁.encode () = []
  hAInDec : ∀ bs, ws.cAIn.decodeOut bs = ()
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hAOutDef : ws.cAOut.defaultVal = false
  hIn2Enc : ∀ flip : Bool, ws.cIn₂.encode flip = [flip]
  hOutDec : ∀ bs, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hChDec : ∀ bs, ws.cCh.decodeOut bs = decodeOrDefault dfltCtx bs
  hGameEnc : ∀ gq : G.Domain, ws.game.encQ gq = BitCodec.encode gq
/-- Maximum dispatch tree depth across all 6 phases of `R : TwoStageRAMTransducer`. -/
@[expose] def flatModelDispR (R : TwoStageRAMTransducer) : ℕ :=
  max (advDispFuel (advQuerySitesAux 0 R.initP).length)
    (max (advDispFuel (advQuerySitesAux 0 R.handlePreP).length)
      (max (advDispFuel (advQuerySitesAux 0 R.chDoneP).length)
        (max (advDispFuel (advQuerySitesAux 0 R.resumeP).length)
          (max (advDispFuel (advQuerySitesAux 0 R.handlePostP).length)
            (advDispFuel (advQuerySitesAux 0 R.finishP).length)))))
/-- Canonical query-buffer predicate for `R_pref` phases over `MPrimGA ℓ Pt + SessGA ℓ`
(Stage 1 uses `allowSess = false`; Stage 2 uses `allowSess = true`). -/
@[expose] def flatR2QBufOK (Pt : Type) [BitCodec Pt] (ℓ n_sess : ℕ)
    (qPredSess : (SessGA ℓ).Domain → Prop) (allowSess : Bool) (rawLen : ℕ) (bs : List Bool) : Prop :=
  (∃ pq : (MPrimGA ℓ Pt).Domain, bs = BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)) ∨
  (allowSess = true ∧
    ∃ sq : (SessGA ℓ).Domain,
      qPredSess sq ∧ (BitCodec.encode sq).length ≤ n_sess ∧ rawLen = (BitCodec.encode sq).length + 1 ∧
      bs = BitCodec.encode (.inr sq : (MPrimGA ℓ Pt + SessGA ℓ).Domain))
/-- Transparent phase-obligation bundle for Bank-`2` `R₂` phases (`RAMPhaseHaltsFlat ∧ Canon`),
shared by `FlatModelSpec` and `FlatCliSpec`. -/
abbrev flatR2PhaseOK (Pt : Type) [BitCodec Pt] {ℓ w n_sess r : ℕ}
    (ansSess : (SessGA ℓ).Domain → ℕ) (qPredSess : (SessGA ℓ).Domain → Prop)
    (allowSess : Bool) (p : RAMProgram r) (T : ℕ)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (inp : List Bool) : Prop :=
  RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p T T (bankSz w)
    (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w) post snap inp ∧
  RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
    (flatR2QBufOK Pt ℓ n_sess qPredSess allowSess) p T
    (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap inp
end ModelSpecAndCtx
/-! ## §2. Stage-1 Code Layout (`flatModelProlCode`), `ProgAllowed`, & Tight Bit Bound -/
section ModelStage1Code
variable {r r₀ r_A : ℕ}
private theorem advSitesAux_len_shift :
    ∀ (pc₁ pc₂ : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc₁ xs).length = (advQuerySitesAux pc₂ xs).length ∧
      (advHaltSitesAux pc₁ xs).length = (advHaltSitesAux pc₂ xs).length
  | _, _, [] => ⟨rfl, rfl⟩
  | pc₁, pc₂, y :: rest => by
      have ⟨hq, hh⟩ := advSitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases y <;> simp [advQuerySitesAux, advHaltSitesAux, hq, hh]
private theorem advSitesAux_len_le :
    ∀ (pc₀ : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc₀ xs).length ≤ xs.length ∧ (advHaltSitesAux pc₀ xs).length ≤ xs.length
  | _, [] => ⟨le_rfl, le_rfl⟩
  | pc₀, i :: rest => by
      have ⟨hq, hh⟩ := advSitesAux_len_le (pc₀ + 1) rest
      cases i <;> simp [advQuerySitesAux, advHaltSitesAux] <;> omega
/-- Exact PC-independent instruction count of `compileAdvUnit fAAdv ... p_A`. -/
@[expose] def advUnitLenF (p_A : RAMProgram r_A) : ℕ :=
  (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p_A).length
theorem compileAdvUnit_length_eq_advUnitLenF (p_A : RAMProgram r_A)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) :
    (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length = advUnitLenF p_A := by
  unfold advUnitLenF compileAdvUnit
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length]
  congr 1
  exact binTreeAux_length_of_eq_len regRetIdx regTmp1 regSrcB _ _ _ _ _ _ _ (by simp [advDispLeaves])
theorem advUnitLenF_le (p_A : RAMProgram r_A) : advUnitLenF p_A ≤ 15 * p_A.length + 2 := by
  have h1 := compileAdvUnit_length_le (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx
    regTmp1 regSrcB 0 0 0 0 p_A
  have ⟨hQ, hH⟩ := advSitesAux_len_le 0 p_A
  unfold advUnitLenF; omega
private theorem callOff2_le_sum (p : RAMProgram r₀) (t : ℕ) :
    callOff2 p t ≤ (p.map callInstrLen2).sum := by
  unfold callOff2
  have hSum : ((p.take t).map callInstrLen2).sum + ((p.drop t).map callInstrLen2).sum =
      (p.map callInstrLen2).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega
theorem binTreeAux_progAllowed_bounded {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regRet regTmp regVal : Fin r) (hTmp : regOK regTmp = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      (∀ p ∈ leaves, regOK p.1 = true ∧ tgtOK p.2) →
      (∀ t, basePC ≤ t →
        t ≤ basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length → tgtOK t) →
      ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | _, _, _, [], _, _ => by simp [binTreeAux, ProgAllowed, InstrAllowed]
  | _, _, _, [(outR, retPC)], hL, _ => by
      obtain ⟨ho, hr⟩ := hL (outR, retPC) (by simp)
      simp [binTreeAux, ProgAllowed, InstrAllowed, ho, hr]
  | 0, _, _, _ :: _ :: _, _, _ => by simp [binTreeAux, ProgAllowed, InstrAllowed]
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, hL, hRange => by
      let ls := l₁ :: l₂ :: rest; let m := ls.length / 2
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (ls.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (ls.take m)
      have hTot : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ls).length =
          2 + codeR.length + codeL.length := by
        change ([RAMInstr.const regTmp (idxBase + m),
          RAMInstr.branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL).length = _
        simp [List.length_append]; omega
      have hR' : ∀ t, basePC ≤ t → t ≤ basePC + (2 + codeR.length + codeL.length) → tgtOK t :=
        fun t h1 h2 => hRange t h1 (hTot.symm ▸ h2)
      have hLpc : tgtOK leftPC := hR' leftPC (by omega) (by omega)
      refine progAllowed_append (progAllowed_append
        (by simp only [ProgAllowed, InstrAllowed, hTmp, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, true_and]; exact hLpc)
        (binTreeAux_progAllowed_bounded regRet regTmp regVal hTmp fuel (idxBase + m) (basePC + 2)
          (ls.drop m) (fun p hp => hL p (List.mem_of_mem_drop hp))
          (fun t h1 h2 => hR' t (by omega) (by change t ≤ basePC + 2 + codeR.length at h2; omega))))
        (binTreeAux_progAllowed_bounded regRet regTmp regVal hTmp fuel idxBase leftPC (ls.take m)
          (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t h1 h2 => hR' t (by omega) (by change t ≤ leftPC + codeL.length at h2; omega)))
private theorem relocCallUnit2A_progAllowed_body {r₀ r_A : ℕ} {tgtOK : ℕ → Prop}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (hRegP : ∀ i : Fin r₀, isProtectedCapReg (regOf i) = false)
    (basePC faultPC : ℕ) (p : RAMProgram r₀) (hFault : tgtOK faultPC)
    (hRange : ∀ t, basePC ≤ t → t ≤ basePC + relocCallUnit2ALen p → tgtOK t) :
    let qTot := (advQuerySitesAux 0 p).length; let hTot := (advHaltSitesAux 0 p).length
    let qS := basePC + (p.map callInstrLen2).sum + 1; let hS := qS + 11 * qTot
    ∀ (qO hO : ℕ) (xs : List (RAMInstr r₀)),
      qO + (advQuerySitesAux 0 xs).length ≤ qTot → hO + (advHaltSitesAux 0 xs).length ≤ hTot →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallBodyAux2A regOf bankReg basePC qS hS faultPC p qO hO xs) := by
  intro qTot hTot qS hS qO hO xs hqB hhB
  have hDispLe : hS + 5 * hTot ≤ basePC + relocCallUnit2ALen p := by
    unfold relocCallUnit2ALen; dsimp [hS, qS, qTot, hTot]; omega
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  induction xs generalizing qO hO with
  | nil => simp [compileCallBodyAux2A, ProgAllowed, InstrAllowed, hFault]
  | cons instr rest ih =>
      have ⟨hqR, hhR⟩ := advSitesAux_len_shift 1 0 rest
      cases instr with
      | jump t | branch _ t =>
          simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
          have hT : tgtOK (if t < p.length then basePC + callOff2 p t else faultPC) := by
            split_ifs
            · have := callOff2_le_sum p t; exact hRange _ (by omega) (by omega)
            · exact hFault
          exact progAllowed_append (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hT])
            (ih qO hO hqB hhB)
      | query _ _ _ _ =>
          simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, hqR, hhR] at hqB hhB
          exact progAllowed_append
            (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed,
              hRange (qS + 11 * qO) (by omega) (by omega)])
            (ih (qO + 1) hO (by omega) hhB)
      | halt _ _ =>
          simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, hqR, hhR] at hqB hhB
          exact progAllowed_append
            (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed,
              hRange (hS + 5 * hO) (by omega) (by omega)])
            (ih qO (hO + 1) hqB (by omega))
      | _ =>
          simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
          exact progAllowed_append
            (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, p16, hFault, hRegP])
            (ih qO hO hqB hhB)
/-- Bounded-target `ProgAllowed` theorem for `relocCallUnit2A`, matching `TopPrologue.hProgAllowed`
and `AdvSubWhere.hProgAllowed` (only requiring `tgtOK t` on `[basePC, basePC + relocCallUnit2ALen p]`). -/
theorem relocCallUnit2A_progAllowed_bounded {r₀ r_A : ℕ} {tgtOK : ℕ → Prop}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (hRegP : ∀ i : Fin r₀, isProtectedCapReg (regOf i) = false)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hRange : ∀ t, basePC ≤ t → t ≤ basePC + relocCallUnit2ALen p → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p) := by
  have pSys : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false ∧
      isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false ∧
      isProtectedCapReg (regAOut (r_R := rChain) (r_A := r_A)) = false ∧
      isProtectedCapReg (regRetIdx (r_R := rChain) (r_A := r_A)) = false ∧
      isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  let qTot := (advQuerySitesAux 0 p).length; let hTot := (advHaltSitesAux 0 p).length
  let qS := basePC + (p.map callInstrLen2).sum + 1
  let hS := qS + 11 * qTot; let dispBase := hS + 5 * hTot
  have hDispLe : dispBase ≤ basePC + relocCallUnit2ALen p := by
    unfold relocCallUnit2ALen; dsimp [dispBase, hS, qS, qTot, hTot]; omega
  have hQSt : ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      basePC ≤ off → off + 11 * sites.length ≤ basePC + relocCallUnit2ALen p →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites) := by
    intro off k₀ sites; induction sites generalizing off k₀ with
    | nil => intros; exact progAllowed_nil _ _
    | cons _ _ ih =>
        intro hoff hEnd; simp only [List.length_cons] at hEnd
        exact progAllowed_append
          (by simp [compileCallQStubA, ProgAllowed, InstrAllowed, pSys, hQCall,
                hRange (off + 4) (by omega) (by omega), hRange (off + 8) (by omega) (by omega),
                hRange (off + 9) (by omega) (by omega)])
          (ih (off + 11) (k₀ + 1) (by omega) (by omega))
  have hHSt : ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      basePC ≤ off → off + 5 * sites.length ≤ basePC + relocCallUnit2ALen p →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallHStubsAuxA regOf bankBase exitPC off sites) := by
    intro off sites; induction sites generalizing off with
    | nil => intros; exact progAllowed_nil _ _
    | cons _ _ ih =>
        intro hoff hEnd; simp only [List.length_cons] at hEnd
        exact progAllowed_append
          (by simp [compileCallHStubA, ProgAllowed, InstrAllowed, pSys, hExit,
                hRange (off + 4) (by omega) (by omega)])
          (ih (off + 5) (by omega) (by omega))
  let leaves := FlatSessionPrologueCore.callDispLeaves2A regOf basePC p (advQuerySitesAux 0 p)
  have hEndBin : dispBase + (binTreeAux (regRet := regRetIdx (r_R := rChain) (r_A := r_A))
      regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p).length) 0 dispBase leaves).length =
      basePC + relocCallUnit2ALen p := by
    have hUL := relocCallUnit2A_length regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p
    rw [← hUL]; unfold relocCallUnit2A
    simp only [List.length_append, compileCallBodyAux2A_length, compileCallQStubsAuxA_length,
      compileCallHStubsAuxA_length]
    dsimp only [dispBase, hS, qS, qTot, hTot, leaves]; omega
  unfold relocCallUnit2A; dsimp only
  refine progAllowed_append (progAllowed_append (progAllowed_append
    (relocCallUnit2A_progAllowed_body regOf bankReg hRegP basePC faultPC p hFault hRange 0 0 p
      (by omega) (by omega))
    (hQSt _ 0 _ (by omega) (by omega))) (hHSt _ _ (by omega) (by omega)))
    (binTreeAux_progAllowed_bounded regRetIdx regTmp1 regOutLen (by simp [pSys]) _ 0 _ leaves
      (fun l hl => by
        rcases List.mem_map.1 hl with ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩
        have := callOff2_le_sum p (pc + 1)
        exact ⟨by simp [hRegP outLen], hRange _ (by dsimp only; omega) (by dsimp only; omega)⟩)
      (fun t h1 h2 => hRange t (by omega)
        (by dsimp only [dispBase, hS, qS, qTot, hTot, leaves] at h2 hEndBin ⊢; omega)))
/-- Bounded-target `ProgAllowed` theorem for `compileAdvUnit`, requiring `tgtOK t` only on
`[advBasePC, advBasePC + (compileAdvUnit ...).length]`. -/
theorem compileAdvUnit_progAllowed_bounded {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEmb : ∀ j, regOK (embA j) = true)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hO : regOK regAOut = true) (hR : regOK regRetIdx = true)
    (hTmp : regOK regTmp = true)
    (hQH : tgtOK qHandlerPC) (hHH : tgtOK hHandlerPC) (hFault : tgtOK faultPC)
    (hRange : ∀ t, advBasePC ≤ t →
      t ≤ advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A).length → tgtOK t) :
    ProgAllowed regOK tgtOK
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A) := by
  have hQLt : ∀ pc₀ (xs : List (RAMInstr r_A)) s, s ∈ advQuerySitesAux pc₀ xs → s.1 < pc₀ + xs.length := by
    intro pc₀ xs; induction xs generalizing pc₀ with
    | nil => intro _ h; simp [advQuerySitesAux] at h
    | cons y rest ih =>
        intro s hs; cases y <;> simp only [advQuerySitesAux, List.mem_cons] at hs
        case query => rcases hs with rfl | h'; · simp
                      · have := ih (pc₀ + 1) s h'; simp; omega
        all_goals (have := ih (pc₀ + 1) s hs; simp; omega)
  let qSites := advQuerySitesAux 0 p_A; let hSites := advHaltSitesAux 0 p_A
  let qS := advBasePC + p_A.length + 1
  let hS := qS + 5 * qSites.length; let dispBase := hS + 3 * hSites.length
  let dispCode := binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase
    (advDispLeaves embA advBasePC qSites)
  have hTotLen : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length =
      p_A.length + 1 + 5 * qSites.length + 3 * hSites.length + dispCode.length := by
    unfold compileAdvUnit
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
      compileHaltStubs_length]; rfl
  have hRange' : ∀ t, advBasePC ≤ t → t ≤ dispBase + dispCode.length → tgtOK t := fun t h1 h2 =>
    hRange t h1 (by rw [hTotLen]; omega)
  have hBody : ∀ (qO hO : ℕ) (xs : List (RAMInstr r_A)),
      qO + (advQuerySitesAux 0 xs).length ≤ qSites.length →
      hO + (advHaltSitesAux 0 xs).length ≤ hSites.length →
      ProgAllowed regOK tgtOK (compileAdvBodyAux embA advBasePC qS hS faultPC p_A.length qO hO xs) := by
    intro qO hO xs; induction xs generalizing qO hO with
    | nil => intros; simp [compileAdvBodyAux, ProgAllowed, InstrAllowed, hFault]
    | cons instr rest ih =>
        intro hqB hhB
        have ⟨hqR, hhR⟩ := advSitesAux_len_shift 1 0 rest
        cases instr with
        | jump t | branch _ t =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            refine progAllowed_cons.2 ⟨?_, ih qO hO hqB hhB⟩
            dsimp only [InstrAllowed]; split_ifs
            · exact hRange' (advBasePC + t) (by omega) (by omega)
            · exact hFault
        | query _ _ _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, hqR, hhR] at hqB hhB
            exact progAllowed_cons.2
              ⟨by simp [InstrAllowed, hRange' (qS + 5 * qO) (by omega) (by omega)],
                ih (qO + 1) hO (by omega) hhB⟩
        | halt _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, hqR, hhR] at hqB hhB
            exact progAllowed_cons.2
              ⟨by simp [InstrAllowed, hRange' (hS + 3 * hO) (by omega) (by omega)],
                ih qO (hO + 1) hqB (by omega)⟩
        | _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            exact progAllowed_cons.2 ⟨by simp [InstrAllowed, hEmb, hFault], ih qO hO hqB hhB⟩
  have hQSt : ∀ k₀ (sites : List _),
      ProgAllowed regOK tgtOK (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites) := by
    intro k₀ sites; induction sites generalizing k₀ with
    | nil => exact progAllowed_nil _ _
    | cons _ _ ih => exact progAllowed_append (by simp [compileQueryStub, ProgAllowed, InstrAllowed, hP, hL, hO, hR, hQH]) (ih _)
  have hHSt : ∀ (sites : List _), ProgAllowed regOK tgtOK (compileHaltStubs embA regAPtr regALen hHandlerPC sites) := by
    intro sites; induction sites with
    | nil => exact progAllowed_nil _ _
    | cons _ _ ih => exact progAllowed_append (by simp [compileHaltStub, ProgAllowed, InstrAllowed, hP, hL, hHH]) ih
  dsimp only [compileAdvUnit]
  refine progAllowed_append (progAllowed_append (progAllowed_append
    (hBody 0 0 p_A (by dsimp [qSites]; omega) (by dsimp [hSites]; omega)) (hQSt 0 qSites)) (hHSt hSites))
    (binTreeAux_progAllowed_bounded regRetIdx regTmp regVal hTmp _ 0 _ _
      (fun l hl => by
        rcases List.mem_map.1 hl with ⟨⟨pc, _, _, _, outLen⟩, hMem, rfl⟩
        have := hQLt 0 p_A _ hMem
        exact ⟨hEmb outLen, hRange' (advBasePC + pc + 1) (by omega) (by omega)⟩)
      (fun t h1 h2 => hRange' t (by omega) (by change t ≤ dispBase + dispCode.length at h2; exact h2)))
end ModelStage1Code
/-! ## §3. Stage-1 Semantics, Execution (`flatModelProl_exec`), & `TopPrologue` Builders -/
section ModelStage1Exec
/-- Embed a Stage-1 computation over `MPrimGA ℓ Pt + SessGA ℓ` into `unifSpec + spec_out`
by translating `.inr (.inl pq)` via `liftMP` and returning `dflt` on unreachable `SessGA` queries. -/
@[expose] def flatLiftStage1ToOut {Pt : Type} {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    {α : Type} (dflt : α) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α →
    OracleComp (unifSpec + spec_out) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (unifSpec + spec_out) α)
    (fun a => pure a)
    (fun q _ rec =>
      match q with
      | .inl u => liftM (OracleSpec.query (spec := unifSpec + spec_out) (.inl u)) >>= rec
      | .inr (.inl pq) => liftMP pq >>= rec
      | .inr (.inr _) => pure dflt)
theorem flatLiftStage1ToOut_eq_foldSub {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq,
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) =
        Subtype.val <$> HE.simMPrim pq)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α β : Type} (dflt : α)
    (K : α → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (flatLiftStage1ToOut liftMP dflt X) >>= K) =
      foldSub HE.simMPrim (fun _ _ _ => K dflt) (fun a _ => K a)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) () := by
  induction X using OracleComp.inductionOn with
  | pure a => simp [flatLiftStage1ToOut, foldSub_pure]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, bind_assoc, foldSub_bind]
        exact bind_congr fun v => ih v
      · simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, hLiftRes, map_eq_bind_pure_comp, bind_assoc,
          pure_bind, Function.comp_apply, foldSub_bind]
        exact bind_congr fun ans => ih ans.1
      · simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, simulateQ_pure,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
          pure_bind, Function.comp_apply]
        rfl
private theorem advQuerySitesAux_pc_ge {r_A : ℕ} :
    ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)) (s), s ∈ advQuerySitesAux pc₀ xs → pc₀ ≤ s.1
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | pc₀, instr :: rest, s, h => by
      cases instr with
      | query p l o ol =>
          simp only [advQuerySitesAux, List.mem_cons] at h
          rcases h with rfl | h'
          · exact le_rfl
          · exact Nat.le_trans (Nat.le_succ pc₀) (advQuerySitesAux_pc_ge (pc₀ + 1) rest s h')
      | _ =>
          simp only [advQuerySitesAux] at h
          exact Nat.le_trans (Nat.le_succ pc₀) (advQuerySitesAux_pc_ge (pc₀ + 1) rest s h)
/-- Because PCs in `advQuerySitesAux` are strictly increasing, `findIdx` recovers the exact site index `k`. -/
theorem advQuerySitesAux_findIdx_eq {r_A : ℕ} :
    ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)) (k : ℕ) (hk : k < (advQuerySitesAux pc₀ xs).length)
      (pc : ℕ) (ptr len outR outLen : Fin r_A),
      (advQuerySitesAux pc₀ xs)[k]'hk = (pc, ptr, len, outR, outLen) →
      (advQuerySitesAux pc₀ xs).findIdx (fun s => s.1 == pc) = k
  | _, [], k, hk, _, _, _, _, _, _ => by simp [advQuerySitesAux] at hk
  | pc₀, instr :: rest, k, hk, pc, ptr, len, outR, outLen, hAt => by
      cases instr with
      | query p l o ol =>
          cases k with
          | zero =>
              simp only [advQuerySitesAux, List.getElem_cons_zero, Prod.mk.injEq] at hAt
              rcases hAt with ⟨rfl, _⟩
              simp [advQuerySitesAux, List.findIdx_cons]
          | succ k' =>
              simp only [advQuerySitesAux, List.getElem_cons_succ] at hAt
              have hk' : k' < (advQuerySitesAux (pc₀ + 1) rest).length := by
                simp only [advQuerySitesAux, List.length_cons] at hk; omega
              have hMem : (pc, ptr, len, outR, outLen) ∈ advQuerySitesAux (pc₀ + 1) rest := by
                rw [← hAt]; exact List.getElem_mem hk'
              have hGe := advQuerySitesAux_pc_ge (pc₀ + 1) rest _ hMem
              have hNe : (pc₀ == pc) = false := beq_false_of_ne (by omega)
              simp only [advQuerySitesAux, List.findIdx_cons, hNe, Bool.false_eq_true, ↓reduceIte]
              exact congrArg (· + 1) (advQuerySitesAux_findIdx_eq (pc₀ + 1) rest k' hk' pc ptr len outR outLen hAt)
      | _ =>
          simp only [advQuerySitesAux] at hk hAt ⊢
          exact advQuerySitesAux_findIdx_eq (pc₀ + 1) rest k hk pc ptr len outR outLen hAt
theorem flatModelDispR_ge_init (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ flatModelDispR R := le_max_left _ _
theorem flatModelDispR_ge_pre (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.handlePreP).length ≤ flatModelDispR R :=
  le_trans (le_max_left _ _) (le_max_right _ _)
theorem flatModelDispR_ge_cd (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.chDoneP).length ≤ flatModelDispR R :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
theorem flatModelDispR_ge_res (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.resumeP).length ≤ flatModelDispR R :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
theorem flatModelDispR_ge_post (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.handlePostP).length ≤ flatModelDispR R :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
theorem flatModelDispR_ge_fin (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ flatModelDispR R :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
theorem decode_inl_of_flatR2QBufOK_false {ℓ n_sess rawLen : ℕ} {Pt : Type} [BitCodec Pt]
    {qPredSess : (SessGA ℓ).Domain → Prop} {bs rem : List Bool}
    {q : (MPrimGA ℓ Pt + SessGA ℓ).Domain}
    (hLaw : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hOK : flatR2QBufOK Pt ℓ n_sess qPredSess false rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain) bs = some (q, rem)) :
    ∃ pq : (MPrimGA ℓ Pt).Domain, q = .inl pq ∧ bs = BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain) := by
  rcases hOK with ⟨pq, rfl⟩ | ⟨hF, _⟩
  · have hD : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
        (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)) = some (.inl pq, []) := by
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
        (fun p => ((Sum.inl p.1 : (MPrimGA ℓ Pt + SessGA ℓ).Domain), p.2)) =
        some ((Sum.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain), [])
      rw [show BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq) = some (pq, []) by
        simpa using hLaw pq []]
      rfl
    rw [hD] at hDec
    injection hDec with hP
    exact ⟨pq, (Prod.mk.inj hP).1.symm, rfl⟩
  · exact Bool.noConfusion hF
theorem ramRunHaltsFlat_with_dataFits {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      RAMDataFits w c.data →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK
        (fun o sn t qP' qG' wP' => post o sn t qP' qG' wP' ∧ RAMDataFits w sn.data)
        fuel qP qG wP c
  | 0, _, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, _, hF, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' =>
            exact ramRunHaltsFlat_with_dataFits
              (ramDataFits_of_stepWithin_next_fl hF (supportAnsAt_subset_support _ _ hmem)) h
        | halt out c' =>
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
              ramDataFits_of_stepWithin_halt_fl hF (supportAnsAt_subset_support _ _ hmem)⟩⟩
/-- Shared Bank-`2` `R₂` core machine invariant unified across Stage 1 and Stage 2. -/
structure FlatR2CoreInv (w r_A phIdx c0 c1 : ℕ) (c : FlatCfg r_A) : Prop where
  hZ : c.data.regs regZero = 0
  hO : c.data.regs regOne = 1
  hW : c.data.regs regW = w
  hMF : ∀ a, (a < 2 * bankSz w ∨ 3 * bankSz w ≤ a) → c.data.mem a < 2 ^ w
  hTc : ∀ a ∈ c.touched, a < 15 * bankSz w
  hCF : ∀ cls : Fin 4, Fits w (c.data.regs (capReg cls))
  hC0 : c.data.regs (capReg 0) = c0
  hC1 : c.data.regs (capReg 1) = c1
  hBk : c.data.regs fcBank2 = 2 * bankSz w
  hPh : c.data.regs fcR2SavePh = phIdx
theorem FlatR2CoreInv.ofGlobal {w r_A phIdx c0 c1 : ℕ} {c : FlatCfg r_A}
    (hG : GlobalStateInv w c) (hC0 : c.data.regs (capReg 0) = c0)
    (hC1 : c.data.regs (capReg 1) = c1) (hBk : c.data.regs fcBank2 = 2 * bankSz w)
    (hPh : c.data.regs fcR2SavePh = phIdx) : FlatR2CoreInv w r_A phIdx c0 c1 c :=
  ⟨hG.hZero, hG.hOne, hG.hW, fun a _ => hG.hMemFits a, hG.hTouched, hG.hCapsFit, hC0, hC1, hBk, hPh⟩
theorem FlatR2CoreInv.step {w r_A r₂ phIdx c0 c1 : ℕ} {hr₂ : r₂ ≤ 256} {c c' : FlatCfg r_A}
    (hI : FlatR2CoreInv w r_A phIdx c0 c1 c)
    (htc : c'.touched ⊆ c.touched ∪ Finset.Ico (2 * bankSz w) (2 * bankSz w + bankSz w))
    (hFrR : ∀ rg, rg ≠ regTmp1 → (∀ i : Fin r₂, rg ≠ embFlatR2 hr₂ i) → c'.data.regs rg = c.data.regs rg)
    (hFrM : ∀ a, a < 2 * bankSz w ∨ 2 * bankSz w + bankSz w ≤ a → c'.data.mem a = c.data.mem a) :
    FlatR2CoreInv w r_A phIdx c0 c1 c' :=
  ⟨(hFrR _ (flatSys_ne_tmp1 0) (fun i => (embFlatR2_ne_s i).symm)).trans hI.hZ,
   (hFrR _ (flatSys_ne_tmp1 1) (fun i => (embFlatR2_ne_s i).symm)).trans hI.hO,
   (hFrR _ (flatSys_ne_tmp1 2) (fun i => (embFlatR2_ne_s i).symm)).trans hI.hW,
   fun a ha => by rw [hFrM a (by omega)]; exact hI.hMF a ha,
   fun a ha => (Finset.mem_union.1 (htc ha)).elim (hI.hTc a)
     (fun h1 => by have := (Finset.mem_Ico.1 h1).2; omega),
   fun cls => by rw [hFrR _ (flatCap_ne_sys cls 16) (fun _ => capReg_ne_fA cls _)]; exact hI.hCF cls,
   (hFrR _ (flatCap_ne_sys 0 16) (fun _ => capReg_ne_fA 0 _)).trans hI.hC0,
   (hFrR _ (flatCap_ne_sys 1 16) (fun _ => capReg_ne_fA 1 _)).trans hI.hC1,
   (hFrR _ flatCtrl_ne_s (fun i => (embFlatR2_ne_ctrl i).symm)).trans hI.hBk,
   (hFrR _ flatCtrl_ne_s (fun i => (embFlatR2_ne_ctrl i).symm)).trans hI.hPh⟩
theorem FlatR2CoreInv.mkGInvQ {r_A r₀ w phIdx c0 c1 : ℕ} {c_pre c_q : FlatCfg r_A} {c₀ : RAMCfg r₀}
    (hI : FlatR2CoreInv w r_A phIdx c0 c1 c_pre)
    (hMemQ : ∀ u < bankSz w, c_q.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hFitsC0 : RAMDataFits w c₀.data) (htcQ : c_q.touched = c_pre.touched)
    (hmemQ : c_q.data.mem = c_pre.data.mem)
    (hFrQ : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
      c_q.data.regs rg = c_pre.data.regs rg) : GlobalStateInv w c_q :=
  fsp_mkGInv_bank (bankBase := 2 * bankSz w)
    ((hFrQ _ (flatSys_notMem_qRegs 0)).trans hI.hZ) ((hFrQ _ (flatSys_notMem_qRegs 1)).trans hI.hO)
    ((hFrQ _ (flatSys_notMem_qRegs 2)).trans hI.hW)
    (fun a ha => by rw [hmemQ]; exact hI.hMF a (by omega)) hMemQ hFitsC0.2
    (fun a ha => by rw [htcQ] at ha; exact hI.hTc a ha)
    (fun cls => by rw [hFrQ _ (flatCap_notMem_qRegs cls)]; exact hI.hCF cls)
theorem FlatR2CoreInv.mkGInvHalt {r_A r₀ w phIdx c0 c1 : ℕ} {c_pre c_ex : FlatCfg r_A} {c₀' : RAMCfg r₀}
    (hI : FlatR2CoreInv w r_A phIdx c0 c1 c_pre)
    (hMemE : ∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = c₀'.data.mem u)
    (hMemFits' : ∀ a, c₀'.data.mem a < 2 ^ w) (htcE : c_ex.touched = c_pre.touched)
    (hmemE : c_ex.data.mem = c_pre.data.mem)
    (hFrE : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_ex.data.regs rg = c_pre.data.regs rg) :
    GlobalStateInv w c_ex :=
  fsp_mkGInv_bank (bankBase := 2 * bankSz w)
    ((hFrE _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hI.hZ)
    ((hFrE _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hI.hO)
    ((hFrE _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hI.hW)
    (fun a ha => by rw [hmemE]; exact hI.hMF a (by omega)) hMemE hMemFits'
    (fun a ha => by rw [htcE] at ha; exact hI.hTc a ha)
    (fun cls => by rw [hFrE _ (flatCap_ne_sys cls 10) (flatCap_ne_sys cls 11)]; exact hI.hCF cls)
theorem FlatR2CoreInv.ofDisp {w r_A r₂ phIdx c0 c1 : ℕ} {hr₂ : r₂ ≤ 256} {outLen : Fin r₂}
    {c_d c_after : FlatCfg r_A}
    (hmemA : c_after.data.mem = c_d.data.mem) (htcA : c_after.touched = c_d.touched)
    (hFrA : ∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR2 hr₂ outLen → c_after.data.regs rg = c_d.data.regs rg)
    (hZ : c_d.data.regs regZero = 0) (hO : c_d.data.regs regOne = 1) (hW : c_d.data.regs regW = w)
    (hMF : ∀ a, c_d.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c_d.touched, a < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, Fits w (c_d.data.regs (capReg cls)))
    (hC0 : c_d.data.regs (capReg 0) = c0) (hC1 : c_d.data.regs (capReg 1) = c1)
    (hBk : c_d.data.regs fcBank2 = 2 * bankSz w) (hPh : c_d.data.regs fcR2SavePh = phIdx) :
    FlatR2CoreInv w r_A phIdx c0 c1 c_after :=
  ⟨(hFrA _ (flatSys_ne_tmp1 0) (embFlatR2_ne_s outLen).symm).trans hZ,
   (hFrA _ (flatSys_ne_tmp1 1) (embFlatR2_ne_s outLen).symm).trans hO,
   (hFrA _ (flatSys_ne_tmp1 2) (embFlatR2_ne_s outLen).symm).trans hW,
   fun a _ => hmemA ▸ hMF a, fun a ha => hTc a (htcA ▸ ha),
   fun cls => by rw [hFrA _ (flatCap_ne_sys cls 16) (capReg_ne_fA cls _)]; exact hCF cls,
   (hFrA _ (flatCap_ne_sys 0 16) (capReg_ne_fA 0 _)).trans hC0,
   (hFrA _ (flatCap_ne_sys 1 16) (capReg_ne_fA 1 _)).trans hC1,
   (hFrA _ flatCtrl_ne_s (embFlatR2_ne_ctrl outLen).symm).trans hBk,
   (hFrA _ flatCtrl_ne_s (embFlatR2_ne_ctrl outLen).symm).trans hPh⟩
/-- Prim-call dispatch layout for Bank-2 `R₂` phases (`fcHybOwner = 1`). -/
structure FlatR2PrimLayout {r_A : ℕ} (isCoin : Bool) (w dPC : ℕ) (mode : CapMode)
    (callerBase : ℕ) (dispPCs : List ℕ) (faultPC : ℕ)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A))) where
  (entryPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC : ℕ)
  hPrimEq : primCallPC = entryPC + 1
  hHybEq : hybRetPC = primCallPC + 69
  hR2DispEq : r2DispIdxPC = hybRetPC + 1
  hProgSetC : ProgAt p entryPC [.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase]
  hProgHyb : ProgAt p (primCallPC + 1)
    (flatHybCallCode isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC)
  hProgBr : p[hybRetPC]? = some (.branch (.eq fcHybOwner regZero) r1DispIdxPC)
  hProgIdx : ProgAt p r2DispIdxPC (idxTableCode fcR2SavePh regTmp1 0 dispPCs faultPC)
@[expose] def FlatR2PrimLayout.ofCli {r_A : ℕ} {isCoin : Bool} {w dPC : ℕ} {mode : CapMode}
    {callerBase : ℕ} {dispPCs : List ℕ} {faultPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC : ℕ)
    (hPrimEq : primCallPC = r2PrimCallPC + 1) (hHybEq : hybRetPC = primCallPC + 69)
    (hR2DispEq : r2DispIdxPC = hybRetPC + 1)
    (hProgPrim : ProgAt p r2PrimCallPC
      ([.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] ++
        flatHybCallCode isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
        [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
        idxTableCode fcR2SavePh regTmp1 0 dispPCs faultPC)) :
    FlatR2PrimLayout isCoin w dPC mode callerBase dispPCs faultPC p :=
  let h012 := ProgAt.split_append hProgPrim
  let h01 := ProgAt.split_append h012.1
  let h0 := ProgAt.split_append h01.1
  ⟨r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC, r1DispIdxPC,
    hPrimEq, hHybEq, hR2DispEq, h0.1, by simpa [hPrimEq, Nat.add_assoc] using h0.2,
    by simpa [hHybEq, hPrimEq, flatHybCallCode_length, Nat.add_assoc] using h01.2 0 (by simp),
    by simpa [hR2DispEq, hHybEq, hPrimEq, flatHybCallCode_length, Nat.add_assoc] using h012.2⟩
section R2PrimLayout
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r_A : ℕ} {isCoin : Bool} {w dPC maxTime : ℕ} {mode : CapMode}
  {callerBase : ℕ} {dispPCs : List ℕ} {faultPC : ℕ}
  {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
private theorem FlatR2PrimLayout.exec_prefix
    (PL : FlatR2PrimLayout isCoin w dPC mode callerBase dispPCs faultPC p)
    (hw1 : 1 ≤ w) (hCallerFit : Fits w callerBase) (c : FlatCfg r_A)
    (hpc : c.pc = PL.entryPC) (hTime : c.time + 2 ≤ maxTime) :
    ∃ c' : FlatCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c' ∧
      c'.pc = PL.primCallPC + 1 ∧ c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧ c'.touched = c.touched ∧ c'.time = c.time + 2 ∧
      c'.data.regs (regHubCaller hrChain) = callerBase ∧ c'.data.regs fcHybOwner = 1 ∧
      ∀ rg, rg ≠ regHubCaller hrChain → rg ≠ fcHybOwner → c'.data.regs rg = c.data.regs rg := by
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  let c₀ : FlatCfg r_A := ⟨PL.primCallPC, c.data.set fcHybOwner 1, c.time + 1, c.queries, c.touched⟩
  let c₁ : FlatCfg r_A :=
    ⟨PL.primCallPC + 1, c₀.data.set (regHubCaller hrChain) callerBase, c₀.time + 1, c₀.queries, c₀.touched⟩
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c₀ := by
    simpa [c₀, hpc, PL.hPrimEq] using exec_const c (hpc ▸ PL.hProgSetC 0 (by simp)) hFit1 (by omega)
  have e1 : ramExec (spec := spec) w p maxTime c₀ = ramExec w p maxTime c₁ := by
    simpa [c₁, c₀, PL.hPrimEq] using exec_const c₀
      (by dsimp [c₀]; rw [PL.hPrimEq]; exact PL.hProgSetC 1 (by simp)) hCallerFit (by dsimp [c₀]; omega)
  exact ⟨c₁, e0.trans e1, rfl, rfl, rfl, rfl, rfl, by simp [c₁, RAMData.set],
    by dsimp [c₁, c₀, RAMData.set, fcHybOwner, flatCtrl, regHubCaller]
       rw [Function.update_of_ne (fR_ne_fA _ _).symm, Function.update_self],
    fun rg h1 h2 => by simp [c₁, c₀, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]⟩
private theorem FlatR2PrimLayout.exec_suffix {phIdx : ℕ}
    (PL : FlatR2PrimLayout isCoin w dPC mode callerBase dispPCs faultPC p)
    (hw64 : 64 ≤ w) (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    (c : FlatCfg r_A) (hpc : c.pc = PL.hybRetPC) (hZero : c.data.regs regZero = 0)
    (hPh : c.data.regs fcR2SavePh = phIdx) (hOw : c.data.regs fcHybOwner = 1)
    (hTime : c.time + 1 + 2 * (phIdx + 1) ≤ maxTime) :
    ∃ c_d : FlatCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c_d ∧
      c_d.pc = dispPCs[phIdx]'hPhLt ∧ (∀ rg, rg ≠ regTmp1 → c_d.data.regs rg = c.data.regs rg) ∧
      c_d.data.mem = c.data.mem ∧ c_d.queries = c.queries ∧ c_d.touched = c.touched ∧
      c_d.time ≤ c.time + 1 + 2 * (phIdx + 1) := by
  have hFitPh : Fits w phIdx := by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64; omega
  let c₁ : FlatCfg r_A := ⟨PL.r2DispIdxPC, c.data, c.time + 1, c.queries, c.touched⟩
  have ePre : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c₁ := by
    simpa [c₁, hpc, PL.hR2DispEq] using
      exec_branch_eq_false c (hpc ▸ PL.hProgBr) (by rw [hOw, hZero]; decide) (by omega)
  obtain ⟨c_d, eIdx, hpcD, hFrD, hmemD, hqD, htcD, htD⟩ :=
    idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      flatCtrl_ne_s 0 phIdx PL.r2DispIdxPC faultPC dispPCs hPhLt PL.hProgIdx c₁ rfl
      (by simpa [c₁, fcR2SavePh] using hPh) (by simpa using hFitPh) (by dsimp [c₁]; omega)
  exact ⟨c_d, ePre.trans eIdx, hpcD, hFrD, hmemD, hqD, htcD, by dsimp [c₁] at htD; omega⟩
end R2PrimLayout
/-- Shared `PL.exec_prefix` → `HE.exec_mprim` → `PL.exec_suffix` kernel unifying Stage-1 and
Stage-2 `R₂` `MPrimGA` queries. -/
theorem FlatR2PrimLayout.exec_hyb_step {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A w slotWords callerBase maxTime abortPC dPC faultPC phIdx : ℕ}
    {retTargets dispPCs : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    (PL : FlatR2PrimLayout HE.isCoin w dPC mode callerBase dispPCs faultPC p)
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hCallerLt : callerBase < retTargets.length)
    (hRetTarget : retTargets[callerBase]'hCallerLt = PL.primCallPC + 1 + 34)
    (hCallerFit : Fits w callerBase)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    {pq : (MPrimGA ℓ Pt).Domain} {rem : List Bool} {c_br : FlatCfg r_A}
    (hG : GlobalStateInv w c_br) (hpc : c_br.pc = PL.entryPC)
    (hCapPos : 0 < c_br.data.regs (capReg 0)) (hPh : c_br.data.regs fcR2SavePh = phIdx)
    (hInEnd : c_br.data.regs regAPtr + wordsFor w (c_br.data.regs regALen) ≤ 4 * bankSz w)
    (hFitWLen : Fits w (w + c_br.data.regs regALen))
    (hInWords : 1 + wordsFor w (c_br.data.regs regALen) ≤ bankSz w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c_br.data.mem (c_br.data.regs regAPtr) (c_br.data.regs regALen)) = some (.inl pq, rem))
    (hAnsOK : ∀ a : (MPrimGA ℓ Pt).Range pq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w ∧
      c_br.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w ∧
      c_br.time + 73 + 2 * (callerBase + 1) + 2 * (phIdx + 1) +
        12 * wordsFor w (c_br.data.regs regALen) + 12 * (packBits w bits).length ≤ maxTime)
    (hPreTime : c_br.time + 47 + 12 * wordsFor w (c_br.data.regs regALen) ≤ maxTime) :
    ∃ nextD : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        FlatCfg r_A,
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_br) =
        (HE.simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime (nextD ans))) ∧
      ∀ ans,
        let bits := BitCodec.encode
          (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
        let c_d := nextD ans
        c_d.pc = dispPCs[phIdx]'hPhLt ∧ c_d.data.regs regOutLen = bits.length ∧
        c_d.data.regs regRetIdx = c_br.data.regs regRetIdx ∧
        c_d.data.regs regZero = 0 ∧ c_d.data.regs regOne = 1 ∧ c_d.data.regs regW = w ∧
        (∀ a, c_d.data.mem a < 2 ^ w) ∧ (∀ a ∈ c_d.touched, a < 15 * bankSz w) ∧
        (∀ cls : Fin 4, Fits w (c_d.data.regs (capReg cls))) ∧
        c_d.data.regs (capReg 0) = c_br.data.regs (capReg 0) - 1 ∧
        c_d.data.regs fcR2SavePh = phIdx ∧
        (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
          rg ≠ regHubCaller hrChain → rg ≠ regTmp1 → c_d.data.regs rg = c_br.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          c_d.data.mem (c_br.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c_br.data.regs regAOut ∨ c_br.data.regs regAOut + (packBits w bits).length ≤ a) →
          c_d.data.mem a = c_br.data.mem a) ∧
        c_d.queries = c_br.queries + 1 ∧
        c_d.time ≤ c_br.time + 73 + 2 * (callerBase + 1) + 2 * (phIdx + 1) +
          12 * wordsFor w (c_br.data.regs regALen) + 12 * (packBits w bits).length := by
  obtain ⟨c_q1, eSetC, hpcQ1, hmemQ1, hqQ1, htcQ1, htQ1, hHC, hOw, hFr1⟩ :=
    PL.exec_prefix (spec := spec_out) (maxTime := maxTime) (by have := G_geom.hw_lo; omega)
      hCallerFit c_br hpc (by omega)
  have hFr1S : ∀ (j : ℕ) (hj : j < 22 := by decide), c_q1.data.regs (sysReg j hj) = c_br.data.regs (sysReg j hj) :=
    fun j hj => hFr1 _ (sysReg_ne_fR j hj _) (flatCtrl_ne_s (hk := hj)).symm
  have hFr1C : ∀ cls : Fin 4, c_q1.data.regs (capReg cls) = c_br.data.regs (capReg cls) :=
    fun cls => hFr1 _ (flatCap_ne_hubCaller cls) (flatCap_ne_ctrl cls 1)
  have hG1 : GlobalStateInv w c_q1 :=
    ⟨(hFr1S 0).trans hG.hZero, (hFr1S 1).trans hG.hOne, (hFr1S 2).trans hG.hW,
     by rw [hmemQ1]; exact hG.hMemFits, by rw [htcQ1]; exact hG.hTouched,
     fun cls => by rw [hFr1C cls]; exact hG.hCapsFit cls⟩
  have hAP1 : c_q1.data.regs regAPtr = c_br.data.regs regAPtr := hFr1S 10
  have hAL1 : c_q1.data.regs regALen = c_br.data.regs regALen := hFr1S 11
  have hAO1 : c_q1.data.regs regAOut = c_br.data.regs regAOut := hFr1S 12
  have hRT1 : c_q1.data.regs regRetIdx = c_br.data.regs regRetIdx := hFr1S 13
  obtain ⟨nextC, eHyb, hNextP⟩ := HE.exec_mprim (G_other := SessGA ℓ) G_geom hMode hCallerLt hRetTarget
    H PL.hProgHyb pq rem c_q1 hG1 hpcQ1 hHC (by rw [hFr1C 0]; exact hCapPos)
    (by rw [hAP1, hAL1]; exact hInEnd) (by rw [hAL1]; exact hFitWLen) (by rw [hAL1]; exact hInWords)
    (by rw [hmemQ1, hAP1, hAL1]; exact hDec)
    (fun a hSh => let ⟨h1, h2, h3, h4⟩ := hAnsOK a hSh
      ⟨h1, h2, by rw [hAO1]; exact h3, by rw [hAL1, htQ1]; omega⟩)
    (by rw [hAL1, htQ1]; omega)
  have hSuf : ∀ ans, ∃ c_d : FlatCfg r_A,
      ramExec (spec := spec_out) w p maxTime (nextC ans) = ramExec w p maxTime c_d ∧
      c_d.pc = dispPCs[phIdx]'hPhLt ∧ (∀ rg, rg ≠ regTmp1 → c_d.data.regs rg = (nextC ans).data.regs rg) ∧
      c_d.data.mem = (nextC ans).data.mem ∧ c_d.queries = (nextC ans).queries ∧
      c_d.touched = (nextC ans).touched ∧ c_d.time ≤ (nextC ans).time + 1 + 2 * (phIdx + 1) := fun ans => by
    obtain ⟨hGN, hpcN, _, _, _, _, hFrN, _, _, _, htN⟩ := hNextP ans
    have h4 := (hAnsOK ans.1 ans.2).2.2.2
    exact PL.exec_suffix (spec := spec_out) (maxTime := maxTime) G_geom.hw_lo hPhLt hPhLe3
      (nextC ans) hpcN hGN.hZero
      ((hFrN _ (isHubSavedReg_flatCtrl 0 20 (by decide)) flatCtrl_ne).trans
        ((hFr1 _ (flatCtrl_ne_hubCaller 20) flatCtrl_ne).trans hPh))
      ((hFrN _ (isHubSavedReg_flatCtrl 0 1 (by decide)) flatCtrl_ne).trans hOw)
      (by rw [hAL1, htQ1] at htN; omega)
  choose nextD hSufP using hSuf
  refine ⟨nextD, by rw [eSetC, eHyb]; exact bind_congr fun ans => congrArg _ (hSufP ans).1, fun ans => ?_⟩
  obtain ⟨hGN, _, hOLN, _, _, hC0N, hFrN, hMemInN, hMemOutN, hQN, htN⟩ := hNextP ans
  obtain ⟨_, hpcD, hFrD, hmemD, hqD, htcD, htD⟩ := hSufP ans
  have hFrAll : ∀ rg, IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
      rg ≠ regHubCaller hrChain → rg ≠ regTmp1 → (nextD ans).data.regs rg = c_br.data.regs rg :=
    fun rg hH hSO hO hHC' hT1 => (hFrD rg hT1).trans ((hFrN rg hH hSO).trans (hFr1 rg hHC' hO))
  exact ⟨hpcD, (hFrD _ (flatSys_ne_tmp1 15)).trans hOLN,
    (hFrD _ (flatSys_ne_tmp1 13)).trans
      ((hFrN _ (isHubSavedReg_regRetIdx hrChain 0) (flatCtrl_ne_s).symm).trans hRT1),
    (hFrD _ (flatSys_ne_tmp1 0)).trans hGN.hZero, (hFrD _ (flatSys_ne_tmp1 1)).trans hGN.hOne,
    (hFrD _ (flatSys_ne_tmp1 2)).trans hGN.hW,
    fun a => by rw [hmemD]; exact hGN.hMemFits a, fun a ha => by rw [htcD] at ha; exact hGN.hTouched a ha,
    fun cls => by rw [hFrD _ (flatCap_ne_sys cls 16)]; exact hGN.hCapsFit cls,
    (hFrD _ (flatCap_ne_sys 0 16)).trans (hC0N.trans (by rw [hFr1C 0])),
    (hFrAll fcR2SavePh (isHubSavedReg_flatCtrl 0 20 (by decide)) flatCtrl_ne flatCtrl_ne
      (flatCtrl_ne_hubCaller 20) flatCtrl_ne_s).trans hPh,
    hFrAll, fun j hj => by rw [hmemD, ← hAO1]; exact hMemInN j hj,
    fun a h1 h2 => by rw [hmemD, hMemOutN a h1 (by rw [hAO1]; exact h2), hmemQ1],
    by rw [hqD, hQN, hqQ1], by rw [hAL1, htQ1] at htN; omega⟩
/-- Frame lemma for bulk constant-register updates. -/
theorem foldl_update_eq_of_not_mem {α β : Type} [DecidableEq α]
    (f : α → β) (pairs : List (α × β)) (x : α) (hx : ∀ kv ∈ pairs, x ≠ kv.1) :
    pairs.foldl (fun g kv => Function.update g kv.1 kv.2) f x = f x := by
  induction pairs generalizing f with
  | nil => rfl
  | cons kv rest ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun kv' h' => hx kv' (List.mem_cons_of_mem _ h')),
        Function.update_of_ne (hx kv (List.mem_cons_self ..))]
/-- Execute a contiguous list of `.const` instructions in one `ramExec` step-chain. -/
theorem exec_constPairs {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime pc : ℕ} {p : RAMProgram r}
    (pairs : List (Fin r × ℕ)) (c : RAMCfg r)
    (hProg : ProgAt p pc (pairs.map fun kv => RAMInstr.const kv.1 kv.2))
    (hpc : c.pc = pc)
    (hFits : ∀ kv ∈ pairs, Fits w kv.2)
    (hTime : c.time + pairs.length ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        ⟨pc + pairs.length,
          ⟨pairs.foldl (fun f kv => Function.update f kv.1 kv.2) c.data.regs, c.data.mem⟩,
          c.time + pairs.length, c.queries, c.touched⟩ := by
  induction pairs generalizing pc c with
  | nil => cases c; simp only at hpc; subst hpc; simp
  | cons kv rest ih =>
      let c₁ : RAMCfg r := ⟨pc + 1, c.data.set kv.1 kv.2, c.time + 1, c.queries, c.touched⟩
      have e1 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_const (spec := spec) (maxTime := maxTime) c
          (by rw [hpc]; exact hProg 0 (by simp)) (hFits kv (List.mem_cons_self ..)) (by simp at hTime; omega)
      have hRest : ProgAt p (pc + 1) (rest.map fun kv => RAMInstr.const kv.1 kv.2) := fun i hi => by
        have h := hProg (i + 1) (by simp at hi ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
      have e2 := ih (pc := pc + 1) c₁ hRest rfl (fun kv' h' => hFits kv' (List.mem_cons_of_mem _ h'))
        (by dsimp [c₁]; simp at hTime; omega)
      refine e1.trans ?_
      simpa [c₁, RAMData.set, Nat.add_assoc, Nat.add_comm 1 rest.length] using e2
/-- Extract fields of `ramLoad w (RAMSnapshot.empty r) [] = some c`. -/
theorem ramLoad_empty_ok {r w : ℕ} {c : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) [] = some c) :
    c.pc = 0 ∧ c.time = 0 ∧ c.queries = 0 ∧
    (∀ i : Fin r, c.data.regs i = 0) ∧ (∀ u, c.data.mem u = 0) := by
  simp only [ramLoad] at hLoad; split_ifs at hLoad
  injection hLoad with hEq; subst hEq
  exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => by
    simp [RAMSnapshot.empty, RAMData.zero, packBits_nil, writeWords_cons, writeWords_nil]⟩
/-- Execute `flatLoadEmptyCode addr` preserving `GlobalStateInv`. -/
theorem flatLoadEmptyCode_exec_gsi {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime pc addr : ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hProg : ProgAt p pc (flatLoadEmptyCode addr))
    (hFitAddr : Fits w addr) (hAddrLt : addr < 15 * bankSz w)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG : GlobalStateInv w c) (hpc : c.pc = pc) (hTime : c.time + 2 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = pc + 2 ∧
      c'.data.mem = Function.update c.data.mem addr 0 ∧
      c'.queries = c.queries ∧ c'.time = c.time + 2 ∧
      ∀ rg, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨c', e, hpc', hmem', hq', htc', ht', hFr'⟩ :=
    flatLoadEmptyCode_exec (spec := spec) (maxTime := maxTime) hProg hFitAddr c hpc hG.hZero hTime
  exact ⟨c', e, fsp_mkGInv_tmp1 hG hFr'
    (fun a => by rw [hmem']; by_cases ha : a = addr <;> simp [ha, hG.hMemFits])
    (fun a ha => by rw [htc'] at ha; rcases Finset.mem_insert.1 ha with rfl | h0; exact hAddrLt; exact hG.hTouched a h0),
    hpc', hmem', hq', ht', hFr'⟩
/-- Shared `flatExtractCtx768Code` + `.jump nextPC` execution helper (reused by Model & CLI
`chDone` and paused Stage-1 exits). -/
theorem flatExtractCtx_and_jump_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime extractCtxPC nextPC : ℕ}
    {saveTopSlot28 : Bool} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC))
    (hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC))
    (x : In_top) (ctx : PrefixCtx) (remC : List Bool) (srcLen : ℕ)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG : GlobalStateInv w c) (hpc : c.pc = extractCtxPC)
    (hSrcLt : c.data.regs regAPtr + wordsFor w 768 ≤ 4 * bankSz w)
    (hDecUnp : BitCodec.decode (α := PrefixCtx)
      (unpackWords w c.data.mem (c.data.regs regAPtr) srcLen) = some (ctx, remC))
    (hT28 : saveTopSlot28 = true →
      unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hTime : c.time + 16153 ≤ maxTime) :
    ∃ c_nxt : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c = ramExec w p maxTime c_nxt ∧
      GlobalStateInv w c_nxt ∧ c_nxt.pc = nextPC ∧
      unpackWords w c_nxt.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode ctx).length =
        BitCodec.encode ctx ∧
      (∀ a < 12 * bankSz w, c_nxt.data.mem a = c.data.mem a) ∧
      (saveTopSlot28 = true →
        unpackWords w c_nxt.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_nxt.queries = c.queries ∧ c_nxt.time ≤ c.time + 16153 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_nxt.data.regs rg = c.data.regs rg := by
  let _ := hInSlot
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  obtain ⟨c_ext, eExt, hGExt, hpcExt, hmemExt, hqExt, htExt, hFrExt⟩ :=
    flatExtractCtx768Code_exec (spec := spec_out) (maxTime := maxTime) G_geom hSlot768 hProgExt
      c hG hpc hSrcLt ctx remC srcLen hDecUnp (by omega)
  let c_nxt : FlatCfg r_A := ⟨nextPC, c_ext.data, c_ext.time + 1, c_ext.queries, c_ext.touched⟩
  have eJmp : ramExec (spec := spec_out) w p maxTime c_ext = ramExec w p maxTime c_nxt := by
    simpa [c_nxt, hpcExt] using exec_jump (spec := spec_out) (maxTime := maxTime) c_ext
      (hpcExt ▸ hpJmpNext) (by omega)
  exact ⟨c_nxt, eExt.trans eJmp, { hGExt with }, rfl,
    by change unpackWords w c_ext.data.mem _ _ = _; rw [hmemExt]; exact unpackWords_writeWords_packBits hw0 _ _ _,
    fun a ha => by
      change c_ext.data.mem a = _; rw [hmemExt]
      exact writeWords_out _ _ _ a (Or.inl (by unfold ctxSlotAddr slotBase; omega)),
    flatCli_t28_congr hT28 fun j _ => by
      change c_ext.data.mem _ = _; rw [hmemExt]
      exact writeWords_out _ _ _ _ (Or.inr (by rw [packBits_length hw0, encode_prefixCtx_length]; unfold topSlot28 ctxSlotAddr slotBase; omega)),
    hqExt, by dsimp only [c_nxt]; omega, hFrExt⟩
/-- Shared Catch-C early-abort execution (`zeroWordsCode` on `ctxSlotAddr` + `.const fcPaused 2`
+ `.jump nextPC`), reused by Model & CLI Stage-1 abort paths. -/
theorem flatAbortStage1_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime abortStage1PC nextPC : ℕ}
    {saveTopSlot28 : Bool} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords) (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hProgAbZero : ProgAt p abortStage1PC
      (zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) abortStage1PC))
    (hpAbSet : p[abortStage1PC + 6]? = some (.const fcPaused 2))
    (hpAbJmp : p[abortStage1PC + 7]? = some (.jump nextPC))
    (x : In_top) (c_ab : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGAb : GlobalStateInv w c_ab) (hpcAb : c_ab.pc = abortStage1PC)
    (hT28Ab : saveTopSlot28 = true →
      unpackWords w c_ab.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hTimeAb : c_ab.time + (4 * wordsFor w 768 + 6) ≤ maxTime) :
    ∃ c_nxt : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c_ab = ramExec w p maxTime c_nxt ∧
      GlobalStateInv w c_nxt ∧ c_nxt.pc = nextPC ∧ c_nxt.data.regs fcPaused = 2 ∧
      unpackWords w c_nxt.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode zeroPrefixCtx).length =
        BitCodec.encode zeroPrefixCtx ∧
      (∀ a < 12 * bankSz w, c_nxt.data.mem a = c_ab.data.mem a) ∧
      (saveTopSlot28 = true →
        unpackWords w c_nxt.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_nxt.queries = c_ab.queries ∧ c_nxt.time ≤ c_ab.time + (4 * wordsFor w 768 + 5) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ≠ fcPaused → rg ≠ regTmp1 → rg ≠ regTmp2 →
        c_nxt.data.regs rg = c_ab.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hCtxEnd : ctxSlotAddr w slotWords + wordsFor w 768 ≤ 15 * bankSz w := by
    have := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  have hNDZero : List.Nodup
      ([regZero, regOne, regTmp1, regTmp2] : List (Fin (linkRegs rChain (flatRShift + r_A)))) := by
    simp [sysReg_ne]
  obtain ⟨c_z, eZ, hpcZ, hmemZ, hqZ, htcZ, htZ, hFrZ⟩ :=
    zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime)
      regZero regOne regTmp1 regTmp2 hNDZero (ctxSlotAddr w slotWords) (wordsFor w 768)
      abortStage1PC (by have := G_geom.pow_eq; have := Nat.two_pow_pos (w - 4); unfold Fits bankSz at *; omega)
      hProgAbZero c_ab hpcAb hGAb.hZero hGAb.hOne (by omega)
  have hFit2 : Fits w 2 := by
    unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega
  let c_s : FlatCfg r_A := ⟨abortStage1PC + 7, c_z.data.set fcPaused 2, c_z.time + 1, c_z.queries, c_z.touched⟩
  let c_nxt : FlatCfg r_A := ⟨nextPC, c_s.data, c_s.time + 1, c_s.queries, c_s.touched⟩
  have eSet : ramExec (spec := spec_out) w p maxTime c_z = ramExec w p maxTime c_s := by
    simpa [c_s, hpcZ] using exec_const (spec := spec_out) (maxTime := maxTime) c_z (hpcZ ▸ hpAbSet) hFit2 (by omega)
  have eJmp : ramExec (spec := spec_out) w p maxTime c_s = ramExec w p maxTime c_nxt :=
    exec_jump c_s hpAbJmp (by dsimp [c_s]; omega)
  have hFr : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ≠ fcPaused → rg ≠ regTmp1 → rg ≠ regTmp2 → c_nxt.data.regs rg = c_ab.data.regs rg :=
    fun rg nP n1 n2 => by
      change (c_z.data.set fcPaused 2).regs rg = _
      simp only [RAMData.set, Function.update_of_ne nP]; exact hFrZ rg n1 n2
  refine ⟨c_nxt, eZ.trans (eSet.trans eJmp),
    fsp_mkGInv_ctrl1_tmp2 (ci := 2) (by decide) hGAb hFr
      (fun a => by change c_z.data.mem a < 2 ^ w; rw [hmemZ]; unfold zeroMemRange; split_ifs; exact Nat.two_pow_pos w; exact hGAb.hMemFits a)
      (fun a ha => by
        change a ∈ c_z.touched at ha; rw [htcZ] at ha
        exact (Finset.mem_union.1 ha).elim (hGAb.hTouched a) (fun h => by have := (Finset.mem_Ico.1 h).2; omega)),
    rfl, by simp [c_nxt, c_s, RAMData.set],
    by change unpackWords w c_z.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode zeroPrefixCtx).length = _
       rw [encode_zeroPrefixCtx, List.length_replicate]
       exact unpackWords_zero_eq_replicate hw0 fun j hj => by
         rw [hmemZ]; unfold zeroMemRange; simp [show ctxSlotAddr w slotWords ≤ ctxSlotAddr w slotWords + j ∧
           ctxSlotAddr w slotWords + j < ctxSlotAddr w slotWords + wordsFor w 768 by omega],
    fun a ha => by
      change c_z.data.mem a = _; rw [hmemZ]; unfold zeroMemRange
      simp only [show ¬ (ctxSlotAddr w slotWords ≤ a ∧ a < ctxSlotAddr w slotWords + wordsFor w 768) by
        unfold ctxSlotAddr slotBase; omega, ↓reduceIte],
    flatCli_t28_congr hT28Ab fun j _ => by
      change c_z.data.mem _ = _; rw [hmemZ]; unfold zeroMemRange
      simp only [show ¬ (ctxSlotAddr w slotWords ≤ topSlot28 w slotWords + j ∧
        topSlot28 w slotWords + j < ctxSlotAddr w slotWords + wordsFor w 768) by
        unfold topSlot28 ctxSlotAddr slotBase; omega, ↓reduceIte],
    hqZ, by dsimp only [c_nxt, c_s]; omega, hFr⟩
/-- Bundled Stage-1 `R₂` execution environment shared across Model (`hasOwner = false`)
and CLI (`hasOwner = true`) phases (`initP`, `handlePreP`, `chDoneP`). -/
structure FlatR2Stage1Env {ιOut : Type} (spec_out : OracleSpec ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    (Pt : Type) [BitCodec Pt] (ℓ r_A w slotWords callerBase maxTime abortPC dPC faultPC : ℕ)
    (ansSess : (SessGA ℓ).Domain → ℕ) (qPredSess : (SessGA ℓ).Domain → Prop)
    (n_sess wPCap : ℕ) (preRets postRets dispPCs : List ℕ)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A)))
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (dispR primStepCost : ℕ) where
  G_geom : BankGeom w slotWords
  hMode : ModeSpec mode spec_out w clsP
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNESess : ShortAnsNonemptyAt (SessGA ℓ) ansSess
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    wordsFor w qLen ≤ wPCap →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  PL : FlatR2PrimLayout HE.isCoin w dPC mode callerBase dispPCs faultPC p
  hPreLen : preRets.length = callerBase
  hCallerFit : Fits w callerBase
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    (preRets ++ [PL.primCallPC + 1 + 34] ++ postRets) faultPC p
  hPrimCostGe : 102 + 2 * callerBase + 2 * dispR ≤ primStepCost
section R2Stage1Exec
variable {ιOut : Type} {spec_out : OracleSpec ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A w slotWords callerBase maxTime abortPC dPC faultPC : ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {n_sess wPCap : ℕ} {preRets postRets dispPCs : List ℕ}
  {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
  {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
  {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256} {dispR primStepCost : ℕ}
local notation "S1E" =>
  FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime
    abortPC dPC faultPC ansSess qPredSess n_sess wPCap preRets postRets dispPCs p HE R hr₂
    dispR primStepCost
local notation "FReg" => Fin (linkRegs rChain (flatRShift + r_A))
local notation "cQB" => CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1))
local notation "execOut " c:max =>
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)
local notation "bSumR2" => ansBudgetSum (mprimAnsBudget ℓ) ansSess
local notation "simR2" => simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) bSumR2)
private abbrev R2S1Inv (w r_A phIdx primStepCost cap1 : ℕ) {r₂ : ℕ} (hr₂ : r₂ ≤ 256)
    (c_in : FlatCfg r_A) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Unit → FlatCfg r_A → Prop :=
  fun tU qP qG wP c0 c1 _ c_L =>
    FlatR2CoreInv w r_A phIdx c0 c1 c_L ∧ qG = 0 ∧ c1 = cap1 ∧ R2S1Frame hr₂ c_in c_L ∧
    (∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨
      hubBuf2Addr w + bankSz w ≤ a) → c_L.data.mem a = c_in.data.mem a) ∧
    c_L.queries = c_in.queries + qP ∧
    c_L.time ≤ c_in.time + 2 * tU + primStepCost * qP + 12 * wP
/-- **Unified parametric Stage-1 `R₂` phase execution engine** across `initP`, `handlePreP`, and `chDoneP`. -/
theorem FlatR2Stage1Env.exec (E : S1E)
    (phIdx : ℕ) (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    (unitPC exitPC : ℕ) (p₀ : RAMProgram R.r)
    (hDispAt : dispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hSitesFit : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hDispLe : advDispFuel (advQuerySitesAux 0 p₀).length ≤ dispR)
    (hProgUnit : ProgAt p unitPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        unitPC E.PL.entryPC exitPC faultPC p₀))
    {T₀ tRem qPRem wPRem tReserve : ℕ}
    {post₀ : List Bool → RAMSnapshot R.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {β : Type} (Rel_final : Option (List Bool × FlatCfg r_A) → β → Prop)
    (K_err : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_cont : List Bool → RAMCfg R.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_none : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hPostBounds : ∀ out snap tU qP qG wP, post₀ out snap tU qP qG wP →
      qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
    (hwPRemLe : wPRem ≤ wPCap)
    (snap : RAMSnapshot R.r) (inBits : List Bool) (c₀ : RAMCfg R.r)
    (hLoad : ramLoad w snap inBits = some c₀) (hFitsSnap : RAMDataFits w snap.data)
    (hHalts : ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ T₀ (bankSz w)
      bSumR2 (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ 0 0 0 c₀)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false) p₀ T₀ bSumR2 T₀ c₀)
    (cap0 cap1 : ℕ) (c_in : FlatCfg r_A)
    (hGIn : GlobalStateInv w c_in) (hpcIn : c_in.pc = unitPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w) (hPhIn : c_in.data.regs fcR2SavePh = phIdx)
    (hR2In : ∀ i : Fin R.r, c_in.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hTimeIn : c_in.time + (2 * tRem + primStepCost * qPRem + 12 * wPRem) +
      tReserve + 20 ≤ maxTime)
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (tU qP wP cap0' : ℕ) (c_ex : FlatCfg r_A),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ tU qP 0 wP →
      RAMDataFits w c₀'.data → tU ≤ tRem → qP ≤ qPRem → wP ≤ wPRem →
      GlobalStateInv w c_ex → c_ex.pc = exitPC →
      c_ex.data.regs (capReg 0) = cap0' → c_ex.data.regs (capReg 1) = cap1 →
      c_ex.data.regs regALen = outBits.length →
      2 * bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 3 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R.r, c_ex.data.regs (embFlatR2 hr₂ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = c₀'.data.mem u) →
      R2S1Frame hr₂ c_in c_ex →
      (∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨
        hubBuf2Addr w + bankSz w ≤ a) → c_ex.data.mem a = c_in.data.mem a) →
      c_ex.queries = c_in.queries + qP →
      c_ex.time + (2 * (tRem - tU) + primStepCost * (qPRem - qP) +
        12 * (wPRem - wP)) + tReserve + 14 ≤ maxTime →
      cQB Rel_final cap0' cap1 (execOut c_ex) (K_cont outBits c₀')) :
    cQB Rel_final cap0 cap1 (execOut c_in)
      (foldSub HE.simMPrim (fun _ _ _ => K_err)
        (fun res _ => match res with | some (out, c₀') => K_cont out c₀' | none => K_none)
        (simR2 (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ T₀ c₀))
        ()) := by
  have hw0 : 0 < w := by have := E.G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := E.G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFits0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hFitsSnap hLoad
  obtain ⟨hC0pc, hC0t, _, _, _⟩ := flatRamLoad_props hLoad
  have hNE := shortAnsNonemptyAt_sum E.hShortNEMPrim E.hShortNESess
  have hPostB4 : ∀ o sn tU qP qG wP, post₀ o sn tU qP qG wP ∧ RAMDataFits w sn.data →
      tU ≤ tRem ∧ qP ≤ qPRem ∧ qG ≤ 0 ∧ wP ≤ wPRem := fun o sn tU qP qG wP h =>
    let ⟨h1, h2, h3, h4⟩ := hPostBounds o sn tU qP qG wP h.1; ⟨h2, h3, by omega, h4⟩
  have hCallerLt : callerBase < (preRets ++ [E.PL.primCallPC + 1 + 34] ++ postRets).length := by
    simp [E.hPreLen]
  have hRetTarget : (preRets ++ [E.PL.primCallPC + 1 + 34] ++ postRets)[callerBase]'hCallerLt =
      E.PL.primCallPC + 1 + 34 := by
    rw [List.getElem_append_left (by simp [E.hPreLen]),
      List.getElem_append_right (by rw [E.hPreLen])]; simp [E.hPreLen]
  have hPrimGe := E.hPrimCostGe
  have hMain := relocCallUnit2A_exec_foldQB (spec_out := spec_out) (Prim := MPrimGA ℓ Pt)
    (G := SessGA ℓ) (bPrim := mprimAnsBudget ℓ) (ansG := ansSess) (ansOut := ansOut) (clsP := clsP)
    (embFlatR2 hr₂) (embFlatR2_injective hr₂) (embFlatR2_ne_sys hr₂)
    fcBank2 (2 * bankSz w) (bankSz w) unitPC E.PL.entryPC exitPC faultPC p₀
    HE.simMPrim (fun _ _ _ => K_err) (R2S1Inv w r_A phIdx primStepCost cap1 hr₂ c_in)
    Rel_final (fun out c₀' _ => K_cont out c₀') (fun _ => K_none)
    hw1 (by omega) (by unfold Fits; omega) (by unfold Fits; omega) hSitesFit hProgUnit
    (fun ⟨hC, _, _, _, _, _, hT⟩ ⟨_, _, hteq, hH'⟩ => by
      obtain ⟨htLe, hqPLe, _, hwPLe⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH'
      rw [hteq] at htLe; have := Nat.mul_le_mul_left primStepCost hqPLe
      exact ⟨hC.hZ, hC.hBk, by omega⟩)
    (fun ⟨hC, hqG0, hc1, hFr0, hMem0, hQ0, hT0⟩ ht2 hq htc hFrR hFrM =>
      ⟨hC.step htc hFrR hFrM, hqG0, hc1,
       fun rg hH hSO hOw hAP hHC hRI hR2 =>
         (hFrR rg (fun hEq => by subst hEq; exact hH (by simp)) hR2).trans (hFr0 rg hH hSO hOw hAP hHC hRI hR2),
       fun a ha => (hFrM a (by
         rcases ha with h1 | ⟨h1, _⟩ | h1 <;> [left; right; right] <;>
           unfold hubBuf2Addr at * <;> omega)).trans (hMem0 a ha),
       by rw [hq]; exact hQ0, by omega⟩)
    (fun tU qP qG wP cap0' cap1' _ c₀ c_q ptr len outR outLen k _ pq rem K_after
      hFitsC0 _ _ hTimeEq _ _ hDec hQBuf _ hAnsAll hpcQ _ hALQ _ hAPEnd hUnpQ hAOQ hRTQ
      hRegsQ hMemQ ⟨c_pre, ⟨hCore, hqG0, hc1, hFr0, hMem0, hQ0, hT0⟩, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hKAfter => by
      obtain ⟨pq', hEqP, hRawEq⟩ := decode_inl_of_flatR2QBufOK_false E.hLawMPrim hQBuf hDec
      cases hEqP
      have hQLenEq : c₀.data.regs len = (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length := by
        have h1 := unpackWords_length hw0 c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
        rw [hRawEq] at h1; exact h1.symm
      obtain ⟨a₀, ha₀⟩ := E.hShortNEMPrim pq; obtain ⟨_, _, _, _, hH₀⟩ := hAnsAll ⟨a₀, ha₀⟩
      obtain ⟨htLe₀, hqPLe₀, _, hwPLe₀⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH₀
      dsimp only [relocQNextCfg] at htLe₀ hwPLe₀; rw [hTimeEq] at htLe₀
      have hMulP₀ := Nat.mul_le_mul_left primStepCost hqPLe₀; rw [Nat.mul_succ] at hMulP₀
      obtain ⟨hFitQ, hBankQ, hAnsFit⟩ := E.hMPrimFit pq (by rw [← hQLenEq]; omega)
      have hG_q := hCore.mkGInvQ hMemQ hFitsC0 htcQ hmemQ hFrQ
      have hC0Q : c_q.data.regs (capReg 0) = cap0' := (hFrQ _ (flatCap_notMem_qRegs 0)).trans hCore.hC0
      have hC1Q : c_q.data.regs (capReg 1) = cap1' := (hFrQ _ (flatCap_notMem_qRegs 1)).trans hCore.hC1
      have hBkQ : c_q.data.regs fcBank2 = 2 * bankSz w := (hFrQ _ (flatFA_notMem_qRegs _)).trans hCore.hBk
      have hPhQ : c_q.data.regs fcR2SavePh = phIdx := (hFrQ _ (flatFA_notMem_qRegs _)).trans hCore.hPh
      intro hQB0 hQB1; obtain ⟨hCap0Pos, hQBNext⟩ := HE.hSimQB pq K_after cap0' cap1' hQB0 hQB1
      obtain ⟨nextD, eStep, hStepP⟩ := E.PL.exec_hyb_step E.G_geom E.hMode hCallerLt hRetTarget
        E.hCallerFit E.H hPhLt hPhLe3 hG_q hpcQ (hC0Q.symm ▸ hCap0Pos) hPhQ
        (by omega) (by rw [hALQ, hQLenEq]; exact hFitQ) (by rw [hALQ, hQLenEq]; exact hBankQ)
        (by rw [hUnpQ]; exact hDec)
        (fun a hShA => by
          obtain ⟨hF1, hB1⟩ := hAnsFit a hShA; obtain ⟨_, _, hOutIco, _, hHA⟩ := hAnsAll ⟨a, hShA⟩
          obtain ⟨htLeA, _, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
          dsimp only [relocQNextCfg] at htLeA hwPLeA; rw [hTimeEq] at htLeA
          exact ⟨hF1, hB1, by rw [hAOQ]; have := fsp_bank_outEnd_le (bankBase := 2 * bankSz w) hOutIco; omega,
            by rw [hALQ]; omega⟩)
        (by rw [hALQ]; omega)
      rw [eStep]
      refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans _ hEqAns => ?_
      subst hEqAns
      obtain ⟨hpcD, hOLD, hRTD, hZD, hOD, hWD, hMFD, hTcD, hCFD, hC0D, hPhD, hFrD, hMemInD,
        hMemOutD, hQD, htD⟩ := hStepP ans
      obtain ⟨_, _, hOutIco, _, hHA⟩ := hAnsAll ans
      obtain ⟨htLeA, _, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
      dsimp only [relocQNextCfg] at htLeA hwPLeA; rw [hTimeEq] at htLeA
      have hOutEndB : c_q.data.regs regAOut + (packBits w (BitCodec.encode
          (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length ≤ 3 * bankSz w := by
        rw [hAOQ]; have := fsp_bank_outEnd_le (bankBase := 2 * bankSz w) hOutIco; omega
      have hOutGeB : 2 * bankSz w ≤ c_q.data.regs regAOut := by rw [hAOQ]; exact fsp_bank_outGe w _ _
      refine hKAfter ans (nextD ans) (hpcD.trans hDispAt) hOLD (hRTD.trans hRTQ)
        (fun i => (hFrD (embFlatR2 hr₂ i) (isHubSavedReg_fA hrChain 0 _) (embFlatR2_ne_ctrl i)
          (embFlatR2_ne_ctrl i) (embFlatR2_ne_hubCaller hr₂ i) (embFlatR2_ne_s i)).trans (hRegsQ i))
        (fun u hu => fsp_bank_writeWords_mem (bankBase := 2 * bankSz w) hAOQ hOutIco hMemInD
          (fun u' _ hOut => hMemOutD (2 * bankSz w + u') (Or.inl (by unfold hubBuf1Addr; omega)) hOut)
          hMemQ u hu)
        (by rw [hALQ] at htD; omega)
        (fun c_after _ hmemA hqA htcA htA _ hFrA =>
          ⟨FlatR2CoreInv.ofDisp hmemA htcA hFrA hZD hOD hWD hMFD hTcD hCFD (hC0D.trans (by rw [hC0Q]))
            ((hFrD _ (isHubSavedReg_otherCap hrChain (by decide)) (flatCap_ne_ctrl 1 0)
              (flatCap_ne_ctrl 1 1) (flatCap_ne_hubCaller 1) (flatCap_ne_sys 1 16)).trans hC1Q)
            ((hFrD _ (isHubSavedReg_flatCtrl 0 6 (by decide)) flatCtrl_ne flatCtrl_ne
              (flatCtrl_ne_hubCaller 6) flatCtrl_ne_s).trans hBkQ) hPhD,
           hqG0, hc1,
           fun rg hH hSO hOw hAP hHC hRI hR2 => by
             have hT1 : rg ≠ regTmp1 := fun hEq => by subst hEq; exact hH (by simp)
             rw [hFrA rg hT1 (hR2 outLen), hFrD rg hH hSO hOw hHC hT1]
             have hNot5 : rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := by
               simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
               exact ⟨hAP, fun h => hH (by subst h; simp), fun h => hH (by subst h; simp), hRI, hT1⟩
             exact (hFrQ rg hNot5).trans (hFr0 rg hH hSO hOw hAP hHC hRI hR2),
           fun a ha => by
             rw [hmemA, hMemOutD a
               (by rcases ha with h1 | ⟨_, h2⟩ | h3 <;> [left; left; right] <;> unfold hubBuf1Addr at * <;> omega)
               (by rcases ha with h1 | ⟨h1, _⟩ | h3 <;> [left; right; right] <;> unfold hubBuf2Addr at * <;> omega),
               hmemQ]; exact hMem0 a ha,
           by rw [hqA, hQD, hqQ, hQ0]; omega,
           by rw [hALQ] at htD; have : primStepCost * (qP + 1) = primStepCost * qP + primStepCost := Nat.mul_succ _ _
              omega⟩)
        (hQBNext ans).1 (hQBNext ans).2)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDec hQBuf _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      obtain ⟨_, hEq, _⟩ := decode_inl_of_flatR2QBufOK_false E.hLawMPrim hQBuf hDec; cases hEq)
    (fun tU qP qG wP cap0' cap1' _ outBits c₀' c_ex hPostH hpcE hALE hAPGe hAPEnd hUnpE hRegsE
      hMemE ⟨c_pre, ⟨hCore, hqG0, hc1, hFr0, hMem0, hQ0, hT0⟩, htE, hqE, htcE, hmemE, hFrE⟩ => by
      subst hqG0 hc1
      obtain ⟨_, htLe, hqPLe, hwPLe⟩ := hPostBounds outBits ⟨c₀'.data, c₀'.touched⟩
        (tU + 1 + wordsFor w outBits.length) qP 0 wP hPostH.1
      have hMulP : primStepCost * qP + primStepCost * (qPRem - qP) = primStepCost * qPRem := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLe]
      exact hExit outBits c₀' (tU + 1 + wordsFor w outBits.length) qP wP cap0' c_ex
        hPostH.1 hPostH.2 htLe hqPLe hwPLe (hCore.mkGInvHalt hMemE hPostH.2.2 htcE hmemE hFrE) hpcE
        ((hFrE _ (flatCap_ne_sys 0 10) (flatCap_ne_sys 0 11)).trans hCore.hC0)
        ((hFrE _ (flatCap_ne_sys 1 10) (flatCap_ne_sys 1 11)).trans hCore.hC1)
        hALE hAPGe (by omega) hUnpE hRegsE hMemE
        (fun rg hH hSO hOw hAP hHC hRI hR2 =>
          (hFrE rg hAP (fun hEq => hH (by subst hEq; simp))).trans (hFr0 rg hH hSO hOw hAP hHC hRI hR2))
        (fun a ha => by rw [hmemE]; exact hMem0 a ha) (by rw [hqE, hQ0]) (by omega))
    T₀ 0 0 0 cap0 cap1 () c₀ c_in hFits0 (ramRunHaltsFlat_with_dataFits hFits0 hHalts) hCanon
    (by rw [hpcIn, hC0pc, callOff2_zero, Nat.add_zero]) hR2In hMem2In
    ⟨FlatR2CoreInv.ofGlobal hGIn hC0In hC1In hBk2In hPhIn, rfl, rfl,
      fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl, by simp, by simp [hC0t]⟩
  convert hMain using 2; funext res st'; cases res <;> rfl
/-- Shared Stage-1 `R.chDoneP` + `flatExtractCtx_and_jump_exec` engine for `done` exits. -/
theorem FlatR2Stage1Env.execChDoneExtract {In_top : Type} [BitCodec In_top]
    {inBitLen depth nextPC : ℕ} {saveTopSlot28 : Bool} (E : S1E)
    (hd : depth ≤ 8) (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (uCDPC extractCtxPC : ℕ)
    (hDisp2 : ∃ h2 : 2 < dispPCs.length, dispPCs[2]'h2 = relocCallDispPC2 uCDPC R.chDoneP)
    (hCDSitesFit : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ w)
    (hCDDispLe : advDispFuel (advQuerySitesAux 0 R.chDoneP).length ≤ dispR)
    (hProgCD : ProgAt p uCDPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uCDPC E.PL.entryPC extractCtxPC faultPC R.chDoneP))
    (hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC))
    (hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC))
    {γ β : Type} (Rel_final : Option (List Bool × FlatCfg r_A) → β → Prop)
    (dfltCtx : PrefixCtx) (mkDone : PrefixCtx → RAMSnapshot R.r → γ)
    (K_err : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_next : γ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : In_top) {tRem qPRem wPRem tPostReserve : ℕ}
    {postCD : List Bool → RAMSnapshot R.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostCD : ∀ out sn tU qP qG wP, postCD out sn tU qP qG wP →
      qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
      (∃ ctx remC, BitCodec.decode (α := PrefixCtx) out = some (ctx, remC)))
    (hwPRemLe : wPRem ≤ wPCap) (snap : RAMSnapshot R.r) (b : Bool) (c₀ : RAMCfg R.r)
    (hLoad : ramLoad w snap [b] = some c₀) (hFitsSnap : RAMDataFits w snap.data)
    (hHCD : ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.chDoneP R.tCD R.tCD (bankSz w)
      bSumR2 (fun s => ∀ x ∈ s, x < bankSz w) postCD R.tCD 0 0 0 c₀)
    (hCanonCD : ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false) R.chDoneP R.tCD bSumR2 R.tCD c₀)
    (cap0 cap1 : ℕ) (c : FlatCfg r_A)
    (hG : GlobalStateInv w c) (hpc : c.pc = uCDPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBk2 : c.data.regs fcBank2 = 2 * bankSz w) (hPh2 : c.data.regs fcR2SavePh = 2)
    (hR2 : ∀ i : Fin R.r, c.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMem2 : ∀ u < bankSz w, c.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hT28 : saveTopSlot28 = true →
      unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hTime : c.time + (2 * tRem + primStepCost * qPRem + 12 * wPRem) +
      (tPostReserve + 16160) ≤ maxTime)
    (hContDone : ∀ (ctx : PrefixCtx) (outBits : List Bool) (c₀' : RAMCfg R.r)
      (tU qP wP cap0' : ℕ) (c_nxt : FlatCfg r_A),
      postCD outBits ⟨c₀'.data, c₀'.touched⟩ tU qP 0 wP →
      RAMDataFits w c₀'.data → tU ≤ tRem → qP ≤ qPRem → wP ≤ wPRem →
      GlobalStateInv w c_nxt → c_nxt.pc = nextPC →
      c_nxt.data.regs (capReg 0) = cap0' → c_nxt.data.regs (capReg 1) = cap1 →
      unpackWords w c_nxt.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode ctx).length =
        BitCodec.encode ctx →
      (∀ i : Fin R.r, c_nxt.data.regs (embFlatR2 hr₂ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_nxt.data.mem (2 * bankSz w + u) = c₀'.data.mem u) →
      (∀ ci (hci : ci < 32), ci ≠ 0 → ci ≠ 1 →
        c_nxt.data.regs (flatCtrl ci hci) = c.data.regs (flatCtrl ci hci)) →
      (∀ a, 4 * bankSz w ≤ a → a < (4 + depth) * bankSz w → c_nxt.data.mem a = c.data.mem a) →
      (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth →
        c_nxt.data.regs (fR i) = c.data.regs (fR i)) →
      (saveTopSlot28 = true →
        unpackWords w c_nxt.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_nxt.queries = c.queries + qP →
      c_nxt.time + (2 * (tRem - tU) + primStepCost * (qPRem - qP) + 12 * (wPRem - wP)) +
        tPostReserve ≤ maxTime →
      cQB Rel_final cap0' cap1 (execOut c_nxt) (K_next (mkDone ctx ⟨c₀'.data, c₀'.touched⟩))) :
    cQB Rel_final cap0 cap1 (execOut c)
      (foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_next o)
        (simR2 (do
          let (chBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R.chDoneP R.tCD snap [b]
          pure (mkDone (decodeOrDefault dfltCtx chBits) snap'))) ()) := by
  obtain ⟨h2Lt, hDisp2Eq⟩ := hDisp2
  rw [flatEvalRAMPhase_eq_runWithin hLoad, bind_assoc, simulateQ_bind, foldSub_bind]
  rw [foldSub_congr_halt (K₂ := fun res _ => match res with
    | some (out, c') => K_next (mkDone (decodeOrDefault dfltCtx out) ⟨c'.data, c'.touched⟩)
    | none => K_next (mkDone (decodeOrDefault dfltCtx []) (RAMSnapshot.empty R.r)))
    fun res _ => by cases res <;> simp [simulateQ_pure, foldSub_pure]]
  refine E.exec 2 h2Lt (by decide) uCDPC extractCtxPC R.chDoneP hDisp2Eq hCDSitesFit hCDDispLe
    hProgCD (tReserve := tPostReserve + 16140) Rel_final K_err
    (fun out c' => K_next (mkDone (decodeOrDefault dfltCtx out) ⟨c'.data, c'.touched⟩))
    (K_next (mkDone (decodeOrDefault dfltCtx []) (RAMSnapshot.empty R.r)))
    (fun out sn tU qP qG wP h =>
      let ⟨h1, h2, h3, h4, _⟩ := hPostCD out sn tU qP qG wP h; ⟨h1, h2, h3, h4⟩)
    hwPRemLe snap [b] c₀ hLoad hFitsSnap hHCD hCanonCD cap0 cap1 c hG hpc hC0 hC1 hBk2 hPh2
    hR2 hMem2 (by clear * - hTime; omega) ?_
  intro outBits c₀' tU qP wP cap0' c_ex hPostH hFitsC0' htU hqP hwP hGEx hpcEx hC0Ex hC1Ex
    _ _ hAPEndEx hUnpEx hR2Ex hMem2Ex hFrEx hMemOutEx hQEx hTimeEx
  obtain ⟨_, _, _, _, ctx, remC, hDecCtx⟩ := hPostCD _ _ _ _ _ _ hPostH
  have hSrcLt : c_ex.data.regs regAPtr + wordsFor w 768 ≤ 4 * bankSz w := by
    have := wordsFor_mono w (encode_prefixCtx_eq_take_768 hDecCtx).1; omega
  have hT28Ex := flatCli_t28_congr hT28 fun j _ =>
    hMemOutEx _ (Or.inr (Or.inr (by have := E.G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))
  have hTimeEx' : ∀ x : ℕ, x ≤ c_ex.time + 16153 →
      x + (2 * (tRem - tU) + primStepCost * (qPRem - qP) + 12 * (wPRem - wP)) + tPostReserve ≤ maxTime := by
    intro x hx; have := hTimeEx
    generalize (2 * (tRem - tU) + primStepCost * (qPRem - qP) + 12 * (wPRem - wP)) = remA at this ⊢
    clear * - hx this; omega
  obtain ⟨c_nxt, eExt, hGNxt, hpcNxt, hCtxNxt, hMemExtOut, hT28Nxt, hqNxt, htNxt, hFrExt⟩ :=
    flatExtractCtx_and_jump_exec (spec_out := spec_out) (maxTime := maxTime) E.G_geom hSlot768
      hInSlot hProgExt hpJmpNext x ctx remC outBits.length c_ex hGEx hpcEx hSrcLt
      (by rw [hUnpEx]; exact hDecCtx) hT28Ex (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (hTimeEx' _ le_rfl)))
  rw [eExt, show decodeOrDefault dfltCtx outBits = ctx by unfold decodeOrDefault; rw [hDecCtx]]
  exact hContDone ctx outBits c₀' tU qP wP cap0' c_nxt hPostH hFitsC0' htU hqP hwP hGNxt hpcNxt
    ((hFrExt (capReg 0) (by simp [capReg_ne_sys])).trans hC0Ex)
    ((hFrExt (capReg 1) (by simp [capReg_ne_sys])).trans hC1Ex) hCtxNxt
    (fun i => (hFrExt (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys])).trans (hR2Ex i))
    (fun u hu => (hMemExtOut _ (by omega)).trans (hMem2Ex u hu))
    (fun ci hci hne0 hne1 =>
      (hFrExt (flatCtrl ci hci) (by simp [flatCtrl_ne_sys])).trans
        (fsp_r2s1_fr_ctrl hFrEx ci hci (by simp [hne0, hne1])))
    (fun a h1 h2 =>
      have h12 : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
      (hMemExtOut a (by omega)).trans
        (hMemOutEx a (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))))
    (fun i h1 _ =>
      (hFrExt (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans (fsp_r2s1_fr_fR hFrEx i h1))
    hT28Nxt (by rw [hqNxt, hQEx]) (hTimeEx' c_nxt.time htNxt)
end R2Stage1Exec
end ModelStage1Exec
end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
