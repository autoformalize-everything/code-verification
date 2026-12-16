/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import public sig
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs

/-! # Flat Bank-`0..3` CLI 2-Stage Session Prologue & Tight `8`-Hop Session Chain Facade -/
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
open OracleComp OracleSpec
open CryptoVerification.E2E.RAM (PrefixCtx SessG sessionWireMin)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget
  sessionGameAnsBound sessionIOBound sessionTimeH simMPrimAdv)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMData
  RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep RAMTransducerMid RAMWidthOK RAMWordWindow
  ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum
  decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase packBits ramCanonQueriesWhere
  ramInstrBits ramLinkFactor ramLoad ramProgramBits ramRunHaltsAt ramRunWithin ramStepWithin
  restrictAnsAt specAnsAt stepFuel unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CoupPure ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_sys exec_branch_eq_false exec_branch_eq_true exec_const
  exec_jump fA fR fR_ne_fA linkRegs packBits_length queryDispatchLen ramDataFits_empty
  ramDataFits_ramLoad regALen regAOut regAPtr regBank regCur regOne regOutLen regOutPtr
  regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne sysReg_ne_fA
  sysReg_ne_fR unpackWords_congr unpackWords_length wordsFor_le_self wordsFor_mono wordsFor_succ
  wordsFor_zero writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispBasePC advDispFuel
  advQuerySitesAux compileAdvUnit unpackWords_writeWords_packBits zeroWordsCode zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length idxTableCode idxTableCode_length regHubCaller
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff simPrimAdv)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_fA
  isHubSavedReg_fR isHubSavedReg_otherCap writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow bankSz
  ctxSlotAddr foldSub hrChain hubBuf1Addr hubBuf2Addr immCapC rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv CoupPureQB foldSub_bind foldSub_pure)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel TopPrologue capInrChal
  isQueryBoundP_mono_pred shortAnsNonemptyAt_sum topSlot28)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybAmbEnv_adv hybCoinTopEnv
  hybImpl hybLiftMP_adv hybLiftMP_coin hybS0CapBudget liftMPrimToHybS0 liftMPrimToHybS0_zero_inr
  shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  embFlatR1 embFlatR1_injective embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl
  embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv
  fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P
  fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet
  fcR2SavePh flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys
  flatExtractCtx768Code flatExtractCtx768Code_length flatHybCallCode flatHybCallCode_length
  flatHybMPrimEnv_adv flatHybMPrimEnv_coin flatLoadBoolPairCode flatLoadBoolPairCode_length
  flatLoadEmptyCode flatLoadEmptyCode_length flatLoadFlipCode flatLoadFlipCode_length
  flatProlPreCode flatProlPreCode_exec flatProlPreCode_length flatRShift flatSlot
  flatSlot_end_le_four_bank flatSlot_ge_three_bank isHubSavedReg_flatCtrl ramRunHaltsFlat
  ramRunHaltsFlat_counters_le ramRunHaltsFlat_mono regHubCaller_val reg_ne_of_val
  relocCallDisp2A_exec relocCallUnit2A relocCallUnit2ALen relocCallUnit2A_exec_cps
  relocCallUnit2A_length relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_exec_fuelZero_bank flatAdvHaltCode_exec_halt_bank flatAdvHaltCode_length
  flatAdvQBridgeCode flatAdvQBridgeCode_exec_pos_bank flatAdvQBridgeCode_exec_zero
  flatAdvQBridgeCode_length flatAdvQRetCode flatAdvQRetCode_length flatPreExitCode
  flatPreExitCode_exec flatPreExitCode_length flatR1GameQCode flatR1GameQCode_exec_fuelZero
  flatR1GameQCode_exec_pos_at flatR1GameQCode_length flatR1GameRetCode flatR1GameRetCode_exec_at
  flatR1GameRetCode_length flatR2SessBridgeCode_length flatR2SessRetCode_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (Adv4Regs AdvHaltRegs
  AdvRetRegs FlatCfg FlatExitH0 FlatR1BAt FlatR2B FlatR2PrimLayout FlatR2Stage1Env FlatStepGame0
  GameRetRegs ParentPres0 PreExitRegs QRegs R1GameQRegs RAMKindBudgetAt
  advQuerySitesAux_findIdx_eq advUnitLenF compileAdvUnit_length_eq_advUnitLenF
  embFlatR1_ne_hubCaller embFlatR2_ne_ctrl embFlatR2_ne_hubCaller embFlatR2_ne_s exec_constPairs
  fcSessCap flatAbortStage1_exec flatBankSz_mkGInv flatCap_ne_ctrl flatCap_ne_hubCaller
  flatCap_ne_r1 flatCap_ne_sys flatCap_notMem_gameRet flatCap_notMem_qRegs flatCli_t28_congr
  flatCtrl_ne_hubCaller flatCtrl_ne_s flatCtrl_notMem_advHalt flatCtrl_notMem_advRet
  flatExtractCtx_and_jump_exec flatFA_ne_of_val flatFA_ne_r2Work flatFA_notMem_adv4
  flatFA_notMem_advHalt flatFA_notMem_gameRet flatFA_notMem_preExit flatFA_notMem_qRegs
  flatFA_notMem_r1GameQ flatFR_ne_ctrl flatLiftStage1ToOut_eq_foldSub flatLoadEmptyCode_exec_gsi
  flatModelDispR_ge_cd flatModelDispR_ge_fin flatModelDispR_ge_init flatModelDispR_ge_post
  flatModelDispR_ge_pre flatModelDispR_ge_res flatR1BAt_of_fr flatR1GameQ_mem_out_hi3
  flatR2B_of_fr flatSys_notMem_qRegs foldSub_congr_halt foldSub_step_prim foldSub_step_rand
  foldl_update_eq_of_not_mem fsp_advRet_r1At fsp_advRet_r2 fsp_mkGInv_ctrl1
  fsp_parentPres_advHalt fsp_parentPres_advRet fsp_parentPres_bridge_lt4 fsp_parentPres_ctrl1
  fsp_parentPres_fAAdv fsp_parentPres_gameRet fsp_parentPres_mprim fsp_parentPres_r1GameQ
  fsp_parentPres_refl fsp_parentPres_tmp1 fsp_r2s1_fr_ctrl fsp_r2s1_fr_fAAdv fsp_r2s1_fr_fR
  fsp_r2s1_fr_r1 fsp_resume_loadFlip mul_sub_succ_split progAt_append_eq progAt_fl_cons
  ramLoad_empty_ok ramRunHaltsFlat_with_dataFits zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (FlatR2Stage2Env
  flatR2Finish_exec_gen flatR2Phase2_exec_gen foldSub_capInrChal_eq foldSub_liftMPrimToHybS0_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  FlatCliMid FlatCliPauseCost FlatCliPausedFinValidAt FlatCliPausedHandleValidAt
  FlatCliPausedInitValidAt FlatCliPausedR1OKAt FlatCliSpecAt RemDecN flatCliAdvLim
  flatCliAdvLim_le_r1Base flatCliAdvLim_le_two flatCliAdvQCost flatCliDfltCtx flatCliDispR1
  flatCliDispR2 flatCliOptCost flatCliOptCost_le flatCliOptCost_spec flatCliPausedR1Base
  flatCliPausedR1Base_pres flatCliPrimStepCost1 flatCliPrimStepCost2 flatCliR1Base
  flatCliR1End_le_four flatCliR1G1StepCost flatCliR1Sz flatCliR1Sz_ge2 flatCliR1_disj_r2
  flatCliR1_disj_slots flatCliRemTime flatCliResumeOverhead flatCliSessStepCost
  flatCliStage1Fixed flatCliTotalTime flatR1QBufOK mprim_inl_len_eq mprim_sigma_inl_eq
  r1_sigma_inr_eq remDecN_pos remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK
  flatCliDispR1_ge_fin flatCliDispR1_ge_handle flatCliDispR1_ge_init flatCliHybDispatchBlock
  flatCliHybDispatchBlock_length flatCliProlCodeAt flatCliProlCodeAt_instrBits_le
  flatCliProlCodeAt_length flatCliProlCodeAt_progAllowed flatCliProlLen flatCliProlRetTargets
  flatCliProlRetTargets_bounds flatCliR1AdvBlock flatCliR1AdvBlock_length flatCliR1AdvLen
  flatCliStage1AdvLoop flatCliStage1Comp flatCliStage1FinRun flatCliStage1R1Run
  flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (cli2QNextCfg
  flatCliProlSubGlue flatCliSkelAt flatCliStage12_mprimQB flatCliStage1Raw_zero_inr
  flatCliStage2AdvLoop flatCliStage2Comp flatCliStage2CompAt flatCliStage2CompAt_short
  flatCliStage2FinRun flatCliStage2R1Run flatCliStage2R2Fin flatCliStage2RawAt flatCliStage2Res
  flatCliSubCodeAt flatCliSubCodeAt_instrBits_le flatCliSubCodeAt_length
  flatCliSubCodeAt_progAllowed flatCliSubLen flatCliSubQRetOff flatCliSubRetTargets
  flatCliSubRetTargets_bounds flatCli_combined_bits_le flatCli_honest_stage1_both
  flatCli_honest_stage2_comp_eq_pred)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (AdvQueryNextCfg
  fAAdv_ne_sysReg flatAdvLoop_exec_gen flatAdvQRet_disp_exec flatEvalRAMPhase_eq_runWithin
  flatOutR_end_le_of_ico flatOutR_lt_of_ico_cons flatR1GameQ_mem_props flatR1MPrim_step
  flatRamLoad_props fsp_isSavedAbove0_ne_fA_or_sys fsp_isSavedMemAbove0_not_lt4 fsp_mkGInv_frame
  fsp_notMem5_cap fsp_notMem5_fA globalStateInv_of_data_eq progAt_advDisp_of_compileAdvUnit
  ramStepWithin_det_spec_change_fl ramStepWithin_halt_spec_change_fl
  ramStepWithin_rand_spec_change_fl regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (fR_val)
/-! ## §0. Shared Code-Block Slicers & Stage-1/Stage-2 Helpers -/
section SharedBlockSlicers
/-- Bundled 8 `ProgAt` slices of `flatCliR1AdvBlock`, shared by Stage 1 and Stage 2. -/
structure FlatCliR1AdvProgs {r_A : ℕ} (w slotWords : ℕ) (r1InHi3 : Bool)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A))) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (uR1InitPC loadAdvPC advQBridgePC advQRetPC r1HaltPC r1QPC faultPC : ℕ) : Prop where
  hInit : ProgAt p uR1InitPC
    (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (flatCliR1Base w slotWords r1InHi3)
      (flatCliR1Sz w slotWords r1InHi3) uR1InitPC r1QPC loadAdvPC faultPC R₁.initP)
  hLoadAdv : ProgAt p loadAdvPC (flatLoadEmptyCode 0)
  hAdv : ProgAt p (loadAdvPC + 2)
    (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      (loadAdvPC + 2) advQBridgePC (advQRetPC + 52) faultPC p_A)
  hQB : ProgAt p advQBridgePC
    (flatAdvQBridgeCode w slotWords (flatCliR1Base w slotWords r1InHi3) 1 advQBridgePC
      (advQRetPC + 52 + 6) fcFuel1A fcR1SavePh)
  hHandle : ProgAt p (advQBridgePC + 56)
    (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (flatCliR1Base w slotWords r1InHi3)
      (flatCliR1Sz w slotWords r1InHi3) (advQBridgePC + 56) r1QPC advQRetPC faultPC R₁.handleP)
  hQR : ProgAt p advQRetPC
    (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC (loadAdvPC + 2) p_A))
  hAdvHalt : ProgAt p (advQRetPC + 52)
    (flatAdvHaltCode (flatCliR1Base w slotWords r1InHi3) 2 (advQRetPC + 52) fcBit1 fcR1SavePh)
  hFin : ProgAt p (advQRetPC + 64)
    (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (flatCliR1Base w slotWords r1InHi3)
      (flatCliR1Sz w slotWords r1InHi3) (advQRetPC + 64) r1QPC r1HaltPC faultPC R₁.finishP)
theorem flatCliR1AdvBlock_progs {r_A w slotWords uR1InitPC r1QPC faultPC : ℕ} {r1InHi3 : Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    (hProg : ProgAt p uR1InitPC
      (flatCliR1AdvBlock w slotWords r1InHi3 p_A R₁ hr₁ uR1InitPC r1QPC faultPC)) :
    let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
    let advQBridgePC := loadAdvPC + 2 + advUnitLenF p_A
    let advQRetPC := advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP
    FlatCliR1AdvProgs w slotWords r1InHi3 p p_A R₁ hr₁ uR1InitPC loadAdvPC advQBridgePC advQRetPC
      (uR1InitPC + flatCliR1AdvLen p_A R₁) r1QPC faultPC := by
  unfold flatCliR1AdvBlock at hProg
  let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
  let advQBridgePC := loadAdvPC + 2 + advUnitLenF p_A
  let advQRetPC := advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP
  obtain ⟨h1, r1⟩ := progAt_fl_cons loadAdvPC hProg (by rw [relocCallUnit2A_length])
  obtain ⟨h2, r2⟩ := progAt_fl_cons (loadAdvPC + 2) r1 (by rw [flatLoadEmptyCode_length])
  obtain ⟨h3, r3⟩ := progAt_fl_cons advQBridgePC r2 (by rw [compileAdvUnit_length_eq_advUnitLenF])
  obtain ⟨h4, r4⟩ := progAt_fl_cons (advQBridgePC + 56) r3 (by rw [flatAdvQBridgeCode_length])
  obtain ⟨h5, r5⟩ := progAt_fl_cons advQRetPC r4 (by rw [relocCallUnit2A_length])
  obtain ⟨h6, r6⟩ := progAt_fl_cons (advQRetPC + 52) r5 (by rw [flatAdvQRetCode_length])
  obtain ⟨h7, r7⟩ := progAt_fl_cons (advQRetPC + 64) r6 (by rw [flatAdvHaltCode_length])
  obtain ⟨h8, _⟩ := progAt_fl_cons (advQRetPC + 64 + relocCallUnit2ALen R₁.finishP) r7
    (by rw [relocCallUnit2A_length])
  exact ⟨h1, h2, h3, h4, h5, h6, h7, (by unfold flatCliR1AdvLen; omega :
    advQRetPC + 64 + relocCallUnit2ALen R₁.finishP = uR1InitPC + flatCliR1AdvLen p_A R₁) ▸ h8⟩
theorem flatCliHybDispatchBlock_progs {r_A w callerBase afterDPC r2D0 r2D1 r2D2 r1D0 r1D1 r1D2
    hybEntryPC faultPC : ℕ} {isCoin : Bool} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hProg : ProgAt p hybEntryPC (flatCliHybDispatchBlock isCoin w callerBase afterDPC
      r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC)) :
    let r2Tail := [.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] ++
      flatHybCallCode isCoin w afterDPC (hybEntryPC + 4) (hybEntryPC + 72) ++
      [.branch (.eq fcHybOwner regZero) (hybEntryPC + 80)] ++
      idxTableCode fcR2SavePh regTmp1 0 [r2D0, r2D1, r2D2] faultPC
    ProgAt p hybEntryPC [.const fcHybOwner 0, .jump (hybEntryPC + 3)] ∧
    ProgAt p (hybEntryPC + 2) r2Tail ∧
    ProgAt p (hybEntryPC + 2)
      (r2Tail ++ idxTableCode fcR1SavePh regTmp1 0 [r1D0, r1D1, r1D2] faultPC) := by
  unfold flatCliHybDispatchBlock at hProg
  obtain ⟨hHdr, r1⟩ := progAt_fl_cons (hybEntryPC + 4) hProg (by simp)
  obtain ⟨hHyb, r2⟩ := progAt_fl_cons (hybEntryPC + 72) r1 (by rw [flatHybCallCode_length])
  obtain ⟨hBr, r3⟩ := progAt_fl_cons (hybEntryPC + 73) r2 rfl
  obtain ⟨hR2, r4⟩ := progAt_fl_cons (hybEntryPC + 80) r3 (by rw [idxTableCode_length]; simp)
  obtain ⟨hR1, _⟩ := progAt_fl_cons (hybEntryPC + 87) r4 (by rw [idxTableCode_length]; simp)
  obtain ⟨hR1P, hR2H⟩ := ProgAt.split_append
    (s₁ := [.const fcHybOwner 0, .jump (hybEntryPC + 3)])
    (s₂ := [.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase]) hHdr
  have hR2T := progAt_append_eq (progAt_append_eq (progAt_append_eq hR2H hHyb (by simp)) hBr
      (by simp [flatHybCallCode_length])) hR2 (by simp [flatHybCallCode_length])
  exact ⟨hR1P, hR2T,
    progAt_append_eq hR2T hR1 (by simp [flatHybCallCode_length, idxTableCode_length])⟩
/-- Bundled `R₁` phase code/dispatch slice (`phIdx ∈ {0, 1, 2}` for `initP`/`handleP`/`finishP`). -/
structure FlatCliR1Ph {r_A : ℕ} (w slotWords : ℕ) (r1InHi3 : Bool)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A))) (R₁ : OracleRAMTransducer)
    (hr₁ : R₁.r ≤ 256) (r1QPC faultPC r1D0 r1D1 r1D2 : ℕ)
    (phIdx : Fin 3) (unitR1PC exitR1PC : ℕ) (p₁ : RAMProgram R₁.r) : Prop where
  hR1DispAt : ([r1D0, r1D1, r1D2][phIdx.val]'(by simp [phIdx.isLt])) =
    relocCallDispPC2 unitR1PC p₁
  hR1SitesFit : (advQuerySitesAux 0 p₁).length < 2 ^ w
  hR1DispLe : advDispFuel (advQuerySitesAux 0 p₁).length ≤ flatCliDispR1 R₁
  hProgR1 : ProgAt p unitR1PC
    (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (flatCliR1Base w slotWords r1InHi3)
      (flatCliR1Sz w slotWords r1InHi3) unitR1PC r1QPC exitR1PC faultPC p₁)
section R1AdvPhases
variable {r_A w slotWords uR1InitPC loadAdvPC advQBridgePC advQRetPC r1HaltPC r1QPC faultPC : ℕ}
  {r1InHi3 : Bool} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
local notation "R1AdvP" =>
  FlatCliR1AdvProgs w slotWords r1InHi3 p p_A R₁ hr₁ uR1InitPC loadAdvPC advQBridgePC
    advQRetPC r1HaltPC r1QPC faultPC
local notation "R1Ph" =>
  FlatCliR1Ph w slotWords r1InHi3 p R₁ hr₁ r1QPC faultPC
    (relocCallDispPC2 uR1InitPC R₁.initP) (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
    (relocCallDispPC2 (advQRetPC + 64) R₁.finishP)
theorem FlatCliR1AdvProgs.ph0 (h : R1AdvP) (hFit : (advQuerySitesAux 0 R₁.initP).length < 2 ^ w) :
    R1Ph ⟨0, by decide⟩ uR1InitPC loadAdvPC R₁.initP :=
  ⟨rfl, hFit, flatCliDispR1_ge_init R₁, h.hInit⟩
theorem FlatCliR1AdvProgs.ph1 (h : R1AdvP) (hFit : (advQuerySitesAux 0 R₁.handleP).length < 2 ^ w) :
    R1Ph ⟨1, by decide⟩ (advQBridgePC + 56) advQRetPC R₁.handleP :=
  ⟨rfl, hFit, flatCliDispR1_ge_handle R₁, h.hHandle⟩
theorem FlatCliR1AdvProgs.ph2 (h : R1AdvP) (hFit : (advQuerySitesAux 0 R₁.finishP).length < 2 ^ w) :
    R1Ph ⟨2, by decide⟩ (advQRetPC + 64) r1HaltPC R₁.finishP :=
  ⟨rfl, hFit, flatCliDispR1_ge_fin R₁, h.hFin⟩
end R1AdvPhases
/-- Shared `regAPtr < 15 * bankSz w` bound on a decoded `Bool` halt output in `R₁`'s bank. -/
theorem flatCli_r1Halt_aptrLt {w slotWords aPtr : ℕ} {r1InHi3 : Bool} {outBits : List Bool}
    (G_geom : BankGeom w slotWords)
    (hDecB : ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
    (hAPEnd : aPtr + wordsFor w outBits.length ≤
      flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3) :
    aPtr < 15 * bankSz w := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  rcases hDecB with ⟨_, _, hD⟩
  cases outBits with
  | nil => cases hD
  | cons _ tl =>
      have : 1 ≤ wordsFor w (tl.length + 1) := by rw [wordsFor_succ hw0]; exact Nat.succ_pos _
      simp only [List.length_cons] at hAPEnd; omega
/-- Shared `R₁` memory preservation across `flatR1GameQCode` + an `R₂` phase outside Bank `2`. -/
theorem flatCliR1_mem_after_gameQ {w slotWords n_1 nAns_1 u : ℕ} {r1InHi3 : Bool}
    {m_q m_rq m_out mem₁ : ℕ → ℕ} {qBits : List Bool}
    (G_geom : BankGeom w slotWords) (hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords)
    (hBankG1 : 1 + wordsFor w n_1 ≤ bankSz w) (hQLen : qBits.length ≤ n_1)
    (hMemRq : m_rq = writeWords (writeWords (writeWords m_q (flatSlot w slotWords 2)
        (packBits w (true :: qBits))) (flatSlot w slotWords 4) (packBits w qBits))
      (2 * bankSz w) (qBits.length :: packBits w qBits))
    (hMemOut : ∀ a, a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 1) ∨
      (flatSlot w slotWords 2 ≤ a ∧ a < 4 * bankSz w) → m_out a = m_rq a)
    (hMemQ : ∀ u < flatCliR1Sz w slotWords r1InHi3,
      m_q (flatCliR1Base w slotWords r1InHi3 + u) = mem₁ u)
    (hu : u < flatCliR1Sz w slotWords r1InHi3) :
    m_out (flatCliR1Base w slotWords r1InHi3 + u) = mem₁ u := by
  have hEnd := flatCliR1End_le_four G_geom r1InHi3
  have hDR2 := flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3
  have hDSl := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
  have hS2 : flatSlot w slotWords 2 = 3 * bankSz w + 2 * slotWords := by unfold flatSlot; omega
  have hS4 : flatSlot w slotWords 4 + slotWords = 3 * bankSz w + 5 * slotWords := by unfold flatSlot; omega
  rw [hMemOut _ (by
        cases hHi : r1InHi3 with
        | false => simp only [hHi, flatCliR1Base, flatCliR1Sz] at hu hEnd ⊢; exact Or.inl (by omega)
        | true => simp only [hHi, flatCliR1Base, flatCliR1Sz] at hu hEnd ⊢; exact Or.inr (Or.inr ⟨by omega, by omega⟩)),
    hMemRq, flatR1GameQ_mem_out_hi3 G_geom hSlotG1 hBankG1 qBits hQLen m_q _
      (hDR2.elim (fun h => Or.inl (by omega))
        (fun h => Or.inr (Or.inr (by rcases hDSl with h' | h' <;> omega))))]
  exact hMemQ u hu
/-- Shared Slot-`0` `unpackWords` transfer across frames preserving `[flatSlot 0, +slotWords)`. -/
theorem flatCli_slot0_congr {w slotWords n_A nAns_A len : ℕ} {m₁ m₂ : ℕ → ℕ} {bs : List Bool}
    (hLen : len ≤ n_A) (hSlotQA : wordsFor w (n_A + nAns_A + 1) ≤ slotWords)
    (hS0 : ∀ j < slotWords, m₁ (flatSlot w slotWords 0 + j) = m₂ (flatSlot w slotWords 0 + j))
    (hUnp : unpackWords w m₂ (flatSlot w slotWords 0) len = bs) :
    unpackWords w m₁ (flatSlot w slotWords 0) len = bs :=
  (unpackWords_congr w (flatSlot w slotWords 0) len fun j hj =>
    hS0 j (lt_of_lt_of_le hj ((wordsFor_mono w (by omega : len ≤ n_A + nAns_A + 1)).trans hSlotQA))).trans
    hUnp
/-- Shared `FlatR1BAt` + `FlatR2B` transfer after `flatAdvHaltCode_exec_*_bank` (`bIdx=4, phIdx=16`). -/
theorem flatCli_advHalt_r1_r2_frame {r_A r₁ r₂ w slotWords : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {r1InHi3 : Bool} {d₁ : RAMData r₁} {d₁' : RAMData r₁} {d₂ : RAMData r₂}
    {c_L c_prev c_fin : FlatCfg r_A}
    (hR1Sz : 2 ≤ flatCliR1Sz w slotWords r1InHi3)
    (hR1 : FlatR1BAt (flatCliR1Base w slotWords r1InHi3) (flatCliR1Sz w slotWords r1InHi3) hr₁ d₁ c_L)
    (hR2 : FlatR2B w hr₂ d₂ c_L) (hRegs : d₁'.regs = d₁.regs)
    (hMemP : c_prev.data.mem = c_L.data.mem)
    (hFrP : ∀ rg, rg ∉ (Adv4Regs : List _) → c_prev.data.regs rg = c_L.data.regs rg)
    (hMem1 : ∀ u < flatCliR1Sz w slotWords r1InHi3,
      c_fin.data.mem (flatCliR1Base w slotWords r1InHi3 + u) = d₁'.mem u)
    (hMemOut : ∀ a, a < flatCliR1Base w slotWords r1InHi3 ∨
        flatCliR1Base w slotWords r1InHi3 + 2 ≤ a →
      c_fin.data.mem a = c_prev.data.mem a)
    (hFrFin : ∀ rg, rg ∉ ([fcBit1, regBank, regTmp1, fcR1SavePh] : List _) →
      c_fin.data.regs rg = c_prev.data.regs rg) :
    FlatR1BAt (flatCliR1Base w slotWords r1InHi3) (flatCliR1Sz w slotWords r1InHi3) hr₁ d₁' c_fin ∧
    FlatR2B w hr₂ d₂ c_fin := by
  have hDR2 := flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3
  have hFrFA : ∀ k : Fin (flatRShift + r_A), k.val ≠ 516 → k.val ≠ 528 →
      c_fin.data.regs (fA k) = c_L.data.regs (fA k) := fun k h1 h2 =>
    (hFrFin _ (flatFA_notMem_advHalt 4 16 (by decide) (by decide) k h1 h2)).trans
      (hFrP _ (flatFA_notMem_adv4 k))
  exact ⟨⟨fun i => ((hFrFA ⟨i.val, by unfold flatRShift; omega⟩ (by have := i.isLt; simp; omega) (by have := i.isLt; simp; omega)).trans
      (hR1.1 i)).trans (congrFun hRegs.symm i), hMem1⟩,
    ⟨fun i => (hFrFA ⟨256 + i.val, by unfold flatRShift; omega⟩ (by have := i.isLt; simp; omega) (by have := i.isLt; simp; omega)).trans (hR2.1 i),
     fun u hu => (hMemOut _ (hDR2.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))).trans
      (by rw [hMemP]; exact hR2.2 u hu)⟩⟩
/-- Shared `FlatR1BAt` + `FlatR2B` transfer across `flatLoadEmptyCode_exec_gsi` at address `0`. -/
theorem flatCli_loadEmpty0_r1_r2 {r_A r₁ r₂ w slotWords : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {r1InHi3 : Bool} {d₁ : RAMData r₁} {d₂ : RAMData r₂} {c₁ c₂ : FlatCfg r_A}
    (hR1 : FlatR1BAt (flatCliR1Base w slotWords r1InHi3) (flatCliR1Sz w slotWords r1InHi3) hr₁ d₁ c₁)
    (hR2 : FlatR2B w hr₂ d₂ c₁)
    (hMem : c₂.data.mem = Function.update c₁.data.mem 0 0)
    (hFr : ∀ rg, rg ≠ regTmp1 → c₂.data.regs rg = c₁.data.regs rg) :
    FlatR1BAt (flatCliR1Base w slotWords r1InHi3) (flatCliR1Sz w slotWords r1InHi3) hr₁ d₁ c₂ ∧
    FlatR2B w hr₂ d₂ c₂ := by
  have hBPos : 0 < bankSz w := Nat.two_pow_pos _
  exact ⟨flatR1BAt_of_fr hR1 (fun _ => hFr _ (by fsp_fne)) fun _ _ => by
      rw [hMem, Function.update_of_ne (by cases r1InHi3 <;> simp only [flatCliR1Base] <;> omega)],
    flatR2B_of_fr hR2 (fun _ => hFr _ (by fsp_fne)) fun _ _ => by
      rw [hMem, Function.update_of_ne (by omega)]⟩
/-- Shared deterministic non-query `ramStepWithin` unfolding helper across Stage 1 & Stage 2. -/
theorem flatCli_step_det {ι₁ ι₂ α : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec (Σ q, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q, S₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    {cont : RAMStep r → OracleComp (unifSpec + S₂) α} {lhs rhs : OracleComp (unifSpec + S₂) α}
    (hNoQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (hSW : ramStepWithin (spec := S₁) w RAMMacros.none T p c = pure (.next c'))
    (hLhs : lhs = ramStepWithin (spec := S₂) w RAMMacros.none T p c >>= cont)
    (hCont : cont (.next c') = rhs) : lhs = rhs := by
  rw [hLhs, ramStepWithin_det_spec_change_fl (S₂ := S₂) hNoQ hSW, pure_bind, hCont]
/-- Shared uniform-random non-query `ramStepWithin` unfolding helper across Stage 1 & Stage 2. -/
theorem flatCli_step_rand_eq {ι₁ ι₂ α : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec (Σ q, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q, S₂.Range q)]
    {r w T bnd : ℕ} {p : RAMProgram r} {c : RAMCfg r} {c_next : Fin (bnd + 1) → RAMCfg r}
    {cont : RAMStep r → OracleComp (unifSpec + S₂) α} {lhs : OracleComp (unifSpec + S₂) α}
    (hNoQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (hSW : ramStepWithin (spec := S₁) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + S₁) (.inl bnd) :
          OracleComp (unifSpec + S₁) (Fin (bnd + 1))) >>= fun v => pure (.next (c_next v))))
    (hLhs : lhs = ramStepWithin (spec := S₂) w RAMMacros.none T p c >>= cont) :
    lhs = ((OracleSpec.query (spec := unifSpec + S₂) (.inl bnd) :
        OracleComp (unifSpec + S₂) (Fin (bnd + 1))) >>= fun v => cont (.next (c_next v))) := by
  rw [hLhs, ramStepWithin_rand_spec_change_fl (S₂ := S₂) hNoQ hSW, bind_assoc]
  exact bind_congr fun v => pure_bind _ _
end SharedBlockSlicers
/-! ## §1. Unified `R₁` Phase Execution Engine (`flatCliR1Exec_gen`) -/
/-- Register preservation predicate outside `{R₁, R₂, work, R₁/R₂ query-save}` for Stage-1 `R₁`
phase execution. -/
abbrev FlatCliR1RegFrame {r_A r₁ r₂ : ℕ} (hr₁ : r₁ ≤ 256) (hr₂ : r₂ ≤ 256)
    (rg : Fin (linkRegs rChain (flatRShift + r_A))) : Prop :=
  IsHubSavedReg hrChain 0 rg ∧
  rg ≠ regAPtr ∧ rg ≠ regRetIdx ∧ rg ≠ regHubCaller hrChain ∧
  (∀ i : Fin r₁, rg ≠ embFlatR1 hr₁ i) ∧
  (∀ i : Fin r₂, rg ≠ embFlatR2 hr₂ i) ∧
  rg ≠ fcHybSaveOut ∧ rg ≠ fcHybOwner ∧ rg ≠ fcFuel1P ∧
  rg ≠ fcR1SaveOut ∧ rg ≠ fcR1SaveRet ∧ rg ≠ fcR1SaveQLen ∧ rg ≠ fcR2SavePh ∧ rg ≠ regBank
/-- Memory preservation predicate outside `R₁`, Bank `2`, Bank `3` slots `2..4`, and the Hub
buffers (`hubBuf1Addr..hubBuf2Addr+bankSz`) for Stage-1 `R₁` phase execution. -/
abbrev FlatCliR1MemFrame (w slotWords a : ℕ) (r1InHi3 : Bool := false) : Prop :=
  a < flatCliAdvLim w r1InHi3 ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 2) ∨
  (4 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a
/-- Shorthand for the flat Bank-`0..3` linked RAM configuration type. -/
abbrev FlatCliCfg (r_A : ℕ) := FlatCfg r_A
/-- Shared `R₁` code/layout/hub environment unifying Stage-1 (`fuelIdx = 8`, `fcFuel1P`) and
Stage-2 (`fuelIdx = 9`, `fcFuel2P`) `R₁` phase execution. -/
structure FlatCliR1CoreEnv {ιG1 ιOut : Type}
    (G₁ : OracleSpec ιG1) (spec_out : OracleSpec ιOut)
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (Pt : Type) [BitCodec Pt]
    (ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1 qP1Cap fuelIdx : ℕ)
    (hFuelIdx : fuelIdx < 32) (ansG1 : G₁.Domain → ℕ)
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A)))
    (abortPC dPC faultPC : ℕ) (preRets postRets : List ℕ)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (r1QRouterPC r1GameRetPC hybEntryPC r1FuelZeroPC : ℕ)
    (r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 : ℕ) (r1InHi3 : Bool) where
  G_geom : BankGeom w slotWords
  hSlot768 : wordsFor w 768 ≤ slotWords
  hHi3Zero : r1InHi3 = true → qP1Cap = 0
  hMode : ModeSpec mode spec_out w clsP
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawG1 : LawfulBitCodec G₁.Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNEG1 : ShortAnsNonemptyAt G₁ ansG1
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    0 < qP1Cap →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
          (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  hAnsG1Le : ∀ g1q : G₁.Domain, (BitCodec.encode g1q).length ≤ n_1 → ansG1 g1q ≤ nAns_1
  hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords
  hBankG1 : 1 + wordsFor w n_1 ≤ bankSz w
  hFitG1 : Fits w (n_1 + nAns_1 + 2)
  hFuelNe : fuelIdx ≠ 0 ∧ fuelIdx ≠ 1 ∧ fuelIdx ≠ 13 ∧ fuelIdx ≠ 14 ∧ fuelIdx ≠ 15 ∧ fuelIdx ≠ 20
  hPreLen : preRets.length = callerBase
  hCallerFit : Fits w callerBase
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    (preRets ++ [hybEntryPC + 3 + 1 + 34] ++ postRets) faultPC p
  hProgRouter : ProgAt p r1QRouterPC
    (flatR1GameQCode w slotWords 1 r1QRouterPC hybEntryPC r1FuelZeroPC (flatCtrl fuelIdx hFuelIdx))
  hProgGameRet : ProgAt p r1GameRetPC
    (flatR1GameRetCode w slotWords r1GameRetPC r1D0 r1D1 r1D2 faultPC)
  hProgHyb : ProgAt p hybEntryPC
    (flatCliHybDispatchBlock HE.isCoin w callerBase (dPC + queryDispatchLen mode)
      r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC)
/-- Base invariant on system/cap/R₁/Bank-2/control registers maintained automatically by
`flatCliR1Exec_gen`, leaving only stage-specific state in `ExtraInv`. -/
structure FlatCliR1BaseInv {r_A r₂ : ℕ} (hr₂ : r₂ ≤ 256) (w slotWords : ℕ) (r1InHi3 : Bool)
    (fuelIdx : ℕ) (hFuelIdx : fuelIdx < 32)
    (phVal qF c0 c1 : ℕ) (snap2 : RAMSnapshot r₂) (c_L : FlatCliCfg r_A) : Prop where
  hZ : c_L.data.regs regZero = 0
  hO : c_L.data.regs regOne = 1
  hW : c_L.data.regs regW = w
  hMF : ∀ a, (a < flatCliR1Base w slotWords r1InHi3 ∨
      flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3 ≤ a) →
    c_L.data.mem a < 2 ^ w
  hTc : ∀ a ∈ c_L.touched, a < 15 * bankSz w
  hCF : ∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))
  hC0 : c_L.data.regs (capReg 0) = c0
  hC1 : c_L.data.regs (capReg 1) = c1
  hB1 : c_L.data.regs fcBank1 = flatCliR1Base w slotWords r1InHi3
  hB2 : c_L.data.regs fcBank2 = 2 * bankSz w
  hPh : c_L.data.regs fcR1SavePh = phVal
  hFl : c_L.data.regs (flatCtrl fuelIdx hFuelIdx) = qF
  hR2 : ∀ i : Fin r₂, c_L.data.regs (embFlatR2 hr₂ i) = snap2.data.regs i
  hM2 : ∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap2.data.mem u
section BaseInvHelpers
variable {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
  {w slotWords fuelIdx phVal qF c0 c1 : ℕ} {r1InHi3 : Bool}
  {hFuelIdx : fuelIdx < 32} {snap2 : RAMSnapshot r₂}
theorem FlatCliR1BaseInv.ofGlobal {c : FlatCliCfg r_A} (hG : GlobalStateInv w c)
    (hC0 : c.data.regs (capReg 0) = c0) (hC1 : c.data.regs (capReg 1) = c1)
    (hB1 : c.data.regs fcBank1 = flatCliR1Base w slotWords r1InHi3)
    (hB2 : c.data.regs fcBank2 = 2 * bankSz w)
    (hPh : c.data.regs fcR1SavePh = phVal) (hFl : c.data.regs (flatCtrl fuelIdx hFuelIdx) = qF)
    (hR2 : FlatR2B w hr₂ snap2.data c) :
    FlatCliR1BaseInv hr₂ w slotWords r1InHi3 fuelIdx hFuelIdx phVal qF c0 c1 snap2 c :=
  ⟨hG.hZero, hG.hOne, hG.hW, fun a _ => hG.hMemFits a, hG.hTouched, hG.hCapsFit,
   hC0, hC1, hB1, hB2, hPh, hFl, hR2.1, hR2.2⟩
private theorem flatCliR1BaseInv_of_disp {c₁ c₂ : FlatCliCfg r_A} {outLen : Fin r₁}
    (hG : GlobalStateInv w c₁)
    (hC0 : c₁.data.regs (capReg 0) = c0) (hC1 : c₁.data.regs (capReg 1) = c1)
    (hB1 : c₁.data.regs fcBank1 = flatCliR1Base w slotWords r1InHi3)
    (hB2 : c₁.data.regs fcBank2 = 2 * bankSz w)
    (hPh : c₁.data.regs fcR1SavePh = phVal) (hFl : c₁.data.regs (flatCtrl fuelIdx hFuelIdx) = qF)
    (hR2 : ∀ i : Fin r₂, c₁.data.regs (embFlatR2 hr₂ i) = snap2.data.regs i)
    (hM2 : ∀ u < bankSz w, c₂.data.mem (2 * bankSz w + u) = snap2.data.mem u)
    (hMem : c₂.data.mem = c₁.data.mem) (hTc : c₂.touched = c₁.touched)
    (hFr : ∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen → c₂.data.regs rg = c₁.data.regs rg) :
    FlatCliR1BaseInv hr₂ w slotWords r1InHi3 fuelIdx hFuelIdx phVal qF c0 c1 snap2 c₂ :=
  ⟨(hFr _ (by fsp_fne) (by fsp_fne)).trans hG.hZero,
   (hFr _ (by fsp_fne) (by fsp_fne)).trans hG.hOne,
   (hFr _ (by fsp_fne) (by fsp_fne)).trans hG.hW,
   fun a _ => hMem ▸ hG.hMemFits a, fun a ha => hG.hTouched a (hTc ▸ ha),
   fun cls => (hFr _ (flatCap_ne_sys cls 16) (flatCap_ne_r1 cls outLen)).symm ▸ hG.hCapsFit cls,
   (hFr _ (by fsp_fne) (by fsp_fne)).trans hC0, (hFr _ (by fsp_fne) (by fsp_fne)).trans hC1,
   (hFr _ (by fsp_fne) (by fsp_fne)).trans hB1, (hFr _ (by fsp_fne) (by fsp_fne)).trans hB2,
   (hFr _ (by fsp_fne) (by fsp_fne)).trans hPh,
   (hFr _ (flatCtrl_ne_s (hci := hFuelIdx)) (embFlatR1_ne_flatCtrl hr₁ _ _ _).symm).trans hFl,
   fun i => (hFr _ (embFlatR2_ne_s i) (embFlatR1_ne_embFlatR2 hr₁ hr₂ outLen i).symm).trans (hR2 i),
   hM2⟩
private theorem flatCliR1BaseInv_step {c_L c_L' : FlatCliCfg r_A} (G_geom : BankGeom w slotWords)
    (hB : FlatCliR1BaseInv hr₂ w slotWords r1InHi3 fuelIdx hFuelIdx phVal qF c0 c1 snap2 c_L)
    (htc : c_L'.touched ⊆ c_L.touched ∪
      Finset.Ico (flatCliR1Base w slotWords r1InHi3)
        (flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3))
    (hFrR : ∀ rg, rg ≠ regTmp1 → (∀ i : Fin r₁, rg ≠ embFlatR1 hr₁ i) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFrM : ∀ a, a < flatCliR1Base w slotWords r1InHi3 ∨
      flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3 ≤ a →
      c_L'.data.mem a = c_L.data.mem a) :
    FlatCliR1BaseInv hr₂ w slotWords r1InHi3 fuelIdx hFuelIdx phVal qF c0 c1 snap2 c_L' :=
  have hEnd := flatCliR1End_le_four G_geom r1InHi3
  have hDisjR2 := flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3
  ⟨(hFrR _ (by fsp_fne) fun _ => by fsp_fne).trans hB.hZ,
   (hFrR _ (by fsp_fne) fun _ => by fsp_fne).trans hB.hO,
   (hFrR _ (by fsp_fne) fun _ => by fsp_fne).trans hB.hW,
   fun a ha => by rw [hFrM a ha]; exact hB.hMF a ha,
   fun a ha => (Finset.mem_union.1 (htc ha)).elim (hB.hTc a) fun h => by
     have := (Finset.mem_Ico.1 h).2; omega,
   fun cls => (hFrR _ (flatCap_ne_sys cls 16) (flatCap_ne_r1 cls)).symm ▸ hB.hCF cls,
   (hFrR _ (by fsp_fne) fun _ => by fsp_fne).trans hB.hC0,
   (hFrR _ (by fsp_fne) fun _ => by fsp_fne).trans hB.hC1,
   (hFrR _ (by fsp_fne) fun _ => by fsp_fne).trans hB.hB1,
   (hFrR _ (by fsp_fne) fun _ => by fsp_fne).trans hB.hB2,
   (hFrR _ (by fsp_fne) fun _ => by fsp_fne).trans hB.hPh,
   (hFrR _ (flatCtrl_ne_s (hci := hFuelIdx)) fun _ =>
     (embFlatR1_ne_flatCtrl hr₁ _ _ _).symm).trans hB.hFl,
   fun i => (hFrR _ (embFlatR2_ne_s i) fun j =>
     (embFlatR1_ne_embFlatR2 hr₁ hr₂ j i).symm).trans (hB.hR2 i),
   fun u hu => (hFrM (2 * bankSz w + u) (hDisjR2.elim (fun h => Or.inr (by omega))
     (fun h => Or.inl (by omega)))).trans (hB.hM2 u hu)⟩
end BaseInvHelpers
section GameRetHelpers
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r_A w slotWords maxTime faultPC r1D0 r1D1 r1D2 : ℕ} {r1InHi3 : Bool}
  {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
/-- Parametric `flatR1GameRetCode` bank writeback step for `R₁` in Bank `1` (`r1InHi3 = false`)
or upper Bank `3` (`r1InHi3 = true`). -/
theorem flatR1GameRet_bankStep_at {basePC dispPC outR : ℕ}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (flatR1GameRetCode w slotWords basePC r1D0 r1D1 r1D2 faultPC))
    (ph : Fin 3) (hR1DispAt : ([r1D0, r1D1, r1D2][ph.val]'(by simp [ph.isLt])) = dispPC)
    {rawQBits respBits fullBits : List Bool} {k : ℕ} {mem₀ : ℕ → ℕ}
    (c : FlatCliCfg r_A)
    (hPairFull : fullBits = rawQBits ++ respBits) (hNonEmpty : 1 ≤ fullBits.length)
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC) (hPh : c.data.regs fcR1SavePh = ph.val)
    (hSO : c.data.regs fcR1SaveOut = flatCliR1Base w slotWords r1InHi3 + outR)
    (hSR : c.data.regs fcR1SaveRet = k)
    (hSL : c.data.regs fcR1SaveQLen = rawQBits.length) (hAL : c.data.regs regALen = respBits.length)
    (hRawQ : unpackWords w c.data.mem (flatSlot w slotWords 2) rawQBits.length = rawQBits)
    (hResp : unpackWords w c.data.mem (c.data.regs regAPtr) respBits.length = respBits)
    (hMem1 : ∀ u < flatCliR1Sz w slotWords r1InHi3,
      c.data.mem (flatCliR1Base w slotWords r1InHi3 + u) = mem₀ u)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + (packBits w fullBits).length),
      x < flatCliR1Sz w slotWords r1InHi3)
    (hQLenSlot : wordsFor w rawQBits.length ≤ slotWords)
    (hRespGe : 2 * bankSz w ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w respBits.length ≤ 3 * bankSz w + 5 * slotWords)
    (hFitTot : Fits w (rawQBits.length + respBits.length))
    (hTime : c.time + (21 * (rawQBits.length + respBits.length) + 18) ≤ maxTime) :
    ∃ c' : FlatCliCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = dispPC ∧
      c'.data.regs regOutLen = fullBits.length ∧ c'.data.regs regRetIdx = k ∧
      (∀ u < flatCliR1Sz w slotWords r1InHi3,
        c'.data.mem (flatCliR1Base w slotWords r1InHi3 + u) =
          writeWords mem₀ outR (packBits w fullBits) u) ∧
      (∀ a, a < flatCliR1Base w slotWords r1InHi3 ∨
          flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3 ≤ a →
        c'.data.mem a = c.data.mem a) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (rawQBits.length + respBits.length) + 18) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ (GameRetRegs : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hLenFull : fullBits.length = rawQBits.length + respBits.length := by rw [hPairFull, List.length_append]
  have hWsPos : 1 ≤ (packBits w fullBits).length := by
    rw [packBits_length hw0]; cases hL : fullBits.length with
    | zero => omega | succ _ => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
  have hOutEndWs := flatOutR_end_le_of_ico (hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)) hIco
  have hOutEndW : outR + wordsFor w (rawQBits.length + respBits.length) ≤
      flatCliR1Sz w slotWords r1InHi3 := by rw [packBits_length hw0, hLenFull] at hOutEndWs; omega
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  have hSlotFit := G_geom.hSlot_fit
  obtain ⟨c', eRet, hG', hpc', hOL', hRT', hmem', hq', ht', hFr'⟩ :=
    flatR1GameRetCode_exec_at (spec := spec) (maxTime := maxTime) G_geom hProg ph c hGInv hpc hPh
      (hSL ▸ hQLenSlot)
      (by rw [hSO, hSL, hAL]
          have hDisj := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
          have : flatSlot w slotWords 2 = 3 * bankSz w + 2 * slotWords := by unfold flatSlot; omega
          rcases hDisj with h | h <;> [right; left] <;> omega)
      (by rw [hSO, hSL, hAL]; cases r1InHi3 <;> simp only [flatCliR1Base, flatCliR1Sz] at hOutEndW ⊢ <;>
            [right; left] <;> omega)
      (by rw [hAL]; omega) (by rw [hSO, hSL, hAL]; omega) (by rw [hSL, hAL]; exact hFitTot)
      (by rw [hSL, hAL]; exact hTime)
  rw [hR1DispAt] at hpc'; rw [hSL, hAL, hRawQ, hResp, ← hPairFull] at hOL' hmem'
  rw [hSO] at hmem'; rw [hSR] at hRT'; rw [hSL, hAL] at ht'
  refine ⟨c', eRet, hG', hpc', hOL', hRT', fun u hu => ?_, fun a ha =>
    hmem' ▸ writeWords_out _ _ _ a (by rcases ha with h1 | h2 <;> [left; right] <;> omega), hq', ht', hFr'⟩
  rw [hmem']
  by_cases hIn : outR ≤ u ∧ u < outR + (packBits w fullBits).length
  · have hj : u - outR < (packBits w fullBits).length := by omega
    simpa [show flatCliR1Base w slotWords r1InHi3 + outR + (u - outR) =
        flatCliR1Base w slotWords r1InHi3 + u by omega, show outR + (u - outR) = u by omega] using
      (writeWords_in c.data.mem (flatCliR1Base w slotWords r1InHi3 + outR) (packBits w fullBits) (u - outR) hj).trans
        (writeWords_in mem₀ outR (packBits w fullBits) (u - outR) hj).symm
  · rw [writeWords_out _ _ _ _ (by omega), writeWords_out _ _ _ _ (by omega)]; exact hMem1 u hu
end GameRetHelpers
section CliR1Helpers
variable {ιG1 ιOut : Type}
  {G₁ : OracleSpec ιG1} {spec_out : OracleSpec ιOut}
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {Pt : Type} [BitCodec Pt] {σ_r1 β : Type}
  {ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1 qP1Cap fuelIdx
    T₁ qG_max tR1_0 qP1_0 qG1_0 wP1_0 : ℕ}
  {hFuelIdx : fuelIdx < 32} {ansG1 : G₁.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
  {abortPC dPC faultPC : ℕ} {preRets postRets : List ℕ}
  {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {r1QRouterPC r1GameRetPC hybEntryPC r1FuelZeroPC r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 : ℕ}
  {r1InHi3 : Bool}
local notation "CoreE" =>
  FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
    qP1Cap fuelIdx hFuelIdx ansG1 ansOut mode clsP p abortPC dPC faultPC preRets postRets HE
    R₁ hr₁ R₂ hr₂ r1QRouterPC r1GameRetPC hybEntryPC r1FuelZeroPC
    r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 r1InHi3
local notation "spMG" => MPrimGA ℓ Pt + G₁
local notation "bMG" => ansBudgetSum (mprimAnsBudget ℓ) ansG1
local notation "OOut" => OracleComp (unifSpec + specAnsAt spec_out ansOut)
local notation "execQ" c:max =>
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)
local notation "CQB" R:max c0:max c1:max l:max r:max =>
  CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) R c0 c1 l r
local notation "qNext" c:max pt:max ln:max o:max ol:max bs:max =>
  relocQNextCfg w c pt ln o ol bs
local notation "r1B" => flatCliR1Base w slotWords r1InHi3
local notation "r1S" => flatCliR1Sz w slotWords r1InHi3
local notation "R1Base" => FlatCliR1BaseInv hr₂ w slotWords r1InHi3 fuelIdx hFuelIdx
/-- Extracts `FlatR2PrimLayout` directly from `FlatCliR1CoreEnv.hProgHyb`. -/
def FlatCliR1CoreEnv.toR2PrimLayout (E : CoreE)
    (entryPC : ℕ) (hEntry : entryPC = hybEntryPC + 2) :
    FlatR2PrimLayout HE.isCoin w dPC mode callerBase [r2D0, r2D1, r2D2] faultPC p :=
  FlatR2PrimLayout.ofCli entryPC (hybEntryPC + 3) (hybEntryPC + 72) (hybEntryPC + 73)
    (hybEntryPC + 80) (by omega) (by omega) (by omega)
    (by subst hEntry; exact (flatCliHybDispatchBlock_progs E.hProgHyb).2.1)
/-- Bundled halt exit state passed to `hOnHalt` in `flatCliR1Exec_gen`. -/
structure FlatCliR1HaltCtx (E : CoreE) (phIdx : Fin 3) (exitR1PC : ℕ) (p₁ : RAMProgram R₁.r)
    (T₁ tR1_0 qP1_0 qG1_0 qG_max wP1_0 : ℕ)
    (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
    (qFuelOf : σ_r1 → ℕ) (snap2Of : σ_r1 → RAMSnapshot R₂.r)
    (ExtraInv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → FlatCliCfg r_A → Prop) where
  (f tU qP qG wP cap0' cap1' : ℕ)
  st : σ_r1
  (ptr len : Fin R₁.r)
  outBits : List Bool
  (c₀ c₀' : RAMCfg R₁.r)
  (c_pre c_ex : FlatCliCfg r_A)
  hpH : p₁[c₀.pc]? = some (.halt ptr len)
  hSW : ramStepWithin (spec := spMG) w RAMMacros.none T₁ p₁ c₀ = pure (.halt outBits c₀')
  hPost : post₁ outBits ⟨c₀'.data, c₀'.touched⟩ (tU + 1 + wordsFor w outBits.length) qP qG wP
  hFitsC0' : RAMDataFits w c₀'.data
  htB : tU + 1 + wordsFor w outBits.length ≤ tR1_0
  hqPB : qP ≤ qP1_0
  hEx : ExtraInv tU qP qG wP cap0' cap1' st c_pre
  hGEx : GlobalStateInv w c_ex
  hpcEx : c_ex.pc = exitR1PC
  hC0Ex : c_ex.data.regs (capReg 0) = cap0'
  hC1Ex : c_ex.data.regs (capReg 1) = cap1'
  hB1Ex : c_ex.data.regs fcBank1 = r1B
  hB2Ex : c_ex.data.regs fcBank2 = 2 * bankSz w
  hFlEx : c_ex.data.regs (flatCtrl fuelIdx hFuelIdx) = qFuelOf st
  hALEx : c_ex.data.regs regALen = outBits.length
  hAPGe : r1B ≤ c_ex.data.regs regAPtr
  hAPEnd : c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ r1B + r1S
  hUnpEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits
  hR1Ex : FlatR1BAt r1B r1S hr₁ c₀'.data c_ex
  hR2Ex : FlatR2B w hr₂ (snap2Of st).data c_ex
  htE : c_ex.time ≤ c_pre.time + 6
  hqE : c_ex.queries = c_pre.queries
  hmemE : c_ex.data.mem = c_pre.data.mem
  hFrE : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_ex.data.regs rg = c_pre.data.regs rg
private theorem flatCliR1CoreEnv_primProgs (E : CoreE) :
    ProgAt p hybEntryPC [.const fcHybOwner 0, .jump (hybEntryPC + 3)] ∧
    p[hybEntryPC + 3]? = some (.const (regHubCaller hrChain) callerBase) ∧
    ProgAt p (hybEntryPC + 3 + 1)
      (flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (hybEntryPC + 3 + 1)
        (hybEntryPC + 72)) ∧
    p[hybEntryPC + 72]? = some (.branch (.eq fcHybOwner regZero) (hybEntryPC + 80)) ∧
    ProgAt p (hybEntryPC + 80)
      (idxTableCode fcR1SavePh regTmp1 0 [r1D0, r1D1, r1D2] faultPC) := by
  obtain ⟨hR1P, _, hTail⟩ := flatCliHybDispatchBlock_progs E.hProgHyb
  obtain ⟨hPPrimR2, hPR1Idx0⟩ := ProgAt.split_append hTail
  obtain ⟨hP02, _⟩ := ProgAt.split_append hPPrimR2
  obtain ⟨hP01, hPBr0⟩ := ProgAt.split_append hP02
  obtain ⟨hPSet, hPHyb0⟩ := ProgAt.split_append hP01
  refine ⟨hR1P, by simpa using hPSet 1 (by simp), by simpa [Nat.add_assoc] using hPHyb0,
    by simpa [flatHybCallCode_length, Nat.add_assoc] using hPBr0 0 (by simp), ?_⟩
  simpa [List.length_append, flatHybCallCode_length, idxTableCode_length, Nat.add_assoc]
    using hPR1Idx0
private theorem flatCliR1_mkBaseAfterMPrim
    {phVal qF c0' c1 : ℕ} {snap2 : RAMSnapshot R₂.r} {outLen : Fin R₁.r}
    {c_pre c_q c_d c_after : FlatCliCfg r_A} (hFuelNe0 : fuelIdx ≠ 0) (hFuelNe1 : fuelIdx ≠ 1)
    (hB : FlatCliR1BaseInv hr₂ w slotWords false fuelIdx hFuelIdx phVal qF c0' c1 snap2 c_pre)
    (hmemQ : c_q.data.mem = c_pre.data.mem)
    (hFrQ : ∀ rg, rg ∉ (QRegs : List _) → c_q.data.regs rg = c_pre.data.regs rg)
    (hG_d : GlobalStateInv w c_d) (hC0_d : c_d.data.regs (capReg 0) = c0' - 1)
    (hPh_d : c_d.data.regs fcR1SavePh = phVal)
    (hMemOut_d : ∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) →
      (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_d.data.mem a = c_q.data.mem a)
    (hFrD : ∀ rg, IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
      rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg)
    (hMemA : c_after.data.mem = c_d.data.mem) (hTcA : c_after.touched = c_d.touched)
    (hFrA : ∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen → c_after.data.regs rg = c_d.data.regs rg) :
    FlatCliR1BaseInv hr₂ w slotWords false fuelIdx hFuelIdx phVal qF (c0' - 1) c1 snap2 c_after :=
  have hCt : ∀ ci (hci : ci < 32), ci ≠ 0 → ci ≠ 1 →
      c_d.data.regs (flatCtrl ci hci) = c_pre.data.regs (flatCtrl ci hci) := fun ci hci h0 h1 =>
    (hFrD _ (isHubSavedReg_flatCtrl 0 ci hci) (flatCtrl_ne_flatCtrl hci (by decide) h0)
      (flatCtrl_ne_flatCtrl hci (by decide) h1) (flatCtrl_ne_hubCaller ci hci)).trans
      (hFrQ _ (flatFA_notMem_qRegs _))
  flatCliR1BaseInv_of_disp hG_d hC0_d
    ((hFrD _ (isHubSavedReg_otherCap hrChain (by decide)) (flatCap_ne_ctrl 1 0) (flatCap_ne_ctrl 1 1)
      (flatCap_ne_hubCaller 1)).trans ((hFrQ _ (flatCap_notMem_qRegs 1)).trans hB.hC1))
    ((hCt 5 (by decide) (by decide) (by decide)).trans hB.hB1)
    ((hCt 6 (by decide) (by decide) (by decide)).trans hB.hB2)
    hPh_d ((hCt fuelIdx hFuelIdx hFuelNe0 hFuelNe1).trans hB.hFl)
    (fun i => (hFrD (embFlatR2 hr₂ i) (isHubSavedReg_fA hrChain 0 _)
      (embFlatR2_ne_ctrl (hr₂ := hr₂) i) (embFlatR2_ne_ctrl (hr₂ := hr₂) i)
      (embFlatR2_ne_hubCaller hr₂ i)).trans ((hFrQ _ (flatFA_notMem_qRegs _)).trans (hB.hR2 i)))
    (fun u hu => by
      rw [hMemA, hMemOut_d (2 * bankSz w + u) (Or.inr (by omega))
        (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]; exact hB.hM2 u hu)
    hMemA hTcA hFrA
/-- Bundled positive-fuel `G₁` query state passed to `hOnG1Pos` in `flatCliR1Exec_gen`. -/
structure FlatCliR1G1PosCtx (E : CoreE) (kindOf1 : G₁.Domain → Fin K₁) (g1KindOK : Fin K₁ → Prop)
    (phIdx : Fin 3) (p₁ : RAMProgram R₁.r) (T₁ tR1_0 qP1_0 qG1_0 qG_max wP1_0 : ℕ)
    (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
    (qFuelOf : σ_r1 → ℕ) (snap2Of : σ_r1 → RAMSnapshot R₂.r)
    (ExtraInv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → FlatCliCfg r_A → Prop) where
  (f tU qP qG wP cap0' cap1' qF' k : ℕ)
  st : σ_r1
  c₀ : RAMCfg R₁.r
  (c_pre c_q c_rq : FlatCliCfg r_A)
  (ptr len outR outLen : Fin R₁.r)
  g1q : G₁.Domain
  rem : List Bool
  hQF : qFuelOf st = qF' + 1
  hFitsC0 : RAMDataFits w c₀.data
  hSite : ∃ hk : k < (advQuerySitesAux 0 p₁).length,
    (advQuerySitesAux 0 p₁)[k]'hk = (c₀.pc, ptr, len, outR, outLen)
  hpQ : p₁[c₀.pc]? = some (.query ptr len outR outLen)
  hTimeEq : c₀.time = tU
  hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₁
  hQA : c₀.queries + 1 ≤ T₁
  hFitQ : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))
  hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)),
    x < r1S
  hDec : BitCodec.decode (α := (spMG).Domain)
    (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inr g1q, rem)
  hKind1 : g1KindOK (kindOf1 g1q)
  hLenG1 : (BitCodec.encode g1q).length ≤ n_1
  hRawLen : c₀.data.regs len = (BitCodec.encode g1q).length + 1
  htU : tU ≤ tR1_0
  hqP : qP ≤ qP1_0
  hqG1 : qG + 1 ≤ qG1_0
  hqGMax : qG + 1 ≤ qG_max
  hwP : wP ≤ wP1_0
  hAnsAll : ∀ (a : G₁.Range g1q), ShortAnsAt G₁ ansG1 g1q a →
    let bits := BitCodec.encode (⟨.inr g1q, a⟩ : Σ q', (spMG).Range q')
    let c₀' := qNext c₀ ptr len outR outLen bits
    Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧ c₀'.time ≤ T₁ ∧
    (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length), x < r1S) ∧
    ramRunHaltsFlat spMG w p₁ T₁ T₁ r1S bMG (fun s => ∀ x ∈ s, x < r1S)
      (fun o sn t qP qG wP => post₁ o sn t qP qG wP ∧ RAMDataFits w sn.data) f qP (qG + 1) wP c₀' ∧
    ramCanonQueriesWhere spMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁ bMG f c₀'
  hB : R1Base phIdx.val (qF' + 1) cap0' cap1' (snap2Of st) c_pre
  hEx : ExtraInv tU qP qG wP cap0' cap1' st c_pre
  htQ : c_q.time ≤ c_pre.time + 11
  hqQ : c_q.queries = c_pre.queries
  hmemQ : c_q.data.mem = c_pre.data.mem
  hRegsQ : ∀ i : Fin R₁.r, c_q.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i
  hMemQ : ∀ u < r1S, c_q.data.mem (r1B + u) = c₀.data.mem u
  hFrQ : ∀ rg, rg ∉ (QRegs : List _) → c_q.data.regs rg = c_pre.data.regs rg
  hGRq : GlobalStateInv w c_rq
  hpcRq : c_rq.pc = r1QRouterPC + 87
  hFRq : c_rq.data.regs (flatCtrl fuelIdx hFuelIdx) = qF'
  hSORq : c_rq.data.regs fcR1SaveOut = r1B + c₀.data.regs outR
  hSRRq : c_rq.data.regs fcR1SaveRet = k
  hSLRq : c_rq.data.regs fcR1SaveQLen = (BitCodec.encode g1q).length + 1
  hPh2Rq : c_rq.data.regs fcR2SavePh = 1
  hmemRq : c_rq.data.mem = writeWords
    (writeWords (writeWords c_q.data.mem (flatSlot w slotWords 2)
        (packBits w (true :: BitCodec.encode g1q)))
      (flatSlot w slotWords 4) (packBits w (BitCodec.encode g1q)))
    (2 * bankSz w) ((BitCodec.encode g1q).length :: packBits w (BitCodec.encode g1q))
  hqRq : c_rq.queries = c_q.queries
  htRq : c_rq.time ≤ c_q.time +
    (42 * (BitCodec.encode g1q).length + 11 * ((BitCodec.encode g1q).length / w) + 58)
  hFrRq : ∀ rg, rg ∉ R1GameQRegs fuelIdx hFuelIdx → c_rq.data.regs rg = c_q.data.regs rg
/-- Bundled `G₁` return state passed to the continuation in `hOnG1Pos`. -/
structure FlatCliR1G1RetCtx {E : CoreE} {kindOf1 : G₁.Domain → Fin K₁}
    {g1KindOK : Fin K₁ → Prop} {phIdx : Fin 3} {p₁ : RAMProgram R₁.r}
    {T₁ tR1_0 qP1_0 qG1_0 qG_max wP1_0 : ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {qFuelOf : σ_r1 → ℕ} {snap2Of : σ_r1 → RAMSnapshot R₂.r}
    {ExtraInv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → FlatCliCfg r_A → Prop}
    (Q : FlatCliR1G1PosCtx E kindOf1 g1KindOK phIdx p₁ T₁ tR1_0 qP1_0 qG1_0 qG_max wP1_0
      post₁ qFuelOf snap2Of ExtraInv) where
  ans₁ : G₁.Range Q.g1q
  respBits : List Bool
  st' : σ_r1
  (cap0'' cap1'' : ℕ)
  c_rt : FlatCliCfg r_A
  hSh1 : ShortAnsAt G₁ ansG1 Q.g1q ans₁
  hPairEnc : BitCodec.encode (⟨Q.g1q, ans₁⟩ : Σ q', G₁.Range q') =
    BitCodec.encode Q.g1q ++ respBits
  hRespLen : respBits.length ≤ ansG1 Q.g1q
  hGRt : GlobalStateInv w c_rt
  hpcRt : c_rt.pc = r1GameRetPC
  hC0Rt : c_rt.data.regs (capReg 0) = cap0''
  hC1Rt : c_rt.data.regs (capReg 1) = cap1''
  hB1Rt : c_rt.data.regs fcBank1 = r1B
  hB2Rt : c_rt.data.regs fcBank2 = 2 * bankSz w
  hPhRt : c_rt.data.regs fcR1SavePh = phIdx.val
  hFlRt : c_rt.data.regs (flatCtrl fuelIdx hFuelIdx) = qFuelOf st'
  hSORt : c_rt.data.regs fcR1SaveOut = r1B + Q.c₀.data.regs Q.outR
  hSRRt : c_rt.data.regs fcR1SaveRet = Q.k
  hSLRt : c_rt.data.regs fcR1SaveQLen = (BitCodec.encode Q.g1q).length + 1
  hALRt : c_rt.data.regs regALen = respBits.length
  hRawQRt : unpackWords w c_rt.data.mem (flatSlot w slotWords 2)
    (true :: BitCodec.encode Q.g1q).length = true :: BitCodec.encode Q.g1q
  hRespRt : unpackWords w c_rt.data.mem (c_rt.data.regs regAPtr) respBits.length = respBits
  hAPGeRt : 2 * bankSz w ≤ c_rt.data.regs regAPtr
  hAPEndRt : c_rt.data.regs regAPtr + wordsFor w respBits.length ≤ 3 * bankSz w + 5 * slotWords
  hR1Rt : FlatR1BAt r1B r1S hr₁ Q.c₀.data c_rt
  hR2Rt : FlatR2B w hr₂ (snap2Of st').data c_rt
  hTmRt : c_rt.time + (21 * ((BitCodec.encode Q.g1q).length + 1 + respBits.length) + 18) +
    (2 * flatCliDispR1 R₁ + 5) ≤ maxTime
  hExtraAfter : ∀ c_gr c_after : FlatCliCfg r_A,
    c_after.data.mem = c_gr.data.mem →
    (∀ a, a < r1B ∨ r1B + r1S ≤ a → c_gr.data.mem a = c_rt.data.mem a) →
    c_after.queries = c_rt.queries →
    c_after.time ≤ c_rt.time + (21 * ((BitCodec.encode Q.g1q).length + 1 + respBits.length) + 18) +
      (2 * flatCliDispR1 R₁ + 4) →
    (∀ rg, rg ∉ (GameRetRegs : List _) → c_gr.data.regs rg = c_rt.data.regs rg) →
    (∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ Q.outLen → c_after.data.regs rg = c_gr.data.regs rg) →
    ExtraInv (Q.tU + 1 + (wordsFor w (Q.c₀.data.regs Q.len) +
        (packBits w (BitCodec.encode (⟨.inr Q.g1q, ans₁⟩ : Σ q', (spMG).Range q'))).length))
      Q.qP (Q.qG + 1) Q.wP cap0'' cap1'' st' c_after
/-- Combined `flatR1GameRet_bankStep_at` + `relocCallDisp2A_exec` step returning updated `c_r1`
with `GlobalStateInv`, `RAMDataFits`, `FlatR1BAt`, and `FlatR2B`. -/
theorem flatR1GameRet_disp_exec_at (E : CoreE) {ph : Fin 3} {unitR1PC exitPC k1 : ℕ}
    {p₁ : RAMProgram R₁.r}
    (hPh : FlatCliR1Ph w slotWords r1InHi3 p R₁ hr₁ r1QRouterPC faultPC r1D0 r1D1 r1D2 ph unitR1PC
      exitPC p₁)
    {c_R1 : RAMCfg R₁.r} {ptr1 len1 outR1 outLen1 : Fin R₁.r} (hFitsR1 : RAMDataFits w c_R1.data)
    (hk1 : k1 < (advQuerySitesAux 0 p₁).length)
    (hSite1 : (advQuerySitesAux 0 p₁)[k1]'hk1 = (c_R1.pc, ptr1, len1, outR1, outLen1))
    {rawQBits respBits fullBits : List Bool} {d₂ : RAMData R₂.r} (c : FlatCliCfg r_A)
    (hPairFull : fullBits = rawQBits ++ respBits) (hNonEmpty : 1 ≤ fullBits.length)
    (hFitFull : Fits w fullBits.length) (hGInv : GlobalStateInv w c) (hpc : c.pc = r1GameRetPC)
    (hPhReg : c.data.regs fcR1SavePh = ph.val)
    (hSO : c.data.regs fcR1SaveOut = r1B + c_R1.data.regs outR1)
    (hSR : c.data.regs fcR1SaveRet = k1) (hSL : c.data.regs fcR1SaveQLen = rawQBits.length)
    (hAL : c.data.regs regALen = respBits.length)
    (hRawQ : unpackWords w c.data.mem (flatSlot w slotWords 2) rawQBits.length = rawQBits)
    (hResp : unpackWords w c.data.mem (c.data.regs regAPtr) respBits.length = respBits)
    (hR1In : FlatR1BAt r1B r1S hr₁ c_R1.data c) (hR2In : FlatR2B w hr₂ d₂ c)
    (hIco : ∀ x ∈ Finset.Ico (c_R1.data.regs outR1)
      (c_R1.data.regs outR1 + (packBits w fullBits).length), x < r1S)
    (hQLenSlot : wordsFor w rawQBits.length ≤ slotWords)
    (hRespGe : 2 * bankSz w ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w respBits.length ≤ 3 * bankSz w + 5 * slotWords)
    (hTime : c.time + (21 * (rawQBits.length + respBits.length) + 18) +
      (2 * advDispFuel (advQuerySitesAux 0 p₁).length + 4) ≤ maxTime) :
    let c_R1' := qNext c_R1 ptr1 len1 outR1 outLen1 fullBits
    ∃ c_gr c_r1 : FlatCliCfg r_A,
      ramExec (spec := spec_out) w p maxTime c = ramExec (spec := spec_out) w p maxTime c_r1 ∧
      RAMDataFits w c_R1'.data ∧ GlobalStateInv w c_r1 ∧ c_r1.pc = unitR1PC + callOff2 p₁ c_R1'.pc ∧
      FlatR1BAt r1B r1S hr₁ c_R1'.data c_r1 ∧ FlatR2B w hr₂ d₂ c_r1 ∧
      c_r1.data.mem = c_gr.data.mem ∧
      (∀ a, a < r1B ∨ r1B + r1S ≤ a → c_gr.data.mem a = c.data.mem a) ∧
      (∀ rg, rg ∉ (GameRetRegs : List _) → c_gr.data.regs rg = c.data.regs rg) ∧
      (∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen1 → c_r1.data.regs rg = c_gr.data.regs rg) ∧
      c_r1.queries = c.queries ∧
      c_r1.time ≤ c.time + (21 * (rawQBits.length + respBits.length) + 18) +
        (2 * advDispFuel (advQuerySitesAux 0 p₁).length + 4) := by
  have hDR2 := flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3
  obtain ⟨c_gr, eGR, hGGR, hpcGR, hOLGR, hRTGR, hMem1_gr, hMemOut1_gr, hqGR, htGR, hFrGR⟩ :=
    flatR1GameRet_bankStep_at (spec := spec_out) (maxTime := maxTime) (r1InHi3 := r1InHi3)
      E.G_geom E.hProgGameRet ph hPh.hR1DispAt c hPairFull hNonEmpty hGInv hpc hPhReg hSO hSR hSL
      hAL hRawQ hResp hR1In.2 hIco hQLenSlot hRespGe hRespEnd
      ((by rw [hPairFull, List.length_append] : fullBits.length = _) ▸ hFitFull) (by omega)
  obtain ⟨c_r1, eDisp, hpcR1, hmemR1, hqR1, htcR1, htR1, hOLR1, hFrR1⟩ :=
    relocCallDisp2A_exec (spec := spec_out) (maxTime := maxTime) (embFlatR1 hr₁) fcBank1 r1B r1S
      unitR1PC r1QRouterPC exitPC faultPC p₁ hPh.hProgR1 hk1 hSite1 hPh.hR1SitesFit c_gr hpcGR hRTGR
      (by omega)
  refine ⟨c_gr, c_r1, eGR.trans eDisp,
    ⟨fun i => by
        by_cases hi : i = outLen1
        · subst hi; simpa [relocQNextCfg, Fits] using hFitFull
        · simpa [relocQNextCfg, Function.update_of_ne hi] using hFitsR1.1 i,
     fun a => writeWords_packBits_lt hFitsR1.2 _ _ a⟩,
    fsp_mkGInv_frame (W := [regTmp1, embFlatR1 hr₁ outLen1]) hGGR
      (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrR1 rg h.1 h.2)
      (by simp [sysReg_ne, (embFlatR1_ne_sys hr₁ _ _ _).symm])
      (by simp [sysReg_ne, (embFlatR1_ne_sys hr₁ _ _ _).symm])
      (by simp [sysReg_ne, (embFlatR1_ne_sys hr₁ _ _ _).symm])
      (fun cls => by simp [flatCap_ne_sys, flatCap_ne_r1])
      (fun a => hmemR1 ▸ hGGR.hMemFits a) (fun a ha => hGGR.hTouched a (htcR1 ▸ ha)),
    hpcR1,
    ⟨fun i => by
        by_cases hi : i = outLen1
        · subst hi; simpa [relocQNextCfg] using hOLR1.trans hOLGR
        · rw [hFrR1 _ (by fsp_fne) (fun hEq => hi (embFlatR1_injective hr₁ hEq)), hFrGR _ (by fsp_fne)]
          simpa [relocQNextCfg, Function.update_of_ne hi] using hR1In.1 i,
     fun u hu => hmemR1 ▸ hMem1_gr u hu⟩,
    ⟨fun i => (hFrR1 _ (by fsp_fne) (by fsp_fne)).trans ((hFrGR _ (by fsp_fne)).trans (hR2In.1 i)),
     fun u hu => by
       rw [hmemR1, hMemOut1_gr (2 * bankSz w + u)
         (hDR2.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
       exact hR2In.2 u hu⟩,
    hmemR1, hMemOut1_gr, hFrGR, hFrR1, hqR1.trans hqGR, by omega⟩
/-- Unified CLI `R₁` phase execution engine (`R₁.{initP,handleP,finishP}` in Bank `1` / Hi `3`)
shared between Stage 1 (`fuelIdx = 8`, `fcFuel1P`) and Stage 2 (`fuelIdx = 9`, `fcFuel2P`). -/
theorem flatCliR1Exec_gen (E : CoreE)
    {kindOf1 : G₁.Domain → Fin K₁} (g1KindOK : Fin K₁ → Prop)
    {phIdx : Fin 3} {unitR1PC exitR1PC : ℕ} {p₁ : RAMProgram R₁.r}
    (hPh : FlatCliR1Ph w slotWords r1InHi3 p R₁ hr₁ r1QRouterPC faultPC r1D0 r1D1 r1D2 phIdx
      unitR1PC exitR1PC p₁)
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ qP1Cap)
    (qFuelOf : σ_r1 → ℕ) (snap2Of : σ_r1 → RAMSnapshot R₂.r)
    (ExtraInv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → FlatCliCfg r_A → Prop)
    (Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop)
    (RHS : ℕ → σ_r1 → RAMCfg R₁.r → OOut β)
    (hTmInv : ∀ {tU qP qG wP c0 c1 : ℕ} {st : σ_r1} {c_L : FlatCliCfg r_A},
      ExtraInv tU qP qG wP c0 c1 st c_L →
      Fits w (qFuelOf st) ∧
      c_L.time + (2 * (tR1_0 - tU) + flatCliPrimStepCost1 callerBase R₁ * (qP1_0 - qP) +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1_0 - qG) + 12 * (wP1_0 - wP)) + 13 ≤ maxTime)
    (hExtraStep : ∀ {tU qP qG wP c0 c1 : ℕ} {st : σ_r1} {c_L c_L' : FlatCliCfg r_A},
      ExtraInv tU qP qG wP c0 c1 st c_L → tU + 1 ≤ tR1_0 →
      c_L'.time ≤ c_L.time + 2 → c_L'.queries = c_L.queries →
      c_L'.touched ⊆ c_L.touched ∪ Finset.Ico r1B (r1B + r1S) →
      (∀ rg, rg ≠ regTmp1 → (∀ i : Fin R₁.r, rg ≠ embFlatR1 hr₁ i) →
        c_L'.data.regs rg = c_L.data.regs rg) →
      (∀ a, a < r1B ∨ r1B + r1S ≤ a → c_L'.data.mem a = c_L.data.mem a) →
      ExtraInv (tU + 1) qP qG wP c0 c1 st c_L')
    (hRHS_det : ∀ (f : ℕ) (st : σ_r1) (c₀ c₀' : RAMCfg R₁.r),
      (∀ ptr len outR outLen, p₁[c₀.pc]? ≠ some (.query ptr len outR outLen)) →
      ramStepWithin (spec := spMG) w RAMMacros.none T₁ p₁ c₀ = pure (.next c₀') →
      RHS (f + 1) st c₀ = RHS f st c₀')
    (hRHS_rand : ∀ (f : ℕ) (st : σ_r1) (c₀ : RAMCfg R₁.r) (_d s : Fin R₁.r)
        (c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg R₁.r),
      (∀ ptr len outR outLen, p₁[c₀.pc]? ≠ some (.query ptr len outR outLen)) →
      ramStepWithin (spec := spMG) w RAMMacros.none T₁ p₁ c₀ =
        ((OracleSpec.query (spec := unifSpec + spMG) (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + spMG) (Fin (c₀.data.regs s + 1))) >>=
          fun v => pure (.next (c₀_next v))) →
      RHS (f + 1) st c₀ =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c₀.data.regs s)) :
            OOut (Fin (c₀.data.regs s + 1))) >>= fun v => RHS f st (c₀_next v)))
    (hOnHalt : ∀ (H : FlatCliR1HaltCtx E phIdx exitR1PC p₁ T₁ tR1_0 qP1_0 qG1_0 qG_max wP1_0
          post₁ qFuelOf snap2Of ExtraInv),
      CQB Rel_final H.cap0' H.cap1' (execQ H.c_ex) (RHS (H.f + 1) H.st H.c₀))
    (hRHS_mprim : ∀ {f : ℕ} {st : σ_r1} {c₀ : RAMCfg R₁.r} {ptr len outR outLen : Fin R₁.r}
        {pq : (MPrimGA ℓ Pt).Domain} {rem : List Bool},
      p₁[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₁ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      BitCodec.decode (α := (spMG).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inl pq, rem) →
      (∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
        let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q' : (spMG).Domain, (spMG).Range q')
        Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
        (qNext c₀ ptr len outR outLen bits).time ≤ T₁) →
      RHS (f + 1) st c₀ = (HE.simMPrim pq >>= fun ans =>
        RHS f st (qNext c₀ ptr len outR outLen
          (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spMG).Domain, (spMG).Range q')))))
    (hExtraMPrim : ∀ {tU qP qG wP cap0' cap1' qLen aWords : ℕ} {st : σ_r1}
        {c_pre c_q c_d c_after : FlatCliCfg r_A} {outLen : Fin R₁.r},
      r1InHi3 = false → ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      c_q.time ≤ c_pre.time + 11 → c_q.queries = c_pre.queries → c_q.data.mem = c_pre.data.mem →
      (∀ rg, rg ∉ (QRegs : List _) → c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) →
        (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_d.data.mem a = c_q.data.mem a) →
      (∀ rg, IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
        rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg) →
      c_d.queries = c_q.queries + 1 →
      c_d.time ≤ c_q.time + 69 + 2 * (callerBase + 1) + 2 * (phIdx.val + 1) +
        12 * wordsFor w qLen + 12 * aWords →
      c_after.data.mem = c_d.data.mem → c_after.queries = c_d.queries →
      c_after.time ≤ c_d.time + (2 * flatCliDispR1 R₁ + 4) →
      (∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen → c_after.data.regs rg = c_d.data.regs rg) →
      tU + 1 + (wordsFor w qLen + aWords) ≤ tR1_0 → qP + 1 ≤ qP1_0 → qG ≤ qG1_0 →
      wP + (wordsFor w qLen + aWords) ≤ wP1_0 →
      ExtraInv (tU + 1 + (wordsFor w qLen + aWords)) (qP + 1) qG
        (wP + (wordsFor w qLen + aWords)) (cap0' - 1) cap1' st c_after)
    (hOnG1Zero : ∀ {f tU qP qG wP cap0' cap1' : ℕ} {st : σ_r1} {c₀ : RAMCfg R₁.r}
        {c_pre c_q c_fz : FlatCliCfg r_A} {ptr len outR outLen : Fin R₁.r}
        {g1q : G₁.Domain} {rem : List Bool},
      qFuelOf st = 0 → p₁[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₁ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      BitCodec.decode (α := (spMG).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inr g1q, rem) →
      qP ≤ qP1_0 → qG + 1 ≤ qG1_0 →
      R1Base phIdx.val 0 cap0' cap1' (snap2Of st) c_pre →
      ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      c_q.time ≤ c_pre.time + 11 → c_q.queries = c_pre.queries → c_q.data.mem = c_pre.data.mem →
      (∀ rg, rg ∉ (QRegs : List _) → c_q.data.regs rg = c_pre.data.regs rg) →
      GlobalStateInv w c_fz → c_fz.pc = r1FuelZeroPC →
      c_fz.data.mem = c_q.data.mem → c_fz.queries = c_q.queries → c_fz.time = c_q.time + 4 →
      (∀ rg, rg ≠ regTmp1 → c_fz.data.regs rg = c_q.data.regs rg) →
      CQB Rel_final cap0' cap1' (execQ c_fz) (RHS (f + 1) st c₀))
    (hOnG1Pos : ∀ (Q : FlatCliR1G1PosCtx E kindOf1 g1KindOK phIdx p₁ T₁ tR1_0 qP1_0 qG1_0 qG_max
          wP1_0 post₁ qFuelOf snap2Of ExtraInv),
      (∀ (R : FlatCliR1G1RetCtx Q), CQB Rel_final R.cap0'' R.cap1'' (execQ R.c_rt)
        (RHS Q.f R.st' (qNext Q.c₀ Q.ptr Q.len Q.outR Q.outLen
          (BitCodec.encode (⟨.inr Q.g1q, R.ans₁⟩ : Σ q' : (spMG).Domain, (spMG).Range q'))))) →
      CQB Rel_final Q.cap0' Q.cap1' (execQ Q.c_rq) (RHS (Q.f + 1) Q.st Q.c₀))
    (fuel qP_init qG_init wP_init cap0 cap1 : ℕ) (st₀ : σ_r1)
    (c₀ : RAMCfg R₁.r) (c_in : FlatCliCfg r_A)
    (hFitsC0 : RAMDataFits w c₀.data)
    (hHR1 : ramRunHaltsFlat spMG w p₁ T₁ T₁ r1S bMG (fun s => ∀ x ∈ s, x < r1S)
      post₁ fuel qP_init qG_init wP_init c₀)
    (hCR1 : ramCanonQueriesWhere spMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁ bMG fuel c₀)
    (hpcIn : c_in.pc = unitR1PC + callOff2 p₁ c₀.pc)
    (hR1In : ∀ i : Fin R₁.r, c_in.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i)
    (hMem1In : ∀ u < r1S, c_in.data.mem (r1B + u) = c₀.data.mem u)
    (hBaseIn : R1Base phIdx.val (qFuelOf st₀) cap0 cap1 (snap2Of st₀) c_in)
    (hExtraIn : ExtraInv c₀.time qP_init qG_init wP_init cap0 cap1 st₀ c_in) :
    CQB Rel_final cap0 cap1 (execQ c_in) (RHS fuel st₀ c₀) := by
  have hw0 : 0 < w := by have := E.G_geom.hw_lo; omega
  have hPow := E.G_geom.pow_eq
  have hR1End := flatCliR1End_le_four E.G_geom r1InHi3
  have hR1Sz2 := flatCliR1Sz_ge2 E.G_geom E.hSlot768 r1InHi3
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hNE1 := shortAnsNonemptyAt_sum E.hShortNEMPrim E.hShortNEG1
  have hCostP : flatCliPrimStepCost1 callerBase R₁ = 110 + 2 * callerBase + 2 * flatCliDispR1 R₁ := rfl
  have hGDef : flatCliR1G1StepCost w n_1 nAns_1 R₁ =
      160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) +
        2 * flatCliDispR1 R₁ := rfl
  let post₁F := fun o sn t qP qG wP => post₁ o sn t qP qG wP ∧ RAMDataFits w sn.data
  have hPostB4 : ∀ o sn tU qP qG wP, post₁F o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ wP ≤ wP1_0 := fun o sn tU qP qG wP hp =>
    let ⟨h1, h2, h3, _, h5⟩ := hPostB o sn tU qP qG wP hp.1; ⟨h1, h2, h3, h5⟩
  have hPostB_qG : ∀ o sn tU qP qG wP, post₁F o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0 := fun o sn tU qP qG wP hp =>
    let ⟨h1, h2, _, h4, h5⟩ := hPostB o sn tU qP qG wP hp.1; ⟨h1, h2, h4, h5⟩
  have hCallerLt : callerBase < (preRets ++ [hybEntryPC + 3 + 1 + 34] ++ postRets).length := by
    simp [E.hPreLen]
  have hRetTarget : (preRets ++ [hybEntryPC + 3 + 1 + 34] ++ postRets)[callerBase]'hCallerLt =
      hybEntryPC + 3 + 1 + 34 := by
    rw [List.getElem_append_left (by simp [E.hPreLen]), List.getElem_append_right (by rw [E.hPreLen])]
    simp [E.hPreLen]
  obtain ⟨hPR1Prim, hpSetCaller, hPHyb, hpHybBr, hPR1Idx⟩ := flatCliR1CoreEnv_primProgs E
  have hFuelNeS := E.hFuelNe
  let Inv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → FlatCliCfg r_A → Prop := fun tU qP qG wP c0 c1 st c_L =>
    R1Base phIdx.val (qFuelOf st) c0 c1 (snap2Of st) c_L ∧ ExtraInv tU qP qG wP c0 c1 st c_L
  refine relocCallUnit2A_exec_cps (Prim := MPrimGA ℓ Pt) (G := G₁) (spec_out := spec_out)
    (bPrim := mprimAnsBudget ℓ) (ansG := ansG1) (ansOut := ansOut) (clsP := clsP)
    (T₀ := T₁) (Q₀ := T₁) (Sp₀ := r1S) (maxTime := maxTime)
    (embFlatR1 hr₁) (embFlatR1_injective hr₁) (embFlatR1_ne_sys hr₁)
    fcBank1 r1B r1S unitR1PC r1QRouterPC exitR1PC faultPC p₁
    (qBufOK := flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) (post₀ := post₁F)
    Inv Rel_final RHS (by omega) (by omega) (by unfold Fits; omega) (by unfold Fits; omega)
    hPh.hR1SitesFit hPh.hProgR1
    (fun hI _ => ⟨hI.1.hZ, hI.1.hB1, by have := (hTmInv hI.2).2; clear * - this; omega⟩)
    (fun hI ⟨_, _, hT', hH'⟩ ht2 hq htc hFrR hFrM =>
      have htLe := (ramRunHaltsFlat_counters_le hNE1 hPostB4 hH').1
      ⟨flatCliR1BaseInv_step E.G_geom hI.1 htc hFrR hFrM,
       hExtraStep hI.2 (by omega) ht2 hq htc hFrR hFrM⟩)
    hRHS_det hRHS_rand
    (fun f tU qP qG wP cap0' cap1' st ptr len outBits c₀ c₀' c_ex hp0 hSW hPostF
      hpcE hALE hAPGe hAPEnd hUnpE hRegsE hMemE ⟨c_pre, ⟨hB, hEx⟩, htE, hqE, htcE, hmemE, hFrE⟩ => by
      have hG_ex : GlobalStateInv w c_ex := flatBankSz_mkGInv hPostF.2.2 hMemE
        ((hFrE _ (by fsp_fne) (by fsp_fne)).trans hB.hZ)
        ((hFrE _ (by fsp_fne) (by fsp_fne)).trans hB.hO)
        ((hFrE _ (by fsp_fne) (by fsp_fne)).trans hB.hW)
        (fun a ha => by rw [hmemE]; exact hB.hMF a ha) (by rw [htcE]; exact hB.hTc)
        (fun cls => by rw [hFrE _ (by fsp_fne) (by fsp_fne)]; exact hB.hCF cls)
      obtain ⟨htB, hqPB, _, _, _⟩ := hPostB _ _ _ _ _ _ hPostF.1
      exact hOnHalt ⟨f, tU, qP, qG, wP, cap0', cap1', st, ptr, len, outBits, c₀, c₀', c_pre, c_ex,
        hp0, hSW, hPostF.1, hPostF.2, htB, hqPB, hEx, hG_ex, hpcE,
        (hFrE _ (by fsp_fne) (by fsp_fne)).trans hB.hC0,
        (hFrE _ (by fsp_fne) (by fsp_fne)).trans hB.hC1,
        (hFrE _ (by fsp_fne) (by fsp_fne)).trans hB.hB1,
        (hFrE _ (by fsp_fne) (by fsp_fne)).trans hB.hB2,
        (hFrE _ (flatCtrl_ne_sys fuelIdx hFuelIdx 10 (by decide))
          (flatCtrl_ne_sys fuelIdx hFuelIdx 11 (by decide))).trans hB.hFl,
        hALE, hAPGe, hAPEnd, hUnpE, ⟨hRegsE, hMemE⟩,
        ⟨fun i => (hFrE _ (by fsp_fne) (by fsp_fne)).trans (hB.hR2 i),
         fun u hu => hmemE ▸ hB.hM2 u hu⟩, htE, hqE, hmemE, hFrE⟩)
    (fun f tU qP qG wP cap0' cap1' st c₀ c_q ptr len outR outLen k hk qSum rem
      hFitsC0 hSite hpcQ0 hTimeEq hPreT hQA hFitQ hDec hQBuf _ hIco _ hAnsAll
      hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hAOQ hRTQ hRegsQ hMemQ
      ⟨c_pre, ⟨hB, hEx⟩, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hResume => by
      have hG_q : GlobalStateInv w c_q := flatBankSz_mkGInv hFitsC0.2 hMemQ hZQ
        ((hFrQ _ (flatSys_notMem_qRegs 1 (by decide))).trans hB.hO)
        ((hFrQ _ (flatSys_notMem_qRegs 2 (by decide))).trans hB.hW)
        (fun a ha => by rw [hmemQ]; exact hB.hMF a ha) (by rw [htcQ]; exact hB.hTc)
        (fun cls => by rw [hFrQ _ (fsp_notMem5_cap cls)]; exact hB.hCF cls)
      cases qSum with
      | inl pq =>
          let inlSh := fun {a} ha => (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq a).2 ha
          by_cases hHi3 : r1InHi3 = true
          · have hCap0 := E.hHi3Zero hHi3; obtain ⟨a₀, ha₀⟩ := E.hShortNEMPrim pq
            obtain ⟨_, hqPLe₀, _, _⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 (hAnsAll a₀ (inlSh ha₀)).2.2.2.2.1
            simp only [Sum.isRight, Bool.false_eq_true, ↓reduceIte] at hqPLe₀; omega
          · have hF : r1InHi3 = false := Bool.eq_false_iff.2 hHi3; subst hF
            have hRawEq : unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) =
                BitCodec.encode (.inl pq : (spMG).Domain) := decode_flatR1QBufOK E.hLawMPrim E.hLawG1 hQBuf hDec
            have hQLenEq : c₀.data.regs len = (BitCodec.encode (.inl pq : (spMG).Domain)).length := by
              have h1 := unpackWords_length hw0 c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
              rw [hRawEq] at h1; exact h1.symm
            have hCnt : ∀ a (ha : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a),
                let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (spMG).Range q')
                (qNext c₀ ptr len outR outLen bits).time ≤ tR1_0 ∧ qP + 1 ≤ qP1_0 ∧ qG ≤ qG1_0 ∧
                wP + ((qNext c₀ ptr len outR outLen bits).time - c₀.time - 1) ≤ wP1_0 := fun a ha => by
              have hR := ramRunHaltsFlat_counters_le hNE1 hPostB4 (hAnsAll a (inlSh ha)).2.2.2.2.1
              simp only [relocQNextCfg, Sum.isRight, Bool.false_eq_true, ↓reduceIte] at hR ⊢
              exact ⟨hR.1, hR.2.1, hR.2.2.1, by have := hR.2.2.2; omega⟩
            obtain ⟨a₀, ha₀⟩ := E.hShortNEMPrim pq
            have hP0 := hAnsAll a₀ (inlSh ha₀); obtain ⟨htLe₀, hqPLe₀, _, hwPLe₀⟩ := hCnt a₀ ha₀
            obtain ⟨hFitQMP, hBankQMP, hAnsFit⟩ := E.hMPrimFit pq (by clear * - hqPLe₀ hqP1Le; omega)
            have hTmP := (hTmInv hEx).2
            have hMulP := mul_sub_succ_split (flatCliPrimStepCost1 callerBase R₁) qP1_0 qP hqPLe₀
            have hPhLt := phIdx.isLt
            rw [hRHS_mprim hpcQ0 hPreT hFitQ hDec fun a ha =>
              let hP := hAnsAll a (inlSh ha); ⟨hP.1, hP.2.1, hP.2.2.1⟩]
            intro hQB0 hQB1; obtain ⟨hCapPos, hQBNext⟩ := HE.hSimQB pq _ cap0' cap1' hQB0 hQB1
            obtain ⟨nextD, hSimD, hSpecD⟩ := flatR1MPrim_step (G₁ := G₁) (spec_out := spec_out)
              (maxTime := maxTime) HE E.G_geom E.hMode hCallerLt hRetTarget E.hCallerFit E.H
              E.hProgRouter hPR1Prim hpSetCaller hPHyb hpHybBr hPR1Idx phIdx rfl hPh.hR1DispAt
              pq rem c_q hG_q hpcQ ((hFrQ _ (fsp_notMem5_cap 0)).trans hB.hC0) hCapPos
              ((hFrQ _ (fsp_notMem5_fA _)).trans hB.hPh) hALQ
              (by dsimp only [flatCliR1Base, flatCliR1Sz] at hAPEnd ⊢; omega)
              (by rw [hUnpQ, hRawEq]; rfl) (by rw [hUnpQ]; exact hDec) hAOQ hRTQ hMemQ
              (flatOutR_lt_of_ico_cons hw0 hP0.2.2.2.1)
              (by rw [hQLenEq, mprim_inl_len_eq]; exact hFitQMP)
              (by rw [hQLenEq, mprim_inl_len_eq]; exact hBankQMP)
              (by dsimp only [relocQNextCfg] at hwPLe₀; clear * - htQ hTmP hMulP hCostP hwPLe₀; omega)
              (fun a ha => by
                obtain ⟨_, _, _, hwP1⟩ := hCnt a ha; obtain ⟨hFA1, hBA1⟩ := hAnsFit a ha
                dsimp only [relocQNextCfg] at hwP1
                exact ⟨by simpa [mprim_sigma_inl_eq] using hFA1,
                  by simpa [mprim_sigma_inl_eq] using hBA1, (hAnsAll a (inlSh ha)).2.2.2.1,
                  by clear * - htQ hTmP hMulP hCostP hwP1 hPhLt; omega⟩)
            rw [hSimD]; refine (CoupPure.refl _).bind fun ans _ hEq => ?_; subst hEq
            obtain ⟨hG_d, hpc_d, hOL_d, hRT_d, hC0_d, hPh_d, hMem1_d, hMemOut_d, hFrD, hQ_d, ht_d⟩ := hSpecD ans
            obtain ⟨ht1, hqP1, hqG1, hwP1⟩ := hCnt ans.1 ans.2; dsimp only [relocQNextCfg] at ht1 hwP1
            refine hResume ans.1 (inlSh ans.2) st (cap0' - 1) cap1' (nextD ans) hpc_d hOL_d hRT_d
              (fun i => (hFrD _ (isHubSavedReg_fA hrChain 0 _) (embFlatR1_ne_flatCtrl hr₁ i 0 (by decide))
                (embFlatR1_ne_flatCtrl hr₁ i 1 (by decide)) (embFlatR1_ne_hubCaller hr₁ i)).trans (hRegsQ i))
              hMem1_d (by have hDL := hPh.hR1DispLe; clear * - ht_d htQ hTmP hMulP hCostP hwP1 hPhLt hDL; omega)
              (fun c_after _ hMemA hQA' hTcA htA _ hFrA => by
                simp only [Sum.isRight, Bool.false_eq_true, ↓reduceIte]
                exact ⟨flatCliR1_mkBaseAfterMPrim hFuelNeS.1 hFuelNeS.2.1 hB hmemQ hFrQ hG_d hC0_d
                    hPh_d hMemOut_d hFrD hMemA hTcA hFrA,
                  hExtraMPrim rfl hEx htQ hqQ hmemQ hFrQ hMemOut_d hFrD hQ_d ht_d hMemA hQA'
                    (by have hDL := hPh.hR1DispLe; clear * - htA hDL; omega) hFrA (by clear * - ht1 hTimeEq; omega)
                    hqP1 hqG1 (by clear * - hwP1; omega)⟩)
              (hQBNext ans).1 (hQBNext ans).2
      | inr g1q =>
          let inrSh := fun {a} ha =>
            (shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := G₁) (mprimAnsBudget ℓ) ansG1 g1q a).2 ha
          obtain ⟨hKind1, hLenG1, hRawLen, hRawEq⟩ := decode_flatR1QBufOK E.hLawMPrim E.hLawG1 hQBuf hDec
          obtain ⟨a₁, ha₁⟩ := E.hShortNEG1 g1q; have hPA1 := hAnsAll a₁ (inrSh ha₁)
          obtain ⟨htA1, hqPA1, hqGA1, hwPA1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hPA1.2.2.2.2.1
          obtain ⟨_, _, hqGMaxA1, _⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB_qG hPA1.2.2.2.2.1
          simp only [relocQNextCfg, Sum.isRight, ↓reduceIte] at htA1 hqPA1 hqGA1 hwPA1 hqGMaxA1 hPA1
          have hUnpQCons : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
              true :: BitCodec.encode g1q := by rw [hUnpQ, hRawEq]; rfl
          have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by
            have : 1 ≤ wordsFor w (c_q.data.regs regALen) := by rw [hALQ, hRawLen, wordsFor_succ hw0]; exact Nat.succ_pos _
            omega
          obtain ⟨hFitF, hTmG⟩ := hTmInv hEx
          have hMulG := mul_sub_succ_split (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqGA1
          cases hQF : qFuelOf st with
          | zero =>
              have hFl0 := hB.hFl; rw [hQF] at hFl0
              obtain ⟨c_fz, eFz, hG_fz, hpc_fz, hmem_fz, hq_fz, ht_fz, hFr_fz⟩ :=
                flatR1GameQCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) E.G_geom
                  (flatCtrl_ne_sys fuelIdx hFuelIdx 16 (by decide)) E.hProgRouter (BitCodec.encode g1q) c_q
                  hG_q hpcQ hUnpQCons hAPtrLt ((hFrQ _ (fsp_notMem5_fA _)).trans hFl0)
                  (by clear * - htQ hTmG hMulG hGDef; omega)
              rw [eFz]
              exact hOnG1Zero hQF hpcQ0 hPreT hFitQ hDec hqPA1 hqGA1 (hQF ▸ hB) hEx htQ hqQ hmemQ
                hFrQ hG_fz hpc_fz hmem_fz hq_fz ht_fz hFr_fz
          | succ qF' =>
              have hFlS := hB.hFl; rw [hQF] at hFlS hFitF
              have hLenSlot : wordsFor w (c_q.data.regs regALen) ≤ slotWords := by
                rw [hALQ, hRawLen]; exact (wordsFor_mono w (n₂ := n_1 + nAns_1 + 2) (by omega)).trans E.hSlotG1
              obtain ⟨c_rq, eRq, hG_rq, hpc_rq, hF_rq, hSO_rq, hSR_rq, hSL_rq, hPh2_rq, hmem_rq,
                  hq_rq, ht_rq, hFrRq⟩ :=
                flatR1GameQCode_exec_pos_at (spec := spec_out) (maxTime := maxTime) (fuel := qF')
                  E.G_geom (fun k hk => flatCtrl_ne_sys fuelIdx hFuelIdx k hk)
                  ⟨flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.2.1,
                   flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.2.2.1,
                   flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.2.2.2.1,
                   flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.2.2.2.2⟩
                  E.hProgRouter (BitCodec.encode g1q) c_q hG_q hpcQ
                  ((hFrQ _ (fsp_notMem5_fA _)).trans hFlS) (by unfold Fits at hFitF ⊢; omega) hFit1 hUnpQCons
                  (by have hDisj := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
                      have : flatSlot w slotWords 2 = 3 * bankSz w + 2 * slotWords := by unfold flatSlot; omega
                      rcases hDisj with h | h <;> [left; right] <;> omega)
                  (by omega) hLenSlot
                  (le_trans (Nat.add_le_add_left (wordsFor_mono w hLenG1) 1) E.hBankG1)
                  (by rw [hALQ, hRawLen]; have hF := E.hFitG1; unfold Fits at hF ⊢; omega)
                  (by have := Nat.div_le_div_right (c := w) hLenG1; clear * - htQ hTmG hMulG hGDef hLenG1 this; omega)
              rw [eRq]
              refine hOnG1Pos ⟨f, tU, qP, qG, wP, cap0', cap1', qF', k, st, c₀, c_pre, c_q, c_rq,
                ptr, len, outR, outLen, g1q, rem, hQF, hFitsC0, ⟨hk, hSite⟩, hpcQ0, hTimeEq,
                hPreT, hQA, hFitQ, hIco, hDec, hKind1, hLenG1, hRawLen, by omega, hqPA1, hqGA1,
                hqGMaxA1, hwPA1, fun a ha => hAnsAll a (inrSh ha),
                hQF ▸ hB, hEx, htQ, hqQ, hmemQ, hRegsQ, hMemQ, hFrQ, hG_rq, hpc_rq, hF_rq,
                by rw [hSO_rq, hAOQ]; simp only [flatOutR_lt_of_ico_cons hw0 hPA1.2.2.2.1, ↓reduceIte],
                hSR_rq.trans hRTQ, hSL_rq, hPh2_rq, hmem_rq, hq_rq, ht_rq, hFrRq⟩ fun R => by
                have hPairFull : BitCodec.encode (⟨.inr g1q, R.ans₁⟩ : Σ q', (spMG).Range q') =
                    (true :: BitCodec.encode g1q) ++ R.respBits := by rw [r1_sigma_inr_eq, R.hPairEnc]; rfl
                obtain ⟨c_gr, eRet, hG_ret, hpc_ret, hOL_ret, hRT_ret, hMem1_ret, hMemOut1_ret,
                    hq_ret, ht_ret, hFr_ret⟩ :=
                  flatR1GameRet_bankStep_at (spec := spec_out) (maxTime := maxTime) (r1InHi3 := r1InHi3)
                    E.G_geom E.hProgGameRet phIdx hPh.hR1DispAt R.c_rt hPairFull
                    (by rw [hPairFull]; simp) R.hGRt R.hpcRt R.hPhRt R.hSORt R.hSRRt R.hSLRt R.hALRt
                    R.hRawQRt R.hRespRt R.hR1Rt.2 (hAnsAll R.ans₁ (inrSh R.hSh1)).2.2.2.1
                    ((wordsFor_mono w (n₂ := n_1 + nAns_1 + 2)
                      (by simp; have := le_trans R.hRespLen (E.hAnsG1Le g1q hLenG1); omega)).trans E.hSlotG1)
                    R.hAPGeRt R.hAPEndRt
                    (by simp; have := le_trans R.hRespLen (E.hAnsG1Le g1q hLenG1); have hF := E.hFitG1; unfold Fits at hF ⊢; omega)
                    (by simp; have := R.hTmRt; dsimp only at this; clear * - this; omega)
                rw [eRet]
                refine hResume R.ans₁ (inrSh R.hSh1) R.st' R.cap0'' R.cap1'' c_gr hpc_ret hOL_ret hRT_ret
                  (fun i => (hFr_ret _ (flatFA_notMem_gameRet _)).trans (R.hR1Rt.1 i)) hMem1_ret
                  (by simp at ht_ret; have := R.hTmRt; dsimp only at this
                      have hDL := hPh.hR1DispLe; clear * - ht_ret this hDL; omega)
                  fun c_after _ hMemA hQA' hTcA htA _ hFrA => by
                    simp only [Sum.isRight, ↓reduceIte]
                    have hDisjR2 := flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3
                    exact ⟨flatCliR1BaseInv_of_disp hG_ret
                        ((hFr_ret _ (flatCap_notMem_gameRet 0)).trans R.hC0Rt)
                        ((hFr_ret _ (flatCap_notMem_gameRet 1)).trans R.hC1Rt)
                        ((hFr_ret _ (flatFA_notMem_gameRet _)).trans R.hB1Rt)
                        ((hFr_ret _ (flatFA_notMem_gameRet _)).trans R.hB2Rt)
                        ((hFr_ret _ (flatFA_notMem_gameRet _)).trans R.hPhRt)
                        ((hFr_ret _ (flatFA_notMem_gameRet _)).trans R.hFlRt)
                        (fun i => (hFr_ret _ (flatFA_notMem_gameRet _)).trans (R.hR2Rt.1 i))
                        (fun u hu => by
                          rw [hMemA, hMemOut1_ret (2 * bankSz w + u)
                            (hDisjR2.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
                          exact R.hR2Rt.2 u hu) hMemA hTcA hFrA,
                      R.hExtraAfter c_gr c_after hMemA hMemOut1_ret (hQA'.trans hq_ret)
                        (by dsimp only; simp at ht_ret; have hDL := hPh.hR1DispLe; clear * - htA ht_ret hDL; omega)
                        hFr_ret hFrA⟩)
    fuel qP_init qG_init wP_init cap0 cap1 st₀ c₀ c_in
    hFitsC0 (ramRunHaltsFlat_with_dataFits hFitsC0 hHR1) hCR1 hpcIn hR1In hMem1In ⟨hBaseIn, hExtraIn⟩
end CliR1Helpers
/-! ## §2. Unified Adversary Loop Engine (`flatCliAdvLoop_exec_gen`) -/
section CliAdvLoopGen
variable {ιG0 : Type} {G₀ : OracleSpec ιG0}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  {σ : Type} {r_A r₁ K₀ w slotWords T_A Q_A Sp_A n_A advQBridgePC advHaltPC : ℕ} {r1InHi3 : Bool}
  {ans_A : G₀.Domain → ℕ} {p_A : RAMProgram r_A} {kindOf0 : G₀.Domain → Fin K₀}
  {qFAOf : σ → ℕ} {snap1Of : σ → RAMSnapshot r₁}
  {ExtraInv : σ → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A → FlatCliCfg r_A → Prop}
local notation "advL" => flatCliAdvLim w r1InHi3
local notation "r1B" => flatCliR1Base w slotWords r1InHi3
local notation "r1S" => flatCliR1Sz w slotWords r1InHi3
omit [BitCodec (Σ q : G₀.Domain, G₀.Range q)] in
private theorem flatAdvQBridge_exec_pos_r1 {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r₀ maxTime basePC fuelZeroPC fuel : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} (G_geom : BankGeom w slotWords)
    (hProgQB : ProgAt p basePC (flatAdvQBridgeCode w slotWords r1B 1 basePC fuelZeroPC fcFuel1A fcR1SavePh))
    {c_A : RAMCfg r_A} {ptr len outR : Fin r_A} {k : ℕ} {gq : G₀.Domain}
    {snap : RAMSnapshot r₀} {c₀ : RAMCfg r₀} {c_L c_q : FlatCliCfg r_A}
    (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hGQ : GlobalStateInv w c_q) (hpcQ : c_q.pc = basePC) (hmemQ : c_q.data.mem = c_L.data.mem)
    (hAPQ : c_q.data.regs regAPtr = c_A.data.regs ptr) (hALQ : c_q.data.regs regALen = c_A.data.regs len)
    (hAOQ : c_q.data.regs regAOut = c_A.data.regs outR) (hRTQ : c_q.data.regs regRetIdx = k)
    (hFrQ : ∀ rg, rg ∉ (Adv4Regs : List _) → c_q.data.regs rg = c_L.data.regs rg)
    (hUnpLQ : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq)
    (hLenEqG : c_A.data.regs len = (BitCodec.encode gq).length)
    (hFuelL : c_L.data.regs fcFuel1A = fuel + 1) (hFitFuel : Fits w fuel) (hFit1 : Fits w 1)
    (hSrcEnd : c_A.data.regs ptr + wordsFor w (c_A.data.regs len) ≤ advL)
    (hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords)
    (hQLenBank : 1 + wordsFor w (c_A.data.regs len) ≤ r1S) (hFitQLen : Fits w (c_A.data.regs len))
    (hMemSnap : ∀ u < r1S, c_L.data.mem (r1B + u) = snap.data.mem u)
    (hTime : c_q.time + (42 * c_A.data.regs len + 17) ≤ maxTime) :
    ∃ c_br : FlatCliCfg r_A,
      ramExec (spec := spec_out) w p maxTime c_q = ramExec (spec := spec_out) w p maxTime c_br ∧
      GlobalStateInv w c_br ∧ c_br.pc = basePC + 56 ∧ c_br.data.regs fcFuel1A = fuel ∧
      c_br.data.regs fcAdvSaveOut = c_A.data.regs outR ∧ c_br.data.regs fcAdvSaveRet = k ∧
      c_br.data.regs fcAdvSaveQLen = c_A.data.regs len ∧ c_br.data.regs fcR1SavePh = 1 ∧
      c₀.data.regs = snap.data.regs ∧
      (∀ u < r1S, c_br.data.mem (r1B + u) = c₀.data.mem u) ∧
      (∀ a, (a < r1B ∨ r1B + r1S ≤ a) →
        (a < flatSlot w slotWords 0 ∨ flatSlot w slotWords 0 + slotWords ≤ a) →
        c_br.data.mem a = c_L.data.mem a) ∧
      unpackWords w c_br.data.mem (flatSlot w slotWords 0) (c_A.data.regs len) = BitCodec.encode gq ∧
      c_br.queries = c_q.queries ∧ c_br.time ≤ c_q.time + (42 * c_A.data.regs len + 17) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        (∀ k (hk : k < 22), k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 9 → rg ≠ sysReg k hk) →
        rg ≠ fcFuel1A → rg ≠ fcR1SavePh → rg ≠ fcAdvSaveOut → rg ≠ fcAdvSaveRet →
        rg ≠ fcAdvSaveQLen → c_br.data.regs rg = c_L.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hAdvTwo := flatCliAdvLim_le_two w r1InHi3
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  have hDstDisj : flatSlot w slotWords 0 + slotWords ≤ r1B ∨ r1B + r1S ≤ flatSlot w slotWords 0 := by
    have hD := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
    have : flatSlot w slotWords 0 = 3 * bankSz w := by unfold flatSlot; omega
    rcases hD with h | h <;> [right; left] <;> omega
  obtain ⟨c_br, eBr, hGBr, hpcBr, hFuelBr, hSOBr, hSRBr, hSLBr, hPhBr, hmemBr, hqBr, htBr, hFrBr⟩ :=
    flatAdvQBridgeCode_exec_pos_bank (spec := spec_out) (maxTime := maxTime) (fuel := fuel)
      (dstSz := r1S) (advEnd := advL) G_geom (by omega)
      (flatCtrl_ne_sys 7 (by decide)) ⟨by fsp_fne, by fsp_fne, by fsp_fne⟩
      (flatCtrl_ne_sys 16 (by decide)) ⟨by fsp_fne, by fsp_fne, by fsp_fne⟩ (by fsp_fne)
      hR1End hDstDisj hProgQB c_q hGQ hpcQ ((hFrQ _ (flatFA_notMem_adv4 _)).trans hFuelL)
      hFitFuel hFit1 (by rw [hAPQ, hALQ]; exact hSrcEnd) (hALQ ▸ hQLenSlot) (hALQ ▸ hQLenBank)
      (hALQ ▸ hFitQLen) (hALQ ▸ hTime)
  rw [show unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      BitCodec.encode gq by rw [hmemQ, hAPQ, hALQ]; exact hUnpLQ] at hmemBr
  obtain ⟨_, _, _, hRegsC0, hMemC0⟩ := flatRamLoad_props hLoad
  have hLenB : 1 + wordsFor w (BitCodec.encode gq).length ≤ r1S := hLenEqG ▸ hQLenBank
  have hLenS : wordsFor w (BitCodec.encode gq).length ≤ slotWords := hLenEqG ▸ hQLenSlot
  refine ⟨c_br, eBr, hGBr, hpcBr, hFuelBr, hSOBr.trans hAOQ, hSRBr.trans hRTQ, hSLBr.trans hALQ, hPhBr,
    hRegsC0, fun u hu => by
      rw [hmemBr, hMemC0]; let ws0 := (BitCodec.encode gq).length :: packBits w (BitCodec.encode gq)
      by_cases hIn : u < ws0.length
      · simpa [Nat.zero_add] using (writeWords_in _ r1B ws0 u hIn).trans (writeWords_in snap.data.mem 0 ws0 u hIn).symm
      · rw [writeWords_out _ r1B ws0 _ (Or.inr (by omega)),
          writeWords_out _ (flatSlot w slotWords 0) _ _
            (by rw [packBits_length hw0]; rcases hDstDisj with h | h <;> [right; left] <;> omega),
          hmemQ, hMemSnap u hu, writeWords_out _ 0 ws0 u (Or.inr (by omega))],
    fun a hDst hS0 => by
      rw [hmemBr,
        writeWords_out _ r1B _ a (by simp only [List.length_cons, packBits_length hw0]; rcases hDst with h | h <;> [left; right] <;> omega),
        writeWords_out _ (flatSlot w slotWords 0) _ a (by simp only [packBits_length hw0]; rcases hS0 with h | h <;> [left; right] <;> omega), hmemQ],
    by rw [hLenEqG]
       refine (unpackWords_congr w (flatSlot w slotWords 0) _ fun j hj => by
         rw [hmemBr]; exact writeWords_out _ r1B _ _ (by simp only [List.length_cons, packBits_length hw0]; rcases hDstDisj with h | h <;> [left; right] <;> omega)).trans
         (unpackWords_writeWords_packBits hw0 c_q.data.mem _ _),
    hqBr, hALQ ▸ htBr, fun rg hS h7 h16 h10 h11 h12 => by
      have hs : ∀ k (hk : k < 22 := by decide) (_ : k ≠ 6 := by decide) (_ : k ≠ 7 := by decide)
          (_ : k ≠ 8 := by decide) (_ : k ≠ 9 := by decide), rg ≠ sysReg k hk := hS
      exact (hFrBr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨h7, h10, h11, h12, h16, hs 14, hs 15, hs 3, hs 20, hs 19, hs 16, hs 17, hs 18⟩)).trans
        (hFrQ rg (by simp only [Adv4Regs, List.mem_cons, List.not_mem_nil, or_false, not_or]
                     exact ⟨hs 10, hs 11, hs 12, hs 13⟩))⟩
/-- Bundled halt/fuel-zero exit state passed to `hOnFin` in `flatCliAdvLoop_exec_gen`. -/
structure FlatCliAdvFinCtx (G₀ : OracleSpec ιG0)
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    (r_A r₁ K₀ w slotWords T_A advHaltPC : ℕ) (r1InHi3 : Bool) (p_A : RAMProgram r_A)
    (qFAOf : σ → ℕ) (snap1Of : σ → RAMSnapshot r₁)
    (ExtraInv : σ → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A → FlatCliCfg r_A → Prop) where
  (f cap0 cap1 : ℕ)
  s : σ
  rem₀ : Fin K₀ → ℕ
  c_A : RAMCfg r_A
  (c_L c_prev c_fin : FlatCliCfg r_A)
  b : Bool
  c₀_fin : RAMCfg r₁
  hE : ExtraInv s rem₀ cap0 cap1 c_A c_L
  hLoadFin : ramLoad w (snap1Of s) [b] = some c₀_fin
  hGFin : GlobalStateInv w c_fin
  hpcFin : c_fin.pc = advHaltPC + 12
  hPhFin : c_fin.data.regs fcR1SavePh = 2
  hMemP : c_prev.data.mem = c_L.data.mem
  hqP : c_prev.queries = c_L.queries
  hFrP : ∀ rg, rg ∉ (Adv4Regs : List _) → c_prev.data.regs rg = c_L.data.regs rg
  hC0Regs : c₀_fin.data.regs = (snap1Of s).data.regs
  hMem1Fin : ∀ u < flatCliR1Sz w slotWords r1InHi3,
    c_fin.data.mem (flatCliR1Base w slotWords r1InHi3 + u) = c₀_fin.data.mem u
  hMemOutFin : ∀ a, a < flatCliR1Base w slotWords r1InHi3 ∨
      flatCliR1Base w slotWords r1InHi3 + 2 ≤ a → c_fin.data.mem a = c_prev.data.mem a
  hFrFin : ∀ rg, rg ∉ ([fcBit1, regBank, regTmp1, fcR1SavePh] : List _) →
    c_fin.data.regs rg = c_prev.data.regs rg
  hqFin : c_fin.queries = c_prev.queries
  htFin : c_fin.time ≤ c_L.time + 32
  hSrc : (∃ ptr len outBits c_A', p_A[c_A.pc]? = some (.halt ptr len) ∧
      ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A = pure (RAMStep.halt outBits c_A') ∧
      b = decodeOrDefault false outBits) ∨
    (∃ ptr len outR outLen g0q remQ, qFAOf s = 0 ∧ b = false ∧
      p_A[c_A.pc]? = some (.query ptr len outR outLen) ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A ∧
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∧
      BitCodec.decode (α := G₀.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (g0q, remQ))
local notation "AdvFinCtx" =>
  FlatCliAdvFinCtx G₀ r_A r₁ K₀ w slotWords T_A advHaltPC r1InHi3 p_A qFAOf snap1Of ExtraInv
theorem FlatCliAdvFinCtx.frCap (F : AdvFinCtx) (cls : Fin 4) :
    F.c_fin.data.regs (capReg cls) = F.c_L.data.regs (capReg cls) :=
  (F.hFrFin _ (by fsp_fne)).trans (F.hFrP _ (by fsp_fne))
theorem FlatCliAdvFinCtx.frCtrl (F : AdvFinCtx) (ci : ℕ) (hci : ci < 32 := by decide)
    (h4 : ci ≠ 4 := by decide) (h16 : ci ≠ 16 := by decide) :
    F.c_fin.data.regs (flatCtrl ci hci) = F.c_L.data.regs (flatCtrl ci hci) :=
  (F.hFrFin _ (flatCtrl_notMem_advHalt 4 16 ci (by decide) (by decide) hci h4 h16)).trans
    (F.hFrP _ (flatFA_notMem_adv4 _))
theorem FlatCliAdvFinCtx.frFR (F : AdvFinCtx) (i : Fin rChain) :
    F.c_fin.data.regs (fR i) = F.c_L.data.regs (fR i) :=
  (F.hFrFin _ (by fsp_fne)).trans (F.hFrP _ (by fsp_fne))
/-- Bundled positive-fuel `G₀` query state passed to `hOnHandle` in `flatCliAdvLoop_exec_gen`. -/
structure FlatCliAdvHandleCtx (G₀ : OracleSpec ιG0)
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    (r_A r₁ K₀ w slotWords T_A Q_A Sp_A n_A advQBridgePC : ℕ) (r1InHi3 : Bool)
    (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A) (kindOf0 : G₀.Domain → Fin K₀)
    (qFAOf : σ → ℕ) (snap1Of : σ → RAMSnapshot r₁)
    (ExtraInv : σ → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A → FlatCliCfg r_A → Prop) where
  (f qFA' cap0 cap1 k : ℕ)
  s : σ
  rem₀ : Fin K₀ → ℕ
  c_A : RAMCfg r_A
  (c_L c_br : FlatCliCfg r_A)
  (ptr len outR outLen : Fin r_A)
  g0q : G₀.Domain
  remQ : List Bool
  c₀_h : RAMCfg r₁
  hQF : qFAOf s = qFA' + 1
  hFitsA : RAMDataFits w c_A.data
  hE : ExtraInv s rem₀ cap0 cap1 c_A c_L
  hGL : GlobalStateInv w c_L
  hpQ : p_A[c_A.pc]? = some (.query ptr len outR outLen)
  hSiteEx : ∃ hk : k < (advQuerySitesAux 0 p_A).length,
    (advQuerySitesAux 0 p_A)[k]'hk = (c_A.pc, ptr, len, outR, outLen)
  hQA1 : c_A.queries + 1 ≤ Q_A
  hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A
  hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len))
  hIcoQ : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
    x < flatCliAdvLim w r1InHi3
  hDecQ : BitCodec.decode (α := G₀.Domain)
    (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (g0q, remQ)
  hLenLeA : (BitCodec.encode g0q).length ≤ n_A
  hLenEqG : c_A.data.regs len = (BitCodec.encode g0q).length
  hRemPos0 : 0 < rem₀ (kindOf0 g0q)
  hAnsFull : ∀ (a : G₀.Range g0q), ShortAnsAt G₀ ans_A g0q a →
    let bits := BitCodec.encode (⟨g0q, a⟩ : Σ q', G₀.Range q')
    let c_A' := relocQNextCfg w c_A ptr len outR outLen bits
    Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧ c_A'.time ≤ T_A ∧
    (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + (packBits w bits).length),
      x < flatCliAdvLim w r1InHi3) ∧
    ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < flatCliAdvLim w r1InHi3)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) f c_A' ∧
    ramCanonQueriesWhere G₀ w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q) p_A T_A ans_A f c_A' ∧
    RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 f
      (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) c_A'
  hLoadH : ramLoad w (snap1Of s) (BitCodec.encode g0q) = some c₀_h
  hGBr : GlobalStateInv w c_br
  hpcBr : c_br.pc = advQBridgePC + 56
  hFABr : c_br.data.regs fcFuel1A = qFA'
  hSOBr : c_br.data.regs fcAdvSaveOut = c_A.data.regs outR
  hSRBr : c_br.data.regs fcAdvSaveRet = k
  hSLBr : c_br.data.regs fcAdvSaveQLen = c_A.data.regs len
  hPh1Br : c_br.data.regs fcR1SavePh = 1
  hRegsC0H : c₀_h.data.regs = (snap1Of s).data.regs
  hMem1Br : ∀ u < flatCliR1Sz w slotWords r1InHi3,
    c_br.data.mem (flatCliR1Base w slotWords r1InHi3 + u) = c₀_h.data.mem u
  hMemBrOut : ∀ a, (a < flatCliR1Base w slotWords r1InHi3 ∨
      flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3 ≤ a) →
    (a < flatSlot w slotWords 0 ∨ flatSlot w slotWords 0 + slotWords ≤ a) →
    c_br.data.mem a = c_L.data.mem a
  hSlot0Br : unpackWords w c_br.data.mem (flatSlot w slotWords 0) (c_A.data.regs len) =
    BitCodec.encode g0q
  hqBr : c_br.queries = c_L.queries
  htBr : c_br.time ≤ c_L.time + (42 * c_A.data.regs len + 23)
  hFrBr : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
    (∀ k (hk : k < 22), k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 9 → rg ≠ sysReg k hk) →
    rg ≠ fcFuel1A → rg ≠ fcR1SavePh → rg ≠ fcAdvSaveOut → rg ≠ fcAdvSaveRet →
    rg ≠ fcAdvSaveQLen → c_br.data.regs rg = c_L.data.regs rg
  hAdvL : ∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j
  hMem0 : ∀ u < flatCliAdvLim w r1InHi3, c_L.data.mem u = c_A.data.mem u
local notation "AdvHndCtx" =>
  FlatCliAdvHandleCtx G₀ r_A r₁ K₀ w slotWords T_A Q_A Sp_A n_A advQBridgePC r1InHi3
    ans_A p_A kindOf0 qFAOf snap1Of ExtraInv
theorem FlatCliAdvHandleCtx.frCtrl (H : AdvHndCtx) (ci : ℕ) (hci : ci < 32 := by decide)
    (h7 : ci ≠ 7 := by decide) (h16 : ci ≠ 16 := by decide) (h10 : ci ≠ 10 := by decide)
    (h11 : ci ≠ 11 := by decide) (h12 : ci ≠ 12 := by decide) :
    H.c_br.data.regs (flatCtrl ci hci) = H.c_L.data.regs (flatCtrl ci hci) :=
  H.hFrBr _ (fun k hk _ _ _ _ => flatCtrl_ne_sys ci hci k hk)
    (flatCtrl_ne_flatCtrl hci (by decide) h7) (flatCtrl_ne_flatCtrl hci (by decide) h16)
    (flatCtrl_ne_flatCtrl hci (by decide) h10) (flatCtrl_ne_flatCtrl hci (by decide) h11)
    (flatCtrl_ne_flatCtrl hci (by decide) h12)
theorem FlatCliAdvHandleCtx.frCap (H : AdvHndCtx) (cls : Fin 4) :
    H.c_br.data.regs (capReg cls) = H.c_L.data.regs (capReg cls) :=
  H.hFrBr _ (fun _ _ h6 h7 h8 h9 => capReg_ne_sys cls h6 h7 h8 h9)
    (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne)
theorem FlatCliAdvHandleCtx.frAdv (H : AdvHndCtx) (j : Fin r_A) :
    H.c_br.data.regs (fAAdv j) = H.c_A.data.regs j :=
  (H.hFrBr _ (fun k hk _ _ _ _ => fAAdv_ne_sysReg j k hk)
    (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne)).trans (H.hAdvL j)
theorem FlatCliAdvHandleCtx.frFR (H : AdvHndCtx) (i : Fin rChain) :
    H.c_br.data.regs (fR i) = H.c_L.data.regs (fR i) :=
  H.hFrBr _ (fun k hk _ _ _ _ => (sysReg_ne_fR k hk i).symm)
    (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne)
theorem FlatCliAdvHandleCtx.r1r2Frame {r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256} {d₂ : RAMData r₂}
    (H : AdvHndCtx) (hR1 : FlatR1BAt r1B r1S hr₁ (snap1Of H.s).data H.c_L)
    (hR2 : FlatR2B w hr₂ d₂ H.c_L) :
    FlatR1BAt r1B r1S hr₁ H.c₀_h.data H.c_br ∧ FlatR2B w hr₂ d₂ H.c_br :=
  ⟨⟨fun i => ((H.hFrBr _ (fun k hk _ _ _ _ => embFlatR1_ne_sys hr₁ i k hk)
      (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne)).trans (hR1.1 i)).trans
      (congrFun H.hRegsC0H.symm i), H.hMem1Br⟩,
   ⟨fun i => (H.hFrBr _ (fun k hk _ _ _ _ => embFlatR2_ne_sys hr₂ i k hk)
      (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne)).trans (hR2.1 i),
    fun u hu => (H.hMemBrOut _ ((flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3).elim
      (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inl (by have := flatSlot_ge_three_bank w slotWords 0; omega))).trans (hR2.2 u hu)⟩⟩
theorem FlatCliAdvHandleCtx.mem0Br (H : AdvHndCtx) {u : ℕ} (hu : u < advL) :
    H.c_br.data.mem u = H.c_A.data.mem u :=
  (H.hMemBrOut u (Or.inl (by have := flatCliAdvLim_le_r1Base w slotWords r1InHi3; omega))
    (Or.inl (by have := flatCliAdvLim_le_two w r1InHi3
                have := flatSlot_ge_three_bank w slotWords 0; omega))).trans (H.hMem0 u hu)
/-- Bundled `G₀` return state passed to the continuation in `hOnHandle`. -/
structure FlatCliAdvRetCtx (advQRetPC maxTime : ℕ) (H : AdvHndCtx) where
  ans₀ : G₀.Range H.g0q
  respBits : List Bool
  s' : σ
  (cap0' cap1' : ℕ)
  c_ex : FlatCliCfg r_A
  hSh0 : ShortAnsAt G₀ ans_A H.g0q ans₀
  hPairEnc : BitCodec.encode (⟨H.g0q, ans₀⟩ : Σ q', G₀.Range q') =
    BitCodec.encode H.g0q ++ respBits
  hGEx : GlobalStateInv w c_ex
  hpcEx : c_ex.pc = advQRetPC
  hSOEx : c_ex.data.regs fcAdvSaveOut = H.c_A.data.regs H.outR
  hSREx : c_ex.data.regs fcAdvSaveRet = H.k
  hSLEx : c_ex.data.regs fcAdvSaveQLen = (BitCodec.encode H.g0q).length
  hALEx : c_ex.data.regs regALen = respBits.length
  hAPGeEx : advL ≤ c_ex.data.regs regAPtr
  hAPEndEx : c_ex.data.regs regAPtr + wordsFor w respBits.length ≤ 4 * bankSz w
  hSlot0Ex : unpackWords w c_ex.data.mem (flatSlot w slotWords 0) (BitCodec.encode H.g0q).length =
    BitCodec.encode H.g0q
  hRespEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) respBits.length = respBits
  hAdvEx : ∀ j : Fin r_A, c_ex.data.regs (fAAdv j) = H.c_A.data.regs j
  hMem0Ex : ∀ u < advL, c_ex.data.mem u = H.c_A.data.mem u
  hTmEx : c_ex.time + (21 * ((BitCodec.encode H.g0q).length + respBits.length) + 12) +
    (2 * advDispFuel (advQuerySitesAux 0 p_A).length + 2) ≤ maxTime
  hExtraNext : ∀ c_next : FlatCliCfg r_A,
    (∀ a, advL ≤ a → c_next.data.mem a = c_ex.data.mem a) →
    (∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv H.outLen] : List _) →
      c_next.data.regs rg = c_ex.data.regs rg) →
    c_next.queries = c_ex.queries →
    c_next.time ≤ c_ex.time + (21 * ((BitCodec.encode H.g0q).length + respBits.length) + 12) +
      (2 * advDispFuel (advQuerySitesAux 0 p_A).length + 2) →
    ExtraInv s' (Function.update H.rem₀ (kindOf0 H.g0q) (H.rem₀ (kindOf0 H.g0q) - 1)) cap0' cap1'
      (relocQNextCfg w H.c_A H.ptr H.len H.outR H.outLen
        (BitCodec.encode (⟨H.g0q, ans₀⟩ : Σ q', G₀.Range q'))) c_next
section CliAdvLoopExec
variable {ιOut : Type} {spec_out : OracleSpec ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {β : Type} {nAns_A maxTime advBasePC advQRetPC faultPC : ℕ}
  {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
  {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
local notation "OOut" => OracleComp (unifSpec + specAnsAt spec_out ansOut)
local notation "execQ" c:max =>
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)
local notation "CQB" R:max c0:max c1:max l:max r:max =>
  CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) R c0 c1 l r
/-- Unified adversary loop engine shared by Stage 1 and Stage 2 (`FlatSessionPrologueCli1C`),
parametric in `r1InHi3 : Bool`. -/
theorem flatCliAdvLoop_exec_gen
    (G_geom : BankGeom w slotWords) (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hLawG0 : LawfulBitCodec G₀.Domain)
    (hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hGameQ0Pos : ∀ g0q : G₀.Domain, 0 < (BitCodec.encode g0q).length)
    (hSlotQA : wordsFor w (n_A + nAns_A + 1) ≤ slotWords)
    (hBankQA : 1 + wordsFor w n_A ≤ r1S) (hFitQA : Fits w (n_A + nAns_A + 1))
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A))
    (hProgQB : ProgAt p advQBridgePC
      (flatAdvQBridgeCode w slotWords r1B 1 advQBridgePC (advHaltPC + 6) fcFuel1A fcR1SavePh))
    (hProgQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)))
    (hProgAdvHalt : ProgAt p advHaltPC (flatAdvHaltCode r1B 2 advHaltPC fcBit1 fcR1SavePh))
    (Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop)
    (qFAOf : σ → ℕ) (snap1Of : σ → RAMSnapshot r₁)
    (ExtraInv : σ → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A → FlatCliCfg r_A → Prop)
    (RHS : ℕ → RAMCfg r_A → σ → OOut β)
    (hTmInv : ∀ {s rem₀ cap0 cap1 c_A c_L}, ExtraInv s rem₀ cap0 cap1 c_A c_L →
      c_L.time + (T_A - c_A.time) + flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) + 36 ≤ maxTime)
    (hExtraStep : ∀ {s rem₀ cap0 cap1 c_A} {c_A' : RAMCfg r_A} {c_L c_L' : FlatCliCfg r_A},
      ExtraInv s rem₀ cap0 cap1 c_A c_L →
      c_A.time ≤ c_A'.time → c_A'.time ≤ T_A → c_A'.queries = c_A.queries →
      (∀ rg, (∀ j : Fin r_A, rg ≠ fAAdv j) → c_L'.data.regs rg = c_L.data.regs rg) →
      (∀ a, advL ≤ a → c_L'.data.mem a = c_L.data.mem a) →
      c_L'.queries = c_L.queries → c_L'.time ≤ c_L.time + (c_A'.time - c_A.time) →
      ExtraInv s rem₀ cap0 cap1 c_A' c_L')
    (hRHS_det : ∀ {f c_A c_A' s},
      (∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen)) →
      ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A = pure (RAMStep.next c_A') →
      RHS (f + 1) c_A s = RHS f c_A' s)
    (hRHS_rand : ∀ {f bnd c_A s} {c_A_next : Fin (bnd + 1) → RAMCfg r_A} {d rs : Fin r_A},
      p_A[c_A.pc]? = some (.rand d rs) → bnd = c_A.data.regs rs →
      ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A =
        ((OracleSpec.query (spec := unifSpec + G₀) (.inl bnd) :
            OracleComp (unifSpec + G₀) (Fin (bnd + 1))) >>= fun v => pure (.next (c_A_next v))) →
      RHS (f + 1) c_A s =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl bnd) :
            OOut (Fin (bnd + 1))) >>= fun v => RHS f (c_A_next v) s))
    (hExtraProps : ∀ {s rem₀ cap0 cap1 c_A c_L}, ExtraInv s rem₀ cap0 cap1 c_A c_L →
      c_L.data.regs fcFuel1A = qFAOf s ∧ Fits w (qFAOf s) ∧
      ∀ u < r1S, c_L.data.mem (r1B + u) = (snap1Of s).data.mem u)
    (hOnFin : ∀ (F : FlatCliAdvFinCtx G₀ r_A r₁ K₀ w slotWords T_A advHaltPC r1InHi3
          p_A qFAOf snap1Of ExtraInv),
      CQB Rel_final F.cap0 F.cap1 (execQ F.c_fin) (RHS (F.f + 1) F.c_A F.s))
    (hOnHandle : ∀ (H : FlatCliAdvHandleCtx G₀ r_A r₁ K₀ w slotWords T_A Q_A Sp_A n_A advQBridgePC
          r1InHi3 ans_A p_A kindOf0 qFAOf snap1Of ExtraInv),
      (∀ (R : FlatCliAdvRetCtx advQRetPC maxTime H),
        CQB Rel_final R.cap0' R.cap1' (execQ R.c_ex)
          (RHS H.f (relocQNextCfg w H.c_A H.ptr H.len H.outR H.outLen
            (BitCodec.encode (⟨H.g0q, R.ans₀⟩ : Σ q', G₀.Range q'))) R.s')) →
      CQB Rel_final H.cap0 H.cap1 (execQ H.c_br) (RHS (H.f + 1) H.c_A H.s))
    (hLoadHandle : ∀ {s qFA' cap0 cap1 rem₀ c_A c_L g0q},
      qFAOf s = qFA' + 1 → ExtraInv s rem₀ cap0 cap1 c_A c_L →
      0 < rem₀ (kindOf0 g0q) → (BitCodec.encode g0q).length ≤ n_A →
      ∃ c₀_h, ramLoad w (snap1Of s) (BitCodec.encode g0q) = some c₀_h)
    (fuelA : ℕ) (s₀ : σ) (rem₀ : Fin K₀ → ℕ) (cap0 cap1 : ℕ)
    (c_A : RAMCfg r_A) (c_L : FlatCliCfg r_A)
    (hFitsA : RAMDataFits w c_A.data)
    (hHaltsA : ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < advL)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A)
    (hCanonA : ramCanonQueriesWhere G₀ w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q) p_A T_A ans_A fuelA c_A)
    (hKindA : RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A)
    (hGL : GlobalStateInv w c_L) (hpcL : c_L.pc = advBasePC + c_A.pc)
    (hAdvRegs : ∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j)
    (hMem0 : ∀ u < advL, c_L.data.mem u = c_A.data.mem u)
    (hExtraIn : ExtraInv s₀ rem₀ cap0 cap1 c_A c_L) :
    CQB Rel_final cap0 cap1 (execQ c_L) (RHS fuelA c_A s₀) := by
  have hPow := G_geom.pow_eq
  have hAdvTwo := flatCliAdvLim_le_two w r1InHi3
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  have hR1Sz2 := flatCliR1Sz_ge2 G_geom hSlot768 r1InHi3
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hFit2 : Fits w 2 := by
    unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega
  have hDispAdvProg := progAt_advDisp_of_compileAdvUnit hProgAdv
  have hAdvCost : flatCliAdvQCost n_A nAns_A p_A =
      100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
  refine flatAdvLoop_exec_gen (G := G₀) (spec_out := spec_out) (ansOut := ansOut) (clsP := clsP)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (ans_A := ans_A) (maxTime := maxTime)
    (advLim := advL) (kindOf := kindOf0) G_geom (by omega) hLawG0 hASitesFit hGameQ0Pos
    hProgAdv Rel_final ExtraInv RHS
    (fun hE hT' hLe _ => by have := hTmInv hE; clear * - this hT' hLe; omega)
    (fun hE _ => by have := hTmInv hE; clear * - this; omega)
    (fun hE => by have := hTmInv hE; clear * - this; omega)
    (fun hE => by have := hTmInv hE; clear * - this; omega)
    hExtraStep hRHS_det hRHS_rand ?_ ?_ fuelA s₀ rem₀ cap0 cap1 c_A c_L
    hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0 hExtraIn
  · intro f s rem₀ cap0 cap1 c_A c_L c_h ptr len outBits c_A' _ hE _ hGH _ _ hpH hSW _ hUnpEq
      hpcH hmemH hqH htH _ _ hAPtrLt hFrH _ _
    obtain ⟨_, _, hMem1⟩ := hExtraProps hE
    have hTH := hTmInv hE
    obtain ⟨c₀_fin, c_fin, hLoadFin, eAH, hGFin, hpcFin, _, _, _, hC0Regs, _, hPh1Fin,
        hMem1Fin, hMemOutFin, hqFin, htFin, hFrFin⟩ :=
      flatAdvHaltCode_exec_halt_bank (spec := spec_out) (maxTime := maxTime) (dstSz := r1S) G_geom
        (flatCtrl_ne_sys 4 (by decide)) (flatCtrl_ne_sys 16 (by decide))
        (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))
        hR1Sz2 hR1End hProgAdvHalt (snap1Of s) c_h hGH hpcH hAPtrLt hFit2
        (fun u hu => by rw [hmemH]; exact hMem1 u hu) (by clear * - hTH htH; omega)
    rw [hUnpEq] at hLoadFin; rw [eAH]
    exact hOnFin ⟨f, cap0, cap1, s, rem₀, c_A, c_L, c_h, c_fin, decodeOrDefault false outBits,
      c₀_fin, hE, hLoadFin, hGFin, hpcFin, hPh1Fin, hmemH, hqH,
      fun rg hrg => hFrH rg (by
        simp only [Adv4Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢
        exact ⟨hrg.1, hrg.2.1⟩),
      hC0Regs, hMem1Fin, hMemOutFin, hFrFin, hqFin, by clear * - htH htFin; omega,
      Or.inl ⟨ptr, len, outBits, c_A', hpH, hSW, rfl⟩⟩
  · intro f ih s rem₀ cap0 cap1 c_A c_L c_q ptr len outR outLen k g0q remQ
      hFitsA hE hGL hGQ hTA hQA hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hUnpLQ hDecQ
      hLenLeA hUnpEqG hLenEqG hRemPos0 hSrcEndQ hAnsFull hpcQ hmemQ hqQ htQ
      hAPQ hALQ hAOQ hRTQ hFrQ hAdvRegs hMem0
    obtain ⟨hFAL, hFitFA, hMem1⟩ := hExtraProps hE
    have hTQ : c_L.time + (42 * n_A + 36) ≤ maxTime := by
      have hTm := hTmInv hE
      have hMul : flatCliAdvQCost n_A nAns_A p_A ≤
          flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) :=
        Nat.le_mul_of_pos_right _ (by omega)
      clear * - hTm hMul hAdvCost; omega
    cases hQF : qFAOf s with
    | zero =>
        rw [hQF] at hFAL
        obtain ⟨c_fz, eFZ, hpcFZ, hdataFZ, hqFZ, htcFZ, htFZ⟩ :=
          flatAdvQBridgeCode_exec_zero (spec := spec_out) (maxTime := maxTime) hProgQB c_q
            hpcQ hGQ.hZero ((hFrQ _ (flatFA_notMem_adv4 _)).trans hFAL) (by clear * - hTQ htQ; omega)
        obtain ⟨c₀_fin, c_fin, hLoadFin, eAH, hGFin, hpcFin, _, _, _, hC0Regs, _, hPh1Fin,
            hMem1Fin, hMemOutFin, hqFin, htFin, hFrFin⟩ :=
          flatAdvHaltCode_exec_fuelZero_bank (spec := spec_out) (maxTime := maxTime) (dstSz := r1S)
            G_geom (flatCtrl_ne_sys 4 (by decide)) (flatCtrl_ne_sys 16 (by decide))
            (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))
            hR1Sz2 hR1End hProgAdvHalt (snap1Of s) c_fz
            (globalStateInv_of_data_eq hGQ hdataFZ htcFZ) hpcFZ hFit2
            (fun u hu => by rw [hdataFZ, hmemQ]; exact hMem1 u hu) (by clear * - hTQ htQ htFZ; omega)
        rw [eFZ, eAH]
        exact hOnFin ⟨f, cap0, cap1, s, rem₀, c_A, c_L, c_fz, c_fin, false, c₀_fin, hE, hLoadFin,
          hGFin, hpcFin, hPh1Fin, by rw [hdataFZ, hmemQ], hqFZ.trans hqQ,
          fun rg hrg => by rw [hdataFZ]; exact hFrQ rg hrg, hC0Regs, hMem1Fin, hMemOutFin, hFrFin,
          hqFin, by clear * - htQ htFZ htFin; omega,
          Or.inr ⟨ptr, len, outR, outLen, g0q, remQ, hQF, rfl, hpQ, hPreT, hFitQ, hDecQ⟩⟩
    | succ qFA' =>
        rw [hQF] at hFAL hFitFA
        obtain ⟨c₀_h, hLoadH⟩ := hLoadHandle hQF hE hRemPos0 (hLenEqG ▸ hLenLeA)
        have hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords :=
          le_trans (wordsFor_mono w (n₂ := n_A + nAns_A + 1) (by omega)) hSlotQA
        obtain ⟨c_br, eBr, hGBr, hpcBr, hFABr, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0H, hMem1Br,
            hMemBrOut, hSlot0Br, hqBr, htBr, hFrBr⟩ :=
          flatAdvQBridge_exec_pos_r1 (G₀ := G₀) (spec_out := spec_out) (maxTime := maxTime)
            (fuel := qFA') (r1InHi3 := r1InHi3) G_geom hProgQB hLoadH hGQ hpcQ hmemQ hAPQ hALQ hAOQ
            hRTQ hFrQ (hUnpLQ.trans hUnpEqG) hLenEqG hFAL (by unfold Fits at hFitFA ⊢; omega) hFit1
            hSrcEndQ hQLenSlot
            (by have := wordsFor_mono w hLenLeA; clear * - this hBankQA hLenEqG; omega)
            (by unfold Fits at hFitQA ⊢; clear * - hFitQA hLenLeA hLenEqG; omega) hMem1
            (by clear * - hTQ htQ hLenLeA hLenEqG; omega)
        rw [eBr]
        refine hOnHandle ⟨f, qFA', cap0, cap1, k, s, rem₀, c_A, c_L, c_br, ptr, len, outR, outLen,
          g0q, remQ, c₀_h, hQF, hFitsA, hE, hGL, hpQ, hSiteEx, hQA1, hPreT, hFitQ,
          hIcoQ, hDecQ, hLenEqG ▸ hLenLeA, hLenEqG, hRemPos0, hAnsFull, hLoadH, hGBr, hpcBr,
          hFABr, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0H, hMem1Br, hMemBrOut,
          hSlot0Br, hqBr.trans hqQ, by clear * - htQ htBr; omega, hFrBr, hAdvRegs, hMem0⟩ ?_
        intro R
        obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
        obtain ⟨hFitB0, _, _, hOutIco0, hHaltsA', hCanonA', hKindA'⟩ := hAnsFull R.ans₀ R.hSh0
        obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, hqN, htN⟩ :=
          flatAdvQRet_disp_exec (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (advEnd := advL)
            G_geom (by omega) hASitesFit hProgQR hDispAdvProg hFitsA hkSite hSiteEq R.hPairEnc
            hFitB0 hOutIco0 (hGameQ0Pos g0q) R.hGEx R.hpcEx R.hSOEx R.hSREx R.hSLEx R.hALEx
            (hLenEqG ▸ hQLenSlot) R.hAPGeEx R.hAPEndEx R.hSlot0Ex R.hRespEx R.hAdvEx R.hMem0Ex R.hTmEx
        rw [eRet]
        exact ih R.s' (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) R.cap0' R.cap1' _
          c_next hFitsA' hHaltsA' hCanonA' hKindA' hGN hpcN hAdvN hMem0N
          (R.hExtraNext c_next hMemNOut0 hFrN hqN htN)
end CliAdvLoopExec
end CliAdvLoopGen
/-! ## §3. Stage-1 Frame Helpers & Unified Stage-1 Context (`Cli1CCtx`) -/
section FrameHelpers
variable {w slotWords a j r_A r₁ r₂ depth : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
  {r1InHi3 : Bool} {rg : Fin (linkRegs rChain (flatRShift + r_A))}
private theorem memFr_hi (h1 : 4 * bankSz w ≤ a) (h2 : a < 12 * bankSz w) :
    FlatCliR1MemFrame w slotWords a r1InHi3 :=
  Or.inr (Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩))
private theorem memFr_t28 (G_geom : BankGeom w slotWords) :
    FlatCliR1MemFrame w slotWords (topSlot28 w slotWords + j) r1InHi3 :=
  Or.inr (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))
private theorem memFr_out1 (G_geom : BankGeom w slotWords)
    (ha : FlatCliR1MemFrame w slotWords a r1InHi3) :
    a < flatCliR1Base w slotWords r1InHi3 ∨
      flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3 ≤ a := by
  have := flatCliAdvLim_le_r1Base w slotWords r1InHi3
  have := flatCliR1End_le_four G_geom r1InHi3
  have hS := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
  have : flatSlot w slotWords 2 = 3 * bankSz w + 2 * slotWords := by unfold flatSlot; omega
  rcases ha with h | ⟨h1, h2⟩ | ⟨h, _⟩ | h
  · exact Or.inl (by omega)
  · rcases hS with hS | hS <;> [right; left] <;> omega
  · exact Or.inr (by omega)
  · exact Or.inr (by unfold hubBuf2Addr at h; omega)
private theorem memFr_out1_2 (ha : FlatCliR1MemFrame w slotWords a false) :
    a < bankSz w ∨ 2 * bankSz w ≤ a := by
  rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ | h <;>
    first | exact Or.inl h | exact Or.inr (by (try unfold hubBuf2Addr at *); omega)
private theorem memFr_out3 (G_geom : BankGeom w slotWords)
    (ha : FlatCliR1MemFrame w slotWords a r1InHi3) :
    a < flatSlot w slotWords 3 ∨ flatSlot w slotWords 3 + slotWords ≤ a := by
  have := flatCliAdvLim_le_two w r1InHi3
  have := flatSlot_ge_three_bank w slotWords 3
  have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide)
  rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ | h <;>
    first
    | exact Or.inl (by (try unfold flatSlot at h ⊢); omega)
    | exact Or.inr (by (try unfold hubBuf2Addr at h); omega)
private theorem memFr_out2 (G_geom : BankGeom w slotWords)
    (ha : FlatCliR1MemFrame w slotWords a r1InHi3) :
    a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a := by
  have := flatCliAdvLim_le_two w r1InHi3
  have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
  rcases ha with h | ⟨h, _⟩ | ⟨h, h2⟩ | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨h, by unfold hubBuf1Addr; omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  · exact Or.inr (Or.inr h)
private theorem memFr_out_hub (G_geom : BankGeom w slotWords)
    (ha : FlatCliR1MemFrame w slotWords a r1InHi3) :
    a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a := by
  have := flatCliAdvLim_le_two w r1InHi3
  have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
  rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ | h <;>
    first | exact Or.inl (by (try unfold hubBuf1Addr at *); omega) | exact Or.inr h
private theorem flatCliR1RegFrame_flatCtrl (ci : ℕ) (hci : ci < 32 := by decide)
    (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide) :
    FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (flatCtrl ci hci) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
  rcases hNot with ⟨h0, h1, h8, h13, h14, h15, h20⟩
  exact ⟨isHubSavedReg_flatCtrl 0 ci hci, by fsp_fne, by fsp_fne, by fsp_fne,
    fun i => (embFlatR1_ne_flatCtrl hr₁ i ci hci).symm,
    fun i => (embFlatR2_ne_flatCtrl hr₂ i ci hci).symm,
    flatCtrl_ne_flatCtrl hci (by decide) h0, flatCtrl_ne_flatCtrl hci (by decide) h1,
    flatCtrl_ne_flatCtrl hci (by decide) h8, flatCtrl_ne_flatCtrl hci (by decide) h13,
    flatCtrl_ne_flatCtrl hci (by decide) h14, flatCtrl_ne_flatCtrl hci (by decide) h15,
    flatCtrl_ne_flatCtrl hci (by decide) h20, by fsp_fne⟩
private theorem flatCliR1RegFrame_fAAdv (j : Fin r_A) :
    FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (fAAdv j) :=
  ⟨isHubSavedReg_fA hrChain 0 _, by fsp_fne, by fsp_fne, by fsp_fne, fun _ => by fsp_fne,
   fun _ => by fsp_fne, by fsp_fne, by fsp_fne, by fsp_fne, by fsp_fne, by fsp_fne, by fsp_fne,
   by fsp_fne, by fsp_fne⟩
private theorem flatCliR1RegFrame_fR (_hd : depth ≤ 8) (i : Fin rChain) (h1 : 128 ≤ i.val)
    (_h2 : i.val < 128 + 256 * depth) : FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (fR i) :=
  ⟨isHubSavedReg_fR hrChain 0 i (by omega) (by omega), by fsp_fne, by fsp_fne,
   FlatSessionPrologueCore.reg_ne_of_val (by rw [fR_val, AutoFlatlinkAdvLoop.regHubCaller_val]; omega),
   fun _ => by fsp_fne, fun _ => fR_ne_fA i _, by fsp_fne, by fsp_fne, by fsp_fne, by fsp_fne,
   by fsp_fne, by fsp_fne, by fsp_fne, by fsp_fne⟩
local macro "r1fr_close" h:term : tactic =>
  `(tactic| (
    obtain ⟨hH, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := $h
    simp only [QRegs, R1GameQRegs, PreExitRegs, GameRetRegs, Link.BankedChainLink.IsHubSavedReg,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hH ⊢
    tauto))
private theorem regFr_ne_tmp1 (h : FlatCliR1RegFrame hr₁ hr₂ rg) : rg ≠ regTmp1 := by r1fr_close h
private theorem regFr_ne_aLen (h : FlatCliR1RegFrame hr₁ hr₂ rg) : rg ≠ regALen := by r1fr_close h
private theorem flatCliR1RegFrame_notMem_qRegs (h : FlatCliR1RegFrame hr₁ hr₂ rg) :
    rg ∉ (QRegs : List _) := by r1fr_close h
private theorem flatCliR1RegFrame_notMem_r1GameQ (h : FlatCliR1RegFrame hr₁ hr₂ rg) :
    rg ∉ R1GameQRegs 8 (by decide) := by r1fr_close h
private theorem flatCliR1RegFrame_notMem_preExit (h : FlatCliR1RegFrame hr₁ hr₂ rg)
    (hNeP : rg ≠ fcPaused) : rg ∉ (PreExitRegs : List _) := by r1fr_close h
private theorem flatCliR1RegFrame_notMem_gameRet (h : FlatCliR1RegFrame hr₁ hr₂ rg) :
    rg ∉ (GameRetRegs : List _) := by r1fr_close h
private theorem memFr_hi_t28 (G_geom : BankGeom w slotWords)
    (ha : (4 * bankSz w ≤ a ∧ a < 12 * bankSz w) ∨ topSlot28 w slotWords ≤ a) :
    FlatCliR1MemFrame w slotWords a r1InHi3 :=
  ha.elim (fun ⟨h1, h2⟩ => memFr_hi h1 h2) fun h =>
    Or.inr (Or.inr (Or.inr (by
      have := G_geom.hSlot_fit; unfold topSlot28 slotBase at h; unfold hubBuf2Addr; omega)))
private theorem r1Post5 {α β γ δ ε ζ : Prop} (h : α ∧ β ∧ γ ∧ δ ∧ ε ∧ ζ) :
    α ∧ β ∧ γ ∧ δ ∧ ε := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
private theorem r2Post4 {α β γ δ ε : Prop} (h : α ∧ β ∧ γ ∧ δ ∧ ε) :
    α ∧ β ∧ γ ∧ δ := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
private theorem r2Post3 {α β γ δ : Prop} (h : α ∧ β ∧ γ ∧ δ) :
    α ∧ β ∧ γ := ⟨h.1, h.2.1, h.2.2.1⟩
private theorem noQ_of_rand {r : ℕ} {p : RAMProgram r} {pc : ℕ} {d rs : Fin r}
    (hp : p[pc]? = some (.rand d rs)) (a b c d' : Fin r) :
    p[pc]? ≠ some (RAMInstr.query a b c d') := fun h => by rw [hp] at h; cases h
end FrameHelpers
local macro "cli_det_split" fn:ident hNoQ:ident : tactic =>
  `(tactic| ((conv_lhs => unfold $fn); split <;>
    first | (rename_i _ _ _ _ h; exact absurd h ($hNoQ _ _ _ _)) | rfl))
local macro "cli_rand_split" fn:ident hNoQ:ident hSW:ident : tactic =>
  `(tactic| ((conv_lhs => unfold $fn); split <;>
    first | (rename_i _ _ _ _ h; exact absurd h ($hNoQ _ _ _ _))
          | exact flatCli_step_rand_eq $hNoQ $hSW rfl))
section Cli1CAll
variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot
    W_P1_tot n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax
    n_sess nAns_sess depth : ℕ}
  {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
  {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop}
  {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop} {r1InHi3 : Bool}
local notation "SpecP" =>
  FlatCliSpecAt G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
    qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvR1 InvPre InvPaused InvDone InvPost InvFin r1InHi3
local notation "spMS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "spMG" => MPrimGA ℓ Pt + G₁
local notation "CliCtx" => FlatCliCtx G₀ G₁ r_A R₁.r R₂.r
local notation "Sn1" => RAMSnapshot R₁.r
local notation "Sn2" => RAMSnapshot R₂.r
local notation "r1B" => flatCliR1Base w slotWords r1InHi3
local notation "r1S" => flatCliR1Sz w slotWords r1InHi3
local notation "advL" => flatCliAdvLim w r1InHi3
local notation "fStep1" => stepFuel w R₁.tStep R₁.tStepK ws₁.game
local notation "fPost2" => stepFuel w R₂.tPost R₂.tPostK ws₂.game
local notation "sessCost" => flatCliSessStepCost n_sess nAns_sess R₂
local notation "advCost" => flatCliAdvQCost n_A nAns_A p_A
local notation "resOv" => flatCliResumeOverhead n_1 nAns_1 R₁
local notation "r1G1Cost" => flatCliR1G1StepCost w n_1 nAns_1 R₁
local notation:max "dec0(" rm ", " q ")" => Function.update rm (kindOf0 q) (rm (kindOf0 q) - 1)
local notation:max "dec1(" rm ", " q ")" => Function.update rm (kindOf1 q) (rm (kindOf1 q) - 1)
local notation:max "chDoneC(" b ", " sn ")" =>
  (evalRAMPhase (spec := spMS) w RAMMacros.none R₂.chDoneP R₂.tCD sn [b] >>=
    fun p => pure (decodeOrDefault dfltCtx (Prod.fst p), FlatCliMid.done b (Prod.snd p)))
local notation:max "s1R1(" p1 ", " T1 ")" =>
  flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p1 T1 R₂
    (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
local notation:max "s1R1Std(" p1 ", " T1 ", " op ")" =>
  s1R1(p1, T1) op (fun sn => chDoneC(false, sn)) (pure (zeroPrefixCtx, FlatCliMid.aborted))
local notation "s1Fin" =>
  flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁ R₂
    (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
local notation "s1Adv" =>
  flatCliStage1AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ fStep1 ws₁.game.decR R₂
    (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
local notation "r1Run2" p1:max T1:max onH:max f:max c:max qf:max sn:max =>
  flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p1 T1 R₂ fPost2 ws₂.game.decR flip onH
    f c qf sn
local notation "finRun2" =>
  flatCliStage2FinRun (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁ R₂ fPost2 ws₂.game.decR flip
local notation "advLoop2" =>
  flatCliStage2AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPost2
    ws₂.game.decR flip
local notation "s2Raw2" o:max =>
  flatCliStage2RawAt w advL r1S T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit qG_step
    g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o
local notation "s2Comp2" o:max =>
  flatCliStage2CompAt w advL r1S T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit qG_step
    g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot Q_G2_tot qFuel₂ InvR1 InvPaused InvDone o
section CliStage1Priv
variable {ιOut : Type} {spec_out : OracleSpec ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {In_top : Type} [BitCodec In_top] {β : Type}
  {inBitLen callerBase maxTime abortPC dPC faultPC nextPC : ℕ} {saveTopSlot28 : Bool}
  {preRets postRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
private abbrev Cli1CCont
    (S : SpecP) (inBitLen depth nextPC : ℕ) (saveTopSlot28 : Bool)
    (Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop)
    (postReserve extraSubTime extraSubQ : ℕ) (x : In_top)
    (K_next : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (cap1 : ℕ) : Prop :=
  ∀ (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (cap0' cap1' : ℕ) (c_next : FlatCliCfg r_A),
    GlobalStateInv w c_next → InitBelow w (S.initP0 o) depth c_next → c_next.pc = nextPC →
    c_next.data.regs (capReg 0) = cap0' → c_next.data.regs (capReg 1) = cap1' → cap1' = cap1 →
    (saveTopSlot28 = true →
      unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
    c_next.time + (S.minCost callerBase o + extraSubTime) + postReserve ≤ maxTime →
    c_next.queries + (Q_P1_tot + Q_P2_tot + extraSubQ) ≤ 2 * (Q_P1_tot + Q_P2_tot) + extraSubQ →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_next)) (K_next o)
private structure Cli1CCtx
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP) (S : SpecP)
    (inBitLen depth nextPC : ℕ) (saveTopSlot28 : Bool)
    (Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop)
    (postReserve extraSubTime extraSubQ : ℕ) (x : In_top)
    (K_next : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (cap1 : ℕ) where
  (uR2InitPC uR1InitPC loadAdvPC advQBridgePC advQRetPC r1HaltPC extractCtxPC preAbortChkPC : ℕ)
  EC : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
    Q_P1_tot 8 (by decide) ansG1 ansOut mode clsP p abortPC dPC faultPC preRets postRets HE
    R₁ hr₁ R₂ hr₂ (extractCtxPC + 35) (preAbortChkPC + 65) (preAbortChkPC + 124) (r1HaltPC + 6)
    (relocCallDispPC2 uR2InitPC R₂.initP) (relocCallDispPC2 (extractCtxPC + 122) R₂.handlePreP)
    (relocCallDispPC2 (r1HaltPC + 12) R₂.chDoneP)
    (relocCallDispPC2 uR1InitPC R₁.initP) (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
    (relocCallDispPC2 (advQRetPC + 64) R₁.finishP) r1InHi3
  hd : depth ≤ 8
  R1Adv : FlatCliR1AdvProgs w slotWords r1InHi3 p p_A R₁ hr₁ uR1InitPC loadAdvPC advQBridgePC
    advQRetPC r1HaltPC (extractCtxPC + 35) faultPC
  hProgR1Halt : ProgAt p r1HaltPC (flatAdvHaltCode (2 * bankSz w) 2 r1HaltPC fcBit2 fcR2SavePh)
  hProgCD : ProgAt p (r1HaltPC + 12)
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (r1HaltPC + 12) (preAbortChkPC + 126) extractCtxPC faultPC R₂.chDoneP)
  hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC)
  hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC)
  hProgAbZero : ProgAt p (extractCtxPC + 27)
    (zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768)
      (extractCtxPC + 27))
  hpAbSet : p[extractCtxPC + 27 + 6]? = some (.const fcPaused 2)
  hpAbJmp : p[extractCtxPC + 27 + 7]? = some (.jump nextPC)
  hProgR2Pre : ProgAt p (extractCtxPC + 122)
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (extractCtxPC + 122) (preAbortChkPC + 126) preAbortChkPC faultPC R₂.handlePreP)
  hpAbChk : p[preAbortChkPC]? = some (.branch (.eq regALen regZero) (extractCtxPC + 27))
  hProgPreEx : ProgAt p (preAbortChkPC + 1)
    (flatPreExitCode w slotWords (preAbortChkPC + 1) extractCtxPC (preAbortChkPC + 65))
  hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords
  hCont : Cli1CCont (spec_out := spec_out) (clsP := clsP) (callerBase := callerBase)
    (maxTime := maxTime) (p := p) S inBitLen depth nextPC saveTopSlot28 Rel_final postReserve
    extraSubTime extraSubQ x K_next cap1
section Cli1CCtxMethods
variable {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
  {S : FlatCliSpecAt G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
    qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvR1 InvPre InvPaused InvDone InvPost InvFin r1InHi3}
  {Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop}
  {postReserve extraSubTime extraSubQ : ℕ} {x : In_top}
  {K_next : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
  {cap1 : ℕ}
local notation "execQ" c:max =>
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)
local notation "CQB" c0:max c1:max lhs:max rhs:max =>
  CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final c0 c1 lhs rhs
local notation "foldS1" comp:max =>
  foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
    (fun o _ => K_next o) (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) comp) ()
local notation "remTmC" a1:max a2:max a3:max a4:max a5:max a6:max a7:max a8:max a9:max =>
  flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
    a1 a2 a3 a4 a5 a6 Q_G2_tot a7 a8 a9
local notation "C1Ctx" =>
  Cli1CCtx (G₀ := G₀) (G₁ := G₁) (spec_out := spec_out) (callerBase := callerBase)
    (maxTime := maxTime) (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (preRets := preRets)
    (postRets := postRets) (p := p) HE S inBitLen depth nextPC saveTopSlot28 Rel_final postReserve
    extraSubTime extraSubQ x K_next cap1
local notation "r1Cost" t1:max qp1:max qg1:max wp1:max =>
  (2 * t1 + flatCliPrimStepCost1 callerBase R₁ * qp1 + r1G1Cost * qg1 + 12 * wp1)
local notation "r2Cost" t2:max qp2:max wp2:max =>
  (2 * t2 + flatCliPrimStepCost2 callerBase R₂ * qp2 + 12 * wp2)
local notation "VInit1" =>
  FlatCliPausedInitValidAt (Pt := Pt) (ℓ := ℓ) w r1S counts0 R₁ qFuelA T_R1_tot Q_P1_tot
    Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot InvR1 InvPaused
local notation "VHnd1" =>
  FlatCliPausedHandleValidAt (Pt := Pt) (ℓ := ℓ) w advL r1S T_A Q_A Sp_A n_A ans_A p_A kindOf0
    R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
local notation "VFin1" =>
  FlatCliPausedFinValidAt (Pt := Pt) (ℓ := ℓ) w r1S R₁ Q_P1_tot n_1 ansG1 kindOf1 qG_fin
    g1KindFin R₂ Q_P2_tot InvPaused
private structure Cli1CCtx.BaseInv (_C : C1Ctx) (c : FlatCliCfg r_A) : Prop where
  hB1 : c.data.regs fcBank1 = r1B
  hB2 : c.data.regs fcBank2 = 2 * bankSz w
  hF2 : c.data.regs fcFuel2P = qFuel₂
  hHiM : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c.data.mem a = 0
  hHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c.data.regs (fR i) = 0
  hT28 : saveTopSlot28 = true →
    unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x
private theorem hiMem_lt12 {C : C1Ctx} {a : ℕ} (h : a < (4 + depth) * bankSz w) :
    a < 12 * bankSz w := by
  have : (4 + depth) * bankSz w ≤ 12 * bankSz w :=
    Nat.mul_le_mul_right _ (by have := C.hd; omega)
  omega
private theorem Cli1CCtx.baseInv_of_map {C : C1Ctx} {c c' : FlatCliCfg r_A} (hB : C.BaseInv c)
    (hC5 : c'.data.regs fcBank1 = c.data.regs fcBank1)
    (hC6 : c'.data.regs fcBank2 = c.data.regs fcBank2)
    (hC9 : c'.data.regs fcFuel2P = c.data.regs fcFuel2P)
    (hFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth →
      c'.data.regs (fR i) = c.data.regs (fR i))
    (hM : ∀ a, (4 * bankSz w ≤ a ∧ a < 12 * bankSz w) ∨ topSlot28 w slotWords ≤ a →
      c'.data.mem a = c.data.mem a) : C.BaseInv c' :=
  ⟨hC5.trans hB.hB1, hC6.trans hB.hB2, hC9.trans hB.hF2,
   fun a h1 h2 => (hM a (Or.inl ⟨h1, h2⟩)).trans (hB.hHiM a h1 h2),
   fun i h1 h2 => (hFR i h1 h2).trans (hB.hHiFR i h1 h2),
   flatCli_t28_congr hB.hT28 fun _ _ => hM _ (Or.inr (Nat.le_add_right _ _))⟩
private theorem Cli1CCtx.baseInv_of_r1Frame {C : C1Ctx} {c c' : FlatCliCfg r_A} (hB : C.BaseInv c)
    (hFr : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c'.data.regs rg = c.data.regs rg)
    (hMem : ∀ a, FlatCliR1MemFrame w slotWords a r1InHi3 → c'.data.mem a = c.data.mem a) :
    C.BaseInv c' :=
  C.baseInv_of_map hB (hFr _ (flatCliR1RegFrame_flatCtrl 5)) (hFr _ (flatCliR1RegFrame_flatCtrl 6))
    (hFr _ (flatCliR1RegFrame_flatCtrl 9)) (fun i h1 h2 => hFr _ (flatCliR1RegFrame_fR C.hd i h1 h2))
    fun a ha => hMem a (memFr_hi_t28 C.EC.G_geom ha)
private def Cli1CCtx.toR2Env (C : C1Ctx) :
    FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime
      abortPC dPC faultPC ansSess qPredSess n_sess W_P2_tot preRets postRets
      [relocCallDispPC2 C.uR2InitPC R₂.initP,
       relocCallDispPC2 (C.extractCtxPC + 122) R₂.handlePreP,
       relocCallDispPC2 (C.r1HaltPC + 12) R₂.chDoneP]
      p HE R₂ hr₂ (flatCliDispR2 R₂) (flatCliPrimStepCost2 callerBase R₂) :=
  { G_geom := C.EC.G_geom, hMode := C.EC.hMode, hLawMPrim := C.EC.hLawMPrim,
    hShortNEMPrim := C.EC.hShortNEMPrim, hShortNESess := S.hShortNESess,
    hMPrimFit := fun pq h => S.hMPrimFit pq (Or.inl h),
    PL := C.EC.toR2PrimLayout (C.preAbortChkPC + 126) (by omega),
    hPreLen := C.EC.hPreLen, hCallerFit := C.EC.hCallerFit, H := C.EC.H,
    hPrimCostGe := by unfold flatCliPrimStepCost2; omega }
private theorem Cli1CCtx.execChDone (C : C1Ctx)
    (fuelR2 : ℕ) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 cap0 : ℕ)
    (snap₂ : RAMSnapshot R₂.r) (b₂ : Bool) (c₀ : RAMCfg R₂.r)
    (hqP2Le : qP2 ≤ Q_P2_tot) (hInvPre : InvPre fuelR2 rem₁ tR2 qP2 wP2 snap₂)
    (hFitsSnap : RAMDataFits w snap₂.data) (hLoad : ramLoad w snap₂ [b₂] = some c₀)
    (c : FlatCliCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = C.r1HaltPC + 12)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBase : C.BaseInv c) (hP0 : c.data.regs fcPaused = 0)
    (hB2 : c.data.regs fcBit2 = (if b₂ then 1 else 0)) (hPh2 : c.data.regs fcR2SavePh = 2)
    (hR2 : FlatR2B w hr₂ c₀.data c) (hQ : c.queries + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTime : c.time + r2Cost tR2 qP2 wP2 +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16260 + extraSubTime + postReserve) ≤
      maxTime) :
    CQB cap0 cap1 (execQ c) (foldS1 (chDoneC(b₂, snap₂))) := by
  obtain ⟨⟨c₀', hLoad', hHCD⟩, hCCD⟩ := S.hR2CD fuelR2 rem₁ tR2 qP2 wP2 snap₂ b₂ hInvPre
  rw [hLoad] at hLoad'; injection hLoad' with hEqC; subst hEqC
  refine C.toR2Env.execChDoneExtract C.hd S.hSlot768 C.hInSlot (C.r1HaltPC + 12) C.extractCtxPC
    ⟨by simp, rfl⟩ S.hR2CDSitesFit (flatModelDispR_ge_cd R₂) C.hProgCD C.hProgExt C.hpJmpNext
    Rel_final dfltCtx (fun ctx sn => (ctx, FlatCliMid.done b₂ sn))
    (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) K_next x
    (tPostReserve := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 100 +
      extraSubTime + postReserve)
    (fun _ _ _ _ _ _ => r1Post5)
    (S.hInvW.2.1 _ _ _ _ _ _ hInvPre) snap₂ b₂ c₀ hLoad hFitsSnap hHCD (hCCD c₀ hLoad)
    cap0 cap1 c hG hpc hC0 hC1 hBase.hB2 hPh2 hR2.1 hR2.2 hBase.hT28
    (by clear * - hTime; omega) ?_
  intro ctx _ c₀' tU qP wP cap0' c_nxt hPostH hFitsC0' htU hqP hwP hGNxt hpcNxt hC0N hC1N hCtxN
    hR2N hMem2N hCtrlN hHiMemN hHiFRN hT28N hQN hTimeN
  have hInvDone := hPostH.2.2.2.2.2
  have hMinCost : S.minCost callerBase (ctx, .done b₂ ⟨c₀'.data, c₀'.touched⟩) ≤
      remTmC 0 0 0 0 (tR2 - tU) (qP2 - qP) (wP2 - wP) 0 0 + 100 := by
    unfold FlatCliSpecAt.minCost; dsimp only
    exact flatCliOptCost_le (x := (tR2 - tU, qP2 - qP, wP2 - wP)) ⟨by simp only; omega, hInvDone⟩
  exact C.hCont _ cap0' cap1 c_nxt hGNxt
    ⟨⟨⟨(hCtrlN 5 (by decide) (by decide) (by decide)).trans hBase.hB1,
       (hCtrlN 6 (by decide) (by decide) (by decide)).trans hBase.hB2,
       (hCtrlN 9 (by decide) (by decide) (by decide)).trans hBase.hF2,
       (hCtrlN 2 (by decide) (by decide) (by decide)).trans hP0,
       (hCtrlN 3 (by decide) (by decide) (by decide)).trans hB2,
       hR2N, hMem2N, hFitsC0', ⟨tR2 - tU, qP2 - qP, wP2 - wP, by omega, hInvDone⟩⟩, hCtxN⟩,
     fun a h1 h2 => (hHiMemN a h1 h2).trans (hBase.hHiM a h1 (hiMem_lt12 (C := C) h2)),
     fun i h1 h2 => (hHiFRN i h1 h2).trans (hBase.hHiFR i h1 h2)⟩
    hpcNxt hC0N hC1N rfl hT28N
    (by unfold flatCliRemTime at hMinCost; clear * - hMinCost hTimeN; omega)
    (by clear * - hQN hQ hqP; omega)
private theorem Cli1CCtx.execR1ToCD (C : C1Ctx)
    (fuelR2 : ℕ) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 cap0' : ℕ)
    (snap₂' : RAMSnapshot R₂.r) (bOpt : Option (List Bool)) (c_in : FlatCliCfg r_A)
    (hqP2' : qP2 ≤ Q_P2_tot) (hInvPre' : InvPre fuelR2 rem₁ tR2 qP2 wP2 snap₂')
    (hFitsS2' : RAMDataFits w snap₂'.data) (hGIn : GlobalStateInv w c_in)
    (hIn : match bOpt with
      | none => c_in.pc = C.r1HaltPC + 6
      | some outBits => c_in.pc = C.r1HaltPC ∧
          (∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem)) ∧
          c_in.data.regs regALen = outBits.length ∧
          c_in.data.regs regAPtr + wordsFor w outBits.length ≤ r1B + r1S ∧
          unpackWords w c_in.data.mem (c_in.data.regs regAPtr) outBits.length = outBits)
    (hBaseIn : C.BaseInv c_in) (hP0In : c_in.data.regs fcPaused = 0)
    (hC0In : c_in.data.regs (capReg 0) = cap0') (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hR2In : FlatR2B w hr₂ snap₂'.data c_in)
    (hQ : c_in.queries + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTime : c_in.time + r2Cost tR2 qP2 wP2 +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16290 + extraSubTime + postReserve) ≤
      maxTime) :
    let b₂ := match bOpt with | none => false | some bs => decodeOrDefault false bs
    CQB cap0' cap1 (execQ c_in) (foldS1 (chDoneC(b₂, snap₂'))) := by
  intro b₂
  have hBGe2 : 2 ≤ bankSz w := Nat.le_trans (by decide : 2 ≤ 2 ^ 60)
    (Nat.pow_le_pow_right (by decide) (by have := C.EC.G_geom.hw_lo; omega))
  have hFit2 : Fits w 2 := by
    unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) C.EC.G_geom.hw_lo; omega
  have hEnd2 : 2 * bankSz w + bankSz w ≤ 4 * bankSz w := by have := C.EC.G_geom.pow_eq; omega
  have hStep : ∃ c₀_cd c_cd, ramLoad w snap₂' [b₂] = some c₀_cd ∧
      ramExec (spec := spec_out) w p maxTime c_in = ramExec w p maxTime c_cd ∧
      GlobalStateInv w c_cd ∧ c_cd.pc = C.r1HaltPC + 12 ∧ c₀_cd.data.regs = snap₂'.data.regs ∧
      c_cd.data.regs fcBit2 = (if b₂ then 1 else 0) ∧ c_cd.data.regs fcR2SavePh = 2 ∧
      (∀ u < bankSz w, c_cd.data.mem (2 * bankSz w + u) = c₀_cd.data.mem u) ∧
      (∀ a, a < 2 * bankSz w ∨ 2 * bankSz w + 2 ≤ a → c_cd.data.mem a = c_in.data.mem a) ∧
      c_cd.queries = c_in.queries ∧ c_cd.time ≤ c_in.time + 24 ∧
      (∀ rg, rg ∉ AdvHaltRegs 3 20 (by decide) (by decide) →
        c_cd.data.regs rg = c_in.data.regs rg) := by
    cases bOpt with
    | none =>
        obtain ⟨c₀, c_cd, hL, e, hG, hpc, _, _, _, hR, hB, hP, hM2, hMO, hq, ht, hFr⟩ :=
          flatAdvHaltCode_exec_fuelZero_bank (spec := spec_out) (maxTime := maxTime) (dstSz := bankSz w)
            C.EC.G_geom (flatCtrl_ne_sys 3 (by decide)) (flatCtrl_ne_sys 20 (by decide)) (by fsp_fne)
            hBGe2 hEnd2 C.hProgR1Halt snap₂' c_in hGIn hIn hFit2 hR2In.2 (by clear * - hTime; omega)
        exact ⟨c₀, c_cd, hL, e, hG, hpc, hR, hB, hP, hM2, hMO, hq, by omega, hFr⟩
    | some outBits =>
        obtain ⟨hpc, hDec, hAL, hAPEnd, hUnp⟩ := hIn
        obtain ⟨c₀, c_cd, hL, e, hG, hpc', _, _, _, hR, hB, hP, hM2, hMO, hq, ht, hFr⟩ :=
          flatAdvHaltCode_exec_halt_bank (spec := spec_out) (maxTime := maxTime) (dstSz := bankSz w)
            C.EC.G_geom (flatCtrl_ne_sys 3 (by decide)) (flatCtrl_ne_sys 20 (by decide)) (by fsp_fne)
            hBGe2 hEnd2 C.hProgR1Halt snap₂' c_in hGIn hpc (flatCli_r1Halt_aptrLt C.EC.G_geom hDec hAPEnd)
            hFit2 hR2In.2 (by clear * - hTime; omega)
        rw [show unpackWords w c_in.data.mem (c_in.data.regs regAPtr) (c_in.data.regs regALen) =
          outBits by rw [hAL]; exact hUnp] at hL hB
        exact ⟨c₀, c_cd, hL, e, hG, hpc', hR, hB, hP, hM2, hMO, hq, by omega, hFr⟩
  obtain ⟨c₀_cd, c_cd, hLoadCD, eAH, hGCD, hpcCD, hC0Regs, hBit2CD, hPh2CD,
    hMem2CD, hMemOutCD, hqCD, htCD, hFrCD⟩ := hStep
  rw [eAH]
  have hCtrlCD : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (h3 : ci ≠ 3 := by decide)
      (h20 : ci ≠ 20 := by decide),
      c_cd.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci) :=
    fun ci hci h3 h20 => hFrCD _ (flatCtrl_notMem_advHalt 3 20 ci (by decide) (by decide) hci h3 h20)
  exact C.execChDone fuelR2 rem₁ tR2 qP2 wP2 cap0' snap₂' b₂ c₀_cd hqP2' hInvPre' hFitsS2' hLoadCD
    c_cd hGCD hpcCD ((hFrCD _ (by fsp_fne)).trans hC0In) ((hFrCD _ (by fsp_fne)).trans hC1In)
    (C.baseInv_of_map hBaseIn (hCtrlCD 5) (hCtrlCD 6) (hCtrlCD 9) (fun _ _ _ => hFrCD _ (by fsp_fne))
      fun a ha => hMemOutCD a (Or.inr (by rcases ha with ⟨_, _⟩ | h; omega; unfold topSlot28 slotBase at h; omega)))
    ((hCtrlCD 2).trans hP0In) hBit2CD hPh2CD
    ⟨fun i => ((hFrCD _ (flatFA_notMem_advHalt 3 20 (by decide) (by decide) _
        (by have := i.isLt; simp; omega) (by have := i.isLt; simp; omega))).trans (hR2In.1 i)).trans
        (congrFun hC0Regs.symm i), hMem2CD⟩
    (by rw [hqCD]; exact hQ) (by clear * - htCD hTime; omega)
private structure R1PauseData (C : C1Ctx) (g1KindOK : Fin K₁ → Prop) (p₁ : RAMProgram R₁.r)
    (T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max tR2_0 qP2_0 wP2_0 tReserve phVal : ℕ) (rem₁_0 : Fin K₁ → ℕ)
    (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop) (c_in : FlatCliCfg r_A) where
  g1q : G₁.Domain
  (chBits remCtx : List Bool)
  ctx : PrefixCtx
  snap₂' : RAMSnapshot R₂.r
  c_R1 : RAMCfg R₁.r
  (fuelR1 k1 qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' : ℕ)
  (ptr1 len1 outR1 outLen1 : Fin R₁.r)
  rem₁' : Fin K₁ → ℕ
  c_pe : FlatCliCfg r_A
  hChLen : chBits.length ≤ nChMax
  hDecCtx : BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remCtx)
  htR1_u : c_R1.time ≤ tR1_0
  hqP1_u : qP1_u ≤ qP1_0
  hqG1_u : qG1_u + 1 ≤ qG1_0
  hwP1_u : wP1_u ≤ wP1_0
  htR2' : tR2' ≤ tR2_0
  hqP2' : qP2' ≤ qP2_0
  hwP2' : wP2' ≤ wP2_0
  hInvPaused : InvPaused g1q rem₁' tR2' qP2' wP2' snap₂'
  hPausedR1 : FlatCliPausedR1OKAt (Pt := Pt) (ℓ := ℓ) G₁ w T₁ r1S
    p₁ ansG1 n_1 kindOf1 g1KindOK qG_max g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP1_u qG1_u wP1_u
    rem₁_0 rem₁' post₁
  hPBase : flatCliPausedR1Base w slotWords n_1 r1InHi3 p₁ T₁ hr₁ hr₂ phVal g1q snap₂' c_R1
    ptr1 len1 outR1 outLen1 k1 c_pe.data.mem (fun k => c_pe.data.regs (fA k))
  hGPe : GlobalStateInv w c_pe
  hpcPe : c_pe.pc = C.extractCtxPC
  hC0Pe : c_pe.data.regs (capReg 0) = cap0'
  hC1Pe : c_pe.data.regs (capReg 1) = cap1
  hAPPe : c_pe.data.regs regAPtr = flatSlot w slotWords 3
  hUnpCh : unpackWords w c_pe.data.mem (flatSlot w slotWords 3) chBits.length = chBits
  hFrPe : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → rg ≠ fcPaused → c_pe.data.regs rg = c_in.data.regs rg
  hMemFrPe : ∀ a, FlatCliR1MemFrame w slotWords a r1InHi3 → c_pe.data.mem a = c_in.data.mem a
  hQPe : c_pe.queries = c_in.queries + qP1_u + (qP2_0 - qP2')
  hTimePe : c_pe.time + r1Cost (tR1_0 - c_R1.time) (qP1_0 - qP1_u) (qG1_0 - (qG1_u + 1))
      (wP1_0 - wP1_u) + r2Cost tR2' qP2' wP2' + (tReserve - 11 * (nChMax / w)) ≤ maxTime
private theorem Cli1CCtx.execPaused (C : C1Ctx)
    {g1KindOK : Fin K₁ → Prop} {p₁ : RAMProgram R₁.r}
    {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max tR2_0 qP2_0 wP2_0 tReserve phVal : ℕ}
    {rem₁_0 : Fin K₁ → ℕ} {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {c_in : FlatCliCfg r_A}
    (P : R1PauseData C g1KindOK p₁ T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max tR2_0 qP2_0 wP2_0 tReserve
      phVal rem₁_0 post₁ c_in)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (hCtxEq : o.1 = P.ctx) (hBaseIn : C.BaseInv c_in)
    (hQPe : P.c_pe.queries + (Q_P1_tot + Q_P2_tot + extraSubQ) ≤ 2 * (Q_P1_tot + Q_P2_tot) + extraSubQ)
    (hTimePe : P.c_pe.time + 16153 + (S.minCost callerBase o + extraSubTime) + postReserve ≤ maxTime)
    (hInitMid : ∀ c_nxt : FlatCliCfg r_A,
      (∀ (ci : ℕ) (hci : ci < 32 := by decide)
        (_hNot : ci ∉ ([0, 1, 2, 8, 13, 14, 15, 20] : List ℕ) := by decide),
        c_nxt.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci)) →
      (∀ a < 12 * bankSz w, c_nxt.data.mem a = P.c_pe.data.mem a) →
      (∀ rg, rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] :
        List _) → c_nxt.data.regs rg = P.c_pe.data.regs rg) →
      flatCliPausedR1Base w slotWords n_1 r1InHi3 p₁ T₁ hr₁ hr₂ phVal P.g1q P.snap₂' P.c_R1
        P.ptr1 P.len1 P.outR1 P.outLen1 P.k1 c_nxt.data.mem (fun k => c_nxt.data.regs (fA k)) →
      S.baseInitP0 o c_nxt.data.mem (fun k => c_nxt.data.regs (fA k))) :
    CQB P.cap0' cap1 (execQ P.c_pe) (foldS1 (pure (decodeOrDefault dfltCtx P.chBits, o.2))) := by
  have hDecEq : decodeOrDefault dfltCtx P.chBits = o.1 := by
    rw [hCtxEq]; unfold decodeOrDefault; rw [P.hDecCtx]
  rw [simulateQ_pure, foldSub_pure, hDecEq, Prod.mk.eta]
  obtain ⟨c_nxt, eNxt, hGNxt, hpcNxt, hCtxNxt, hMemNxtOut, hT28Nxt, hQNxt, htNxt, hFrNxt⟩ :=
    flatExtractCtx_and_jump_exec (spec_out := spec_out) (maxTime := maxTime) C.EC.G_geom S.hSlot768
      C.hInSlot C.hProgExt C.hpJmpNext x P.ctx P.remCtx P.chBits.length P.c_pe P.hGPe P.hpcPe
      (by rw [P.hAPPe]; have := flatSlot_end_le_four_bank C.EC.G_geom (s := 3) (by decide)
          have := S.hSlot768; omega)
      (by rw [P.hAPPe, P.hUnpCh]; exact P.hDecCtx)
      (flatCli_t28_congr hBaseIn.hT28 fun _ _ => P.hMemFrPe _ (memFr_t28 C.EC.G_geom))
      (by clear * - hTimePe; omega)
  rw [eNxt]
  have hFrCtrlP : ∀ (ci : ℕ) (hci : ci < 32) (hNot : ci ∉ ([0, 1, 2, 8, 13, 14, 15, 20] : List ℕ)),
      c_nxt.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    rcases hNot with ⟨n0, n1, n2, n8, n13, n14, n15, n20⟩
    exact (hFrNxt (flatCtrl ci hci) (by simp [flatCtrl_ne_sys])).trans
      (P.hFrPe (flatCtrl ci hci)
        (flatCliR1RegFrame_flatCtrl ci hci (by simp [n0, n1, n8, n13, n14, n15, n20]))
        (flatCtrl_ne_flatCtrl hci (by decide) n2))
  have hRegsEq : (fun k => c_nxt.data.regs (fA k)) = (fun k => P.c_pe.data.regs (fA k)) :=
    funext fun k => hFrNxt (fA k) (by simp [regStage, regALen, regOutPtr, regSrcB, regCur,
      regTmp1, regTmp2, regTmp3, (sysReg_ne_fA _ _ _).symm])
  have hBase := flatCliPausedR1Base_pres C.EC.G_geom S.hSlotG1
    (fun a ha => hMemNxtOut a (by omega)) (hRegsEq ▸ P.hPBase)
  exact C.hCont o P.cap0' cap1 c_nxt hGNxt
    ⟨⟨hInitMid c_nxt hFrCtrlP hMemNxtOut hFrNxt hBase, by dsimp only; rw [hCtxEq]; exact hCtxNxt⟩,
     fun a h1 h2 =>
       have ha12 := hiMem_lt12 (C := C) h2
       (hMemNxtOut a ha12).trans ((P.hMemFrPe a (memFr_hi h1 ha12)).trans (hBaseIn.hHiM a h1 ha12)),
     fun i h1 h2 => (hFrNxt (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans
       ((P.hFrPe (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2) (by fsp_fne)).trans
         (hBaseIn.hHiFR i h1 h2))⟩
    hpcNxt ((hFrNxt (capReg 0) (by simp [capReg_ne_sys])).trans P.hC0Pe)
    ((hFrNxt (capReg 1) (by simp [capReg_ne_sys])).trans P.hC1Pe)
    rfl hT28Nxt (by clear * - hTimePe htNxt; omega) (by rw [hQNxt]; exact hQPe)
private theorem Cli1CCtx.execAbort (C : C1Ctx) (cap0 : ℕ) (c_ab : FlatCliCfg r_A)
    (hGAb : GlobalStateInv w c_ab) (hpcAb : c_ab.pc = C.extractCtxPC + 27)
    (hC0Ab : c_ab.data.regs (capReg 0) = cap0) (hC1Ab : c_ab.data.regs (capReg 1) = cap1)
    (hBaseAb : C.BaseInv c_ab) (hQAb : c_ab.queries ≤ Q_P1_tot + Q_P2_tot)
    (hTimeAb : c_ab.time + 5000 + extraSubTime + postReserve ≤ maxTime) :
    CQB cap0 cap1 (execQ c_ab) (K_next (zeroPrefixCtx, .aborted)) := by
  have hW768 : wordsFor w 768 ≤ 768 := wordsFor_le_self w 768
  obtain ⟨c_nxt, eNxt, hGNxt, hpcNxt, hP2Nxt, hCtxNxt, hMemNxt, hT28Nxt, hqNxt, htNxt, hFrNxt⟩ :=
    flatAbortStage1_exec (spec_out := spec_out) (maxTime := maxTime) C.EC.G_geom S.hSlot768
      C.hProgAbZero C.hpAbSet C.hpAbJmp x c_ab hGAb hpcAb hBaseAb.hT28
      (by clear * - hW768 hTimeAb; omega)
  rw [eNxt]
  have hFrC : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (h2 : ci ≠ 2 := by decide),
      c_nxt.data.regs (flatCtrl ci hci) = c_ab.data.regs (flatCtrl ci hci) := fun ci hci h2 =>
    hFrNxt _ (flatCtrl_ne_flatCtrl hci (by decide) h2) (by fsp_fne) (by fsp_fne)
  exact C.hCont (zeroPrefixCtx, .aborted) cap0 cap1 c_nxt hGNxt
    ⟨⟨⟨(hFrC 5).trans hBaseAb.hB1, (hFrC 6).trans hBaseAb.hB2, (hFrC 9).trans hBaseAb.hF2,
       hP2Nxt⟩, hCtxNxt⟩,
     fun a h1 h2 =>
       have ha12 := hiMem_lt12 (C := C) h2
       (hMemNxt a ha12).trans (hBaseAb.hHiM a h1 ha12),
     fun i h1 h2 => (hFrNxt _ (by fsp_fne) (by fsp_fne) (by fsp_fne)).trans (hBaseAb.hHiFR i h1 h2)⟩
    hpcNxt ((hFrNxt _ (by fsp_fne) (by fsp_fne) (by fsp_fne)).trans hC0Ab)
    ((hFrNxt _ (by fsp_fne) (by fsp_fne) (by fsp_fne)).trans hC1Ab)
    rfl hT28Nxt (by dsimp only [FlatCliSpecAt.minCost]; clear * - hW768 htNxt hTimeAb; omega)
    (by rw [hqNxt]; clear * - hQAb; omega)
/-! ## §2. Stage-1 `R₁` Phase Execution Engine (`Cli1CCtx.execR1`) via `flatCliR1Exec_gen` -/
private structure R1S1St (K₁ r₂ : ℕ) where
  (qF tR2 qP2 wP2 : ℕ)
  rem₁ : Fin K₁ → ℕ
  snap₂ : RAMSnapshot r₂
private structure Cli1CCtx.R1Extra (_C : C1Ctx) (g1KindOK : Fin K₁ → Prop)
    (tR1_0 qP1_0 qG1_0 wP1_0 tR2_0 qP2_0 wP2_0 qFuel₁_0 tReserve : ℕ) (rem₁_0 : Fin K₁ → ℕ)
    (c_in : FlatCliCfg r_A)
    (tU qP qG wP _cap0 cap1' : ℕ) (st : R1S1St K₁ R₂.r) (c_L : FlatCliCfg r_A) : Prop where
  hC1 : cap1' = cap1
  hFL : st.qF ≤ qFuel₁_0
  htR2 : st.tR2 ≤ tR2_0
  hqP2 : st.qP2 ≤ qP2_0
  hwP2 : st.wP2 ≤ wP2_0
  hDec : RemDecN g1KindOK qG rem₁_0 st.rem₁
  hIP : InvPre st.qF st.rem₁ st.tR2 st.qP2 st.wP2 st.snap₂
  hFS2 : RAMDataFits w st.snap₂.data
  hFr : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_L.data.regs rg = c_in.data.regs rg
  hMem : ∀ a, FlatCliR1MemFrame w slotWords a r1InHi3 → c_L.data.mem a = c_in.data.mem a
  hQ : c_L.queries = c_in.queries + qP + (qP2_0 - st.qP2)
  hTm : c_L.time + r1Cost (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) +
    r2Cost st.tR2 st.qP2 st.wP2 + tReserve ≤ maxTime
private theorem Cli1CCtx.execR1_g1Query (C : C1Ctx)
    {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max tR2_0 qP2_0 wP2_0 qFuel₁_0 tReserve : ℕ}
    {g1KindOK : Fin K₁ → Prop} {phIdx : Fin 3} {p₁ : RAMProgram R₁.r}
    {rem₁_0 : Fin K₁ → ℕ} {c_in : FlatCliCfg r_A}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)}
    {onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)}
    (htResLe : flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16320 + 11 * (nChMax / w) +
      extraSubTime + postReserve ≤ tReserve)
    (hwP2Le : wP2_0 ≤ W_P2_tot) (hKindBound : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (hBaseIn : C.BaseInv c_in) (hPhIn : c_in.data.regs fcR1SavePh = phIdx.val)
    (hQIn : c_in.queries + qP1_0 + qP2_0 ≤ Q_P1_tot + Q_P2_tot)
    (hOnPause : ∀ (P : R1PauseData C g1KindOK p₁ T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max
        tR2_0 qP2_0 wP2_0 tReserve phIdx.val rem₁_0 post₁ c_in),
      CQB P.cap0' cap1 (execQ P.c_pe)
        (foldS1 (onPause P.g1q P.chBits P.snap₂' P.c_R1 P.fuelR1
          P.ptr1 P.len1 P.outR1 P.outLen1 P.k1)))
    (Q : FlatCliR1G1PosCtx C.EC kindOf1 g1KindOK phIdx p₁ T₁ tR1_0 qP1_0 qG1_0 qG_max wP1_0
      post₁ R1S1St.qF R1S1St.snap₂
      (C.R1Extra g1KindOK tR1_0 qP1_0 qG1_0 wP1_0 tR2_0 qP2_0 wP2_0 qFuel₁_0 tReserve rem₁_0 c_in))
    (hResumeG1 : ∀ (R : FlatCliR1G1RetCtx Q),
      CQB R.cap0'' R.cap1'' (execQ R.c_rt)
        (foldS1 (s1R1(p₁, T₁) onPause (fun sn => chDoneC(false, sn)) (pure (zeroPrefixCtx, .aborted))
          onHalt Q.f (relocQNextCfg w Q.c₀ Q.ptr Q.len Q.outR Q.outLen
            (BitCodec.encode (⟨.inr Q.g1q, R.ans₁⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')))
          R.st'.qF R.st'.snap₂))) :
    CQB Q.cap0' Q.cap1' (execQ Q.c_rq)
      (foldS1 (s1R1(p₁, T₁) onPause (fun sn => chDoneC(false, sn)) (pure (zeroPrefixCtx, .aborted))
        onHalt (Q.f + 1) Q.c₀ Q.st.qF Q.st.snap₂)) := by
  have hw0 : 0 < w := by have := C.EC.G_geom.hw_lo; omega
  rcases Q with ⟨f, tU, qP, qG, wP, cap0', cap1', qF', k, ⟨qF, tR2, qP2, wP2, rem₁, snap₂⟩,
    c₀, c_pre, c_q, c_rq, ptr, len, outR, outLen, g1q, rem, hQF, hFitsC0_k, ⟨hkSite, hSiteEq⟩,
    hpQ, hTimeEq, hPreT, hQA, hFitQ, hIco, hDec, hKind1, hLenG1, hRawLen, htU, hqP, hqG1,
    hqGMax, hwP, hAnsAll, hB, hEx, htQ, hqQ, hmemQ, hRegsQ, hMemQ, hFrQ, hGRq, hpcRq,
    hFRq, hSORq, hSRRq, hSLRq, hPh2Rq, hmemRq, hqRq, htRq, hFrRq⟩
  dsimp only at hQF hB hEx hResumeG1 ⊢; subst hQF
  rcases hEx with ⟨hC1Eq, hFL, htR2, hqP2, hwP2, hDecN, hIP, hFS2, hFr, hMem, hQ, hTm⟩
  dsimp only at hFL htR2 hqP2 hwP2 hQ hTm; rw [hC1Eq] at hB ⊢
  obtain ⟨⟨c₀_p, hLoadP, hHP⟩, hCP⟩ :=
    S.hR2Pre qF' rem₁ tR2 qP2 wP2 snap₂ g1q hIP (remDecN_pos hKindBound hDecN (by omega) hKind1) hLenG1
  obtain ⟨_, _, _, hRegsP, hMemP⟩ := flatRamLoad_props hLoadP
  obtain ⟨hMem2Rq, _, hSlot2Rq⟩ :=
    flatR1GameQ_mem_props (mem₂ := snap₂.data.mem) hw0 hmemRq (fun u hu => hmemQ ▸ hB.hM2 u hu)
  have hMemOutQ := flatR1GameQ_mem_out_hi3 C.EC.G_geom C.EC.hSlotG1 C.EC.hBankG1
    (BitCodec.encode g1q) hLenG1 c_q.data.mem
  have hMemRqFrame : ∀ a, FlatCliR1MemFrame w slotWords a r1InHi3 → c_rq.data.mem a = c_in.data.mem a :=
    fun a ha => by
      have := flatCliAdvLim_le_two w r1InHi3
      have := flatSlot_end_le_four_bank C.EC.G_geom (s := 4) (by decide)
      rw [hmemRq, hMemOutQ a (by
        rcases ha with h | ⟨h1, h2⟩ | ⟨h1, _⟩ | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inr (by unfold hubBuf2Addr at h; omega))), hmemQ]
      exact hMem a ha
  have hFrRqIn : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_rq.data.regs rg = c_in.data.regs rg :=
    fun rg hrg => (hFrRq rg (flatCliR1RegFrame_notMem_r1GameQ hrg)).trans
      ((hFrQ rg (flatCliR1RegFrame_notMem_qRegs hrg)).trans (hFr rg hrg))
  have hMulG := mul_sub_succ_split r1G1Cost qG1_0 qG hqG1
  have hDiv1 := Nat.div_le_div_right (c := w) hLenG1
  have hGDef : r1G1Cost = 160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) +
      2 * flatCliDispR1 R₁ := rfl
  have hKFind := advQuerySitesAux_findIdx_eq 0 p₁ k hkSite c₀.pc ptr len outR outLen hSiteEq
  let contPre : List Bool → RAMCfg R₂.r → OracleComp (unifSpec + spMS) CliCtx :=
    fun outBits c₂' => match outBits with
    | [] => pure (zeroPrefixCtx, .aborted)
    | true :: chBits => onPause g1q chBits ⟨c₂'.data, c₂'.touched⟩ c₀ f ptr len outR outLen k
    | false :: respBits =>
        let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q respBits⟩ : Σ q', (spMG).Range q')
        let c₀' := relocQNextCfg w c₀ ptr len outR outLen bits
        if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) then
          if c₀'.time ≤ T₁ then s1R1Std(p₁, T₁, onPause) onHalt f c₀' qF' ⟨c₂'.data, c₂'.touched⟩
          else pure (zeroPrefixCtx, .aborted)
        else pure (zeroPrefixCtx, .aborted)
  rw [show s1R1Std(p₁, T₁, onPause) onHalt (f + 1) c₀ (qF' + 1) snap₂ =
      (ramRunWithin (spec := spMS) w RAMMacros.none R₂.handlePreP
          (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q) (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q) c₀_p
        >>= fun res => match res with
          | some (out, c₂') => contPre out c₂' | none => pure (zeroPrefixCtx, .aborted)) by
      conv_lhs => unfold flatCliStage1R1Run
      simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte, flatEvalRAMPhase_eq_runWithin hLoadP, bind_assoc]
      exact bind_congr fun
        | none => by simp
        | some ⟨[], _⟩ | some ⟨false :: _, _⟩ => by simp [contPre]
        | some ⟨true :: _, _⟩ => by simp [contPre, hKFind],
    simulateQ_bind, foldSub_bind,
    foldSub_congr_halt (K₂ := fun res _ => match res with
        | some (out, c₂') => foldS1 (contPre out c₂') | none => K_next (zeroPrefixCtx, .aborted))
      fun | none, ⟨⟩ => by simp [simulateQ_pure, foldSub_pure] | some _, ⟨⟩ => rfl]
  let tResR2 := r1Cost (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - (qG + 1)) (wP1_0 - wP) +
    (21 * (n_1 + nAns_1) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ + 70) + tReserve
  have hRq (rg) (h1 : rg ∉ R1GameQRegs 8 (by decide) := by fsp_fne)
      (h2 : rg ∉ (QRegs : List _) := by fsp_fne) := (hFrRq rg h1).trans (hFrQ rg h2)
  refine C.toR2Env.exec 1 (by simp) (by decide) (C.extractCtxPC + 122) C.preAbortChkPC
    R₂.handlePreP rfl S.hR2PreSitesFit (flatModelDispR_ge_pre R₂) C.hProgR2Pre
    (tReserve := tResR2) Rel_final (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
    (fun out c₂' => foldS1 (contPre out c₂')) (K_next (zeroPrefixCtx, .aborted))
    (fun _ _ _ _ _ _ => r2Post4) (hwP2.trans hwP2Le)
    snap₂ (BitCodec.encode g1q) c₀_p hLoadP hFS2 hHP (hCP c₀_p hLoadP) cap0' cap1 c_rq hGRq hpcRq
    ((hRq _).trans hB.hC0) ((hRq _).trans hB.hC1)
    ((hRq _ (flatFA_notMem_r1GameQ 8 (by decide) _ (by dsimp only; decide))).trans hB.hB2) hPh2Rq
    (fun i => ((hRq _ (flatFA_notMem_r1GameQ 8 (by decide) _ (by have := i.isLt; simp; omega))).trans
      (hB.hR2 i)).trans (congrFun hRegsP.symm i))
    (fun u hu => (hMem2Rq u hu).trans (congrFun hMemP.symm u))
    (by dsimp only [tResR2]; clear * - htRq htQ hTm hMulG hGDef hLenG1 hDiv1; omega) ?_
  intro outBits c₂' tU2 qP2_u wP2_u cap0'' c_ex2 hPost2 hFitsC2' htU2 hqP2_u hwP2_u hGEx2 hpcEx2
    hC0Ex2 hC1Ex2 hALEx2 hAPGe2 hAPEnd2 hUnp2 hR2Ex2 hMem2Ex2 hFrEx2 hMemOut2 hQEx2 hTimeEx2
  have hFrEx2In : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_ex2.data.regs rg = c_in.data.regs rg :=
    fun rg hrg => (hFrEx2 rg hrg.1 hrg.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.1 hrg.2.1
      hrg.2.2.2.1 hrg.2.2.1 hrg.2.2.2.2.2.1).trans (hFrRqIn rg hrg)
  have hMemEx2In : ∀ a, FlatCliR1MemFrame w slotWords a r1InHi3 → c_ex2.data.mem a = c_in.data.mem a :=
    fun a ha => (hMemOut2 a (memFr_out2 C.EC.G_geom ha)).trans (hMemRqFrame a ha)
  cases outBits with
  | nil =>
      let c_ab : FlatCliCfg r_A :=
        ⟨C.extractCtxPC + 27, c_ex2.data, c_ex2.time + 1, c_ex2.queries, c_ex2.touched⟩
      rw [show ramExec (spec := spec_out) w p maxTime c_ex2 = ramExec w p maxTime c_ab by
        simpa [c_ab, hpcEx2] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime) c_ex2
          (hpcEx2 ▸ C.hpAbChk) (by rw [hALEx2, hGEx2.hZero]; rfl)
          (by dsimp [tResR2] at hTimeEx2; clear * - hTimeEx2 htResLe; omega)]
      dsimp only [contPre]; rw [simulateQ_pure, foldSub_pure]
      exact C.execAbort cap0'' c_ab { hGEx2 with } rfl hC0Ex2 hC1Ex2
        (C.baseInv_of_r1Frame hBaseIn hFrEx2In hMemEx2In)
        (by dsimp [c_ab]; rw [hQEx2, hqRq, hqQ, hQ]; clear * - hQIn hqP hqP2 hqP2_u; omega)
        (by dsimp [c_ab, tResR2] at hTimeEx2 ⊢; clear * - hTimeEx2 htResLe; omega)
  | cons tag tl =>
      let c_pe0 : FlatCliCfg r_A :=
        ⟨C.preAbortChkPC + 1, c_ex2.data, c_ex2.time + 1, c_ex2.queries, c_ex2.touched⟩
      have eBr : ramExec (spec := spec_out) w p maxTime c_ex2 = ramExec w p maxTime c_pe0 := by
        simpa [c_pe0, hpcEx2] using exec_branch_eq_false (spec := spec_out) (maxTime := maxTime)
          c_ex2 (hpcEx2 ▸ C.hpAbChk) (by rw [hALEx2, hGEx2.hZero]; simp)
          (by dsimp [tResR2] at hTimeEx2; clear * - hTimeEx2 htResLe; omega)
      have hS2G := flatSlot_ge_three_bank w slotWords 2
      have hS2E := flatSlot_end_le_four_bank C.EC.G_geom (s := 2) (by decide)
      have hS3G := flatSlot_ge_three_bank w slotWords 3
      have hS3E := flatSlot_end_le_four_bank C.EC.G_geom (s := 3) (by decide)
      have hL2 := (wordsFor_mono w (by omega :
        (BitCodec.encode g1q).length + 1 ≤ n_1 + nAns_1 + 2)).trans C.EC.hSlotG1
      have hSlot2Ex2 : unpackWords w c_ex2.data.mem (flatSlot w slotWords 2)
          ((BitCodec.encode g1q).length + 1) = true :: BitCodec.encode g1q :=
        (unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj =>
          hMemOut2 _ (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))).trans
          (hSlot2Rq (le_trans (Nat.add_le_add_left (wordsFor_mono w hLenG1) 1) C.EC.hBankG1) hL2)
      have hR1Ex2 : FlatR1BAt r1B r1S hr₁ c₀.data c_ex2 :=
        ⟨fun i => (fsp_r2s1_fr_r1 hFrEx2 i).trans
            ((hFrRq _ (flatFA_notMem_r1GameQ 8 (by decide) _
              (by have := i.isLt; simp; omega))).trans (hRegsQ i)),
         fun u hu => flatCliR1_mem_after_gameQ C.EC.G_geom C.EC.hSlotG1 C.EC.hBankG1 hLenG1 hmemRq
           (fun a ha => hMemOut2 a (by
             have := flatSlot_end_le_four_bank C.EC.G_geom (s := 1) (by decide)
             rcases ha with h | ⟨h1, _⟩ | ⟨h1, h2⟩
             · exact Or.inl h
             · exact Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩)
             · exact Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩)))
           hMemQ hu⟩
      have hPreTag : wordsFor w tl.length ≤ slotWords ∧ Fits w (tl.length + 1) ∧
          c_pe0.time + (11 * (tl.length / w) + 24) ≤ maxTime := by
        cases tag with
        | true =>
            obtain ⟨hChLen, _, _⟩ := hPost2.2.2.2.2
            have hFC := S.hFitCh; have := Nat.div_le_div_right (c := w) hChLen
            exact ⟨(wordsFor_mono w hChLen).trans S.hSlotCh, by unfold Fits at hFC ⊢; omega,
              by dsimp [c_pe0, tResR2] at hTimeEx2 ⊢; clear * - hTimeEx2 htResLe this; omega⟩
        | false =>
            obtain ⟨hRespLen, _, _⟩ := hPost2.2.2.2.2
            have hRespMax : tl.length ≤ nAns_1 := le_trans hRespLen (C.EC.hAnsG1Le g1q hLenG1)
            have hFG := C.EC.hFitG1; have := Nat.div_le_div_right (c := w) hRespMax
            exact ⟨(wordsFor_mono w (by omega : tl.length ≤ n_1 + nAns_1 + 2)).trans C.EC.hSlotG1,
              by unfold Fits at hFG ⊢; omega,
              by dsimp [c_pe0, tResR2] at hTimeEx2 ⊢; clear * - hTimeEx2 this; omega⟩
      obtain ⟨c_pe, ePe, hGPe, hpcPe, hAPPe, hALPe, hP1Pe, hPFPe, hmemPe, hqPe, htPe, hFrPe⟩ :=
        flatPreExitCode_exec (spec := spec_out) (maxTime := maxTime) C.EC.G_geom C.hProgPreEx
          tag tl c_pe0 { hGEx2 with } rfl (by simpa [c_pe0, hALEx2] using hUnp2)
          (by simpa [c_pe0, hALEx2] using hAPEnd2) hPreTag.1
          (by simpa [c_pe0, hALEx2] using hPreTag.2.1) hPreTag.2.2
      rw [eBr, ePe]; dsimp only [contPre]
      have hUnpS3 : unpackWords w c_pe.data.mem (flatSlot w slotWords 3) tl.length = tl :=
        hmemPe ▸ unpackWords_writeWords_packBits hw0 _ _ _
      have hUnpS2Pe : unpackWords w c_pe.data.mem (flatSlot w slotWords 2)
          ((BitCodec.encode g1q).length + 1) = true :: BitCodec.encode g1q :=
        (unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj => by
          rw [hmemPe, writeWords_out _ (flatSlot w slotWords 3) _ _ (Or.inl (by unfold flatSlot; omega))]).trans
          hSlot2Ex2
      have hMemPeIn : ∀ a, FlatCliR1MemFrame w slotWords a r1InHi3 → c_pe.data.mem a = c_in.data.mem a :=
        fun a ha => by
          rw [hmemPe, writeWords_out _ (flatSlot w slotWords 3) _ a (by
            rw [packBits_length hw0]
            exact (memFr_out3 C.EC.G_geom ha).imp id (by have := hPreTag.1; omega))]
          exact hMemEx2In a ha
      have hPeCtrl : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (n0 : ci ≠ 0 := by decide)
          (n1 : ci ≠ 1 := by decide) (n2 : ci ≠ 2 := by decide),
          c_pe.data.regs (flatCtrl ci hci) = c_rq.data.regs (flatCtrl ci hci) :=
        fun ci hci n0 n1 n2 =>
          (hFrPe _ (flatFA_notMem_preExit _ (flatCtrl_ne_flatCtrl hci (by decide) n2))).trans
            (fsp_r2s1_fr_ctrl hFrEx2 ci hci (by simp [n0, n1]))
      have hC0Pe : c_pe.data.regs (capReg 0) = cap0'' := (hFrPe _ (by fsp_fne)).trans hC0Ex2
      have hC1Pe : c_pe.data.regs (capReg 1) = cap1 := (hFrPe _ (by fsp_fne)).trans hC1Ex2
      have hR1Pe : FlatR1BAt r1B r1S hr₁ c₀.data c_pe :=
        ⟨fun i => (hFrPe _ (flatFA_notMem_preExit _ (by fsp_fne))).trans (hR1Ex2.1 i),
         fun u hu => by
           have hDSl := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
           have hS3 : flatSlot w slotWords 3 = 3 * bankSz w + 3 * slotWords := by unfold flatSlot; omega
           rw [hmemPe, writeWords_out _ (flatSlot w slotWords 3) _ _ (by
             rw [packBits_length hw0]; have := hPreTag.1
             rcases hDSl with h | h <;> [left; right] <;> omega)]
           exact hR1Ex2.2 u hu⟩
      have hR2Pe : FlatR2B w hr₂ c₂'.data c_pe :=
        ⟨fun i => (hFrPe _ (flatFA_notMem_preExit _ (by fsp_fne))).trans (hR2Ex2 i),
         fun u hu => by rw [hmemPe, writeWords_out _ (flatSlot w slotWords 3) _ _ (Or.inl (by omega))]
                        exact hMem2Ex2 u hu⟩
      cases tag with
      | true =>
          obtain ⟨hChLen, ⟨ctx, remCtx, hDecCtx⟩, hInvP⟩ := hPost2.2.2.2.2
          have hDivCh := Nat.div_le_div_right (c := w) hChLen
          have hOutRLt : c₀.data.regs outR < r1S := by
            obtain ⟨a₁, ha₁⟩ := S.hShortNEG1 g1q
            exact flatOutR_lt_of_ico_cons hw0 (hAnsAll a₁ ha₁).2.2.2.1
          exact hOnPause ⟨g1q, tl, remCtx, ctx, ⟨c₂'.data, c₂'.touched⟩, c₀, f, k, qP, qG, wP,
            tR2 - tU2, qP2 - qP2_u, wP2 - wP2_u, cap0'', ptr, len, outR, outLen,
            Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1), c_pe, hChLen, hDecCtx,
            hTimeEq ▸ htU, hqP, hqG1, hwP, by omega, by omega, by omega, hInvP,
            ⟨hKindBound, remDecN_step hKindBound hDecN (by omega) hKind1,
              fun a ha => let ⟨h1, h2, h3, h4, h5, h6⟩ := hAnsAll a ha
                ⟨h1, h2, h3, h4, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => h.1) h5, h6⟩⟩,
            ⟨hP1Pe rfl, (hPeCtrl 16).trans ((hFrRqIn fcR1SavePh (flatCliR1RegFrame_flatCtrl 16)).trans hPhIn),
             hR2Pe.1, hR2Pe.2, hR1Pe.1, hR1Pe.2, hOutRLt, (hPeCtrl 13).trans hSORq,
             (hPeCtrl 14).trans hSRRq, (hPeCtrl 15).trans (hSLRq.trans hRawLen.symm),
             hRawLen.symm ▸ hUnpS2Pe, hFitsC2', hFitsC0_k, ⟨hkSite, hSiteEq⟩, hpQ, hRawLen, hLenG1,
             hPreT, hQA, hFitQ, hIco⟩,
            hGPe, hpcPe, hC0Pe, hC1Pe, hAPPe, hUnpS3,
            fun rg hrg hNeP => (hFrPe rg (flatCliR1RegFrame_notMem_preExit hrg hNeP)).trans
              (hFrEx2In rg hrg),
            hMemPeIn,
            by rw [hqPe]; dsimp [c_pe0]; rw [hQEx2, hqRq, hqQ, hQ]; clear * - hqP2 hqP2_u; omega,
            by dsimp [c_pe0, tResR2] at htPe hTimeEx2 ⊢; rw [hTimeEq]
               clear * - htPe hTimeEx2 hDivCh htResLe; omega⟩
      | false =>
          obtain ⟨hRespLen, hPairEnc, hIPNext⟩ := hPost2.2.2.2.2
          have hRespMax : tl.length ≤ nAns_1 := le_trans hRespLen (C.EC.hAnsG1Le g1q hLenG1)
          have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q tl) :=
            shortAnsAt_of_pair_encode_append hRespLen hPairEnc
          obtain ⟨hFA1, hFA2, hTA1, _⟩ := hAnsAll (ws₂.game.decR g1q tl) hShort1
          simp only [hFA1, hFA2, and_self, hTA1, ↓reduceIte]
          have hDivA := Nat.div_le_div_right (c := w) hRespMax
          have hFrRtIn : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg →
              c_pe.data.regs rg = c_in.data.regs rg := fun rg hrg => by
            by_cases hp : rg = fcPaused
            · subst hp; exact (hPFPe rfl).trans (hFrEx2In fcPaused hrg)
            · exact (hFrPe rg (flatCliR1RegFrame_notMem_preExit hrg hp)).trans (hFrEx2In rg hrg)
          refine hResumeG1 ⟨ws₂.game.decR g1q tl, tl,
            ⟨qF', tR2 - tU2, qP2 - qP2_u, wP2 - wP2_u,
              Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1),
              ⟨c₂'.data, c₂'.touched⟩⟩,
            cap0'', cap1, c_pe, hShort1, hPairEnc, hRespLen, hGPe, hpcPe, hC0Pe, hC1Pe,
            (hFrRtIn fcBank1 (flatCliR1RegFrame_flatCtrl 5)).trans hBaseIn.hB1,
            (hFrRtIn fcBank2 (flatCliR1RegFrame_flatCtrl 6)).trans hBaseIn.hB2,
            (hFrRtIn fcR1SavePh (flatCliR1RegFrame_flatCtrl 16)).trans hPhIn,
            (hPeCtrl 8).trans hFRq, (hPeCtrl 13).trans hSORq, (hPeCtrl 14).trans hSRRq,
            (hPeCtrl 15).trans hSLRq, hALPe, hUnpS2Pe, by rw [hAPPe]; exact hUnpS3,
            by rw [hAPPe]; omega,
            by rw [hAPPe]; have : flatSlot w slotWords 3 = 3 * bankSz w + 3 * slotWords := by unfold flatSlot; omega
               have := hPreTag.1; omega,
            hR1Pe, hR2Pe,
            by dsimp [c_pe0, tResR2] at htPe hTimeEx2 ⊢; clear * - htPe hTimeEx2 hLenG1 hRespMax hDivA; omega,
            fun c_gr c_after hMemA hMemOutGr hQA' htA hFrGr hFrA =>
              ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
                by dsimp only; omega, remDecN_step hKindBound hDecN (by omega) hKind1, hIPNext,
                hFitsC2',
                fun rg hrg => (hFrA rg (regFr_ne_tmp1 hrg) (hrg.2.2.2.2.1 outLen)).trans
                  ((hFrGr rg (flatCliR1RegFrame_notMem_gameRet hrg)).trans (hFrRtIn rg hrg)),
                fun a ha => by rw [hMemA, hMemOutGr a (memFr_out1 C.EC.G_geom ha)]; exact hMemPeIn a ha,
                by rw [hQA', hqPe]; dsimp [c_pe0]; rw [hQEx2, hqRq, hqQ, hQ]; clear * - hqP2 hqP2_u; omega,
                by dsimp only [c_pe0, tResR2] at htPe hTimeEx2 htA ⊢
                   clear * - htA htPe hTimeEx2 hLenG1 hRespMax hDivA; omega⟩⟩
private theorem Cli1CCtx.execR1 (C : C1Ctx)
    {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max tR2_0 qP2_0 wP2_0 tReserve : ℕ}
    (g1KindOK : Fin K₁ → Prop) {phIdx : Fin 3} {unitR1PC exitR1PC : ℕ} {p₁ : RAMProgram R₁.r}
    (hPh : FlatCliR1Ph w slotWords r1InHi3 p R₁ hr₁ (C.extractCtxPC + 35) faultPC
      (relocCallDispPC2 C.uR1InitPC R₁.initP) (relocCallDispPC2 (C.advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (C.advQRetPC + 64) R₁.finishP) phIdx unitR1PC exitR1PC p₁)
    (htResLe : flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16320 + 11 * (nChMax / w) +
      extraSubTime + postReserve ≤ tReserve)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ Q_P1_tot) (hqP2Le : qP2_0 ≤ Q_P2_tot) (hwP2Le : wP2_0 ≤ W_P2_tot)
    (snap₁ : RAMSnapshot R₁.r) (inBits : List Bool) (c₀ : RAMCfg R₁.r)
    (hLoad : ramLoad w snap₁ inBits = some c₀) (hFitsSnap1 : RAMDataFits w snap₁.data)
    (hHR1 : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ r1S
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ a ∈ s, a < r1S) post₁ T₁ 0 0 0 c₀)
    (hCR1 : ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) T₁ c₀)
    (qFuel₁_0 : ℕ) (rem₁_0 : Fin K₁ → ℕ) (snap₂_0 : RAMSnapshot R₂.r)
    (hKindBound : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (hInvPre0 : InvPre qFuel₁_0 rem₁_0 tR2_0 qP2_0 wP2_0 snap₂_0)
    (hFitsSnap2 : RAMDataFits w snap₂_0.data) (hFitF1 : Fits w qFuel₁_0)
    (cap0 : ℕ) (c_in : FlatCliCfg r_A)
    (hGIn : GlobalStateInv w c_in) (hpcIn : c_in.pc = unitR1PC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBaseIn : C.BaseInv c_in)
    (hF1In : c_in.data.regs fcFuel1P = qFuel₁_0) (hP0In : c_in.data.regs fcPaused = 0)
    (hPhIn : c_in.data.regs fcR1SavePh = phIdx.val)
    (hR1In : FlatR1BAt r1B r1S hr₁ c₀.data c_in) (hR2In : FlatR2B w hr₂ snap₂_0.data c_in)
    (hQIn : c_in.queries + qP1_0 + qP2_0 ≤ Q_P1_tot + Q_P2_tot)
    (hTimeIn : c_in.time + r1Cost tR1_0 qP1_0 qG1_0 wP1_0 + r2Cost tR2_0 qP2_0 wP2_0 + tReserve ≤
      maxTime)
    (hOnPause : ∀ (P : R1PauseData C g1KindOK p₁ T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max
        tR2_0 qP2_0 wP2_0 tReserve phIdx.val rem₁_0 post₁ c_in),
      CQB P.cap0' cap1 (execQ P.c_pe)
        (foldS1 (onPause P.g1q P.chBits P.snap₂' P.c_R1 P.fuelR1
          P.ptr1 P.len1 P.outR1 P.outLen1 P.k1)))
    (hOnHalt : ∀ (H : FlatCliR1HaltCtx C.EC phIdx exitR1PC p₁ T₁ tR1_0 qP1_0 qG1_0 qG_max wP1_0
          post₁ R1S1St.qF R1S1St.snap₂
          (C.R1Extra g1KindOK tR1_0 qP1_0 qG1_0 wP1_0 tR2_0 qP2_0 wP2_0 qFuel₁_0 tReserve rem₁_0 c_in)),
      CQB H.cap0' cap1 (execQ H.c_ex) (foldS1 (onHalt H.outBits H.c₀' H.st.qF H.st.snap₂))) :
    CQB cap0 cap1 (execQ c_in)
      (foldS1 (s1R1(p₁, T₁) onPause (fun sn => chDoneC(false, sn)) (pure (zeroPrefixCtx, .aborted))
        onHalt T₁ c₀ qFuel₁_0 snap₂_0)) := by
  obtain ⟨hC0pc, hC0t, _, _, _⟩ := flatRamLoad_props hLoad
  have hFitsC0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hFitsSnap1 hLoad
  let runR1 := s1R1(p₁, T₁) onPause (fun sn => chDoneC(false, sn))
    (pure (zeroPrefixCtx, .aborted)) onHalt
  let RHS : ℕ → R1S1St K₁ R₂.r → RAMCfg R₁.r →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun f st c => foldS1 (runR1 f c st.qF st.snap₂)
  have hCostP : flatCliPrimStepCost1 callerBase R₁ = 110 + 2 * callerBase + 2 * flatCliDispR1 R₁ :=
    rfl
  refine flatCliR1Exec_gen C.EC g1KindOK hPh hPostB hqP1Le R1S1St.qF R1S1St.snap₂
    (C.R1Extra g1KindOK tR1_0 qP1_0 qG1_0 wP1_0 tR2_0 qP2_0 wP2_0 qFuel₁_0 tReserve rem₁_0 c_in)
    Rel_final RHS
    (fun hEx => ⟨by have := hEx.hFL; unfold Fits at hFitF1 ⊢; omega,
      by have := hEx.hTm; clear * - this htResLe; omega⟩)
    (fun hEx htLe ht2 hq _ hFrR hFrM =>
      ⟨hEx.hC1, hEx.hFL, hEx.htR2, hEx.hqP2, hEx.hwP2, hEx.hDec, hEx.hIP, hEx.hFS2,
       fun rg hrg => (hFrR rg (regFr_ne_tmp1 hrg) hrg.2.2.2.2.1).trans (hEx.hFr rg hrg),
       fun a ha => (hFrM a (memFr_out1 C.EC.G_geom ha)).trans (hEx.hMem a ha),
       hq.trans hEx.hQ, by have := hEx.hTm; clear * - ht2 this htLe; omega⟩)
    (fun _ _ _ _ hNoQ hSW => congrArg (fun x => foldS1 x) <|
      flatCli_step_det hNoQ hSW (by dsimp only [runR1]; cli_det_split flatCliStage1R1Run hNoQ) rfl)
    (fun _ _ _ _ _ _ hNoQ hSW => foldSub_step_rand <| by
      dsimp only [runR1]; cli_rand_split flatCliStage1R1Run hNoQ hSW)
    (fun H => by
      have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) H.hpH H.hSW
      rw [show RHS (H.f + 1) H.st H.c₀ = foldS1 (onHalt H.outBits H.c₀' H.st.qF H.st.snap₂) by
        dsimp only [RHS]; unfold runR1 flatCliStage1R1Run; simp [H.hpH, hSW2], H.hEx.hC1]
      exact hOnHalt H)
    (fun {f st c₀ ptr len outR outLen pq rem} hpQ hPreT hFitQ hDec hAnsFit =>
      foldSub_step_prim (by
          conv_lhs => unfold runR1 flatCliStage1R1Run
          simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte]; rfl)
        fun ans => by
          obtain ⟨hF1, hF2, hT'⟩ := hAnsFit ans.1 ans.2
          simp only [hF1, hF2, and_self, hT', ↓reduceIte]; rfl)
    (fun {tU qP qG wP _ _ qLen aWords st c_pre c_q c_d c_after outLen}
        hHi3F hEx htQ hqQ hmemQ hFrQ hMemD hFrD hQD htD hMemA hQA htA hFrA ht1 hqP1 _ hwP1 => by
      have hMulP := mul_sub_succ_split (flatCliPrimStepCost1 callerBase R₁) qP1_0 qP hqP1
      exact ⟨hEx.hC1, hEx.hFL, hEx.htR2, hEx.hqP2, hEx.hwP2, hEx.hDec, hEx.hIP, hEx.hFS2,
        fun rg hrg => (hFrA rg (regFr_ne_tmp1 hrg) (hrg.2.2.2.2.1 outLen)).trans
          ((hFrD rg hrg.1 hrg.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.1 hrg.2.2.2.1).trans
            ((hFrQ rg (flatCliR1RegFrame_notMem_qRegs hrg)).trans (hEx.hFr rg hrg))),
        fun a ha => by
          rw [hMemA, hMemD a (memFr_out1_2 (hHi3F ▸ ha)) (memFr_out_hub C.EC.G_geom ha), hmemQ]
          exact hEx.hMem a ha,
        by have := hEx.hQ; rw [hQA, hQD, hqQ, this]; omega,
        by have := phIdx.isLt; have hTm := hEx.hTm
           clear * - htQ htD htA hTm hMulP hCostP ht1 hwP1 this; omega⟩)
    (fun {f tU qP qG wP cap0' cap1' st c₀ c_pre c_q c_fz ptr len outR outLen g1q rem}
        hQF hpQ hPreT hFitQ hDec hqP _ hB hEx htQ hqQ hmemQ hFrQ
        hGFz hpcFz hmemFz hqFz htFz hFrFz => by
      rcases st with ⟨qF, tR2, qP2, wP2, rem₁, snap₂⟩
      dsimp only at hQF hB hEx ⊢; subst hQF
      rcases hEx with ⟨rfl, _, htR2, hqP2, hwP2, _, hIP, hFS2, hFr, hMem, hQ, hTm⟩
      dsimp only at htR2 hqP2 hwP2 hQ hTm; dsimp only [RHS]
      rw [show runR1 (f + 1) c₀ 0 snap₂ = chDoneC(false, snap₂) by
        unfold runR1 flatCliStage1R1Run; simp [hpQ, hPreT, hFitQ, hDec]]
      have hFzQ (rg) (h1 : rg ≠ regTmp1 := by fsp_fne)
          (h2 : rg ∉ (QRegs : List _) := by fsp_fne) := (hFrFz rg h1).trans (hFrQ rg h2)
      have hFrZ : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_fz.data.regs rg = c_in.data.regs rg :=
        fun rg hrg => (hFzQ rg (regFr_ne_tmp1 hrg) (flatCliR1RegFrame_notMem_qRegs hrg)).trans
          (hFr rg hrg)
      exact C.execR1ToCD 0 rem₁ tR2 qP2 wP2 cap0' snap₂ none c_fz (hqP2.trans hqP2Le) hIP hFS2
        hGFz hpcFz (C.baseInv_of_r1Frame hBaseIn hFrZ fun a ha => by rw [hmemFz, hmemQ]; exact hMem a ha)
        ((hFrZ fcPaused (flatCliR1RegFrame_flatCtrl 2)).trans hP0In)
        ((hFzQ _).trans hB.hC0) ((hFzQ _).trans hB.hC1)
        ⟨fun i => (hFzQ _).trans (hB.hR2 i), fun u hu => by rw [hmemFz, hmemQ]; exact hB.hM2 u hu⟩
        (by rw [hqFz, hqQ, hQ]; clear * - hQIn hqP2 hqP; omega)
        (by clear * - htFz htQ hTm htResLe; omega))
    (fun Q hResumeG1 =>
      C.execR1_g1Query htResLe hwP2Le hKindBound hBaseIn hPhIn hQIn hOnPause Q hResumeG1)
    T₁ 0 0 0 cap0 cap1 ⟨qFuel₁_0, tR2_0, qP2_0, wP2_0, rem₁_0, snap₂_0⟩ c₀ c_in
    hFitsC0 hHR1 hCR1 (by rw [hpcIn, hC0pc, callOff2_zero, Nat.add_zero]) hR1In.1 hR1In.2
    (FlatCliR1BaseInv.ofGlobal hGIn hC0In hC1In hBaseIn.hB1 hBaseIn.hB2 hPhIn hF1In hR2In)
    ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, RemDecN.zero rem₁_0, hInvPre0, hFitsSnap2,
     fun _ _ => rfl, fun _ _ => rfl, by dsimp only; omega, by rw [hC0t]; simpa using hTimeIn⟩

/-! ## §3. Stage-1 `R₁.finishP`, Adversary Loop, & Post-`R₂.initP` Driver -/

private theorem Cli1CCtx.execFinRun (C : C1Ctx)
    (fuelA_rem : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ) (rem₁ : Fin K₁ → ℕ)
    (qFuel₁' tR2 qP2 wP2 cap0 : ℕ)
    (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r) (b₁ : Bool) (c₀_fin : RAMCfg R₁.r)
    (hqP1Le : qP1 ≤ Q_P1_tot) (hqP2Le : qP2 ≤ Q_P2_tot)
    (hInvR1 : InvR1 fuelA_rem rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hInvPre : InvPre qFuel₁' rem₁ tR2 qP2 wP2 snap₂)
    (hFitsSnap1 : RAMDataFits w snap₁.data) (hFitsSnap2 : RAMDataFits w snap₂.data)
    (hFitF1 : Fits w qFuel₁') (hLoadFin : ramLoad w snap₁ [b₁] = some c₀_fin)
    (c : FlatCliCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = C.advQRetPC + 64)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBase : C.BaseInv c) (hF1P : c.data.regs fcFuel1P = qFuel₁')
    (hP0 : c.data.regs fcPaused = 0) (hPh1 : c.data.regs fcR1SavePh = 2)
    (hR1 : FlatR1BAt r1B r1S hr₁ c₀_fin.data c) (hR2 : FlatR2B w hr₂ snap₂.data c)
    (hQ : c.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTime : c.time + r1Cost tR1 qP1 qG1 wP1 + r2Cost tR2 qP2 wP2 +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + flatCliResumeOverhead n_1 nAns_1 R₁ +
        16520 + 11 * (nChMax / w) + extraSubTime + postReserve) ≤ maxTime) :
    CQB cap0 cap1 (execQ c) (foldS1 (s1Fin b₁ snap₁ qFuel₁' snap₂)) := by
  obtain ⟨⟨c₀', hLoad', hHFin⟩, hCFin⟩ := S.hR1Fin fuelA_rem rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hInvR1
  rw [hLoadFin] at hLoad'; injection hLoad' with hEq; subst hEq
  unfold flatCliStage1FinRun; rw [hLoadFin]
  let tResFin := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot +
    flatCliResumeOverhead n_1 nAns_1 R₁ + 16500 + 11 * (nChMax / w) + extraSubTime + postReserve
  refine C.execR1 (qG_max := qG_fin) (tReserve := tResFin) g1KindFin (C.R1Adv.ph2 S.hR1FinSitesFit)
    (by dsimp [tResFin]; omega) _ _ (fun _ _ _ _ _ _ => r1Post5)
    (S.hInvW.1 _ _ _ _ _ _ _ _ hInvR1) hqP2Le (S.hInvW.2.1 _ _ _ _ _ _ hInvPre)
    snap₁ [b₁] c₀_fin hLoadFin hFitsSnap1 hHFin (hCFin c₀_fin hLoadFin) qFuel₁' rem₁ snap₂
    (S.hR1FinKindBound fuelA_rem rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hInvR1) hInvPre hFitsSnap2 hFitF1
    cap0 c hG hpc hC0 hC1 hBase hF1P hP0 hPh1 hR1 hR2 hQ
    (by dsimp [tResFin]; clear * - hTime; omega) ?_ ?_
  · intro P
    let o : CliCtx :=
      (P.ctx, .pausedFin P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1 P.k1 b₁)
    have hVal : VFin1 P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1 P.rem₁'
        (tR1 - P.c_R1.time) (qP1 - P.qP1_u) (qG1 - (P.qG1_u + 1)) (wP1 - P.wP1_u)
        P.tR2' P.qP2' P.wP2' :=
      ⟨by have := P.hqP1_u; omega, by have := P.hqP2'; omega, P.hInvPaused, tR1, qP1, qG1, wP1,
        P.qP1_u, P.qG1_u, P.wP1_u, rem₁, P.htR1_u, rfl, by have := P.hqP1_u; omega, hqP1Le,
        by have := P.hqG1_u; omega, by have := P.hwP1_u; omega, P.hPausedR1⟩
    have hMinCost : S.minCost callerBase o ≤
        remTmC (tR1 - P.c_R1.time) (qP1 - P.qP1_u) (qG1 - (P.qG1_u + 1)) (wP1 - P.wP1_u)
          P.tR2' P.qP2' P.wP2' 0 0 + (resOv + 200) := by
      unfold FlatCliSpecAt.minCost; dsimp only [o]
      exact flatCliOptCost_le
        (V := fun p : FlatCliPauseCost K₁ =>
          VFin1 P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1
            p.rem₁ p.tR1 p.qP1 p.qG1 p.wP1 p.tR2 p.qP2 p.wP2)
        (cost := fun p => remTmC p.tR1 p.qP1 p.qG1 p.wP1 p.tR2 p.qP2 p.wP2 0 0)
        (ovh := resOv + 200)
        (x := ⟨P.rem₁', tR1 - P.c_R1.time, qP1 - P.qP1_u,
          qG1 - (P.qG1_u + 1), wP1 - P.wP1_u, P.tR2', P.qP2', P.wP2'⟩) hVal
    exact C.execPaused P o rfl hBase
      (by have h1 := P.hQPe; have h2 := P.hqP1_u; have h3 := P.hqP2'; clear * - h1 h2 h3 hQ; omega)
      (by have := P.hTimePe; unfold flatCliRemTime at hMinCost
          dsimp only [o, tResFin] at hMinCost this ⊢; clear * - hMinCost this; omega)
      fun _ hFrCtrlP _ _ hBaseR1 =>
        ⟨(hFrCtrlP 5).trans hBase.hB1, (hFrCtrlP 6).trans hBase.hB2,
         (hFrCtrlP 9).trans hBase.hF2, hBaseR1,
         ⟨P.rem₁', tR1 - P.c_R1.time, qP1 - P.qP1_u, qG1 - (P.qG1_u + 1), wP1 - P.wP1_u,
           P.tR2', P.qP2', P.wP2', hVal⟩⟩
  · intro H
    have hFrEx : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → H.c_ex.data.regs rg = c.data.regs rg :=
      fun rg hrg => (H.hFrE rg hrg.2.1 (regFr_ne_aLen hrg)).trans (H.hEx.hFr rg hrg)
    exact C.execR1ToCD H.st.qF H.st.rem₁ H.st.tR2 H.st.qP2 H.st.wP2 H.cap0' H.st.snap₂
      (some H.outBits) H.c_ex (H.hEx.hqP2.trans hqP2Le) H.hEx.hIP H.hEx.hFS2 H.hGEx
      ⟨H.hpcEx, H.hPost.2.2.2.2.2, H.hALEx, H.hAPEnd, H.hUnpEx⟩
      (C.baseInv_of_r1Frame hBase hFrEx fun a ha => H.hmemE ▸ H.hEx.hMem a ha)
      ((hFrEx _ (flatCliR1RegFrame_flatCtrl 2)).trans hP0) H.hC0Ex (H.hC1Ex.trans H.hEx.hC1) H.hR2Ex
      (by have h1 := H.hqE.trans H.hEx.hQ; have h2 := H.hqPB; have h3 := H.hEx.hqP2
          clear * - h1 h2 h3 hQ; omega)
      (by have hTm := H.hEx.hTm; have htE := H.htE; dsimp [tResFin] at hTm; clear * - hTm htE; omega)
private structure AdvS1St (K₁ r₁ r₂ : ℕ) where
  (qFA qF1 tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ)
  rem₁ : Fin K₁ → ℕ
  snap₁ : RAMSnapshot r₁
  snap₂ : RAMSnapshot r₂
private structure Cli1CCtx.AdvExtra (C : C1Ctx) (s : AdvS1St K₁ R₁.r R₂.r) (rem₀ : Fin K₀ → ℕ)
    (cap0 cap1' : ℕ) (c_A : RAMCfg r_A) (c_L : FlatCliCfg r_A) : Prop where
  hqP1 : s.qP1 ≤ Q_P1_tot
  hqP2 : s.qP2 ≤ Q_P2_tot
  hFS1 : RAMDataFits w s.snap₁.data
  hFS2 : RAMDataFits w s.snap₂.data
  hIR1 : InvR1 s.qFA rem₀ s.tR1 s.qP1 s.qG1 s.wP1 s.rem₁ s.snap₁
  hIP : InvPre s.qF1 s.rem₁ s.tR2 s.qP2 s.wP2 s.snap₂
  hFFA : Fits w s.qFA
  hFF1 : Fits w s.qF1
  hC0 : c_L.data.regs (capReg 0) = cap0
  hC1 : c_L.data.regs (capReg 1) = cap1'
  hC1Eq : cap1' = cap1
  hB : C.BaseInv c_L
  hFA : c_L.data.regs fcFuel1A = s.qFA
  hF1 : c_L.data.regs fcFuel1P = s.qF1
  hP0 : c_L.data.regs fcPaused = 0
  hR1 : FlatR1BAt r1B r1S hr₁ s.snap₁.data c_L
  hR2 : FlatR2B w hr₂ s.snap₂.data c_L
  hQL : c_L.queries + s.qP1 + s.qP2 ≤ Q_P1_tot + Q_P2_tot
  hTL : c_L.time + remTmC s.tR1 s.qP1 s.qG1 s.wP1 s.tR2 s.qP2 s.wP2
    (T_A - c_A.time) (Q_A - c_A.queries) +
    (flatCliResumeOverhead n_1 nAns_1 R₁ + 16600 + 42 * n_A + 11 * (nChMax / w) +
      extraSubTime + postReserve) ≤ maxTime
private theorem Cli1CCtx.execAdvLoop_qHandle (C : C1Ctx)
    (H : FlatCliAdvHandleCtx G₀ r_A R₁.r K₀ w slotWords T_A Q_A Sp_A n_A C.advQBridgePC r1InHi3
      ans_A p_A kindOf0 AdvS1St.qFA AdvS1St.snap₁ C.AdvExtra)
    (hRetToLoop : ∀ (R : FlatCliAdvRetCtx C.advQRetPC maxTime H),
      CQB R.cap0' R.cap1' (execQ R.c_ex)
        (foldS1 (s1Adv H.f (relocQNextCfg w H.c_A H.ptr H.len H.outR H.outLen
            (BitCodec.encode (⟨H.g0q, R.ans₀⟩ : Σ q', G₀.Range q')))
          R.s'.qFA R.s'.snap₁ R.s'.qF1 R.s'.snap₂))) :
    CQB H.cap0 H.cap1 (execQ H.c_br)
      (foldS1 (s1Adv (H.f + 1) H.c_A H.s.qFA H.s.snap₁ H.s.qF1 H.s.snap₂)) := by
  have hBrC (ci : ℕ) (hci : ci < 32 := by decide) (h7 : ci ≠ 7 := by decide)
      (h16 : ci ≠ 16 := by decide) (h10 : ci ≠ 10 := by decide) (h11 : ci ≠ 11 := by decide)
      (h12 : ci ≠ 12 := by decide) := H.frCtrl ci hci h7 h16 h10 h11 h12
  have hBrCap := H.frCap; have hBrAdv := H.frAdv; have hBrFR := H.frFR
  have hMem0Br := fun {u : ℕ} (hu : u < advL) => H.mem0Br hu
  have hR1R2Br := H.r1r2Frame (hr₁ := hr₁) (hr₂ := hr₂) H.hE.hR1 H.hE.hR2
  rcases H with ⟨f, qFA', cap0, cap1', k0,
    ⟨qFA, qF1, tR1, qP1, qG1, wP1, tR2, qP2, wP2, rem₁, snap₁, snap₂⟩, rem₀, c_A, c_L, c_br,
    ptr0, len0, outR0, outLen0, g0q, remQ, c₀_h, hQF, hFitsA, hE, _, hpQ, ⟨hkSite, hSiteEq⟩,
    hQA1, hPreT, hFitQ, hIcoQ, hDecQ, hLenLeA, hLenEqG, hRemPos0, hAnsFull, hLoadH, hGBr, hpcBr,
    hFABr, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0H, _, hMemBrOut, hSlot0Br, hqBr, htBr,
    _, _, _⟩
  dsimp only at hQF hE hLoadH hRegsC0H hRetToLoop hBrC hBrCap hBrAdv hBrFR hMem0Br hR1R2Br ⊢; subst hQF
  rcases hE with ⟨hqP1, hqP2, hFS1, hFS2, hIR1, hIP, hFFA, hFF1, hC0, hC1, hC1Eq, hB, _, hF1,
    hP0, hR1, hR2, hQL, hTL⟩
  dsimp only at hqP1 hqP2 hFFA hFF1 hQL hTL; rw [hC1Eq] at hC1 ⊢
  obtain ⟨⟨c₀_h', hLoadH', hHHandle⟩, hCHandle⟩ :=
    S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRemPos0 hLenLeA
  rw [hLoadH] at hLoadH'; injection hLoadH' with hEqH; subst hEqH
  have hK0Find := advQuerySitesAux_findIdx_eq 0 p_A k0 hkSite c_A.pc ptr0 len0 outR0 outLen0 hSiteEq
  have hLoopEq : s1Adv (f + 1) c_A (qFA' + 1) snap₁ qF1 snap₂ =
      s1R1(R₁.handleP, stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q)
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits,
            .pausedHandle g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 g0q c_A f qFA'
              ptr0 len0 outR0 outLen0 k0))
        (fun sn => chDoneC(false, sn)) (pure (zeroPrefixCtx, .aborted))
        (fun outR1 c_R1' qF1' snap₂' =>
          let bits := BitCodec.encode (⟨g0q, ws₁.game.decR g0q outR1⟩ : Σ q', G₀.Range q')
          let c_A' := relocQNextCfg w c_A ptr0 len0 outR0 outLen0 bits
          if Fits w bits.length ∧ Fits w (c_A.data.regs outR0 + (packBits w bits).length) then
            if c_A'.time ≤ T_A then s1Adv f c_A' qFA' ⟨c_R1'.data, c_R1'.touched⟩ qF1' snap₂'
            else s1Fin false ⟨c_R1'.data, c_R1'.touched⟩ qF1' snap₂'
          else s1Fin false ⟨c_R1'.data, c_R1'.touched⟩ qF1' snap₂')
        (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) c₀_h qF1 snap₂ := by
    conv_lhs => unfold flatCliStage1AdvLoop
    simp only [hpQ, hPreT, hFitQ, hDecQ, hLoadH, hK0Find, ↓reduceIte]
  rw [hLoopEq]
  let tResH := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + (T_A - c_A.time) +
    flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) + flatCliResumeOverhead n_1 nAns_1 R₁ +
    16530 + 11 * (nChMax / w) + extraSubTime + postReserve
  have hBaseBr : C.BaseInv c_br :=
    C.baseInv_of_map hB (hBrC 5) (hBrC 6) (hBrC 9) (fun i _ _ => hBrFR i)
      fun a ha => hMemBrOut a
        (Or.inr (by have := flatCliR1End_le_four C.EC.G_geom r1InHi3
                    rcases ha with ⟨_, _⟩ | h; omega; unfold topSlot28 slotBase at h; omega))
        (Or.inr (by have := flatSlot_end_le_four_bank C.EC.G_geom (s := 0) (by decide)
                    rcases ha with ⟨_, _⟩ | h; omega; unfold topSlot28 slotBase at h; omega))
  have hFitFA' : Fits w qFA' := by unfold Fits at hFFA ⊢; omega
  refine C.execR1 (qG_max := qG_step g0q) (tReserve := tResH) (g1KindStep g0q)
    (C.R1Adv.ph1 S.hR1HandleSitesFit) (by dsimp [tResH]; omega) _ _
    (fun _ _ _ _ _ _ => r1Post5)
    (S.hInvW.1 _ _ _ _ _ _ _ _ hIR1) hqP2 (S.hInvW.2.1 _ _ _ _ _ _ hIP)
    snap₁ (BitCodec.encode g0q) c₀_h hLoadH hFS1 hHHandle (hCHandle c₀_h hLoadH) qF1 rem₁ snap₂
    (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRemPos0 hLenLeA)
    hIP hFS2 hFF1 cap0 c_br hGBr hpcBr
    ((hBrCap 0).trans hC0) ((hBrCap 1).trans hC1) hBaseBr
    ((hBrC 8).trans hF1) ((hBrC 2).trans hP0) hPh1Br hR1R2Br.1 hR1R2Br.2
    (hqBr.symm ▸ hQL)
    (by unfold flatCliRemTime at hTL; dsimp [tResH]; clear * - htBr hTL hLenLeA hLenEqG; omega) ?_ ?_
  · intro P
    have hVal : VHnd1 P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1
        g0q c_A f qFA' ptr0 len0 outR0 outLen0 dec0(rem₀, g0q) P.rem₁'
        (tR1 - P.c_R1.time) (qP1 - P.qP1_u) (qG1 - (P.qG1_u + 1)) (wP1 - P.wP1_u)
        P.tR2' P.qP2' P.wP2' :=
      ⟨by have := P.hqP1_u; dsimp only at this; omega, by have := P.hqP2'; dsimp only at this; omega,
        P.hInvPaused, hAnsFull, tR1, qP1, qG1, wP1, P.qP1_u, P.qG1_u, P.wP1_u, rem₁, P.htR1_u, rfl,
        by have := P.hqP1_u; dsimp only at this; omega, hqP1,
        by have := P.hqG1_u; dsimp only at this; omega,
        by have := P.hwP1_u; dsimp only at this; omega, P.hPausedR1⟩
    let o : CliCtx :=
      (P.ctx, .pausedHandle P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1 P.k1
        g0q c_A f qFA' ptr0 len0 outR0 outLen0 k0)
    have hMinCost : S.minCost callerBase o ≤
        remTmC (tR1 - P.c_R1.time) (qP1 - P.qP1_u) (qG1 - (P.qG1_u + 1)) (wP1 - P.wP1_u)
          P.tR2' P.qP2' P.wP2' (T_A - c_A.time) (Q_A - c_A.queries) + (resOv + 200) := by
      unfold FlatCliSpecAt.minCost; dsimp only [o]
      exact flatCliOptCost_le
        (V := fun p : (Fin K₀ → ℕ) × FlatCliPauseCost K₁ =>
          VHnd1 P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1
            g0q c_A f qFA' ptr0 len0 outR0 outLen0
            p.1 p.2.rem₁ p.2.tR1 p.2.qP1 p.2.qG1 p.2.wP1 p.2.tR2 p.2.qP2 p.2.wP2)
        (cost := fun p => remTmC p.2.tR1 p.2.qP1 p.2.qG1 p.2.wP1 p.2.tR2 p.2.qP2 p.2.wP2
          (T_A - c_A.time) (Q_A - c_A.queries))
        (ovh := resOv + 200)
        (x := (dec0(rem₀, g0q),
          ⟨P.rem₁', tR1 - P.c_R1.time, qP1 - P.qP1_u, qG1 - (P.qG1_u + 1), wP1 - P.wP1_u,
           P.tR2', P.qP2', P.wP2'⟩)) hVal
    exact C.execPaused P o rfl hBaseBr
      (by have h1 := P.hQPe; have h2 := P.hqP1_u; have h3 := P.hqP2'
          dsimp only at h1 h2 h3; clear * - h1 h2 h3 hqBr hQL; omega)
      (by have := P.hTimePe; unfold flatCliRemTime at hMinCost
          dsimp only [o, tResH] at hMinCost this ⊢; clear * - hMinCost this; omega)
      fun _ hFrCtrlP hMemNxtOut hFrNxt hBaseR1 =>
        ⟨(hFrCtrlP 5).trans hBaseBr.hB1, (hFrCtrlP 6).trans hBaseBr.hB2,
         (hFrCtrlP 9).trans hBaseBr.hF2, (hFrCtrlP 7).trans hFABr, hFitFA',
         hBaseR1,
         fun j => (hFrNxt (fAAdv j) (by simp [regStage, regALen, regOutPtr, regSrcB, regCur,
             regTmp1, regTmp2, regTmp3, fAAdv_ne_sysReg])).trans
           ((P.hFrPe (fAAdv j) (flatCliR1RegFrame_fAAdv j) (by fsp_fne)).trans (hBrAdv j)),
         fun u hu => (hMemNxtOut u (by have := flatCliAdvLim_le_two w r1InHi3; omega)).trans
           ((P.hMemFrPe u (Or.inl hu)).trans (hMem0Br hu)),
         (hFrCtrlP 10).trans hSOBr, (hFrCtrlP 11).trans hSRBr,
         (hFrCtrlP 12).trans hSLBr,
         flatCli_slot0_congr (hLenEqG.symm ▸ hLenLeA) S.hSlotQA (fun j hj => by
           have := flatSlot_ge_three_bank w slotWords 0
           have := flatSlot_end_le_four_bank C.EC.G_geom (s := 0) (by decide)
           exact (hMemNxtOut _ (by omega)).trans
             (P.hMemFrPe _ (Or.inr (Or.inl ⟨by omega, by unfold flatSlot; omega⟩)))) hSlot0Br,
         hFitsA, ⟨hkSite, hSiteEq⟩, hpQ, hLenEqG, hLenLeA, hPreT, hQA1, hFitQ, hIcoQ,
         ⟨Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1), P.rem₁',
          tR1 - P.c_R1.time, qP1 - P.qP1_u, qG1 - (P.qG1_u + 1), wP1 - P.wP1_u,
          P.tR2', P.qP2', P.wP2', hVal⟩⟩
  · intro R1H
    have hFrEx : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → R1H.c_ex.data.regs rg = c_br.data.regs rg :=
      fun rg hrg => (R1H.hFrE rg hrg.2.1 (regFr_ne_aLen hrg)).trans (R1H.hEx.hFr rg hrg)
    have hMemFrEx : ∀ a, FlatCliR1MemFrame w slotWords a r1InHi3 →
        R1H.c_ex.data.mem a = c_br.data.mem a := fun a ha => R1H.hmemE ▸ R1H.hEx.hMem a ha
    obtain ⟨_, _, _, _, _, hRespLen, hPairEnc, hInvR1Next⟩ := R1H.hPost
    have hRespLenMax : R1H.outBits.length ≤ nAns_A := le_trans hRespLen (S.hAnsALe g0q)
    have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q R1H.outBits) :=
      shortAnsAt_of_pair_encode_append hRespLen hPairEnc
    obtain ⟨hFitB0, hFitOut0, hTA', _⟩ := hAnsFull (ws₁.game.decR g0q R1H.outBits) hShort0
    simp only [hFitB0, hFitOut0, and_self, hTA', ↓reduceIte]
    have hMulQA := mul_sub_succ_split (flatCliAdvQCost n_A nAns_A p_A) Q_A c_A.queries hQA1
    have hAdvQCostDef : flatCliAdvQCost n_A nAns_A p_A =
        100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
    refine hRetToLoop ⟨ws₁.game.decR g0q R1H.outBits, R1H.outBits,
      ⟨qFA', R1H.st.qF, tR1 - (R1H.tU + 1 + wordsFor w R1H.outBits.length), qP1 - R1H.qP,
        qG1 - R1H.qG, wP1 - R1H.wP, R1H.st.tR2, R1H.st.qP2, R1H.st.wP2, R1H.st.rem₁,
        ⟨R1H.c₀'.data, R1H.c₀'.touched⟩, R1H.st.snap₂⟩,
      R1H.cap0', cap1, R1H.c_ex, hShort0, hPairEnc, R1H.hGEx, R1H.hpcEx,
      (hFrEx fcAdvSaveOut (flatCliR1RegFrame_flatCtrl 10)).trans hSOBr,
      (hFrEx fcAdvSaveRet (flatCliR1RegFrame_flatCtrl 11)).trans hSRBr,
      (hFrEx fcAdvSaveQLen (flatCliR1RegFrame_flatCtrl 12)).trans (hSLBr.trans hLenEqG),
      R1H.hALEx, (flatCliAdvLim_le_r1Base w slotWords r1InHi3).trans R1H.hAPGe,
      by have := R1H.hAPEnd; have := flatCliR1End_le_four C.EC.G_geom r1InHi3; omega,
      flatCli_slot0_congr hLenLeA S.hSlotQA (fun j hj => by
        have := flatSlot_ge_three_bank w slotWords 0
        exact hMemFrEx _ (Or.inr (Or.inl ⟨by omega, by unfold flatSlot; omega⟩))) (hLenEqG ▸ hSlot0Br),
      R1H.hUnpEx, fun j => (hFrEx (fAAdv j) (flatCliR1RegFrame_fAAdv j)).trans (hBrAdv j),
      fun u hu => (hMemFrEx u (Or.inl hu)).trans (hMem0Br hu),
      by have hTm := R1H.hEx.hTm; have htE := R1H.htE; have htB := R1H.htB
         dsimp [tResH] at hTm ⊢; clear * - hTm htE htB hMulQA hAdvQCostDef hLenLeA hRespLenMax; omega,
      fun c_next hMemNOut0 hFrN hqN htN => by
        have hFrCtrlC : ∀ (ci : ℕ) (hci : ci < 32 := by decide)
            (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide),
            c_next.data.regs (flatCtrl ci hci) = c_br.data.regs (flatCtrl ci hci) :=
          fun ci hci hNot => (hFrN _ (flatCtrl_notMem_advRet ci hci outLen0)).trans
            (hFrEx _ (flatCliR1RegFrame_flatCtrl ci hci hNot))
        have hAdvTwo := flatCliAdvLim_le_two w r1InHi3
        exact ⟨by have := R1H.hqPB; dsimp only; omega, by have := R1H.hEx.hqP2; dsimp only; omega,
          R1H.hFitsC0', R1H.hEx.hFS2, hInvR1Next R1H.st.rem₁ R1H.hEx.hDec, R1H.hEx.hIP, hFitFA',
          by have := R1H.hEx.hFL; unfold Fits at hFF1 ⊢; dsimp only; omega,
          (hFrN _ (by fsp_fne)).trans R1H.hC0Ex, (hFrN _ (by fsp_fne)).trans (R1H.hC1Ex.trans R1H.hEx.hC1), rfl,
          C.baseInv_of_map hBaseBr (hFrCtrlC 5) (hFrCtrlC 6) (hFrCtrlC 9)
            (fun i h1 h2 => (hFrN _ (by fsp_fne)).trans (hFrEx _ (flatCliR1RegFrame_fR C.hd i h1 h2)))
            (fun a ha => (hMemNOut0 a (by rcases ha with ⟨_, _⟩ | h; omega; unfold topSlot28 slotBase at h; omega)).trans
              (hMemFrEx a (memFr_hi_t28 C.EC.G_geom ha))),
          (hFrCtrlC 7).trans hFABr,
          (hFrN _ (flatCtrl_notMem_advRet 8 (by decide) outLen0)).trans R1H.hFlEx,
          (hFrCtrlC 2).trans ((hBrC 2).trans hP0),
          fsp_advRet_r1At (flatCliAdvLim_le_r1Base w slotWords r1InHi3) R1H.hR1Ex hFrN hMemNOut0,
          fsp_advRet_r2 hAdvTwo R1H.hR2Ex hFrN hMemNOut0,
          by have h1 := R1H.hqE.trans R1H.hEx.hQ; have h2 := R1H.hqPB; have h3 := R1H.hEx.hqP2
             dsimp only at h1 h2 h3 ⊢; clear * - hqN h1 h2 h3 hqBr hQL; omega,
          by have hTm := R1H.hEx.hTm; have htE := R1H.htE; have htB := R1H.htB
             unfold flatCliRemTime; dsimp only [tResH, relocQNextCfg] at hTA' hTm htN ⊢
             clear * - hTA' hTm htE htB htN hMulQA hAdvQCostDef hLenLeA hRespLenMax; omega⟩⟩
private theorem Cli1CCtx.execAdvLoop (C : C1Ctx)
    (fuelA qFuelA' qFuel₁' : ℕ) (rem₀ : Fin K₀ → ℕ) (rem₁ : Fin K₁ → ℕ)
    (tR1 qP1 qG1 wP1 tR2 qP2 wP2 cap0 : ℕ)
    (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r) (c_L : FlatCliCfg r_A)
    (hqP1Le : qP1 ≤ Q_P1_tot) (hqP2Le : qP2 ≤ Q_P2_tot)
    (hFitsA : RAMDataFits w c_A.data) (hFitsS1 : RAMDataFits w snap₁.data)
    (hFitsS2 : RAMDataFits w snap₂.data)
    (hHaltsA : ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < advL)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A)
    (hCanonA : ramCanonQueriesWhere G₀ w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q) p_A T_A ans_A
      fuelA c_A)
    (hKindA : RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A)
    (hInvR1 : InvR1 qFuelA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hInvPre : InvPre qFuel₁' rem₁ tR2 qP2 wP2 snap₂)
    (hFitFA : Fits w qFuelA') (hFitF1 : Fits w qFuel₁')
    (hGL : GlobalStateInv w c_L) (hpcL : c_L.pc = C.loadAdvPC + 2 + c_A.pc)
    (hC0L : c_L.data.regs (capReg 0) = cap0) (hC1L : c_L.data.regs (capReg 1) = cap1)
    (hBaseL : C.BaseInv c_L) (hFAL : c_L.data.regs fcFuel1A = qFuelA')
    (hF1L : c_L.data.regs fcFuel1P = qFuel₁') (hP0L : c_L.data.regs fcPaused = 0)
    (hAdvRegs : ∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j)
    (hMem0 : ∀ u < advL, c_L.data.mem u = c_A.data.mem u)
    (hR1L : FlatR1BAt r1B r1S hr₁ snap₁.data c_L) (hR2L : FlatR2B w hr₂ snap₂.data c_L)
    (hQL : c_L.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTimeL : c_L.time + remTmC tR1 qP1 qG1 wP1 tR2 qP2 wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
      (flatCliResumeOverhead n_1 nAns_1 R₁ + 16600 + 42 * n_A + 11 * (nChMax / w) +
        extraSubTime + postReserve) ≤ maxTime) :
    CQB cap0 cap1 (execQ c_L) (foldS1 (s1Adv fuelA c_A qFuelA' snap₁ qFuel₁' snap₂)) := by
  let RHS : ℕ → RAMCfg r_A → AdvS1St K₁ R₁.r R₂.r →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun fuelA c_A s => foldS1 (s1Adv fuelA c_A s.qFA s.snap₁ s.qF1 s.snap₂)
  have hAdvTwo := flatCliAdvLim_le_two w r1InHi3
  have hAdvR1 := flatCliAdvLim_le_r1Base w slotWords r1InHi3
  have hR1End := flatCliR1End_le_four C.EC.G_geom r1InHi3
  refine flatCliAdvLoop_exec_gen (r1InHi3 := r1InHi3) C.EC.G_geom S.hSlot768 S.hLawG0 S.hASitesFit
    S.hGameQ0Pos S.hSlotQA S.hBankQA S.hFitQA C.R1Adv.hAdv C.R1Adv.hQB C.R1Adv.hQR C.R1Adv.hAdvHalt
    Rel_final AdvS1St.qFA AdvS1St.snap₁ C.AdvExtra RHS
    (fun hE => by have hT := hE.hTL; unfold flatCliRemTime at hT; omega)
    (fun hE htA' hTA' hqA' hFrL' hMemOut' hqL' htL' =>
      let hF (rg) (h : ∀ j : Fin r_A, rg ≠ fAAdv j := by intro _; fsp_fne) := hFrL' rg h
      ⟨hE.hqP1, hE.hqP2, hE.hFS1, hE.hFS2, hE.hIR1, hE.hIP, hE.hFFA, hE.hFF1,
       (hF _).trans hE.hC0, (hF _).trans hE.hC1, hE.hC1Eq,
       C.baseInv_of_map hE.hB (hF _) (hF _) (hF _) (fun _ _ _ => hF _)
         (fun a ha => hMemOut' a (by rcases ha with ⟨_, _⟩ | h; omega; unfold topSlot28 slotBase at h; omega)),
       (hF _).trans hE.hFA, (hF _).trans hE.hF1, (hF _).trans hE.hP0,
       flatR1BAt_of_fr hE.hR1 (fun i => hFrL' _ (embFlatR1_ne_fAAdv hr₁ i)) fun u _ => hMemOut' _ (by omega),
       flatR2B_of_fr hE.hR2 (fun i => hFrL' _ (embFlatR2_ne_fAAdv hr₂ i)) fun u _ => hMemOut' _ (by omega),
       hqL'.symm ▸ hE.hQL,
       by have hTL := hE.hTL; unfold flatCliRemTime at hTL ⊢; rw [hqA']
          clear * - htL' hTL htA' hTA'; omega⟩)
    (fun hNoQ hSW => congrArg (fun x => foldS1 x) <|
      flatCli_step_det hNoQ hSW (by cli_det_split flatCliStage1AdvLoop hNoQ) rfl)
    (fun hpR _ hSW => foldSub_step_rand <| by
      have hNoQ := noQ_of_rand hpR
      cli_rand_split flatCliStage1AdvLoop hNoQ hSW)
    (fun hE => ⟨hE.hFA, hE.hFFA, hE.hR1.2⟩)
    (fun F => by
      have hFrC (ci : ℕ) (hci : ci < 32 := by decide) (h4 : ci ≠ 4 := by decide)
          (h16 : ci ≠ 16 := by decide) := F.frCtrl ci hci h4 h16
      have hFrCap := F.frCap; have hFrFR := F.frFR
      rcases F with ⟨f, cap0, cap1', ⟨qFA, qF1, tR1, qP1, qG1, wP1, tR2, qP2, wP2, rem₁, snap₁,
        snap₂⟩, rem₀, c_A, c_L, c_prev, c_fin, b, c₀_fin, hE, hLoadF, hGFin, hpcFin, hPhFin,
        hmemPrev, hqPrev, hFrPrev, hC0Regs, hMem1Fin, hMemOutFin, hFrFin, hqFin, htFin, hSrc⟩
      dsimp only at hE hLoadF hC0Regs hSrc hFrC hFrCap hFrFR ⊢
      rcases hE with ⟨hqP1, hqP2, hFS1, hFS2, hIR1, hIP, _, hFF1, hC0, hC1, rfl, hB, _, hF1,
        hP0, hR1, hR2, hQL, hTL⟩
      dsimp only at hqP1 hqP2 hFF1 hQL hTL; dsimp only [RHS]
      rw [show s1Adv (f + 1) c_A qFA snap₁ qF1 snap₂ = s1Fin b snap₁ qF1 snap₂ by
        rcases hSrc with ⟨ptr, len, outBits, c_A', hpH, hSW, rfl⟩ |
            ⟨ptr, len, outR, outLen, g0q, remQ, hQF0, rfl, hpQ, hPreT, hFitQ, hDecQ⟩
        · have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
          unfold flatCliStage1AdvLoop; simp [hpH, hSW2]
        · subst hQF0; unfold flatCliStage1AdvLoop; simp [hpQ, hPreT, hFitQ, hDecQ]]
      have hR1Sz2 := flatCliR1Sz_ge2 C.EC.G_geom S.hSlot768 r1InHi3
      have hR1R2 := flatCli_advHalt_r1_r2_frame hR1Sz2
        hR1 hR2 hC0Regs hmemPrev hFrPrev hMem1Fin hMemOutFin hFrFin
      exact C.execFinRun qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF1 tR2 qP2 wP2
        cap0 snap₁ snap₂ b c₀_fin hqP1 hqP2 hIR1 hIP hFS1 hFS2 hFF1 hLoadF c_fin hGFin hpcFin
        ((hFrCap 0).trans hC0) ((hFrCap 1).trans hC1)
        (C.baseInv_of_map hB (hFrC 5) (hFrC 6) (hFrC 9) (fun i _ _ => hFrFR i)
          fun a ha => (hMemOutFin a (Or.inr (by rcases ha with ⟨_, _⟩ | h; omega; unfold topSlot28 slotBase at h; omega))).trans
            (by rw [hmemPrev]))
        ((hFrC 8).trans hF1) ((hFrC 2).trans hP0) hPhFin hR1R2.1 hR1R2.2
        (by rw [hqFin, hqPrev]; exact hQL) (by unfold flatCliRemTime at hTL; clear * - htFin hTL; omega))
    (fun H hRetToLoop => C.execAdvLoop_qHandle H hRetToLoop)
    (fun {s _ _ _ _ _ _ g0q} hQF hE hRemPos hLenLe => by
      have ⟨⟨c, h, _⟩, _⟩ := S.hR1Handle _ _ _ _ _ _ _ _ g0q (hQF ▸ hE.hIR1) hRemPos hLenLe; exact ⟨c, h⟩)
    fuelA ⟨qFuelA', qFuel₁', tR1, qP1, qG1, wP1, tR2, qP2, wP2, rem₁, snap₁, snap₂⟩
    rem₀ cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0
    ⟨hqP1Le, hqP2Le, hFitsS1, hFitsS2, hInvR1, hInvPre, hFitFA, hFitF1, hC0L, hC1L, rfl,
     hBaseL, hFAL, hF1L, hP0L, hR1L, hR2L, hQL, hTimeL⟩
private theorem Cli1CCtx.execProlR1Init (C : C1Ctx)
    {c₀_r1i : RAMCfg R₁.r} (hLoadR1i : ramLoad w (RAMSnapshot.empty R₁.r) [] = some c₀_r1i)
    {tU2i qP2i wP2i cap0_1 : ℕ} {c₂_init : RAMCfg R₂.r} {c_lr1 : FlatCliCfg r_A}
    (hqP2i : qP2i ≤ Q_P2_tot) (hFitsC2i : RAMDataFits w c₂_init.data)
    (hInvPre0 : InvPre qFuel₁ counts1 (T_R2_tot - tU2i) (Q_P2_tot - qP2i) (W_P2_tot - wP2i)
      ⟨c₂_init.data, c₂_init.touched⟩)
    (hGLR1 : GlobalStateInv w c_lr1) (hpcLR1 : c_lr1.pc = C.uR1InitPC)
    (hC0LR1 : c_lr1.data.regs (capReg 0) = cap0_1) (hC1LR1 : c_lr1.data.regs (capReg 1) = cap1)
    (hBaseLR1 : C.BaseInv c_lr1)
    (hFALR1 : c_lr1.data.regs fcFuel1A = qFuelA) (hF1LR1 : c_lr1.data.regs fcFuel1P = qFuel₁)
    (hP0LR1 : c_lr1.data.regs fcPaused = 0) (hPh1LR1 : c_lr1.data.regs fcR1SavePh = 0)
    (hAdvLR1 : ∀ j : Fin r_A, c_lr1.data.regs (fAAdv j) = 0)
    (hMem0LR1 : ∀ u < advL, c_lr1.data.mem u = 0)
    (hR1LR1 : FlatR1BAt r1B r1S hr₁ c₀_r1i.data c_lr1) (hR2LR1 : FlatR2B w hr₂ c₂_init.data c_lr1)
    (hQLR1 : c_lr1.queries = qP2i)
    (hTimeLR1 : c_lr1.time + r1Cost T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot +
      r2Cost (T_R2_tot - tU2i) (Q_P2_tot - qP2i) (W_P2_tot - wP2i) +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + T_A +
        flatCliAdvQCost n_A nAns_A p_A * Q_A + flatCliResumeOverhead n_1 nAns_1 R₁ +
        16700 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve) ≤ maxTime) :
    CQB cap0_1 cap1 (execQ c_lr1)
      (foldS1 (s1R1(R₁.initP, R₁.tInit)
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits,
            .pausedInit g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1))
        (fun sn => chDoneC(false, sn)) (pure (zeroPrefixCtx, .aborted))
        (fun _ c_R1' qFuel₁' snap₂' =>
          match ramLoad w (RAMSnapshot.empty r_A) [] with
          | none => s1Fin false ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
          | some c_A0 => s1Adv T_A c_A0 qFuelA ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
        R₁.tInit c₀_r1i qFuel₁ ⟨c₂_init.data, c₂_init.touched⟩)) := by
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  obtain ⟨⟨c₀_r1i', hLoadR1i', hHR1i⟩, hCR1i⟩ := S.hR1Init
  rw [hLoadR1i] at hLoadR1i'; injection hLoadR1i' with hEqR1; subst hEqR1
  obtain ⟨c_A0, hLoadA0, hHaltsA0⟩ := S.hAdvHalts
  have hFitsA0 : RAMDataFits w c_A0.data := ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoadA0
  obtain ⟨hA0pc, hA0t, hA0q, hA0regs, hA0mem⟩ := ramLoad_empty_ok hLoadA0
  let tResR1Init := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + T_A +
    flatCliAdvQCost n_A nAns_A p_A * Q_A + flatCliResumeOverhead n_1 nAns_1 R₁ +
    16700 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve
  refine C.execR1 (qG_max := qG_init) (tReserve := tResR1Init) g1KindInit
    (C.R1Adv.ph0 S.hR1InitSitesFit) (by dsimp [tResR1Init]; omega) _ _
    (fun _ _ _ _ _ _ => r1Post5)
    le_rfl (by omega) (S.hInvW.2.1 _ _ _ _ _ _ hInvPre0)
    (RAMSnapshot.empty R₁.r) [] c₀_r1i hLoadR1i (ramDataFits_empty w R₁.r) hHR1i
    (hCR1i c₀_r1i hLoadR1i) qFuel₁ counts1 ⟨c₂_init.data, c₂_init.touched⟩ S.hR1InitKindBound
    hInvPre0 hFitsC2i S.hFitFuel1 cap0_1 c_lr1 hGLR1 hpcLR1 hC0LR1 hC1LR1 hBaseLR1 hF1LR1 hP0LR1
    hPh1LR1 hR1LR1 hR2LR1 (by omega) hTimeLR1 ?_ ?_
  · intro P
    let o : CliCtx :=
      (P.ctx, .pausedInit P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1 P.k1)
    have hVal : VInit1 P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1 P.rem₁'
        (T_R1_tot - P.c_R1.time) (Q_P1_tot - P.qP1_u) (Q_G1_tot - (P.qG1_u + 1))
        (W_P1_tot - P.wP1_u) P.tR2' P.qP2' P.wP2' :=
      ⟨P.htR1_u, by have := P.hqP1_u; omega, by have := P.hqG1_u; omega, by have := P.hwP1_u; omega,
        by have := P.hqP2'; omega, rfl, P.hInvPaused, P.qP1_u, P.qG1_u, P.wP1_u,
        by have := P.hqP1_u; omega, by have := P.hqG1_u; omega, by have := P.hwP1_u; omega,
        P.hPausedR1⟩
    have hMinCost : S.minCost callerBase o ≤
        remTmC (T_R1_tot - P.c_R1.time) (Q_P1_tot - P.qP1_u) (Q_G1_tot - (P.qG1_u + 1))
          (W_P1_tot - P.wP1_u) P.tR2' P.qP2' P.wP2' T_A Q_A + (resOv + 200) := by
      unfold FlatCliSpecAt.minCost; dsimp only [o]
      exact flatCliOptCost_le
        (V := fun p : FlatCliPauseCost K₁ =>
          VInit1 P.g1q P.snap₂' P.c_R1 P.fuelR1 P.ptr1 P.len1 P.outR1 P.outLen1
            p.rem₁ p.tR1 p.qP1 p.qG1 p.wP1 p.tR2 p.qP2 p.wP2)
        (cost := fun p => remTmC p.tR1 p.qP1 p.qG1 p.wP1 p.tR2 p.qP2 p.wP2 T_A Q_A)
        (ovh := resOv + 200)
        (x := ⟨P.rem₁', T_R1_tot - P.c_R1.time, Q_P1_tot - P.qP1_u,
          Q_G1_tot - (P.qG1_u + 1), W_P1_tot - P.wP1_u, P.tR2', P.qP2', P.wP2'⟩) hVal
    exact C.execPaused P o rfl hBaseLR1
      (by have h1 := P.hQPe; have h2 := P.hqP1_u; have h3 := P.hqP2'
          rw [h1, hQLR1]; clear * - hqP2i h2 h3; omega)
      (by have := P.hTimePe; unfold flatCliRemTime at hMinCost
          dsimp only [o, tResR1Init] at hMinCost this ⊢; clear * - hMinCost this; omega)
      fun _ hFrCtrlPI hMemNxtOut hFrNxt hBase =>
        ⟨(hFrCtrlPI 5).trans hBaseLR1.hB1, (hFrCtrlPI 6).trans hBaseLR1.hB2,
         (hFrCtrlPI 9).trans hBaseLR1.hF2, (hFrCtrlPI 7).trans hFALR1,
         fun j => (hFrNxt _ (by simp [regStage, regALen, regOutPtr, regSrcB, regCur,
             regTmp1, regTmp2, regTmp3, (sysReg_ne_fA _ _ _).symm])).trans
           ((P.hFrPe _ (flatCliR1RegFrame_fAAdv j) (by fsp_fne)).trans (hAdvLR1 j)),
         fun u hu => (hMemNxtOut u (by have := flatCliAdvLim_le_two w r1InHi3; omega)).trans
           ((P.hMemFrPe u (Or.inl hu)).trans (hMem0LR1 u hu)),
         hBase, ⟨P.rem₁', T_R1_tot - P.c_R1.time, Q_P1_tot - P.qP1_u, Q_G1_tot - (P.qG1_u + 1),
           W_P1_tot - P.wP1_u, P.tR2', P.qP2', P.wP2', hVal⟩⟩
  · intro H
    have hFrEx : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → H.c_ex.data.regs rg = c_lr1.data.regs rg :=
      fun rg hrg => (H.hFrE rg hrg.2.1 (regFr_ne_aLen hrg)).trans (H.hEx.hFr rg hrg)
    have hMemFrEx : ∀ a, FlatCliR1MemFrame w slotWords a r1InHi3 →
        H.c_ex.data.mem a = c_lr1.data.mem a := fun a ha => H.hmemE ▸ H.hEx.hMem a ha
    obtain ⟨c_la, eLA, hGLA, hpcLA, hmemLA, hqLA, htLA, hFrLA⟩ :=
      flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) C.R1Adv.hLoadAdv hFit0
        (by omega) H.c_ex H.hGEx H.hpcEx
        (by have hTm := H.hEx.hTm; have htE := H.htE; dsimp [tResR1Init] at hTm; clear * - hTm htE; omega)
    rw [eLA, hLoadA0]
    have hLA (rg) (h : rg ≠ regTmp1 := by fsp_fne) := hFrLA rg h
    have hFrCtrlLA (ci : ℕ) (hci : ci < 32 := by decide)
        (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide) :=
      (hLA (flatCtrl ci hci)).trans (hFrEx _ (flatCliR1RegFrame_flatCtrl ci hci hNot))
    have hR1R2 := flatCli_loadEmpty0_r1_r2 H.hR1Ex H.hR2Ex hmemLA hFrLA
    refine C.execAdvLoop T_A qFuelA H.st.qF counts0 H.st.rem₁
      (T_R1_tot - (H.tU + 1 + wordsFor w H.outBits.length)) (Q_P1_tot - H.qP) (Q_G1_tot - H.qG)
      (W_P1_tot - H.wP) H.st.tR2 H.st.qP2 H.st.wP2 H.cap0' c_A0 ⟨H.c₀'.data, H.c₀'.touched⟩
      H.st.snap₂ c_la (by omega) (by have := H.hEx.hqP2; omega) hFitsA0
      H.hFitsC0' H.hEx.hFS2 hHaltsA0 (S.hAdvCanon c_A0 hLoadA0) (S.hAdvKind c_A0 hLoadA0)
      (H.hPost.2.2.2.2.2 H.st.rem₁ H.hEx.hDec) H.hEx.hIP S.hFitFuelA
      (by have hFF1 := S.hFitFuel1; have := H.hEx.hFL; unfold Fits at hFF1 ⊢; omega)
      hGLA (by rw [hpcLA, hA0pc, Nat.add_zero])
      ((hLA _).trans H.hC0Ex) ((hLA _).trans (H.hC1Ex.trans H.hEx.hC1))
      (C.baseInv_of_map hBaseLR1 (hFrCtrlLA 5) (hFrCtrlLA 6) (hFrCtrlLA 9)
        (fun i h1 h2 => (hLA _).trans (hFrEx _ (flatCliR1RegFrame_fR C.hd i h1 h2)))
        (fun a ha => by
          rw [hmemLA, Function.update_of_ne (by rcases ha with ⟨_, _⟩ | h; omega; unfold topSlot28 slotBase at h; omega)]
          exact hMemFrEx a (memFr_hi_t28 C.EC.G_geom ha)))
      ((hFrCtrlLA 7).trans hFALR1) ((hLA _).trans H.hFlEx) ((hFrCtrlLA 2).trans hP0LR1)
      (fun j => (hLA _).trans
        ((hFrEx _ (flatCliR1RegFrame_fAAdv j)).trans ((hAdvLR1 j).trans (hA0regs j).symm)))
      (fun u hu => by
        rw [hmemLA, hA0mem u]; by_cases h0 : u = 0
        · subst h0; simp
        · rw [Function.update_of_ne h0, hMemFrEx u (Or.inl hu)]; exact hMem0LR1 u hu)
      hR1R2.1 hR1R2.2
      (by have h1 := H.hqE.trans H.hEx.hQ; have h2 := H.hqPB; have h3 := H.hEx.hqP2
          rw [hqLA, h1, hQLR1]; clear * - hqP2i h2 h3; omega)
      (by have hTm := H.hEx.hTm; have htE := H.htE; have htB := H.htB
          rw [hA0t, hA0q, Nat.sub_zero, Nat.sub_zero]; unfold flatCliRemTime
          dsimp [tResR1Init] at hTm; clear * - htLA htE htB hTm; omega)

/-! ## §4. Stage-1 Code Slicer & `flatCliProl_exec_at` -/

private theorem flatCliProlCode_progs {basePC : ℕ}
    (hd : depth ≤ 8) (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hHi3Zero : r1InHi3 = true → Q_P1_tot = 0)
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂ basePC ++ postRets) faultPC p)
    (hPreLen : preRets.length = callerBase) (hFitCB : Fits w callerBase)
    (hProg : ProgAt p basePC
      (flatCliProlCodeAt w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 HE.isCoin
        r1InHi3 p_A R₁ hr₁ R₂ hr₂ basePC nextPC (dPC + queryDispatchLen mode) faultPC))
    (hCont : Cli1CCont (spec_out := spec_out) (clsP := clsP) (callerBase := callerBase)
      (maxTime := maxTime) (p := p) S inBitLen depth nextPC saveTopSlot28 Rel_final postReserve
      extraSubTime extraSubQ x K_next cap1) :
    let setupPC := basePC + if saveTopSlot28 then 17 else 0
    Nonempty (Σ' (C : C1Ctx) (loadR1InitPC : ℕ),
      C.uR2InitPC = setupPC + 8 + 2 ∧ C.uR1InitPC = loadR1InitPC + 2 ∧
      ProgAt p basePC (flatProlPreCode w slotWords inBitLen basePC saveTopSlot28) ∧
      ProgAt p setupPC [.const fcBank1 r1B, .const fcBank2 (2 * bankSz w),
        .const fcFuel1A qFuelA, .const fcFuel1P qFuel₁, .const fcFuel2P qFuel₂,
        .const fcPaused 0, .const fcR1SavePh 0, .const fcR2SavePh 0] ∧
      ProgAt p (setupPC + 8) (flatLoadEmptyCode (2 * bankSz w)) ∧
      ProgAt p C.uR2InitPC (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        C.uR2InitPC (C.preAbortChkPC + 126) loadR1InitPC faultPC R₂.initP) ∧
      ProgAt p loadR1InitPC (flatLoadEmptyCode r1B)) := by
  revert hProg; unfold flatCliProlCodeAt
  extract_lets r1Base setupPC uR2InitPC loadR1InitPC uR1InitPC loadAdvPC advQBridgePC advQRetPC
    r1HaltPC extractCtxPC preAbortChkPC
  intro hProg
  have hRetEq : flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂ basePC =
      [preAbortChkPC + 124 + 3 + 1 + 34] := by
    simp [flatCliProlRetTargets, flatCliR1AdvLen, preAbortChkPC, extractCtxPC, r1HaltPC,
      uR1InitPC, loadR1InitPC, uR2InitPC, setupPC]; omega
  rw [hRetEq] at H
  obtain ⟨hPPreC, h1⟩ := progAt_fl_cons setupPC hProg (by rw [flatProlPreCode_length])
  obtain ⟨hPSetup, h2⟩ := progAt_fl_cons (setupPC + 8) h1 rfl
  obtain ⟨hPLR2, h3⟩ := progAt_fl_cons uR2InitPC h2 (by rw [flatLoadEmptyCode_length])
  obtain ⟨hPR2Init, h4⟩ := progAt_fl_cons loadR1InitPC h3 (by rw [relocCallUnit2A_length])
  obtain ⟨hPLR1, h5⟩ := progAt_fl_cons uR1InitPC h4 (by rw [flatLoadEmptyCode_length])
  obtain ⟨hPR1Adv, h13⟩ := progAt_fl_cons r1HaltPC h5 (by rw [flatCliR1AdvBlock_length])
  obtain ⟨hPR1Halt, h14⟩ := progAt_fl_cons (r1HaltPC + 12) h13 (by rw [flatAdvHaltCode_length])
  obtain ⟨hPCD, h15⟩ := progAt_fl_cons extractCtxPC h14 (by rw [relocCallUnit2A_length])
  obtain ⟨hPExt, h16⟩ := progAt_fl_cons (extractCtxPC + 26) h15 (by rw [flatExtractCtx768Code_length])
  obtain ⟨hPJmpNext, h17⟩ := progAt_fl_cons (extractCtxPC + 27) h16 rfl
  obtain ⟨hPAbZero, h18⟩ := progAt_fl_cons (extractCtxPC + 27 + 6) h17 (by rw [zeroWordsCode_length])
  obtain ⟨hPAbTail, h19⟩ := progAt_fl_cons (extractCtxPC + 35) h18 (by simp)
  obtain ⟨hPRouter, h20⟩ := progAt_fl_cons (extractCtxPC + 122) h19 (by rw [flatR1GameQCode_length])
  obtain ⟨hPR2Pre, h21⟩ := progAt_fl_cons preAbortChkPC h20 (by rw [relocCallUnit2A_length])
  obtain ⟨hPAbChk, h22⟩ := progAt_fl_cons (preAbortChkPC + 1) h21 rfl
  obtain ⟨hPPreEx, h23⟩ := progAt_fl_cons (preAbortChkPC + 65) h22 (by rw [flatPreExitCode_length])
  obtain ⟨hPGameRet, h24⟩ := progAt_fl_cons (preAbortChkPC + 124) h23 (by rw [flatR1GameRetCode_length])
  obtain ⟨hPHybBlk, _⟩ := progAt_fl_cons (preAbortChkPC + 211) h24 (by rw [flatCliHybDispatchBlock_length])
  clear hProg h1 h2 h3 h4 h5 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  exact ⟨⟨⟨uR2InitPC, uR1InitPC, loadAdvPC, advQBridgePC, advQRetPC, r1HaltPC, extractCtxPC,
    preAbortChkPC,
    ⟨G_geom, S.hSlot768, hHi3Zero, hMode, S.hLawMPrim, S.hLawG1, S.hShortNEMPrim, S.hShortNEG1,
     fun pq h => S.hMPrimFit pq (Or.inr h), S.hAnsG1Le, S.hSlotG1, S.hBankG1, S.hFitG1, by decide,
     hPreLen, hFitCB, H, hPRouter, hPGameRet, hPHybBlk⟩,
    hd, flatCliR1AdvBlock_progs hPR1Adv, hPR1Halt, hPCD, hPExt, hPJmpNext 0 (by simp), hPAbZero,
    hPAbTail 0 (by simp), hPAbTail 1 (by simp), hPR2Pre, hPAbChk 0 (by simp), hPPreEx, hInSlot, hCont⟩,
    loadR1InitPC, rfl, rfl, hPPreC, hPSetup, hPLR2, hPR2Init, hPLR1⟩⟩
end Cli1CCtxMethods

private theorem flatCliProl_setup8 {setupPC : ℕ} {c_p1 : FlatCliCfg r_A}
    (G_geom : BankGeom w slotWords)
    (hPSetup : ProgAt p setupPC [.const fcBank1 r1B, .const fcBank2 (2 * bankSz w),
      .const fcFuel1A qFuelA, .const fcFuel1P qFuel₁, .const fcFuel2P qFuel₂,
      .const fcPaused 0, .const fcR1SavePh 0, .const fcR2SavePh 0])
    (hPLR2 : ProgAt p (setupPC + 8) (flatLoadEmptyCode (2 * bankSz w)))
    (hFA : Fits w qFuelA) (hF1 : Fits w qFuel₁) (hF2 : Fits w qFuel₂)
    (hGP1 : GlobalStateInv w c_p1) (hpcP1 : c_p1.pc = setupPC)
    (hTime : c_p1.time + 10 ≤ maxTime) :
    ∃ c_lr2 : FlatCliCfg r_A,
      ramExec (spec := spec_out) w p maxTime c_p1 = ramExec w p maxTime c_lr2 ∧
      GlobalStateInv w c_lr2 ∧ c_lr2.pc = setupPC + 8 + 2 ∧
      c_lr2.data.mem = Function.update c_p1.data.mem (2 * bankSz w) 0 ∧
      c_lr2.queries = c_p1.queries ∧ c_lr2.time = c_p1.time + 10 ∧
      c_lr2.data.regs fcBank1 = r1B ∧ c_lr2.data.regs fcBank2 = 2 * bankSz w ∧
      c_lr2.data.regs fcFuel1A = qFuelA ∧ c_lr2.data.regs fcFuel1P = qFuel₁ ∧
      c_lr2.data.regs fcFuel2P = qFuel₂ ∧ c_lr2.data.regs fcPaused = 0 ∧
      c_lr2.data.regs fcR1SavePh = 0 ∧ c_lr2.data.regs fcR2SavePh = 0 ∧
      ∀ rg, (∀ ci (hci : ci < 32), rg ≠ flatCtrl ci hci) → rg ≠ regTmp1 →
        c_lr2.data.regs rg = c_p1.data.regs rg := by
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos _
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  let setupPairs : List (Fin (linkRegs rChain (flatRShift + r_A)) × ℕ) :=
    [(fcBank1, r1B), (fcBank2, 2 * bankSz w), (fcFuel1A, qFuelA), (fcFuel1P, qFuel₁),
     (fcFuel2P, qFuel₂), (fcPaused, 0), (fcR1SavePh, 0), (fcR2SavePh, 0)]
  let s8 : FlatCliCfg r_A :=
    ⟨setupPC + 8, ⟨setupPairs.foldl (fun f kv => Function.update f kv.1 kv.2) c_p1.data.regs,
      c_p1.data.mem⟩, c_p1.time + 8, c_p1.queries, c_p1.touched⟩
  have eSetup : ramExec (spec := spec_out) w p maxTime c_p1 = ramExec w p maxTime s8 := by
    simpa [s8, setupPairs] using exec_constPairs (spec := spec_out) (maxTime := maxTime)
      setupPairs c_p1 hPSetup hpcP1 (fun kv hkv => by
        simp only [setupPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | assumption | (unfold Fits; omega)) (by simp [setupPairs]; omega)
  have hS8Fr : ∀ rg, (∀ ci (hci : ci < 32), rg ≠ flatCtrl ci hci) → s8.data.regs rg = c_p1.data.regs rg :=
    fun rg hrg => foldl_update_eq_of_not_mem c_p1.data.regs setupPairs rg fun kv hkv => by
      simp only [setupPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hrg _ (by decide)
  obtain ⟨c_lr2, eLR2, hGLR2, hpcLR2, hmemLR2, hqLR2, htLR2, hFrLR2⟩ :=
    flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLR2
      (by unfold Fits; omega) (by omega) s8
      ⟨(hS8Fr _ fun _ _ => (flatCtrl_ne_sys _ _ 0 (by decide)).symm).trans hGP1.hZero,
       (hS8Fr _ fun _ _ => (flatCtrl_ne_sys _ _ 1 (by decide)).symm).trans hGP1.hOne,
       (hS8Fr _ fun _ _ => (flatCtrl_ne_sys _ _ 2 (by decide)).symm).trans hGP1.hW,
       hGP1.hMemFits, hGP1.hTouched,
       fun cls => (hS8Fr _ fun ci hci => flatCap_ne_ctrl cls ci hci).symm ▸ hGP1.hCapsFit cls⟩
      rfl (by dsimp only [s8]; omega)
  have hAt (ci : ℕ) (hci : ci < 32) : c_lr2.data.regs (flatCtrl ci hci) =
      setupPairs.foldl (fun f kv => Function.update f kv.1 kv.2) c_p1.data.regs (flatCtrl ci hci) :=
    hFrLR2 _ (by fsp_fne)
  refine ⟨c_lr2, eSetup.trans eLR2, hGLR2, hpcLR2, hmemLR2, hqLR2, by dsimp [s8] at htLR2; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun rg hC hT => (hFrLR2 rg hT).trans (hS8Fr rg hC)⟩ <;>
    (dsimp only [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh]
     rw [hAt]; simp only [setupPairs, List.foldl]; fsp_upd)
end CliStage1Priv
section CliProlPub
private noncomputable def flatCliPrologueAt {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {In_top : Type} [BitCodec In_top] {inBitLen : ℕ}
    (saveTopSlot28 : Bool)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) =
      Subtype.val <$> HE.simMPrim pq)
    (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (hHi3Zero : r1InHi3 = true → Q_P1_tot = 0)
    (S : SpecP) (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue spec_out ansOut mode clsP In_top (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) inBitLen
      (flatRShift + r_A) w slotWords depth S.initP0 saveTopSlot28 where
  comp _ := flatCliStage1Comp liftMP w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx
  numCallers := 1
  callerBase := callerBase
  mkRetTargets := flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂
  hRetLen _ := rfl
  codeLen := flatCliProlLen saveTopSlot28 p_A R₁ R₂
  mkCode := flatCliProlCodeAt w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28
    HE.isCoin r1InHi3 p_A R₁ hr₁ R₂ hr₂
  hCodeLen _ _ _ _ := flatCliProlCodeAt_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  hRetBounds := flatCliProlRetTargets_bounds saveTopSlot28 p_A R₁ R₂
  hProgAllowed basePC nextPC afterDPC faultPC hNext hAfter hFault hIn :=
    flatCliProlCodeAt_progAllowed w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase
      saveTopSlot28 HE.isCoin r1InHi3 p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC
      hNext hFault (hAfter 45 (by decide)) hIn
  instrBitsBound :=
    512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ +
      relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
      relocPhaseBitsTight R₂.chDoneP + 250000
  hInstrBits basePC nextPC afterDPC faultPC hEnd hNext hAfter hFault :=
    flatCliProlCodeAt_instrBits_le G_geom saveTopSlot28 HE.isCoin r1InHi3 S.hSlot768 hNwSmall
      S.hFuelASmall S.hFuel1Small S.hFuel2Small hCBSmall p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC
      faultPC hEnd hNext hAfter hFault
  subTime o := S.minCost callerBase o + extraSubTime
  subQueries _ := Q_P1_tot + Q_P2_tot + extraSubQ
  totalBudget :=
    flatCliTotalTime w callerBase inBitLen T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
      saveTopSlot28 p_A R₁ R₂ + extraSubTime
  totalQueries := 2 * (Q_P1_tot + Q_P2_tot) + extraSubQ
  exec := by
    intro β maxTime abortPC dPC faultPC basePC nextPC preRets postRets p
      hMode H hPreLen hCallerFit hProg Rel_final postReserve K_next x hInEq cap0 cap1 c_prol
      hGProl hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 hTimeProl hCont
    have hFitCB : Fits w callerBase := by unfold Fits at hCallerFit ⊢; omega
    rw [flatCliStage1Comp, flatLiftStage1ToOut_eq_foldSub HE liftMP hLiftRes (ansSess := ansSess)]
    obtain ⟨⟨C, loadR1InitPC, hUR2I, hUR1I, hPPreC, hPSetup, hPLR2, hPR2Init, hPLR1⟩⟩ :=
      flatCliProlCode_progs (HE := HE) (S := S) (extraSubTime := extraSubTime)
        (extraSubQ := extraSubQ) (x := x) (K_next := K_next) (cap1 := cap1)
        (Rel_final := Rel_final) (postReserve := postReserve) hd hInSlot hHi3Zero hMode H hPreLen
        hFitCB hProg hCont
    obtain ⟨c_p1, ePre, hGP1, hpcP1, hC0P1, hC1P1, hFRP1, hFAP1, hMemP1, hT28P1, hQP1, htP1⟩ :=
      flatProlPreCode_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hInSlot hInBank0
        hPPreC x hInEq hInZeroFalse c_prol hGProl hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn
        hMZero hQ0 (by unfold flatCliTotalTime flatCliStage1Fixed at hTimeProl; omega)
    obtain ⟨c_lr2, eSetupLR2, hGLR2, hpcLR2, hmemLR2, hqLR2, htLR2, hS8_b1, hS8_b2, hS8_fa, hS8_f1,
        hS8_f2, hS8_p0, hS8_ph1, hS8_ph2, hLR2_fr⟩ :=
      flatCliProl_setup8 (spec_out := spec_out) (maxTime := maxTime) (G_geom := G_geom)
        (r1InHi3 := r1InHi3) hPSetup hPLR2 S.hFitFuelA S.hFitFuel1 S.hFitFuel2 hGP1 hpcP1
        (by unfold flatCliTotalTime flatCliStage1Fixed at hTimeProl; clear * - htP1 hTimeProl
            cases saveTopSlot28 <;> simp only [↓reduceIte, Bool.false_eq_true] at htP1 hTimeProl <;>
              omega)
    obtain ⟨⟨c₀_r2i, hLoadR2i, hHR2i⟩, hCR2i⟩ := S.hR2Init
    obtain ⟨_, _, _, hRegsR2i, hMemR2i⟩ := ramLoad_empty_ok hLoadR2i
    obtain ⟨⟨c₀_r1i, hLoadR1i, _⟩, _⟩ := S.hR1Init
    rw [ePre, eSetupLR2]; dsimp only [flatCliStage1Raw]
    rw [flatEvalRAMPhase_eq_runWithin hLoadR2i, hLoadR1i, bind_assoc, simulateQ_bind, foldSub_bind]
    let mkAfter (snap₂_0 : RAMSnapshot R₂.r) :=
      foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun o _ => K_next o) (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (s1R1(R₁.initP, R₁.tInit)
            (fun g1q ch sn c f p1 l1 o1 ol1 k1 =>
              pure (decodeOrDefault dfltCtx ch, .pausedInit g1q sn c f p1 l1 o1 ol1 k1))
            (fun sn => chDoneC(false, sn)) (pure (zeroPrefixCtx, .aborted))
            (fun _ c_R1' qF1' sn2' => match ramLoad w (RAMSnapshot.empty r_A) [] with
              | none => s1Fin false ⟨c_R1'.data, c_R1'.touched⟩ qF1' sn2'
              | some c_A0 => s1Adv T_A c_A0 qFuelA ⟨c_R1'.data, c_R1'.touched⟩ qF1' sn2')
            R₁.tInit c₀_r1i qFuel₁ snap₂_0)) ()
    rw [foldSub_congr_halt (K₂ := fun res _ =>
        match res with
        | some (_, c₂') => mkAfter ⟨c₂'.data, c₂'.touched⟩
        | none => mkAfter (RAMSnapshot.empty R₂.r))
      fun res ⟨⟩ => by cases res <;> simp only [pure_bind] <;> rfl]
    let tResR2Init :=
      (2 * T_R1_tot + flatCliPrimStepCost1 callerBase R₁ * Q_P1_tot +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * Q_G1_tot + 12 * W_P1_tot) +
      flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + T_A + flatCliAdvQCost n_A nAns_A p_A * Q_A +
      flatCliResumeOverhead n_1 nAns_1 R₁ + 16800 + 42 * n_A + 11 * (nChMax / w) + extraSubTime +
      postReserve
    refine C.toR2Env.exec 0 (by simp) (by decide) C.uR2InitPC loadR1InitPC
      R₂.initP rfl S.hR2InitSitesFit (flatModelDispR_ge_init R₂) hPR2Init (tReserve := tResR2Init)
      Rel_final (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) _ _
      (fun _ _ _ _ _ _ => r2Post4) le_rfl
      (RAMSnapshot.empty R₂.r) [] c₀_r2i hLoadR2i (ramDataFits_empty w R₂.r) hHR2i (hCR2i c₀_r2i hLoadR2i)
      cap0 cap1 c_lr2 hGLR2 (hpcLR2.trans hUR2I.symm)
      ((hLR2_fr _ (fun ci hci => flatCap_ne_ctrl 0 ci hci) (by fsp_fne)).trans hC0P1)
      ((hLR2_fr _ (fun ci hci => flatCap_ne_ctrl 1 ci hci) (by fsp_fne)).trans hC1P1) hS8_b2 hS8_ph2
      (fun i => (hLR2_fr _ (fun ci hci => embFlatR2_ne_flatCtrl hr₂ i ci hci) (by fsp_fne)).trans
        ((hFAP1 _).trans (hRegsR2i i).symm))
      (fun u hu => by
        rw [hmemLR2, hMemR2i u]; by_cases h0 : u = 0
        · subst h0; simp
        · rw [Function.update_of_ne (by omega)]; exact hMemP1 _ (by omega))
      (by unfold flatCliTotalTime flatCliStage1Fixed flatCliRemTime at hTimeProl; dsimp only [tResR2Init]
          cases saveTopSlot28 <;> simp only [↓reduceIte, Bool.false_eq_true] at htP1 hTimeProl <;>
            clear * - htLR2 htP1 hTimeProl <;> omega) ?_
    intro _ c₂_init tU2i qP2i wP2i cap0_1 c_ex2i hPostR2i hFitsC2i _ hqP2i _ hGEx2i hpcEx2i
      hC0Ex2i hC1Ex2i _ _ _ _ hR2Ex2i hMem2Ex2i hFrEx2i hMemOutEx2i hQEx2i hTimeEx2i
    have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    have hR1End := flatCliR1End_le_four G_geom r1InHi3
    have hAdvTwo := flatCliAdvLim_le_two w r1InHi3
    have hAdvR1 := flatCliAdvLim_le_r1Base w slotWords r1InHi3
    have hDR2 := flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3
    have hDSlots := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
    have hR1Sz2 := flatCliR1Sz_ge2 G_geom S.hSlot768 r1InHi3
    obtain ⟨_, _, _, hRegsR1i, hMemR1i⟩ := ramLoad_empty_ok hLoadR1i
    obtain ⟨c_lr1, eLR1, hGLR1, hpcLR1, hmemLR1, hqLR1, htLR1, hFrLR1⟩ :=
      flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLR1
        (by unfold Fits; omega) (by omega) c_ex2i hGEx2i hpcEx2i
        (by dsimp [tResR2Init] at hTimeEx2i; clear * - hTimeEx2i; omega)
    have hLR1 (rg) (h : rg ≠ regTmp1 := by fsp_fne) := hFrLR1 rg h
    have hFrCtrlI2 (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([0, 1] : List ℕ) := by decide) :=
      (hLR1 (flatCtrl ci hci)).trans (fsp_r2s1_fr_ctrl hFrEx2i ci hci hNot)
    have hMemLR1Out2 : ∀ a, a ≠ r1B →
        (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a) →
        c_lr1.data.mem a = c_p1.data.mem a := fun a hNe ha => by
      rw [hmemLR1, Function.update_of_ne hNe, hMemOutEx2i a ha, hmemLR2,
        Function.update_of_ne (by rcases ha with h | ⟨h, _⟩ | h; omega; omega; unfold hubBuf2Addr at h; omega)]
    rw [eLR1]
    exact C.execProlR1Init hLoadR1i hqP2i hFitsC2i hPostR2i.2.2.2.2 hGLR1 (hpcLR1.trans hUR1I.symm)
      ((hLR1 _).trans hC0Ex2i) ((hLR1 _).trans hC1Ex2i)
      ⟨(hFrCtrlI2 5).trans hS8_b1, (hFrCtrlI2 6).trans hS8_b2, (hFrCtrlI2 9).trans hS8_f2,
       fun a h1 h2 => (hMemLR1Out2 a (by rcases hDSlots with h | h <;> omega)
         (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))).trans (hMemP1 a h2),
       fun i h1 h2 => (hLR1 _).trans ((fsp_r2s1_fr_fR hFrEx2i i h1).trans
         ((hLR2_fr _ (fun ci hci => flatFR_ne_ctrl i ci hci) (by fsp_fne)).trans (hFRP1 i))),
       flatCli_t28_congr hT28P1 fun _ _ => hMemLR1Out2 _
         (by have := G_geom.hSlot_fit; unfold topSlot28 slotBase; omega)
         (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))⟩
      ((hFrCtrlI2 7).trans hS8_fa) ((hFrCtrlI2 8).trans hS8_f1)
      ((hFrCtrlI2 2).trans hS8_p0) ((hFrCtrlI2 16).trans hS8_ph1)
      (fun j => (hLR1 _).trans ((fsp_r2s1_fr_fAAdv hFrEx2i j).trans
        ((hLR2_fr _ (fun ci hci => (flatCtrl_ne_fAAdv ci hci j).symm) (by fsp_fne)).trans (hFAP1 _))))
      (fun u hu => (hMemLR1Out2 u (by omega) (Or.inl (by omega))).trans (hMemP1 u (by omega)))
      ⟨fun i => (hLR1 _).trans ((fsp_r2s1_fr_r1 hFrEx2i i).trans
         ((hLR2_fr _ (fun ci hci => embFlatR1_ne_flatCtrl hr₁ i ci hci) (by fsp_fne)).trans
           ((hFAP1 _).trans (hRegsR1i i).symm))),
       fun u hu => by
         rw [hmemLR1, hMemR1i u]; by_cases h0 : u = 0
         · subst h0; simp
         · rw [Function.update_of_ne (by omega),
             hMemOutEx2i _ (hDR2.elim (fun h => Or.inl (by omega))
               (fun h => Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))),
             hmemLR2, Function.update_of_ne (by rcases hDR2 with h | h <;> omega)]
           exact hMemP1 _ (by omega)⟩
      ⟨fun i => (hLR1 _).trans (hR2Ex2i i),
       fun u hu => by
         rw [hmemLR1, Function.update_of_ne (by rcases hDR2 with h | h <;> omega)]
         exact hMem2Ex2i u hu⟩
      (by rw [hqLR1, hQEx2i, hqLR2, hQP1]; omega)
      (by dsimp [tResR2Init] at hTimeEx2i; clear * - htLR1 hTimeEx2i; omega)
end CliProlPub
section CliStage2Priv
private structure S2Frame (w slotWords : ℕ) (r1InHi3 : Bool) {r_A : ℕ}
    (c₁ c₂ : FlatCfg r_A) : Prop where
  hAdv : ∀ j : Fin r_A, c₂.data.regs (fAAdv j) = c₁.data.regs (fAAdv j)
  hCtrl : ∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
    c₂.data.regs (flatCtrl ci hci) = c₁.data.regs (flatCtrl ci hci)
  hM0 : ∀ u < flatCliAdvLim w r1InHi3, c₂.data.mem u = c₁.data.mem u
  hS0 : ∀ j < slotWords,
    c₂.data.mem (flatSlot w slotWords 0 + j) = c₁.data.mem (flatSlot w slotWords 0 + j)
private theorem S2Frame.refl {r_A : ℕ} {c : FlatCfg r_A} : S2Frame w slotWords r1InHi3 c c :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
private theorem c4_ne {ci : ℕ} (h : ci ∈ ([7, 10, 11, 12] : List ℕ)) :
    ci ≠ 0 ∧ ci ≠ 1 ∧ ci ≠ 9 ∧ ci ≠ 13 ∧ ci ≠ 14 ∧ ci ≠ 15 ∧ ci ≠ 16 ∧
    ci ≠ 17 ∧ ci ≠ 18 ∧ ci ≠ 19 ∧ ci ≠ 20 ∧ ci ≠ 21 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide
private abbrev R2WorkFree (k : Fin (flatRShift + r_A)) : Prop :=
  k.val < 256 ∨ (512 ≤ k.val ∧ k.val ≠ 512 ∧ k.val ≠ 513 ∧ k.val ≠ 529 ∧
    k.val ≠ 530 ∧ k.val ≠ 531 ∧ k.val ≠ 532 ∧ k.val ≠ 533)

/-! ## §2. Stage-2 Environment & Shared Execution Methods -/

section CliStage2Methods
variable {ιOut : Type} {spec_out : OracleSpec ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {σ_ext β : Type} {maxTime abortPC dPC faultPC basePC qUpPC hDonePC Q_P_sub : ℕ}
  {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
private structure FlatCliStage2Env
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP) (S : SpecP)
    (Rel_final : Option (List Bool × FlatCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → FlatCfg r_A → Prop)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) where
  (pausedEntryPC resAbortChkPC loadAdvPC advQBridgePC advQRetPC r1HaltPC postAbortChkPC : ℕ)
  EC : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime 0 n_1 nAns_1 Q_P1_tot
    9 (by decide) ansG1 ansOut mode clsP p abortPC dPC faultPC [] extraRets HE R₁ hr₁ R₂ hr₂
    (r1HaltPC + 11) (resAbortChkPC + 1) (postAbortChkPC + 120) (r1HaltPC + 6)
    (relocCallDispPC2 (pausedEntryPC + 6) R₂.resumeP)
    (relocCallDispPC2 (r1HaltPC + 98) R₂.handlePostP)
    (relocCallDispPC2 (basePC + 12) R₂.finishP)
    (relocCallDispPC2 (resAbortChkPC + 60) R₁.initP)
    (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
    (relocCallDispPC2 (advQRetPC + 64) R₁.finishP) r1InHi3
  R2E : FlatR2Stage2Env (Q_P_tot := Q_P_sub) (ansSess := ansSess) (qPredSess := qPredSess)
    (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := W_P2_tot) (extraRets := extraRets)
    (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
    (maxTime := maxTime) (p := p) HE G_geom R₂ hr₂ (r1HaltPC + 8) (postAbortChkPC + 2)
    (postAbortChkPC + 7) (postAbortChkPC + 67)
    [relocCallDispPC2 (pausedEntryPC + 6) R₂.resumeP,
     relocCallDispPC2 (r1HaltPC + 98) R₂.handlePostP,
     relocCallDispPC2 (basePC + 12) R₂.finishP]
    (flatCliDispR2 R₂) (flatCliPrimStepCost2 0 R₂)
    (flatCliSessStepCost n_sess nAns_sess R₂) Rel_final parentReserve parentInv stepGame K_halt
  R1Adv : FlatCliR1AdvProgs w slotWords r1InHi3 p p_A R₁ hr₁ (resAbortChkPC + 60) loadAdvPC
    advQBridgePC advQRetPC r1HaltPC (r1HaltPC + 11) faultPC
  hPEntry : ProgAt p basePC [.const fcSessCap Q_G2_tot, .branch (.eq fcPaused regZero) (basePC + 4),
    .branch (.eq fcPaused regOne) pausedEntryPC, .jump (r1HaltPC + 8)]
  hProgDoneLoad : ProgAt p (basePC + 4)
    (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2])
  hProgR2Fin : ProgAt p (basePC + 12)
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (basePC + 12) (postAbortChkPC + 2) hDonePC faultPC R₂.finishP)
  hProgFlip : ProgAt p pausedEntryPC (flatLoadFlipCode (2 * bankSz w) flip)
  hpResPh : p[pausedEntryPC + 5]? = some (.const fcR2SavePh 0)
  hProgR2Res : ProgAt p (pausedEntryPC + 6)
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (pausedEntryPC + 6) (postAbortChkPC + 2) resAbortChkPC faultPC R₂.resumeP)
  hpResAb : p[resAbortChkPC]? = some (.branch (.eq regALen regZero) (r1HaltPC + 8))
  hProgR1Ext : ProgAt p r1HaltPC (extractBoolBitCode fcBit2 r1HaltPC)
  hpR1HaltJmp : p[r1HaltPC + 5]? = some (.jump (basePC + 4))
  hpR1FZSet : p[r1HaltPC + 6]? = some (.const fcBit2 0)
  hpR1FZJmp : p[r1HaltPC + 6 + 1]? = some (.jump (basePC + 4))
  hProgR2Post : ProgAt p (r1HaltPC + 98) (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w)
    (bankSz w) (r1HaltPC + 98) (postAbortChkPC + 2) postAbortChkPC faultPC R₂.handlePostP)
  hpPostAb : p[postAbortChkPC]? = some (.branch (.eq regALen regZero) (r1HaltPC + 8))
  hpPostJmp : p[postAbortChkPC + 1]? = some (.jump (resAbortChkPC + 1))
variable {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
  {S : FlatCliSpecAt G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
    qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvR1 InvPre InvPaused InvDone InvPost InvFin r1InHi3}
  {Rel_final : Option (List Bool × FlatCfg r_A) → β → Prop}
  {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → FlatCfg r_A → Prop}
  {stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
    (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
  {K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
local notation "S2Env" =>
  FlatCliStage2Env (G₀ := G₀) (G₁ := G₁) (spec_out := spec_out) (Q_P_sub := Q_P_sub)
    (extraRets := extraRets) (p := p) (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC)
    (basePC := basePC) (qUpPC := qUpPC) (hDonePC := hDonePC) (maxTime := maxTime)
    HE S Rel_final parentReserve parentInv stepGame K_halt
local notation "stepS2" =>
  fun sq (sr : σ_ext × ℕ) K => match Prod.snd sr with
    | 0 => K_halt false (Prod.fst sr)
    | r' + 1 => stepGame sq (Prod.fst sr) (fun ans s' => K ans (s', r'))
local notation "foldS2" oa:max st:max sr:max =>
  foldSub HE.simMPrim stepS2 (fun b s => K_halt b (Prod.fst s))
    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) oa) (st, sr)
local notation "execOut" c:max =>
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)
local notation "CQB" => CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final
local notation "costR1" t:max qP:max qG:max wP:max =>
  (2 * t + flatCliPrimStepCost1 0 R₁ * qP + flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG + 12 * wP)
local notation "costR2" t:max qP:max sr:max wP:max =>
  (2 * t + flatCliPrimStepCost2 0 R₂ * qP + flatCliSessStepCost n_sess nAns_sess R₂ * sr + 12 * wP)
private theorem FlatCliStage2Env.execCatchCAbort (E : S2Env)
    {chkPC cap0' cap1' : ℕ} {st' : σ_ext} {c_ex : FlatCfg r_A}
    (hpAb : p[chkPC]? = some (.branch (.eq regALen regZero) (E.r1HaltPC + 8)))
    (hGEx : GlobalStateInv w c_ex) (hParEx : parentInv st' c_ex) (hpcEx : c_ex.pc = chkPC)
    (hC0Ex : c_ex.data.regs (capReg 0) = cap0') (hC1Ex : c_ex.data.regs (capReg 1) = cap1')
    (hAL0 : c_ex.data.regs regALen = 0) (hTime : c_ex.time + 5 + parentReserve st' ≤ maxTime) :
    CQB cap0' cap1' (execOut c_ex) (K_halt false st') := by
  let c_ab : FlatCfg r_A := ⟨E.r1HaltPC + 8, c_ex.data, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
  have eBr : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_ab := by
    simpa [c_ab, hpcEx] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime) c_ex
      (hpcEx ▸ hpAb) (by rw [hAL0, hGEx.hZero]) (by omega)
  rw [eBr]
  exact E.R2E.execAbort { hGEx with } (fsp_parentPres_refl hParEx E.R2E.hParentPres) rfl
    hC0Ex hC1Ex (by dsimp only [c_ab]; omega)
private theorem FlatCliStage2Env.execR2Finish (E : S2Env)
    (tR2 qP2 wP2 : ℕ) (snap₂ : RAMSnapshot R₂.r) (b₂ : Bool)
    (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ) (c_in : FlatCfg r_A)
    (hInvFin : InvFin tR2 qP2 wP2 snap₂) (hFitsSnap : RAMDataFits w snap₂.data)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in) (hpcIn : c_in.pc = basePC + 4)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hBit2In : c_in.data.regs fcBit2 = if b₂ then 1 else 0)
    (hCapIn : c_in.data.regs fcSessCap = sessRem₀) (hCapFit : Fits w sessRem₀)
    (hR2In : FlatR2B w hr₂ snap₂.data c_in)
    (hTimeIn : c_in.time + costR2 tR2 qP2 sessRem₀ wP2 + parentReserve st₀ + 33 ≤ maxTime) :
    CQB cap0 cap1 (execOut c_in) (foldS2 (flatCliStage2R2Fin w R₂ flip b₂ snap₂) st₀ sessRem₀) :=
  flatR2Finish_exec_gen E.R2E flip S.hR2FinSitesFit (basePC + 4) (basePC + 12) (by omega)
    E.hProgDoneLoad E.hProgR2Fin ⟨by simp, rfl⟩
    (flatModelDispR_ge_fin R₂) tR2 qP2 wP2 snap₂ b₂ st₀ sessRem₀ cap0 cap1 c_in
    (S.hInvW.2.2.2.2.2 _ _ _ _ hInvFin) (S.hR2Fin _ _ _ _ b₂ hInvFin) hFitsSnap hGIn hParIn hpcIn
    hC0In hC1In hBk2In hBit2In hCapIn hCapFit hR2In.1 hR2In.2 hTimeIn
private theorem r1Mem_eq_of_out {w slotWords u : ℕ} {r1InHi3 : Bool} (G_geom : BankGeom w slotWords)
    {m₁ m₂ : ℕ → ℕ} (hu : u < flatCliR1Sz w slotWords r1InHi3)
    (hOut : ∀ a, a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 1) ∨
      (flatSlot w slotWords 2 ≤ a ∧ a < 4 * bankSz w) → m₁ a = m₂ a) :
    m₁ (flatCliR1Base w slotWords r1InHi3 + u) = m₂ (flatCliR1Base w slotWords r1InHi3 + u) := by
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  have : flatSlot w slotWords 2 = 3 * bankSz w + 2 * slotWords := by unfold flatSlot; omega
  cases hHi3 : r1InHi3 <;> simp only [hHi3, flatCliR1Base, flatCliR1Sz] at hu hR1End ⊢
  · exact hOut _ (Or.inl (by omega))
  · exact hOut _ (Or.inr (Or.inr ⟨by omega, by omega⟩))
private theorem FlatCliStage2Env.execR1BitToR2Fin (E : S2Env)
    {qF2' tR2' qP2' wP2' sessRem' cap0' cap1' : ℕ} {b : Bool}
    {rem₁' : Fin K₁ → ℕ} {snap₂' : RAMSnapshot R₂.r} {st' : σ_ext} {c_in c_b : FlatCfg r_A}
    (hIP' : InvPost qF2' rem₁' tR2' qP2' wP2' snap₂') (hFitsS2 : RAMDataFits w snap₂'.data)
    (hFitSC' : Fits w sessRem') (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st' c_in)
    (hC0In : c_in.data.regs (capReg 0) = cap0') (hC1In : c_in.data.regs (capReg 1) = cap1')
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w) (hSCIn : c_in.data.regs fcSessCap = sessRem')
    (hR2In : FlatR2B w hr₂ snap₂'.data c_in)
    (eStep : ramExec (spec := spec_out) w p maxTime c_in = ramExec w p maxTime c_b)
    (hpcB : c_b.pc = basePC + 4) (hBitB : c_b.data.regs fcBit2 = if b then 1 else 0)
    (hFrB : ∀ rg, rg ≠ fcBit2 → c_b.data.regs rg = c_in.data.regs rg)
    (hMemB : c_b.data.mem = c_in.data.mem) (hTcB : ∀ a ∈ c_b.touched, a < 15 * bankSz w)
    (hTimeB : c_b.time + costR2 tR2' qP2' sessRem' wP2' + parentReserve st' + 33 ≤ maxTime) :
    CQB cap0' cap1' (execOut c_in) (foldS2 (flatCliStage2R2Fin w R₂ flip b snap₂') st' sessRem') := by
  rw [eStep]
  exact E.execR2Finish tR2' qP2' wP2' snap₂' b st' sessRem' cap0' cap1' c_b
    (S.hR2PostToFin _ _ _ _ _ _ hIP') hFitsS2
    (fsp_mkGInv_ctrl1 (ci := 3) (by decide) hGIn hFrB (by rw [hMemB]; exact hGIn.hMemFits) hTcB)
    (fsp_parentPres_ctrl1 (ci := 3) (by decide) hParIn E.R2E.hParentPres hFrB (fun _ _ => hMemB ▸ rfl))
    hpcB ((hFrB _ (by fsp_fne)).trans hC0In) ((hFrB _ (by fsp_fne)).trans hC1In)
    ((hFrB _ (by fsp_fne)).trans hBk2In) hBitB ((hFrB _ (by fsp_fne)).trans hSCIn) hFitSC'
    ⟨fun i => (hFrB _ (by fsp_fne)).trans (hR2In.1 i), fun u hu => hMemB ▸ hR2In.2 u hu⟩ hTimeB
private theorem FlatCliStage2Env.execR1HaltToR2Fin (E : S2Env)
    {outBits : List Bool} {qF2' tR2' qP2' wP2' sessRem' cap0' cap1' : ℕ}
    {rem₁' : Fin K₁ → ℕ} {snap₂' : RAMSnapshot R₂.r} {st' : σ_ext} {c_ex : FlatCfg r_A}
    (hDecB : ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
    (hIP' : InvPost qF2' rem₁' tR2' qP2' wP2' snap₂') (hFitsS2 : RAMDataFits w snap₂'.data)
    (hFitSC' : Fits w sessRem') (hGEx : GlobalStateInv w c_ex) (hParEx : parentInv st' c_ex)
    (hpcEx : c_ex.pc = E.r1HaltPC) (hC0Ex : c_ex.data.regs (capReg 0) = cap0')
    (hC1Ex : c_ex.data.regs (capReg 1) = cap1') (hBk2Ex : c_ex.data.regs fcBank2 = 2 * bankSz w)
    (hSCEx : c_ex.data.regs fcSessCap = sessRem') (hALEx : c_ex.data.regs regALen = outBits.length)
    (hAPEndEx : c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ r1B + r1S)
    (hUnpEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits)
    (hR2Ex : FlatR2B w hr₂ snap₂'.data c_ex)
    (hTimeEx : c_ex.time + costR2 tR2' qP2' sessRem' wP2' + parentReserve st' + 40 ≤ maxTime) :
    CQB cap0' cap1' (execOut c_ex)
      (foldS2 (flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outBits) snap₂') st' sessRem') := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hAPtrLt := flatCli_r1Halt_aptrLt G_geom hDecB hAPEndEx
  obtain ⟨c_eb, eEB, hpcEB, hBitEB, hFrEB, hmemEB, _, _, htcEB, htEB⟩ :=
    extractBoolBitCode_exec (spec := spec_out) (maxTime := maxTime) (regBit := fcBit2)
      (Nat.succ_le_of_lt hw0) (by fsp_fne) (by fsp_fne) (by fsp_fne) (by fsp_fne)
      E.hProgR1Ext c_ex hpcEx hGEx.hZero hGEx.hOne (by clear * - hTimeEx; omega)
  let c_d : FlatCfg r_A := ⟨basePC + 4, c_eb.data, c_eb.time + 1, c_eb.queries, c_eb.touched⟩
  have eJ : ramExec (spec := spec_out) w p maxTime c_eb = ramExec w p maxTime c_d := by
    simpa [c_d, hpcEB] using exec_jump (spec := spec_out) (maxTime := maxTime) c_eb
      (hpcEB ▸ E.hpR1HaltJmp) (by clear * - htEB hTimeEx; omega)
  exact E.execR1BitToR2Fin hIP' hFitsS2 hFitSC' hGEx hParEx hC0Ex hC1Ex hBk2Ex hSCEx hR2Ex
    (eEB.trans eJ) rfl (by change c_eb.data.regs fcBit2 = _; rw [hBitEB, hALEx, hUnpEx])
    hFrEB hmemEB (fun a ha => (Finset.mem_insert.1 (htcEB ha)).elim (fun h => h ▸ hAPtrLt) (hGEx.hTouched a))
    (by dsimp [c_d]; clear * - htEB hTimeEx; omega)

/-! ## §3. Stage-2 `R₁` Phase Engine (`flatCliR1Phase2_exec`) -/

private structure R1S2St (K₁ r₂ : ℕ) (σ_ext : Type) where
  (qF2 tR2 qP2 wP2 sr : ℕ)
  rem₁ : Fin K₁ → ℕ
  snap₂ : RAMSnapshot r₂
  st : σ_ext
private structure FlatCliStage2Env.R1Extra (_E : S2Env) (g1KindOK : Fin K₁ → Prop)
    (tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ : ℕ) (rem₁_0 : Fin K₁ → ℕ)
    (c_frame : FlatCfg r_A) (tU qP qG wP _cap0 _cap1 : ℕ) (s : R1S2St K₁ R₂.r σ_ext)
    (c_L : FlatCfg r_A) : Prop where
  hDec : RemDecN g1KindOK qG rem₁_0 s.rem₁
  hIP : InvPost s.qF2 s.rem₁ s.tR2 s.qP2 s.wP2 s.snap₂
  hFS2 : RAMDataFits w s.snap₂.data
  hFF2 : Fits w s.qF2
  hSCLe : s.sr ≤ sessRem₀
  hFitSC : Fits w s.sr
  hPar : parentInv s.st c_L
  hSC : c_L.data.regs fcSessCap = s.sr
  hFr : S2Frame w slotWords r1InHi3 c_frame c_L
  hTm : c_L.time + costR1 (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) +
    costR2 s.tR2 s.qP2 s.sr s.wP2 + tReserve + parentReserve s.st + 13 ≤ maxTime
private abbrev FlatCliStage2Env.R1Exit (E : S2Env) (ph1Idx : Fin 3) (exitPC T_r1 qG_max
    tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ : ℕ) (p₁ : RAMProgram R₁.r)
    (g1KindOK : Fin K₁ → Prop) (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
    (rem₁_0 : Fin K₁ → ℕ)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool) (c_frame : FlatCfg r_A) : Prop :=
  ∀ (X : FlatCliR1HaltCtx E.EC ph1Idx exitPC p₁ T_r1 tR1_0 qP1_0 qG1_0 qG_max wP1_0 post₁
      R1S2St.qF2 R1S2St.snap₂
      (E.R1Extra g1KindOK tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ rem₁_0 c_frame)),
    CQB X.cap0' X.cap1' (execOut X.c_ex)
      (foldS2 (onHalt X.outBits X.c₀' X.st.qF2 X.st.snap₂) X.st.st X.st.sr)
private theorem FlatCliStage2Env.r1Halt_props (E : S2Env)
    {ph1Idx : Fin 3} {exitPC T_r1 qG_max tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ : ℕ}
    {p₁ : RAMProgram R₁.r} {g1KindOK : Fin K₁ → Prop}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {rem₁_0 : Fin K₁ → ℕ} {c_frame : FlatCfg r_A}
    (X : FlatCliR1HaltCtx E.EC ph1Idx exitPC p₁ T_r1 tR1_0 qP1_0 qG1_0 qG_max wP1_0 post₁
      R1S2St.qF2 R1S2St.snap₂
      (E.R1Extra g1KindOK tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ rem₁_0 c_frame)) :
    parentInv X.st.st X.c_ex ∧ X.c_ex.data.regs fcSessCap = X.st.sr ∧
    S2Frame w slotWords r1InHi3 c_frame X.c_ex ∧
    X.c_ex.time + costR1 (tR1_0 - (X.tU + 1 + wordsFor w X.outBits.length))
      (qP1_0 - X.qP) (qG1_0 - X.qG) (wP1_0 - X.wP) +
      costR2 X.st.tR2 X.st.qP2 X.st.sr X.st.wP2 + tReserve + parentReserve X.st.st + 7 ≤ maxTime :=
  ⟨E.R2E.hParentPres X.hEx.hPar (fun rg hAbv => by
      obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact X.hFrE rg hS.1 hS.2.1)
    (fun _ _ => X.hmemE ▸ rfl),
   (X.hFrE _ (by fsp_fne) (by fsp_fne)).trans X.hEx.hSC,
   ⟨fun j => (X.hFrE _ (by fsp_fne) (by fsp_fne)).trans (X.hEx.hFr.hAdv j),
    fun ci hci hM => (X.hFrE _ (by fsp_fne) (by fsp_fne)).trans (X.hEx.hFr.hCtrl ci hci hM),
    fun u hu => X.hmemE ▸ X.hEx.hFr.hM0 u hu, fun j hj => X.hmemE ▸ X.hEx.hFr.hS0 j hj⟩,
   by have hTm := X.hEx.hTm; have htE := X.htE; have htB := X.htB
      clear * - htE hTm htB; omega⟩

section R1Phase2Helpers
variable {g1KindOK : Fin K₁ → Prop} {T_r1 qG_max tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ : ℕ}
  {rem₁_0 : Fin K₁ → ℕ} {c_frame : FlatCfg r_A} {ph1Idx : Fin 3}
private theorem s2Frame_after_gameRet {c_frame c_ex c_gr c_after : FlatCfg r_A}
    {outLen : Fin R₁.r}
    (hAdv : ∀ j : Fin r_A, c_ex.data.regs (fAAdv j) = c_frame.data.regs (fAAdv j))
    (hCtrl : ∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
      c_ex.data.regs (flatCtrl ci hci) = c_frame.data.regs (flatCtrl ci hci))
    (hM0 : ∀ u < advL, c_ex.data.mem u = c_frame.data.mem u)
    (hS0 : ∀ j < slotWords, c_ex.data.mem (flatSlot w slotWords 0 + j) =
      c_frame.data.mem (flatSlot w slotWords 0 + j))
    (hMemA : c_after.data.mem = c_gr.data.mem)
    (hMemGr : ∀ a, a < r1B ∨ r1B + r1S ≤ a → c_gr.data.mem a = c_ex.data.mem a)
    (hFrGr : ∀ rg, rg ∉ (GameRetRegs : List _) → c_gr.data.regs rg = c_ex.data.regs rg)
    (hFrA : ∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen → c_after.data.regs rg = c_gr.data.regs rg) :
    S2Frame w slotWords r1InHi3 c_frame c_after := by
  have hS0G := flatSlot_ge_three_bank w slotWords 0
  have hAdvR1 := flatCliAdvLim_le_r1Base w slotWords r1InHi3
  have hDSlots := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
  have hS0Eq : flatSlot w slotWords 0 = 3 * bankSz w := by unfold flatSlot; omega
  exact ⟨fun j => (hFrA _ (by fsp_fne) (by fsp_fne)).trans ((hFrGr _ (by fsp_fne)).trans (hAdv j)),
    fun ci hci hM => (hFrA _ (by fsp_fne) (by fsp_fne)).trans
      ((hFrGr _ (by fsp_fne)).trans (hCtrl ci hci hM)),
    fun u hu => by rw [hMemA, hMemGr u (Or.inl (by omega))]; exact hM0 u hu,
    fun j hj => by
      rw [hMemA, hMemGr _ (hDSlots.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      exact hS0 j hj⟩
private theorem FlatCliStage2Env.execR1_g1Query (E : S2Env) {p₁ : RAMProgram R₁.r}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool}
    (hKB : ∀ k, g1KindOK k → qG_max ≤ rem₁_0 k)
    (Q : FlatCliR1G1PosCtx E.EC kindOf1 g1KindOK ph1Idx p₁ T_r1 tR1_0 qP1_0 qG1_0 qG_max wP1_0
      post₁ R1S2St.qF2 R1S2St.snap₂
      (E.R1Extra g1KindOK tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ rem₁_0 c_frame))
    (hResumeG1 : ∀ (R : FlatCliR1G1RetCtx Q), CQB R.cap0'' R.cap1'' (execOut R.c_rt)
      (foldS2 (r1Run2 p₁ T_r1 onHalt Q.f (relocQNextCfg w Q.c₀ Q.ptr Q.len Q.outR Q.outLen
        (BitCodec.encode (⟨.inr Q.g1q, R.ans₁⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')))
        R.st'.qF2 R.st'.snap₂) R.st'.st R.st'.sr)) :
    CQB Q.cap0' Q.cap1' (execOut Q.c_rq)
      (foldS2 (r1Run2 p₁ T_r1 onHalt (Q.f + 1) Q.c₀ Q.st.qF2 Q.st.snap₂) Q.st.st Q.st.sr) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  rcases Q with ⟨f, tU, qP, qG, wP, cap0', cap1', qF2', k, ⟨qF2_s, tR2', qP2', wP2', sr', rem₁',
    snap₂', st'⟩, c₀, c_pre, c_q, c_rq, ptr, len, outR, outLen, g1q, rem, hQF, _, _, hpQ, _, hPreT,
    _, hFitQ, _, hDec, hKind1, hG1Len, _, _, _, hqG1, hqGM, _, hAnsAll, hB, hEx, htQ, _, hmemQ,
    hRegsQ, hMemQ, hFrQ, hGRQ, hpcRQ, hFRq, hSORq, hSRRq, hSLRq, hPh2RQ, hMemRQ, _, htRQ, hFrRQ⟩
  dsimp only at hQF hB hEx hResumeG1 ⊢; subst hQF
  obtain ⟨⟨c₀_post, hLoadPost, hHPost⟩, hCPost⟩ :=
    S.hR2Post qF2' rem₁' tR2' qP2' wP2' snap₂' g1q hEx.hIP (remDecN_pos hKB hEx.hDec hqGM hKind1) hG1Len
  obtain ⟨_, _, _, hRegsC0P, hMemC0P⟩ := flatRamLoad_props hLoadPost
  have hMemOutQ := flatR1GameQ_mem_out_hi3 G_geom S.hSlotG1 S.hBankG1 (BitCodec.encode g1q) hG1Len
    c_q.data.mem
  have hMemProps := flatR1GameQ_mem_props (mem₂ := snap₂'.data.mem) hw0 hMemRQ
    (fun u hu => hmemQ ▸ hB.hM2 u hu)
  have hMulG := mul_sub_succ_split (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqG1
  have hCostG : flatCliR1G1StepCost w n_1 nAns_1 R₁ =
      160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ := rfl
  have hDiv1 := Nat.div_le_div_right (c := w) hG1Len
  have hFrRQF : ∀ k' : Fin (flatRShift + r_A),
      (k'.val ≠ 521 ∧ k'.val ≠ 525 ∧ k'.val ≠ 526 ∧ k'.val ≠ 527 ∧ k'.val ≠ 532) →
      c_rq.data.regs (fA k') = c_pre.data.regs (fA k') := fun k' hk' =>
    (hFrRQ _ (flatFA_notMem_r1GameQ 9 (by decide) k' hk')).trans (hFrQ _ (by fsp_fne))
  let cont : List Bool → RAMCfg R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
    fun respBits c₂' => match respBits with
      | [] => pure false
      | _ :: _ =>
          let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q respBits⟩ :
            Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
          let c₀'' := relocQNextCfg w c₀ ptr len outR outLen bits
          if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) then
            if c₀''.time ≤ T_r1 then r1Run2 p₁ T_r1 onHalt f c₀'' qF2' ⟨c₂'.data, c₂'.touched⟩
            else pure false
          else pure false
  rw [show r1Run2 p₁ T_r1 onHalt (f + 1) c₀ (qF2' + 1) snap₂' =
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePostP
          (fPost2 g1q) snap₂' (BitCodec.encode g1q) >>=
          fun p2 => cont p2.1 ⟨0, p2.2.data, 0, 0, p2.2.touched⟩) by
      conv_lhs => unfold flatCliStage2R1Run
      simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte]; rfl,
    flatEvalRAMPhase_eq_runWithin hLoadPost, bind_assoc, simulateQ_bind, foldSub_bind,
    foldSub_congr_halt (K₂ := fun (res : Option (List Bool × RAMCfg R₂.r)) (sr : σ_ext × ℕ) =>
      match res with
      | some (out, c₂') => foldS2 (cont out ⟨0, c₂'.data, 0, 0, c₂'.touched⟩) sr.1 sr.2
      | none => K_halt false sr.1)
    fun | none, ⟨_, _⟩ => by simp only [pure_bind, cont, simulateQ_pure, foldSub_pure]
        | some ⟨_, _⟩, ⟨_, _⟩ => by dsimp only; rw [pure_bind]]
  let tResP := costR1 (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - (qG + 1)) (wP1_0 - wP) +
    (21 * (n_1 + 1 + nAns_1) + 2 * flatCliDispR1 R₁ + 38) + tReserve
  refine flatR2Phase2_exec_gen E.R2E 1 (by simp) (by decide)
    (E.r1HaltPC + 98) E.postAbortChkPC R₂.handlePostP rfl S.hR2PostSitesFit
    (flatModelDispR_ge_post R₂) E.hProgR2Post (tReserve := tResP) _ (fun sr => K_halt false sr.1)
    (fun _ _ _ _ _ _ => r2Post3) (S.hInvW.2.2.2.2.1 _ _ _ _ _ _ hEx.hIP)
    snap₂' (BitCodec.encode g1q) c₀_post hLoadPost hEx.hFS2 hHPost (hCPost c₀_post hLoadPost) st' sr'
    cap0' cap1' c_rq hGRQ
    (fsp_parentPres_r1GameQ (fuelIdx := 9) (by decide) hEx.hPar E.R2E.hParentPres hFrQ hFrRQ hmemQ
      fun a h4 => by
        have := flatSlot_end_le_four_bank G_geom (s := 4) (by decide)
        rw [hMemRQ, hMemOutQ a (Or.inr (Or.inr (by omega)))])
    hpcRQ
    ((hFrRQ _ (by fsp_fne)).trans ((hFrQ _ (by fsp_fne)).trans hB.hC0))
    ((hFrRQ _ (by fsp_fne)).trans ((hFrQ _ (by fsp_fne)).trans hB.hC1))
    ((hFrRQF _ (by dsimp only; decide)).trans hB.hB2) hPh2RQ
    ((hFrRQF _ (by dsimp only; decide)).trans hEx.hSC) hEx.hFitSC
    (fun i => ((hFrRQF _ (by dsimp only; have := i.isLt; omega)).trans (hB.hR2 i)).trans
      (congrFun hRegsC0P.symm i))
    (fun u hu => by rw [hMemProps.1 u hu, hMemC0P])
    (by have hTm := hEx.hTm; dsimp only [tResP] at hTm ⊢
        clear * - htQ htRQ hTm hMulG hCostG hG1Len hDiv1; omega) ?_
  intro respBits c₂' tU2 qP2_u _ wP2_u st'' sr'' cap0'' cap1'' c_ex hPostOut hFitsC2'
    htU2 hqP2_u hwP2_u hSCLe'' hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPGeEx hAPEndEx
    hUnpEx hR2Ex hMem2Ex hFrEx hMemOutEx hTimeEx
  cases respBits with
  | nil =>
      simp only [cont, simulateQ_pure, foldSub_pure]
      exact E.execCatchCAbort E.hpPostAb hGEx hParEx hpcEx hC0Ex hC1Ex hALEx
        (by dsimp only [tResP] at hTimeEx ⊢; clear * - hTimeEx; omega)
  | cons b0 tl =>
      rcases hPostOut.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hIPNext⟩
      · cases hNil
      · let c_j : FlatCfg r_A :=
          ⟨E.postAbortChkPC + 1, c_ex.data, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
        let c_rt : FlatCfg r_A :=
          ⟨E.resAbortChkPC + 1, c_j.data, c_j.time + 1, c_j.queries, c_j.touched⟩
        have e1 : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_j := by
          simpa [c_j, hpcEx] using exec_branch_eq_false (spec := spec_out) (maxTime := maxTime) c_ex
            (hpcEx ▸ E.hpPostAb) (by rw [hALEx, hGEx.hZero]; simp) (by clear * - hTimeEx; omega)
        have e2 : ramExec (spec := spec_out) w p maxTime c_j = ramExec w p maxTime c_rt :=
          exec_jump (spec := spec_out) (maxTime := maxTime) c_j E.hpPostJmp
            (by dsimp [c_j]; clear * - hTimeEx; omega)
        have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
        have hSlot2_rt : unpackWords w c_rt.data.mem (flatSlot w slotWords 2)
            (true :: BitCodec.encode g1q).length = true :: BitCodec.encode g1q :=
          (unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj =>
            have := (wordsFor_mono w (n₁ := (true :: BitCodec.encode g1q).length)
              (by simp; omega)).trans S.hSlotG1
            hMemOutEx _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).trans
            (hMemProps.2.2 (le_trans (Nat.add_le_add_left (wordsFor_mono w hG1Len) 1) S.hBankG1)
              ((wordsFor_mono w (n₁ := (true :: BitCodec.encode g1q).length)
                (by simp; omega)).trans S.hSlotG1))
        have hFrRtFA : ∀ k' : Fin (flatRShift + r_A), R2WorkFree k' →
            c_rt.data.regs (fA k') = c_rq.data.regs (fA k') := fun k' hk' =>
          let hW := flatFA_ne_r2Work (hr₂ := hr₂) k' hk'
          hFrEx k' hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1 hW.2.2.2.2.2.2.2
        have hRtC (k' : Fin (flatRShift + r_A)) (hk : R2WorkFree k' := by exact Or.inr (by dsimp only; omega)) :=
          hFrRtFA k' hk
        have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
          shortAnsAt_of_pair_encode_append hRespLen hPairEnc
        have hRespLe1 : (b0 :: tl).length ≤ nAns_1 := le_trans hRespLen (S.hAnsG1Le g1q hG1Len)
        obtain ⟨hF1, hF2, hT1', _, _, _⟩ := hAnsAll (ws₂.game.decR g1q (b0 :: tl)) hShort1
        rw [e1, e2]; dsimp only [cont]; simp only [hF1, hF2, and_self, hT1', ↓reduceIte]
        exact hResumeG1 ⟨ws₂.game.decR g1q (b0 :: tl), b0 :: tl,
          ⟨qF2', tR2' - tU2, qP2' - qP2_u, wP2' - wP2_u, sr'', dec1(rem₁', g1q),
            ⟨c₂'.data, c₂'.touched⟩, st''⟩, cap0'', cap1'', c_rt,
          hShort1, hPairEnc, hRespLen, { hGEx with }, rfl, hC0Ex, hC1Ex,
          (hRtC _).trans ((hFrRQF _ (by dsimp only; decide)).trans hB.hB1), hBk2Ex,
          (hRtC _).trans ((hFrRQF _ (by dsimp only; decide)).trans hB.hPh),
          (hRtC _).trans hFRq, (hRtC _).trans hSORq, (hRtC _).trans hSRRq, (hRtC _).trans hSLRq,
          hALEx, hSlot2_rt, hUnpEx, hAPGeEx, Nat.le_trans hAPEndEx (Nat.le_add_right _ _),
          ⟨fun i => (hRtC _ (Or.inl (by dsimp only; have := i.isLt; omega))).trans
            ((hFrRQ _ (flatFA_notMem_r1GameQ 9 (by decide) _
              (by dsimp only; have := i.isLt; omega))).trans (hRegsQ i)),
           fun u hu => flatCliR1_mem_after_gameQ G_geom S.hSlotG1 S.hBankG1 hG1Len hMemRQ hMemOutEx
             hMemQ hu⟩,
          ⟨hR2Ex, hMem2Ex⟩,
          by dsimp only [c_rt, c_j, tResP] at hTimeEx ⊢; clear * - hTimeEx hG1Len hRespLe1; omega,
          fun c_gr c_after hMemA hMemGr _ htA hFrGr hFrA => by
            have := flatSlot_ge_three_bank w slotWords 0
            have : flatSlot w slotWords 0 + slotWords ≤ flatSlot w slotWords 1 := by unfold flatSlot; omega
            have : flatSlot w slotWords 0 + slotWords ≤ flatSlot w slotWords 2 := by unfold flatSlot; omega
            have hR1End := flatCliR1End_le_four G_geom r1InHi3
            have hAdv2 := flatCliAdvLim_le_two w r1InHi3
            exact ⟨remDecN_step hKB hEx.hDec hqGM hKind1, hIPNext, hFitsC2',
              by have hFF := hEx.hFF2; dsimp only at hFF ⊢; unfold Fits at hFF ⊢; omega,
              hSCLe''.trans hEx.hSCLe,
              by have hFit := hEx.hFitSC; dsimp only at hFit ⊢; unfold Fits at hFit ⊢; omega,
              fsp_parentPres_gameRet (fsp_parentPres_refl hParEx E.R2E.hParentPres) E.R2E.hParentPres
                hFrGr hFrA (fun a h4 => hMemGr a (Or.inr (by omega))) hMemA,
              (hFrA _ (by fsp_fne) (by fsp_fne)).trans ((hFrGr _ (by fsp_fne)).trans hSCEx),
              s2Frame_after_gameRet
                (fun j => (hFrRtFA _ (Or.inr (by dsimp [flatRShift]; omega))).trans
                  ((hFrRQF _ (by dsimp [flatRShift]; omega)).trans (hEx.hFr.hAdv j)))
                (fun ci hci hM => let hc := c4_ne hM
                  (hFrRtFA _ (Or.inr (by dsimp [flatCtrl]; omega))).trans
                    ((hFrRQF _ (by dsimp [flatCtrl]; omega)).trans (hEx.hFr.hCtrl ci hci hM)))
                (fun u hu => by rw [show c_rt.data.mem u = c_ex.data.mem u from rfl,
                  hMemOutEx u (Or.inl (by omega)), hMemRQ, hMemOutQ u (Or.inl (by omega)), hmemQ]
                                exact hEx.hFr.hM0 u hu)
                (fun j hj => by rw [show c_rt.data.mem _ = c_ex.data.mem _ from rfl,
                  hMemOutEx _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hMemRQ,
                  hMemOutQ _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hmemQ]; exact hEx.hFr.hS0 j hj)
                hMemA hMemGr hFrGr hFrA,
              by dsimp only [c_rt, c_j, tResP] at htA hTimeEx ⊢
                 clear * - htA hTimeEx hG1Len hRespLe1; omega⟩⟩
end R1Phase2Helpers

private theorem flatCliR1Phase2_exec (E : S2Env)
    {T_r1 qG_max : ℕ} {ph1Idx : Fin 3} {uR1PC exitPC : ℕ} {p₁ : RAMProgram R₁.r}
    (hPh : FlatCliR1Ph w slotWords r1InHi3 p R₁ hr₁ (E.r1HaltPC + 11) faultPC
      (relocCallDispPC2 (E.resAbortChkPC + 60) R₁.initP)
      (relocCallDispPC2 (E.advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (E.advQRetPC + 64) R₁.finishP) ph1Idx uR1PC exitPC p₁)
    (g1KindOK : Fin K₁ → Prop) {tR1_0 qP1_0 qG1_0 wP1_0 tReserve srMax : ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ Q_P1_tot) (rem₁_0 : Fin K₁ → ℕ) (hKB : ∀ k, g1KindOK k → qG_max ≤ rem₁_0 k)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (fuelR1 qP_u qG_u wP_u qF2 tR2 qP2 wP2 : ℕ) (rem₁ : Fin K₁ → ℕ)
    (c₀ : RAMCfg R₁.r) (snap₂ : RAMSnapshot R₂.r) (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ)
    (c_frame c_in : FlatCfg r_A) (hFitsC0 : RAMDataFits w c₀.data)
    (hHR1 : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_r1 T_r1 r1S
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < r1S)
      post₁ fuelR1 qP_u qG_u wP_u c₀)
    (hCR1 : ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_r1
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c₀)
    (hDec0 : RemDecN g1KindOK qG_u rem₁_0 rem₁)
    (hIP0 : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂) (hFitsS2 : RAMDataFits w snap₂.data)
    (hFitF2 : Fits w qF2) (hSCLe0 : sessRem₀ ≤ srMax) (hFitSC : Fits w sessRem₀)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hpcIn : c_in.pc = uR1PC + callOff2 p₁ c₀.pc)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk1In : c_in.data.regs fcBank1 = r1B) (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hPh1In : c_in.data.regs fcR1SavePh = ph1Idx.val)
    (hF2In : c_in.data.regs fcFuel2P = qF2) (hSCIn : c_in.data.regs fcSessCap = sessRem₀)
    (hR1In : FlatR1BAt r1B r1S hr₁ c₀.data c_in) (hR2In : FlatR2B w hr₂ snap₂.data c_in)
    (hFr0 : S2Frame w slotWords r1InHi3 c_frame c_in)
    (hTimeIn : c_in.time + costR1 (tR1_0 - c₀.time) (qP1_0 - qP_u) (qG1_0 - qG_u) (wP1_0 - wP_u) +
      costR2 tR2 qP2 sessRem₀ wP2 + tReserve + parentReserve st₀ + 13 ≤ maxTime)
    (hExitR1 : E.R1Exit ph1Idx exitPC T_r1 qG_max tR1_0 qP1_0 qG1_0 wP1_0 tReserve srMax p₁
      g1KindOK post₁ rem₁_0 onHalt c_frame) :
    CQB cap0 cap1 (execOut c_in)
      (foldS2 (r1Run2 p₁ T_r1 onHalt fuelR1 c₀ qF2 snap₂) st₀ sessRem₀) := by
  let RHS : ℕ → R1S2St K₁ R₂.r σ_ext → RAMCfg R₁.r →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β := fun f s c =>
    foldS2 (r1Run2 p₁ T_r1 onHalt f c s.qF2 s.snap₂) s.st s.sr
  have hS0Ge := flatSlot_ge_three_bank w slotWords 0
  have hCostG : flatCliR1G1StepCost w n_1 nAns_1 R₁ =
      160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ := rfl
  refine flatCliR1Exec_gen (T₁ := T_r1) (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0)
    (qG_max := qG_max) (wP1_0 := wP1_0) E.EC g1KindOK hPh hPostB hqP1Le R1S2St.qF2 R1S2St.snap₂
    (E.R1Extra g1KindOK tR1_0 qP1_0 qG1_0 wP1_0 tReserve srMax rem₁_0 c_frame) Rel_final RHS
    (fun hEx => ⟨hEx.hFF2, by have := hEx.hTm; clear * - this; omega⟩)
    (fun hEx htLe ht2 _ _ hFrR hFrM => by
      have hR1End := flatCliR1End_le_four G_geom r1InHi3
      have hAdvR1 := flatCliAdvLim_le_r1Base w slotWords r1InHi3
      have hDSlots := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
      have hFr (rg) (h1 : rg ≠ regTmp1 := by fsp_fne)
          (h2 : ∀ i : Fin R₁.r, rg ≠ embFlatR1 hr₁ i := by intro _; fsp_fne) := hFrR rg h1 h2
      exact ⟨hEx.hDec, hEx.hIP, hEx.hFS2, hEx.hFF2, hEx.hSCLe, hEx.hFitSC,
        E.R2E.hParentPres hEx.hPar (fun rg hAbv => by
            obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
            exact hFrR rg hS.2.2.2.2.2.2.2.1 (fun _ => hFA _))
          (fun a hAbv => hFrM a (Or.inr
            (by have := AutoFlatlinkAdvLoop.fsp_isSavedMemAbove0_not_lt4 hAbv; omega))),
        (hFr _).trans hEx.hSC,
        ⟨fun j => (hFr _).trans (hEx.hFr.hAdv j),
         fun ci hci hM => (hFr _).trans (hEx.hFr.hCtrl ci hci hM),
         fun u hu => (hFrM u (Or.inl (by omega))).trans (hEx.hFr.hM0 u hu),
         fun j hj => (hFrM _ (hDSlots.elim (fun h => Or.inr (by omega))
           (fun h => Or.inl (by unfold flatSlot; omega)))).trans (hEx.hFr.hS0 j hj)⟩,
        by have hTm := hEx.hTm; clear * - ht2 hTm htLe; omega⟩)
    (fun _ s _ _ hNoQ hSW => congrArg (fun x => foldS2 x s.st s.sr) <|
      flatCli_step_det hNoQ hSW (by cli_det_split flatCliStage2R1Run hNoQ) rfl)
    (fun _ _ _ _ _ _ hNoQ hSW => foldSub_step_rand <| by
      cli_rand_split flatCliStage2R1Run hNoQ hSW)
    (fun X => by
      have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) X.hpH X.hSW
      rw [show RHS (X.f + 1) X.st X.c₀ = foldS2 (onHalt X.outBits X.c₀' X.st.qF2 X.st.snap₂) X.st.st X.st.sr by
        dsimp only [RHS]; congr 1; congr 1; conv_lhs => unfold flatCliStage2R1Run
        simp only [X.hpH, hSW2, pure_bind]]
      exact hExitR1 X)
    (fun {f st c₀' ptr len outR outLen pq rem} hpQ hPreT hFitQ hDec hAnsFit =>
      foldSub_step_prim (Prim := MPrimGA ℓ Pt) (G := SessGA ℓ) (by
          conv_lhs => unfold flatCliStage2R1Run
          simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte]; rfl)
        fun ans => by
          obtain ⟨hF1, hF2, hT'⟩ := hAnsFit ans.1 ans.2
          dsimp only [cli2QNextCfg, relocQNextCfg] at hT' ⊢
          simp only [hF1, hF2, and_self, hT', ↓reduceIte]; rfl)
    (fun {tU qP qG wP _ _ qLen aWords _ c_pre _ _ c_after outLen}
        hHi3F hEx htQ _ hmemQ hFrQ hMemD hFrD _ htD hMemA _ htA hFrA _ hqP1 _ hwP1 => by
      have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide)
      have hCostP : flatCliPrimStepCost1 0 R₁ = 110 + 2 * 0 + 2 * flatCliDispR1 R₁ := rfl
      have hMulP := mul_sub_succ_split (flatCliPrimStepCost1 0 R₁) qP1_0 qP hqP1
      have hFrFA : ∀ k : Fin (flatRShift + r_A), k.val ≠ 512 → k.val ≠ 513 → 256 ≤ k.val →
          c_after.data.regs (fA k) = c_pre.data.regs (fA k) := fun k hk0 hk1 hk2 => by
        rw [hFrA _ (sysReg_ne_fA 16 (by decide) k).symm
            (flatFA_ne_of_val (by dsimp [embFlatR1]; have := outLen.isLt; omega)),
          hFrD _ (isHubSavedReg_fA hrChain 0 k) (flatFA_ne_of_val hk0) (flatFA_ne_of_val hk1)
            (fR_ne_fA _ k).symm, hFrQ _ (by fsp_fne)]
      refine ⟨hEx.hDec, hEx.hIP, hEx.hFS2, hEx.hFF2, hEx.hSCLe, hEx.hFitSC,
        fsp_parentPres_mprim G_geom hEx.hPar E.R2E.hParentPres hFrQ hFrD hFrA hmemQ hMemD hMemA,
        (hFrFA _ (by dsimp; decide) (by dsimp; decide) (by dsimp; decide)).trans hEx.hSC,
        ⟨fun j => (hFrFA _ (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega)
            (by dsimp [flatRShift]; omega)).trans (hEx.hFr.hAdv j),
         fun ci hci hM => (hFrFA _ (by dsimp [flatCtrl]; have := (c4_ne hM).1; omega)
           (by dsimp [flatCtrl]; have := (c4_ne hM).2.1; omega) (by dsimp [flatCtrl]; omega)).trans
           (hEx.hFr.hCtrl ci hci hM),
         fun u hu => by
           have hu1 : u < bankSz w := by simpa [hHi3F, flatCliAdvLim] using hu
           rw [hMemA, hMemD u (Or.inl hu1) (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]
           exact hEx.hFr.hM0 u hu,
         fun j hj => by rw [hMemA, hMemD _ (Or.inr (by omega)) (Or.inl (by unfold hubBuf1Addr; omega)),
                          hmemQ]; exact hEx.hFr.hS0 j hj⟩,
        by have := ph1Idx.isLt; have hTm := hEx.hTm; clear * - htQ htD htA hTm hMulP hCostP hwP1 this
           omega⟩)
    (fun {f tU qP qG wP cap0' cap1' st c₀' c_pre c_q c_fz ptr len outR outLen g1q rem}
        hQF0 hpQ hPreT hFitQ hDec _ hqG1 hB hEx htQ _ hmemQ hFrQ hGFz hpcFz hmemFz
        _ htFz hFrFz => by
      rcases st with ⟨qF2', tR2', qP2', wP2', sr', rem₁', snap₂', st'⟩
      dsimp only at hQF0 hB hEx ⊢; subst hQF0
      rw [show RHS (f + 1) ⟨0, tR2', qP2', wP2', sr', rem₁', snap₂', st'⟩ c₀' =
          foldS2 (flatCliStage2R2Fin w R₂ flip false snap₂') st' sr' by
        dsimp only [RHS]; conv_lhs => unfold flatCliStage2R1Run
        simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte]]
      have hMulG := mul_sub_succ_split (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqG1
      let c1 : FlatCfg r_A := ⟨E.r1HaltPC + 6 + 1, c_fz.data.set fcBit2 0, c_fz.time + 1, c_fz.queries, c_fz.touched⟩
      let c2 : FlatCfg r_A := ⟨basePC + 4, c1.data, c1.time + 1, c1.queries, c1.touched⟩
      have e1 : ramExec (spec := spec_out) w p maxTime c_fz = ramExec w p maxTime c1 := by
        simpa [c1, hpcFz] using exec_const (spec := spec_out) (maxTime := maxTime) c_fz
          (hpcFz ▸ E.hpR1FZSet) (Nat.two_pow_pos w)
          (by have := hEx.hTm; clear * - htQ htFz this hMulG hCostG; omega)
      have e2 : ramExec (spec := spec_out) w p maxTime c1 = ramExec w p maxTime c2 :=
        exec_jump (spec := spec_out) (maxTime := maxTime) c1 E.hpR1FZJmp
          (by dsimp [c1]; have := hEx.hTm; clear * - htQ htFz this hMulG hCostG; omega)
      have hFzQ (rg) (h1 : rg ≠ regTmp1 := by fsp_fne)
          (h2 : rg ∉ (QRegs : List _) := by fsp_fne) := (hFrFz rg h1).trans (hFrQ rg h2)
      exact E.execR1BitToR2Fin hEx.hIP hEx.hFS2 hEx.hFitSC hGFz
        (E.R2E.hParentPres hEx.hPar (fun rg hAbv => by
            obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
            exact (hFrFz rg hS.2.2.2.2.2.2.2.1).trans
              (hFrQ rg (by simp [QRegs, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2.1])))
          (fun _ _ => by rw [hmemFz, hmemQ]))
        ((hFzQ _).trans hB.hC0) ((hFzQ _).trans hB.hC1)
        ((hFzQ _).trans hB.hB2) ((hFzQ _).trans hEx.hSC)
        ⟨fun i => (hFzQ _).trans (hB.hR2 i), fun u hu => by rw [hmemFz, hmemQ]; exact hB.hM2 u hu⟩
        (e1.trans e2) rfl (by simp [c2, c1, RAMData.set]) (fun _ h => Function.update_of_ne h _ _)
        rfl hGFz.hTouched
        (by dsimp [c2, c1]; have := hEx.hTm; dsimp only at this; clear * - htQ htFz this hMulG hCostG; omega))
    (fun Q hResumeG1 => E.execR1_g1Query hKB Q hResumeG1)
    fuelR1 qP_u qG_u wP_u cap0 cap1 ⟨qF2, tR2, qP2, wP2, sessRem₀, rem₁, snap₂, st₀⟩ c₀ c_in
    hFitsC0 hHR1 hCR1 hpcIn hR1In.1 hR1In.2
    (FlatCliR1BaseInv.ofGlobal hGIn hC0In hC1In hBk1In hBk2In hPh1In hF2In hR2In)
    ⟨hDec0, hIP0, hFitsS2, hFitF2, hSCLe0, hFitSC, hParIn, hSCIn, hFr0, hTimeIn⟩

/-! ## §4. Stage-2 Adversary Loop (`flatCliAdvLoop2_exec`) -/

private structure AdvS2St (K₁ r₁ r₂ : ℕ) (σ_ext : Type) where
  (qFA tR1 qP1 qG1 wP1 qF2 tR2 qP2 wP2 sr : ℕ)
  rem₁ : Fin K₁ → ℕ
  sn₁ : RAMSnapshot r₁
  sn₂ : RAMSnapshot r₂
  st : σ_ext
private structure FlatCliStage2Env.AdvExtra (_E : S2Env) (s : AdvS2St K₁ R₁.r R₂.r σ_ext)
    (rem₀' : Fin K₀ → ℕ) (c0 c1 : ℕ) (c_a : RAMCfg r_A) (c_l : FlatCfg r_A) : Prop where
  hIR1 : InvR1 s.qFA rem₀' s.tR1 s.qP1 s.qG1 s.wP1 s.rem₁ s.sn₁
  hIP : InvPost s.qF2 s.rem₁ s.tR2 s.qP2 s.wP2 s.sn₂
  hFS1 : RAMDataFits w s.sn₁.data
  hFS2 : RAMDataFits w s.sn₂.data
  hFFA : Fits w s.qFA
  hFF2 : Fits w s.qF2
  hFSC : Fits w s.sr
  hPar : parentInv s.st c_l
  hC0 : c_l.data.regs (capReg 0) = c0
  hC1 : c_l.data.regs (capReg 1) = c1
  hB1 : c_l.data.regs fcBank1 = r1B
  hB2 : c_l.data.regs fcBank2 = 2 * bankSz w
  hFA : c_l.data.regs fcFuel1A = s.qFA
  hF2 : c_l.data.regs fcFuel2P = s.qF2
  hSC : c_l.data.regs fcSessCap = s.sr
  hR1 : FlatR1BAt r1B r1S hr₁ s.sn₁.data c_l
  hR2 : FlatR2B w hr₂ s.sn₂.data c_l
  hTm : c_l.time + flatCliRemTime w 0 n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
    s.tR1 s.qP1 s.qG1 s.wP1 s.tR2 s.qP2 s.sr s.wP2 (T_A - c_a.time) (Q_A - c_a.queries) +
    parentReserve s.st + 80 ≤ maxTime
private theorem FlatCliStage2Env.adv2_onHalt (E : S2Env)
    (F : FlatCliAdvFinCtx G₀ r_A R₁.r K₀ w slotWords T_A (E.advQRetPC + 52) r1InHi3 p_A
      AdvS2St.qFA AdvS2St.sn₁ E.AdvExtra) :
    CQB F.cap0 F.cap1 (execOut F.c_fin)
      (foldS2 (advLoop2 (F.f + 1) F.c_A F.s.qFA F.s.sn₁ F.s.qF2 F.s.sn₂) F.s.st F.s.sr) := by
  have hFrCap := F.frCap
  have hFrC (ci : ℕ) (hci : ci < 32 := by decide) (h4 : ci ≠ 4 := by decide)
      (h16 : ci ≠ 16 := by decide) := F.frCtrl ci hci h4 h16
  rcases F with ⟨f, cap0', cap1',
    ⟨qFA', tR1', qP1', qG1', wP1', qF2', tR2', qP2', wP2', sr', rem₁', sn₁, sn₂, st'⟩,
    rem₀', c_a, c_l, c_prev, c_fin, b, c₀_fin, hE, hLoadFin, hGFin, hpcFin, hPhFin, hMemP, _,
    hFrP, hRegsC0, hMem1Fin, hMemOutFin, hFrFin, _, htFin, hCase⟩
  dsimp only at hE hLoadFin hRegsC0 hCase hFrCap hFrC ⊢
  rw [show advLoop2 (f + 1) c_a qFA' sn₁ qF2' sn₂ = finRun2 b sn₁ qF2' sn₂ by
    rcases hCase with ⟨_, _, _, _, hpH, hSW, rfl⟩ | ⟨_, _, _, _, _, _, hQ0, rfl, hpQ, hPreT, hFitQ, hDec⟩
    · have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
      conv_lhs => unfold flatCliStage2AdvLoop
      simp only [hpH, hSW2, pure_bind]
    · conv_lhs => unfold flatCliStage2AdvLoop
      simp only [hpQ, hPreT, hFitQ, hDec, hQ0, ↓reduceIte]]
  obtain ⟨⟨c₀_fin', hLoadFin', hHFin⟩, hCFin⟩ := S.hR1Fin qFA' rem₀' tR1' qP1' qG1' wP1' rem₁' sn₁ b hE.hIR1
  rw [hLoadFin] at hLoadFin'; cases hLoadFin'
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  have hR1Sz2 := flatCliR1Sz_ge2 G_geom S.hSlot768 r1InHi3
  have hR1R2 := flatCli_advHalt_r1_r2_frame hR1Sz2 hE.hR1
    hE.hR2 hRegsC0 hMemP hFrP hMem1Fin hMemOutFin hFrFin
  unfold flatCliStage2FinRun; rw [hLoadFin]
  refine flatCliR1Phase2_exec E (E.R1Adv.ph2 S.hR1FinSitesFit) g1KindFin
    (tR1_0 := tR1') (qP1_0 := qP1') (qG1_0 := qG1') (wP1_0 := wP1') (tReserve := 34) (srMax := sr')
    (fun _ _ _ _ _ _ => r1Post5)
    (S.hInvW.1 _ _ _ _ _ _ _ _ hE.hIR1) rem₁' (S.hR1FinKindBound _ _ _ _ _ _ _ _ hE.hIR1) _
    R₁.tFin 0 0 0 qF2' tR2' qP2' wP2' rem₁' c₀_fin sn₂ st' sr' cap0' cap1' c_fin c_fin
    (ramDataFits_ramLoad hE.hFS1 hLoadFin) hHFin (hCFin c₀_fin hLoadFin) (RemDecN.zero rem₁')
    hE.hIP hE.hFS2 hE.hFF2 le_rfl hE.hFSC hGFin
    (fsp_parentPres_advHalt (bIdx := 4) (phIdx := 16) (by decide) (by decide) hE.hPar E.R2E.hParentPres
      hFrP hFrFin hMemP fun a h4 => hMemOutFin a (Or.inr (by omega)))
    (by rw [hpcFin, (flatRamLoad_props hLoadFin).1, callOff2_zero, Nat.add_zero])
    ((hFrCap 0).trans hE.hC0) ((hFrCap 1).trans hE.hC1) ((hFrC 5).trans hE.hB1)
    ((hFrC 6).trans hE.hB2) hPhFin ((hFrC 9).trans hE.hF2) ((hFrC 21).trans hE.hSC)
    hR1R2.1 hR1R2.2 S2Frame.refl
    (by have hTm := hE.hTm; dsimp only at hTm
        rw [(flatRamLoad_props hLoadFin).2.1, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
        unfold flatCliRemTime at hTm; clear * - htFin hTm; omega) ?_
  intro X; obtain ⟨hParEx, hSCEx, _, hTimeEx⟩ := E.r1Halt_props X
  exact E.execR1HaltToR2Fin X.hPost.2.2.2.2.2 X.hEx.hIP X.hEx.hFS2
    (by have := X.hEx.hSCLe; have hFSC := hE.hFSC; dsimp only at hFSC; unfold Fits at hFSC ⊢; omega)
    X.hGEx hParEx X.hpcEx X.hC0Ex X.hC1Ex X.hB2Ex hSCEx X.hALEx X.hAPEnd X.hUnpEx X.hR2Ex
    (by clear * - hTimeEx; omega)
private theorem flatCliAdvLoop2_exec (E : S2Env)
    (fuelA qFA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ) (rem₁ : Fin K₁ → ℕ)
    (qF2 tR2 qP2 wP2 : ℕ) (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ)
    (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r) (c_L : FlatCfg r_A)
    (hFitsA : RAMDataFits w c_A.data) (hFitsS1 : RAMDataFits w snap₁.data)
    (hFitsS2 : RAMDataFits w snap₂.data)
    (hHaltsA : ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < advL)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A)
    (hCanonA : ramCanonQueriesWhere G₀ w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q) p_A T_A ans_A fuelA c_A)
    (hKindA : RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A)
    (hInvR1 : InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hInvPost : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂)
    (hFitFA : Fits w qFA) (hFitF2 : Fits w qF2) (hFitSC : Fits w sessRem₀)
    (hGL : GlobalStateInv w c_L) (hParL : parentInv st₀ c_L) (hpcL : c_L.pc = E.loadAdvPC + 2 + c_A.pc)
    (hC0L : c_L.data.regs (capReg 0) = cap0) (hC1L : c_L.data.regs (capReg 1) = cap1)
    (hBk1L : c_L.data.regs fcBank1 = r1B) (hBk2L : c_L.data.regs fcBank2 = 2 * bankSz w)
    (hFAL : c_L.data.regs fcFuel1A = qFA) (hF2L : c_L.data.regs fcFuel2P = qF2)
    (hSCL : c_L.data.regs fcSessCap = sessRem₀)
    (hAdvRegs : ∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j)
    (hMem0 : ∀ u < advL, c_L.data.mem u = c_A.data.mem u)
    (hR1L : FlatR1BAt r1B r1S hr₁ snap₁.data c_L) (hR2L : FlatR2B w hr₂ snap₂.data c_L)
    (hTimeL : c_L.time + flatCliRemTime w 0 n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
      tR1 qP1 qG1 wP1 tR2 qP2 sessRem₀ wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
      parentReserve st₀ + 80 ≤ maxTime) :
    CQB cap0 cap1 (execOut c_L)
      (foldS2 (advLoop2 fuelA c_A qFA snap₁ qF2 snap₂) st₀ sessRem₀) := by
  let RHS : ℕ → RAMCfg r_A → AdvS2St K₁ R₁.r R₂.r σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β := fun f c s =>
    foldS2 (advLoop2 f c s.qFA s.sn₁ s.qF2 s.sn₂) s.st s.sr
  have hAdvCost : flatCliAdvQCost n_A nAns_A p_A =
      100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
  have hAdvR1 := flatCliAdvLim_le_r1Base w slotWords r1InHi3
  have hAdv2 := flatCliAdvLim_le_two w r1InHi3
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  have hDR2 := flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3
  refine flatCliAdvLoop_exec_gen (ans_A := ans_A) (ansOut := ansOut) (clsP := clsP)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (maxTime := maxTime)
    (advBasePC := E.loadAdvPC + 2) (advQBridgePC := E.advQBridgePC) (advQRetPC := E.advQRetPC)
    (advHaltPC := E.advQRetPC + 52) (faultPC := faultPC) (kindOf0 := kindOf0) (r1InHi3 := r1InHi3)
    G_geom S.hSlot768 S.hLawG0 S.hASitesFit S.hGameQ0Pos S.hSlotQA S.hBankQA S.hFitQA
    E.R1Adv.hAdv E.R1Adv.hQB E.R1Adv.hQR E.R1Adv.hAdvHalt
    Rel_final AdvS2St.qFA AdvS2St.sn₁ E.AdvExtra RHS
    (fun hE => by have hTm := hE.hTm; unfold flatCliRemTime at hTm; clear * - hTm; omega)
    (fun hE hLe hT' hQ' hFrR hFrM _ htL =>
      let hF (rg) (h : ∀ j : Fin r_A, rg ≠ fAAdv j := by intro _; fsp_fne) := hFrR rg h
      ⟨hE.hIR1, hE.hIP, hE.hFS1, hE.hFS2, hE.hFFA, hE.hFF2, hE.hFSC,
       fsp_parentPres_fAAdv hE.hPar E.R2E.hParentPres hFrR (fun a h4 => hFrM a (by omega)),
       (hF _).trans hE.hC0, (hF _).trans hE.hC1, (hF _).trans hE.hB1, (hF _).trans hE.hB2,
       (hF _).trans hE.hFA, (hF _).trans hE.hF2, (hF _).trans hE.hSC,
       ⟨fun i => (hF _).trans (hE.hR1.1 i), fun u hu => (hFrM _ (by omega)).trans (hE.hR1.2 u hu)⟩,
       ⟨fun i => (hF _).trans (hE.hR2.1 i), fun u hu => (hFrM _ (by omega)).trans (hE.hR2.2 u hu)⟩,
       by have hTm := hE.hTm; unfold flatCliRemTime at hTm ⊢; rw [hQ']; clear * - hTm htL hLe hT'
          omega⟩)
    (fun {f c_a c_a' s} hNoQ hSW => congrArg (fun x => foldS2 x s.st s.sr) <|
      flatCli_step_det hNoQ hSW (by cli_det_split flatCliStage2AdvLoop hNoQ) rfl)
    (fun hpR _ hSW => foldSub_step_rand <| by
      have hNoQ := noQ_of_rand hpR
      cli_rand_split flatCliStage2AdvLoop hNoQ hSW)
    (fun hE => ⟨hE.hFA, hE.hFFA, hE.hR1.2⟩)
    (fun F => E.adv2_onHalt F)
    (fun H hRetToLoop => by
      have hBrC (ci : ℕ) (hci : ci < 32 := by decide) (h7 : ci ≠ 7 := by decide)
          (h16 : ci ≠ 16 := by decide) (h10 : ci ≠ 10 := by decide) (h11 : ci ≠ 11 := by decide)
          (h12 : ci ≠ 12 := by decide) := H.frCtrl ci hci h7 h16 h10 h11 h12
      have hBrCap := H.frCap; have hBrAdv := H.frAdv; have hBrFR := H.frFR
      have hMem0Br := fun {u : ℕ} (hu : u < flatCliAdvLim w r1InHi3) => H.mem0Br hu
      have hR1R2Br := H.r1r2Frame (hr₁ := hr₁) (hr₂ := hr₂) H.hE.hR1 H.hE.hR2
      rcases H with ⟨f, qFA', cap0', cap1', k,
        ⟨qFA_s, tR1', qP1', qG1', wP1', qF2', tR2', qP2', wP2', sr', rem₁', sn₁, sn₂, st'⟩,
        rem₀', c_a, c_l, c_br, ptr, len, outR, outLen, g0q, remQ, c₀_h, hQF, hFitsA', hE, hGL',
        hpQ, _, hQA1, hPreT, hFitQ, _, hDec, hLenLeA, hLenEqG, hRemPos, hAdvNext, hLoadH,
        hGBr, hpcBr, hFABr, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0, hMem1Br, hMemBrOut, hSlot0Br,
        _, htBr, _, _, _⟩
      dsimp only at hQF hE hLoadH hRegsC0 hRetToLoop hBrC hBrCap hBrAdv hBrFR hMem0Br hR1R2Br ⊢; subst hQF
      obtain ⟨⟨c₀_h', hLoadH', hHH⟩, hCH⟩ :=
        S.hR1Handle qFA' rem₀' tR1' qP1' qG1' wP1' rem₁' sn₁ g0q hE.hIR1 hRemPos hLenLeA
      rw [hLoadH] at hLoadH'; cases hLoadH'
      have hMulQA := mul_sub_succ_split (flatCliAdvQCost n_A nAns_A p_A) Q_A c_a.queries hQA1
      rw [show RHS (f + 1) c_a ⟨qFA' + 1, tR1', qP1', qG1', wP1', qF2', tR2', qP2', wP2',
          sr', rem₁', sn₁, sn₂, st'⟩ =
          foldS2 (r1Run2 R₁.handleP (fStep1 g0q)
            (fun outR1 c_R1' qF2'' snap₂' =>
              let bits := BitCodec.encode (⟨g0q, ws₁.game.decR g0q outR1⟩ : Σ q', G₀.Range q')
              let c_a' := relocQNextCfg w c_a ptr len outR outLen bits
              let sn₁' : RAMSnapshot R₁.r := ⟨c_R1'.data, c_R1'.touched⟩
              if Fits w bits.length ∧ Fits w (c_a.data.regs outR + (packBits w bits).length) then
                if c_a'.time ≤ T_A then advLoop2 f c_a' qFA' sn₁' qF2'' snap₂'
                else finRun2 false sn₁' qF2'' snap₂'
              else finRun2 false sn₁' qF2'' snap₂')
            (fStep1 g0q) c₀_h qF2' sn₂) st' sr' by
        dsimp only [RHS]; congr 1; congr 1; conv_lhs => unfold flatCliStage2AdvLoop
        simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte, hLoadH]; rfl]
      let tResH := (T_A - c_a.time) + flatCliAdvQCost n_A nAns_A p_A * (Q_A - (c_a.queries + 1)) +
        (21 * (n_A + nAns_A) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length + 15) + 80
      refine flatCliR1Phase2_exec E (E.R1Adv.ph1 S.hR1HandleSitesFit) (g1KindStep g0q)
        (tR1_0 := tR1') (qP1_0 := qP1') (qG1_0 := qG1') (wP1_0 := wP1') (tReserve := tResH) (srMax := sr')
        (fun _ _ _ _ _ _ => r1Post5)
        (S.hInvW.1 _ _ _ _ _ _ _ _ hE.hIR1) rem₁'
        (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hE.hIR1 hRemPos hLenLeA) _
        (fStep1 g0q) 0 0 0 qF2' tR2' qP2' wP2' rem₁' c₀_h sn₂ st' sr' cap0' cap1' c_br c_br
        (ramDataFits_ramLoad hE.hFS1 hLoadH) hHH (hCH c₀_h hLoadH) (RemDecN.zero rem₁')
        hE.hIP hE.hFS2 hE.hFF2 le_rfl hE.hFSC hGBr
        (fsp_parentPres_bridge_lt4 hE.hPar E.R2E.hParentPres hGL' hGBr hBrCap hBrFR fun a h4 =>
          hMemBrOut a (Or.inr (by omega))
            (Or.inr (by have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega)))
        (by rw [hpcBr, (flatRamLoad_props hLoadH).1, callOff2_zero, Nat.add_zero])
        ((hBrCap 0).trans hE.hC0) ((hBrCap 1).trans hE.hC1)
        ((hBrC 5).trans hE.hB1)
        ((hBrC 6).trans hE.hB2)
        hPh1Br
        ((hBrC 9).trans hE.hF2)
        ((hBrC 21).trans hE.hSC)
        hR1R2Br.1 hR1R2Br.2 S2Frame.refl
        (by have hTm := hE.hTm; dsimp only [tResH] at hTm ⊢
            rw [(flatRamLoad_props hLoadH).2.1, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
            unfold flatCliRemTime at hTm
            clear * - htBr hTm hMulQA hAdvCost hLenEqG hLenLeA; omega) ?_
      intro X; obtain ⟨hParEx, hSCEx, hFrS2, hTimeEx⟩ := E.r1Halt_props X
      obtain ⟨_, _, _, _, _, hRespLen, hPairEnc, hIR1Next⟩ := X.hPost
      have hRespLenMax : X.outBits.length ≤ nAns_A := le_trans hRespLen (S.hAnsALe g0q)
      have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q X.outBits) :=
        shortAnsAt_of_pair_encode_append hRespLen hPairEnc
      obtain ⟨hFitB0, hFitOut0, hTA', _⟩ := hAdvNext (ws₁.game.decR g0q X.outBits) hShort0
      simp only [hFitB0, hFitOut0, and_self, hTA', ↓reduceIte]
      exact hRetToLoop ⟨ws₁.game.decR g0q X.outBits, X.outBits,
        ⟨qFA', tR1' - (X.tU + 1 + wordsFor w X.outBits.length), qP1' - X.qP, qG1' - X.qG, wP1' - X.wP,
          X.st.qF2, X.st.tR2, X.st.qP2, X.st.wP2, X.st.sr, X.st.rem₁, ⟨X.c₀'.data, X.c₀'.touched⟩,
          X.st.snap₂, X.st.st⟩,
        X.cap0', X.cap1', X.c_ex, hShort0, hPairEnc, X.hGEx, X.hpcEx,
        (hFrS2.hCtrl 10 (by decide) (by simp)).trans hSOBr,
        (hFrS2.hCtrl 11 (by decide) (by simp)).trans hSRBr,
        (hFrS2.hCtrl 12 (by decide) (by simp)).trans (hSLBr.trans hLenEqG),
        X.hALEx, hAdvR1.trans X.hAPGe, by have := X.hAPEnd; clear * - this hR1End; omega,
        flatCli_slot0_congr hLenLeA S.hSlotQA hFrS2.hS0 (hLenEqG ▸ hSlot0Br),
        X.hUnpEx, fun j => (hFrS2.hAdv j).trans (hBrAdv j),
        fun u hu => (hFrS2.hM0 u hu).trans (hMem0Br hu),
        by dsimp only [tResH] at hTimeEx ⊢; clear * - hTimeEx hLenLeA hRespLenMax; omega,
        fun c_next hMemNOut0 hFrN _ htN =>
          let hN (rg) (h : rg ∉ AdvRetRegs outLen := by fsp_fne) := hFrN rg h
          ⟨hIR1Next X.st.rem₁ X.hEx.hDec, X.hEx.hIP, X.hFitsC0', X.hEx.hFS2,
           by have hFFA := hE.hFFA; dsimp only at hFFA ⊢; unfold Fits at hFFA ⊢; clear * - hFFA; omega,
           X.hEx.hFF2,
           by have := X.hEx.hSCLe; have hFSC := hE.hFSC; dsimp only at hFSC ⊢; unfold Fits at hFSC ⊢
              clear * - hFSC this; omega,
           fsp_parentPres_advRet hParEx E.R2E.hParentPres hFrN (fun a h4 => hMemNOut0 a (by omega)),
           (hN _).trans X.hC0Ex, (hN _).trans X.hC1Ex, (hN _).trans X.hB1Ex, (hN _).trans X.hB2Ex,
           (hN _).trans ((hFrS2.hCtrl 7 (by decide) (by simp)).trans hFABr),
           (hN _).trans X.hFlEx, (hN _).trans hSCEx,
           fsp_advRet_r1At hAdvR1 X.hR1Ex hFrN hMemNOut0,
           fsp_advRet_r2 hAdv2 X.hR2Ex hFrN hMemNOut0,
           by unfold flatCliRemTime; dsimp only [tResH, relocQNextCfg] at hTimeEx htN ⊢
              clear * - hTimeEx htN hLenLeA hRespLenMax; omega⟩⟩)
    (fun {s _ _ _ _ _ _ g0q} hQF hE hRemPos hLenLe => by
      have ⟨⟨c, h, _⟩, _⟩ := S.hR1Handle _ _ _ _ _ _ _ _ g0q (hQF ▸ hE.hIR1) hRemPos hLenLe; exact ⟨c, h⟩)
    fuelA ⟨qFA, tR1, qP1, qG1, wP1, qF2, tR2, qP2, wP2, sessRem₀, rem₁, snap₁, snap₂, st₀⟩
    rem₀ cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0
    ⟨hInvR1, hInvPost, hFitsS1, hFitsS2, hFitFA, hFitF2, hFitSC, hParL, hC0L, hC1L, hBk1L, hBk2L,
     hFAL, hF2L, hSCL, hR1L, hR2L, hTimeL⟩

/-! ## §5. Stage-2 Resume Bridge (`execSub_resume`) -/

private structure SubS1State (E : S2Env) (callerBase cap0 cap1 : ℕ)
    (st₀ : σ_ext) (c_in : FlatCfg r_A) where
  s1 : FlatCfg r_A
  eSetCap : ramExec (spec := spec_out) w p maxTime c_in = ramExec w p maxTime s1
  hFrS1 : ∀ rg, rg ≠ fcSessCap → s1.data.regs rg = c_in.data.regs rg
  hMemS1 : s1.data.mem = c_in.data.mem
  hs1PC : s1.pc = basePC + 1
  hs1SC : s1.data.regs fcSessCap = Q_G2_tot
  hs1T : s1.time = c_in.time + 1
  hGs1 : GlobalStateInv w s1
  hParS1 : parentInv st₀ s1
  hC0S1 : s1.data.regs (capReg 0) = cap0
  hC1S1 : s1.data.regs (capReg 1) = cap1
  hBk1S1 : s1.data.regs fcBank1 = r1B
  hBk2S1 : s1.data.regs fcBank2 = 2 * bankSz w
  hF2S1 : s1.data.regs fcFuel2P = qFuel₂
  hGoPaused : c_in.data.regs fcPaused = 1 →
    ramExec (spec := spec_out) w p maxTime c_in =
      ramExec (spec := spec_out) w p maxTime ⟨E.pausedEntryPC, s1.data, s1.time + 2, s1.queries, s1.touched⟩
  hPausedBaseS1 : ∀ {p₁ : RAMProgram R₁.r} {T_r1 phVal k1 : ℕ} {g1q : G₁.Domain}
      {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r} {ptr1 len1 outR1 outLen1 : Fin R₁.r},
    flatCliPausedR1Base w slotWords n_1 r1InHi3 p₁ T_r1 hr₁ hr₂ phVal g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 c_in.data.mem (fun k => c_in.data.regs (fA k)) →
    flatCliPausedR1Base w slotWords n_1 r1InHi3 p₁ T_r1 hr₁ hr₂ phVal g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 s1.data.mem (fun k => s1.data.regs (fA k))
private theorem FlatCliStage2Env.execSub_resume (E : S2Env)
    {callerBase cap0 cap1 T_r1 qG_max tR1_0 qP1_0 qG1_0 wP1_0 tR1 qP1 qG1 wP1 qP_u qG_u wP_u
      tR2 qP2 wP2 tReserve fuelR1 k1 : ℕ}
    {ph1Idx : Fin 3} {uR1PC exitPC : ℕ} {p₁ : RAMProgram R₁.r}
    (hPh : FlatCliR1Ph w slotWords r1InHi3 p R₁ hr₁ (E.r1HaltPC + 11) faultPC
      (relocCallDispPC2 (E.resAbortChkPC + 60) R₁.initP)
      (relocCallDispPC2 (E.advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (E.advQRetPC + 64) R₁.finishP) ph1Idx uR1PC exitPC p₁)
    {g1KindOK : Fin K₁ → Prop} {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ Q_P1_tot) {rem₁_0 rem₁ : Fin K₁ → ℕ} {g1q : G₁.Domain}
    {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r} {ptr1 len1 outR1 outLen1 : Fin R₁.r}
    (hTimeSplit : c_R1.time ≤ tR1_0 ∧ tR1 = tR1_0 - c_R1.time)
    (hCntSplit : qP_u + qP1 = qP1_0 ∧ qG_u + 1 + qG1 = qG1_0 ∧ wP_u + wP1 = wP1_0)
    (hInvPaused : InvPaused g1q rem₁ tR2 qP2 wP2 snap₂)
    (hPausedR1 : FlatCliPausedR1OKAt (Pt := Pt) (ℓ := ℓ) G₁ w T_r1 r1S
      p₁ ansG1 n_1 kindOf1 g1KindOK qG_max g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u
      rem₁_0 rem₁ post₁)
    {onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool}
    {st₀ : σ_ext} {c_in : FlatCfg r_A} (B : SubS1State E callerBase cap0 cap1 st₀ c_in)
    (hPBase : flatCliPausedR1Base w slotWords n_1 r1InHi3 p₁ T_r1 hr₁ hr₂ ph1Idx.val g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 c_in.data.mem (fun k => c_in.data.regs (fA k)))
    (hCostLe : c_in.time + (2 * tR1 + flatCliPrimStepCost1 callerBase R₁ * qP1 +
      flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1 + 12 * wP1) +
      (2 * tR2 + flatCliPrimStepCost2 callerBase R₂ * qP2 +
        flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 12 * wP2) +
      flatCliResumeOverhead n_1 nAns_1 R₁ + tReserve + parentReserve st₀ + 3 ≤ maxTime)
    (hExitR1 : E.R1Exit ph1Idx exitPC T_r1 qG_max tR1_0 qP1_0 qG1_0 wP1_0 tReserve Q_G2_tot p₁
      g1KindOK post₁ rem₁_0 onHalt ⟨E.pausedEntryPC, B.s1.data, B.s1.time + 2, B.s1.queries, B.s1.touched⟩) :
    CQB cap0 cap1 (execOut c_in)
      (foldS2 (flatCliStage2Res (G₁ := G₁) (T₂ := T₂) (Pt := Pt) (ℓ := ℓ) w R₂ ws₂ flip qFuel₂
        p₁ T_r1 g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 onHalt) st₀ Q_G2_tot) := by
  have hM1 := Nat.mul_le_mul_right qP1
    (show flatCliPrimStepCost1 0 R₁ ≤ flatCliPrimStepCost1 callerBase R₁ by unfold flatCliPrimStepCost1; omega)
  have hM2 := Nat.mul_le_mul_right qP2
    (show flatCliPrimStepCost2 0 R₂ ≤ flatCliPrimStepCost2 callerBase R₂ by unfold flatCliPrimStepCost2; omega)
  let c_s3 : FlatCfg r_A := ⟨E.pausedEntryPC, B.s1.data, B.s1.time + 2, B.s1.queries, B.s1.touched⟩
  have hTimeIn : c_s3.time + costR1 tR1 qP1 qG1 wP1 + costR2 tR2 qP2 Q_G2_tot wP2 +
      flatCliResumeOverhead n_1 nAns_1 R₁ + tReserve + parentReserve st₀ ≤ maxTime := by
    have hs1T := B.hs1T; dsimp only [c_s3]; clear * - hs1T hCostLe hM1 hM2; omega
  rw [B.hGoPaused hPBase.1]
  rcases B.hPausedBaseS1 hPBase with ⟨_, hPh1In, hR2In, hMem2In, hR1In, hMem1In, _, hSO1In, hSR1In,
    hSL1In, hSlot2In, hFitsS2, hFitsR1, ⟨hk1, hSite1⟩, _, hLen1Eq, hG1Len, _, _, _, _⟩
  obtain ⟨hKB, hDecInit, hPausedStep⟩ := hPausedR1
  obtain ⟨⟨c₀_res, hLoadRes, hHRes⟩, hCRes⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hInvPaused
  obtain ⟨_, _, _, hRegsC0Res, _⟩ := flatRamLoad_props hLoadRes
  obtain ⟨c_u, eFlip, hGU, hParU, hpcU, hPh0U, htU0, hMem2U, hMemOutU, hFrU⟩ :=
    fsp_resume_loadFlip (spec_out := spec_out) (maxTime := maxTime) (c_in := c_s3) G_geom rfl
      E.hProgFlip E.hpResPh hLoadRes { B.hGs1 with }
      (fsp_parentPres_refl (c₂ := c_s3) B.hParS1 E.R2E.hParentPres) E.R2E.hParentPres rfl hMem2In
      (by unfold flatCliResumeOverhead at hTimeIn; clear * - hTimeIn; omega)
  let contRes (respBits : List Bool) (sn2' : RAMSnapshot R₂.r) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool := match respBits with
    | [] => pure false
    | _ :: _ =>
        let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q respBits⟩ :
          Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
        let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
        if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
          if c_R1'.time ≤ T_r1 then r1Run2 p₁ T_r1 onHalt fuelR1 c_R1' qFuel₂ sn2' else pure false
        else pure false
  dsimp only [flatCliStage2Res]
  rw [eFlip, flatEvalRAMPhase_eq_runWithin hLoadRes, bind_assoc, simulateQ_bind, foldSub_bind]
  rw [foldSub_congr_halt (K₂ := fun (res : Option (List Bool × RAMCfg R₂.r)) (st' : σ_ext × ℕ) =>
      match res with
      | some (respBits, c₂') => foldS2 (contRes respBits ⟨c₂'.data, c₂'.touched⟩) st'.1 st'.2
      | none => K_halt false st'.1)
    (fun res sr => by
      rcases sr with ⟨s, r⟩
      rcases res with _ | ⟨respBits, c₂'⟩
      · simp only [pure_bind, simulateQ_pure, foldSub_pure]
      · dsimp only; rw [pure_bind]; rfl)]
  let tRes2 := costR1 tR1 qP1 qG1 wP1 + (21 * (n_1 + nAns_1) + 2 * flatCliDispR1 R₁ + 100) + tReserve
  have hU (rg) (h1 : rg ≠ fcR2SavePh := by fsp_fne) (h2 : rg ≠ regTmp1 := by fsp_fne)
      (h3 : rg ≠ regTmp2 := by fsp_fne) := hFrU rg h1 h2 h3
  refine flatR2Phase2_exec_gen E.R2E 0 (by simp) (by decide)
    (E.pausedEntryPC + 6) E.resAbortChkPC R₂.resumeP rfl S.hR2ResSitesFit (flatModelDispR_ge_res R₂)
    E.hProgR2Res (tReserve := tRes2) _ (fun st' => K_halt false st'.1)
    (fun _ _ _ _ _ _ => r2Post3) (S.hInvW.2.2.1 _ _ _ _ _ _ hInvPaused)
    snap₂ [flip] c₀_res hLoadRes hFitsS2 hHRes (hCRes c₀_res hLoadRes) st₀ Q_G2_tot cap0 cap1 c_u
    hGU hParU hpcU ((hU _).trans B.hC0S1) ((hU _).trans B.hC1S1) ((hU _).trans B.hBk2S1) hPh0U
    ((hU _).trans B.hs1SC) S.hFitQGSess
    (fun i => ((hU _).trans (hR2In i)).trans (congrFun hRegsC0Res.symm i))
    hMem2U (by unfold flatCliResumeOverhead at hTimeIn; dsimp only [tRes2]; rw [htU0]
               clear * - hTimeIn; omega) ?_
  intro respBits c₂' tU2 qP2' _ wP2' st' sr' cap0' cap1' c_ex hResOut hFitsC2' htU2 hqP2' hwP2'
    hSCLe hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPGeEx hAPEndEx hUnpEx hR2Ex hMem2Ex
    hFrEx hMemOutEx hTimeEx
  cases respBits with
  | nil =>
      simp only [contRes, simulateQ_pure, foldSub_pure]
      exact E.execCatchCAbort E.hpResAb hGEx hParEx hpcEx hC0Ex hC1Ex hALEx
        (by clear * - hTimeEx; omega)
  | cons b0 tl =>
      rcases hResOut.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hIPost⟩
      · cases hNil
      · have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
          shortAnsAt_of_pair_encode_append hRespLen hPairEnc
        have hRespLe1 : tl.length + 1 ≤ nAns_1 := le_trans hRespLen (S.hAnsG1Le g1q hG1Len)
        obtain ⟨hF1, hF2, hT1', hOutIco1, hHR1Next, hCR1Next⟩ :=
          hPausedStep (ws₂.game.decR g1q (b0 :: tl)) hShort1
        have hT1_cfg : (relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1
            (BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
              Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q'))).time ≤ T_r1 := hT1'
        dsimp only [contRes]; simp only [hF1, hF2, and_self, hT1_cfg, ↓reduceIte]
        let c1 : FlatCfg r_A := ⟨E.resAbortChkPC + 1, c_ex.data, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
        have eSkip : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c1 := by
          simpa [c1, hpcEx] using exec_branch_eq_false (spec := spec_out)
            (maxTime := maxTime) c_ex (hpcEx ▸ E.hpResAb) (by rw [hALEx, hGEx.hZero]; simp)
            (by clear * - hTimeEx; omega)
        have hFrExFA : ∀ j : Fin (flatRShift + r_A), R2WorkFree j →
            c_ex.data.regs (fA j) = c_s3.data.regs (fA j) := fun j hj => by
          have hW := flatFA_ne_r2Work (hr₂ := hr₂) j hj
          rw [hFrEx j hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1
                hW.2.2.2.2.2.2.2,
              hFrU (fA j) hW.2.2.2.2.2.2.1 (sysReg_ne_fA 16 (by decide) j).symm
                (sysReg_ne_fA 17 (by decide) j).symm]
        have hPairFull : BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
            Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q') =
            (true :: BitCodec.encode g1q) ++ (b0 :: tl) := by rw [r1_sigma_inr_eq, hPairEnc]; rfl
        have hQLen1Slot : wordsFor w (true :: BitCodec.encode g1q).length ≤ slotWords :=
          le_trans (wordsFor_mono w (by simp; omega : (true :: BitCodec.encode g1q).length ≤ n_1 + nAns_1 + 2)) S.hSlotG1
        have hBGe2 : 2 ≤ bankSz w :=
          le_trans (by decide : 2 ≤ 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega))
        have hSlot2_c1 : unpackWords w c1.data.mem (flatSlot w slotWords 2)
            (true :: BitCodec.encode g1q).length = true :: BitCodec.encode g1q := by
          have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
          have := flatSlot_ge_three_bank w slotWords 2
          refine (unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj =>
            (hMemOutEx _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).trans
              (hMemOutU _ (Or.inr (by unfold flatSlot; omega)))).trans
            (by rw [List.length_cons, ← hLen1Eq]; exact hSlot2In)
        have hR1End := flatCliR1End_le_four G_geom r1InHi3
        have hDR2 := flatCliR1_disj_r2 (w := w) (slotWords := slotWords) r1InHi3
        have hDSlots := flatCliR1_disj_slots (w := w) (slotWords := slotWords) r1InHi3
        have hAdvR1 := flatCliAdvLim_le_r1Base w slotWords r1InHi3
        have hAdv2 := flatCliAdvLim_le_two w r1InHi3
        have hExC (k' : Fin (flatRShift + r_A)) (hk : R2WorkFree k' := by exact Or.inr (by dsimp only; omega)) :=
          hFrExFA k' hk
        obtain ⟨c_gr, c_r1, eGRD, hFitsR1', hGR1, hpcR1, hR1Next, hR2Next, hmemR1, hMemOut1_gr,
            hFrGR, hFrR1, _, htR1⟩ :=
          flatR1GameRet_disp_exec_at E.EC hPh hFitsR1 hk1 hSite1 c1
            hPairFull (by rw [hPairFull]; simp) hF1 { hGEx with } rfl
            ((hExC _).trans hPh1In) ((hExC _).trans hSO1In)
            ((hExC _).trans hSR1In) (((hExC _).trans hSL1In).trans hLen1Eq)
            hALEx hSlot2_c1 hUnpEx
            ⟨fun i => (hExC _ (Or.inl (by dsimp only; have := i.isLt; omega))).trans (hR1In i),
             fun u hu => (r1Mem_eq_of_out G_geom hu hMemOutEx).trans
               ((hMemOutU _ (hDR2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))).trans
                 (hMem1In u hu))⟩
            ⟨hR2Ex, hMem2Ex⟩ hOutIco1 hQLen1Slot
            (by change 2 * bankSz w ≤ c_ex.data.regs regAPtr; omega)
            (by change c_ex.data.regs regAPtr + wordsFor w (b0 :: tl).length ≤
                  3 * bankSz w + 5 * slotWords; omega)
            (by dsimp only [c1, tRes2] at hTimeEx ⊢; simp only [List.length_cons]
                have hDL := hPh.hR1DispLe; clear * - hTimeEx hDL hG1Len hRespLe1; omega)
        rw [eSkip, eGRD]
        have hR1F (rg) (h1 : rg ≠ regTmp1 := by fsp_fne) (h2 : rg ≠ embFlatR1 hr₁ outLen1 := by fsp_fne)
            (h3 : rg ∉ (GameRetRegs : List _) := by fsp_fne) := (hFrR1 rg h1 h2).trans (hFrGR rg h3)
        exact flatCliR1Phase2_exec E hPh g1KindOK (tR1_0 := tR1_0) (qP1_0 := qP1_0)
          (qG1_0 := qG1_0) (wP1_0 := wP1_0) (tReserve := tReserve) (srMax := Q_G2_tot) hPostB hqP1Le
          rem₁_0 hKB onHalt fuelR1 qP_u
          (qG_u + 1) wP_u qFuel₂ (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') rem₁ _
          ⟨c₂'.data, c₂'.touched⟩ st' sr' cap0' cap1' c_s3 c_r1 hFitsR1' hHR1Next hCR1Next hDecInit
          hIPost hFitsC2' S.hFitFuel2 hSCLe
          (by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega) hGR1
          (fsp_parentPres_gameRet hParEx E.R2E.hParentPres hFrGR hFrR1
            (fun a h4 => hMemOut1_gr a (Or.inr (by omega))) hmemR1) hpcR1
          ((hR1F _).trans hC0Ex) ((hR1F _).trans hC1Ex)
          ((hR1F _).trans ((hExC _).trans B.hBk1S1)) ((hR1F _).trans hBk2Ex)
          ((hR1F _).trans ((hExC _).trans hPh1In)) ((hR1F _).trans ((hExC _).trans B.hF2S1))
          ((hR1F _).trans hSCEx) hR1Next hR2Next
          (s2Frame_after_gameRet
            (fun j => hFrExFA _ (Or.inr (by dsimp [flatRShift]; omega)))
            (fun ci hci hM => hFrExFA _ (Or.inr (by
              simp at hM; rcases hM with rfl | rfl | rfl | rfl <;> (dsimp only; decide))))
            (fun u hu => (hMemOutEx u (Or.inl (by omega))).trans (hMemOutU u (Or.inl (by omega))))
            (fun j hj => by
              have := flatSlot_ge_three_bank w slotWords 0
              have : flatSlot w slotWords 0 + slotWords = flatSlot w slotWords 1 := by unfold flatSlot; omega
              exact (hMemOutEx _ (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans (hMemOutU _ (Or.inr (by omega))))
            hmemR1 hMemOut1_gr hFrGR hFrR1)
          (by dsimp only [relocQNextCfg, c1, tRes2] at htR1 hTimeEx ⊢
              simp only [List.length_cons] at htR1
              rw [show qP1_0 - qP_u = qP1 by omega, show qG1_0 - (qG_u + 1) = qG1 by omega,
                show wP1_0 - wP_u = wP1 by omega]
              have hDL := hPh.hR1DispLe; clear * - hTimeSplit hTimeEx htR1 hDL hG1Len hRespLe1; omega) hExitR1

/-! ## §6. Stage-2 Code Slicer & Compact `SubS1State` Branch Helpers -/

private theorem flatCliSubCode_progs {midPrimPC : ℕ}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hHi3Zero : r1InHi3 = true → Q_P1_tot = 0) (S : SpecP)
    (hMidEq : midPrimPC - (if HE.isCoin then 325 else 81) = dPC + queryDispatchLen mode)
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (flatCliSubRetTargets p_A R₁ R₂ basePC ++ extraRets) faultPC p)
    (hCallerFit : Fits w (1 + extraRets.length))
    (hProg : ProgAt p basePC (flatCliSubCodeAt HE.isCoin r1InHi3 w slotWords Q_G2_tot flip
      p_A R₁ hr₁ R₂ hr₂ basePC qUpPC hDonePC midPrimPC faultPC))
    (hPP : ParentPres0 w slotWords parentInv)
    (hStepGame : FlatStepGame0 ansSess ansOut clsP n_sess qPredSess r_A w slotWords maxTime basePC
      qUpPC (flatCliSubQRetOff p_A R₁ R₂) (Q_P1_tot + Q_P2_tot) p Rel_final parentReserve parentInv
      stepGame)
    (hExitH : FlatExitH0 ansOut clsP r_A w maxTime hDonePC (Q_P1_tot + Q_P2_tot) p Rel_final
      parentReserve parentInv K_halt) :
    Nonempty (FlatCliStage2Env (Q_P_sub := Q_P1_tot + Q_P2_tot) (extraRets := extraRets)
      (p := p) (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (basePC := basePC)
      (qUpPC := qUpPC) (hDonePC := hDonePC) (maxTime := maxTime)
      HE S Rel_final parentReserve parentInv stepGame K_halt) := by
  revert hProg; unfold flatCliSubCodeAt
  extract_lets afterDPC pausedEntryPC resAbortChkPC loadAdvPC advQBridgePC advQRetPC r1HaltPC
    postAbortChkPC
  intro hProg
  have hAfterEq : afterDPC = dPC + queryDispatchLen mode := hMidEq
  rw [hAfterEq] at hProg
  have hQRetEq : postAbortChkPC + 67 = basePC + flatCliSubQRetOff p_A R₁ R₂ := by
    dsimp only [postAbortChkPC, r1HaltPC, resAbortChkPC, pausedEntryPC]
    unfold flatCliSubQRetOff flatCliR1AdvLen; omega
  have hRetTgtEq : flatCliSubRetTargets p_A R₁ R₂ basePC = [postAbortChkPC + 120 + 3 + 1 + 34] := by
    unfold flatCliSubRetTargets; rw [← hQRetEq]
  rw [hRetTgtEq] at H
  obtain ⟨hPEntry, h01⟩ := progAt_fl_cons (basePC + 4) hProg rfl
  obtain ⟨hPLoadB, h02⟩ := progAt_fl_cons (basePC + 11) h01 (by rw [Nat.add_assoc, flatLoadBoolPairCode_length])
  obtain ⟨hPFinPh, h03⟩ := progAt_fl_cons (basePC + 12) h02 (by rw [Nat.add_assoc]; rfl)
  obtain ⟨hProgR2Fin, h04⟩ := progAt_fl_cons pausedEntryPC h03 (by rw [relocCallUnit2A_length])
  obtain ⟨hProgFlip, h05⟩ := progAt_fl_cons (pausedEntryPC + 5) h04 (by rw [flatLoadFlipCode_length])
  obtain ⟨hPResPh, h06⟩ := progAt_fl_cons (pausedEntryPC + 6) h05 (by rw [Nat.add_assoc]; rfl)
  obtain ⟨hProgR2Res, h07⟩ := progAt_fl_cons resAbortChkPC h06 (by rw [relocCallUnit2A_length])
  obtain ⟨hPResAb0, h08⟩ := progAt_fl_cons (resAbortChkPC + 1) h07 rfl
  obtain ⟨hProgGameRet, h09⟩ := progAt_fl_cons (resAbortChkPC + 60) h08 (by rw [Nat.add_assoc, flatR1GameRetCode_length])
  obtain ⟨hPR1Adv, h17⟩ := progAt_fl_cons r1HaltPC h09 (by rw [flatCliR1AdvBlock_length])
  obtain ⟨hProgR1Ext, h18⟩ := progAt_fl_cons (r1HaltPC + 5) h17 (by rw [extractBoolBitCode_length])
  obtain ⟨hP18, h19⟩ := progAt_fl_cons (r1HaltPC + 11) h18 (by rw [Nat.add_assoc]; rfl)
  obtain ⟨hProgR1Router, h20⟩ := progAt_fl_cons (r1HaltPC + 98) h19 (by rw [Nat.add_assoc, flatR1GameQCode_length])
  obtain ⟨hProgR2Post, h21⟩ := progAt_fl_cons postAbortChkPC h20 (by rw [relocCallUnit2A_length])
  obtain ⟨hP21, h22⟩ := progAt_fl_cons (postAbortChkPC + 7) h21 rfl
  obtain ⟨hProgSessBridge, h23⟩ := progAt_fl_cons (postAbortChkPC + 67) h22 (by rw [Nat.add_assoc, flatR2SessBridgeCode_length])
  obtain ⟨hPQRetBody, h24⟩ := progAt_fl_cons (postAbortChkPC + 118) h23 (by rw [Nat.add_assoc, flatR2SessRetCode_length])
  obtain ⟨hPQRetTail, h25⟩ := progAt_fl_cons (postAbortChkPC + 120) h24 (by rw [Nat.add_assoc]; rfl)
  obtain ⟨hPHybBlk, _⟩ := progAt_fl_cons (postAbortChkPC + 207) h25 (by rw [Nat.add_assoc, flatCliHybDispatchBlock_length])
  clear hProg h01 h02 h03 h04 h05 h06 h07 h08 h09 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨hP18_0, hPAbort⟩ := ProgAt.split_append
    (s₁ := [.jump (basePC + 4), .const fcBit2 0, .jump (basePC + 4)])
    (s₂ := [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC]) hP18
  obtain ⟨hP21_0, hPSessRouter⟩ := ProgAt.split_append
    (s₁ := [.branch (.eq regALen regZero) (r1HaltPC + 8), .jump (resAbortChkPC + 1)])
    (s₂ := [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
      .branch (.eq regTmp1 regZero) (postAbortChkPC + 7),
      .branch (.eq fcSessCap regZero) (r1HaltPC + 8), .bin .sub fcSessCap fcSessCap regOne]) hP21
  dsimp only [List.length_cons, List.length_nil] at hPAbort hPSessRouter
  rw [show r1HaltPC + 5 + 3 = r1HaltPC + 8 by omega] at hPAbort
  refine ⟨⟨pausedEntryPC, resAbortChkPC, loadAdvPC, advQBridgePC, advQRetPC, r1HaltPC, postAbortChkPC,
    ⟨G_geom, S.hSlot768, hHi3Zero, hMode, S.hLawMPrim, S.hLawG1, S.hShortNEMPrim, S.hShortNEG1,
     fun pq h => S.hMPrimFit pq (Or.inr h), S.hAnsG1Le, S.hSlotG1, S.hBankG1, S.hFitG1,
     by decide, rfl, Nat.two_pow_pos w, H, hProgR1Router, hProgGameRet, hPHybBlk⟩,
    ⟨hMode, S.hLawMPrim, S.hLawSess, S.hShortNEMPrim, S.hShortNESess, S.hSlotSess, S.hFitSess,
     S.hAnsSessLe, fun pq h => S.hMPrimFit pq (Or.inl h),
     FlatR2PrimLayout.ofCli (postAbortChkPC + 120 + 2) (postAbortChkPC + 120 + 3)
       (postAbortChkPC + 120 + 72) (postAbortChkPC + 120 + 73) (postAbortChkPC + 120 + 80)
       (by omega) (by omega) (by omega)
       (flatCliHybDispatchBlock_progs hPHybBlk).2.1,
     by omega, hCallerFit, H, hPAbort, hPSessRouter, hProgSessBridge,
     progAt_append_eq hPQRetBody hPQRetTail (by rw [Nat.add_assoc, flatR2SessRetCode_length]),
     by unfold flatCliPrimStepCost2; omega,
     by unfold flatCliSessStepCost; omega, hPP, hQRetEq ▸ hStepGame, hExitH⟩,
    flatCliR1AdvBlock_progs hPR1Adv,
    hPEntry, progAt_append_eq hPLoadB hPFinPh (by rw [Nat.add_assoc, flatLoadBoolPairCode_length]),
    hProgR2Fin, hProgFlip, by simpa using hPResPh 0 (by simp),
    hProgR2Res, by simpa using hPResAb0 0 (by simp),
    hProgR1Ext, by simpa using hP18_0 0 (by simp),
    by simpa [Nat.add_assoc] using hP18_0 1 (by simp), by simpa [Nat.add_assoc] using hP18_0 2 (by simp),
    hProgR2Post, by simpa using hP21_0 0 (by simp), by simpa using hP21_0 1 (by simp)⟩⟩

section SubBranches
variable {callerBase cap0 cap1 : ℕ} {ctx : PrefixCtx} {st₀ : σ_ext} {c_in : FlatCfg r_A}
private theorem FlatCliStage2Env.execSub_pausedInit (E : S2Env)
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r} {fuelR1 k1 : ℕ}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} (B : SubS1State E callerBase cap0 cap1 st₀ c_in)
    (hMidInit : S.baseInitP0
      (ctx, .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1)
      c_in.data.mem (fun k => c_in.data.regs (fA k)))
    (hTimeIn : c_in.time + S.minCost callerBase
        (ctx, .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1) +
        parentReserve st₀ ≤ maxTime) :
    CQB cap0 cap1 (execOut c_in)
      (foldS2 (s2Raw2 (ctx, .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1)) st₀ Q_G2_tot) := by
  obtain ⟨_, _, _, hFAInit, hAdv0Init, hMem0Init, hPBase, hExInit⟩ := hMidInit
  obtain ⟨⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2⟩, hValid, hCostLe⟩ :=
    flatCliOptCost_spec (m := S.minCost callerBase
      (ctx, .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1)) rfl
      (let ⟨r1, t1, qp1, qg1, wp1, t2, qp2, wp2, h⟩ := hExInit
       ⟨⟨r1, t1, qp1, qg1, wp1, t2, qp2, wp2⟩, h⟩)
  obtain ⟨hCR1T, _, _, _, _, htR1Eq, hInvP, qP_u, qG_u, wP_u, hqPSp, hqGSp, hwPSp, hPausedR1⟩ := hValid
  unfold flatCliStage2RawAt; dsimp only; simp only [hExInit, ↓reduceIte]
  refine E.execSub_resume (E.R1Adv.ph0 S.hR1InitSitesFit) (g1KindOK := g1KindInit)
    (tR1_0 := T_R1_tot) (qP1_0 := Q_P1_tot) (qG1_0 := Q_G1_tot) (wP1_0 := W_P1_tot)
    (tReserve := T_A + flatCliAdvQCost n_A nAns_A p_A * Q_A + 82)
    (fun _ _ _ _ _ _ => r1Post5) le_rfl
    ⟨hCR1T, htR1Eq⟩ ⟨hqPSp, hqGSp, hwPSp⟩ hInvP hPausedR1 B hPBase
    (by simp only at hCostLe ⊢; unfold flatCliRemTime at hCostLe; clear * - hTimeIn hCostLe; omega) ?_
  intro X; obtain ⟨hParEx, hSCEx, hFrS2, hTimeEx⟩ := E.r1Halt_props X
  obtain ⟨c_A0, hLoadA0, hHA0⟩ := S.hAdvHalts; rw [hLoadA0]
  obtain ⟨hC0pc, hC0t, hC0q, hC0regs, hC0mem⟩ := ramLoad_empty_ok hLoadA0
  obtain ⟨c_adv, eLA, hGAdv, hpcAdv, hmemAdv, _, htAdv, hFrAdv⟩ :=
    flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) E.R1Adv.hLoadAdv
      (Nat.two_pow_pos w) (by unfold bankSz; have := Nat.two_pow_pos (w - 4); omega)
      X.c_ex X.hGEx X.hpcEx (by clear * - hTimeEx; omega)
  rw [eLA]
  have hAdv (rg) (h : rg ≠ regTmp1 := by fsp_fne) := hFrAdv rg h
  have hR1R2 := flatCli_loadEmpty0_r1_r2 X.hR1Ex X.hR2Ex hmemAdv hFrAdv
  exact flatCliAdvLoop2_exec E T_A qFuelA counts0
    (T_R1_tot - (X.tU + 1 + wordsFor w X.outBits.length))
    (Q_P1_tot - X.qP) (Q_G1_tot - X.qG) (W_P1_tot - X.wP) X.st.rem₁ X.st.qF2 X.st.tR2 X.st.qP2
    X.st.wP2 X.st.st X.st.sr X.cap0' X.cap1' c_A0 ⟨X.c₀'.data, X.c₀'.touched⟩ X.st.snap₂ c_adv
    (ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoadA0)
    X.hFitsC0' X.hEx.hFS2 hHA0 (S.hAdvCanon c_A0 hLoadA0) (S.hAdvKind c_A0 hLoadA0)
    (X.hPost.2.2.2.2.2 X.st.rem₁ X.hEx.hDec) X.hEx.hIP S.hFitFuelA X.hEx.hFF2
    (by have hFQ := S.hFitQGSess; have := X.hEx.hSCLe; unfold Fits at hFQ ⊢; omega) hGAdv
    (fsp_parentPres_tmp1 hParEx E.R2E.hParentPres hFrAdv
      fun a h4 => by
        rw [hmemAdv, Function.update_of_ne
          (by unfold bankSz at h4; have := Nat.two_pow_pos (w - 4); omega)])
    (by rw [hpcAdv, hC0pc, Nat.add_zero])
    ((hAdv _).trans X.hC0Ex) ((hAdv _).trans X.hC1Ex) ((hAdv _).trans X.hB1Ex)
    ((hAdv _).trans X.hB2Ex)
    ((hAdv _).trans ((hFrS2.hCtrl 7 (by decide) (by simp)).trans ((B.hFrS1 _ (by fsp_fne)).trans hFAInit)))
    ((hAdv _).trans X.hFlEx) ((hAdv _).trans hSCEx)
    (fun j => by rw [hAdv _, hFrS2.hAdv j, hC0regs j]
                 exact (B.hFrS1 _ (by fsp_fne)).trans (hAdv0Init j))
    (fun u hu => by
      rw [hmemAdv, hC0mem u]; by_cases h0 : u = 0
      · subst h0; simp
      · rw [Function.update_of_ne h0, hFrS2.hM0 u hu, B.hMemS1]; exact hMem0Init u hu)
    hR1R2.1 hR1R2.2
    (by rw [htAdv, hC0t, hC0q, Nat.sub_zero, Nat.sub_zero]
        unfold flatCliRemTime; clear * - hTimeEx; omega)
private theorem FlatCliStage2Env.execSub_pausedHandle (E : S2Env)
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r} {fuelR1 k1 : ℕ}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} {g0q : G₀.Domain} {c_A : RAMCfg r_A}
    {fuelA qFuelA_rem k0 : ℕ} {ptr0 len0 outR0 outLen0 : Fin r_A}
    (B : SubS1State E callerBase cap0 cap1 st₀ c_in)
    (hMidInit : S.baseInitP0
      (ctx, .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A fuelA qFuelA_rem
        ptr0 len0 outR0 outLen0 k0)
      c_in.data.mem (fun k => c_in.data.regs (fA k)))
    (hTimeIn : c_in.time + S.minCost callerBase
        (ctx, .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A fuelA qFuelA_rem
          ptr0 len0 outR0 outLen0 k0) + parentReserve st₀ ≤ maxTime) :
    CQB cap0 cap1 (execOut c_in)
      (foldS2 (s2Raw2 (ctx, .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A
        fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0)) st₀ Q_G2_tot) := by
  obtain ⟨_, _, _, hFAInit, hFitFA, hPBase, hAdvInit, hMem0Init, hSO0Init, hSR0Init, hSL0Init,
    hSlot0Init, hFitsA, ⟨hk0, hSite0⟩, _, hLen0Eq, hLen0Le, _, hQA1, _, _, hExHandle⟩ := hMidInit
  obtain ⟨⟨rem₀, ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2⟩⟩, hValid, hCostLe⟩ :=
    flatCliOptCost_spec (m := S.minCost callerBase
      (ctx, .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A fuelA qFuelA_rem
        ptr0 len0 outR0 outLen0 k0)) rfl
      (let ⟨r0, r1, t1, qp1, qg1, wp1, t2, qp2, wp2, h⟩ := hExHandle
       ⟨(r0, ⟨r1, t1, qp1, qg1, wp1, t2, qp2, wp2⟩), h⟩)
  obtain ⟨_, _, hInvP, hAdvOK, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
    hCR1T, htR1Eq, hqPSp, hqP10Le, hqGSp, hwPSp, hPausedR1⟩ := hValid
  unfold flatCliStage2RawAt; dsimp only; simp only [hExHandle, ↓reduceIte]
  refine E.execSub_resume (E.R1Adv.ph1 S.hR1HandleSitesFit) (g1KindOK := g1KindStep g0q)
    (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0) (wP1_0 := wP1_0)
    (tReserve := (T_A - c_A.time) + flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) + 80)
    (fun _ _ _ _ _ _ => r1Post5) hqP10Le
    ⟨hCR1T, htR1Eq⟩ ⟨hqPSp, hqGSp, hwPSp⟩ hInvP hPausedR1 B hPBase
    (by simp only at hCostLe ⊢; unfold flatCliRemTime at hCostLe; clear * - hTimeIn hCostLe; omega) ?_
  intro X; obtain ⟨hParEx, hSCEx, hFrS2, hTimeEx⟩ := E.r1Halt_props X
  obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := X.hPost
  have hOutLenMax : X.outBits.length ≤ nAns_A := le_trans hOutLen (S.hAnsALe g0q)
  have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q X.outBits) :=
    shortAnsAt_of_pair_encode_append hOutLen hPairEnc
  obtain ⟨hFitBits, hFitOut, hTA', hOutIco, hHNext, hCNext, hKNext⟩ :=
    hAdvOK (ws₁.game.decR g0q X.outBits) hShort0
  dsimp only [cli2QNextCfg, AdvQueryNextCfg, relocQNextCfg] at hTA' ⊢
  simp only [hFitBits, hFitOut, and_self, hTA', ↓reduceIte]
  have hAdvQMul := mul_sub_succ_split (flatCliAdvQCost n_A nAns_A p_A) Q_A c_A.queries hQA1
  have hAdvCostEq : flatCliAdvQCost n_A nAns_A p_A =
      100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
  have hCtrlInit : ∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
      X.c_ex.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci) := fun ci hci hM =>
    (hFrS2.hCtrl ci hci hM).trans
      (B.hFrS1 _ (flatCtrl_ne_flatCtrl hci (by decide) (c4_ne hM).2.2.2.2.2.2.2.2.2.2.2))
  have hQLen0Slot : wordsFor w (c_A.data.regs len0) ≤ slotWords :=
    le_trans (wordsFor_mono w (by omega : c_A.data.regs len0 ≤ n_A + nAns_A + 1)) S.hSlotQA
  have hAdvR1 := flatCliAdvLim_le_r1Base w slotWords r1InHi3
  have hAdv2 := flatCliAdvLim_le_two w r1InHi3
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, _, htN⟩ :=
    flatAdvQRet_disp_exec (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (advEnd := advL)
      G_geom (by clear * - hAdv2; omega) S.hASitesFit E.R1Adv.hQR
      (progAt_advDisp_of_compileAdvUnit E.R1Adv.hAdv)
      hFitsA hk0 hSite0 hPairEnc hFitBits hOutIco (S.hGameQ0Pos g0q) X.hGEx X.hpcEx
      ((hCtrlInit 10 (by decide) (by simp)).trans hSO0Init)
      ((hCtrlInit 11 (by decide) (by simp)).trans hSR0Init)
      (((hCtrlInit 12 (by decide) (by simp)).trans hSL0Init).trans hLen0Eq)
      X.hALEx (hLen0Eq ▸ hQLen0Slot) (hAdvR1.trans X.hAPGe)
      (by have := X.hAPEnd; clear * - this hR1End; omega)
      (flatCli_slot0_congr hLen0Le S.hSlotQA
        (fun j hj => (hFrS2.hS0 j hj).trans (by rw [B.hMemS1])) (hLen0Eq ▸ hSlot0Init))
      X.hUnpEx
      (fun j => (hFrS2.hAdv j).trans ((B.hFrS1 _ (by fsp_fne)).trans
        (by simpa [fAAdv, RelocTight.fAShift] using hAdvInit j)))
      (fun u hu => (hFrS2.hM0 u hu).trans (by rw [B.hMemS1]; exact hMem0Init u hu))
      (by have hEncLen := congrArg List.length hPairEnc; simp only [List.length_append] at hEncLen
          clear * - hTimeEx hAdvQMul hAdvCostEq hLen0Le hOutLenMax hEncLen; omega)
  rw [eRet]
  have hN (rg) (h : rg ∉ AdvRetRegs outLen0 := by fsp_fne) := hFrN rg h
  exact flatCliAdvLoop2_exec E fuelA qFuelA_rem rem₀
    (tR1_0 - (X.tU + 1 + wordsFor w X.outBits.length))
    (qP1_0 - X.qP) (qG1_0 - X.qG) (wP1_0 - X.wP) X.st.rem₁ X.st.qF2 X.st.tR2 X.st.qP2 X.st.wP2
    X.st.st X.st.sr X.cap0' X.cap1' _ ⟨X.c₀'.data, X.c₀'.touched⟩ X.st.snap₂ c_next hFitsA'
    X.hFitsC0' X.hEx.hFS2 hHNext hCNext hKNext (hIR1Next X.st.rem₁ X.hEx.hDec) X.hEx.hIP hFitFA
    X.hEx.hFF2 (by have hFQ := S.hFitQGSess; have := X.hEx.hSCLe; unfold Fits at hFQ ⊢; omega) hGN
    (fsp_parentPres_advRet hParEx E.R2E.hParentPres hFrN (fun a h4 => hMemNOut0 a (by omega))) hpcN
    ((hN _).trans X.hC0Ex) ((hN _).trans X.hC1Ex) ((hN _).trans X.hB1Ex) ((hN _).trans X.hB2Ex)
    ((hN _).trans ((hCtrlInit 7 (by decide) (by simp)).trans hFAInit))
    ((hN _).trans X.hFlEx) ((hN _).trans hSCEx)
    hAdvN hMem0N (fsp_advRet_r1At hAdvR1 X.hR1Ex hFrN hMemNOut0)
    (fsp_advRet_r2 hAdv2 X.hR2Ex hFrN hMemNOut0)
    (by unfold flatCliRemTime; dsimp only [relocQNextCfg] at hTA' ⊢
        clear * - htN hTimeEx hAdvQMul hAdvCostEq hLen0Le hOutLenMax hTA' hQA1; omega)
private theorem FlatCliStage2Env.execSub_dispatch (E : S2Env)
    (B : SubS1State E callerBase cap0 cap1 st₀ c_in)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    (hMidInit : S.baseInitP0 o c_in.data.mem (fun k => c_in.data.regs (fA k)))
    (hTimeIn : c_in.time + S.minCost callerBase o + parentReserve st₀ ≤ maxTime) :
    CQB cap0 cap1 (execOut c_in) (foldS2 (s2Raw2 o) st₀ Q_G2_tot) := by
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | aborted =>
      have hs1T := B.hs1T
      have hMin20 : 20 ≤ S.minCost callerBase (ctx, .aborted) := by
        unfold FlatCliSpecAt.minCost; dsimp only; omega
      have hFPS1 : B.s1.data.regs fcPaused = 2 := (B.hFrS1 _ (by fsp_fne)).trans hMidInit.2.2.2
      let s2 : FlatCfg r_A := ⟨basePC + 2, B.s1.data, B.s1.time + 1, B.s1.queries, B.s1.touched⟩
      let s3 : FlatCfg r_A := ⟨basePC + 3, s2.data, s2.time + 1, s2.queries, s2.touched⟩
      let s4 : FlatCfg r_A := ⟨E.r1HaltPC + 8, s3.data, s3.time + 1, s3.queries, s3.touched⟩
      have e1 : ramExec (spec := spec_out) w p maxTime B.s1 = ramExec w p maxTime s2 := by
        simpa [s2, B.hs1PC] using exec_branch_eq_false B.s1 (B.hs1PC ▸ E.hPEntry 1 (by simp))
          (by rw [hFPS1, B.hGs1.hZero]; decide) (by clear * - hs1T hTimeIn hMin20; omega)
      have e2 : ramExec (spec := spec_out) w p maxTime s2 = ramExec w p maxTime s3 :=
        exec_branch_eq_false s2 (E.hPEntry 2 (by simp))
          (by change B.s1.data.regs fcPaused ≠ B.s1.data.regs regOne
              rw [hFPS1, B.hGs1.hOne]; decide)
          (by dsimp [s2]; clear * - hs1T hTimeIn hMin20; omega)
      have e3 : ramExec (spec := spec_out) w p maxTime s3 = ramExec w p maxTime s4 :=
        exec_jump s3 (E.hPEntry 3 (by simp))
          (by dsimp [s3, s2]; clear * - hs1T hTimeIn hMin20; omega)
      rw [B.eSetCap, e1, e2, e3]; simp only [flatCliStage2RawAt, simulateQ_pure, foldSub_pure]
      exact E.R2E.execAbort { B.hGs1 with } (fsp_parentPres_refl B.hParS1 E.R2E.hParentPres) rfl
        B.hC0S1 B.hC1S1 (by dsimp [s4, s3, s2]; clear * - hs1T hTimeIn hMin20; omega)
  | done b₂ snap₂ =>
      obtain ⟨_, _, _, hFP0, hBit2, hR2Snap, hMem2Snap, hFitsSnap, hExDone⟩ := hMidInit
      obtain ⟨⟨tR2, qP2, wP2⟩, ⟨_, hInvDone⟩, hCostLe⟩ :=
        flatCliOptCost_spec (m := S.minCost callerBase (ctx, .done b₂ snap₂)) rfl
          (let ⟨t, q, wp, h⟩ := hExDone; ⟨(t, q, wp), h⟩)
      have hCostLe' : flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
          0 0 0 0 tR2 qP2 Q_G2_tot wP2 0 0 + 100 ≤ S.minCost callerBase (ctx, .done b₂ snap₂) := by
        simpa only using hCostLe
      unfold flatCliRemTime at hCostLe'
      let s2 : FlatCfg r_A := ⟨basePC + 4, B.s1.data, B.s1.time + 1, B.s1.queries, B.s1.touched⟩
      have hMulP2 := Nat.mul_le_mul_right qP2
        (show flatCliPrimStepCost2 0 R₂ ≤ flatCliPrimStepCost2 callerBase R₂ by
          unfold flatCliPrimStepCost2; omega)
      have hs1T := B.hs1T
      have e1 : ramExec (spec := spec_out) w p maxTime B.s1 = ramExec w p maxTime s2 := by
        simpa [s2, B.hs1PC] using exec_branch_eq_true B.s1 (B.hs1PC ▸ E.hPEntry 1 (by simp))
          (by rw [B.hGs1.hZero]; exact (B.hFrS1 _ (by fsp_fne)).trans hFP0)
          (by clear * - hs1T hTimeIn hCostLe' hMulP2; omega)
      rw [B.eSetCap, e1]; unfold flatCliStage2RawAt; dsimp only; simp only [hExDone, ↓reduceIte]
      exact E.execR2Finish tR2 qP2 wP2 snap₂ b₂ st₀ Q_G2_tot cap0 cap1 s2
        (S.hR2DoneToFin _ _ _ _ hInvDone) hFitsSnap { B.hGs1 with }
        (fsp_parentPres_refl B.hParS1 E.R2E.hParentPres) rfl B.hC0S1 B.hC1S1 B.hBk2S1
        ((B.hFrS1 _ (by fsp_fne)).trans hBit2) B.hs1SC S.hFitQGSess
        ⟨fun i => (B.hFrS1 _ (by fsp_fne)).trans (hR2Snap i),
         fun u hu => B.hMemS1 ▸ hMem2Snap u hu⟩
        (by dsimp only [s2]; clear * - hs1T hTimeIn hCostLe' hMulP2; omega)
  | pausedInit _ _ _ _ _ _ _ _ _ => exact E.execSub_pausedInit B hMidInit hTimeIn
  | pausedHandle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact E.execSub_pausedHandle B hMidInit hTimeIn
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁ =>
      obtain ⟨_, _, _, hPBase, hExFin⟩ := hMidInit
      obtain ⟨⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2⟩, hValid, hCostLe⟩ :=
        flatCliOptCost_spec (m := S.minCost callerBase
          (ctx, .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁)) rfl
          (let ⟨r1, t1, qp1, qg1, wp1, t2, qp2, wp2, h⟩ := hExFin
           ⟨⟨r1, t1, qp1, qg1, wp1, t2, qp2, wp2⟩, h⟩)
      obtain ⟨_, _, hInvP, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
        hCR1T, htR1Eq, hqPSp, hqP10Le, hqGSp, hwPSp, hPausedR1⟩ := hValid
      unfold flatCliStage2RawAt; dsimp only; simp only [hExFin, ↓reduceIte]
      refine E.execSub_resume (E.R1Adv.ph2 S.hR1FinSitesFit) (g1KindOK := g1KindFin)
        (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0) (wP1_0 := wP1_0) (tReserve := 45)
        (fun _ _ _ _ _ _ => r1Post5) hqP10Le
        ⟨hCR1T, htR1Eq⟩ ⟨hqPSp, hqGSp, hwPSp⟩ hInvP hPausedR1 B hPBase
        (by simp only at hCostLe ⊢; unfold flatCliRemTime at hCostLe; clear * - hTimeIn hCostLe; omega) ?_
      intro X; obtain ⟨hParEx, hSCEx, _, hTimeEx⟩ := E.r1Halt_props X
      exact E.execR1HaltToR2Fin X.hPost.2.2.2.2.2 X.hEx.hIP X.hEx.hFS2
        (by have hFQ := S.hFitQGSess; have := X.hEx.hSCLe; unfold Fits at hFQ ⊢; omega)
        X.hGEx hParEx X.hpcEx X.hC0Ex X.hC1Ex X.hB2Ex hSCEx X.hALEx X.hAPEnd X.hUnpEx X.hR2Ex
        (by clear * - hTimeEx; omega)
end SubBranches

end CliStage2Methods

end CliStage2Priv

/-! ## §7. Stage-2 `AdvSubWhere` & `SubMatchesSkel` Exports -/

section CliAdvSubExports
private noncomputable def flatCliAdvSubAt {ιP ιOut : Type}
    {Prim : OracleSpec ιP} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansOut : spec_out.Domain → ℕ} {mode : CapMode}
    {clsP : Fin 4 → spec_out.Domain → Bool}
    (hHi3Zero : r1InHi3 = true → Q_P1_tot = 0) (S : SpecP)
    (AE : AmbEnv Prim bPrim (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) spec_out ansOut mode clsP)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hPrimCls0 : AE.PE.primCls = 0)
    (hMidEq : ∀ afterDPC, AE.PE.midPrimHubPC afterDPC - (if HE.isCoin then 325 else 81) = afterDPC)
    (hSimAmb : ∀ pq : (MPrimGA ℓ Pt).Domain,
      AE.simAmb (.inl ⟨pq⟩) =
        (fun a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } =>
          (⟨a.1, (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).2 a.2⟩ :
            { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) //
              ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a }))
        <$> HE.simMPrim pq)
    (callerBase : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    AdvSubWhere (G := SessGA ℓ) AE ansSess n_sess qPredSess Unit (flatRShift + r_A) w slotWords
      (S.initP0 o) 0 where
  aInLen := 0
  comp _ := s2Comp2 o
  hShort _ := flatCliStage2CompAt_short S o
  numCallers := 1
  mkRetTargets := flatCliSubRetTargets p_A R₁ R₂
  hRetLen _ := rfl
  codeLen := flatCliSubLen p_A R₁ R₂
  entryOff := 0
  qRetOff := flatCliSubQRetOff p_A R₁ R₂
  hEntryOff := Nat.zero_le _
  hQRetOff := by unfold flatCliSubLen; omega
  mkCode := flatCliSubCodeAt HE.isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
  hCodeLen _ _ _ _ _ := flatCliSubCodeAt_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  hRetBounds := flatCliSubRetTargets_bounds p_A R₁ R₂
  hProgAllowed basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD _ hFault hGe hGe21 :=
    flatCliSubCodeAt_progAllowed HE.isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
      basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hFault hGe hGe21
  instrBitsBound := 512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ +
    relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
    relocPhaseBitsTight R₂.finishP + 255000
  hInstrBits basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFault :=
    flatCliSubCodeAt_instrBits_le G_geom HE.isCoin r1InHi3 flip p_A R₁ hr₁ R₂ hr₂ S.hQGSessSmall
      basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFault
  timeBudget := S.minCost callerBase o
  queryBudget := Q_P1_tot + Q_P2_tot
  exec := by
    intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
      hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres0
      stepGame K_halt hStepGame0 hExitH0 _ st₀ cap0 cap1 c_in hGIn hInit hParIn hC0In hC1In hpcIn _ hTimeIn
    have hPP : ParentPres0 w slotWords parentInv :=
      fun hP hR hM => hParentPres0 hP (by simpa [hPrimCls0] using hR) hM
    unfold flatCliStage2CompAt
    rw [foldSub_capInrChal_eq, foldSub_liftMPrimToHybS0_eq AE.simAmb HE.simMPrim hSimAmb]
    obtain ⟨E⟩ := flatCliSubCode_progs (parentInv := parentInv) HE hHi3Zero S
      (hMidEq (dPC + queryDispatchLen mode)) hMode H hCallerFit hProg hPP hStepGame0 hExitH0
    have hMinCostGe : 20 ≤ S.minCost callerBase o := by
      unfold FlatCliSpecAt.minCost; cases o.2 <;> dsimp only [flatCliOptCost] <;> ((try split_ifs) <;> omega)
    let s1 : FlatCfg r_A :=
      ⟨basePC + 1, c_in.data.set fcSessCap Q_G2_tot, c_in.time + 1, c_in.queries, c_in.touched⟩
    have eSetCap : ramExec (spec := spec_out) w p maxTime c_in = ramExec w p maxTime s1 := by
      simpa [s1, hpcIn] using exec_const (spec := spec_out) (maxTime := maxTime) c_in
        (hpcIn ▸ E.hPEntry 0 (by simp)) S.hFitQGSess (by clear * - hTimeIn hMinCostGe; omega)
    have hFrS1 : ∀ rg, rg ≠ fcSessCap → s1.data.regs rg = c_in.data.regs rg :=
      fun _ h => Function.update_of_ne h _ _
    have hGs1 := fsp_mkGInv_ctrl1 (ci := 21) (by decide) hGIn hFrS1 hGIn.hMemFits hGIn.hTouched
    have hParS1 : parentInv st₀ s1 :=
      fsp_parentPres_ctrl1 (ci := 21) (by decide) hParIn hPP hFrS1 (fun _ _ => rfl)
    obtain ⟨⟨hBaseInit, _⟩, _, _⟩ := hInit
    have hS1 (rg) (h : rg ≠ fcSessCap := by fsp_fne) := hFrS1 rg h
    have B : SubS1State E callerBase cap0 cap1 st₀ c_in :=
      ⟨s1, eSetCap, hFrS1, rfl, rfl, by simp [s1, RAMData.set], rfl, hGs1, hParS1,
       (hS1 _).trans hC0In, (hS1 _).trans hC1In, (hS1 _).trans hBaseInit.1,
       (hS1 _).trans hBaseInit.2.1, (hS1 _).trans hBaseInit.2.2.1,
       fun hFP1 => by
         have hFPS1 : s1.data.regs fcPaused = 1 := (hS1 _).trans hFP1
         let s2 : FlatCfg r_A := ⟨basePC + 2, s1.data, s1.time + 1, s1.queries, s1.touched⟩
         have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
           exec_branch_eq_false s1 (E.hPEntry 1 (by simp)) (by rw [hFPS1, hGs1.hZero]; decide)
             (by dsimp [s1]; clear * - hTimeIn hMinCostGe; omega)
         have e2 : ramExec (spec := spec_out) w p maxTime s2 =
             ramExec w p maxTime ⟨E.pausedEntryPC, s1.data, s1.time + 2, s1.queries, s1.touched⟩ :=
           exec_branch_eq_true s2 (E.hPEntry 2 (by simp))
             (by change s1.data.regs fcPaused = s1.data.regs regOne; rw [hFPS1, hGs1.hOne])
             (by dsimp [s2, s1]; clear * - hTimeIn hMinCostGe; omega)
         exact eSetCap.trans (e1.trans e2),
       fun ⟨hP, hPh, hR2, hM2, hR1, hM1, hOL, hSO, hSR, hSL, hUnp, hF2, hF1, hSt, hpQ, hLE, hLL, hPT,
           hQL, hFQ, hIQ⟩ =>
         ⟨(hS1 _).trans hP, (hS1 _).trans hPh,
          fun i => (hS1 _ (flatFA_ne_of_val (by dsimp [fcSessCap, flatCtrl]; have := i.isLt; omega))).trans (hR2 i), hM2,
          fun i => (hS1 _ (flatFA_ne_of_val (by dsimp [fcSessCap, flatCtrl]; have := i.isLt; omega))).trans (hR1 i), hM1, hOL,
          (hS1 _).trans hSO, (hS1 _).trans hSR, (hS1 _).trans hSL,
          hUnp, hF2, hF1, hSt, hpQ, hLE, hLL, hPT, hQL, hFQ, hIQ⟩⟩
    exact E.execSub_dispatch B o hBaseInit hTimeIn
end CliAdvSubExports
end Cli1CAll

public section
open scoped BigOperators ENNReal
open CryptoVerification.E2E (SessAdv stageOneAsProbComp)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (eqOnAnsPred restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (prefixChainSlot_ext)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (sessionChainSlotWords)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (FlatModelNoAbortPred
  allGameQueriesFit_flatAbortLongQueries eqOnAnsAt_flatAbortLongQueries_of_shortWhere
  eqOnAnsPred_of_eqOnAnsAt flatAbortLongQueries flatLiftStage1_noChain_adv
  flatLiftStage1_noChain_coin flatLiftStage1_noChal_adv flatMPrimPred flatPrefPredCoin
  flatPrefPredSum flatSessPred hybImpl_shortAnsAt isQueryBoundP_flatAbortLongQueries
  isQueryBoundP_flatLiftStage1ToOut_bind_adv isQueryBoundP_flatLiftStage1ToOut_bind_coin
  isQueryBoundP_simPrimAdv_capInrChal simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM
  simPrimCoin_hybImpl_flatLiftStage1ToOut_coin_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase (hybChainOfId hybChainOfSum)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly (FlatSessBaseEnv
  flatHybPrefPredCoin flatHybPrefPredSum flatSessChainGlue noChainPredSum)

/-! ## §1. Glue Constant & Time Monotonicity Helpers -/

/-- Total fixed advice-bit glue for the flat Bank-`0..3` CLI 2-stage Session chain. -/
@[expose] def flatCliSessGlue : ℕ := flatCliProlSubGlue + flatSessChainGlue

section Helpers
private theorem flatCliTotalTime_le_58 {r_A : ℕ}
    {w cb nIn T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot
      n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess : ℕ} {isCoin : Bool}
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (hCB : cb ≤ 58) (hnIn : nIn ≤ 512) :
    flatCliTotalTime w cb nIn T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
      isCoin p_A R₁ R₂ ≤
    flatCliTotalTime w 58 512 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
      true p_A R₁ R₂ := by
  unfold flatCliTotalTime flatCliStage1Fixed flatCliRemTime flatCliPrimStepCost1 flatCliPrimStepCost2
  have hW := wordsFor_mono w hnIn
  have h1 := Nat.mul_le_mul_right Q_P1_tot (show 110 + 2 * cb + 2 * flatCliDispR1 R₁ ≤
    110 + 2 * 58 + 2 * flatCliDispR1 R₁ by omega)
  have h2 := Nat.mul_le_mul_right Q_P2_tot (show 115 + 2 * cb + 2 * flatCliDispR2 R₂ ≤
    115 + 2 * 58 + 2 * flatCliDispR2 R₂ by omega)
  cases isCoin <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
private theorem resAt_inl_bind {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] {α : Type} {ansB : W.Domain → ℕ} (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsAt (spec := W) ansB)
      (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) >>= mx) =
    liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansB) (.inl u)) >>=
      fun r => simulateQ (restrictAnsAt (spec := W) ansB) (mx r) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]; rfl
private theorem resAt_inr_bind {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] {α : Type} {ansB : W.Domain → ℕ} (q : W.Domain)
    (mx : W.Range q → OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsAt (spec := W) ansB)
      (liftM (OracleSpec.query (spec := unifSpec + W) (.inr q)) >>= mx) =
    liftM (OracleSpec.query (spec := unifSpec + specAnsAt W ansB) (.inr q)) >>=
      fun a => simulateQ (restrictAnsAt (spec := W) ansB) (mx a.1) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]; rfl
private theorem isQueryBoundP_capInrChal_left {ιP ιW : Type}
    {Prim : OracleSpec.{0, 0} ιP} {W : OracleSpec.{0, 0} ιW}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bPrim : Prim.Domain → ℕ} {bW : W.Domain → ℕ}
    {P : (unifSpec + (Prim + W)).Domain → Prop} [DecidablePred P]
    (hP_notW : ∀ wq, ¬ P (.inr (.inr wq)))
    (cap : ℕ) (X : OracleComp (unifSpec + (Prim + W)) Bool) {q_sub : ℕ}
    (hX : IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim bW)) X)
      P q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim bW))
      (capInrChal cap X)) P q_sub := by
  induction X using OracleComp.inductionOn generalizing cap q_sub with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q _ ih =>
      rcases q with u | (pq | wq)
      · rw [capInrChal, OracleComp.construct_query_bind, resAt_inl_bind, isQueryBoundP_query_bind_iff]
        rw [resAt_inl_bind, isQueryBoundP_query_bind_iff] at hX
        exact ⟨hX.1, fun r => ih r cap (hX.2 r)⟩
      · rw [capInrChal, OracleComp.construct_query_bind, resAt_inr_bind, isQueryBoundP_query_bind_iff]
        rw [resAt_inr_bind, isQueryBoundP_query_bind_iff] at hX
        exact ⟨hX.1, fun a => ih a.1 cap (hX.2 a)⟩
      · cases cap with
        | zero => exact isQueryBoundP_pure _ _ _
        | succ cap' =>
            rw [capInrChal, OracleComp.construct_query_bind, resAt_inr_bind, isQueryBoundP_query_bind_iff]
            rw [resAt_inr_bind, isQueryBoundP_query_bind_iff] at hX
            simp only [hP_notW wq, ↓reduceIte] at hX ⊢
            exact ⟨Or.inl id, fun a => ih a.1 cap' (hX.2 a)⟩
private theorem isQueryBoundP_liftMPrimToHybS0_pref {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) {q_sub : ℕ}
    (hX : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatMPrimPred q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansSess)) (liftMPrimToHybS0 w ℓ X))
      (flatHybPrefPredSum w ℓ Pt (SessGA ℓ)) q_sub := by
  induction X using OracleComp.inductionOn generalizing q_sub with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q oa ih =>
      rcases q with u | (pq | sq)
      · rw [liftMPrimToHybS0, OracleComp.construct_query_bind, resAt_inl_bind, isQueryBoundP_query_bind_iff]
        rw [resAt_inl_bind, isQueryBoundP_query_bind_iff] at hX
        simp only [flatHybPrefPredSum, flatMPrimPred, liftPred] at hX ⊢
        exact ⟨Or.inl (by simp), fun r => ih r (by simpa using hX.2 r)⟩
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansSess))
          (liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ))
              (.inr (.inl (.inl ⟨pq⟩)))) >>= fun r => liftMPrimToHybS0 w ℓ (oa r))) _ _
        rw [resAt_inr_bind, isQueryBoundP_query_bind_iff]
        rw [resAt_inr_bind, isQueryBoundP_query_bind_iff] at hX
        refine ⟨Or.inr (hX.1.resolve_left (by simp [flatMPrimPred])), fun a => ?_⟩
        have hSh := (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).1
          ((shortAnsAt_sum_inl_iff (W₁ := HybS0 w ℓ Pt) (W₂ := SessGA ℓ) _ _ (.inl ⟨pq⟩) a.1).1 a.2)
        simpa [flatMPrimPred, flatHybPrefPredSum, liftPred] using ih a.1 (by
          simpa [flatMPrimPred] using hX.2 ⟨a.1, (shortAnsAt_sum_inl_iff
            (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ pq a.1).2 hSh⟩)
      · rw [liftMPrimToHybS0, OracleComp.construct_query_bind]; dsimp only
        rw [resAt_inr_bind, isQueryBoundP_query_bind_iff]
        rw [resAt_inr_bind, isQueryBoundP_query_bind_iff] at hX
        simp only [flatHybPrefPredSum, flatMPrimPred, liftPred] at hX ⊢
        exact ⟨Or.inl (by simp), fun a => ih a.1 (by simpa using hX.2 a)⟩
private theorem stageOneAsProbComp_liftM_unif {ℓ : ℕ} {β : Type} (u : ProbComp β) :
    stageOneAsProbComp (ℓ := ℓ) (liftM u : OracleComp (unifSpec + SessGA ℓ) β) = u := by
  induction u using OracleComp.inductionOn with
  | pure _ => simp [stageOneAsProbComp]
  | query_bind q oa ih =>
      change simulateQ _ (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl q)) >>=
        fun r => (liftM (oa r) : OracleComp (unifSpec + SessGA ℓ) β)) = _
      rw [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih
private theorem mem_support_restrictAnsAt_of_stageOne_zero_inr
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0) :
    ∀ a ∈ support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)),
      a ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  let mpImpl := primImpl MP.P + SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh
    MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ hx; simpa [stageOneAsProbComp, simulateQ_pure] using hx
  | query_bind q _ ih =>
      intro x hx; rcases q with u | (pq | sq)
      · rw [resAt_inl_bind, isQueryBoundP_query_bind_iff] at hZero
        simp only [stageOneAsProbComp, simulateQ_bind, simulateQ_spec_query, simMPrimAdv] at hx ⊢
        obtain ⟨v, _, hxv⟩ := (mem_support_bind_iff _ _ _).1 hx
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt],
          ih v (by simpa [flatSessPred] using hZero.2 v) x hxv⟩
      · rw [resAt_inr_bind, isQueryBoundP_query_bind_iff] at hZero
        have hSim : simMPrimAdv ℓ Pt MP (SessGA ℓ) (.inr (.inl pq)) =
            (liftM (mpImpl pq) : OracleComp (unifSpec + SessGA ℓ) _) := by cases pq <;> rfl
        rw [simulateQ_bind, simulateQ_spec_query, hSim] at hx ⊢
        rw [stageOneAsProbComp, simulateQ_bind] at hx
        rw [show simulateQ _ (liftM (mpImpl pq) : OracleComp (unifSpec + SessGA ℓ) _) = mpImpl pq from
          stageOneAsProbComp_liftM_unif (mpImpl pq)] at hx
        obtain ⟨b, hb, hxb⟩ := (mem_support_bind_iff _ _ _).1 hx
        rw [simulateQ_bind, AutoFlatlinkQuery.aflSimulateQ_restrictAnsAt_liftM_probComp]
        exact (mem_support_bind_iff _ _ _).2
          ⟨b, by rw [← liftComp_eq_liftM, support_liftComp]; exact hb,
           ih b (by simpa [flatSessPred] using hZero.2 ⟨b, (shortAnsAt_sum_inl_iff
             (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ pq b).2 (hMp pq b hb)⟩) x hxb⟩
      · rw [resAt_inr_bind, isQueryBoundP_query_bind_iff] at hZero
        rcases hZero.1 with hF | hLt <;> [exact False.elim (hF rfl); omega]
end Helpers

/-! ## §2. Public CLI `FlatSessBaseEnv`, `SessMixMapsPurePreds`, & Honest Coupling -/

section FlatCliSessionPublic
variable
  {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (MP : ModelPrimBundle ℓ Pt)
  {r_A K₀ K₁ w n qep q T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot W_P2_tot nChMax : ℕ}
  {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ}

section BaseEnv
variable
  {qInst T_ki c_pref D_A c_adaptReloc c_prefReloc : ℕ}
  (hLawPt : LawfulBitCodec Pt) (kPt : ℕ) (hkPt : kPt ≤ 512)
  (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt)
  (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hqInst : q ≤ qInst)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hnMin : sessionWireMin ≤ n)
  (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
  (G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)))
  (p_A : RAMProgram r_A) (dOut : Bool) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
  (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
  (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
  (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
  (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
  (g1KindFin : Fin K₁ → Prop) (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
  (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool)
  (dfltCtx : PrefixCtx) (flip : Bool)
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
include hLawPt kPt hkPt hPtEq hP hSpqr hWin hℓ hqInst hq32 hnMin hW
local notation "CliSpecB" f:max =>
  FlatCliSpecAt G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init
    g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot
    Q_P2_tot q W_P2_tot nChMax (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
    (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => True)
    InvR1 InvPre InvPaused InvDone InvPost InvFin f
local notation "CliTimeB" =>
  flatCliTotalTime w 58 512 T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot q W_P2_tot n_A nAns_A n_1 nAns_1 nChMax
      (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) true p_A R₁ R₂ +
    18 * (Q_P1_tot + Q_P2_tot) + 16 ≤
  T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + 1000
local notation "CliBaseEnvT" s2:max =>
  FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
    (T_ki := T_ki)
    (D_base := ramLinkFactor * D_A + 2 * c_adaptReloc + c_prefReloc + flatCliProlSubGlue)
    (c_pref := c_pref)
    (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)))
    (fun o => flatAbortLongQueries (sessionIOBound ℓ qep n) false
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ)) (s2 o)))
local notation "CliS2Comp" f:max =>
  flatCliStage2CompAt w (flatCliAdvLim w f)
    (flatCliR1Sz w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) f)
    T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
    Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone
/-- Parametric unconditional CLI `FlatSessBaseEnv` targeting the flat RAM's own Stage-1/Stage-2
distribution, supporting both Bank-`1` (`r1InHi3 = false`) and upper Bank-`3` (`r1InHi3 = true`). -/
noncomputable def flatCliSession_baseEnv_on_at
    (r1InHi3 : Bool) (hHi3Zero : r1InHi3 = true → Q_P1_tot = 0)
    (S : CliSpecB r1InHi3)
    (hrA : flatRShift + r_A + 4096 < immCapC)
    (hCodeLen : flatCliProlLen true p_A R₁ R₂ + flatCliSubLen p_A R₁ R₂ < 3 * 2 ^ 193)
    (hDA : ramProgramBits p_A ≤ D_A)
    (hRelocAdapt : relocTransducer1BitsTight R₁ ≤ c_adaptReloc)
    (hRelocPref : relocTransducer2BitsTight R₂ ≤ c_prefReloc)
    (hQP_cPref : Q_P1_tot + Q_P2_tot ≤ c_pref) (hQP_Tki : Q_P1_tot + Q_P2_tot ≤ T_ki)
    (hTimeBudget : CliTimeB) :
    CliBaseEnvT (CliS2Comp r1InHi3) := by
  let nIO := sessionIOBound ℓ qep n; let nAns := sessionGameAnsBound ℓ qep n
  let sW := sessionChainSlotWords w ℓ q nIO
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt
  have hSlotLo : wordsFor w (2 * nIO + 4096) ≤ sW :=
    le_trans (wordsFor_mono w (by
      have : 4096 ≤ 2 ^ 29 * (q + 3) :=
        le_trans (by decide : 4096 ≤ 2 ^ 29 * 3) (Nat.mul_le_mul_left _ (by omega))
      omega)) (Nat.le_add_right _ 16)
  obtain ⟨_, _, _, hSlot512, hBank512, _⟩ := prefixChainSlot_ext hWin hW hSlotLo
  have hNw512 : 1 + wordsFor w 512 < immCapC := by
    have := hWin.1
    have hwf : wordsFor w 512 ≤ 512 := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hwf 1) (by unfold immCapC; decide)
  have hCBImm : ∀ cb, cb ≤ 58 → cb < immCapC := fun _ h =>
    lt_of_le_of_lt h (by unfold immCapC; decide)
  let stage2Raw := flatCliStage2RawAt w (flatCliAdvLim w r1InHi3) (flatCliR1Sz w sW r1InHi3)
    T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot qFuel₂
    InvR1 InvPaused InvDone
  let oa_ctx := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
    (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
  let J := (fun o => (o, o)) <$> oa_ctx
  have hJMem : ∀ p ∈ support J, p.1 = p.2 := fun p hp => by
    dsimp [J] at hp; rw [support_map, Set.mem_image] at hp; rcases hp with ⟨_, _, rfl⟩; rfl
  have hS2Eq : ∀ p ∈ support J, eqOnAnsAt (spec := CryptoVerification.E2E.RAM.SessG ℓ) (fun _ => nAns)
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (CryptoVerification.E2E.RAM.SessG ℓ)) ((CliS2Comp r1InHi3) p.2))
      (flatAbortLongQueries nIO false (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        ((CliS2Comp r1InHi3) p.1))) := fun p hp => by
    rw [hJMem p hp]
    exact eqOnAnsAt_flatAbortLongQueries_of_shortWhere (hybImpl (w := w) MP)
      (hybImpl_shortAnsAt MP hPtLe hP hSpqr) false _ (flatCliStage2CompAt_short S p.2)
  have hTotB : ∀ cb nIn isCoin ex, cb ≤ 58 → nIn ≤ 512 →
      flatCliTotalTime w cb nIn T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot T_R2_tot Q_P2_tot q
          W_P2_tot n_A nAns_A n_1 nAns_1 nChMax nIO nAns isCoin p_A R₁ R₂ + ex +
        18 * (Q_P1_tot + Q_P2_tot) + 16 ≤
      T_ki + q * (84 * (nIO + 1) + 1600) + ex + 1000 := fun _ _ _ _ hCB hnIn =>
    le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (flatCliTotalTime_le_58 p_A R₁ R₂ hCB hnIn) _) _) _) (by dsimp only [nIO, nAns]; omega)
  have hMC := fun cb ex o => Nat.add_le_add_right (S.minCost_mono_cb o (Nat.zero_le cb)) ex
  have hBasePref := fun (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (q_sub : ℕ)
      (hSub : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (stage2Raw o)) flatMPrimPred q_sub) =>
    isQueryBoundP_capInrChal_left (P := flatHybPrefPredSum w ℓ Pt (SessGA ℓ))
      (fun _ h => by simp [flatHybPrefPredSum, liftPred] at h) q _
      (isQueryBoundP_liftMPrimToHybS0_pref _ hSub)
  have hBaseNoChain := fun (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) =>
    isQueryBoundP_capInrChal_left (P := noChainPredSum w ℓ Pt (SessGA ℓ))
      (fun _ h => by simp [noChainPredSum, liftPred] at h) q _
      (isQueryBoundP_mono_pred (liftMPrimToHybS0_zero_inr (w := w) (ℓ := ℓ) (nAns := nAns) (Pt := Pt) (stage2Raw o))
        (by rintro (_ | ((_ | _) | _)) h <;> simp [noChainPredSum, liftPred] at h ⊢) le_rfl)
  exact
    { hLawPt, kPt, hkPt, hPtEq, hP, hSpqr, hWin, hℓ, hqInst, hq32, hnMin, hW
      hBaseAq := fun _ _ => isQueryBoundP_mono_pred
        (isQueryBoundP_flatAbortLongQueries nIO false _
          (isQueryBoundP_simPrimAdv_capInrChal (hybImpl (w := w) MP) q _))
        (by rintro (_ | _) h <;> simp at h ⊢) le_rfl
      hBaseFit := fun _ _ => allGameQueriesFit_flatAbortLongQueries nIO false _
      r_base := flatRShift + r_A, hr_base := hrA, Ctx := FlatCliCtx G₀ G₁ r_A R₁.r R₂.r
      ctxOf := Prod.fst, dfltCtx := flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx
      initP0 := S.initP0
      hInitP0_pres := fun o _ _ _ _ hI hM hR => S.initP0_pres o hI hM (funext hR)
      hInitP0_ctx := fun o _ _ hI => by rw [← encode_prefixCtx_length o.1]; exact hI.2
      baseSkel_adv := flatCliSkelAt G_geom false r1InHi3 flip p_A R₁ hr₁ R₂ hr₂
        S.hQGSessSmall 0 (Q_P1_tot + Q_P2_tot)
      baseSkel_coin := flatCliSkelAt G_geom true r1InHi3 flip p_A R₁ hr₁ R₂ hr₂
        S.hQGSessSmall 0 (Q_P1_tot + Q_P2_tot)
      baseCodeLenMax := flatCliSubLen p_A R₁ R₂, prolCodeLenMax := flatCliProlLen true p_A R₁ R₂
      baseInstrBits := 512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
        relocPhaseBitsTight R₂.finishP + 255000
      prolInstrBits := 512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
        relocPhaseBitsTight R₂.chDoneP + 250000
      hBaseCallers_adv := le_rfl, hBaseCallers_coin := le_rfl, hBaseCodeLen_adv := le_rfl
      hBaseCodeLen_coin := le_rfl, hCodeLenTotal := hCodeLen
      hBaseInstr_adv := le_rfl, hBaseInstr_coin := le_rfl
      hDescBase := by
        have := flatCli_combined_bits_le p_A R₁ R₂
        have := Nat.mul_le_mul_left ramLinkFactor hDA; omega
      baseSub_adv := fun W_leaf _ _ ansLeaf o =>
        flatCliAdvSubAt hHi3Zero S (hybAmbEnv_adv w ℓ Pt W_leaf ansLeaf)
          (flatHybMPrimEnv_adv (Pt := Pt) w ℓ W_leaf ansLeaf) rfl
          (fun a => by change (a + 81) - 81 = a; omega)
          (fun pq => by dsimp only [flatHybMPrimEnv_adv, hybAmbEnv_adv]; rw [Functor.map_map]; rfl) 0 o
      baseSub_coin := fun o =>
        flatCliAdvSubAt hHi3Zero S (hybCoinTopEnv w ℓ Pt).AE (flatHybMPrimEnv_coin (Pt := Pt) w ℓ) rfl
          (fun a => by change (a + 325) - 325 = a; omega)
          (fun pq => by dsimp only [flatHybMPrimEnv_coin, hybCoinTopEnv]; rw [Functor.map_map]
                        exact (id_map _).symm) 0 o
      hBaseMatch_adv := fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      hBaseMatch_coin := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      hBaseAIn_adv := fun _ _ _ _ _ => rfl, hBaseAIn_coin := fun _ => rfl
      baseTime := S.minCost 0
      hBaseTime_adv := fun _ _ _ _ _ => le_rfl, hBaseTime_coin := fun _ => le_rfl
      stage2PrefBound := fun o q_sub =>
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (stage2Raw o)) flatMPrimPred q_sub
      hBasePref_adv := fun _ _ _ _ => hBasePref, hBasePref_coin := hBasePref
      hBaseNoChain_adv := fun _ _ _ _ => hBaseNoChain, hBaseNoChain_coin := hBaseNoChain
      Q_P_tot := Q_P1_tot + Q_P2_tot, hQP_le_cPref := hQP_cPref, hQP_le_Tki := hQP_Tki
      prol_adv := fun W_leaf _ _ ansLeaf _ hd cb hCB ex =>
        flatCliPrologueAt false (flatHybMPrimEnv_adv (Pt := Pt) w ℓ W_leaf ansLeaf)
          (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf)
          (fun pq => (simulateQ_spec_query (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
              (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf)) (.inr (.inl (.inl ⟨pq⟩)))).trans
            (by simp only [flatHybMPrimEnv_adv, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
                  pure_bind, Function.comp_apply]; rfl))
          hd (fun h => Bool.noConfusion h)
          (by unfold bankSz; have := Nat.two_pow_pos (w - 4); simp [wordsFor_zero]; omega)
          (fun _ => rfl) (by simp [wordsFor_zero]; unfold immCapC; decide)
          hHi3Zero S cb ex 0 (hCBImm cb hCB)
      prol_coin := fun _ hd cb hCB ex =>
        flatCliPrologueAt true (flatHybMPrimEnv_coin (Pt := Pt) w ℓ) (hybLiftMP_coin (Pt := Pt) w ℓ)
          (fun pq => (simulateQ_spec_query (restrictAnsAt (spec := HybS0 w ℓ Pt)
              (hybS0CapBudget (Pt := Pt) w ℓ)) (.inr (.inl ⟨pq⟩))).trans
            (by simp only [flatHybMPrimEnv_coin, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
                  pure_bind, Function.comp_apply]; rfl))
          hd (fun _ => hSlot512) hBank512 (fun h => Bool.noConfusion h) hNw512
          hHi3Zero S cb ex 0 (hCBImm cb hCB)
      hProl_adv_props := fun _ _ _ _ _ _ cb hCB ex =>
        ⟨rfl, rfl,
          by change flatCliProlLen false p_A R₁ R₂ ≤ flatCliProlLen true p_A R₁ R₂
             simp only [flatCliProlLen, Bool.false_eq_true, ↓reduceIte]; omega,
          le_rfl, hMC cb ex, hTotB cb 0 false ex hCB (Nat.zero_le _)⟩
      hProl_coin_props := fun _ _ cb hCB ex =>
        ⟨rfl, rfl, le_rfl, le_rfl, hMC cb ex, hTotB cb 512 true ex hCB le_rfl⟩
      hProl_adv_noChal := fun W_leaf _ _ bChal _ _ _ _ _ =>
        flatLiftStage1_noChal_adv (W_leaf := W_leaf) (ansLeaf := bChal) _ _
      hProl_adv_noChain := fun W_leaf _ _ bChal _ _ _ _ _ =>
        isQueryBoundP_mono_pred (flatLiftStage1_noChain_adv (W_leaf := W_leaf) (ansLeaf := bChal) _ _)
          (by rintro (_ | ((_ | _) | _)) h <;> simp [noChainPredSum, liftPred, hybChainOfSum] at h ⊢) le_rfl
      hProl_coin_noChain := fun _ _ _ _ _ _ =>
        isQueryBoundP_mono_pred (flatLiftStage1_noChain_coin _ _)
          (by rintro (_ | (_ | _)) h <;> simp [liftPred, hybChainOfId] at h ⊢) le_rfl
      hProl_adv_pref := fun W_leaf _ _ bChal _ _ _ _ _ K hK =>
        have hM : ∀ q', flatHybPrefPredSum w ℓ Pt W_leaf q' → flatPrefPredSum w ℓ Pt W_leaf q' :=
          by rintro (_ | ((_ | _) | _)) h <;> simp [flatHybPrefPredSum, flatPrefPredSum, liftPred] at h ⊢
        isQueryBoundP_mono_pred (isQueryBoundP_flatLiftStage1ToOut_bind_adv W_leaf (bChal := bChal)
          _ _ _ K (flatCliStage1Raw_zero_inr S) (flatCliStage12_mprimQB S) fun o q_sub hSub =>
            isQueryBoundP_mono_pred (hK o q_sub hSub)
              (by rintro (_ | ((_ | _) | _)) h <;> simp [flatHybPrefPredSum, flatPrefPredSum, liftPred] at h ⊢) le_rfl)
          hM le_rfl
      hProl_coin_pref := fun _ _ _ _ _ K hK _ =>
        have hM : ∀ q', flatHybPrefPredCoin w ℓ Pt q' → flatPrefPredCoin w ℓ Pt q' :=
          by rintro (_ | (_ | _)) h <;> simp [flatHybPrefPredCoin, flatPrefPredCoin, liftPred] at h ⊢
        isQueryBoundP_mono_pred (isQueryBoundP_flatLiftStage1ToOut_bind_coin _ _ _ K
          (flatCliStage1Raw_zero_inr S) (flatCliStage12_mprimQB S) fun o q_sub hSub =>
            isQueryBoundP_mono_pred (hK o q_sub hSub)
              (by rintro (_ | (_ | _)) h <;> simp [flatHybPrefPredCoin, flatPrefPredCoin, liftPred] at h ⊢) le_rfl)
          hM le_rfl
      oa_ctx, J
      hJ1 := by dsimp [J]; rw [Functor.map_map]; change id <$> oa_ctx =ᵈ oa_ctx; rw [id_map]
      hJ2 := by dsimp [J]; rw [Functor.map_map]; change id <$> oa_ctx =ᵈ oa_ctx; rw [id_map]
      hJ_ctx := fun p hp => by rw [hJMem p hp]
      hProlSim_adv := fun W_leaf _ _ _ _ _ _ _ _ =>
        simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM MP hPtLe hP hSpqr W_leaf _ _
          (flatCliStage1Raw_zero_inr S)
      hProlSim_coin := fun _ _ _ _ _ _ =>
        simPrimCoin_hybImpl_flatLiftStage1ToOut_coin_eq MP hPtLe hP hSpqr _ _
          (flatCliStage1Raw_zero_inr S)
      hStage2Eq_adv := fun _ _ _ _ => hS2Eq, hStage2Eq_coin := hS2Eq }
/-- Unconditional CLI `FlatSessBaseEnv` targeting the flat RAM's own Stage-1/Stage-2 distribution. -/
noncomputable def flatCliSession_baseEnv_on
    (S : CliSpecB false)
    (hrA : flatRShift + r_A + 4096 < immCapC)
    (hCodeLen : flatCliProlLen true p_A R₁ R₂ + flatCliSubLen p_A R₁ R₂ < 3 * 2 ^ 193)
    (hDA : ramProgramBits p_A ≤ D_A)
    (hRelocAdapt : relocTransducer1BitsTight R₁ ≤ c_adaptReloc)
    (hRelocPref : relocTransducer2BitsTight R₂ ≤ c_prefReloc)
    (hQP_cPref : Q_P1_tot + Q_P2_tot ≤ c_pref) (hQP_Tki : Q_P1_tot + Q_P2_tot ≤ T_ki)
    (hTimeBudget : CliTimeB) :
    CliBaseEnvT (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
      Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone) :=
  flatCliSession_baseEnv_on_at MP hLawPt kPt hkPt hPtEq hP hSpqr hWin hℓ hqInst hq32 hnMin hW
    G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep
    g1KindFin R₂ hr₂ ws₂ dfltCtx flip false (fun h => Bool.noConfusion h) S hrA hCodeLen hDA
    hRelocAdapt hRelocPref hQP_cPref hQP_Tki hTimeBudget
end BaseEnv

section HonestCoupling
variable
  (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
  {G_geom : BankGeom w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))}
  {p_A : RAMProgram r_A} {dOut : Bool} {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop} {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {HPre : ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
  {HPaused : G₁.Domain → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
  {HPost : ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
include hPtLe hP hSpqr
local notation "CliSpecH" f:max =>
  FlatCliSpecAt G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init
    g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot
    Q_P2_tot q W_P2_tot nChMax (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
    (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => True)
    InvR1 InvPre InvPaused InvDone InvPost InvFin f
local notation "CliOaKernel" =>
  stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
    (R₂.eval1Kernel w RAMMacros.none ws₂
      (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G₁)
        (R₁.evalKernel w RAMMacros.none ws₁
          (fun _ => evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) () qFuelA))
      () qFuel₁))
set_option quotPrecheck false in
local notation "CliSessQBH" ap:max =>
  ∀ y ∈ support CliOaKernel,
    IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) ap)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (R₂.eval2Kernel w RAMMacros.none ws₂ y.2 flip qFuel₂)))
      (fun q' => q'.isRight = true) q
set_option quotPrecheck false in
local notation "CliCoupGoal" ap:max s2:max =>
  let oa_kernel := CliOaKernel
  let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
    (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
  let A_sm_ram : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → SessAdv ℓ := fun o =>
    flatAbortLongQueries (sessionIOBound ℓ qep n) false
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ)) (s2 o))
  ∃ J : ProbComp ((PrefixCtx × RAMTransducerMid G₁ Bool R₂.r) × FlatCliCtx G₀ G₁ r_A R₁.r R₂.r),
    Prod.fst <$> J =ᵈ oa_kernel ∧ Prod.snd <$> J =ᵈ oa_ram ∧
    ∀ p ∈ support J, p.1.1 = p.2.1 ∧
      eqOnAnsPred (spec := SessGA ℓ) ap (A_sm_ram p.2)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (R₂.eval2Kernel w RAMMacros.none ws₂ p.1.2 flip qFuel₂))
/-- Parametric predicate-guarded honest coupling for the flat CLI RAM `(oa_ram, A_sm_ram)`. -/
theorem flatCliSession_honest_coupling_pred_at
    {r1InHi3 : Bool} (S : CliSpecH r1InHi3)
    (ansPred : (sq : (SessGA ℓ).Domain) → (SessGA ℓ).Range sq → Prop)
    (hPredShort : ∀ sq a, ansPred sq a →
      ShortAnsAt (SessGA ℓ) (fun _ => sessionGameAnsBound ℓ qep n) sq a)
    (hNoAb : FlatModelNoAbortPred MP w n_1 kindOf1 counts1 R₂ ws₂ flip qFuel₁ qFuel₂
      (fun _ => sessionGameAnsBound ℓ qep n) ansPred InvPre InvPaused InvPost HPre HPaused HPost)
    (hSessQB : CliSessQBH ansPred) :
    CliCoupGoal ansPred (flatCliStage2CompAt w (flatCliAdvLim w r1InHi3)
      (flatCliR1Sz w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) r1InHi3)
      T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
      Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone) := by
  have hBoth := flatCli_honest_stage1_both S MP hPtLe hP hSpqr hNoAb.hInitH hNoAb.hPreNoAbort
  let fMid : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → PrefixCtx × RAMTransducerMid G₁ Bool R₂.r :=
    Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁)
  let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
    (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx))
  let J := (fun o => (fMid o, o)) <$> oa_ram
  refine ⟨J, by dsimp [J]; rw [Functor.map_map]; change fMid <$> oa_ram =ᵈ _; rw [hBoth.1],
    by dsimp [J]; rw [Functor.map_map]; change id <$> oa_ram =ᵈ oa_ram; rw [id_map], fun p hp => ?_⟩
  dsimp only [J] at hp; rw [support_map, Set.mem_image] at hp; rcases hp with ⟨o, ho, rfl⟩
  have hHoRes := mem_support_restrictAnsAt_of_stageOne_zero_inr MP hPtLe hP hSpqr _
    (flatCliStage1Raw_zero_inr S) o ho
  have hMemK : fMid o ∈ support CliOaKernel := by
    rw [← hBoth.1, support_map]; exact Set.mem_image_of_mem fMid ho
  exact ⟨rfl, (eqOnAnsPred_of_eqOnAnsAt hPredShort
    (eqOnAnsAt_flatAbortLongQueries_of_shortWhere (hybImpl (w := w) MP)
      (hybImpl_shortAnsAt MP hPtLe hP hSpqr) false _ (flatCliStage2CompAt_short S o)).symm).trans
    (flatCli_honest_stage2_comp_eq_pred S MP hPtLe hP hSpqr ansPred hPredShort hNoAb o
      (hBoth.2 o hHoRes) (hSessQB (fMid o) hMemK))⟩
/-- Predicate-guarded honest coupling for the flat CLI RAM `(oa_ram, A_sm_ram)`. -/
theorem flatCliSession_honest_coupling_pred
    (S : CliSpecH false)
    (ansPred : (sq : (SessGA ℓ).Domain) → (SessGA ℓ).Range sq → Prop)
    (hPredShort : ∀ sq a, ansPred sq a →
      ShortAnsAt (SessGA ℓ) (fun _ => sessionGameAnsBound ℓ qep n) sq a)
    (hNoAb : FlatModelNoAbortPred MP w n_1 kindOf1 counts1 R₂ ws₂ flip qFuel₁ qFuel₂
      (fun _ => sessionGameAnsBound ℓ qep n) ansPred InvPre InvPaused InvPost HPre HPaused HPost)
    (hSessQB : CliSessQBH ansPred) :
    CliCoupGoal ansPred (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
      Q_P2_tot q qFuel₂ InvR1 InvPaused InvDone) :=
  flatCliSession_honest_coupling_pred_at (r1InHi3 := false) MP hPtLe hP hSpqr S ansPred hPredShort
    hNoAb hSessQB
end HonestCoupling

end FlatCliSessionPublic
end
end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
