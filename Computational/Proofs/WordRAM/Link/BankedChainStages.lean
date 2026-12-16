/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import AdvSub, AmbEnv, BankGeom, StageInMode, PassAInMode, rChain appear in public signatures
public import Computational.Proofs.WordRAM.Link.RelocCallUnit2 -- proof-setup: allow-public-import relocCallUnit2, relocCallDispPC2 appear in public signatures
public import Computational.Specifications.Session.AbstractInSec -- proof-setup: allow-public-import sessionTimeH appears in step12_witness_regimeA and step12_witness_regimeB
import Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import ProofLib.Solvers

/-!
# Inductive Banked Coroutine Stage Wrappers (`BankedChainStages`)

Untrusted companion module to `BankedChainStep` (`0` `ReductionDsl/` or `Proofs/WordRAM/Session/`
imports; `std3` axioms only) providing:

1. **§1. `< immCapC` (`2 ^ 192`) `relocCallUnit` Instruction-Bit Bound & Phase Support Helpers:**
   proves `relocCallUnit_instrSum_le_immCapC` (`≤ 2085 * ramProgramBits p₀ + 1000` for all PCs
   `< 2 ^ 192`, supporting both Regime A `w = 64` and Regime B `w = 192, n = 2 ^ 130` with zero
   `< 2 ^ 64` PC ceiling), `relocCallUnit_length_eq_zero`, and `stageQBufOK` / `RAMPhaseHaltsStepAt`
   support-extraction lemmas.
2. **§2. Stage Query Router, Upward `.inr gq` Bridge, & Universal `stagePhase_exec_foldQB`:**
   `stagePhaseRouterCode`, `stageRawQBridgeAndRetCode`, and a single shared phase runner
   `stagePhase_exec_foldQB` stepping any relocated phase `p₀` at `(stageBank w j, embStage j hr₀)`
   against CPS `foldSub` while preserving `GlobalStateInv`, `parentInv`, and `IsSavedBelow j.val` /
   `IsSavedMemBelow w slotWords j.val` (zero-copy suspension of inner stages `< j`!).
3. **§3. Inductive 1-Stage Wrapper (`step1AdvSub`):**
   wraps any 1-stage `OracleRAMTransducer` (`R.r ≤ 256`) at stage `j : Fin 8`, producing an `AdvSub`
   at `depth = j.val + 1` computing `AE.liftComp G_out (liftEval1 R w RAMMacros.none ws A_prim (x _) qFuel)`
   with `numCallers = sub.numCallers + 3`.
4. **§4. Inductive 2-Stage Wrapper (`step2AdvSub`):**
   wraps any 2-stage `TwoStageRAMTransducer` (`R.r ≤ 256`, `Ch = Unit, In₂ = Unit`) at stage `j : Fin 8`
   with zero-copy pause/resume via `sMode j` (`0 = pre`, `1 = post`), producing an `AdvSub` at
   `depth = j.val + 1` computing `AE.liftComp G_out (liftEval2 R w RAMMacros.none ws A_prim (x _) qFuel₁ qFuel₂)`
   with `numCallers = sub.numCallers + 6`.
5. **§5. Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Satisfiability Witnesses.**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.BankedChainStages

open Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics (regUpdate_self)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_branch_true ramExec_straight_jump ramExec_straight_jump_noMem
  ramExec_straight_noMem ramLoad_eq_fields straightData straightData_mem_of_no_store
  straightData_regs_of_not_mem straightOk straightTouched straightWrittenRegs)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked (bankSz_pos globalStateInv_of_frame
  globalStateInv_of_mem_eq globalStateInv_of_regs_mem globalStateInv_of_single_fR
  isSavedAbove_ne_of_val isSavedMemAbove_not_slot isSavedMemAbove_not_stageBank memFits_writeWords
  memFits_writeWords_len_packBits memFits_writeWords_packBits outBank_bound_of_ico
  sar_aptr_alen_optr_srcb slotBase_add_fits slotBase_disj slotBase_end slotBase_fits slotBase_ge
  stageBank_add_fits stageBank_end stageBank_fits writeWords_stageBank_eq writeWords_zero_congr)

open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAt GameWireCodec
  LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMTransducerMid
  RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec WireCodec ansBudgetSum bitsToNat capQ decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma linkOverhead natFieldBits natToBits
  nativeWire packBits ramCanonQueriesWhere ramComposeD ramInstrBits ramInstrPreCost ramLinkFactor
  ramLoad ramProgramBits ramQueryIOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin
  ramTime ramTime0 ramTimeK restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel
  supportAnsAt unifBridge unpackWords wordBits wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  binTreeAux_length_le isQueryBoundP_mono_nat liftPred natFieldBits_le_of_lt_pow
  natFieldBits_mono natToBits_length_mono ramExec ramExec_step ramRunPhase_eq_ramExec
  ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec RAMDataFits
  ShortAnsNonemptyAt StreamAppendRegs ValidCapTarget capLeafCode capReg capReg_ne_fA capReg_ne_fR
  capReg_ne_sys clsPredOne clsPredTwoSum concatPackToACode concatPackToACode_exec
  concatPackToACode_length constBootHeader constBootHeader_exec constBootHeader_length
  copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_copy exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg leafBitTag linkRegs modeNumClasses modeSpec_one modeSpec_twoSum
  natFieldBits_pos_two not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys
  packBits_length packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep
  ramDataFits_ramStepWithin ramInstrBits_ge_six ramLoadAtBankCode ramLoadAtBankCode_exec
  ramLoadAtBankCode_length regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2
  regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_bank_eq unpackWords_congr unpackWords_getElem unpackWords_length writeWords_bank_eq
  writeWords_cons writeWords_in writeWords_nil writeWords_out wordsFor_ge wordsFor_le wordsFor_le_self
  wordsFor_mono wordsFor_of_mod_ne wordsFor_succ wordsFor_zero)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt AllQueriesFitShortAt
  CoupPure InstrAllowed ProgAllowed advDispBasePC advDispFuel advDispFuel_le_of_lt_pow
  advDispLeaves advHaltSitesAux advQuerySitesAux adv_step_classify_at
  allQueriesFitShortAt_of_allQueriesFit compileAdvBodyAux compileAdvBodyAux_length compileAdvUnit
  compileAdvUnit_length_le compileAdvUnit_progAllowed compileHaltStub compileHaltStubs
  compileHaltStubs_length compileQueryStub compileQueryStubsAux compileQueryStubsAux_length
  coupPure_simulateQ_of_ansAt eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left exec_advHaltStub exec_advQueryStub le_two_pow_advDispFuel mapCond
  np_ramRunHaltsAt_iff progAllowed_append progAllowed_cons progAllowed_nil
  ramCanonQueriesAt_at_query ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand
  ramLoadAtBankCode_progAllowed streamAppendCode_progAllowed unpackWords_writeWords_packBits
  writeConstWordsCode writeConstWordsCode_exec writeConstWordsCode_length
  writeConstWordsCode_progAllowed zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (RelocCallStepOutcome callDispLeaves
  callInstrLen callInstrLen_le_three callOff callOff_le_sum callOff_zero compileCallBodyAux
  compileCallBodyAux_length compileCallHStub compileCallHStubsAux compileCallHStubsAux_length
  compileCallInstr compileCallInstr_length compileCallQStub compileCallQStubsAux
  compileCallQStubsAux_length
  extractBoolBitCode extractBoolBitCode_exec extractBoolBitCode_length
  extractBoolBitCode_progAllowed halts_and_eqOnAnsAt_of_coup hubFlipTagEntryPC
  hubLiftInrRawEntryPC hubPassEntryPC hubRetTreePC hubStripFalseEntryPC idxTableCode
  idxTableCode_exec idxTableCode_length idxTableCode_progAllowed liftCoin1 liftCoin2
  liftCoinHandleLoop liftCoinStage1Loop liftEval1 liftEval2 liftHandleLoop liftPrimInrAdv
  liftPrimInrCoin liftStage1Loop loadBoolAtBankCode loadBoolAtBankCode_exec
  loadBoolAtBankCode_length loadBoolAtBankCode_progAllowed packBits_singleton_bool
  primHubTailCode primHubTailCode_length primHubTailCode_progAllowed qRouter2Code
  qRouter2Code_exec qRouter2Code_length qRouter2Code_progAllowed ramLoadCtxCode
  ramLoadCtxCode_exec ramLoadCtxCode_length ramLoadCtxCode_progAllowed regHubCaller
  regHubSaveOut regHubWrap relocCallDispPC relocCallDisp_exec relocCallUnit
  relocCallUnit_length_le relocCallUnit_length_le_linear relocCallUnit_progAllowed
  relocCall_step_classify shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff simPrimAdv simPrimCoin
  simulateQ_liftPrimInrAdv_comm simulateQ_simPrimAdv_liftEval1
  simulateQ_simPrimAdv_liftEval2 simulateQ_simPrimCoin_liftCoin1 simulateQ_simPrimCoin_liftCoin2
  singleHub_isQueryBoundP_one singleHub_isQueryBoundP_twoSum_inl
  singleHub_isQueryBoundP_twoSum_inr sum_callInstrLen_le wordShiftLeft1Code
  wordShiftLeft1Code_exec wordShiftLeft1Code_length wordShiftLeft1Code_progAllowed
  wordShiftRight1PackCode wordShiftRight1PackCode_exec wordShiftRight1PackCode_length
  wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_flipTag hubExec_liftInrRaw hubExec_pass hubExec_stripFalse isHubSavedReg_fA
  isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regRetIdx regSmall_cap regSmall_fR
  regSmall_sys unpackWords_update_out writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (AllGameQueriesShortAt BankGeom
  GlobalStateInv InitBelow InstrSmallC IsSavedAbove IsSavedMemAbove PrimEnv ProgSmallC
  advQBridgeAndRetCode advQBridgeAndRetCode_length advQBridgeAndRetCode_progAllowed
  advQBridgeAndRetCode_progSmallC advQSaveSlot allGameQueriesShortAt_liftGameToPrim bankSz
  concatPackToACode_progSmallC constBootHeader_progSmallC copyWordsCode_progSmallC ctxSlotAddr
  embStage embStage_injective eqOnAnsAt_liftGameToPrim extractBoolBitCode_progSmallC foldSub
  hrChain hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC immCapC isHubSavedReg_of_isSavedAbove
  isSavedAbove_mono isSavedAbove_ne_embStage isSavedAbove_ne_fA isSavedAbove_ne_low_fR
  isSavedAbove_ne_sys_work isSavedMemAbove_mono isSavedMemAbove_not_hub liftGameToPrim
  loadBoolAtBankCode_progSmallC primEnv_l2Adv primEnv_l2Coin primEnv_l3Adv primEnv_l3Coin
  primHubTailCode_progSmallC progSmallC_append qRouter2Code_progSmallC queryDispatchCode_progSmallC
  rChain ramInstrBits_le_of_instrSmallC ramInstrBits_sum_le_of_progSmallC
  ramLoadAtBankCode_progSmallC ramLoadCtxCode_progSmallC regAdvSaveOut regAdvSaveQLen
  regAdvSaveRet regChainInLen regSmall_fR_chain sBit sFuel1 sFuel2 sGQSlot sMode
  sRawQSlot sSaveOut sSavePh sSaveQLen sSaveRet simulateQ_simPrimAdv_liftGameToPrim slotBase
  stageBank streamAppendCode_progSmallC wordShiftLeft1Code_progSmallC
  wordShiftRight1PackCode_progSmallC writeConstWordsCode_progSmallC zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AdvSub AmbEnv CoupPureQB PassAInMode
  PrimEnvQB StageInFits StageInMode foldSub_bind foldSub_pure isHubSavedReg_of_isSavedBelow
  isSavedBelow_mono isSavedBelow_ne_cap isSavedBelow_ne_embStage isSavedBelow_ne_high_fR
  isSavedBelow_ne_sys isSavedMemBelow_mono isSavedMemBelow_not_highSlot isSavedMemBelow_not_hub
  isSavedMemBelow_not_stageBank IsSavedBelow IsSavedMemBelow passAInCode passAInCode_exec
  passAInCode_progAllowed passAInCode_progSmallC passAInStepBound
  stageInBits stageInCode stageInCode_exec stageInCode_progAllowed stageInCode_progSmallC
  stageInStepBound stageScratchSlot upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callInstrLen2 callOff2 callOff2_zero
  compileCallBodyAux2_length relocCall2_step_classify relocCallDisp2_exec relocCallDispPC2
  relocCallUnit2 relocCallUnit2_instrSum_le_len_immCapC relocCallUnit2_length_eq_zero
  relocCallUnit2_progAllowed sum_callInstrLen2_le)

local notation:max "CReg " rA:arg => Fin (linkRegs rChain rA)
local notation:max "CProg " rA:arg => RAMProgram (linkRegs rChain rA)
local notation:max "CCfg " rA:arg => RAMCfg (linkRegs rChain rA)
local notation:max "CAllow " rA:arg =>
  (fun rg : Fin (linkRegs rChain rA) => !isProtectedCapReg rg)
local notation:max "BitPair " S:arg => BitCodec (Sigma (OracleSpec.Range S))
local notation:max "OComp " sp:arg => OracleComp (unifSpec + sp)
local notation:max "OCompAns " sp:arg b:arg => OracleComp (unifSpec + specAnsAt sp b)
local notation:max "SimAns " sp:arg b:arg => simulateQ (restrictAnsAt (spec := sp) b)
local notation:max "SimExec " sp:arg b:arg w:arg p:arg mt:arg c:arg =>
  simulateQ (restrictAnsAt (spec := sp) b) (ramExec (spec := sp) w p mt c)
local notation:max "CoupQB " clsP:arg R:arg =>
  CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) R
local notation:max "OQ " sp:arg q:arg =>
  (OracleSpec.query (spec := unifSpec + sp) q : OComp sp _)
local notation:max "LOQ " sp:arg q:arg =>
  (liftM (OracleSpec.query (spec := unifSpec + sp) q) : OComp sp _)
local notation:max "LOQA " sp:arg b:arg q:arg =>
  (liftM (OracleSpec.query (spec := unifSpec + specAnsAt sp b) q) : OCompAns sp b _)

local syntax "StepGFn(" term "," term "," term "," term "," term "," term ")" : term
local macro_rules
  | `(StepGFn($G, $aG, $sO, $aO, $σ, $β)) =>
      `((gq : ($G).Domain) → $σ →
          (({ a : ($G).Range gq // ShortAnsAt $G $aG gq a } → $σ → OCompAns $sO $aO $β) →
            OCompAns $sO $aO $β))

/-! ## §1. `< immCapC` (`2 ^ 192`) `relocCallUnit` Instruction-Bit Bound & Phase Support Helpers -/

section RelocBitsAndPhaseSupport

private theorem progAt_of_eq {r : ℕ} {p seg : RAMProgram r} {a : ℕ}
    (h : ProgAt p a seg) (b : ℕ) (hab : a = b) : ProgAt p b seg := hab ▸ h

/-- `binTreeAux` length depends only on `fuel` and `leaves.length`. -/
theorem binTreeAux_length_of_eq_len {r : ℕ} (regRet regTmp regVal : Fin r)
    (fuel idx₁ base₁ idx₂ base₂ : ℕ) (ls₁ ls₂ : List (Fin r × ℕ))
    (hLen : ls₁.length = ls₂.length) :
    (binTreeAux regRet regTmp regVal fuel idx₁ base₁ ls₁).length =
      (binTreeAux regRet regTmp regVal fuel idx₂ base₂ ls₂).length :=
  RelocCallUnit2.binTreeAux_length_of_eq_len regRet regTmp regVal fuel idx₁ base₁ idx₂ base₂ ls₁ ls₂ hLen

/-- `relocCallUnit` length is independent of `bankBase`, `bankSize`, `basePC`, `qCallPC`, `exitPC`, `faultPC`. -/
theorem relocCallUnit_length_eq_zero {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).length =
      (relocCallUnit (r_A := r_A) emb 0 0 0 0 0 0 p).length := by
  dsimp only [relocCallUnit]
  simp only [List.length_append, compileCallBodyAux_length, compileCallQStubsAux_length,
    compileCallHStubsAux_length]
  have hBT := binTreeAux_length_of_eq_len (r := linkRegs r_R r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length)
    0 (basePC + (p.map callInstrLen).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length)
    0 (0 + (p.map callInstrLen).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length)
    (callDispLeaves emb basePC p (advQuerySitesAux 0 p))
    (callDispLeaves emb 0 p (advQuerySitesAux 0 p)) (by simp [callDispLeaves])
  omega

/-- **`< immCapC` (`2 ^ 192`) instruction-bit bound for `relocCallUnit`.** -/
theorem relocCallUnit_instrSum_le_len_immCapC {r₀ r_A : ℕ} (emb : Fin r₀ → Fin rChain)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC
      faultPC p).length < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      ramProgramBits p + 10000 * p.length + 1000 := by
  let qStubsBase := basePC + (p.map callInstrLen).sum + 1
  let hStubsBase := qStubsBase + 11 * (advQuerySitesAux 0 p).length
  have hBodyLe : basePC + (p.map callInstrLen).sum < immCapC := by
    simp only [relocCallUnit, List.length_append, compileCallBodyAux_length] at hEnd; omega
  have hSafeT : ∀ t, (if t < p.length then basePC + callOff p t else faultPC) < immCapC := fun t => by
    have := callOff_le_sum p t; cond_solve!
  refine AutoLinkNativeRelocCall.relocCallUnit_instrSum_gen emb bankBase bankSize basePC qCallPC
    exitPC faultPC p callInstrLen
    (compileCallInstr (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p)
    (compileCallBodyAux (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p)
    (callDispLeaves (r_A := r_A) emb basePC p (advQuerySitesAux 0 p)) _
    hBank hBankSz hEnd hQC hEx hFl rfl (compileCallBodyAux_length _ _ _ _ _ _ _ _ _ _)
    (fun _ _ => rfl) (fun _ _ instr rest => by cases instr <;> rfl)
    (fun qOrd hOrd instr hQ hH => by
      cases instr with
      | const d v =>
          have hR := regSmall_fR_chain (r_A := r_A) (emb d)
          simp only [RegSmall, decide_eq_true_eq] at hR
          have hd : natFieldBits (fR (r_A := r_A) (emb d)).val ≤ 26 :=
            le_trans (natFieldBits_le_of_lt_pow hR) (by decide)
          simp only [compileCallInstr, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      | branch cnd t =>
          refine le_trans (ramInstrBits_sum_le_of_progSmallC ?_) ?_
          · cases cnd <;> simp [ProgSmallC, compileCallInstr, mapCond, InstrSmallC, regSmall_fR_chain, hSafeT t]
          · rw [compileCallInstr_length]; dsimp only [callInstrLen]; omega
      | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | rand _ _ | «macro» _ _ _ _ _ | query _ _ _ _ | halt _ _ =>
          refine le_trans (ramInstrBits_sum_le_of_progSmallC ?_) ?_
          · simp [ProgSmallC, compileCallInstr, InstrSmallC, regSmall_sys, regSmall_fR_chain,
              hBank, hFl, hSafeT, qStubsBase, hStubsBase, hQ, hH]
          · rw [compileCallInstr_length]; dsimp only [callInstrLen]; omega)
    (by simp [callDispLeaves])
    (fun l hl => by
      obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hl
      exact ⟨regSmall_fR_chain _, by dsimp only; have := callOff_le_sum p (pc + 1); omega⟩)

/-- From `wordsFor w m + 1 ≤ T₀`, `T₀ ≤ bank`, and `w * T₀ < 2 ^ w` (`2 ≤ w`), both `Fits w (m + 1)`
and `wordsFor w (m + 1) ≤ bank` hold unconditionally. -/
theorem fits_succ_and_wordsFor_succ_of_wordsFor_lt {w m T₀ bank : ℕ}
    (hw : 2 ≤ w) (hTBank : T₀ ≤ bank) (hwT : w * T₀ < 2 ^ w)
    (hWF : wordsFor w m + 1 ≤ T₀) :
    Fits w (m + 1) ∧ wordsFor w (m + 1) ≤ bank := by
  have hw0 : 0 < w := by omega
  have hWS := wordsFor_succ hw0 m
  have hmLe : m ≤ w * wordsFor w m := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      have := Nat.div_add_mod (m + w - 1) w; have := Nat.mod_lt (m + w - 1) hw0; omega
  have hMulLe : w * wordsFor w m + w ≤ w * T₀ := by
    have : w * (wordsFor w m + 1) ≤ w * T₀ := by bound_solve
    have : w * (wordsFor w m + 1) = w * wordsFor w m + w := by nat_ring
    omega
  exact ⟨by unfold Fits; omega, by have := wordsFor_ge hw0 m; omega⟩

/-- Canonical query-buffer predicate for an intermediate stage over `Prim + G_out`. -/
@[expose] def stageQBufOKWhere {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec G_out.Domain] (n_out : ℕ)
    (qPredOut : G_out.Domain → Prop) (rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ => ∃ pq' : Prim.Domain, bs = false :: BitCodec.encode pq'
  | _ => rawLen ≤ n_out + 1 ∧ ∃ gq' : G_out.Domain, qPredOut gq' ∧ bs = true :: BitCodec.encode gq'

@[expose] def stageQBufOK {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec G_out.Domain] (n_out : ℕ)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ => ∃ pq' : Prim.Domain, bs = false :: BitCodec.encode pq'
  | _ => rawLen ≤ n_out + 1 ∧ ∃ gq' : G_out.Domain, bs = true :: BitCodec.encode gq'

section StageQBufAndHalts

variable {ιP ιG : Type} {Prim : OracleSpec ιP} {G_out : OracleSpec ιG}
  [BitCodec Prim.Domain] [BitCodec G_out.Domain]

theorem stageQBufOKWhere_true_iff {n_out rawLen : ℕ} {bs : List Bool} :
    stageQBufOKWhere Prim G_out n_out (fun _ => True) rawLen bs ↔
      stageQBufOK Prim G_out n_out rawLen bs := by
  rcases bs with _ | ⟨_ | _, _⟩ <;> simp [stageQBufOKWhere, stageQBufOK]

theorem decode_inl_of_stageQBufOKWhere (hLawPrim : LawfulBitCodec Prim.Domain)
    {n_out rawLen : ℕ} {qPredOut : G_out.Domain → Prop} {bs rem : List Bool} {pq : Prim.Domain}
    (hRaw : bs.length = rawLen) (hQB : stageQBufOKWhere Prim G_out n_out qPredOut rawLen bs)
    (hDec : BitCodec.decode (α := (Prim + G_out).Domain) bs = some (.inl pq, rem)) :
    bs = false :: BitCodec.encode pq ∧ rem = [] ∧ rawLen = (BitCodec.encode pq).length + 1 := by
  rcases bs with _ | ⟨_ | _, tl⟩
  · simp [BitCodec.decode] at hDec
  · obtain ⟨pq', hEq⟩ := hQB; injection hEq with _ hTl; subst hTl
    have hDE : BitCodec.decode (α := Prim.Domain) (BitCodec.encode pq') = some (pq', []) := by
      simpa using hLawPrim pq' []
    change Option.map _ (BitCodec.decode (BitCodec.encode pq')) = _ at hDec
    rw [hDE] at hDec; simp at hDec; rcases hDec with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, by simpa using hRaw.symm⟩
  · change Option.map (fun p : G_out.Domain × List Bool => (Sum.inr p.1, p.2)) _ = _ at hDec
    simp at hDec

theorem decode_inr_of_stageQBufOKWhere (hLaw : LawfulBitCodec G_out.Domain)
    {n_out rawLen : ℕ} {qPredOut : G_out.Domain → Prop} {bs rem : List Bool} {gq : G_out.Domain}
    (hRaw : bs.length = rawLen) (hQB : stageQBufOKWhere Prim G_out n_out qPredOut rawLen bs)
    (hDec : BitCodec.decode (α := (Prim + G_out).Domain) bs = some (.inr gq, rem)) :
    bs = true :: BitCodec.encode gq ∧ rem = [] ∧ (BitCodec.encode gq).length ≤ n_out ∧ qPredOut gq := by
  rcases bs with _ | ⟨_ | _, tl⟩
  · simp [BitCodec.decode] at hDec
  · change Option.map (fun p : Prim.Domain × List Bool => (Sum.inl p.1, p.2)) _ = _ at hDec
    simp at hDec
  · obtain ⟨hLenLe, gq', hPG, hEq⟩ := hQB; injection hEq with _ hTl; subst hTl
    have hDE : BitCodec.decode (α := G_out.Domain) (BitCodec.encode gq') = some (gq', []) := by
      simpa using hLaw gq' []
    change Option.map _ (BitCodec.decode (BitCodec.encode gq')) = _ at hDec
    rw [hDE] at hDec; simp at hDec; rcases hDec with ⟨rfl, rfl⟩
    simp only [List.length_cons] at hRaw; exact ⟨rfl, rfl, by omega, hPG⟩

end StageQBufAndHalts

section HaltsSupportHelpers

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]

private theorem halt_out_fits_of_ramStepWithin {r w maxTime : ℕ} {p : RAMProgram r}
    {c c₁ : RAMCfg r} {out : List Bool} (hw0 : 0 < w) (hFits : RAMDataFits w c.data)
    (hst : RAMStep.halt out c₁ ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    Fits w out.length := by
  unfold ramStepWithin at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst
  · simp only [hp] at hst; split_ifs at hst; swap; · simp at hst
    obtain ⟨s, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hst
    cases s with
    | next _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
    | fault => simp at hs1
    | halt out' c' =>
        dsimp only at hs1; split_ifs at hs1; swap; · simp at hs1
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs1
        rcases hs1 with ⟨rfl, rfl⟩; unfold ramStep at hs0; rw [hp] at hs0
        cases instr with
        | halt ptr len =>
            dsimp only at hs0; split_ifs at hs0; swap; · simp at hs0
            simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs0
            rcases hs0 with ⟨rfl, _⟩; rw [unpackWords_length hw0]; exact hFits.1 len
        | rand _ _ =>
            obtain ⟨_, _, h⟩ := (mem_support_bind_iff _ _ _).1 hs0
            dsimp only at h; split_ifs at h <;> simp at h
        | query _ _ _ _ =>
            dsimp only at hs0; split_ifs at hs0; swap; · simp at hs0
            split at hs0
            · simp at hs0
            · obtain ⟨_, _, h⟩ := (mem_support_bind_iff _ _ _).1 hs0; split_ifs at h <;> simp at h
        | _ => dsimp only at hs0; (try split_ifs at hs0); all_goals simp [RAMMacros.none] at hs0

private theorem ramRunHaltsAt_time_lt {r w T Q S fuel : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {c : RAMCfg r} (hH : ramRunHaltsAt spec w p T Q S ansB memOK post (fuel + 1) c) : c.time < T := by
  obtain ⟨hcT, _, _, _, _, hStep⟩ := hH; by_contra hNLt; apply hStep .fault; unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | ins
  · simp [supportAnsAt]
  · have : 1 ≤ ramInstrPreCost w RAMMacros.none ins c.data.regs := by
      cases ins <;> (dsimp [ramInstrPreCost]; omega)
    simp [show ¬ (c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T) by omega, supportAnsAt]

private theorem ramRunHaltsAt_out_fits {r w T Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} (hw0 : 0 < w) :
    ∀ {fuel : ℕ} {c : RAMCfg r}, RAMDataFits w c.data →
      ramRunHaltsAt spec w p T Q S ansB memOK post fuel c →
      ramRunHaltsAt spec w p T Q S ansB memOK (fun out snap => Fits w out.length ∧ post out snap) fuel c
  | 0, _, _, hH => False.elim hH
  | fuel + 1, c, hFits, ⟨hcT, hcQ, hcS, hTc, hUnif, hStep⟩ =>
      ⟨hcT, hcQ, hcS, hTc, hUnif, fun st hst => by
        have hSupp := supportAnsAt_subset_support ansB _ hst; have hNext := hStep st hst
        cases st with
        | fault => exact False.elim hNext
        | halt out _ => exact ⟨hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1,
            halt_out_fits_of_ramStepWithin hw0 hFits hSupp, hNext.2.2.2.2⟩
        | next c' => exact ramRunHaltsAt_out_fits hw0 ((ramDataFits_ramStepWithin hFits hSupp).1 c' rfl) hNext⟩

/-- Every outcome in `support (SimExec spec ansB w p T c)` of a `ramRunHaltsAt`-certified `c`
is `some (out, c_end)` satisfying `post out ⟨c_end.data, c_end.touched⟩`. -/
theorem support_restrictAnsAt_ramExec_of_halts {r w T Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r}, ramRunHaltsAt spec w p T Q S ansB memOK post fuel c →
      ∀ o ∈ support (SimExec spec ansB w p T c),
        ∃ out c_end, o = some (out, c_end) ∧ post out ⟨c_end.data, c_end.touched⟩
  | 0, _, hH => False.elim hH
  | fuel + 1, c, hH => fun o ho => by
      rw [ramExec_step w p T c (ramRunHaltsAt_time_lt hH), simulateQ_bind, mem_support_bind_iff] at ho
      obtain ⟨st, hst, ho'⟩ := ho; have hNext := hH.2.2.2.2.2 st hst
      cases st with
      | fault => exact False.elim hNext
      | halt out c_end =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'
          exact ⟨out, c_end, ho', hNext.2.2.2.2⟩
      | next c' => exact support_restrictAnsAt_ramExec_of_halts hNext o ho'

/-- Every `(out, snap')` in the `supportAnsAt` support of `evalRAMPhase` satisfies `post out snap'`
whenever `RAMPhaseHaltsStepAt` holds. -/
theorem support_restrictAnsAt_evalRAMPhase_of_halts {r w T Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hHalts : RAMPhaseHaltsStepAt spec w p T Q S ansB memOK post snap bs) :
    ∀ res ∈ support (SimAns spec ansB (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)),
      post res.1 res.2 := by
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts; intro res hMem
  change res ∈ support (SimAns spec ansB (ramRunPhase w RAMMacros.none p T snap bs >>= _)) at hMem
  rw [ramRunPhase_eq_ramExec, hLoad, simulateQ_bind, mem_support_bind_iff] at hMem
  obtain ⟨o, ho, hPost⟩ := hMem
  obtain ⟨out, c_end, rfl, hP⟩ := support_restrictAnsAt_ramExec_of_halts hH₀ o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost
  subst hPost; exact hP

end HaltsSupportHelpers

/-- Game-query domain-predicate and bit-length bound along `ShortAnsAt (Prim + G)` branches. -/
@[expose] def AllGameQueriesShortWhere {ιP ιG : Type} (Prim : OracleSpec ιP) (G : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G.Domain] [BitPair G]
    (bPrim : Prim.Domain → ℕ) (ansG : G.Domain → ℕ) (n_G : ℕ)
    (qPred : G.Domain → Prop) {α : Type} (oa : OComp (Prim + G) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr (.inl pq) => ∀ a, ShortAnsAt Prim bPrim pq a → r a
      | .inr (.inr gq) =>
          qPred gq ∧ (BitCodec.encode gq).length ≤ n_G ∧ ∀ a, ShortAnsAt G ansG gq a → r a)
    oa

section ShortWhereHelpers

variable {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G.Domain] [BitPair G]

theorem allGameQueriesShortWhere_true_iff {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
    {n_G : ℕ} {α : Type} {oa : OComp (Prim + G) α} :
    AllGameQueriesShortWhere Prim G bPrim ansG n_G (fun _ => True) oa ↔
      AllGameQueriesShortAt Prim G bPrim ansG n_G oa := by
  induction oa with
  | pure _ => simp [AllGameQueriesShortWhere, AllGameQueriesShortAt]
  | queryBind q mx ih =>
      rcases q with u | (pq | gq)
      · exact forall_congr' fun r => ih r
      · exact forall_congr' fun a => imp_congr_right fun _ => ih a
      · change (True ∧ _ ∧ _) ↔ (_ ∧ _); rw [true_and]
        exact and_congr_right' (forall_congr' fun a => imp_congr_right fun _ => ih a)

theorem allGameQueriesShortWhere_bind {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
    {n_G : ℕ} {qPred : G.Domain → Prop} {α β : Type}
    {oa : OComp (Prim + G) α} {f : α → OComp (Prim + G) β}
    (h1 : AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred oa)
    (h2 : ∀ x ∈ support (SimAns (Prim + G) (ansBudgetSum bPrim ansG) oa),
      AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred (f x)) :
    AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact h2 x (by simp)
  | query_bind q mx ih =>
      rw [bind_assoc]; rcases q with u | (pq | gq)
      · exact fun v => ih v (h1 v) fun x hx => h2 x (by
          rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], hx⟩)
      · exact fun a ha => ih a (h1 a ha) fun x hx => h2 x (by
          rw [simulateQ_bind, mem_support_bind_iff]; refine ⟨a, ?_, hx⟩
          change a ∈ support (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG) (.inr (.inl pq)))
          simp only [restrictAnsAt, support_map, Set.mem_image]
          exact ⟨⟨a, (shortAnsAt_sum_inl_iff bPrim ansG pq a).2 ha⟩, by simp, rfl⟩)
      · exact ⟨h1.1, h1.2.1, fun a ha => ih a (h1.2.2 a ha) fun x hx => h2 x (by
          rw [simulateQ_bind, mem_support_bind_iff]; refine ⟨a, ?_, hx⟩
          change a ∈ support (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG) (.inr (.inr gq)))
          simp only [restrictAnsAt, support_map, Set.mem_image]
          exact ⟨⟨a, (shortAnsAt_sum_inr_iff bPrim ansG gq a).2 ha⟩, by simp, rfl⟩)⟩

end ShortWhereHelpers

theorem allGameQueriesShortWhere_liftPrimInrAdv {ιB ιP ιW : Type}
    (Base : OracleSpec ιB) (Prim : OracleSpec ιP) (W : OracleSpec ιW)
    [BitCodec Base.Domain] [BitPair Base] [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec W.Domain] [BitPair W]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ)
    {ansW : W.Domain → ℕ} {n_W : ℕ} {qPred : W.Domain → Prop} {α : Type}
    {X : OComp (Prim + W) α} (h : AllGameQueriesShortWhere Prim W bPrim ansW n_W qPred X) :
    AllGameQueriesShortWhere (Base + Prim) W (ansBudgetSum bBase bPrim) ansW n_W qPred
      (simulateQ (liftPrimInrAdv Base Prim W) X) := by
  induction X with
  | pure _ => trivial
  | queryBind q mx ih =>
      rcases q with u | (pq | wq)
      · exact fun r => ih r (h r)
      · exact fun a ha => ih a (h a ((shortAnsAt_sum_inr_iff bBase bPrim pq a).1 ha))
      · exact ⟨h.1, h.2.1, fun a ha => ih a (h.2.2 a ha)⟩

/-- `AllGameQueriesShortWhere` holds on `evalRAMPhase` whenever `RAMPhaseHaltsStepAt` and
`RAMPhaseCanonQueriesWhere ... (stageQBufOKWhere Prim G_out n_out qPredOut)` hold (`0 < w`). -/
theorem allGameQueriesShortWhere_evalRAMPhase_of_halts_canon {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G_out : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G_out.Domain] [BitPair G_out]
    (hLaw : LawfulBitCodec G_out.Domain) {r w T Q S n_out : ℕ}
    {qPredOut : G_out.Domain → Prop} {p : RAMProgram r}
    {bPrim : Prim.Domain → ℕ} {ansG : G_out.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} (hw0 : 0 < w)
    (hHalts : RAMPhaseHaltsStepAt (Prim + G_out) w p T Q S (ansBudgetSum bPrim ansG) memOK post snap bs)
    (hCanon : RAMPhaseCanonQueriesWhere (Prim + G_out) w
      (stageQBufOKWhere Prim G_out n_out qPredOut) p T (ansBudgetSum bPrim ansG) snap bs) :
    AllGameQueriesShortWhere Prim G_out bPrim ansG n_out qPredOut
      (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none p T snap bs) := by
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  suffices hExec : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt (Prim + G_out) w p T Q S (ansBudgetSum bPrim ansG) memOK post fuel c →
      ramCanonQueriesWhere (Prim + G_out) w (stageQBufOKWhere Prim G_out n_out qPredOut)
        p T (ansBudgetSum bPrim ansG) fuel c →
      AllGameQueriesShortWhere Prim G_out bPrim ansG n_out qPredOut
        (ramExec (spec := Prim + G_out) w p T c) by
    change AllGameQueriesShortWhere Prim G_out bPrim ansG n_out qPredOut
      (ramRunPhase w RAMMacros.none p T snap bs >>= _)
    rw [ramRunPhase_eq_ramExec, hLoad]
    exact allGameQueriesShortWhere_bind (hExec T c₀ hH₀ (hCanon c₀ hLoad)) fun o _ => by cases o <;> trivial
  intro fuel; induction fuel with
  | zero => intro _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c hH ⟨hCHere, hCNext⟩
      rw [ramExec_step w p T c (ramRunHaltsAt_time_lt hH)]
      have hStepShort : AllGameQueriesShortWhere Prim G_out bPrim ansG n_out qPredOut
          (ramStepWithin (spec := Prim + G_out) w RAMMacros.none T p c) := by
        unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | ins
        · trivial
        · dsimp only; split_ifs with hPre; swap; · trivial
          refine allGameQueriesShortWhere_bind ?_ (fun s _ => by cases s <;> (dsimp only; try split_ifs) <;> trivial)
          unfold ramStep; rw [hp]
          cases ins with
          | rand _ _ => exact allGameQueriesShortWhere_bind (fun _ => trivial) (fun _ _ => trivial)
          | query ptr len _ _ =>
              dsimp only; split_ifs; swap; · trivial
              rcases hDec : BitCodec.decode (α := (Prim + G_out).Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  _ | ⟨pq | gq, rem⟩
              · trivial
              · exact allGameQueriesShortWhere_bind (fun _ _ => trivial) (fun _ _ => by split_ifs <;> trivial)
              · rw [hp] at hCHere; simp only [ramInstrPreCost] at hPre
                obtain ⟨_, _, hGQLen, hPG⟩ := decode_inr_of_stageQBufOKWhere hLaw
                  (unpackWords_length hw0 c.data.mem (c.data.regs ptr) (c.data.regs len)) (hCHere (by omega)) hDec
                exact allGameQueriesShortWhere_bind ⟨hPG, hGQLen, fun _ _ => trivial⟩
                  (fun _ _ => by split_ifs <;> trivial)
          | halt _ _ => dsimp only; split_ifs <;> trivial
          | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none, AllGameQueriesShortWhere]
          | _ => dsimp only; trivial
      exact allGameQueriesShortWhere_bind hStepShort fun st hst => by
        have hN := hH.2.2.2.2.2 st hst
        cases st with
        | fault => exact False.elim hN
        | halt _ _ => trivial
        | next c' => exact ih c' hN (hCNext (.next c') hst)

end RelocBitsAndPhaseSupport

/-! ## §2. Stage Query Router, Upward `.inr gq` Bridge, & Universal `stagePhase_exec_foldQB` -/

section StageRouterAndPhaseEngine

/-- `6`-instruction per-phase query router for stage `j : Fin 8`. -/
@[expose] def stagePhaseRouterCode {r_A : ℕ} (j : Fin 8)
    (phIdx callerID midPrimPC rawBridgePC : ℕ) : CProg r_A :=
  [.const (sSavePh j) phIdx] ++
    qRouter2Code (regHubCaller hrChain) callerID midPrimPC rawBridgePC

@[simp] theorem stagePhaseRouterCode_length {r_A : ℕ} (j : Fin 8)
    (phIdx callerID midPrimPC rawBridgePC : ℕ) :
    (stagePhaseRouterCode (r_A := r_A) j phIdx callerID midPrimPC rawBridgePC).length = 6 := rfl

theorem stagePhaseRouterCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (j : Fin 8)
    (phIdx callerID midPrimPC rawBridgePC : ℕ) (hMid : tgtOK midPrimPC) (hRaw : tgtOK rawBridgePC) :
    ProgAllowed (CAllow r_A) tgtOK (stagePhaseRouterCode j phIdx callerID midPrimPC rawBridgePC) := by
  have pPh : isProtectedCapReg (sSavePh (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pHC : (!isProtectedCapReg (regHubCaller (r_A := r_A) hrChain)) = true := by
    simp [regHubCaller, not_isProtectedCapReg_fR]
  exact progAllowed_append (by simp [ProgAllowed, InstrAllowed, pPh])
    (qRouter2Code_progAllowed _ callerID midPrimPC rawBridgePC pHC hMid hRaw)

theorem stagePhaseRouterCode_progSmallC {r_A : ℕ} (j : Fin 8)
    (phIdx callerID midPrimPC rawBridgePC : ℕ) (hPh : phIdx < immCapC) (hID : callerID < immCapC)
    (hMid : midPrimPC < immCapC) (hRaw : rawBridgePC < immCapC) :
    ProgSmallC (stagePhaseRouterCode (r_A := r_A) j phIdx callerID midPrimPC rawBridgePC) := by
  have rsPh : RegSmall (sSavePh (r_A := r_A) j) = true := regSmall_fR_chain _
  exact progSmallC_append (by simp [ProgSmallC, InstrSmallC, rsPh, hPh])
    (qRouter2Code_progSmallC _ callerID midPrimPC rawBridgePC (regSmall_fR_chain _) hID hMid hRaw)

theorem stagePhaseRouterCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime basePC phIdx callerID midPrimPC rawBridgePC : ℕ}
    {p : CProg r_A} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hFitPh : Fits w phIdx) (hFitID : Fits w callerID)
    (hProg : ProgAt p basePC (stagePhaseRouterCode j phIdx callerID midPrimPC rawBridgePC))
    (c : CCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hAPBank : c.data.regs regAPtr < 12 * bankSz w)
    {hd : Bool} {tl : List Bool}
    (hBs : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = hd :: tl)
    (hTime : c.time + 6 ≤ maxTime) :
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = (if hd then rawBridgePC else midPrimPC) ∧
      c'.data.regs (sSavePh j) = phIdx ∧ c'.data.regs (regHubCaller hrChain) = callerID ∧
      (∀ rg : CReg r_A, rg ≠ sSavePh j → rg ≠ regHubCaller hrChain → rg ≠ regTmp1 →
        c'.data.regs rg = c.data.regs rg) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + 6 := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set (sSavePh j) phIdx) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hP0 0 (by simp)) hFitPh (by omega)
  have hAP1 : c₁.data.regs regAPtr = c.data.regs regAPtr := by dsimp only [c₁]; chain_upd
  have hAL1 : c₁.data.regs regALen = c.data.regs regALen := by dsimp only [c₁]; chain_upd
  obtain ⟨c', hs1, hpc', hHC', hFr', hmem', hq', htc', ht'⟩ :=
    qRouter2Code_exec (spec := spec) (maxTime := maxTime) (regHubCaller := regHubCaller hrChain) hw1
      (by chain_ne) (by chain_ne) (by chain_ne) (by chain_ne) hFitID hP1 c₁ rfl
      (by dsimp only [c₁]; chain_upd; exact hGInv.hZero)
      (by dsimp only [c₁]; chain_upd; exact hGInv.hOne)
      (by rw [hAP1, hAL1]; exact hBs) (by dsimp [c₁]; omega)
  have hFrAll : ∀ rg : CReg r_A,
      rg ∉ ([sSavePh j, regHubCaller hrChain, regTmp1] : List _) → c'.data.regs rg = c.data.regs rg := by
    intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rw [hFr' rg hrg.2.1 hrg.2.2]; simp [c₁, RAMData.set, Function.update_of_ne hrg.1]
  have hG' : GlobalStateInv w c' :=
    globalStateInv_of_frame hGInv hFrAll (by chain_not_mem) (by chain_not_mem) (by chain_not_mem)
      (fun _ => by chain_not_mem) (fun a => by rw [hmem']; exact hGInv.hMemFits a) fun a ha => by
        rw [htc', hAP1] at ha
        rcases Finset.mem_insert.1 ha with rfl | ha0
        · omega
        · exact hGInv.hTouched a ha0
  refine ⟨c', hs0.trans hs1, hG', hpc',
    by rw [hFr' (sSavePh j) (by chain_ne) (by chain_ne)]; simp [c₁, RAMData.set], hHC',
    fun rg n1 n2 n3 => hFrAll rg (by simp [n1, n2, n3]), hmem', hq', by dsimp [c₁] at ht'; omega⟩

private theorem copyWordsCode_progAllowed_local {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (rSrc rDst rCnt rOne rIdx rAddr rVal : Fin r) (basePC : ℕ)
    (hIdx : regOK rIdx = true) (hAddr : regOK rAddr = true) (hVal : regOK rVal = true)
    (hT1 : tgtOK (basePC + 1)) (hT8 : tgtOK (basePC + 8)) :
    ProgAllowed regOK tgtOK (copyWordsCode rSrc rDst rCnt rOne rIdx rAddr rVal basePC) := by
  simp [ProgAllowed, copyWordsCode, InstrAllowed, hIdx, hAddr, hVal, hT1, hT8]

private theorem copyWordsMem_eq_writeWords (m : ℕ → ℕ) (src dst : ℕ) (ws : List ℕ)
    (h : ∀ j (hj : j < ws.length), m (src + j) = ws[j]) :
    copyWordsMem m src dst ws.length = writeWords m dst ws := by
  funext x
  by_cases hx : dst ≤ x ∧ x < dst + ws.length
  · have hj : x - dst < ws.length := by omega
    have hW : writeWords m dst ws x = ws[x - dst] := by
      conv_lhs => rw [show x = dst + (x - dst) by omega]
      exact writeWords_in m dst ws (x - dst) hj
    rw [hW]; simp only [copyWordsMem, hx]; exact h (x - dst) hj
  · rw [writeWords_out m dst ws x (by omega)]; simp only [copyWordsMem, hx, ite_false]

private theorem wordsFor_mul_self {w : ℕ} (hw : 0 < w) (q : ℕ) : wordsFor w (q * w) = q := by
  cases q with
  | zero => simp [wordsFor_zero]
  | succ q' =>
      simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
      have hEq : (q' + 1) * w + w - 1 = (w - 1) + (q' + 1) * w := by omega
      rw [hEq, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem div_add_wordsFor_mod_le {w : ℕ} (hw : 0 < w) (n : ℕ) :
    n / w + wordsFor w (n % w) ≤ wordsFor w n := by
  by_cases h0 : n % w = 0
  · rw [h0, wordsFor_zero, Nat.add_zero]; exact wordsFor_ge hw n
  · have hLt := wordsFor_of_mod_ne hw n h0
    have hLe1 : wordsFor w (n % w) ≤ 1 := by
      have h1w : wordsFor w (1 * w) = 1 := wordsFor_mul_self hw 1
      rw [Nat.one_mul] at h1w; rw [← h1w]
      exact wordsFor_mono w (Nat.le_of_lt (Nat.mod_lt n hw))
    omega

private theorem wordsFor_pos_of_pos {w n : ℕ} (hw0 : 0 < w) (hn : 0 < n) : 1 ≤ wordsFor w n := by
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0

private theorem testBit0_of_unpackWords {w : ℕ} (hw0 : 0 < w) (m : ℕ → ℕ) (addr : ℕ)
    {hd : Bool} {tl : List Bool} (hUnp : unpackWords w m addr (tl.length + 1) = hd :: tl) :
    (m addr).testBit 0 = hd := by
  have hG0 := unpackWords_getElem hw0 m addr (tl.length + 1) 0 (by omega)
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod] at hG0
  exact hG0.symm.trans (by simp [hUnp])

private theorem frame_list_subset {α : Type} {rg : α} {xs ys : List α}
    (hSub : ∀ x ∈ xs, x ∈ ys) (hNot : rg ∉ ys) : rg ∉ xs := fun h => hNot (hSub rg h)

private theorem mul_div_le_of_le {a w n : ℕ} (ha : a ≤ w) : a * (n / w) ≤ n :=
  le_trans (by bound_solve) (Nat.mul_div_le n w)

private theorem disj_sys3 {r_A : ℕ} {a b c : CReg r_A}
    (ha : a.val ∈ ([4, 5, 10, 11, 12, 13, 14, 15] : List ℕ))
    (hb : b.val ∈ ([4, 5, 10, 11, 12, 13, 14, 15] : List ℕ))
    (hc : c.val ∈ ([4, 5, 10, 11, 12, 13, 14, 15] : List ℕ)) :
    ∀ x ∈ ([regZero, regOne, regW, regCur, regSrcB, regTmp1, regTmp2, regTmp3] : List (CReg r_A)),
      a ≠ x ∧ b ≠ x ∧ c ≠ x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;>
      (intro h; have := congrArg Fin.val h
       dsimp [regZero, regOne, regW, regCur, regSrcB, regTmp1, regTmp2, regTmp3, sysReg] at this
       omega)

private theorem streamAppendRegs_of_disj {r_A : ℕ} (rSrc rLen rDst : CReg r_A)
    (hDisjSys : ∀ x ∈ ([regZero, regOne, regW, regCur, regSrcB, regTmp1, regTmp2, regTmp3] :
        List (CReg r_A)), rSrc ≠ x ∧ rLen ≠ x ∧ rDst ≠ x) :
    StreamAppendRegs (r := linkRegs rChain r_A)
      rSrc rLen rDst regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
  ⟨by simp [List.nodup_cons, sysReg, Fin.ext_iff], fun x hx hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hm
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hm with h | h | h | h | h <;> exact (hDisjSys _ (by simp)).1 h
    · rcases hm with h | h | h | h | h <;> exact (hDisjSys _ (by simp)).2.1 h
    · rcases hm with h | h | h | h | h <;> exact (hDisjSys _ (by simp)).2.2 h
    · rcases hm with h | h | h | h | h <;> chain_ne
    · rcases hm with h | h | h | h | h <;> chain_ne
    · rcases hm with h | h | h | h | h <;> chain_ne⟩

private theorem fullWords_eq_packBits_take {w : ℕ} (hw : 0 < w)
    (m : ℕ → ℕ) (src : ℕ) (bs : List Bool) (hUnp : unpackWords w m src bs.length = bs)
    (hFits : ∀ j < bs.length / w, m (src + j) < 2 ^ w) :
    ∀ j (hj : j < (packBits w (bs.take (bs.length / w * w))).length),
      m (src + j) = (packBits w (bs.take (bs.length / w * w)))[j] := by
  have hMulLe : bs.length / w * w ≤ bs.length := Nat.div_mul_le_self bs.length w
  let head := bs.take (bs.length / w * w)
  have hHeadLen : head.length = bs.length / w * w := List.length_take_of_le hMulLe
  have hPackHeadLen : (packBits w head).length = bs.length / w := by
    rw [packBits_length hw, hHeadLen, wordsFor_mul_self hw]
  intro j hj; have hjQ : j < bs.length / w := hPackHeadLen ▸ hj
  let mP := writeWords m 0 (packBits w head)
  have hUnpP := unpackWords_writeWords_packBits hw m 0 head
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < w
  · have hIdxHead : j * w + k < head.length := by
      have : (j + 1) * w ≤ bs.length / w * w := by bound_solve
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hIdxBs : j * w + k < bs.length := lt_of_lt_of_le (hHeadLen ▸ hIdxHead) hMulLe
    have hDiv : (j * w + k) / w = j := by nat_divmod
    have hMod : (j * w + k) % w = k := by nat_divmod
    have hL := unpackWords_getElem hw m src bs.length (j * w + k) hIdxBs
    have hR := unpackWords_getElem hw mP 0 head.length (j * w + k) hIdxHead
    rw [hDiv, hMod] at hL; rw [hDiv, hMod, Nat.zero_add] at hR
    have hIn : mP j = (packBits w head)[j] := by simpa [mP] using writeWords_in m 0 (packBits w head) j hj
    have hEqH : (unpackWords w mP 0 head.length)[j * w + k]'(by rw [unpackWords_length hw]; exact hIdxHead) =
        bs[j * w + k] := by rw [List.getElem_of_eq hUnpP]; exact List.getElem_take
    rw [← hIn]
    exact (by simpa [hUnp] using hL.symm : (m (src + j)).testBit k = bs[j * w + k]).trans
      (hR.symm.trans hEqH).symm
  · have hle : w ≤ k := Nat.le_of_not_lt hk
    have hPow : 2 ^ w ≤ 2 ^ k := by bound_solve
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hFits j hjQ) hPow)).trans
      (Nat.testBit_lt_two_pow (lt_of_lt_of_le (packBits_mem_lt head (List.getElem_mem hj)) hPow)).symm

private theorem unpackWords_drop_mul {w : ℕ} (hw : 0 < w)
    (m : ℕ → ℕ) (src : ℕ) (bs : List Bool) (hUnp : unpackWords w m src bs.length = bs) :
    unpackWords w m (src + bs.length / w) (bs.length % w) = bs.drop (bs.length / w * w) := by
  have hDivMod := Nat.div_add_mod bs.length w
  have hMulComm : bs.length / w * w = w * (bs.length / w) := Nat.mul_comm _ _
  refine List.ext_getElem (by rw [unpackWords_length hw, List.length_drop]; omega) fun i hi1 _ => ?_
  rw [unpackWords_length hw] at hi1
  have hiW : i < w := lt_trans hi1 (Nat.mod_lt _ hw)
  rw [unpackWords_getElem hw m (src + bs.length / w) (bs.length % w) i hi1,
    Nat.div_eq_of_lt hiW, Nat.add_zero, Nat.mod_eq_of_lt hiW]
  have hIdxBs : bs.length / w * w + i < bs.length := by omega
  have hG := unpackWords_getElem hw m src bs.length (bs.length / w * w + i) hIdxBs
  rw [show (bs.length / w * w + i) / w = bs.length / w by nat_divmod,
      show (bs.length / w * w + i) % w = i by nat_divmod] at hG
  rw [← hG, show (unpackWords w m src bs.length)[bs.length / w * w + i]'(by rw [unpackWords_length hw]; exact hIdxBs) =
      bs[bs.length / w * w + i] by simp [hUnp], List.getElem_drop]

/-- `22`-instruction word-level copy of `wordsFor w (regs regALen)` already-packed words. -/
@[expose] def packCopyWords22Code {r_A : ℕ} (basePC : ℕ) : CProg r_A :=
  [ .const regCur 0, .branch (.eq regALen regZero) (basePC + 5),
    .bin .sub regCur regALen regOne, .bin .div regCur regCur regW, .bin .add regCur regCur regOne ] ++
  copyWordsCode regAPtr regOutPtr regCur regOne regTmp1 regTmp2 regTmp3 (basePC + 5) ++
  [ .jump (basePC + 22), .const regCur 0, .const regCur 0, .const regCur 0, .const regCur 0,
    .const regCur 0, .const regCur 0, .const regCur 0, .const regCur 0 ]

@[simp] theorem packCopyWords22Code_length {r_A : ℕ} (basePC : ℕ) :
    (packCopyWords22Code (r_A := r_A) basePC).length = 22 := rfl

private theorem packCopyWords22Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 22 → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK (packCopyWords22Code basePC) := by
  have p19 : isProtectedCapReg (regCur (r_R := rChain) (r_A := r_A)) = false := rfl
  refine progAllowed_append (progAllowed_append
      (by simp [ProgAllowed, InstrAllowed, p19, hIn (basePC + 5) (by omega) (by omega)])
      (copyWordsCode_progAllowed_local _ _ _ _ _ _ _ (basePC + 5) rfl rfl rfl
        (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))))
    (by simp [ProgAllowed, InstrAllowed, p19, hIn (basePC + 22) (by omega) (by omega)])

private theorem packCopyWords22Code_progSmallC {r_A : ℕ} (basePC : ℕ)
    (hPC : basePC + 25 < immCapC) : ProgSmallC (packCopyWords22Code (r_A := r_A) basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  exact progSmallC_append (progSmallC_append
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c0, show basePC + 5 < immCapC by omega])
      (copyWordsCode_progSmallC _ _ _ _ _ _ _ (basePC + 5) (regSmall_sys _) (regSmall_sys _)
        (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c0, show basePC + 22 < immCapC by omega])

private theorem packCopyWords22Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r_A w maxTime basePC : ℕ} {p : CProg r_A}
    (qBits : List Bool) (hw64 : 64 ≤ w) (hProg : ProgAt p basePC (packCopyWords22Code basePC))
    (c : CCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hALen : c.data.regs regALen = qBits.length)
    (hPacked : ∀ j (hj : j < (packBits w qBits).length), c.data.mem (c.data.regs regAPtr + j) = (packBits w qBits)[j])
    (hDisj : c.data.regs regAPtr + wordsFor w qBits.length ≤ c.data.regs regOutPtr ∨
      c.data.regs regOutPtr + wordsFor w qBits.length ≤ c.data.regs regAPtr)
    (hFitQL : Fits w qBits.length) (hFitS : Fits w (c.data.regs regAPtr + wordsFor w qBits.length))
    (hFitD : Fits w (c.data.regs regOutPtr + wordsFor w qBits.length))
    (hTime : c.time + (qBits.length + 15) ≤ maxTime) :
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 22 ∧ c'.data.mem = writeWords c.data.mem (c.data.regs regOutPtr) (packBits w qBits) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w qBits.length) ∪
        Finset.Ico (c.data.regs regOutPtr) (c.data.regs regOutPtr + wordsFor w qBits.length) ∧
      c'.time ≤ c.time + (qBits.length + 15) ∧
      ∀ rg : CReg r_A, rg ∉ ([regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  dsimp only [packCopyWords22Code] at hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg; obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  have hCWR : CopyWordsRegs (r := linkRegs rChain r_A)
      regAPtr regOutPtr regCur regOne regTmp1 regTmp2 regTmp3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> chain_ne
  have h7WF : 7 * wordsFor w qBits.length ≤ qBits.length + 7 := by
    have := wordsFor_le hw0 qBits.length
    have := mul_div_le_of_le (a := 7) (w := w) (n := qBits.length) (by omega); omega
  have hAt5 : ∃ c₅ : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₅ ∧
      c₅.pc = basePC + 5 ∧ c₅.data.mem = c.data.mem ∧ c₅.queries = c.queries ∧
      c₅.touched = c.touched ∧ c₅.time ≤ c.time + 5 ∧ c₅.data.regs regCur = wordsFor w qBits.length ∧
      ∀ rg : CReg r_A, rg ≠ regCur → c₅.data.regs rg = c.data.regs rg := by
    by_cases hZLen : qBits.length = 0
    · have hP0b : ProgAt p basePC ([.const regCur 0] ++ [.branch (.eq regALen regZero) (basePC + 5)]) :=
        fun k hk => by rcases k with _ | _ | k; exact hP0 0 (by simp); exact hP0 1 (by simp); simp at hk
      exact ⟨_, ramExec_straight_branch_true (spec := spec) (maxTime := maxTime) hP0b hpc
          ⟨Nat.two_pow_pos w, trivial⟩
          (by dsimp only [AutoLinkNativeRamExec.ramCondProp]; chain_upd; rw [hALen, hZLen, hZero])
          (by simp; omega),
        rfl, rfl, rfl, rfl, by simp, by rw [hZLen, wordsFor_zero]; chain_upd,
        fun rg hne => straightData_regs_of_not_mem _ _ rg (by simp [straightWrittenRegs, hne])⟩
    · have hWFSucc : (qBits.length - 1) / w + 1 = wordsFor w qBits.length := by
        have h1 := (wordsFor_succ hw0 (qBits.length - 1)).symm; rwa [Nat.sub_add_cancel (by omega)] at h1
      have hDivLe := Nat.div_le_self (qBits.length - 1) w
      have hWFLe := wordsFor_le_self w qBits.length
      exact ⟨_, ramExec_straight (spec := spec) (maxTime := maxTime) hP0 hpc
          ⟨Nat.two_pow_pos w,
           by
             dsimp only [AutoLinkNativeRamExec.ramCondProp]; chain_upd; rw [hALen, hZero]
             exact hZLen,
           by chain_upd; rw [hALen, hOne]; unfold Fits at hFitQL ⊢; omega,
           by chain_upd; rw [hALen, hOne, hW]; unfold Fits at hFitQL ⊢; omega,
           by chain_upd; rw [hALen, hOne, hW, hWFSucc]; unfold Fits at hFitQL ⊢; omega, trivial⟩
          (by simp; omega),
        rfl, rfl, rfl, rfl, by simp, by chain_upd; rw [hALen, hOne, hW, hWFSucc],
        fun rg hne => straightData_regs_of_not_mem _ _ rg (by simp [straightWrittenRegs, hne])⟩
  obtain ⟨c₅, hs05, hpc5, hmem5, hq5, htc5, ht5, hCur5, hfr5⟩ := hAt5
  have hAP5 := hfr5 regAPtr (by chain_ne); have hOP5 := hfr5 regOutPtr (by chain_ne)
  obtain ⟨c₆, hs56, hpc6, hmem6, hq6, htc6, ht6, hfr6⟩ :=
    copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) hCWR (by simpa using hP1)
      c₅ hpc5 ((hfr5 _ (by chain_ne)).trans hOne) (by rw [hAP5, hOP5, hCur5]; exact hDisj)
      (by rw [hAP5, hCur5]; exact hFitS) (by rw [hOP5, hCur5]; exact hFitD) (by rw [hCur5]; omega)
  let c₇ := RAMCfg.mk (basePC + 22) c₆.data (c₆.time + 1) c₆.queries c₆.touched
  have hs67 : ramExec (spec := spec) w p maxTime c₆ = ramExec (spec := spec) w p maxTime c₇ := by
    simpa [c₇] using exec_jump (spec := spec) c₆
      (by rw [show c₆.pc = basePC + 13 by omega]; simpa using hP2 0 (by simp)) (by rw [hCur5] at ht6; omega)
  refine ⟨c₇, hs05.trans (hs56.trans hs67), rfl, ?_, by dsimp [c₇]; rw [hq6, hq5],
    by dsimp [c₇]; rw [hAP5, hOP5, hCur5, htc5] at htc6; exact htc6,
    by dsimp [c₇]; rw [hCur5] at ht6; omega, fun rg hrg => ?_⟩
  · rw [hmem6, hmem5, hAP5, hOP5, hCur5, ← packBits_length hw0 qBits]
    exact copyWordsMem_eq_writeWords c.data.mem _ _ (packBits w qBits) hPacked
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hfr6 rg hrg.2.1 hrg.2.2.1 hrg.2.2.2).trans (hfr5 rg hrg.1)

/-- `34`-instruction hybrid word+tail bit-packer (`copyWordsCode` + `streamAppendCode`). -/
@[expose] def packUnpackedFastCode {r_A : ℕ} (rSrc rLen rDst : CReg r_A) (basePC : ℕ) : CProg r_A :=
  [ .bin .div regCur rLen regW ] ++
  copyWordsCode rSrc rDst regCur regOne regSrcB regTmp1 regTmp2 (basePC + 1) ++
  [ .bin .mul regSrcB regCur regW, .bin .add rSrc rSrc regCur, .bin .mod rLen rLen regW ] ++
  streamAppendCode rSrc rLen rDst regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 12)

@[simp] theorem packUnpackedFastCode_length {r_A : ℕ} (rSrc rLen rDst : CReg r_A) (basePC : ℕ) :
    (packUnpackedFastCode rSrc rLen rDst basePC).length = 34 := rfl

private theorem packUnpackedFastCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (rSrc rLen rDst : CReg r_A) (basePC : ℕ)
    (pSrc : isProtectedCapReg rSrc = false) (pLen : isProtectedCapReg rLen = false)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 34 → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK (packUnpackedFastCode rSrc rLen rDst basePC) := by
  have p19 : isProtectedCapReg (regCur  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB (r_R := rChain) (r_A := r_A)) = false := rfl
  refine progAllowed_append (progAllowed_append (progAllowed_append
      (by simp [ProgAllowed, InstrAllowed, p19])
      (copyWordsCode_progAllowed_local _ _ _ _ _ _ _ (basePC + 1) rfl rfl rfl
        (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))))
      (by simp [ProgAllowed, InstrAllowed, p20, pSrc, pLen]))
    (streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 12) rfl rfl rfl rfl rfl
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)))

private theorem packUnpackedFastCode_progSmallC {r_A : ℕ} (rSrc rLen rDst : CReg r_A) (basePC : ℕ)
    (hSrc : RegSmall rSrc = true) (hLen : RegSmall rLen = true) (hDst : RegSmall rDst = true)
    (hPC : basePC + 36 < immCapC) : ProgSmallC (packUnpackedFastCode rSrc rLen rDst basePC) :=
  progSmallC_append (progSmallC_append (progSmallC_append
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hLen])
      (copyWordsCode_progSmallC _ _ _ _ _ _ _ (basePC + 1) hSrc hDst (regSmall_sys _)
        (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hSrc, hLen]))
    (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (basePC + 12) hSrc hLen hDst (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega))

private theorem packUnpackedFastCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r_A w maxTime basePC : ℕ} {p : CProg r_A}
    (rSrc rLen rDst : CReg r_A) (bs : List Bool) (hw64 : 64 ≤ w)
    (hPair : rSrc ≠ rLen ∧ rSrc ≠ rDst ∧ rLen ≠ rDst)
    (hDisjSys : ∀ x ∈ ([regZero, regOne, regW, regCur, regSrcB, regTmp1, regTmp2, regTmp3] :
        List (CReg r_A)), rSrc ≠ x ∧ rLen ≠ x ∧ rDst ≠ x)
    (hProg : ProgAt p basePC (packUnpackedFastCode rSrc rLen rDst basePC))
    (c : CCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hLen : c.data.regs rLen = bs.length)
    (hUnp : unpackWords w c.data.mem (c.data.regs rSrc) bs.length = bs)
    (hMemFits : ∀ j < bs.length / w, c.data.mem (c.data.regs rSrc + j) < 2 ^ w)
    (hDisj : c.data.regs rSrc + wordsFor w bs.length ≤ c.data.regs rDst ∨
      c.data.regs rDst + wordsFor w bs.length ≤ c.data.regs rSrc)
    (hFitLen : Fits w bs.length) (hFitS : Fits w (c.data.regs rSrc + wordsFor w bs.length))
    (hFitD : Fits w (c.data.regs rDst + wordsFor w bs.length))
    (hTime : c.time + (bs.length + 21 * w + 8) ≤ maxTime) :
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 34 ∧ c'.data.regs regSrcB = bs.length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs rDst) (packBits w bs) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs rSrc) (c.data.regs rSrc + wordsFor w bs.length) ∪
        Finset.Ico (c.data.regs rDst) (c.data.regs rDst + wordsFor w bs.length) ∧
      c'.time ≤ c.time + (bs.length + 21 * w + 8) ∧
      ∀ rg : CReg r_A, rg ∉ ([rSrc, rLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  have hwLtPow : w < 2 ^ w := Nat.lt_two_pow_self
  rcases hPair with ⟨neSL, neSD, neLD⟩
  have dZ := hDisjSys regZero (by simp); have dO := hDisjSys regOne (by simp)
  have dW := hDisjSys regW (by simp); have dCu := hDisjSys regCur (by simp)
  have dSB := hDisjSys regSrcB (by simp); have dT1 := hDisjSys regTmp1 (by simp)
  have dT2 := hDisjSys regTmp2 (by simp)
  dsimp only [packUnpackedFastCode] at hProg
  obtain ⟨hP012, hP3⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP012; obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  let q := bs.length / w
  have hqLeWF := wordsFor_ge hw0 bs.length
  have hqMulLe := Nat.div_mul_le_self bs.length w
  have h7qLe : 7 * q ≤ bs.length := mul_div_le_of_le (by omega)
  have hModLt := Nat.mod_lt bs.length hw0
  have hDivAddMod : q * w + bs.length % w = bs.length := Nat.div_add_mod' bs.length w
  have hSubWF := div_add_wordsFor_mod_le hw0 bs.length
  let s₁ := RAMCfg.mk (basePC + 1) (c.data.set regCur q) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s₁ := by
    simpa [s₁, hpc] using exec_bin (spec := spec) c (by rw [hpc]; exact hP0 0 (by simp))
      (by simp [RAMBinOp.eval, hLen, hW, q])
      (by have := Nat.div_le_self bs.length w; unfold Fits at hFitLen ⊢; dsimp [q]; omega) (by omega)
  have hCWR : CopyWordsRegs (r := linkRegs rChain r_A) rSrc rDst regCur regOne regSrcB regTmp1 regTmp2 :=
    ⟨dSB.1.symm, dSB.2.2.symm, by chain_ne, by chain_ne, by chain_ne, by chain_ne,
     dT1.1.symm, dT1.2.2.symm, by chain_ne, by chain_ne, by chain_ne,
     dT2.1.symm, dT2.2.2.symm, by chain_ne, by chain_ne⟩
  have hSrc1 : s₁.data.regs rSrc = c.data.regs rSrc := by simp [s₁, RAMData.set, Function.update_of_ne dCu.1]
  have hDst1 : s₁.data.regs rDst = c.data.regs rDst := by simp [s₁, RAMData.set, Function.update_of_ne dCu.2.2]
  have hCur1 : s₁.data.regs regCur = q := by simp [s₁, RAMData.set]
  have hOne1 : s₁.data.regs regOne = 1 := by dsimp only [s₁]; chain_upd; exact hOne
  obtain ⟨s₂, hs1, hpc2, hmem2, hq2, htc2, ht2, hfr2⟩ :=
    copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) hCWR (by simpa using hP1)
      s₁ rfl hOne1 (by rw [hSrc1, hDst1, hCur1]; rcases hDisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rw [hSrc1, hCur1]; unfold Fits at hFitS ⊢; omega)
      (by rw [hDst1, hCur1]; unfold Fits at hFitD ⊢; omega) (by rw [hCur1]; dsimp [s₁]; omega)
  have hSrc2 := (hfr2 rSrc dSB.1 dT1.1 dT2.1).trans hSrc1
  have hLen2 : s₂.data.regs rLen = bs.length :=
    (hfr2 rLen dSB.2.1 dT1.2.1 dT2.2.1).trans (by simp [s₁, RAMData.set, Function.update_of_ne dCu.2.1, hLen])
  have hDst2 := (hfr2 rDst dSB.2.2 dT1.2.2 dT2.2.2).trans hDst1
  have hCur2 := (hfr2 regCur (by chain_ne) (by chain_ne) (by chain_ne)).trans hCur1
  have hZ2 : s₂.data.regs regZero = 0 :=
    (hfr2 regZero (by chain_ne) (by chain_ne) (by chain_ne)).trans (by dsimp only [s₁]; chain_upd; exact hZero)
  have hO2 := (hfr2 regOne (by chain_ne) (by chain_ne) (by chain_ne)).trans hOne1
  have hW2 : s₂.data.regs regW = w :=
    (hfr2 regW (by chain_ne) (by chain_ne) (by chain_ne)).trans (by dsimp only [s₁]; chain_upd; exact hW)
  let b2 : CProg r_A := [ .bin .mul regSrcB regCur regW, .bin .add rSrc rSrc regCur, .bin .mod rLen rLen regW ]
  have hneCurSB : (regCur : CReg r_A) ≠ regSrcB := by chain_ne
  have hneWSB : (regW : CReg r_A) ≠ regSrcB := by chain_ne
  have hs25 := ramExec_straight_noMem (spec := spec) (maxTime := maxTime) (is := b2)
    (by simpa [b2, List.length_append] using hP2) (by omega) rfl
    ⟨by dsimp [RAMBinOp.eval]; rw [hCur2, hW2]; exact lt_of_le_of_lt hqMulLe hFitLen,
     by simp only [RAMData.set, RAMBinOp.eval, Function.update_of_ne dSB.1,
          Function.update_of_ne hneCurSB, hSrc2, hCur2]; unfold Fits at hFitS ⊢; omega,
     by simp only [RAMData.set, RAMBinOp.eval, Function.update_of_ne neSL.symm,
          Function.update_of_ne dSB.2.1, Function.update_of_ne dW.1.symm,
          Function.update_of_ne hneWSB, hLen2, hW2]; unfold Fits; omega, trivial⟩
    (by dsimp [b2]; rw [hCur1] at ht2; dsimp [s₁] at ht2; omega)
  let s₅ : CCfg r_A := ⟨basePC + 12, ⟨(straightData b2 s₂.data).regs, s₂.data.mem⟩, s₂.time + 3, s₂.queries, s₂.touched⟩
  have hFr5 := straightData_regs_of_not_mem b2 s₂.data
  let head := bs.take (q * w)
  have hHeadLen : head.length = q * w := List.length_take_of_le hqMulLe
  have hPackHeadLen : (packBits w head).length = q := by rw [packBits_length hw0, hHeadLen, wordsFor_mul_self hw0]
  have hMem5 : s₅.data.mem = writeWords c.data.mem (c.data.regs rDst) (packBits w head) := by
    change s₂.data.mem = _; rw [hmem2, hSrc1, hDst1, hCur1, ← hPackHeadLen]
    exact copyWordsMem_eq_writeWords c.data.mem _ _ _ (fullWords_eq_packBits_take hw0 c.data.mem _ bs hUnp hMemFits)
  have hSrc5 : s₅.data.regs rSrc = c.data.regs rSrc + q := by
    simp [s₅, b2, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne neSL,
      Function.update_of_ne dSB.1, Function.update_of_ne hneCurSB, hSrc2, hCur2]
  have hLen5 : s₅.data.regs rLen = bs.length % w := by
    simp [s₅, b2, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne neSL.symm,
      Function.update_of_ne dSB.2.1, Function.update_of_ne dW.1.symm, Function.update_of_ne hneWSB, hLen2, hW2]
  have hDst5 := (hFr5 rDst (by simp [b2, straightWrittenRegs, dSB.2.2, neSD.symm, neLD.symm])).trans hDst2
  have hSB5 : s₅.data.regs regSrcB = head.length := by
    rw [hHeadLen]; simp [s₅, b2, straightData, RAMData.set, RAMBinOp.eval,
      Function.update_of_ne dSB.2.1.symm, Function.update_of_ne dSB.1.symm, hCur2, hW2]
  obtain ⟨c', hs5, hpc', hSB', hmem', hq', htc', ht', hfr'⟩ :=
    streamAppendCode_exec (spec := spec) (maxTime := maxTime) hw0 (streamAppendRegs_of_disj _ _ _ hDisjSys)
      (by simpa [List.length_append] using hP3) c.data.mem head s₅ rfl
      ((hFr5 regZero (by simp [b2, straightWrittenRegs, show (regZero : CReg r_A) ≠ regSrcB by chain_ne, dZ.1.symm, dZ.2.1.symm])).trans hZ2)
      ((hFr5 regOne (by simp [b2, straightWrittenRegs, show (regOne : CReg r_A) ≠ regSrcB by chain_ne, dO.1.symm, dO.2.1.symm])).trans hO2)
      ((hFr5 regW (by simp [b2, straightWrittenRegs, hneWSB, dW.1.symm, dW.2.1.symm])).trans hW2)
      hSB5 (by rw [hDst5]; exact hMem5)
      (by rw [hSrc5, hLen5, hDst5, hHeadLen, hDivAddMod]; rcases hDisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rw [hLen5]; unfold Fits; omega) (by rw [hSrc5, hLen5]; unfold Fits at hFitS ⊢; omega)
      (by rw [hHeadLen, hLen5, hDivAddMod]; exact hFitLen) (by rw [hDst5, hHeadLen, hLen5, hDivAddMod]; exact hFitD)
      (by rw [hLen5]; dsimp [s₅]; rw [hCur1] at ht2; dsimp [s₁] at ht2; omega)
  have hUnpTail5 : unpackWords w s₅.data.mem (c.data.regs rSrc + q) (bs.length % w) = bs.drop (q * w) :=
    (unpackWords_congr w _ _ fun idx _ => by
      rw [hMem5]; apply writeWords_out
      rw [hPackHeadLen]; rcases hDisj with h | h <;> omega).trans
      (unpackWords_drop_mul hw0 c.data.mem (c.data.regs rSrc) bs hUnp)
  rw [hSrc5, hLen5, hDst5, hUnpTail5, List.take_append_drop] at hmem'
  rw [hHeadLen, hLen5, hDivAddMod] at hSB'
  refine ⟨c', hs0.trans (hs1.trans (hs25.trans hs5)), by omega, hSB', hmem', by rw [hq']; exact hq2,
    fun a ha => by
      have ha' := htc' ha; rw [hSrc5, hLen5, hDst5, hHeadLen, hDivAddMod] at ha'
      simp only [s₅, Finset.mem_union, Finset.mem_Ico] at ha' ⊢
      rcases ha' with (ha2 | hIS) | hID
      · have ha0 := htc2 ha2; rw [hSrc1, hDst1, hCur1] at ha0
        simp only [s₁, Finset.mem_union, Finset.mem_Ico] at ha0
        rcases ha0 with (h0 | hIS0) | hID0
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨hIS0.1, by omega⟩)
        · exact Or.inr ⟨hID0.1, by omega⟩
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr hID,
    by rw [hLen5] at ht'; dsimp [s₅] at ht'; rw [hCur1] at ht2; dsimp [s₁] at ht2; omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nS, nL, nSB, nCu, nT1, nT2, nT3⟩
      rw [hfr' rg (by simp [nSB, nCu, nT1, nT2, nT3]), hFr5 rg (by simp [b2, straightWrittenRegs, nSB, nS, nL]),
        hfr2 rg nSB nT1 nT2]; simp [s₁, RAMData.set, Function.update_of_ne nCu]⟩

/-- `56`-instruction fast concatenation packer (`packUnpackedFastCode` + `streamAppendCode`). -/
@[expose] def fastConcatPackToACode {r_A : ℕ} (basePC : ℕ) : CProg r_A :=
  packUnpackedFastCode regStage regALen regAOut basePC ++
  streamAppendCode regOutPtr regOutLen regAOut regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 34)

@[simp] theorem fastConcatPackToACode_length {r_A : ℕ} (basePC : ℕ) :
    (fastConcatPackToACode (r_A := r_A) basePC).length = 56 := rfl

private theorem fastConcatPackToACode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 56 → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK (fastConcatPackToACode basePC) :=
  progAllowed_append
    (packUnpackedFastCode_progAllowed _ _ _ basePC rfl rfl fun t ht1 ht2 => hIn t (by omega) (by omega))
    (streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 34) rfl rfl rfl rfl rfl
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)))

private theorem fastConcatPackToACode_progSmallC {r_A : ℕ} (basePC : ℕ)
    (hPC : basePC + 58 < immCapC) : ProgSmallC (fastConcatPackToACode (r_A := r_A) basePC) :=
  progSmallC_append
    (packUnpackedFastCode_progSmallC _ _ _ basePC (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega))
    (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (basePC + 34) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega))

private theorem fastConcatPackToACode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec] {r_A w maxTime basePC : ℕ} {p : CProg r_A}
    (qBits outBits : List Bool) (hw64 : 64 ≤ w)
    (hProg : ProgAt p basePC (fastConcatPackToACode (r_A := r_A) basePC))
    (c : CCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hQLen : c.data.regs regALen = qBits.length)
    (hQUnp : unpackWords w c.data.mem (c.data.regs regStage) qBits.length = qBits)
    (hQMemFits : ∀ j < qBits.length / w, c.data.mem (c.data.regs regStage + j) < 2 ^ w)
    (hOLen : c.data.regs regOutLen = outBits.length)
    (hOUnp : unpackWords w c.data.mem (c.data.regs regOutPtr) outBits.length = outBits)
    (hDisjQ : c.data.regs regStage + wordsFor w qBits.length ≤ c.data.regs regAOut ∨
      c.data.regs regAOut + wordsFor w qBits.length ≤ c.data.regs regStage)
    (hDisjO : c.data.regs regOutPtr + wordsFor w outBits.length ≤ c.data.regs regAOut ∨
      c.data.regs regAOut + wordsFor w (qBits.length + outBits.length) ≤ c.data.regs regOutPtr)
    (hFitQLen : Fits w qBits.length) (hFitQAddr : Fits w (c.data.regs regStage + wordsFor w qBits.length))
    (hFitOLen : Fits w outBits.length) (hFitOAddr : Fits w (c.data.regs regOutPtr + wordsFor w outBits.length))
    (hFitTotLen : Fits w (qBits.length + outBits.length))
    (hFitTotAddr : Fits w (c.data.regs regAOut + wordsFor w (qBits.length + outBits.length)))
    (hTime : c.time + (qBits.length + 21 * outBits.length + 21 * w + 10) ≤ maxTime) :
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 56 ∧ c'.data.regs regSrcB = (qBits ++ outBits).length ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs regAOut) (packBits w (qBits ++ outBits)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regStage) (c.data.regs regStage + wordsFor w qBits.length) ∪
        Finset.Ico (c.data.regs regOutPtr) (c.data.regs regOutPtr + wordsFor w outBits.length) ∪
        Finset.Ico (c.data.regs regAOut) (c.data.regs regAOut + wordsFor w (qBits.length + outBits.length)) ∧
      c'.time ≤ c.time + (qBits.length + 21 * outBits.length + 21 * w + 10) ∧
      ∀ rg : CReg r_A, rg ∉ ([regStage, regALen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  have hWFMono := wordsFor_mono w (Nat.le_add_right qBits.length outBits.length)
  obtain ⟨c₁, hs0, hpc1, hSB1, hmem1, hq1, htc1, ht1, hfr1⟩ :=
    packUnpackedFastCode_exec (spec := spec) (maxTime := maxTime) regStage regALen regAOut qBits hw64
      ⟨by chain_ne, by chain_ne, by chain_ne⟩
      (disj_sys3 (by simp [regStage, sysReg]) (by simp [regALen, sysReg]) (by simp [regAOut, sysReg]))
      hP0 c hpc hZero hOne hW hQLen hQUnp hQMemFits
      hDisjQ hFitQLen hFitQAddr (by unfold Fits at hFitTotAddr ⊢; omega) (by omega)
  have hOP1 := hfr1 regOutPtr (by chain_not_mem)
  have hOL1 := (hfr1 regOutLen (by chain_not_mem)).trans hOLen
  have hAO1 := hfr1 regAOut (by chain_not_mem)
  obtain ⟨c₂, hs1, hpc2, hSB2, hmem2, hq2, htc2, ht2, hfr2⟩ :=
    streamAppendCode_exec (spec := spec) (maxTime := maxTime) hw0
      (streamAppendRegs_of_disj regOutPtr regOutLen regAOut
        (disj_sys3 (by simp [regOutPtr, sysReg]) (by simp [regOutLen, sysReg]) (by simp [regAOut, sysReg])))
      (by simpa using hP1) c.data.mem qBits c₁ hpc1
      ((hfr1 _ (by chain_not_mem)).trans hZero) ((hfr1 _ (by chain_not_mem)).trans hOne)
      ((hfr1 _ (by chain_not_mem)).trans hW) hSB1 (by rw [hAO1]; exact hmem1)
      (by rw [hOP1, hOL1, hAO1]; exact hDisjO) (by rw [hOL1]; exact hFitOLen)
      (by rw [hOP1, hOL1]; exact hFitOAddr) (by rw [hOL1]; exact hFitTotLen)
      (by rw [hAO1, hOL1]; exact hFitTotAddr) (by rw [hOL1]; omega)
  have hUnpO1 : unpackWords w c₁.data.mem (c.data.regs regOutPtr) outBits.length = outBits :=
    (unpackWords_congr w _ _ fun idx _ => by
      rw [hmem1]; apply writeWords_out
      rw [packBits_length hw0]; rcases hDisjO with h | h <;> omega).trans hOUnp
  rw [hOP1, hOL1, hAO1, hUnpO1] at hmem2; rw [hOL1, ← List.length_append] at hSB2
  refine ⟨c₂, hs0.trans hs1, by omega, hSB2, hmem2, by rw [hq2, hq1], fun a ha => ?_,
    by rw [hOL1] at ht2; omega, fun rg hrg => (hfr2 rg (frame_list_subset (by simp) hrg)).trans (hfr1 rg hrg)⟩
  have ha2 := htc2 ha; rw [hOP1, hOL1, hAO1] at ha2
  simp only [Finset.mem_union, Finset.mem_Ico] at ha2 ⊢
  rcases ha2 with (ha1 | hIO) | hIA
  · have ha0 := htc1 ha1; simp only [Finset.mem_union, Finset.mem_Ico] at ha0
    rcases ha0 with (h0 | hIQ) | hIA0
    · exact Or.inl (Or.inl (Or.inl h0))
    · exact Or.inl (Or.inl (Or.inr hIQ))
    · exact Or.inr ⟨hIA0.1, by omega⟩
  · exact Or.inl (Or.inr hIO)
  · exact Or.inr hIA

/-- Stage `j`'s upward `.inr gq` bridge (`rawBridge` + `rawQRet`). -/
@[expose] def stageRawQBridgeAndRetCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (rawBridgePC qUpPC : ℕ) (phaseDispPCs : List ℕ) (faultPC : ℕ) : CProg r_A :=
  let rawSlot := sRawQSlot w slotWords j
  let upSlot := upGQSlot w slotWords (j.val + 1)
  let buf1 := hubBuf1Addr w
  let retPC := rawBridgePC + 58
  ( [ .copy (sSaveOut j) regAOut, .copy (sSaveRet j) regRetIdx,
      .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage rawSlot ] ++
    wordShiftRight1PackCode (rawBridgePC + 5) ++
    [ .copy (sSaveQLen j) regSrcB, .const regAPtr rawSlot, .copy regALen regSrcB,
      .const regOutPtr upSlot, .const regSrcB 0 ] ++
    packCopyWords22Code (rawBridgePC + 34) ++
    [ .copy regOutLen (sSaveQLen j), .jump qUpPC ] ) ++
  ( [ .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage rawSlot,
      .copy regALen (sSaveQLen j), .const regAOut buf1 ] ++
    fastConcatPackToACode (retPC + 5) ++
    [ .const regOutPtr buf1, .copy regOutLen regSrcB, .copy regStage (sSaveOut j), .const regPaused 1 ] ++
    wordShiftLeft1Code (retPC + 65) ++
    [ .copy regOutLen regSrcB, .copy regRetIdx (sSaveRet j) ] ++
    idxTableCode (sSavePh j) regTmp1 0 phaseDispPCs faultPC )

@[simp] theorem stageRawQBridgeAndRetCode_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (rawBridgePC qUpPC : ℕ) (phaseDispPCs : List ℕ) (faultPC : ℕ) :
    (stageRawQBridgeAndRetCode (r_A := r_A) w slotWords j rawBridgePC qUpPC
        phaseDispPCs faultPC).length = 152 + 2 * phaseDispPCs.length := by
  simp only [stageRawQBridgeAndRetCode, List.length_append, wordShiftRight1PackCode_length,
    packCopyWords22Code_length, fastConcatPackToACode_length, wordShiftLeft1Code_length,
    idxTableCode_length, List.length_cons, List.length_nil]; omega

theorem stageRawQBridgeAndRetCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords : ℕ) (j : Fin 8) (rawBridgePC qUpPC : ℕ) (phaseDispPCs : List ℕ) (faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hFault : tgtOK faultPC) (hDisps : ∀ t ∈ phaseDispPCs, tgtOK t)
    (hIn : ∀ t, rawBridgePC ≤ t → t ≤ rawBridgePC + (152 + 2 * phaseDispPCs.length) → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK
      (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC) := by
  have hS : ∀ k (hk : k < 22), (2 ≤ k ∧ k < 6 ∨ 10 ≤ k) →
      isProtectedCapReg (sysReg (r_R := rChain) (r_A := r_A) k hk) = false :=
    fun _ _ h => not_isProtectedCapReg_sys (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only [stageRawQBridgeAndRetCode, sSaveOut, sSaveRet, sSaveQLen]
  repeat' (with_reducible apply progAllowed_append)
  · simp [ProgAllowed, InstrAllowed, not_isProtectedCapReg_fR, regOutPtr, regOutLen, regStage, hS]
  · exact wordShiftRight1PackCode_progAllowed (rawBridgePC + 5)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, not_isProtectedCapReg_fR, regAPtr, regALen, regOutPtr, regSrcB, hS]
  · exact packCopyWords22Code_progAllowed (rawBridgePC + 34) fun t ht1 ht2 => hIn t (by omega) (by omega)
  · simp [ProgAllowed, InstrAllowed, regOutLen, hS, hQUp]
  · simp [ProgAllowed, InstrAllowed, regOutPtr, regOutLen, regStage, regALen, regAOut, hS]
  · exact fastConcatPackToACode_progAllowed (rawBridgePC + 58 + 5) fun t ht1 ht2 => hIn t (by omega) (by omega)
  · simp [ProgAllowed, InstrAllowed, regOutPtr, regOutLen, regStage, regPaused, hS]
  · exact wordShiftLeft1Code_progAllowed (rawBridgePC + 58 + 65)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, regOutLen, regRetIdx, hS]
  · exact idxTableCode_progAllowed (sSavePh j) regTmp1 rfl hFault 0 phaseDispPCs hDisps

theorem stageRawQBridgeAndRetCode_progSmallC {r_A w slotWords : ℕ} (j : Fin 8)
    (rawBridgePC qUpPC : ℕ) (phaseDispPCs : List ℕ) (faultPC : ℕ) (G_geom : BankGeom w slotWords)
    (hPC : rawBridgePC + 161 + 2 * phaseDispPCs.length < immCapC)
    (hQUp : qUpPC < immCapC) (hFault : faultPC < immCapC) (hDLen : phaseDispPCs.length < immCapC)
    (hDisps : ∀ t ∈ phaseDispPCs, t < immCapC) :
    ProgSmallC (stageRawQBridgeAndRetCode (r_A := r_A) w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC) := by
  have hj8 := j.isLt
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have hRaw : sRawQSlot w slotWords j < immCapC := G_geom.slot_lt_immCap (by omega)
  have hUp : upGQSlot w slotWords (j.val + 1) < immCapC := G_geom.slot_lt_immCap (by omega)
  have hB1 : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  dsimp only [stageRawQBridgeAndRetCode, sSaveOut, sSaveRet, sSaveQLen]
  repeat' (with_reducible apply progSmallC_append)
  · simp [ProgSmallC, InstrSmallC, regSmall_fR_chain, regSmall_sys, hRaw]
  · exact wordShiftRight1PackCode_progSmallC (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_fR_chain, regSmall_sys, hRaw, hUp, c0]
  · exact packCopyWords22Code_progSmallC (rawBridgePC + 34) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_fR_chain, regSmall_sys, hQUp]
  · simp [ProgSmallC, InstrSmallC, regSmall_fR_chain, regSmall_sys, hRaw, hB1]
  · exact fastConcatPackToACode_progSmallC (rawBridgePC + 58 + 5) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_fR_chain, regSmall_sys, hB1, c1]
  · exact wordShiftLeft1Code_progSmallC (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_fR_chain, regSmall_sys]
  · exact idxTableCode_progSmallC _ _ (regSmall_fR_chain _) (regSmall_sys _) 0 phaseDispPCs faultPC
      (by simpa [Nat.zero_add] using hDLen) hFault hDisps

/-- Execution of `rawBridge` (`stageRawQBridgeAndRetCode` at `+0 .. +57`). -/
theorem stageRawQBridge_exec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime rawBridgePC qUpPC faultPC : ℕ} {phaseDispPCs : List ℕ} {p : CProg r_A}
    (j : Fin 8) (qBits : List Bool) (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p rawBridgePC
      (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    (c : CCfg r_A) (hpc : c.pc = rawBridgePC) (hGInv : GlobalStateInv w c)
    (hALen : c.data.regs regALen = qBits.length + 1)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = true :: qBits)
    (hSrcBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hFitLen1 : Fits w (qBits.length + 1)) (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hTime : c.time + (2 * qBits.length + 21 * w + 40) ≤ maxTime) :
    let rawSlot := sRawQSlot w slotWords j
    let upSlot := upGQSlot w slotWords (j.val + 1)
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = qUpPC ∧
      c'.data.regs (sSaveOut j) = c.data.regs regAOut ∧
      c'.data.regs (sSaveRet j) = c.data.regs regRetIdx ∧
      c'.data.regs (sSaveQLen j) = qBits.length ∧
      c'.data.regs regOutPtr = upSlot ∧ c'.data.regs regOutLen = qBits.length ∧
      unpackWords w c'.data.mem rawSlot qBits.length = qBits ∧
      unpackWords w c'.data.mem upSlot qBits.length = qBits ∧
      (∀ addr, (addr < rawSlot ∨ rawSlot + slotWords ≤ addr) →
        (addr < upSlot ∨ upSlot + slotWords ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (2 * qBits.length + 21 * w + 40) ∧
      ∀ rg : CReg r_A, rg ∉ ([sSaveOut j, sSaveRet j, sSaveQLen j, regAPtr, regALen, regOutPtr, regOutLen,
        regStage, regSrcB, regTmp3, regPaused, regCur, regTmp1, regTmp2] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw64 := G_geom.hw_lo; have hw2 : 2 ≤ w := by omega
  have hw0 : 0 < w := by omega
  have hj8 := j.isLt
  have hPow := G_geom.pow_eq; have hBankPos := bankSz_pos w
  let rawSlot := sRawQSlot w slotWords j; let upSlot := upGQSlot w slotWords (j.val + 1)
  have hRawGe : 14 * bankSz w ≤ rawSlot := slotBase_ge w slotWords _
  have hRawBeforeUp : rawSlot + slotWords ≤ upSlot := slotBase_disj (by omega)
  have hUpEnd : upSlot + slotWords ≤ 15 * bankSz w := slotBase_end G_geom (by omega)
  have hFitRaw : Fits w rawSlot := slotBase_fits G_geom (by omega)
  have hFitUp : Fits w upSlot := slotBase_fits G_geom (by omega)
  dsimp only [stageRawQBridgeAndRetCode] at hProg
  obtain ⟨hBr, _⟩ := ProgAt.split_append hProg
  obtain ⟨hB0123, hB4⟩ := ProgAt.split_append hBr
  obtain ⟨hB012, hB3⟩ := ProgAt.split_append hB0123
  obtain ⟨hB01, hB2⟩ := ProgAt.split_append hB012; obtain ⟨hB0, hB1⟩ := ProgAt.split_append hB01
  let b0 : CProg r_A := [ .copy (sSaveOut j) regAOut, .copy (sSaveRet j) regRetIdx,
    .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage rawSlot ]
  have e05 := ramExec_straight_noMem (spec := spec) (maxTime := maxTime) (is := b0) hB0 hpc rfl
    ⟨hFitRaw, trivial⟩ (by dsimp [b0]; omega)
  let s5 : CCfg r_A := ⟨rawBridgePC + 5, ⟨(straightData b0 c.data).regs, c.data.mem⟩, c.time + 5, c.queries, c.touched⟩
  have hFr5 := straightData_regs_of_not_mem b0 c.data
  dsimp only [b0, straightWrittenRegs] at hFr5
  have hOP5 : s5.data.regs regOutPtr = c.data.regs regAPtr := by dsimp only [s5, b0]; chain_upd
  have hOL5 : s5.data.regs regOutLen = qBits.length + 1 := by
    dsimp only [s5, b0]; chain_upd; exact hALen
  have hStg5 : s5.data.regs regStage = rawSlot := by dsimp only [s5, b0]; chain_upd
  have hZ5 := (hFr5 regZero (by chain_not_mem)).trans hGInv.hZero
  have hO5 := (hFr5 regOne (by chain_not_mem)).trans hGInv.hOne
  have hW5 := (hFr5 regW (by chain_not_mem)).trans hGInv.hW
  have h11DivQ1 : 11 * ((qBits.length + 1) / w) ≤ qBits.length + 1 := mul_div_le_of_le (by omega)
  have h11DivQ : 11 * (qBits.length / w) ≤ qBits.length := mul_div_le_of_le (by omega)
  have h21ModQ1 : 21 * ((qBits.length + 1) % w) ≤ 21 * w := by
    have := Nat.mod_lt (qBits.length + 1) hw0; bound_solve
  obtain ⟨s6, e5, hpc6, _, hSB6, hmem6, hq6, htc6, ht6, hfr6⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) hw2 (by simpa using hB1)
      s5 rfl hZ5 hO5 hW5 (by rw [hOL5]; omega) (by rw [hOL5]; exact hFitLen1)
      (fun k _ => hGInv.hMemFits _) (Or.inl (by rw [hOP5, hOL5, hStg5, ← hALen]; omega))
      (by rw [hOP5, hOL5, ← hALen]; unfold Fits; omega)
      (by rw [hStg5, hOL5, Nat.add_sub_cancel]; unfold Fits; omega)
      (by rw [hOL5, Nat.add_sub_cancel]; dsimp [s5]; omega)
  rw [hOL5, Nat.add_sub_cancel] at hSB6; rw [hOL5] at ht6
  rw [hOP5, hOL5, hStg5, ← hALen, hUnp] at hmem6; rw [hOP5, hOL5, hStg5] at htc6
  dsimp only [s5, List.drop] at hmem6
  let b2 : CProg r_A := [ .copy (sSaveQLen j) regSrcB, .const regAPtr rawSlot, .copy regALen regSrcB,
    .const regOutPtr upSlot, .const regSrcB 0 ]
  have e6_10 := ramExec_straight_noMem (spec := spec) (maxTime := maxTime) (is := b2)
    (by simpa [b2, List.length_append] using hB2) (by omega) rfl
    ⟨hFitRaw, hFitUp, Nat.two_pow_pos w, trivial⟩ (by dsimp [b2, s5] at ht6 ⊢; omega)
  let s11 : CCfg r_A := ⟨rawBridgePC + 34, ⟨(straightData b2 s6.data).regs, s6.data.mem⟩, s6.time + 5, s6.queries, s6.touched⟩
  have hFr11 := straightData_regs_of_not_mem b2 s6.data
  dsimp only [b2, straightWrittenRegs] at hFr11
  have hAP11 : s11.data.regs regAPtr = rawSlot := by dsimp only [s11, b2]; chain_upd
  have hAL11 : s11.data.regs regALen = qBits.length := by
    dsimp only [s11, b2]; chain_upd; exact hSB6
  have hOP11 : s11.data.regs regOutPtr = upSlot := by dsimp only [s11, b2]; chain_upd
  obtain ⟨s12, e11, hpc12, hmem12, hq12, htc12, ht12, hfr12⟩ :=
    packCopyWords22Code_exec (spec := spec) (maxTime := maxTime) qBits hw64
      (by simpa [List.length_append] using hB3) s11 rfl
      ((hFr11 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans hZ5))
      ((hFr11 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans hO5))
      ((hFr11 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans hW5)) hAL11
      (fun idx hidx => by rw [hAP11]; dsimp only [s11]; rw [hmem6]; exact writeWords_in _ _ _ idx hidx)
      (Or.inl (by rw [hAP11, hOP11]; omega)) (by unfold Fits at hFitLen1 ⊢; omega)
      (by rw [hAP11]; unfold Fits; omega) (by rw [hOP11]; unfold Fits; omega)
      (by dsimp [s11, s5] at ht6 ⊢; omega)
  rw [hOP11] at hmem12
  have e12_13 := ramExec_straight_jump_noMem (spec := spec) (w := w) (maxTime := maxTime)
    (is := [.copy regOutLen (sSaveQLen j)]) (target := qUpPC)
    (by simpa [List.length_append] using hB4) (by omega) rfl trivial
    (by dsimp [s11, s5] at ht12 ht6 ⊢; omega)
  let s14 : CCfg r_A := ⟨qUpPC, ⟨(straightData [.copy regOutLen (sSaveQLen j)] s12.data).regs, s12.data.mem⟩,
    s12.time + 2, s12.queries, s12.touched⟩
  have hFrAll : ∀ rg : CReg r_A,
      rg ∉ ([sSaveOut j, sSaveRet j, sSaveQLen j, regAPtr, regALen, regOutPtr, regOutLen,
        regStage, regSrcB, regTmp3, regPaused, regCur, regTmp1, regTmp2] : List _) →
      s14.data.regs rg = c.data.regs rg := fun rg hrg => by
    rw [straightData_regs_of_not_mem _ _ rg (frame_list_subset (by simp [straightWrittenRegs]) hrg),
      hfr12 rg (frame_list_subset (by simp) hrg), hFr11 rg (frame_list_subset (by simp) hrg),
      hfr6 rg (frame_list_subset (by simp) hrg), hFr5 rg (frame_list_subset (by simp) hrg)]
  have hSL12 : s12.data.regs (sSaveQLen j) = qBits.length := by
    rw [hfr12 _ (by chain_not_mem)]; dsimp only [s11, b2]; chain_upd; exact hSB6
  have hPackLen : (packBits w qBits).length ≤ slotWords := by rw [packBits_length hw0]; exact hSlotQ
  have hG14 : GlobalStateInv w s14 :=
    globalStateInv_of_frame hGInv hFrAll (by chain_not_mem) (by chain_not_mem) (by chain_not_mem)
      (fun _ => by chain_not_mem)
      (fun a => by dsimp only [s14]; rw [hmem12]; exact memFits_writeWords_packBits (by dsimp only [s11]; rw [hmem6]; exact memFits_writeWords_packBits hGInv.hMemFits) a)
      fun a ha => by
        have ha12 := htc12 ha; rw [hAP11, hOP11] at ha12
        simp only [s11, Finset.mem_union, Finset.mem_Ico] at ha12
        rcases ha12 with (ha6 | _) | _
        · have ha5 := htc6 ha6; simp only [s5, Finset.mem_union, Finset.mem_Ico] at ha5
          rcases ha5 with (ha0 | hISrc) | hIRaw
          · exact hGInv.hTouched a ha0
          · rw [← hALen] at hISrc; omega
          · rw [Nat.add_sub_cancel] at hIRaw; omega
        · omega
        · omega
  have hRaw14 : unpackWords w s14.data.mem rawSlot qBits.length = unpackWords w s6.data.mem rawSlot qBits.length :=
    unpackWords_congr w rawSlot qBits.length fun idx hidx => by
      dsimp only [s14]; rw [hmem12, writeWords_out _ _ _ _ (by omega)]
  refine ⟨s14, e05.trans (e5.trans (e6_10.trans (e11.trans e12_13))), hG14, rfl,
    by
      dsimp only [s14]; chain_upd
      rw [hfr12 _ (by chain_not_mem), hFr11 _ (by chain_not_mem), hfr6 _ (by chain_not_mem)]
      dsimp only [s5, b0]; chain_upd,
    by
      dsimp only [s14]; chain_upd
      rw [hfr12 _ (by chain_not_mem), hFr11 _ (by chain_not_mem), hfr6 _ (by chain_not_mem)]
      dsimp only [s5, b0]; chain_upd,
    by dsimp only [s14]; chain_upd; exact hSL12,
    by dsimp only [s14]; chain_upd; rw [hfr12 _ (by chain_not_mem)]; exact hOP11,
    by dsimp only [s14]; chain_upd; exact hSL12,
    hRaw14.trans (by rw [hmem6]; exact unpackWords_writeWords_packBits hw0 c.data.mem rawSlot qBits),
    by
      dsimp only [s14]; rw [hmem12]
      exact unpackWords_writeWords_packBits hw0 s6.data.mem upSlot qBits,
    fun addr hOutR hOutU => by
      dsimp only [s14]; rw [hmem12, writeWords_out _ _ _ _ (by omega)]; dsimp only [s11]
      rw [hmem6, writeWords_out _ _ _ _ (by omega)],
    by dsimp [s14]; rw [hq12]; exact hq6,
    by dsimp [s14]; dsimp [s11] at ht12; dsimp [s5] at ht6; omega, hFrAll⟩

/-- Execution of `rawQRet` (`stageRawQBridgeAndRetCode` at `rawBridgePC + 58`). -/
theorem stageRawQRet_exec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime rawBridgePC qUpPC faultPC phIdx : ℕ}
    {phaseDispPCs : List ℕ} {p : CProg r_A} (j : Fin 8) (qBits ansBits : List Bool)
    (G_geom : BankGeom w slotWords) (hPhLt : phIdx < phaseDispPCs.length) (hFitPh : Fits w phIdx)
    (hProg : ProgAt p rawBridgePC
      (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    (c : CCfg r_A) (hpc : c.pc = rawBridgePC + 58) (hGInv : GlobalStateInv w c)
    (hSavePh : c.data.regs (sSavePh j) = phIdx)
    (hSaveQ : unpackWords w c.data.mem (sRawQSlot w slotWords j) qBits.length = qBits)
    (hSaveQL : c.data.regs (sSaveQLen j) = qBits.length) (hAnsL : c.data.regs regALen = ansBits.length)
    (hAnsUnp : unpackWords w c.data.mem (c.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : c.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ c.data.regs regAPtr ∧
        c.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hOutBank : c.data.regs (sSaveOut j) + (packBits w (true :: (qBits ++ ansBits))).length ≤ 12 * bankSz w)
    (hSlotQ : wordsFor w qBits.length ≤ slotWords) (hFitTot1 : Fits w (qBits.length + ansBits.length + 1))
    (hBuf1Fit : wordsFor w (qBits.length + ansBits.length) ≤ bankSz w)
    (hTime : c.time + (2 * qBits.length + 22 * ansBits.length + 21 * w + 2 * phIdx + 40) ≤ maxTime) :
    let fullBits := true :: (qBits ++ ansBits)
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = phaseDispPCs[phIdx]'hPhLt ∧
      c'.data.regs regOutLen = fullBits.length ∧ c'.data.regs regRetIdx = c.data.regs (sSaveRet j) ∧
      (∀ addr, (addr < hubBuf1Addr w ∨ hubBuf1Addr w + bankSz w ≤ addr) →
        c'.data.mem addr = (writeWords c.data.mem (c.data.regs (sSaveOut j)) (packBits w fullBits)) addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (2 * qBits.length + 22 * ansBits.length + 21 * w + 2 * phIdx + 40) ∧
      ∀ rg : CReg r_A, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx, regSrcB,
        regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg := by
  have hw64 := G_geom.hw_lo; have hw2 : 2 ≤ w := by omega
  have hw0 : 0 < w := by omega
  have hj8 := j.isLt
  have hPow := G_geom.pow_eq; have hBankPos := bankSz_pos w
  let rawSlot := sRawQSlot w slotWords j; let buf1 := hubBuf1Addr w; let retPC := rawBridgePC + 58
  have hRawGe : 14 * bankSz w ≤ rawSlot := slotBase_ge w slotWords _
  have hRawLt15 : rawSlot + slotWords ≤ 15 * bankSz w := slotBase_end G_geom (by omega)
  have hFitRaw : Fits w rawSlot := slotBase_fits G_geom (by omega)
  have hBuf1Eq : buf1 = 12 * bankSz w := rfl
  have hBuf1End : buf1 + bankSz w = 13 * bankSz w := by unfold buf1 hubBuf1Addr; nat_ring
  have hFitBuf1 : Fits w buf1 := by unfold Fits; omega
  dsimp only [stageRawQBridgeAndRetCode] at hProg
  obtain ⟨_, hRet0⟩ := ProgAt.split_append hProg
  have hRet : ProgAt p retPC
      ([ .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage rawSlot,
         .copy regALen (sSaveQLen j), .const regAOut buf1 ] ++ fastConcatPackToACode (retPC + 5) ++
       [ .const regOutPtr buf1, .copy regOutLen regSrcB, .copy regStage (sSaveOut j), .const regPaused 1 ] ++
       wordShiftLeft1Code (retPC + 65) ++ [ .copy regOutLen regSrcB, .copy regRetIdx (sSaveRet j) ] ++
       idxTableCode (sSavePh j) regTmp1 0 phaseDispPCs faultPC) := by simpa [List.length_append, retPC] using hRet0
  obtain ⟨hR01234, hR5⟩ := ProgAt.split_append hRet
  obtain ⟨hR0123, hR4⟩ := ProgAt.split_append hR01234
  obtain ⟨hR012, hR3⟩ := ProgAt.split_append hR0123
  obtain ⟨hR01, hR2⟩ := ProgAt.split_append hR012
  obtain ⟨hR0, hR1⟩ := ProgAt.split_append hR01
  let b0 : CProg r_A := [ .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage rawSlot,
    .copy regALen (sSaveQLen j), .const regAOut buf1 ]
  have e05 := ramExec_straight_noMem (spec := spec) (maxTime := maxTime) (is := b0) hR0 hpc rfl
    ⟨hFitRaw, hFitBuf1, trivial⟩ (by dsimp [b0]; omega)
  let r5 : CCfg r_A := ⟨retPC + 5, ⟨(straightData b0 c.data).regs, c.data.mem⟩, c.time + 5, c.queries, c.touched⟩
  have hFr5 := straightData_regs_of_not_mem b0 c.data
  dsimp only [b0, straightWrittenRegs] at hFr5
  have hZ5 := (hFr5 regZero (by chain_not_mem)).trans hGInv.hZero
  have hO5 := (hFr5 regOne (by chain_not_mem)).trans hGInv.hOne
  have hW5 := (hFr5 regW (by chain_not_mem)).trans hGInv.hW
  have hStg5 : r5.data.regs regStage = rawSlot := by dsimp only [r5, b0]; chain_upd
  have hAL5 : r5.data.regs regALen = qBits.length := by
    dsimp only [r5, b0]; chain_upd; exact hSaveQL
  have hOP5 : r5.data.regs regOutPtr = c.data.regs regAPtr := by dsimp only [r5, b0]; chain_upd
  have hOL5 : r5.data.regs regOutLen = ansBits.length := by
    dsimp only [r5, b0]; chain_upd; exact hAnsL
  have hAO5 : r5.data.regs regAOut = buf1 := by dsimp only [r5, b0]; chain_upd
  obtain ⟨r6, e5, hpc6, hSB6, hmem6, hq6, htc6, ht6, hfr6⟩ :=
    fastConcatPackToACode_exec (spec := spec) (maxTime := maxTime) qBits ansBits hw64
      (by simpa using hR1) r5 rfl hZ5 hO5 hW5 hAL5 (by rw [hStg5]; exact hSaveQ)
      (fun _ _ => hGInv.hMemFits _) hOL5 (by rw [hOP5]; exact hAnsUnp)
      (Or.inr (by rw [hAO5, hStg5]; have := wordsFor_mono w (Nat.le_add_right qBits.length ansBits.length); omega))
      (by rw [hOP5, hAO5]; have := slotBase_ge w slotWords (4 + 3 * (j.val + 1))
          rcases hAnsLoc with hLo | ⟨hHi1, _⟩ <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by unfold Fits at hFitTot1 ⊢; omega) (by rw [hStg5]; unfold Fits; omega)
      (by unfold Fits at hFitTot1 ⊢; omega) (by rw [hOP5]; rcases hAnsLoc with hLo | ⟨_, hHi2⟩ <;> (unfold Fits; omega))
      (by unfold Fits at hFitTot1 ⊢; omega) (by rw [hAO5]; unfold Fits; omega) (by dsimp [r5]; omega)
  rw [hAO5] at hmem6; rw [hAO5, hStg5, hOP5] at htc6; rw [List.length_append] at hSB6
  have hUnpBuf6 : unpackWords w r6.data.mem buf1 (qBits.length + ansBits.length) = qBits ++ ansBits := by
    rw [hmem6, ← List.length_append]; exact unpackWords_writeWords_packBits hw0 c.data.mem buf1 _
  have hMemFits6 : ∀ a, r6.data.mem a < 2 ^ w := by rw [hmem6]; exact memFits_writeWords_packBits hGInv.hMemFits
  have h11DivQA : 11 * ((qBits.length + ansBits.length) / w) ≤ qBits.length + ansBits.length :=
    mul_div_le_of_le (by omega)
  let b2 : CProg r_A := [ .const regOutPtr buf1, .copy regOutLen regSrcB, .copy regStage (sSaveOut j), .const regPaused 1 ]
  have e6_9 := ramExec_straight_noMem (spec := spec) (maxTime := maxTime) (is := b2)
    (by simpa [b2, List.length_append] using hR2) (by omega) rfl
    ⟨hFitBuf1, by unfold Fits; bound_solve, trivial⟩ (by dsimp [b2, r5] at ht6 ⊢; omega)
  let r10 : CCfg r_A := ⟨retPC + 65, ⟨(straightData b2 r6.data).regs, r6.data.mem⟩, r6.time + 4, r6.queries, r6.touched⟩
  have hFr10 := straightData_regs_of_not_mem b2 r6.data
  dsimp only [b2, straightWrittenRegs] at hFr10
  have hOP10 : r10.data.regs regOutPtr = buf1 := by dsimp only [r10, b2]; chain_upd
  have hOL10 : r10.data.regs regOutLen = qBits.length + ansBits.length := by
    dsimp only [r10, b2]; chain_upd; exact hSB6
  have hStg10 : r10.data.regs regStage = c.data.regs (sSaveOut j) := by
    dsimp only [r10, b2]; chain_upd; rw [hfr6 _ (by chain_not_mem), hFr5 _ (by chain_not_mem)]
  have hPs10 : r10.data.regs regPaused = 1 := by dsimp only [r10, b2]; chain_upd
  have hPackFullLen : (packBits w (true :: (qBits ++ ansBits))).length = (qBits.length + ansBits.length) / w + 1 := by
    rw [packBits_length hw0, List.length_cons, List.length_append, wordsFor_succ hw0]
  obtain ⟨r11, e10, hpc11, _, hSB11, hmem11, hq11, htc11, ht11, hfr11⟩ :=
    wordShiftLeft1Code_exec (spec := spec) (maxTime := maxTime) hw2 (by simpa [List.length_append] using hR3) true r10 rfl
      ((hFr10 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans hZ5))
      ((hFr10 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans hO5))
      ((hFr10 _ (by chain_not_mem)).trans ((hfr6 _ (by chain_not_mem)).trans hW5))
      (by simpa using hPs10) (by rw [hOL10]; exact hFitTot1) (fun _ _ => hMemFits6 _)
      (Or.inr (by rw [hStg10, hOL10, hOP10, ← hPackFullLen]; omega))
      (by rw [hOP10, hOL10]; unfold Fits; omega)
      (by rw [hStg10, hOL10, ← hPackFullLen]; unfold Fits; omega)
      (by rw [hOL10]; dsimp [r10, r5] at ht6 ⊢; omega)
  rw [hOP10, hOL10, hStg10] at hmem11 htc11; dsimp only [r10] at hmem11; rw [hUnpBuf6] at hmem11
  rw [hOL10] at hSB11 ht11
  let b4 : CProg r_A := [ .copy regOutLen regSrcB, .copy regRetIdx (sSaveRet j) ]
  have e11_12 := ramExec_straight_noMem (spec := spec) (w := w) (maxTime := maxTime) (is := b4)
    (by simpa [b4, List.length_append] using hR4) (by omega) rfl trivial (by dsimp [b4, r10, r5] at ht11 ht6 ⊢; omega)
  let r13 : CCfg r_A := ⟨retPC + 93, ⟨(straightData b4 r11.data).regs, r11.data.mem⟩, r11.time + 2, r11.queries, r11.touched⟩
  have hFr13 := straightData_regs_of_not_mem b4 r11.data
  dsimp only [b4, straightWrittenRegs] at hFr13
  obtain ⟨r14, e13, hpc14, hfr14, hmem14, hq14, htc14, ht14⟩ :=
    idxTableCode_exec (spec := spec) (maxTime := maxTime) (show sSavePh j ≠ regTmp1 by chain_ne)
      0 phIdx (retPC + 93) faultPC phaseDispPCs hPhLt (by simpa [List.length_append] using hR5) r13 rfl
      (by rw [Nat.zero_add, hFr13 _ (by chain_not_mem), hfr11 _ (by chain_not_mem),
            hFr10 _ (by chain_not_mem), hfr6 _ (by chain_not_mem), hFr5 _ (by chain_not_mem)]; exact hSavePh)
      (by simpa using hFitPh) (by dsimp [r13, r10, r5] at ht11 ht6 ⊢; omega)
  have hFrAll : ∀ rg : CReg r_A,
      rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx, regSrcB,
        regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      r14.data.regs rg = c.data.regs rg := fun rg hrg => by
    rw [hfr14 rg (fun h => hrg (by simp [h])), hFr13 rg (frame_list_subset (by simp) hrg),
      hfr11 rg (frame_list_subset (by simp) hrg), hFr10 rg (frame_list_subset (by simp) hrg),
      hfr6 rg (frame_list_subset (by simp) hrg), hFr5 rg (frame_list_subset (by simp) hrg)]
  have hMem14 : r14.data.mem = writeWords r6.data.mem (c.data.regs (sSaveOut j)) (packBits w (true :: (qBits ++ ansBits))) := by
    rw [hmem14]; exact hmem11
  have hG14 : GlobalStateInv w r14 :=
    globalStateInv_of_frame hGInv hFrAll (by chain_not_mem) (by chain_not_mem) (by chain_not_mem)
      (fun _ => by chain_not_mem) (fun a => by rw [hMem14]; exact memFits_writeWords_packBits hMemFits6 a)
      fun a ha => by
        rw [htc14] at ha; have ha11 := htc11 ha
        simp only [r10, Finset.mem_union, Finset.mem_Ico] at ha11
        rcases ha11 with (ha6 | _) | hIOut
        · have ha5 := htc6 ha6; simp only [r5, Finset.mem_union, Finset.mem_Ico] at ha5
          rcases ha5 with ((ha0 | _) | _) | _
          · exact hGInv.hTouched a ha0
          · omega
          · rcases hAnsLoc with hLo | ⟨_, hHi2⟩ <;> omega
          · omega
        · omega
        · rw [← hPackFullLen] at hIOut; omega
  refine ⟨r14, e05.trans (e5.trans (e6_9.trans (e10.trans (e11_12.trans e13)))), hG14, hpc14,
    by
      rw [hfr14 _ (by chain_ne)]; dsimp only [r13, b4]; chain_upd
      rw [hSB11]; simp [Nat.add_assoc],
    by rw [hfr14 _ (by chain_ne)]; dsimp only [r13, b4]; chain_upd
       rw [hfr11 _ (by chain_not_mem), hFr10 _ (by chain_not_mem), hfr6 _ (by chain_not_mem), hFr5 _ (by chain_not_mem)],
    fun addr hNotBuf1 => by
      rw [hMem14]
      by_cases hInO : c.data.regs (sSaveOut j) ≤ addr ∧
          addr < c.data.regs (sSaveOut j) + (packBits w (true :: (qBits ++ ansBits))).length
      · have hk : addr - c.data.regs (sSaveOut j) < (packBits w (true :: (qBits ++ ansBits))).length := by omega
        rw [show addr = c.data.regs (sSaveOut j) + (addr - c.data.regs (sSaveOut j)) by omega,
          writeWords_in _ _ _ _ hk, writeWords_in _ _ _ _ hk]
      · have hPQA : (packBits w (qBits ++ ansBits)).length ≤ bankSz w := by rw [packBits_length hw0, List.length_append]; exact hBuf1Fit
        rw [writeWords_out _ _ _ _ (by omega), writeWords_out _ _ _ _ (by omega), hmem6, writeWords_out _ _ _ _ (by omega)],
    by rw [hq14]; dsimp [r13]; rw [hq11]; exact hq6,
    by rw [ht14]; dsimp [r13]; dsimp [r10] at ht11; dsimp [r5] at ht6; omega, hFrAll⟩

/-- Per-phase split query budget `(qPrim, qGame, bPrimWords, wPrimExtra)`. -/
structure PhaseQSpec where
  qPrim : ℕ
  qGame : ℕ
  bPrimWords : ℕ
  wPrimExtra : ℕ := 0

@[expose] def PhaseQSpec.qTotal (qs : PhaseQSpec) : ℕ := qs.qPrim + qs.qGame

@[expose] def primCallWords {ιP : Type} {Prim : OracleSpec ιP} [BitCodec Prim.Domain]
    (w : ℕ) (bPrim : Prim.Domain → ℕ) (pq : Prim.Domain) : ℕ :=
  wordsFor w ((BitCodec.encode pq).length + 1) +
    wordsFor w ((BitCodec.encode pq).length + bPrim pq + 1)

theorem primCallWords_ge_req_and_ans {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitPair Prim] [BitPair G]
    {w : ℕ} (hw0 : 0 < w) {bPrim : Prim.Domain → ℕ} (pq : Prim.Domain)
    {a : Prim.Range pq} (ha : ShortAnsAt Prim bPrim pq a) :
    let callerAns := BitCodec.encode (⟨.inl pq, a⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
    wordsFor w ((BitCodec.encode pq).length + 1) + (packBits w callerAns).length ≤
      primCallWords w bPrim pq := by
  intro callerAns
  have hPairLen : callerAns.length ≤ (BitCodec.encode pq).length + bPrim pq + 1 := by
    have hEq : callerAns = false :: BitCodec.encode (⟨pq, a⟩ : Σ q' : Prim.Domain, Prim.Range q') := rfl
    have hSh : (BitCodec.encode (⟨pq, a⟩ : Σ q' : Prim.Domain, Prim.Range q')).length ≤
        (BitCodec.encode pq).length + bPrim pq := ha
    rw [hEq, List.length_cons]; omega
  rw [packBits_length hw0 callerAns]
  exact Nat.add_le_add_left (wordsFor_mono w hPairLen) _

section SplitQSpecs

variable {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G.Domain] [BitPair G]

/-- Split `.inl` (`Prim`) and `.inr` (`G`) query-and-word budget on an answer-restricted phase. -/
@[expose] def SplitQWithin (w : ℕ) (bPrim : Prim.Domain → ℕ) (ansG : G.Domain → ℕ) (bPrimWords : ℕ)
    {α : Type} (t : OCompAns (Prim + G) (ansBudgetSum bPrim ansG) α) : ℕ → ℕ → ℕ → Prop :=
  OracleComp.construct (C := fun _ => ℕ → ℕ → ℕ → Prop) (fun _ _ _ _ => True)
    (fun q _ r qPrim wExtra qGame =>
      match q with
      | .inl _ => ∀ u, r u qPrim wExtra qGame
      | .inr (.inl pq) =>
          let cw := primCallWords w bPrim pq
          1 ≤ qPrim ∧ cw ≤ bPrimWords + wExtra ∧
            ∀ a, r a (qPrim - 1) (wExtra - (cw - bPrimWords)) qGame
      | .inr (.inr _) => 1 ≤ qGame ∧ ∀ a, r a qPrim wExtra (qGame - 1))
    t

theorem splitQWithin_of_bind_pure {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
    {α β : Type} {t : OCompAns (Prim + G) (ansBudgetSum bPrim ansG) α} {g : α → β}
    {qPrim wExtra qGame : ℕ}
    (h : SplitQWithin w bPrim ansG bPrimWords (t >>= fun x => pure (g x)) qPrim wExtra qGame) :
    SplitQWithin w bPrim ansG bPrimWords t qPrim wExtra qGame := by
  induction t using OracleComp.inductionOn generalizing qPrim wExtra qGame with
  | pure _ => trivial
  | query_bind q mx ih =>
      rw [bind_assoc] at h; simp only [SplitQWithin, construct_query_bind] at h ⊢
      rcases q with u | (pq | gq)
      · exact fun v => ih v (h v)
      · exact ⟨h.1, h.2.1, fun a => ih a (h.2.2 a)⟩
      · exact ⟨h.1, fun a => ih a (h.2 a)⟩

private theorem splitQWithin_query_inl {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ}
    {ansG : G.Domain → ℕ} {α : Type} {qPrim wExtra qGame : ℕ} (u : ℕ)
    (k : unifSpec.Range u → OCompAns (Prim + G) (ansBudgetSum bPrim ansG) α)
    (h : SplitQWithin w bPrim ansG bPrimWords
      (LOQA (Prim + G) (ansBudgetSum bPrim ansG) (.inl u) >>= k) qPrim wExtra qGame) :
    ∀ v, SplitQWithin w bPrim ansG bPrimWords (k v) qPrim wExtra qGame := by
  simp only [SplitQWithin, construct_query_bind] at h ⊢; exact fun v => h v

private theorem splitQWithin_query_inr_inl {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ}
    {ansG : G.Domain → ℕ} {α : Type} {qPrim wExtra qGame : ℕ} (pq : Prim.Domain)
    (k : { a : (Prim + G).Range (.inl pq) // ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) (.inl pq) a } →
      OCompAns (Prim + G) (ansBudgetSum bPrim ansG) α)
    (h : SplitQWithin w bPrim ansG bPrimWords
      (LOQA (Prim + G) (ansBudgetSum bPrim ansG) (.inr (.inl pq)) >>= k) qPrim wExtra qGame) :
    let cw := primCallWords w bPrim pq
    1 ≤ qPrim ∧ cw ≤ bPrimWords + wExtra ∧
      ∀ a, SplitQWithin w bPrim ansG bPrimWords (k a) (qPrim - 1) (wExtra - (cw - bPrimWords)) qGame := by
  simp only [SplitQWithin, construct_query_bind] at h ⊢; exact ⟨h.1, h.2.1, fun a => h.2.2 a⟩

private theorem splitQWithin_query_inr_inr {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ}
    {ansG : G.Domain → ℕ} {α : Type} {qPrim wExtra qGame : ℕ} (gq : G.Domain)
    (k : { a : (Prim + G).Range (.inr gq) // ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) (.inr gq) a } →
      OCompAns (Prim + G) (ansBudgetSum bPrim ansG) α)
    (h : SplitQWithin w bPrim ansG bPrimWords
      (LOQA (Prim + G) (ansBudgetSum bPrim ansG) (.inr (.inr gq)) >>= k) qPrim wExtra qGame) :
    1 ≤ qGame ∧ ∀ a, SplitQWithin w bPrim ansG bPrimWords (k a) qPrim wExtra (qGame - 1) := by
  simp only [SplitQWithin, construct_query_bind] at h ⊢; exact ⟨h.1, fun a => h.2 a⟩

end SplitQSpecs

/-- Phase-level split query-and-word budget certificate on `evalRAMPhase`. -/
@[expose] def StagePhaseQBound {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G_out.Domain] [BitPair G_out]
    {r₀ : ℕ} (w : ℕ) (bPrim : Prim.Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    (p₀ : RAMProgram r₀) (T₀ : ℕ) (qs : PhaseQSpec)
    (snap : RAMSnapshot r₀) (bs : List Bool) : Prop :=
  SplitQWithin w bPrim ansG_out qs.bPrimWords
    (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
      (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none p₀ T₀ snap bs))
    qs.qPrim qs.wPrimExtra qs.qGame

@[expose] def stagePrimQueryGlue (w numCallers bPrimWords : ℕ) : ℕ :=
  36 * bPrimWords + 2 * w + 2 * (numCallers + 6) + 200

@[expose] def stageGameQueryGlue (w numCallers n_out nAns_out : ℕ) : ℕ :=
  4 * n_out + 22 * nAns_out + 46 * w + 2 * (numCallers + 6) + 200

@[expose] def stagePhaseCost (w numCallers n_out nAns_out T₀ : ℕ) (qs : PhaseQSpec) : ℕ :=
  2 * T₀ + qs.qPrim * stagePrimQueryGlue w numCallers qs.bPrimWords +
    36 * qs.wPrimExtra + qs.qGame * stageGameQueryGlue w numCallers n_out nAns_out + 20

/-- Transparent phase-certificate triple (`RAMPhaseHaltsStepAt ∧ RAMPhaseCanonQueriesWhere ∧ StagePhaseQBound`). -/
abbrev StagePhaseCert {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G_out.Domain] [BitPair G_out]
    {r₀ : ℕ} (w : ℕ) (bPrim : Prim.Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    (n_out : ℕ) (qPredOut : G_out.Domain → Prop) (p₀ : RAMProgram r₀) (T₀ : ℕ) (qs : PhaseQSpec)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop) (snap : RAMSnapshot r₀) (bs : List Bool) : Prop :=
  RAMPhaseHaltsStepAt (Prim + G_out) w p₀ T₀ qs.qTotal (bankSz w)
      (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) post₀ snap bs ∧
    RAMPhaseCanonQueriesWhere (Prim + G_out) w
      (stageQBufOKWhere Prim G_out n_out qPredOut) p₀ T₀ (ansBudgetSum bPrim ansG_out) snap bs ∧
    StagePhaseQBound Prim G_out w bPrim ansG_out p₀ T₀ qs snap bs

end StageRouterAndPhaseEngine

/-- Dedicated pre-loaded `stageBank w j` register (`fR (16 + 12 * j + 8)`) for `relocCallUnit2`. -/
@[expose] def sBank {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 8, by unfold rChain; omega⟩

local macro "stage_ne" : tactic =>
  `(tactic| ((try dsimp only [sBank]); chain_ne))

local macro "stage_not_mem" : tactic =>
  `(tactic| ((try dsimp only [sBank]); chain_not_mem))

private theorem isSavedAbove_not_mem_work {r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} {xs : List (Fin (linkRegs rChain r_A))}
    (hS : IsSavedAbove primCls depth rg)
    (h : ∀ x ∈ xs, (3 ≤ x.val ∧ x.val < 22 ∧ (x.val < 6 ∨ 10 ≤ x.val)) ∨
      ∃ i : Fin rChain, x = fR i ∧ i.val < 16 + 12 * depth) : rg ∉ xs := by
  intro hM
  rcases h rg hM with ⟨h1, h2, h69⟩ | ⟨i, rfl, hi⟩
  · exact isSavedAbove_ne_of_val hS h1 h2 h69
  · exact isSavedAbove_ne_low_fR hS i hi rfl

private theorem isSavedBelow_not_mem_work {r_A depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} {xs : List (Fin (linkRegs rChain r_A))}
    (hB : IsSavedBelow depth rg)
    (h : ∀ x ∈ xs, x.val < 22 ∨
      ∃ i : Fin rChain, x = fR i ∧ 16 + 12 * depth ≤ i.val ∧ i.val < 16 + 12 * 8) : rg ∉ xs := by
  intro hM
  rcases h rg hM with hLt | ⟨i, rfl, h1, h2⟩
  · exact isSavedBelow_ne_sys hB (k := rg.val) hLt (Fin.ext rfl)
  · exact isSavedBelow_ne_high_fR hB i h1 (by omega) rfl

local macro "savedA_not_mem" hS:term : tactic =>
  `(tactic| (
    refine isSavedAbove_not_mem_work $hS ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | (left; simp only [sysReg, regBank, regBankSz, regAPtr, regALen, regAOut, regOutPtr,
          regOutLen, regStage, regSrcB, regCur, regPaused, regRetIdx, regTmp1, regTmp2, regTmp3,
          Fin.val_mk]; omega)
      | (right
         (try dsimp only [sSaveOut, sSaveRet, sSaveQLen, sSavePh, sFuel1, sFuel2, sMode, sBit, sBank,
           regHubCaller])
         refine ⟨_, rfl, ?_⟩; dsimp only [Fin.val_mk]; omega)))

local macro "savedB_not_mem" hB:term : tactic =>
  `(tactic| (
    refine isSavedBelow_not_mem_work $hB ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | (left; simp only [sysReg, regBank, regBankSz, regAPtr, regALen, regAOut, regOutPtr,
          regOutLen, regStage, regSrcB, regCur, regPaused, regRetIdx, regTmp1, regTmp2, regTmp3,
          Fin.val_mk]; omega)
      | (right
         (try dsimp only [sSaveOut, sSaveRet, sSaveQLen, sSavePh, sFuel1, sFuel2, sMode, sBit, sBank])
         refine ⟨_, rfl, ?_, ?_⟩ <;> (dsimp only [Fin.val_mk]; omega))))

private theorem isSavedMemBelow_not_slot {w slotWords depth s a : ℕ}
    (hDepth : depth ≤ 8) (hs : 3 + 3 * depth ≤ s) (h : IsSavedMemBelow w slotWords depth a) :
    a < slotBase w slotWords s := by
  have hLt := isSavedMemBelow_not_highSlot hDepth h
  unfold slotBase at hLt ⊢
  have : (3 + 3 * depth) * slotWords ≤ s * slotWords := by bound_solve
  omega

private theorem stagePhase_mkGInv {r₀ r_A w bankBase : ℕ} {c_L : CCfg r_A} {d₀ : RAMData r₀}
    (hDF : RAMDataFits w d₀) (hBM : ∀ u < bankSz w, c_L.data.mem (bankBase + u) = d₀.mem u)
    (hZ : c_L.data.regs regZero = 0) (hO : c_L.data.regs regOne = 1) (hW : c_L.data.regs regW = w)
    (hMO : ∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → c_L.data.mem addr < 2 ^ w)
    (hTc : ∀ addr ∈ c_L.touched, addr < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) : GlobalStateInv w c_L :=
  ⟨hZ, hO, hW, fun a => by
    by_cases hIn : bankBase ≤ a ∧ a < bankBase + bankSz w
    · have hu : a - bankBase < bankSz w := by omega
      rw [show a = bankBase + (a - bankBase) by omega, hBM _ hu]; exact hDF.2 _
    · exact hMO a (by omega), hTc, hCF⟩

private theorem stagePhase_savedA_not_stage {r_A : ℕ} {primCls : Fin 4} {j : Fin 8} {rg : CReg r_A}
    (hS : IsSavedAbove primCls (j.val + 1) rg) :
    rg ≠ sSavePh j ∧ rg ≠ sSaveOut j ∧ rg ≠ sSaveRet j ∧ rg ≠ sSaveQLen j :=
  ⟨isSavedAbove_ne_low_fR hS _ (by dsimp; omega), isSavedAbove_ne_low_fR hS _ (by dsimp; omega),
   isSavedAbove_ne_low_fR hS _ (by dsimp; omega), isSavedAbove_ne_low_fR hS _ (by dsimp; omega)⟩

private theorem stagePhase_savedB_not_stage {r_A : ℕ} {j : Fin 8} {rg : CReg r_A}
    (hB : IsSavedBelow j.val rg) :
    rg ≠ sSavePh j ∧ rg ≠ sSaveOut j ∧ rg ≠ sSaveRet j ∧ rg ≠ sSaveQLen j ∧ rg ≠ regHubCaller hrChain := by
  refine ⟨isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega),
    isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega),
    isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega),
    isSavedBelow_ne_high_fR hB _ (by dsimp; omega) (by dsimp; omega), ?_⟩
  rcases hB with ⟨k, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (fR_ne_fA _ k).symm
  · intro hEq; have := congrArg Fin.val (fR_injective hEq)
    dsimp only [regHubCaller, Fin.val_mk] at this; rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private theorem stagePhase_ctrl_ne_stage {r_A : ℕ} {j : Fin 8} (rC : CReg r_A)
    (hrC : rC = sFuel1 j ∨ rC = sFuel2 j ∨ rC = sMode j ∨ rC = sBit j ∨ rC = sBank j) :
    rC ≠ sSavePh j ∧ rC ≠ sSaveOut j ∧ rC ≠ sSaveRet j ∧ rC ≠ sSaveQLen j ∧ rC ≠ regHubCaller hrChain := by
  rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by stage_ne, by stage_ne, by stage_ne, by stage_ne, by stage_ne⟩

private abbrev StageParentPres {r_A : ℕ} (w slotWords : ℕ) (primCls : Fin 4) (j : Fin 8)
    {σ_ext : Type} (parentInv : σ_ext → CCfg r_A → Prop) : Prop :=
  ∀ {st : σ_ext} {c₁ c₂ : CCfg r_A}, parentInv st c₁ →
    (∀ rg, IsSavedAbove primCls (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) →
    parentInv st c₂

private abbrev StageLocalPres {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (localInv : CCfg r_A → Prop) : Prop :=
  ∀ {c₁ c₂ : CCfg r_A}, localInv c₁ →
    (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
    c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) → c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
    c₂.data.regs (sMode j) = c₁.data.regs (sMode j) → c₂.data.regs (sBit j) = c₁.data.regs (sBit j) →
    localInv c₂

private abbrev StageStepGameOK {ιG ιOut : Type} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G_out.Domain] [BitPair G_out] [BitCodec spec_out.Domain] [BitPair spec_out]
    (ansG_out : G_out.Domain → ℕ) (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    {r_A : ℕ} (w slotWords maxTime rawBridgePC qUpPC n_out : ℕ) (qPredOut : G_out.Domain → Prop)
    (p : CProg r_A) (j : Fin 8) {σ_ext β : Type} (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop)
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β)) : Prop :=
  ∀ (gq : G_out.Domain) (st : σ_ext) (cap0 cap1 bRem : ℕ) (c_up : CCfg r_A)
    (K_after : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext → OCompAns spec_out ansOut β),
    qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
    GlobalStateInv w c_up → parentInv st c_up →
    c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 → c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords (j.val + 1) →
    c_up.data.regs regOutLen = (BitCodec.encode gq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords (j.val + 1)) (BitCodec.encode gq).length = BitCodec.encode gq →
    c_up.time + bRem + parentReserve st ≤ maxTime →
    (∀ (ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a }) (ansBits : List Bool)
       (st' : σ_ext) (cap0' cap1' : ℕ) (cRet : CCfg r_A),
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG_out gq → GlobalStateInv w cRet → parentInv st' cRet →
      cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
      cRet.pc = rawBridgePC + 58 → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + (j.val + 1)) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow (j.val + 1) rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime → c_up.queries ≤ cRet.queries →
      CoupQB clsP Rel_final cap0' cap1' (SimExec spec_out ansOut w p maxTime cRet) (K_after ans st')) →
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_up) (stepGame gq st K_after)

private abbrev StageExitOK {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitPair spec_out]
    (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    {r_A : ℕ} (w maxTime hDonePC : ℕ) (p : CProg r_A) (j : Fin 8) {σ_ext β : Type}
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop)
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β) : Prop :=
  ∀ (b : Bool) (st : σ_ext) (cap0 cap1 : ℕ) (c_done : CCfg r_A),
    GlobalStateInv w c_done → parentInv st c_done →
    c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 → c_done.pc = hDonePC →
    Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
    (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr) (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
      x < (4 + (j.val + 1)) * bankSz w) →
    decodeOrDefault false (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
    c_done.time + parentReserve st ≤ maxTime →
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_done) (K_halt b st)

private abbrev AdvSubStepGameOK {ιG ιOut : Type} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G_out.Domain] [BitPair G_out] [BitCodec spec_out.Domain] [BitPair spec_out]
    (ansG_out : G_out.Domain → ℕ) (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    {r_A : ℕ} (w slotWords maxTime qRetPC qUpPC n_out : ℕ) (qPredOut : G_out.Domain → Prop)
    (p : CProg r_A) (j : Fin 8) {σ_ext β : Type} (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop)
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β)) : Prop :=
  ∀ (gq : G_out.Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ) (c_up : CCfg r_A)
    (K_after : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext → OCompAns spec_out ansOut β),
    qPredOut gq → (BitCodec.encode gq).length ≤ n_out → GlobalStateInv w c_up → parentInv st c_up →
    c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 → c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords (j.val + 1) →
    c_up.data.regs regOutLen = (BitCodec.encode gq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords (j.val + 1)) (BitCodec.encode gq).length = BitCodec.encode gq →
    c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ 0 →
    (∀ (ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a }) (ansBits : List Bool)
      (st' : σ_ext) (cap0' cap1' qParent : ℕ) (cRet : CCfg r_A),
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG_out gq → GlobalStateInv w cRet → parentInv st' cRet →
      cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
      cRet.pc = qRetPC → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + (j.val + 1)) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow (j.val + 1) rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime → cRet.queries = c_up.queries + qParent →
      CoupQB clsP Rel_final cap0' cap1' (SimExec spec_out ansOut w p maxTime cRet) (K_after ans st')) →
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_up) (stepGame gq st K_after)

private abbrev AdvSubExitOK {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitPair spec_out]
    (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    {r_A : ℕ} (w maxTime hDonePC : ℕ) (p : CProg r_A) (j : Fin 8) {σ_ext β : Type}
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop)
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β) : Prop :=
  ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ) (c_done : CCfg r_A),
    GlobalStateInv w c_done → parentInv st c_done →
    c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 → c_done.pc = hDonePC →
    Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
    (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
      x < (4 + (j.val + 1)) * bankSz w) →
    decodeOrDefault false
      (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
    c_done.time + parentReserve st ≤ maxTime → qUsed ≤ 0 →
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_done) (K_halt b st)

private theorem stageStepGame_of_advSub {ιG ιOut : Type} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G_out.Domain] [BitPair G_out] [BitCodec spec_out.Domain] [BitPair spec_out]
    {ansG_out : G_out.Domain → ℕ} {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {r_A w slotWords maxTime rawBridgePC qUpPC qRetPC n_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {p : CProg r_A} {j : Fin 8} {σ_ext β : Type} {Rel_final : Option (List Bool × CCfg r_A) → β → Prop}
    {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → CCfg r_A → Prop}
    {stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β)} (hPC : qRetPC = rawBridgePC + 58)
    (hStepGame : AdvSubStepGameOK ansG_out ansOut clsP w slotWords maxTime qRetPC qUpPC
      n_out qPredOut p j Rel_final parentReserve parentInv stepGame) :
    StageStepGameOK ansG_out ansOut clsP w slotWords maxTime rawBridgePC qUpPC
      n_out qPredOut p j Rel_final parentReserve parentInv stepGame :=
  fun wq st c0 c1 bRem c_up K_after hPred hLen hGU hPU hC0U hC1U hpcU hOPU hOLU hUnpU hTU hCont =>
    hStepGame wq st c0 c1 bRem 0 c_up K_after hPred hLen hGU hPU hC0U hC1U hpcU hOPU hOLU hUnpU hTU
      (Nat.zero_le _) fun ans ansBits st' c0' c1' _ cRet hCat hAnsL hGR hPR hC0R hC1R hpcR hALR
        hUnpR hLoR hLocR hSBR hSMBR hTR hQR =>
      hCont ans ansBits st' c0' c1' cRet hCat hAnsL hGR hPR hC0R hC1R (hpcR.trans hPC) hALR hUnpR
        hLoR hLocR hSBR hSMBR hTR (by omega)

private theorem globalStateInv_after_extractBoolBit {r_A w slotWords : ℕ} (hw0 : 0 < w) (j : Fin 8)
    {c_done c_eb : CCfg r_A} (hGDone : GlobalStateInv w c_done)
    (hFrEB : ∀ rg, rg ≠ sBit j → c_eb.data.regs rg = c_done.data.regs rg)
    (hmemEB : c_eb.data.mem = c_done.data.mem)
    (hTcZ : c_done.data.regs regALen = 0 → c_eb.touched = c_done.touched)
    (hTcSub : c_eb.touched ⊆ insert (c_done.data.regs regAPtr) c_done.touched)
    (hIcoDone : ∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
      x < (4 + j.val) * bankSz w ∨
        (slotBase w slotWords (4 + 3 * j.val) ≤ x ∧ x < 15 * bankSz w)) :
    GlobalStateInv w c_eb :=
  globalStateInv_of_frame hGDone (written := [sBit j])
    (fun rg hrg => hFrEB rg (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; exact hrg))
    (by stage_not_mem) (by stage_not_mem) (by stage_not_mem) (fun _ => by stage_not_mem)
    (fun a => by rw [hmemEB]; exact hGDone.hMemFits a) fun a ha => by
      by_cases hAL0 : c_done.data.regs regALen = 0
      · rw [hTcZ hAL0] at ha; exact hGDone.hTouched a ha
      · rcases Finset.mem_insert.1 (hTcSub ha) with rfl | ha0
        · have hWFPos := wordsFor_pos_of_pos hw0 (n := c_done.data.regs regALen) (by omega)
          have hLt := hIcoDone (c_done.data.regs regAPtr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          have : (4 + j.val) * bankSz w ≤ 15 * bankSz w := by bound_solve
          omega
        · exact hGDone.hTouched a ha0

private structure StagePhaseInv {r_A : ℕ} (w : ℕ) (j : Fin 8) {σ_ext : Type}
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop) (localInv : CCfg r_A → Prop)
    (maxTime postReserve startQueries primGlue gameGlue tRem qPrim wExtra qGame c0 c1 : ℕ)
    (st : σ_ext) (c_L : CCfg r_A) : Prop where
  hZero : c_L.data.regs regZero = 0
  hOne : c_L.data.regs regOne = 1
  hW : c_L.data.regs regW = w
  hMemOut : ∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c_L.data.mem addr < 2 ^ w
  hTouched : ∀ addr ∈ c_L.touched, addr < 15 * bankSz w
  hCaps : ∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))
  hParent : parentInv st c_L
  hLocal : localInv c_L
  hC0 : c_L.data.regs (capReg 0) = c0
  hC1 : c_L.data.regs (capReg 1) = c1
  hBank : c_L.data.regs (sBank j) = stageBank w j
  hQ : startQueries ≤ c_L.queries
  hTime : c_L.time + (2 * tRem + qPrim * primGlue + 36 * wExtra + qGame * gameGlue + 20) +
    postReserve + parentReserve st ≤ maxTime

private theorem stagePhaseInv_after_ret {r₀ r_A w slotWords : ℕ} {primCls : Fin 4} {j : Fin 8}
    (hr₀ : r₀ ≤ 256) {σ_ext : Type} {parentReserve : σ_ext → ℕ}
    {parentInv : σ_ext → CCfg r_A → Prop} (hParentPres : StageParentPres w slotWords primCls j parentInv)
    {localInv : CCfg r_A → Prop} (hLocalPres : StageLocalPres w slotWords j localInv)
    {maxTime postReserve startQueries primGlue gameGlue tRem qPrim wExtra qGame c0 c1 : ℕ}
    {st : σ_ext} {c_mid : CCfg r_A} (hGMid : GlobalStateInv w c_mid) (hPMid : parentInv st c_mid)
    (hLMid : localInv c_mid) (hC0Mid : c_mid.data.regs (capReg 0) = c0)
    (hC1Mid : c_mid.data.regs (capReg 1) = c1) (hBkMid : c_mid.data.regs (sBank j) = stageBank w j)
    (hQMid : startQueries ≤ c_mid.queries) (outLen : Fin r₀)
    (hTimeMid : c_mid.time + (2 * w + 4) +
      (2 * tRem + qPrim * primGlue + 36 * wExtra + qGame * gameGlue + 20) +
      postReserve + parentReserve st ≤ maxTime)
    (c_L' : CCfg r_A) (htL' : c_L'.time ≤ c_mid.time + (2 * w + 4))
    (hqL' : c_L'.queries = c_mid.queries) (htcL' : c_L'.touched = c_mid.touched)
    (hmemL' : c_L'.data.mem = c_mid.data.mem)
    (hFrL' : ∀ rg, rg ≠ regTmp1 → rg ≠ fR (embStage j hr₀ outLen) → c_L'.data.regs rg = c_mid.data.regs rg) :
    StagePhaseInv w j parentReserve parentInv localInv
      maxTime postReserve startQueries primGlue gameGlue tRem qPrim wExtra qGame c0 c1 st c_L' :=
  ⟨(hFrL' _ (by stage_ne) (by stage_ne)).trans hGMid.hZero,
   (hFrL' _ (by stage_ne) (by stage_ne)).trans hGMid.hOne,
   (hFrL' _ (by stage_ne) (by stage_ne)).trans hGMid.hW,
   fun addr _ => by rw [hmemL']; exact hGMid.hMemFits addr,
   fun addr ha => by rw [htcL'] at ha; exact hGMid.hTouched addr ha,
   fun cls => by rw [hFrL' _ (by stage_ne) (by stage_ne)]; exact hGMid.hCapsFit cls,
   hParentPres hPMid
     (fun rg hS => hFrL' rg (fun h => by rw [h] at hS; chain_saved_work hS)
       (isSavedAbove_ne_embStage hS j (Nat.lt_succ_self _) hr₀ outLen))
     (fun addr _ => congrFun hmemL' addr),
   hLocalPres hLMid
     (fun rg hB => hFrL' rg (isSavedBelow_ne_sys hB (by decide))
       (isSavedBelow_ne_embStage hB j le_rfl hr₀ outLen))
     (fun addr _ => congrFun hmemL' addr)
     (hFrL' _ (by stage_ne) (by stage_ne)) (hFrL' _ (by stage_ne) (by stage_ne))
     (hFrL' _ (by stage_ne) (by stage_ne)) (hFrL' _ (by stage_ne) (by stage_ne)),
   (hFrL' _ (by stage_ne) (by stage_ne)).trans hC0Mid,
   (hFrL' _ (by stage_ne) (by stage_ne)).trans hC1Mid,
   (hFrL' _ (by stage_ne) (by stage_ne)).trans hBkMid,
   by rw [hqL']; exact hQMid, by clear * - hTimeMid htL'; omega⟩

private structure StageRunEnv {ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G_out.Domain] [BitPair G_out]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {bPrim : Prim.Domain → ℕ} {ansG_out : G_out.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : PrimEnv Prim bPrim spec_out ansOut mode clsP)
    (r_A w slotWords maxTime subNumCallers n_out nAns_out : ℕ)
    (qPredOut : G_out.Domain → Prop) (p : CProg r_A) (j : Fin 8) (σ_ext β : Type)
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop)
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β)) where
  abortPC : ℕ
  dPC : ℕ
  faultPC : ℕ
  rawBridgePC : ℕ
  qUpPC : ℕ
  phaseDispPCs : List ℕ
  subRets : List ℕ
  extraRets : List ℕ
  hLawPrim : LawfulBitCodec Prim.Domain
  hLawOut : LawfulBitCodec G_out.Domain
  hPE_QB : PrimEnvQB PE
  G_geom : BankGeom w slotWords
  hMode : ModeSpec mode spec_out w clsP
  hSubRetsLen : subRets.length = subNumCallers
  hPhLe6 : phaseDispPCs.length ≤ 6
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    ((subRets ++ phaseDispPCs) ++ extraRets) faultPC p
  hCallerFit : Fits w ((subNumCallers + phaseDispPCs.length) + extraRets.length)
  hSlotOut : wordsFor w n_out ≤ slotWords
  hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out
  hFitTotOut : Fits w (n_out + nAns_out + 1)
  hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w
  pRawBr : ProgAt p rawBridgePC
    (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC)
  hParentPres : StageParentPres w slotWords PE.primCls j parentInv
  hStepGame : StageStepGameOK ansG_out ansOut clsP w slotWords maxTime rawBridgePC qUpPC
    n_out qPredOut p j Rel_final parentReserve parentInv stepGame

private theorem stagePhase_mkGInv_of_pre {r₀ r_A w : ℕ} {j : Fin 8} {σ_ext : Type}
    {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → CCfg r_A → Prop} {localInv : CCfg r_A → Prop}
    {maxTime postReserve startQueries primGlue gameGlue tRem qP wE qG c0 c1 : ℕ} {st : σ_ext}
    {c_pre c_q : CCfg r_A} {d₀ : RAMData r₀} {ws : List (CReg r_A)}
    (hInv : StagePhaseInv w j parentReserve parentInv localInv
      maxTime postReserve startQueries primGlue gameGlue tRem qP wE qG c0 c1 st c_pre)
    (hFits : RAMDataFits w d₀) (hBM : ∀ u < bankSz w, c_q.data.mem (stageBank w j + u) = d₀.mem u)
    (hFr : ∀ rg, rg ∉ ws → c_q.data.regs rg = c_pre.data.regs rg)
    (hZ : regZero ∉ ws) (hO : regOne ∉ ws) (hW : regW ∉ ws) (hCap : ∀ cls : Fin 4, capReg cls ∉ ws)
    (hMem : c_q.data.mem = c_pre.data.mem) (hTc : c_q.touched = c_pre.touched) : GlobalStateInv w c_q :=
  stagePhase_mkGInv hFits hBM
    ((hFr _ hZ).trans hInv.hZero) ((hFr _ hO).trans hInv.hOne) ((hFr _ hW).trans hInv.hW)
    (fun addr hOut => by rw [hMem]; exact hInv.hMemOut addr hOut)
    (fun addr ha => by rw [hTc] at ha; exact hInv.hTouched addr ha)
    (fun cls => by rw [hFr _ (hCap cls)]; exact hInv.hCaps cls)

section StagePhaseEngine

variable {ιP ιG ιOut : Type}
  {Prim : OracleSpec ιP} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G_out.Domain] [BitPair G_out]
  [BitCodec spec_out.Domain] [BitPair spec_out]
  {bPrim : Prim.Domain → ℕ} {ansG_out : G_out.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
  {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {PE : PrimEnv Prim bPrim spec_out ansOut mode clsP}
  {r₀ r_A w slotWords maxTime subNumCallers n_out nAns_out : ℕ}
  {qPredOut : G_out.Domain → Prop} {p : CProg r_A} {j : Fin 8} {σ_ext β : Type}
  {Rel_final : Option (List Bool × CCfg r_A) → β → Prop}
  {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → CCfg r_A → Prop}
  {stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β)}

private theorem stagePhase_hQueryPrim (hr₀ : r₀ ≤ 256)
    (E : StageRunEnv PE r_A w slotWords maxTime subNumCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame)
    {unitPC routerPC phIdx T₀ Q₀ postReserve startQueries : ℕ} {qs : PhaseQSpec}
    (p₀ : RAMProgram r₀) (localInv : CCfg r_A → Prop) (hLocalPres : StageLocalPres w slotWords j localInv)
    (hPhLt : phIdx < E.phaseDispPCs.length) (hPhDisp : E.phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hT₀Bank : T₀ ≤ bankSz w) (hwT₀ : w * T₀ < 2 ^ w)
    (hProgRouter : ProgAt p routerPC
      (stagePhaseRouterCode j phIdx (subNumCallers + phIdx)
        (PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC)) :
    let primGlue := stagePrimQueryGlue w subNumCallers qs.bPrimWords
    let gameGlue := stageGameQueryGlue w subNumCallers n_out nAns_out
    let Inv_ext := fun tRem (q : ℕ × ℕ × ℕ) => StagePhaseInv w j parentReserve parentInv localInv
      maxTime postReserve startQueries primGlue gameGlue tRem q.1 q.2.1 q.2.2
    ∀ (q : ℕ × ℕ × ℕ) (c0 c1 : ℕ) (st : σ_ext) (c₀_q : RAMCfg r₀) (c_q : CCfg r_A)
      (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
      (pq : Prim.Domain) (rem : List Bool)
      (K_after : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } → OCompAns spec_out ansOut β),
      RAMDataFits w c₀_q.data → (1 ≤ q.1 ∧ primCallWords w bPrim pq ≤ qs.bPrimWords + q.2.1) →
      AutoLinkNativeRelocCall.RelocCallQSiteOK (Prim := Prim) (G := G_out) (bankSz w) p₀ w T₀ Q₀
        (stageQBufOKWhere Prim G_out n_out qPredOut) c₀_q ptr len outR outLen k hk (.inl pq) rem
        ((∀ ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a },
          let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G_out).Range q')
          c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length ≤ T₀ ∧
          Fits w bits.length ∧
          (∀ x ∈ Finset.Ico (c₀_q.data.regs outR) (c₀_q.data.regs outR + (packBits w bits).length), x < bankSz w)) →
        AutoLinkNativeRelocCall.RelocCallQStateOK (embStage j hr₀) (stageBank w j) (bankSz w) routerPC w T₀
          Inv_ext q c0 c1 st c₀_q c_q ptr len outR k
          ((∀ (ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a }) (c_d : CCfg r_A),
            AutoLinkNativeRelocCall.RelocCallDispCont (spec_out := spec_out) (ansOut := ansOut) (clsP := clsP)
              (embStage j hr₀) (stageBank w j) (bankSz w) (relocCallDispPC2 unitPC p₀) w T₀ maxTime
              p Inv_ext Rel_final c₀_q len outR outLen k
              (q.1 - 1, q.2.1 - (primCallWords w bPrim pq - qs.bPrimWords), q.2.2) (c0 - 1) c1 st c_d
              (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G_out).Range q')) (K_after ans)) →
          IsQueryBoundP (PE.simPrim pq >>= K_after) (fun q => liftPred (clsP 0) q = true) c0 →
          IsQueryBoundP (PE.simPrim pq >>= K_after) (fun q => liftPred (clsP 1) q = true) c1 →
          CoupPure Rel_final (SimExec spec_out ansOut w p maxTime c_q) (PE.simPrim pq >>= K_after))) := by
  intro primGlue gameGlue Inv_ext ⟨qPrim, wExtra, qGame⟩ c0 c1 st c₀_q c_q ptr len outR outLen k hk pq rem K_after
    hFitsQ ⟨hQP1, hCW⟩ _ _ hPreTQ _ hQBQ hDecQ _ hAnsQ hpcQ _ hALQ _ hAPHiQ hUnpQ hAOQ hRIQ hRegsQ hMemBankQ
    ⟨c_pre, hInvPre, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hCont hQB0 hQB1
  have hw2 : 2 ≤ w := by have := E.G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hPrimCls0 : PE.primCls = 0 := E.hPE_QB.hPrimCls0
  let bankBase := stageBank w j
  have hBankEnd12 : bankBase + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hCallerLt : subNumCallers + phIdx < ((E.subRets ++ E.phaseDispPCs) ++ E.extraRets).length := by
    have := E.hSubRetsLen; list_solve
  have hCallerTgt : ((E.subRets ++ E.phaseDispPCs) ++ E.extraRets)[subNumCallers + phIdx]'hCallerLt =
      relocCallDispPC2 unitPC p₀ := by
    rw [List.getElem_append_left (by simp [E.hSubRetsLen]; omega),
      List.getElem_append_right (by rw [E.hSubRetsLen]; omega)]
    simpa [E.hSubRetsLen, Nat.add_sub_cancel_left] using hPhDisp
  have hFitCaller : Fits w (subNumCallers + phIdx) := by
    have := E.hCallerFit; unfold Fits at this ⊢; omega
  have hFitPh : Fits w phIdx := by unfold Fits at hFitCaller ⊢; omega
  dsimp only [Inv_ext] at hInvPre ⊢; have hTPre := hInvPre.hTime
  let cw := primCallWords w bPrim pq; let usedExtra := cw - qs.bPrimWords
  have hGQ := stagePhase_mkGInv_of_pre hInvPre hFitsQ hMemBankQ hFrQ
    (by stage_not_mem) (by stage_not_mem) (by stage_not_mem) (fun _ => by stage_not_mem) hmemQ htcQ
  obtain ⟨hBsFalseEq, _, hLenEqP⟩ := decode_inl_of_stageQBufOKWhere E.hLawPrim (unpackWords_length hw0 _ _ _) hQBQ hDecQ
  have hWFPosP := wordsFor_pos_of_pos hw0 (n := c_q.data.regs regALen) (by omega)
  have hReqWordsLeCW : wordsFor w (c₀_q.data.regs len) ≤ cw := by rw [hLenEqP]; exact Nat.le_add_right _ _
  have hPrimSplit : qPrim * primGlue = (qPrim - 1) * primGlue + primGlue := by
    cases qPrim with | zero => omega | succ m => simp [Nat.succ_mul]
  have hExtraSplit : 36 * wExtra = 36 * (wExtra - usedExtra) + 36 * usedExtra := by dsimp only [usedExtra] at hCW ⊢; omega
  have hGlueCW : 36 * cw + 2 * w + 2 * (subNumCallers + 6) + 200 ≤ primGlue + 36 * usedExtra := by
    dsimp only [primGlue, stagePrimQueryGlue, usedExtra]; omega
  obtain ⟨c_rt, hExRt, hGRt, hpcRt, _, hHCRt, hFrRt, hmemRt, hqRt, htRt⟩ :=
    stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) j E.G_geom hFitPh hFitCaller
      hProgRouter c_q hpcQ hGQ (by omega) (hUnpQ.trans hBsFalseEq)
      (by clear * - hTPre htQ hPrimSplit hExtraSplit hGlueCW; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hpcRt
  have hAPRt := hFrRt regAPtr (by stage_ne) (by stage_ne) (by stage_ne)
  have hALRt := hFrRt regALen (by stage_ne) (by stage_ne) (by stage_ne)
  have hAORt := hFrRt regAOut (by stage_ne) (by stage_ne) (by stage_ne)
  have hRIRt := hFrRt regRetIdx (by stage_ne) (by stage_ne) (by stage_ne)
  have hC0Rt := (hFrRt (capReg 0) (by stage_ne) (by stage_ne) (by stage_ne)).trans ((hFrQ _ (by stage_not_mem)).trans hInvPre.hC0)
  have hC1Rt := (hFrRt (capReg 1) (by stage_ne) (by stage_ne) (by stage_ne)).trans ((hFrQ _ (by stage_not_mem)).trans hInvPre.hC1)
  obtain ⟨hFitLen1, hWLen1⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := c₀_q.data.regs len) hw2 hT₀Bank hwT₀ (by omega)
  obtain ⟨hCap0Pos, hNextQB⟩ := E.hPE_QB.hSimQB pq K_after c0 c1 hQB0 hQB1
  have hPhLe6 := E.hPhLe6
  obtain ⟨nextC, hSimP, hPropsP⟩ :=
    PE.exec_midPrim (G := G_out) E.G_geom E.hMode hCallerLt E.H c_rt hGRt hpcRt hHCRt
      (by rw [hPrimCls0, hC0Rt]; exact hCap0Pos) (by rw [hAPRt, hALRt]; omega)
      (by rw [hALRt, hALQ]; exact hFitLen1) (by rw [hALRt, hALQ]; exact hWLen1)
      (by rw [hmemRt, hAPRt, hALRt, hUnpQ]; exact hDecQ)
      (fun a ha => by
        obtain ⟨hTAns, _, hIcoAns⟩ := hAnsQ ⟨a, ha⟩
        let callerAns := BitCodec.encode (⟨.inl pq, a⟩ : Σ q' : (Prim + G_out).Domain, (Prim + G_out).Range q')
        have hPBL := packBits_length hw0 callerAns
        have hTotCW : wordsFor w (c₀_q.data.regs len) + (packBits w callerAns).length ≤ cw := by
          rw [hLenEqP]; exact primCallWords_ge_req_and_ans (G := G_out) hw0 pq ha
        obtain ⟨hFA1, hWA1⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := callerAns.length) hw2 hT₀Bank hwT₀
          (by rw [← hPBL]; dsimp only [callerAns] at hTAns ⊢; omega)
        have hOutBankAns : c_rt.data.regs regAOut + (packBits w callerAns).length ≤ bankBase + bankSz w := by
          rw [hAORt, hAOQ]; exact outBank_bound_of_ico hIcoAns
        refine ⟨hFA1, hWA1, le_trans hOutBankAns hBankEnd12, ?_⟩
        rw [hALRt, hALQ]; dsimp only [callerAns] at hTotCW
        clear * - hTPre htQ htRt hTotCW hPrimSplit hExtraSplit hGlueCW hPhLt hPhLe6; omega)
      (by rw [hALRt, hALQ]; clear * - hTPre htQ htRt hReqWordsLeCW hPrimSplit hExtraSplit hGlueCW; omega)
  rw [hExRt, hSimP]
  refine CoupPure.bind (CoupPure.refl (PE.simPrim pq)) fun ans₁ ans₂ hEqAns => ?_
  subst hEqAns
  obtain ⟨hGNext, hpcNext, hOLNext, _, hCapNext, hSavedNext, hInNext, hOutNext, hqNext, htNext⟩ := hPropsP ans₁
  obtain ⟨hTAns, _, hIcoAns⟩ := hAnsQ ans₁
  let bits := BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q' : (Prim + G_out).Domain, (Prim + G_out).Range q')
  let ws := packBits w bits
  have hTotCW₁ : wordsFor w (c₀_q.data.regs len) + ws.length ≤ cw := by
    rw [hLenEqP]; exact primCallWords_ge_req_and_ans (G := G_out) hw0 pq ans₁.2
  have hOutBankAns : c_rt.data.regs regAOut + ws.length ≤ bankBase + bankSz w := by
    rw [hAORt, hAOQ]; exact outBank_bound_of_ico hIcoAns
  have hNextMemW : ∀ addr, (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
      (nextC ans₁).data.mem addr = (writeWords c_rt.data.mem (c_rt.data.regs regAOut) ws) addr := fun addr hNotHub => by
    by_cases hInW : c_rt.data.regs regAOut ≤ addr ∧ addr < c_rt.data.regs regAOut + ws.length
    · have hj : addr - c_rt.data.regs regAOut < ws.length := by omega
      rw [show addr = c_rt.data.regs regAOut + (addr - c_rt.data.regs regAOut) by omega,
        hInNext _ hj, writeWords_in _ _ _ _ hj]
    · dsimp only [ws, bits] at hInW
      rw [hOutNext addr hNotHub (by omega), writeWords_out _ _ _ _ (by dsimp only [ws, bits]; omega)]
  have hBankEq := writeWords_bank_eq (bankBase := bankBase) (bankSize := bankSz w)
    (outR := c₀_q.data.regs outR) (mem_R := c₀_q.data.mem) (mem_L := c_rt.data.mem) (ws := ws)
    (fun u hu => by rw [hmemRt]; exact hMemBankQ u hu) hIcoAns
  dsimp only at hBankEq
  rw [show (if c₀_q.data.regs outR < bankSz w then c₀_q.data.regs outR + bankBase else bankBase) =
    c_rt.data.regs regAOut by rw [hAORt, hAOQ]] at hBankEq
  have hCtrlNext : ∀ rC : CReg r_A,
      (rC = sFuel1 j ∨ rC = sFuel2 j ∨ rC = sMode j ∨ rC = sBit j ∨ rC = sBank j) →
      (nextC ans₁).data.regs rC = c_pre.data.regs rC := fun rC hrC => by
    obtain ⟨n1, _, _, _, nHC⟩ := stagePhase_ctrl_ne_stage rC hrC
    rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [sFuel1, sFuel2, sMode, sBit, sBank] at n1 nHC ⊢;
       rw [hSavedNext _ (isHubSavedReg_fR hrChain PE.primCls _ (by dsimp; omega) (by dsimp; omega)),
         hFrRt _ n1 nHC (by stage_ne), hFrQ _ (by stage_not_mem)])
  have hAO_ge : bankBase ≤ c_rt.data.regs regAOut := by rw [hAORt, hAOQ]; cond_solve!
  have hPNext : parentInv st (nextC ans₁) :=
    E.hParentPres hInvPre.hParent
      (fun rg hS => by
        obtain ⟨n1, _, _, _⟩ := stagePhase_savedA_not_stage hS
        rw [hSavedNext rg (isHubSavedReg_of_isSavedAbove hS),
          hFrRt rg n1 (isSavedAbove_ne_low_fR hS _ (by dsimp [regHubCaller]; omega))
            (fun h => by rw [h] at hS; chain_saved_work hS), hFrQ rg (by savedA_not_mem hS)])
      (fun addr hM => by
        have := isSavedMemAbove_not_stageBank j hM
        rw [hNextMemW addr (isSavedMemAbove_not_hub E.G_geom hM), writeWords_out _ _ _ _ (by omega), hmemRt, hmemQ])
  have hLNext : localInv (nextC ans₁) :=
    hLocalPres hInvPre.hLocal
      (fun rg hB => by
        obtain ⟨n1, _, _, _, nHC⟩ := stagePhase_savedB_not_stage hB
        rw [hSavedNext rg (isHubSavedReg_of_isSavedBelow PE.primCls hB),
          hFrRt rg n1 nHC (isSavedBelow_ne_sys hB (by decide)), hFrQ rg (by savedB_not_mem hB)])
      (fun addr hM => by
        have := isSavedMemBelow_not_stageBank j le_rfl hM
        rw [hNextMemW addr (isSavedMemBelow_not_hub (by have := j.isLt; omega) hM), writeWords_out _ _ _ _ (by omega), hmemRt, hmemQ])
      (hCtrlNext _ (Or.inl rfl)) (hCtrlNext _ (Or.inr (Or.inl rfl)))
      (hCtrlNext _ (Or.inr (Or.inr (Or.inl rfl)))) (hCtrlNext _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hTSubLeP : 2 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + ws.length)) ≤ 2 * (T₀ - c₀_q.time) := by
    bound_solve
  rw [hALRt, hALQ] at htNext
  have hTimeNext2W : (nextC ans₁).time + (2 * w + 4) +
      (2 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + ws.length)) +
        (qPrim - 1) * primGlue + 36 * (wExtra - usedExtra) + qGame * gameGlue + 20) +
      postReserve + parentReserve st ≤ maxTime := by
    dsimp only [ws, bits] at hTSubLeP hTotCW₁ htNext ⊢
    clear * - hTPre htQ htRt htNext hTSubLeP hTotCW₁ hPrimSplit hExtraSplit hGlueCW hPhLt hPhLe6
    omega
  dsimp only [ws, bits] at hTimeNext2W hOutBankAns ⊢
  have hC0Next : (nextC ans₁).data.regs (capReg 0) = c0 - 1 := by
    have h0Eq : (0 : Fin 4) = PE.primCls := hPrimCls0.symm; rw [h0Eq, hCapNext, ← h0Eq, hC0Rt]
  have hQNext : startQueries ≤ (nextC ans₁).queries := by
    have := hInvPre.hQ; rw [hqNext, hqRt, hqQ]; omega
  exact hCont ans₁ (nextC ans₁) (hpcNext.trans hCallerTgt) hGNext.hZero hOLNext
    ((hSavedNext regRetIdx (isHubSavedReg_regRetIdx hrChain PE.primCls)).trans (hRIRt.trans hRIQ))
    (fun idx => (hSavedNext (fR (embStage j hr₀ idx))
        (isHubSavedReg_fR hrChain PE.primCls _ (by dsimp [embStage]; omega) (by dsimp [embStage]; omega))).trans
      ((hFrRt _ (by stage_ne) (by stage_ne) (by stage_ne)).trans (hRegsQ idx)))
    (fun u hu => by rw [hNextMemW (bankBase + u) (Or.inl (by unfold hubBuf1Addr; omega))]; exact hBankEq.1 u hu)
    (by clear * - hTimeNext2W; omega)
    (stagePhaseInv_after_ret (parentInv := parentInv) (localInv := localInv) hr₀ E.hParentPres hLocalPres
      hGNext hPNext hLNext hC0Next
      ((hSavedNext (capReg 1) (isHubSavedReg_otherCap hrChain (by rw [hPrimCls0]; decide))).trans hC1Rt)
      ((hCtrlNext _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hInvPre.hBank)
      hQNext outLen hTimeNext2W)
    (hNextQB ans₁).1 (hNextQB ans₁).2

private theorem stagePhase_hQueryGame (hr₀ : r₀ ≤ 256)
    (E : StageRunEnv PE r_A w slotWords maxTime subNumCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame)
    {unitPC routerPC phIdx T₀ Q₀ postReserve startQueries : ℕ} {qs : PhaseQSpec}
    (p₀ : RAMProgram r₀) (localInv : CCfg r_A → Prop) (hLocalPres : StageLocalPres w slotWords j localInv)
    (hPhLt : phIdx < E.phaseDispPCs.length) (hPhDisp : E.phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hProgRouter : ProgAt p routerPC
      (stagePhaseRouterCode j phIdx (subNumCallers + phIdx)
        (PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC)) :
    let primGlue := stagePrimQueryGlue w subNumCallers qs.bPrimWords
    let gameGlue := stageGameQueryGlue w subNumCallers n_out nAns_out
    let Inv_ext := fun tRem (q : ℕ × ℕ × ℕ) => StagePhaseInv w j parentReserve parentInv localInv
      maxTime postReserve startQueries primGlue gameGlue tRem q.1 q.2.1 q.2.2
    ∀ (q : ℕ × ℕ × ℕ) (c0 c1 : ℕ) (st : σ_ext) (c₀_q : RAMCfg r₀) (c_q : CCfg r_A)
      (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
      (gq : G_out.Domain) (rem : List Bool)
      (K_after : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext → OCompAns spec_out ansOut β),
      RAMDataFits w c₀_q.data → (1 ≤ q.2.2) →
      AutoLinkNativeRelocCall.RelocCallQSiteOK (Prim := Prim) (G := G_out) (bankSz w) p₀ w T₀ Q₀
        (stageQBufOKWhere Prim G_out n_out qPredOut) c₀_q ptr len outR outLen k hk (.inr gq) rem
        ((∀ ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a },
          let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G_out).Range q')
          c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length ≤ T₀ ∧
          Fits w bits.length ∧
          (∀ x ∈ Finset.Ico (c₀_q.data.regs outR) (c₀_q.data.regs outR + (packBits w bits).length), x < bankSz w)) →
        AutoLinkNativeRelocCall.RelocCallQStateOK (embStage j hr₀) (stageBank w j) (bankSz w) routerPC w T₀
          Inv_ext q c0 c1 st c₀_q c_q ptr len outR k
          ((∀ (ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a }) (st' : σ_ext)
              (c0' c1' : ℕ) (c_d : CCfg r_A),
            AutoLinkNativeRelocCall.RelocCallDispCont (spec_out := spec_out) (ansOut := ansOut) (clsP := clsP)
              (embStage j hr₀) (stageBank w j) (bankSz w) (relocCallDispPC2 unitPC p₀) w T₀ maxTime
              p Inv_ext Rel_final c₀_q len outR outLen k (q.1, q.2.1, q.2.2 - 1) c0' c1' st' c_d
              (BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G_out).Range q')) (K_after ans st')) →
          CoupQB clsP Rel_final c0 c1 (SimExec spec_out ansOut w p maxTime c_q) (stepGame gq st K_after))) := by
  intro primGlue gameGlue Inv_ext ⟨qPrim, wExtra, qGame⟩ c0 c1 st c₀_q c_q ptr len outR outLen k hk gq rem K_after
    hFitsQ hQG1 _ _ hPreTQ _ hQBQ hDecQ _ hAnsQ hpcQ _ hALQ _ hAPHiQ hUnpQ hAOQ hRIQ hRegsQ hMemBankQ
    ⟨c_pre, hInvPre, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hCont
  have hw0 : 0 < w := by have := E.G_geom.hw_lo; omega
  have hj8 := j.isLt
  let bankBase := stageBank w j
  have hBankEnd12 : bankBase + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hFitCaller : Fits w (subNumCallers + phIdx) := by
    have := E.hCallerFit; unfold Fits at this ⊢; omega
  have hFitPh : Fits w phIdx := by unfold Fits at hFitCaller ⊢; omega
  dsimp only [Inv_ext] at hInvPre ⊢; have hTPre := hInvPre.hTime
  have hGQ := stagePhase_mkGInv_of_pre hInvPre hFitsQ hMemBankQ hFrQ
    (by stage_not_mem) (by stage_not_mem) (by stage_not_mem) (fun _ => by stage_not_mem) hmemQ htcQ
  have hRawLen := unpackWords_length hw0 c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)
  obtain ⟨hBsTrue, rfl, hGQLen, hGQPred⟩ := decode_inr_of_stageQBufOKWhere E.hLawOut hRawLen hQBQ hDecQ
  let qBits := BitCodec.encode gq
  have hUnpQTrue : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = true :: qBits := hUnpQ.trans hBsTrue
  have hALQEq : c_q.data.regs regALen = qBits.length + 1 := by rw [hALQ, ← hRawLen, hBsTrue, List.length_cons]
  have hWFPosG := wordsFor_pos_of_pos hw0 (n := c_q.data.regs regALen) (by omega)
  have hGlueDef : gameGlue = 4 * n_out + 22 * nAns_out + 46 * w + 2 * (subNumCallers + 6) + 200 := rfl
  have hQGameSplit : qGame * gameGlue = (qGame - 1) * gameGlue + gameGlue := by
    dsimp only at hQG1; cases qGame with | zero => omega | succ m => simp [Nat.succ_mul]
  obtain ⟨c_rt, hExRt, hGRt, hpcRt, hPhRt, _, hFrRt, hmemRt, hqRt, htRt⟩ :=
    stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) j E.G_geom hFitPh hFitCaller
      hProgRouter c_q hpcQ hGQ (by clear * - hALQEq hAPHiQ hBankEnd12 hWFPosG; omega) hUnpQTrue
      (by clear * - hTPre htQ hQGameSplit hGlueDef; omega)
  simp only [↓reduceIte] at hpcRt
  have hAPRt := hFrRt regAPtr (by stage_ne) (by stage_ne) (by stage_ne)
  have hALRt := (hFrRt regALen (by stage_ne) (by stage_ne) (by stage_ne)).trans hALQEq
  have hAORt := hFrRt regAOut (by stage_ne) (by stage_ne) (by stage_ne)
  have hRIRt := hFrRt regRetIdx (by stage_ne) (by stage_ne) (by stage_ne)
  have hSlotQ : wordsFor w qBits.length ≤ slotWords := le_trans (wordsFor_mono w hGQLen) E.hSlotOut
  obtain ⟨c_up, hExBr, hGUp, hpcUp, hSOUp, hSRUp, hSLUp, hOPUp, hOLUp,
    hRawUnpUp, hUpUnpUp, hMemOUp, hqUp, htUp, hFrUp⟩ :=
    stageRawQBridge_exec (spec := spec_out) (maxTime := maxTime) j qBits E.G_geom E.pRawBr
      c_rt hpcRt hGRt hALRt (by rw [hmemRt, hAPRt, hALRt, ← hALQEq]; exact hUnpQTrue)
      (by rw [hAPRt, hALRt, ← hALQEq]; exact le_trans hAPHiQ hBankEnd12)
      (by have := E.hFitTotOut; dsimp only [qBits] at hGQLen ⊢; clear * - this hGQLen; unfold Fits at this ⊢; omega) hSlotQ
      (by dsimp only [qBits] at hGQLen ⊢; clear * - hTPre htQ htRt hQGameSplit hGlueDef hGQLen; omega)
  have hPhUp := (hFrUp (sSavePh j) (by stage_not_mem)).trans hPhRt
  have hC0Up : c_up.data.regs (capReg 0) = c0 := by
    rw [hFrUp _ (by stage_not_mem), hFrRt _ (by stage_ne) (by stage_ne) (by stage_ne), hFrQ _ (by stage_not_mem)]; exact hInvPre.hC0
  have hC1Up : c_up.data.regs (capReg 1) = c1 := by
    rw [hFrUp _ (by stage_not_mem), hFrRt _ (by stage_ne) (by stage_ne) (by stage_ne), hFrQ _ (by stage_not_mem)]; exact hInvPre.hC1
  have hPUp : parentInv st c_up :=
    E.hParentPres hInvPre.hParent
      (fun rg hS => by
        obtain ⟨n1, _, _, _⟩ := stagePhase_savedA_not_stage hS
        rw [hFrUp rg (by savedA_not_mem hS), hFrRt rg n1 (isSavedAbove_ne_low_fR hS _ (by dsimp [regHubCaller]; omega))
            (fun h => by rw [h] at hS; chain_saved_work hS), hFrQ rg (by savedA_not_mem hS)])
      (fun addr hM => by
        rw [hMemOUp addr (isSavedMemAbove_not_slot hM (by omega) (by omega))
          (isSavedMemAbove_not_slot hM (by omega) (by omega)), hmemRt, hmemQ])
  let bRem := (2 * (T₀ - c₀_q.time) + qPrim * primGlue + 36 * wExtra + (qGame - 1) * gameGlue + 20) +
    (2 * n_out + 22 * nAns_out + 21 * w + 2 * phIdx + 40 + (2 * w + 4)) + postReserve
  have hPhLe6 := E.hPhLe6
  rw [hExRt, hExBr]
  refine E.hStepGame gq st c0 c1 bRem c_up K_after hGQPred hGQLen hGUp hPUp hC0Up hC1Up hpcUp hOPUp hOLUp
    hUpUnpUp (by dsimp only [bRem, qBits] at htUp hGQLen ⊢; clear * - hTPre htQ htRt htUp hQGameSplit hGlueDef hGQLen hPhLt hPhLe6 hWFPosG hALQEq; omega) ?_
  intro ans ansBits st' c0' c1' cRet hPairEnc hAnsBitsLe hGRet hPRet hC0Ret hC1Ret hpcRet
    hALRet hUnpRet _ hAnsLoc hSavedBRet hSavedMBRet hTimeRet hQLeRet
  have hAnsLeMax : ansBits.length ≤ nAns_out := le_trans hAnsBitsLe (E.hAnsOutLe gq hGQPred hGQLen)
  have hStageSaved : ∀ (off : ℕ) (ho : off < 12), cRet.data.regs (fR ⟨16 + 12 * j.val + off, by unfold rChain; omega⟩) =
      c_up.data.regs (fR ⟨16 + 12 * j.val + off, by unfold rChain; omega⟩) :=
    fun off ho => hSavedBRet _ (Or.inr ⟨_, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩)
  have hPhRet : cRet.data.regs (sSavePh j) = phIdx := (hStageSaved 5 (by decide)).trans hPhUp
  have hSLRet : cRet.data.regs (sSaveQLen j) = qBits.length := (hStageSaved 6 (by decide)).trans hSLUp
  have hSORet : cRet.data.regs (sSaveOut j) = c_q.data.regs regAOut := (hStageSaved 3 (by decide)).trans (hSOUp.trans hAORt)
  have hSRRet : cRet.data.regs (sSaveRet j) = k := (hStageSaved 4 (by decide)).trans (hSRUp.trans (hRIRt.trans hRIQ))
  have hRawSaveRet : unpackWords w cRet.data.mem (sRawQSlot w slotWords j) qBits.length = qBits :=
    (unpackWords_congr w (sRawQSlot w slotWords j) qBits.length fun idx hidx =>
      hSavedMBRet _ (Or.inr ⟨by unfold sRawQSlot slotBase; omega, by
        have := slotBase_disj (w := w) (slotWords := slotWords) (s₁ := 4 + 3 * j.val) (s₂ := 3 + 3 * (j.val + 1)) (by omega)
        have h1 : idx < slotWords := lt_of_lt_of_le hidx hSlotQ
        unfold sRawQSlot at ⊢; unfold slotBase at this ⊢; omega⟩)).trans hRawUnpUp
  obtain ⟨hTAns, _, hIcoAns⟩ := hAnsQ ans
  let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q' : (Prim + G_out).Domain, (Prim + G_out).Range q')
  have hBitsEqFull : bits = true :: (qBits ++ ansBits) := by
    change true :: BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = _; rw [hPairEnc]
  have hOutBankRet : cRet.data.regs (sSaveOut j) + (packBits w (true :: (qBits ++ ansBits))).length ≤ bankBase + bankSz w := by
    rw [hSORet, ← hBitsEqFull, hAOQ]; exact outBank_bound_of_ico hIcoAns
  obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemWD, hqD, htD, hFrD⟩ :=
    stageRawQRet_exec (spec := spec_out) (maxTime := maxTime) j qBits ansBits E.G_geom
      hPhLt hFitPh E.pRawBr cRet hpcRet hGRet hPhRet hRawSaveRet hSLRet hALRet hUnpRet
      hAnsLoc (by clear * - hOutBankRet hBankEnd12; omega) hSlotQ
      (by have := E.hFitTotOut; dsimp only [qBits] at hGQLen ⊢; clear * - this hGQLen hAnsLeMax; unfold Fits at this ⊢; omega)
      (le_trans (wordsFor_mono w (by dsimp only [qBits] at hGQLen ⊢; clear * - hGQLen hAnsLeMax; omega)) E.hBufOut)
      (by dsimp only [bRem] at hTimeRet; dsimp only [qBits] at hGQLen ⊢; clear * - hTimeRet hGQLen hAnsLeMax; omega)
  have hBankMemRet : ∀ u < bankSz w, cRet.data.mem (bankBase + u) = c₀_q.data.mem u := fun u hu => by
    have hBelow1 : IsSavedMemBelow w slotWords (j.val + 1) (bankBase + u) := by
      left; dsimp [bankBase, stageBank]
      have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by nat_ring
      omega
    rw [hSavedMBRet _ hBelow1,
      hMemOUp _ (Or.inl (by have := slotBase_ge w slotWords (4 + 3 * j.val); unfold sRawQSlot; omega))
        (Or.inl (by have := slotBase_ge w slotWords (3 + 3 * (j.val + 1)); unfold upGQSlot; omega)), hmemRt]
    exact hMemBankQ u hu
  have hBankEq := writeWords_bank_eq (bankBase := bankBase) (bankSize := bankSz w)
    (outR := c₀_q.data.regs outR) (mem_R := c₀_q.data.mem) (mem_L := cRet.data.mem) (ws := packBits w bits) hBankMemRet hIcoAns
  dsimp only at hBankEq
  rw [show (if c₀_q.data.regs outR < bankSz w then c₀_q.data.regs outR + bankBase else bankBase) =
    cRet.data.regs (sSaveOut j) by rw [hSORet, hAOQ]] at hBankEq
  have hSO_ge : bankBase ≤ cRet.data.regs (sSaveOut j) := by rw [hSORet, hAOQ]; cond_solve!
  have hPD : parentInv st' c_d :=
    E.hParentPres hPRet (fun rg hS => hFrD rg (by savedA_not_mem hS)) fun addr hM => by
      have hNotB1 : addr < hubBuf1Addr w ∨ hubBuf1Addr w + bankSz w ≤ addr :=
        (isSavedMemAbove_not_hub E.G_geom hM).elim Or.inl (fun hR => Or.inr (by unfold hubBuf2Addr at hR; unfold hubBuf1Addr; omega))
      have := isSavedMemAbove_not_stageBank j hM
      rw [hMemWD addr hNotB1, writeWords_out _ _ _ _ (by omega)]
  have hCtrlD : ∀ rC : CReg r_A,
      (rC = sFuel1 j ∨ rC = sFuel2 j ∨ rC = sMode j ∨ rC = sBit j ∨ rC = sBank j) →
      c_d.data.regs rC = c_pre.data.regs rC := fun rC hrC => by
    obtain ⟨n1, _, _, _, nHC⟩ := stagePhase_ctrl_ne_stage rC hrC
    rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [sFuel1, sFuel2, sMode, sBit, sBank] at n1 nHC ⊢;
       rw [hFrD _ (by stage_not_mem), hStageSaved _ (by decide),
         hFrUp _ (by stage_not_mem), hFrRt _ n1 nHC (by stage_ne), hFrQ _ (by stage_not_mem)])
  have hLD : localInv c_d :=
    hLocalPres hInvPre.hLocal
      (fun rg hB => by
        obtain ⟨n1, _, _, _, nHC⟩ := stagePhase_savedB_not_stage hB
        rw [hFrD rg (by savedB_not_mem hB), hSavedBRet rg (isSavedBelow_mono (Nat.le_succ _) hB),
          hFrUp rg (by savedB_not_mem hB), hFrRt rg n1 nHC (isSavedBelow_ne_sys hB (by decide)),
          hFrQ rg (by savedB_not_mem hB)])
      (fun addr hM => by
        have hNotB1 : addr < hubBuf1Addr w ∨ hubBuf1Addr w + bankSz w ≤ addr :=
          (isSavedMemBelow_not_hub (by omega) hM).elim Or.inl (fun hR => Or.inr (by unfold hubBuf2Addr at hR; unfold hubBuf1Addr; omega))
        have := isSavedMemBelow_not_stageBank j le_rfl hM
        rw [hMemWD addr hNotB1, writeWords_out _ _ _ _ (by omega),
          hSavedMBRet addr (isSavedMemBelow_mono (Nat.le_succ _) hM),
          hMemOUp addr (Or.inl (isSavedMemBelow_not_slot (by omega) (by omega) hM))
            (Or.inl (isSavedMemBelow_not_slot (by omega) (by omega) hM)), hmemRt, hmemQ])
      (hCtrlD _ (Or.inl rfl)) (hCtrlD _ (Or.inr (Or.inl rfl)))
      (hCtrlD _ (Or.inr (Or.inr (Or.inl rfl)))) (hCtrlD _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hTSubLeG : 2 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length)) ≤ 2 * (T₀ - c₀_q.time) := by
    bound_solve
  have hTimeCD2W : c_d.time + (2 * w + 4) +
      (2 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length)) +
        qPrim * primGlue + 36 * wExtra + (qGame - 1) * gameGlue + 20) +
      postReserve + parentReserve st' ≤ maxTime := by
    dsimp only [bRem] at hTimeRet; dsimp only [qBits] at htD
    clear * - hTimeRet htD hGQLen hAnsLeMax hTSubLeG; omega
  rw [hExRet]
  have hQRet : startQueries ≤ c_d.queries := by
    have := hInvPre.hQ; have hQEq : c_up.queries = c_pre.queries := (hqUp.trans hqRt).trans hqQ
    rw [hqD]; omega
  exact hCont ans st' c0' c1' c_d (hpcD.trans hPhDisp) hGD.hZero
    (by rw [hOLD, ← hBitsEqFull]) (hRID.trans hSRRet)
    (fun idx => by
      rw [hFrD _ (by stage_not_mem),
        hSavedBRet _ (Or.inr ⟨embStage j hr₀ idx,
          Or.inr ⟨by dsimp [embStage]; omega, by have := idx.isLt; dsimp [embStage]; omega⟩, rfl⟩),
        hFrUp _ (by stage_not_mem), hFrRt _ (by stage_ne) (by stage_ne) (by stage_ne)]
      exact hRegsQ idx)
    (fun u hu => by rw [hMemWD (bankBase + u) (Or.inl (by unfold hubBuf1Addr; omega)), ← hBitsEqFull]; exact hBankEq.1 u hu)
    (by clear * - hTimeCD2W; omega)
    (stagePhaseInv_after_ret (parentInv := parentInv) (localInv := localInv) hr₀ E.hParentPres hLocalPres hGD hPD hLD
      ((hFrD _ (by stage_not_mem)).trans hC0Ret) ((hFrD _ (by stage_not_mem)).trans hC1Ret)
      ((hCtrlD _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hInvPre.hBank)
      hQRet outLen hTimeCD2W)

/-- **Universal Banked Phase Runner (`stagePhase_exec_foldQB`):**
steps ANY relocated phase `p₀` at `(stageBank w j, embStage j hr₀)` against CPS `foldSub`. -/
private theorem stagePhase_exec_foldQB (hr₀ : r₀ ≤ 256)
    (E : StageRunEnv PE r_A w slotWords maxTime subNumCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame)
    {unitPC routerPC exitPC phIdx T₀ : ℕ} {qs : PhaseQSpec}
    (p₀ : RAMProgram r₀) {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    (hPhLt : phIdx < E.phaseDispPCs.length)
    (hPhDisp : E.phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hT₀Bank : T₀ ≤ bankSz w) (hwT₀ : w * T₀ < 2 ^ w)
    (hProgUnit : ProgAt p unitPC
      (relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
        unitPC routerPC exitPC E.faultPC p₀))
    (hProgRouter : ProgAt p routerPC
      (stagePhaseRouterCode j phIdx (subNumCallers + phIdx)
        (PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC))
    (localInv : CCfg r_A → Prop) (hLocalPres : StageLocalPres w slotWords j localInv)
    {st₀ : σ_ext} {cap0 cap1 : ℕ} {c_start : CCfg r_A} (postReserve : ℕ)
    (K_exit : (List Bool × RAMSnapshot r₀) → σ_ext → OCompAns spec_out ansOut β)
    (hExit : ∀ (out₀ : List Bool) (snap' : RAMSnapshot r₀) (st : σ_ext) (cap0' cap1' : ℕ) (c_ex : CCfg r_A),
      RAMDataFits w snap'.data → post₀ out₀ snap' → GlobalStateInv w c_ex → parentInv st c_ex →
      localInv c_ex → c_ex.data.regs (capReg 0) = cap0' → c_ex.data.regs (capReg 1) = cap1' →
      c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = exitPC →
      (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
      (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = snap'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
      c_ex.time + postReserve + parentReserve st ≤ maxTime → c_start.queries ≤ c_ex.queries →
      CoupQB clsP Rel_final cap0' cap1' (SimExec spec_out ansOut w p maxTime c_ex) (K_exit (out₀, snap') st))
    {snap : RAMSnapshot r₀} {bs : List Bool} (hSnapFits : RAMDataFits w snap.data)
    (hCert : StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut p₀ T₀ qs post₀ snap bs)
    (hGStart : GlobalStateInv w c_start) (hPStart : parentInv st₀ c_start) (hLStart : localInv c_start)
    (hC0Start : c_start.data.regs (capReg 0) = cap0) (hC1Start : c_start.data.regs (capReg 1) = cap1)
    (hBankStart : c_start.data.regs (sBank j) = stageBank w j) (hpcStart : c_start.pc = unitPC)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w,
      c_start.data.mem (stageBank w j + u) = (writeWords snap.data.mem 0 (bs.length :: packBits w bs)) u)
    (hTimeStart : c_start.time + stagePhaseCost w subNumCallers n_out nAns_out T₀ qs +
      postReserve + parentReserve st₀ ≤ maxTime) :
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_start)
      (foldSub PE.simPrim stepGame K_exit
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none p₀ T₀ snap bs)) st₀) := by
  obtain ⟨hHalts, hCanon, hQBound⟩ := hCert
  have hw1 : 1 ≤ w := by have := E.G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hPow := E.G_geom.pow_eq; have hPosB := bankSz_pos w
  let bankBase := stageBank w j
  have hBankEnd12 : bankBase + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hEndBank : bankBase + bankSz w ≤ 2 ^ w := by omega
  have hFitBank : Fits w bankBase := stageBank_fits E.G_geom j
  have hFitBankSz : Fits w (bankSz w) := by unfold Fits; omega
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  have hC₀ := hCanon c₀ hLoad
  have hFits₀ : RAMDataFits w c₀.data := ramDataFits_ramLoad hSnapFits hLoad
  obtain ⟨hc0Pc, hc0Time, _, hc0Regs, hc0Mem, _⟩ := ramLoad_eq_fields hLoad
  have hSQ₀ : SplitQWithin w bPrim ansG_out qs.bPrimWords
      (SimExec (Prim + G_out) (ansBudgetSum bPrim ansG_out) w p₀ T₀ c₀) qs.qPrim qs.wPrimExtra qs.qGame := by
    unfold StagePhaseQBound evalRAMPhase at hQBound
    change SplitQWithin _ _ _ _ (SimAns _ _ (ramRunPhase w RAMMacros.none p₀ T₀ snap bs >>= _)) _ _ _ at hQBound
    rw [ramRunPhase_eq_ramExec, hLoad] at hQBound; dsimp only at hQBound
    rw [simulateQ_bind] at hQBound
    exact splitQWithin_of_bind_pure (g := fun o : Option (List Bool × RAMCfg r₀) => match o with
      | some (out, c) => (out, RAMSnapshot.mk c.data c.touched) | none => ([], RAMSnapshot.empty r₀))
      (by convert hQBound using 2; congr 1; funext o; cases o <;> rfl)
  change CoupQB clsP _ _ _ _ (foldSub _ _ _ (SimAns _ _ (ramRunPhase w RAMMacros.none p₀ T₀ snap bs >>= _)) st₀)
  rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only; rw [simulateQ_bind, foldSub_bind]
  suffices hGoal : CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_start)
      (foldSub PE.simPrim stepGame
        (fun o₀ st' => match o₀ with
          | some (out₀, c₀_end) => K_exit (out₀, ⟨c₀_end.data, c₀_end.touched⟩) st'
          | none => K_exit ([], RAMSnapshot.empty r₀) st')
        (SimExec (Prim + G_out) (ansBudgetSum bPrim ansG_out) w p₀ T₀ c₀) st₀) by
    convert hGoal using 2; congr 1; funext x st'; cases x <;> rfl
  let primGlue := stagePrimQueryGlue w subNumCallers qs.bPrimWords
  let gameGlue := stageGameQueryGlue w subNumCallers n_out nAns_out
  let Inv_ext := StagePhaseInv w j parentReserve parentInv localInv
    maxTime postReserve c_start.queries primGlue gameGlue
  refine AutoLinkNativeRelocCall.relocCall_exec_fold_gen (QSt := ℕ × ℕ × ℕ)
    (bPrim := bPrim) (ansG := ansG_out) (ansOut := ansOut) (clsP := clsP)
    (embStage j hr₀) (embStage_injective j hr₀) bankBase (bankSz w) unitPC routerPC exitPC
    (callOff2 p₀) (relocCallDispPC2 unitPC p₀) 2 p₀ PE.simPrim stepGame
    (fun tRem q c0 c1 st c => Inv_ext tRem q.1 q.2.1 q.2.2 c0 c1 st c)
    (fun q _ comp => SplitQWithin w bPrim ansG_out qs.bPrimWords comp q.1 q.2.1 q.2.2)
    (fun q _ pq => 1 ≤ q.1 ∧ primCallWords w bPrim pq ≤ qs.bPrimWords + q.2.1)
    (fun q _ _ => 1 ≤ q.2.2)
    (fun q _ pq => (q.1 - 1, q.2.1 - (primCallWords w bPrim pq - qs.bPrimWords), q.2.2))
    (fun q _ _ => (q.1, q.2.1, q.2.2 - 1))
    Rel_final (fun out₀ c₀_end st' => K_exit (out₀, ⟨c₀_end.data, c₀_end.touched⟩) st')
    (fun st' => K_exit ([], RAMSnapshot.empty r₀) st') hw1 hSitesLt
    (fun hH' hpc hZ hR hM hI => by
      rcases relocCall2_step_classify (Prim + G_out) spec_out (embStage j hr₀)
          (embStage_injective j hr₀) (maxTime_L := maxTime) (by omega) hEndBank hFitBank hFitBankSz
          hProgUnit hH' hpc hZ hR hM hI.hBank with
        ⟨c', a, b, c, d, e⟩ | ⟨d, s, cn, a, b, c, f, g, h⟩ |
        ⟨ptr, len, outR, outLen, k, q_src, rem, a, b, c, d, e, f, g, h, i⟩ |
        ⟨ptr, len, outBits, c', a, b, c, d, e, f, g, h⟩
      · exact .detStep c' a b c d e
      · exact .randStep d s cn a b c f g h
      · exact .querySite ptr len outR outLen k q_src rem a b c d e f g h i
      · exact .haltSite ptr len outBits c' a b c d e f g h)
    (fun hk hSite c_d hpc hRI hT => by
      obtain ⟨c', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        relocCallDisp2_exec (spec := spec_out) (maxTime := maxTime) (embStage j hr₀) (sBank j)
          bankBase (bankSz w) unitPC routerPC exitPC E.faultPC p₀ hProgUnit hk hSite
          (by unfold Fits; exact hSitesLt) c_d hpc hRI (by omega)
      exact ⟨c', h1, h2, h3, h4, h5, by omega, h7, h8⟩)
    (fun _ hB => hB) (fun _ hB => splitQWithin_query_inl _ _ hB)
    (fun _ _ hB => by obtain ⟨h1, h2, h3⟩ := splitQWithin_query_inr_inl _ _ hB; exact ⟨⟨h1, h2⟩, h3⟩)
    (fun _ _ hB => splitQWithin_query_inr_inr _ _ hB)
    (?_) (fun hI => by have := hI.hTime; omega)
    (stagePhase_hQueryPrim hr₀ E p₀ localInv hLocalPres hPhLt hPhDisp hT₀Bank hwT₀ hProgRouter)
    (stagePhase_hQueryGame hr₀ E p₀ localInv hLocalPres hPhLt hPhDisp hProgRouter) (?_)
    ⟨by decide, by decide⟩ (qs := (qs.qPrim, qs.wPrimExtra, qs.qGame))
    hFits₀ (ramRunHaltsAt_out_fits hw0 hFits₀ hH₀) hC₀ hSQ₀
    (by rw [hc0Pc, callOff2_zero, Nat.add_zero]; exact hpcStart) hGStart.hZero
    (fun i => by rw [hc0Regs]; exact hRegsStart i)
    (fun u hu => by rw [hc0Mem]; exact hMemStart u hu)
    ⟨hGStart.hZero, hGStart.hOne, hGStart.hW, fun addr _ => hGStart.hMemFits addr,
      hGStart.hTouched, hGStart.hCapsFit, hPStart, hLStart, hC0Start, hC1Start, hBankStart, le_rfl,
      by rw [hc0Time, Nat.sub_zero]; exact hTimeStart⟩
  · intro tRem₁ tRem₂ q c0 c1 st c₁ c₂ hI hTR ht2 hq2 hTc2 hFrR hMemO
    exact ⟨(hFrR _ (by stage_ne) fun _ => by stage_ne).trans hI.hZero,
      (hFrR _ (by stage_ne) fun _ => by stage_ne).trans hI.hOne,
      (hFrR _ (by stage_ne) fun _ => by stage_ne).trans hI.hW,
      fun addr hOut => by rw [hMemO addr hOut]; exact hI.hMemOut addr hOut,
      fun addr ha => (Finset.mem_union.1 (hTc2 ha)).elim (hI.hTouched addr)
        (fun haI => by simp only [Finset.mem_Ico] at haI; omega),
      fun cls => by rw [hFrR _ (by stage_ne) fun _ => by stage_ne]; exact hI.hCaps cls,
      E.hParentPres hI.hParent
        (fun rg hS => hFrR rg (fun h => by rw [h] at hS; chain_saved_work hS)
          (fun idx => isSavedAbove_ne_embStage hS j (Nat.lt_succ_self _) hr₀ idx))
        (fun addr hM => hMemO addr (isSavedMemAbove_not_stageBank j hM)),
      hLocalPres hI.hLocal
        (fun rg hB => hFrR rg (isSavedBelow_ne_sys hB (by decide))
          (fun idx => isSavedBelow_ne_embStage hB j le_rfl hr₀ idx))
        (fun addr hM => hMemO addr (isSavedMemBelow_not_stageBank j le_rfl hM))
        (hFrR _ (by stage_ne) fun _ => by stage_ne) (hFrR _ (by stage_ne) fun _ => by stage_ne)
        (hFrR _ (by stage_ne) fun _ => by stage_ne) (hFrR _ (by stage_ne) fun _ => by stage_ne),
      (hFrR _ (by stage_ne) fun _ => by stage_ne).trans hI.hC0,
      (hFrR _ (by stage_ne) fun _ => by stage_ne).trans hI.hC1,
      (hFrR _ (by stage_ne) fun _ => by stage_ne).trans hI.hBank,
      by have := hI.hQ; omega, by have := hI.hTime; omega⟩
  · intro ⟨qPrim, wExtra, qGame⟩ c0 c1 st out₀ c₀_end c_pre c_ex hFitsEnd _ _ _ ⟨hFitOut, hPost⟩
      ⟨tRem, hInvPre, htRem1⟩ hpcEx _ hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemBankEx htEx hqEx htcEx hmemEx hFrEx
    have hGEx := stagePhase_mkGInv_of_pre hInvPre hFitsEnd hMemBankEx hFrEx
      (by stage_not_mem) (by stage_not_mem) (by stage_not_mem) (fun _ => by stage_not_mem) hmemEx htcEx
    exact hExit out₀ ⟨c₀_end.data, c₀_end.touched⟩ st c0 c1 c_ex hFitsEnd hPost hGEx
      (E.hParentPres hInvPre.hParent (fun rg hS => hFrEx rg (by savedA_not_mem hS)) (fun addr _ => congrFun hmemEx addr))
      (hLocalPres hInvPre.hLocal (fun rg hB => hFrEx rg (by savedB_not_mem hB)) (fun addr _ => congrFun hmemEx addr)
        (hFrEx _ (by stage_not_mem)) (hFrEx _ (by stage_not_mem))
        (hFrEx _ (by stage_not_mem)) (hFrEx _ (by stage_not_mem)))
      ((hFrEx _ (by stage_not_mem)).trans hInvPre.hC0) ((hFrEx _ (by stage_not_mem)).trans hInvPre.hC1)
      ((hFrEx _ (by stage_not_mem)).trans hInvPre.hBank) hpcEx ⟨hALEx, hFitOut⟩ hAPLoEx
      (by rw [← hALEx]; exact hAPHiEx) (by rw [← hALEx]; exact hUnpEx)
      hRegsEx hMemBankEx (by have := hInvPre.hTime; omega) (by have := hInvPre.hQ; omega)

end StagePhaseEngine

/-! ## §3. Shared Stage Micro-Gadgets, `ambEval1`, & Inductive 1-Stage Wrapper (`step1AdvSub`) -/

section Step1Wrapper

theorem stepFuel_le_tStep {ιG : Type} {G : OracleSpec ιG} (w tStep : ℕ) (tStepK : List ℕ)
    (game : GameWireCodec G) (gq : G.Domain) :
    stepFuel w tStep tStepK game gq ≤ tStep := by
  unfold stepFuel
  cases tStepK with
  | nil => exact le_rfl
  | cons _ _ => exact Nat.min_le_left _ _

@[expose] def stageInCodeLen (w : ℕ) : StageInMode → ℕ
  | .constBits bs => 4 + 3 * (packBits w bs).length
  | .ctxPlusConst _ tailBits => 53 + 3 * (packBits w tailBits).length
  | .ctxPlusSlot _ _ _ => 53

@[simp] theorem stageInCode_length {r_A : ℕ} (w slotWords depth bankBase basePC : ℕ)
    (m : StageInMode) :
    (stageInCode (r_A := r_A) w slotWords depth bankBase basePC m).length = stageInCodeLen w m := by
  cases m <;>
    simp only [stageInCode, stageInCodeLen, List.length_append, writeConstWordsCode_length,
      ramLoadCtxCode_length, List.length_cons, List.length_nil] <;>
    omega

@[expose] def passAInCodeLen : PassAInMode → ℕ
  | .unitAIn => 0
  | .slotAIn _ => 24

@[simp] theorem passAInCode_length {r_A : ℕ} (w slotWords d_sub basePC : ℕ) (pa : PassAInMode) :
    (passAInCode (r_A := r_A) w slotWords d_sub basePC pa).length = passAInCodeLen pa := by
  cases pa <;> simp [passAInCode, passAInCodeLen]

irreducible_def stageUnitLen (r_A : ℕ) {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀) :
    ℕ :=
  (relocCallUnit (r_A := r_A) (embStage j hr₀) 0 0 0 0 0 0 p₀).length

@[simp] theorem relocCallUnit_stage_length {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀) :
    (relocCallUnit (r_A := r_A) (embStage j hr₀) bankBase bankSize basePC qCallPC exitPC faultPC
      p₀).length = stageUnitLen r_A j hr₀ p₀ := by
  rw [stageUnitLen_def]
  exact relocCallUnit_length_eq_zero (embStage j hr₀) bankBase bankSize basePC qCallPC exitPC faultPC p₀

theorem relocCallDispPC_bounds {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (unitPC : ℕ) (p₀ : RAMProgram r₀) :
    unitPC ≤ relocCallDispPC unitPC p₀ ∧
    relocCallDispPC unitPC p₀ ≤ unitPC + stageUnitLen r_A j hr₀ p₀ := by
  have hZ : stageUnitLen r_A j hr₀ p₀ =
      (relocCallUnit (r_A := r_A) (embStage j hr₀) 0 0 unitPC 0 0 0 p₀).length :=
    (relocCallUnit_stage_length j hr₀ 0 0 unitPC 0 0 0 p₀).symm
  rw [hZ]
  simp only [relocCallUnit, relocCallDispPC, List.length_append, compileCallBodyAux_length,
    compileCallQStubsAux_length, compileCallHStubsAux_length]
  exact ⟨by omega, by omega⟩

irreducible_def stageUnitLen2 (r_A : ℕ) {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (p₀ : RAMProgram r₀) : ℕ :=
  (relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) 0 0 0 0 0 0 p₀).length

@[simp] theorem relocCallUnit2_stage_length {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) bankBase bankSize basePC qCallPC
      exitPC faultPC p₀).length = stageUnitLen2 r_A j hr₀ p₀ := by
  rw [stageUnitLen2_def]
  exact relocCallUnit2_length_eq_zero (embStage j hr₀) (sBank j) bankBase bankSize basePC qCallPC
    exitPC faultPC p₀

theorem stageUnitLen2_le_len (r_A : ℕ) {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (p₀ : RAMProgram r₀) :
    stageUnitLen2 r_A j hr₀ p₀ ≤ 24 * p₀.length + 2 := by
  rw [stageUnitLen2_def]
  exact RelocCallUnit2.relocCallUnit2_length_le_linear (embStage j hr₀) (sBank j) 0 0 0 0 0 0 p₀

theorem stageUnitLen2_le_desc (r_A : ℕ) {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (p₀ : RAMProgram r₀) :
    stageUnitLen2 r_A j hr₀ p₀ ≤ 4 * ramProgramBits p₀ + 2 := by
  have h6 : 6 * p₀.length ≤ (p₀.map ramInstrBits).sum := by
    induction p₀ with | nil => simp | cons h t ih => have := ramInstrBits_ge_six h; list_sum_solve
  have h1 := stageUnitLen2_le_len r_A j hr₀ p₀
  dsimp only [ramProgramBits]; omega

theorem relocCallDispPC2_stage_bounds {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (unitPC : ℕ) (p₀ : RAMProgram r₀) :
    unitPC ≤ relocCallDispPC2 unitPC p₀ ∧
    relocCallDispPC2 unitPC p₀ ≤ unitPC + stageUnitLen2 r_A j hr₀ p₀ := by
  have hZ : stageUnitLen2 r_A j hr₀ p₀ =
      (relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) 0 0 unitPC 0 0 0 p₀).length :=
    (relocCallUnit2_stage_length j hr₀ 0 0 unitPC 0 0 0 p₀).symm
  rw [hZ]
  simp only [relocCallUnit2, relocCallDispPC2, List.length_append, compileCallBodyAux2_length,
    compileCallQStubsAux_length, compileCallHStubsAux_length]
  exact ⟨by omega, by omega⟩

theorem foldSub_congr_support {ιP ιG ιOut : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {spec_out : OracleSpec ιOut} [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec G.Domain] [BitPair G] [BitCodec spec_out.Domain] [BitPair spec_out]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ} {α σ β : Type}
    (simPrim : (pq : Prim.Domain) → OCompAns spec_out ansOut { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : StepGFn(G, ansG, spec_out, ansOut, σ, β))
    (K₁ K₂ : α → σ → OCompAns spec_out ansOut β)
    (oa : OCompAns (Prim + G) (ansBudgetSum bPrim ansG) α) (st : σ)
    (hK : ∀ x ∈ support oa, ∀ s, K₁ x s = K₂ x s) :
    foldSub simPrim stepGame K₁ oa st = foldSub simPrim stepGame K₂ oa st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => exact hK x (by simp) st
  | query_bind q mx ih =>
      have hSub : ∀ a, ∀ x ∈ support (mx a), ∀ s, K₁ x s = K₂ x s := fun a x hx s =>
        hK x ((mem_support_bind_iff _ _ _).2 ⟨a, by simp, hx⟩) s
      rcases q with u | ⟨pq | gq⟩
      · exact bind_congr fun r => ih r st (hSub r)
      · exact bind_congr fun ans => ih _ st (hSub _)
      · exact congrArg (stepGame gq st) (funext fun ans => funext fun st' => ih _ st' (hSub _))

theorem shortAnsAt_of_pair_encode_append {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitPair G]
    {ansG : G.Domain → ℕ} {gq : G.Domain} {a : G.Range gq} {outBits : List Bool}
    (hLen : outBits.length ≤ ansG gq)
    (hEnc : BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ outBits) :
    ShortAnsAt G ansG gq a := by
  unfold ShortAnsAt; rw [hEnc, List.length_append]; omega

/-- `28`-instruction stage query loader: copies `(regOutPtr, regOutLen)` into `(regAPtr, regALen)`,
sets `regBank := stageBank w j`, and writes `qBits.length :: packBits w qBits` onto `snap` in
`stageBank w j` via `ramLoadAtBankCode`. -/
@[expose] def loadGQAtStageBankCode {r_A : ℕ} (w : ℕ) (j : Fin 8) (basePC : ℕ) : CProg r_A :=
  [ .copy regAPtr regOutPtr, .copy regALen regOutLen, .const regBank (stageBank w j) ] ++
  ramLoadAtBankCode regAPtr regALen (basePC + 3)

@[simp] theorem loadGQAtStageBankCode_length {r_A : ℕ} (w : ℕ) (j : Fin 8) (basePC : ℕ) :
    (loadGQAtStageBankCode (r_A := r_A) w j basePC).length = 28 := rfl

theorem loadGQAtStageBankCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w : ℕ) (j : Fin 8) (basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 28 → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK (loadGQAtStageBankCode w j basePC) :=
  progAllowed_append (by simp [ProgAllowed, InstrAllowed, regBank, regAPtr, regALen, not_isProtectedCapReg_sys])
    (ramLoadAtBankCode_progAllowed regAPtr regALen (basePC + 3) rfl rfl rfl rfl rfl rfl
      (fun t ht1 ht2 => hIn t (by omega) (by omega)))

theorem loadGQAtStageBankCode_progSmallC {r_A w slotWords : ℕ} (j : Fin 8) (basePC : ℕ)
    (G_geom : BankGeom w slotWords) (hPC : basePC + 30 < immCapC) :
    ProgSmallC (loadGQAtStageBankCode (r_A := r_A) w j basePC) := by
  have hBank : stageBank w j < immCapC := G_geom.bank_lt_immCap (by have := j.isLt; omega)
  dsimp only [loadGQAtStageBankCode]
  exact progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBank])
    (ramLoadAtBankCode_progSmallC regAPtr regALen (basePC + 3) (regSmall_sys _) (regSmall_sys _) (by omega))

private theorem stageLoadGQ_post {r_A w slotWords : ℕ} (j : Fin 8) (qBits : List Bool)
    (G_geom : BankGeom w slotWords) (hFitQL : Fits w qBits.length)
    (hSlotQ : wordsFor w qBits.length ≤ slotWords) {c c' : CCfg r_A} (hGInv : GlobalStateInv w c)
    (hMem : c'.data.mem = writeWords c.data.mem (stageBank w j) (qBits.length :: packBits w qBits))
    (hFrAll : ∀ rg : CReg r_A,
      rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg)
    (hTc : c'.touched ⊆ insert (stageBank w j) c.touched ∪
      Finset.Ico (upGQSlot w slotWords j.val) (upGQSlot w slotWords j.val + wordsFor w qBits.length) ∪
      Finset.Ico (stageBank w j + 1) (stageBank w j + 1 + wordsFor w qBits.length)) :
    GlobalStateInv w c' ∧
    (∀ u < bankSz w, c'.data.mem (stageBank w j + u) =
      (writeWords (fun k => c.data.mem (stageBank w j + k)) 0 (qBits.length :: packBits w qBits)) u) ∧
    (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c'.data.mem addr = c.data.mem addr) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hj8 := j.isLt; have hSF := G_geom.hSlot_fit; have hSLo := G_geom.hSlot_lo
  have hBankEnd := stageBank_end (w := w) j
  have hUpEnd := slotBase_end G_geom (s := 3 + 3 * j.val) (by omega)
  have hBankEq := writeWords_stageBank_eq (w := w) j (m0 := c.data.mem) (m := c.data.mem)
    (ws := qBits.length :: packBits w qBits) (fun _ _ => rfl)
    (by simp only [List.length_cons, packBits_length hw0]; omega)
  refine ⟨globalStateInv_of_frame hGInv hFrAll (by chain_not_mem) (by chain_not_mem) (by chain_not_mem)
      (fun _ => by chain_not_mem) (fun a => by rw [hMem]; exact memFits_writeWords_len_packBits hGInv.hMemFits hFitQL a)
      (fun a ha => by
        have ha' := hTc ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
        rcases ha' with ((rfl | ha0) | _) | _
        · omega
        · exact hGInv.hTouched a ha0
        · unfold upGQSlot at *; omega
        · omega),
    fun u hu => by rw [hMem]; exact hBankEq.1 u hu, fun addr hA => by rw [hMem]; exact hBankEq.2 addr hA⟩

theorem loadGQAtStageBankCode_exec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime basePC : ℕ} (j : Fin 8) {p : CProg r_A} (qBits : List Bool)
    (G_geom : BankGeom w slotWords) (hProg : ProgAt p basePC (loadGQAtStageBankCode w j basePC))
    (c : CCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hOP : c.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOL : c.data.regs regOutLen = qBits.length)
    (hUnp : unpackWords w c.data.mem (upGQSlot w slotWords j.val) qBits.length = qBits)
    (hFitQL : Fits w qBits.length) (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hTime : c.time + (21 * qBits.length + 10) ≤ maxTime) :
    let bankBase := stageBank w j
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 28 ∧
      (∀ u < bankSz w, c'.data.mem (bankBase + u) =
        (writeWords (fun k => c.data.mem (bankBase + k)) 0 (qBits.length :: packBits w qBits)) u) ∧
      (∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (21 * qBits.length + 10) ∧
      ∀ rg : CReg r_A,
        rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro bankBase
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hj8 := j.isLt; have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit
  have hSLo := G_geom.hSlot_lo
  have hBankEnd := stageBank_end (w := w) j; have hUpGe := slotBase_ge w slotWords (3 + 3 * j.val)
  have hUpEnd := slotBase_end G_geom (s := 3 + 3 * j.val) (by omega)
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let b0 : CProg r_A := [ .copy regAPtr regOutPtr, .copy regALen regOutLen, .const regBank bankBase ]
  have hs02 := ramExec_straight_noMem (spec := spec) (maxTime := maxTime) (is := b0) hP0 hpc rfl
    ⟨stageBank_fits G_geom j, trivial⟩ (by dsimp [b0]; omega)
  let c₃ : CCfg r_A := ⟨basePC + 3, ⟨(straightData b0 c.data).regs, c.data.mem⟩, c.time + 3, c.queries, c.touched⟩
  have hFr3 := straightData_regs_of_not_mem b0 c.data
  dsimp only [b0, straightWrittenRegs] at hFr3
  have hAP3 : c₃.data.regs regAPtr = upGQSlot w slotWords j.val := by
    dsimp only [c₃, b0]; chain_upd; exact hOP
  have hAL3 : c₃.data.regs regALen = qBits.length := by dsimp only [c₃, b0]; chain_upd; exact hOL
  have hB3 : c₃.data.regs regBank = bankBase := by dsimp only [c₃, b0]; chain_upd
  obtain ⟨c', hs3, hpc', hmem', hq', htc', ht', hfr'⟩ :=
    ramLoadAtBankCode_exec (spec := spec) (maxTime := maxTime) regAPtr regALen (basePC + 3) hw0
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by chain_ne, by chain_ne⟩)
      (by simpa using hP1) c₃ rfl ((hFr3 _ (by chain_not_mem)).trans hGInv.hZero)
      ((hFr3 _ (by chain_not_mem)).trans hGInv.hOne) ((hFr3 _ (by chain_not_mem)).trans hGInv.hW)
      (Or.inr (by rw [hAP3, hAL3, hB3]; unfold upGQSlot; omega))
      (by rw [hAL3]; exact hFitQL) (by rw [hAP3, hAL3]; unfold Fits upGQSlot; omega)
      (by rw [hB3, hAL3]; unfold Fits; omega) (by rw [hAL3]; dsimp [c₃]; omega)
  rw [hAP3, hAL3, hB3] at hmem' htc'; dsimp only [c₃] at hmem' htc'; rw [hUnp] at hmem'
  have hFrAll : ∀ rg : CReg r_A,
      rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg =>
    (hfr' rg (frame_list_subset (by simp) hrg)).trans (hFr3 rg (frame_list_subset (by simp) hrg))
  obtain ⟨hG', hB1, hB2⟩ := stageLoadGQ_post j qBits G_geom hFitQL hSlotQ hGInv hmem' hFrAll htc'
  exact ⟨c', hs02.trans hs3, hG', by omega, hB1, hB2, hq', by rw [hAL3] at ht'; dsimp [c₃] at ht'; omega, hFrAll⟩

/-- `39`-instruction fast word-level stage query loader: stores `qBits.length` at `stageBank w j`
and packs `qBits` into `stageBank w j + 1 ..` via `packUnpackedFastCode` in
`≤ qBits.length + 21 * w + 15` steps (`64 ≤ w`), keeping `loadGQAtStageBankCode` untouched. -/
@[expose] def loadGQWordsAtStageBankCode {r_A : ℕ} (w : ℕ) (j : Fin 8) (basePC : ℕ) : CProg r_A :=
  [ .copy regAPtr regOutPtr, .copy regALen regOutLen, .const regBank (stageBank w j),
    .store regBank regALen, .bin .add regOutLen regBank regOne ] ++
  packUnpackedFastCode regAPtr regALen regOutLen (basePC + 5)

@[simp] theorem loadGQWordsAtStageBankCode_length {r_A : ℕ} (w : ℕ) (j : Fin 8) (basePC : ℕ) :
    (loadGQWordsAtStageBankCode (r_A := r_A) w j basePC).length = 39 := rfl

theorem loadGQWordsAtStageBankCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w : ℕ) (j : Fin 8) (basePC : ℕ) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 39 → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK (loadGQWordsAtStageBankCode w j basePC) :=
  progAllowed_append (by simp [ProgAllowed, InstrAllowed, regBank, regAPtr, regALen, regOutLen, not_isProtectedCapReg_sys])
    (packUnpackedFastCode_progAllowed regAPtr regALen regOutLen (basePC + 5) rfl rfl fun t ht1 ht2 => hIn t (by omega) (by omega))

theorem loadGQWordsAtStageBankCode_progSmallC {r_A w slotWords : ℕ} (j : Fin 8) (basePC : ℕ)
    (G_geom : BankGeom w slotWords) (hPC : basePC + 41 < immCapC) :
    ProgSmallC (loadGQWordsAtStageBankCode (r_A := r_A) w j basePC) := by
  have hBank : stageBank w j < immCapC := G_geom.bank_lt_immCap (by have := j.isLt; omega)
  dsimp only [loadGQWordsAtStageBankCode]
  exact progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBank])
    (packUnpackedFastCode_progSmallC regAPtr regALen regOutLen (basePC + 5) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega))

theorem loadGQWordsAtStageBankCode_exec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime basePC : ℕ} (j : Fin 8) {p : CProg r_A} (qBits : List Bool)
    (G_geom : BankGeom w slotWords) (hProg : ProgAt p basePC (loadGQWordsAtStageBankCode w j basePC))
    (c : CCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hOP : c.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOL : c.data.regs regOutLen = qBits.length)
    (hUnp : unpackWords w c.data.mem (upGQSlot w slotWords j.val) qBits.length = qBits)
    (hFitQL : Fits w qBits.length) (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hTime : c.time + (qBits.length + 21 * w + 15) ≤ maxTime) :
    let bankBase := stageBank w j
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 39 ∧
      (∀ u < bankSz w, c'.data.mem (bankBase + u) =
        (writeWords (fun k => c.data.mem (bankBase + k)) 0 (qBits.length :: packBits w qBits)) u) ∧
      (∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (qBits.length + 21 * w + 15) ∧
      ∀ rg : CReg r_A,
        rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro bankBase
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hj8 := j.isLt; have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit
  have hSLo := G_geom.hSlot_lo
  have hPosB := bankSz_pos w; have hBankEnd := stageBank_end (w := w) j
  have hUpGe := slotBase_ge w slotWords (3 + 3 * j.val)
  have hUpEnd := slotBase_end G_geom (s := 3 + 3 * j.val) (by omega)
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let b0 : CProg r_A := [ .copy regAPtr regOutPtr, .copy regALen regOutLen, .const regBank bankBase,
    .store regBank regALen, .bin .add regOutLen regBank regOne ]
  have hs04 := ramExec_straight (spec := spec) (maxTime := maxTime) (is := b0) hP0 hpc
    ⟨stageBank_fits G_geom j, by chain_upd; rw [hGInv.hOne]; exact stageBank_add_fits G_geom j (by omega), trivial⟩
    (by dsimp [b0]; omega)
  let c₅ : CCfg r_A := ⟨basePC + 5, straightData b0 c.data, c.time + 5, c.queries, straightTouched b0 c.data c.touched⟩
  have hFr5 := straightData_regs_of_not_mem b0 c.data
  dsimp only [b0, straightWrittenRegs] at hFr5
  have hAP5 : c₅.data.regs regAPtr = upGQSlot w slotWords j.val := by
    dsimp only [c₅, b0]; chain_upd; exact hOP
  have hAL5 : c₅.data.regs regALen = qBits.length := by
    dsimp only [c₅, b0]; chain_upd; exact hOL
  have hOL5 : c₅.data.regs regOutLen = bankBase + 1 := by
    dsimp only [c₅, b0]; chain_upd; rw [hGInv.hOne]
  have hMem5 : c₅.data.mem = Function.update c.data.mem bankBase qBits.length := by
    dsimp only [c₅, b0, straightData, RAMData.set]
    rw [regUpdate_self, Function.update_of_ne (by chain_ne), regUpdate_self, Function.update_of_ne (by chain_ne), hOL]
  have hTc5 : c₅.touched = insert bankBase c.touched := by dsimp only [c₅, b0, straightTouched, RAMData.set]; rw [regUpdate_self]
  have hNeBank : ∀ idx, upGQSlot w slotWords j.val + idx ≠ bankBase := fun idx => by unfold upGQSlot; omega
  obtain ⟨c', hs5, hpc', _, hmem', hq', htc', ht', hfr'⟩ :=
    packUnpackedFastCode_exec (spec := spec) (maxTime := maxTime) regAPtr regALen regOutLen qBits
      G_geom.hw_lo ⟨by chain_ne, by chain_ne, by chain_ne⟩
      (disj_sys3 (by simp [regAPtr, sysReg]) (by simp [regALen, sysReg]) (by simp [regOutLen, sysReg]))
      (by simpa using hP1) c₅ rfl ((hFr5 _ (by chain_not_mem)).trans hGInv.hZero)
      ((hFr5 _ (by chain_not_mem)).trans hGInv.hOne) ((hFr5 _ (by chain_not_mem)).trans hGInv.hW) hAL5
      (by rw [hAP5]; exact (unpackWords_congr w _ _ fun idx _ => by rw [hMem5, Function.update_of_ne (hNeBank idx)]).trans hUnp)
      (fun idx _ => by rw [hAP5, hMem5, Function.update_of_ne (hNeBank idx)]; exact hGInv.hMemFits _)
      (Or.inr (by rw [hAP5, hOL5]; unfold upGQSlot; omega)) hFitQL
      (by rw [hAP5]; unfold Fits upGQSlot; omega) (by rw [hOL5]; unfold Fits; omega) (by dsimp [c₅]; omega)
  rw [hOL5, hMem5, ← writeWords_cons] at hmem'; rw [hAP5, hOL5, hTc5] at htc'
  have hFrAll : ∀ rg : CReg r_A,
      rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg =>
    (hfr' rg (frame_list_subset (by simp) hrg)).trans (hFr5 rg (frame_list_subset (by simp) hrg))
  obtain ⟨hG', hB1, hB2⟩ := stageLoadGQ_post j qBits G_geom hFitQL hSlotQ hGInv hmem' hFrAll htc'
  exact ⟨c', Eq.trans (by simpa [c₅, b0] using hs04) hs5, hG', by omega, hB1, hB2, hq', by dsimp [c₅] at ht'; omega, hFrAll⟩

/-- `4`-instruction Boolean input loader at `stageBank w j`: sets `regBank := stageBank w j` and
writes `[1, sBit j]` (`ramLoad w snap [b]`) into `stageBank w j`. -/
@[expose] def loadBoolForStageCode {r_A : ℕ} (w : ℕ) (j : Fin 8) : CProg r_A :=
  [.const regBank (stageBank w j)] ++ loadBoolAtBankCode (sBit j)

@[simp] theorem loadBoolForStageCode_length {r_A : ℕ} (w : ℕ) (j : Fin 8) :
    (loadBoolForStageCode (r_A := r_A) w j).length = 4 := rfl

theorem loadBoolForStageCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w : ℕ) (j : Fin 8) :
    ProgAllowed (CAllow r_A) tgtOK (loadBoolForStageCode w j) :=
  progAllowed_append (by simp [ProgAllowed, InstrAllowed, regBank, not_isProtectedCapReg_sys])
    (loadBoolAtBankCode_progAllowed (sBit j))

theorem loadBoolForStageCode_progSmallC {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) : ProgSmallC (loadBoolForStageCode (r_A := r_A) w j) := by
  have hBank : stageBank w j < immCapC := G_geom.bank_lt_immCap (by have := j.isLt; omega)
  exact progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBank])
    (loadBoolAtBankCode_progSmallC (sBit j) (regSmall_fR_chain _))

theorem loadBoolForStageCode_exec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r₀ r_A w slotWords maxTime basePC : ℕ} (j : Fin 8) {p : CProg r_A} (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (loadBoolForStageCode w j)) (snap : RAMSnapshot r₀) (b : Bool)
    (c : CCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hBit : c.data.regs (sBit j) = (if b then 1 else 0))
    (hMemSnap : ∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 4 ∧
      (∀ u < bankSz w, c'.data.mem (stageBank w j + u) =
        (writeWords snap.data.mem 0 ([b].length :: packBits w [b])) u) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + 4 ∧
      ∀ rg : CReg r_A, rg ≠ regBank → rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  let bankBase := stageBank w j; have hBankEnd := stageBank_end (w := w) j
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regBank bankBase) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hP0 0 (by simp)) (stageBank_fits G_geom j) (by omega)
  obtain ⟨c₀, c', hLoad, hs1, hpc', _, _, _, _, hMemC0, hMemOut, hMemLt, hFr', hq', htc', ht'⟩ :=
    loadBoolAtBankCode_exec (spec := spec) (maxTime := maxTime) (bankBase := bankBase)
      (bankSize := bankSz w) hw2 (by chain_ne) (by omega) (by omega) hP1 snap b c₁ rfl
      (by dsimp only [c₁]; chain_upd; exact hGInv.hOne) (by dsimp only [c₁]; chain_upd)
      (by dsimp only [c₁]; chain_upd; exact hBit) hMemSnap (by dsimp [c₁]; omega)
  have hc₀Mem := (ramLoad_eq_fields hLoad).2.2.2.2.1
  have hFrAll : ∀ rg : CReg r_A, rg ∉ ([regBank, regTmp1] : List _) → c'.data.regs rg = c.data.regs rg := by
    intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFr' rg hrg.2).trans (by simp [c₁, RAMData.set, Function.update_of_ne hrg.1])
  have hG' : GlobalStateInv w c' :=
    globalStateInv_of_frame hGInv hFrAll (by chain_not_mem) (by chain_not_mem) (by chain_not_mem)
      (fun _ => by chain_not_mem) (fun a => hMemLt a (hGInv.hMemFits a)) fun a ha => by
        rcases Finset.mem_union.1 (htc' ha) with ha0 | haI
        · exact hGInv.hTouched a ha0
        · simp only [Finset.mem_Ico] at haI; omega
  exact ⟨c', hs0.trans hs1, hG', by omega, fun u hu => by rw [hMemC0 u hu, hc₀Mem],
    fun addr hA => hMemOut addr (by dsimp [bankBase]; omega), hq', by dsimp [c₁] at ht'; omega,
    fun rg nB nT1 => hFrAll rg (by simp [nB, nT1])⟩

section StageRunHelpers

variable {ιP ιG ιOut : Type}
  {Prim : OracleSpec ιP} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec G_out.Domain] [BitPair G_out]
  [BitCodec spec_out.Domain] [BitPair spec_out]
  {bPrim : Prim.Domain → ℕ} {ansG_out : G_out.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {PE : PrimEnv Prim bPrim spec_out ansOut mode clsP}
  {r₀ r_A w slotWords maxTime subNumCallers n_out nAns_out : ℕ}
  {qPredOut : G_out.Domain → Prop} {p : CProg r_A} {j : Fin 8} {σ_ext β : Type}
  {Rel_final : Option (List Bool × CCfg r_A) → β → Prop}
  {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → CCfg r_A → Prop}
  {stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β)}

/-- Unified `loadFinPC` finish runner (`stage_fin_from_loadFin`), shared by `step1AdvSub` (`phIdx = 2`)
and `step2AdvSub` (`phIdx = 5`). -/
private theorem stage_fin_from_loadFin (hr₀ : r₀ ≤ 256)
    (E : StageRunEnv PE r_A w slotWords maxTime subNumCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame)
    {hDonePC loadFinPC finUnitPC finRouterPC phIdx tFin : ℕ} {Q_fin : PhaseQSpec}
    (finishP : RAMProgram r₀) (hPhLt : phIdx < E.phaseDispPCs.length)
    (hPhDisp : E.phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 finUnitPC finishP)
    (hFinEq : finUnitPC = loadFinPC + 4) (hSitesFin : (advQuerySitesAux 0 finishP).length < 2 ^ w)
    (hTFinBank : tFin ≤ bankSz w) (hwTFin : w * tFin < 2 ^ w)
    (hProgLoadFin : ProgAt p loadFinPC (loadBoolForStageCode w j))
    (hProgFinUnit : ProgAt p finUnitPC
      (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w) finUnitPC finRouterPC hDonePC E.faultPC finishP))
    (hProgFinRouter : ProgAt p finRouterPC
      (stagePhaseRouterCode j phIdx (subNumCallers + phIdx)
        (PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC))
    {K_halt : Bool → σ_ext → OCompAns spec_out ansOut β}
    (hExit : StageExitOK ansOut clsP w maxTime hDonePC p j Rel_final parentReserve parentInv K_halt)
    (cOutDec : List Bool → Bool) (hOutDec : ∀ bs, cOutDec bs = decodeOrDefault false bs)
    (snap₁ : RAMSnapshot r₀) (b : Bool) (st : σ_ext) (cap0 cap1 : ℕ) (c_lf : CCfg r_A)
    (hFits₁ : RAMDataFits w snap₁.data)
    (hCert : StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut finishP tFin Q_fin (fun _ _ => True) snap₁ [b])
    (hGLf : GlobalStateInv w c_lf) (hPLf : parentInv st c_lf)
    (hC0Lf : c_lf.data.regs (capReg 0) = cap0) (hC1Lf : c_lf.data.regs (capReg 1) = cap1)
    (hBankLf : c_lf.data.regs (sBank j) = stageBank w j) (hpcLf : c_lf.pc = loadFinPC)
    (hBitLf : c_lf.data.regs (sBit j) = (if b then 1 else 0))
    (hRegsLf : ∀ idx : Fin r₀, c_lf.data.regs (fR (embStage j hr₀ idx)) = snap₁.data.regs idx)
    (hMemLf : ∀ u < bankSz w, c_lf.data.mem (stageBank w j + u) = snap₁.data.mem u)
    (hTimeLf : c_lf.time + 4 + stagePhaseCost w subNumCallers n_out nAns_out tFin Q_fin + parentReserve st ≤ maxTime) :
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_lf)
      (foldSub PE.simPrim stepGame (fun (outBits, _) st' => K_halt (cOutDec outBits) st')
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none finishP tFin snap₁ [b])) st) := by
  have hj8 := j.isLt; have hPow := E.G_geom.pow_eq; have hPosB := bankSz_pos w
  have hBankEnd : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hBankEq : stageBank w j + bankSz w = (4 + (j.val + 1)) * bankSz w := by unfold stageBank; nat_ring
  obtain ⟨c_fu, hExLF, hGFu, hpcFu, hMemInFu, hMemOutFu, _, htFu, hFrFu⟩ :=
    loadBoolForStageCode_exec (spec := spec_out) (maxTime := maxTime) j E.G_geom hProgLoadFin
      snap₁ b c_lf hpcLf hGLf hBitLf hMemLf (by omega)
  rw [hExLF]
  exact stagePhase_exec_foldQB hr₀ E finishP hPhLt hPhDisp hSitesFin hTFinBank hwTFin
    hProgFinUnit hProgFinRouter (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) 0
    (fun (outBits, _) st' => K_halt (cOutDec outBits) st')
    (fun out₀ _ st' cap0' cap1' c_ex _ _ hGEx hPEx _ hC0Ex hC1Ex _ hpcEx ⟨hALEx, _⟩ _ hAPHiEx hUnpEx _ _ hTimeEx _ => by
      have hAPHiEx' : c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ stageBank w j + bankSz w := by
        rw [hALEx]; exact hAPHiEx
      exact hExit (cOutDec out₀) st' cap0' cap1' c_ex hGEx hPEx hC0Ex hC1Ex hpcEx
        (by unfold Fits; omega) (fun x hx => by simp only [Finset.mem_Ico] at hx; omega)
        (by rw [hALEx, hUnpEx, hOutDec]) (by omega))
    hFits₁ hCert hGFu
    (E.hParentPres hPLf (fun rg hS => hFrFu rg (fun h => by rw [h] at hS; chain_saved_work hS)
        (fun h => by rw [h] at hS; chain_saved_work hS))
      (fun addr hM => hMemOutFu addr (isSavedMemAbove_not_stageBank j hM)))
    trivial ((hFrFu _ (by stage_ne) (by stage_ne)).trans hC0Lf)
    ((hFrFu _ (by stage_ne) (by stage_ne)).trans hC1Lf)
    ((hFrFu _ (by stage_ne) (by stage_ne)).trans hBankLf)
    (by omega) (fun idx => (hFrFu _ (by stage_ne) (by stage_ne)).trans (hRegsLf idx))
    hMemInFu (by omega)

/-- Shared state-invariant bundle after `.const (sBit j) 0` (used by all three `fuel = 0` exits). -/
private theorem stage_after_setBit0 {r₀ r_A w slotWords : ℕ} {primCls : Fin 4} {j : Fin 8}
    {hr₀ : r₀ ≤ 256} {σ_ext : Type} {parentInv : σ_ext → CCfg r_A → Prop}
    (hParentPres : StageParentPres w slotWords primCls j parentInv)
    {snap : RAMSnapshot r₀} {st : σ_ext} {c0 c1 pc' t' : ℕ} {c : CCfg r_A}
    (hG : GlobalStateInv w c) (hP : parentInv st c)
    (hC0 : c.data.regs (capReg 0) = c0) (hC1 : c.data.regs (capReg 1) = c1)
    (hBk : c.data.regs (sBank j) = stageBank w j)
    (hRegs : ∀ idx : Fin r₀, c.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hMem : ∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u) :
    let c' : CCfg r_A := ⟨pc', c.data.set (sBit j) 0, t', c.queries, c.touched⟩
    GlobalStateInv w c' ∧ parentInv st c' ∧ c'.data.regs (capReg 0) = c0 ∧ c'.data.regs (capReg 1) = c1 ∧
    c'.data.regs (sBank j) = stageBank w j ∧ c'.data.regs (sBit j) = 0 ∧
    (∀ idx : Fin r₀, c'.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx) ∧
    (∀ u < bankSz w, c'.data.mem (stageBank w j + u) = snap.data.mem u) :=
  ⟨globalStateInv_of_single_fR hG rfl rfl (Finset.Subset.refl _),
   hParentPres hP (fun rg hS => by
     dsimp only [RAMData.set, sBit]
     rw [Function.update_of_ne (isSavedAbove_ne_low_fR hS _ (by dsimp; omega))])
     (fun _ _ => rfl),
   by chain_upd; exact hC0, by chain_upd; exact hC1,
   by dsimp only [RAMData.set]; rw [Function.update_of_ne (by stage_ne)]; exact hBk,
   by simp [RAMData.set],
   fun idx => by dsimp only [RAMData.set]; rw [Function.update_of_ne (by stage_ne)]; exact hRegs idx,
   hMem⟩

private theorem initBelow_after_passA {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (j : Fin 8)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {rf₁ rf₂ : Fin r_A → ℕ}, initP0 m₁ rf₁ →
      (∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr) →
      (∀ k, rf₂ k = rf₁ k) → initP0 m₂ rf₂)
    {c_in c_pa c_pa1 c_sub : CCfg r_A} (hInitBelow : InitBelow w initP0 (j.val + 1) c_in)
    (hSBPa : ∀ rg, IsSavedBelow j.val rg → c_pa.data.regs rg = c_in.data.regs rg)
    (hSMBPa : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c_pa.data.mem addr = c_in.data.mem addr)
    (hMemOutPA : ∀ addr, (addr < upGQSlot w slotWords j.val ∨ upGQSlot w slotWords j.val + slotWords ≤ addr) →
      c_pa1.data.mem addr = c_pa.data.mem addr)
    (hFrPA : ∀ rg, rg ∉ ([regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_pa1.data.regs rg = c_pa.data.regs rg)
    (hData : c_sub.data = c_pa1.data) : InitBelow w initP0 j.val c_sub := by
  have hj8 := j.isLt
  have hM : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c_sub.data.mem addr = c_in.data.mem addr :=
    fun addr hMBj => by
      rw [hData, hMemOutPA addr (Or.inl (isSavedMemBelow_not_slot (by omega) (by omega) hMBj)), hSMBPa addr hMBj]
  have hR : ∀ rg, IsSavedBelow j.val rg → c_sub.data.regs rg = c_in.data.regs rg :=
    fun rg hBj => by rw [hData, hFrPA rg (by savedB_not_mem hBj), hSBPa rg hBj]
  exact ⟨hInitP0Pres hInitBelow.1 (fun a h => hM a (isSavedMemBelow_mono (Nat.zero_le _) h))
      (fun k => hR (fA k) (Or.inl ⟨k, rfl⟩)),
    fun addr hLo hHi => by
      rw [hM addr (Or.inl hHi)]
      exact hInitBelow.2.1 addr hLo (lt_of_lt_of_le hHi (by bound_solve)),
    fun i hiLo hiHi => by rw [hR (fR i) (Or.inr ⟨i, Or.inr ⟨hiLo, hiHi⟩, rfl⟩)]; exact hInitBelow.2.2 i hiLo (by omega)⟩

/-- Shared Stage-Init runner (`stageInCode` → `R.initP` → `passAInCode` → `.jump subEntry`),
used by both `step1AdvSub` and `step2AdvSubCore`. -/
private theorem stage_run_init_to_sub (hr₀ : r₀ ≤ 256) {aIn : Type} [BitCodec aIn]
    (E : StageRunEnv PE r_A w slotWords maxTime subNumCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {rf₁ rf₂ : Fin r_A → ℕ}, initP0 m₁ rf₁ →
      (∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr) →
      (∀ k, rf₂ k = rf₁ k) → initP0 m₂ rf₂)
    {stageInPC initUnitPC initRouterPC passAPC subEntryPC tInit : ℕ}
    {inMode : StageInMode} {paMode : PassAInMode} {Q_init : PhaseQSpec}
    (initP : RAMProgram r₀) (cAInDec : List Bool → aIn) (inBits : List Bool)
    (Inv₀ : RAMSnapshot r₀ → Prop) (extraInv : CCfg r_A → Prop)
    (hExtraPres : ∀ {c₁ c₂ : CCfg r_A}, extraInv c₁ →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) → c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) → c₂.data.regs (sBit j) = c₁.data.regs (sBit j) → extraInv c₂)
    (hPhLt0 : 0 < E.phaseDispPCs.length) (hPhDisp0 : E.phaseDispPCs[0]'hPhLt0 = relocCallDispPC2 initUnitPC initP)
    (hInitEq : initUnitPC = stageInPC + stageInCodeLen w inMode)
    (hInFits : StageInFits w slotWords j.val inMode)
    (hPassAFits : match paMode with | .unitAIn => True | .slotAIn aLen => Fits w aLen ∧ wordsFor w aLen ≤ slotWords)
    (hSitesInit : (advQuerySitesAux 0 initP).length < 2 ^ w) (hTInitBank : tInit ≤ bankSz w) (hwTInit : w * tInit < 2 ^ w)
    (pStgIn : ProgAt p stageInPC (stageInCode w slotWords j.val (stageBank w j) stageInPC inMode))
    (pInitU : ProgAt p initUnitPC
      (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w) initUnitPC initRouterPC passAPC E.faultPC initP))
    (pR0 : ProgAt p initRouterPC
      (stagePhaseRouterCode j 0 (subNumCallers + 0) (PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC))
    (pPassA : ProgAt p passAPC (passAInCode w slotWords j.val passAPC paMode ++ [.jump subEntryPC]))
    {st₀ : σ_ext} {cap0 cap1 subReserve : ℕ} {c_in c_in0 : CCfg r_A}
    (hInitBelow : InitBelow w initP0 (j.val + 1) c_in)
    (hGIn0 : GlobalStateInv w c_in0) (hPIn0 : parentInv st₀ c_in0) (hExtraIn0 : extraInv c_in0)
    (hSBIn0 : ∀ rg, IsSavedBelow j.val rg → c_in0.data.regs rg = c_in.data.regs rg)
    (hMemIn0 : c_in0.data.mem = c_in.data.mem)
    (hC0In0 : c_in0.data.regs (capReg 0) = cap0) (hC1In0 : c_in0.data.regs (capReg 1) = cap1)
    (hBkIn0 : c_in0.data.regs (sBank j) = stageBank w j) (hpcIn0 : c_in0.pc = stageInPC)
    (hRegsIn0 : ∀ idx : Fin r₀, c_in0.data.regs (fR (embStage j hr₀ idx)) = 0)
    (hInBitsEq : stageInBits w slotWords c_in.data.mem inMode = inBits)
    (hCert : StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut initP tInit Q_init
      (fun aBits snap₀ =>
        (match paMode with
          | .unitAIn => BitCodec.encode (cAInDec aBits) = []
          | .slotAIn aLen => aBits.length = aLen ∧ aBits = BitCodec.encode (cAInDec aBits)) ∧ Inv₀ snap₀)
      (RAMSnapshot.empty r₀) inBits)
    (hTimeIn0 : c_in0.time + stageInStepBound w inMode +
      stagePhaseCost w subNumCallers n_out nAns_out tInit Q_init +
      passAInStepBound paMode + 1 + subReserve + parentReserve st₀ ≤ maxTime)
    (K_sub : (List Bool × RAMSnapshot r₀) → σ_ext → OCompAns spec_out ansOut β)
    (hSubCont : ∀ (aBits : List Bool) (snap₀ : RAMSnapshot r₀) (st₁ : σ_ext) (c0_0 c1_0 : ℕ) (c_sub : CCfg r_A),
      RAMDataFits w snap₀.data → Inv₀ snap₀ → GlobalStateInv w c_sub → InitBelow w initP0 j.val c_sub →
      parentInv st₁ c_sub → extraInv c_sub → c_sub.data.regs (capReg 0) = c0_0 → c_sub.data.regs (capReg 1) = c1_0 →
      c_sub.data.regs (sBank j) = stageBank w j → c_sub.pc = subEntryPC →
      unpackWords w c_sub.data.mem (upGQSlot w slotWords j.val) paMode.bitLen = BitCodec.encode (cAInDec aBits) →
      (∀ idx : Fin r₀, c_sub.data.regs (fR (embStage j hr₀ idx)) = snap₀.data.regs idx) →
      (∀ u < bankSz w, c_sub.data.mem (stageBank w j + u) = snap₀.data.mem u) →
      c_sub.time + subReserve + parentReserve st₁ ≤ maxTime →
      CoupQB clsP Rel_final c0_0 c1_0 (SimExec spec_out ansOut w p maxTime c_sub) (K_sub (aBits, snap₀) st₁)) :
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_in0)
      (foldSub PE.simPrim stepGame K_sub
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none initP tInit (RAMSnapshot.empty r₀) inBits)) st₀) := by
  have hj8 := j.isLt
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
  obtain ⟨c_si, hsSI, hGSi, hpcSi, _, _, _, hMemBankSi, hMemOutSi, _, htSi, hFrSi⟩ :=
    stageInCode_exec (spec := spec_out) (maxTime := maxTime) (depth := j.val) j inMode E.G_geom
      hInFits pStgIn c_in0 hpcIn0 hGIn0 (by omega)
  rw [hMemIn0, hInBitsEq] at hMemBankSi
  have hSnap0Mem : ∀ k < bankSz w, c_in.data.mem (stageBank w j + k) = 0 := fun k hk => by
    refine hInitBelow.2.1 _ ?_ ?_
    · unfold stageBank; have : 4 * bankSz w ≤ (4 + j.val) * bankSz w := by bound_solve
      omega
    · have hEq : stageBank w j + bankSz w = (4 + (j.val + 1)) * bankSz w := by unfold stageBank; nat_ring
      omega
  let localInitInv : CCfg r_A → Prop := fun c =>
    (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_in.data.regs rg) ∧
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_in.data.mem addr) ∧ extraInv c
  rw [hsSI]
  refine stagePhase_exec_foldQB hr₀ E initP hPhLt0 hPhDisp0 hSitesInit hTInitBank hwTInit
    pInitU pR0 localInitInv
    (fun ⟨h1, h2, h3⟩ hR hM hF1 hF2 hMd hBt =>
      ⟨fun rg hB => (hR rg hB).trans (h1 rg hB), fun addr hMB => (hM addr hMB).trans (h2 addr hMB),
       hExtraPres h3 hF1 hF2 hMd hBt⟩)
    (passAInStepBound paMode + 1 + subReserve) K_sub
    (fun aBits snap₀ st₁ c0_0 c1_0 c_pa hFits₀ ⟨hPostA, hInv₀⟩ hGPa hPPa
      ⟨hSBPa, hSMBPa, hExtraPa⟩ hC0Pa hC1Pa hBankPa hpcPa ⟨hALPa, _⟩ _ hAPHiPa hUnpPa hRegsPa hMemPa
      hTimePa _ => ?_)
    (ramDataFits_empty w r₀) hCert hGSi
    (E.hParentPres hPIn0 (fun rg hS => hFrSi rg (by savedA_not_mem hS))
      (fun addr hM => hMemOutSi addr (isSavedMemAbove_not_stageBank j hM)
        (isSavedMemAbove_not_slot hM (by omega) (by omega))))
    ⟨fun rg hB => (hFrSi rg (by savedB_not_mem hB)).trans (hSBIn0 rg hB),
     fun addr hM => by
       rw [hMemOutSi addr (isSavedMemBelow_not_stageBank j le_rfl hM)
         (Or.inl (isSavedMemBelow_not_slot (by omega) (by omega) hM)), hMemIn0],
     hExtraPres hExtraIn0 (hFrSi _ (by stage_not_mem)) (hFrSi _ (by stage_not_mem))
       (hFrSi _ (by stage_not_mem)) (hFrSi _ (by stage_not_mem))⟩
    ((hFrSi _ (by stage_not_mem)).trans hC0In0) ((hFrSi _ (by stage_not_mem)).trans hC1In0)
    ((hFrSi _ (by stage_not_mem)).trans hBkIn0)
    (by rw [stageInCode_length] at hpcSi; omega)
    (fun idx => (hFrSi _ (by stage_not_mem)).trans (hRegsIn0 idx))
    (fun u hu => (hMemBankSi u hu).trans (writeWords_zero_congr (hSnap0Mem u hu))) (by omega)
  obtain ⟨pPACode, pPAJump⟩ := ProgAt.split_append pPassA
  obtain ⟨c_pa1, hsPA, hGPa1, hpcPa1, hAUnp1, hMemOutPA, _, htPA, hFrPA⟩ :=
    passAInCode_exec (spec := spec_out) (maxTime := maxTime) paMode (cAInDec aBits) E.G_geom (by omega)
      pPACode c_pa hpcPa hGPa (by rw [hALPa]; exact le_trans hAPHiPa hBankEnd12)
      (by cases paMode with
          | unitAIn => exact hPostA
          | slotAIn aLen =>
              obtain ⟨hL_eq, hB_eq⟩ := hPostA; obtain ⟨hFA, hWA⟩ := hPassAFits
              exact ⟨hALPa.trans hL_eq, by rw [← hL_eq, hUnpPa]; exact hB_eq, hFA, hWA⟩)
      (by omega)
  rw [passAInCode_length] at hpcPa1
  let c_sub := RAMCfg.mk subEntryPC c_pa1.data (c_pa1.time + 1) c_pa1.queries c_pa1.touched
  have hsJmp : ramExec (spec := spec_out) w p maxTime c_pa1 = ramExec (spec := spec_out) w p maxTime c_sub :=
    exec_jump c_pa1 (by have h0 := pPAJump 0 (by simp); rw [passAInCode_length, Nat.add_zero] at h0; rwa [hpcPa1]) (by omega)
  rw [hsPA, hsJmp]
  exact hSubCont aBits snap₀ st₁ c0_0 c1_0 c_sub hFits₀ hInv₀
    ⟨hGPa1.hZero, hGPa1.hOne, hGPa1.hW, hGPa1.hMemFits, hGPa1.hTouched, hGPa1.hCapsFit⟩
    (initBelow_after_passA j hInitP0Pres hInitBelow hSBPa hSMBPa hMemOutPA hFrPA rfl)
    (E.hParentPres hPPa (fun rg hS => hFrPA rg (by savedA_not_mem hS))
      (fun addr hM => hMemOutPA addr (isSavedMemAbove_not_slot hM (by omega) (by omega))))
    (hExtraPres hExtraPa (hFrPA _ (by stage_not_mem)) (hFrPA _ (by stage_not_mem))
      (hFrPA _ (by stage_not_mem)) (hFrPA _ (by stage_not_mem)))
    ((hFrPA _ (by stage_not_mem)).trans hC0Pa) ((hFrPA _ (by stage_not_mem)).trans hC1Pa)
    ((hFrPA _ (by stage_not_mem)).trans hBankPa) rfl hAUnp1
    (fun idx => (hFrPA _ (by stage_not_mem)).trans (hRegsPa idx))
    (fun u hu => (hMemOutPA _ (Or.inl (by
      have := slotBase_ge w slotWords (3 + 3 * j.val); unfold upGQSlot
      omega))).trans (hMemPa u hu))
    (by dsimp [c_sub]; omega)

/-- Shared query-handler runner (`c_dec = c_up.data.set fuelReg fuel'` → `loadGQWordsAtStageBankCode`
→ `stagePhase_exec_foldQB`), shared by `step1AdvSub`, `step2_sub_preQuery`, and `step2_sub_postQuery`. -/
private theorem stage_dec_loadGQ_execPhase (hr₀ : r₀ ≤ 256)
    (E : StageRunEnv PE r_A w slotWords maxTime subNumCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame)
    {loadPC unitPC routerPC exitPC phIdx T₀ fuel' tDec : ℕ} {qs : PhaseQSpec}
    (fuelReg : CReg r_A) (hFR : fuelReg = sFuel1 j ∨ fuelReg = sFuel2 j)
    (p₀ : RAMProgram r₀) {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    (qBits : List Bool) (snap : RAMSnapshot r₀) (extraInv : CCfg r_A → Prop)
    (hExtraPres : ∀ {c₁ c₂ : CCfg r_A}, extraInv c₁ →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) → c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) → c₂.data.regs (sBit j) = c₁.data.regs (sBit j) → extraInv c₂)
    (hPhLt : phIdx < E.phaseDispPCs.length) (hPhDisp : E.phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hUnitEq : unitPC = loadPC + 39) (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hT₀Bank : T₀ ≤ bankSz w) (hwT₀ : w * T₀ < 2 ^ w)
    (hFitQL : Fits w qBits.length) (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (pLoadGQ : ProgAt p loadPC (loadGQWordsAtStageBankCode w j loadPC))
    (pUnit : ProgAt p unitPC
      (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w) unitPC routerPC exitPC E.faultPC p₀))
    (pRouter : ProgAt p routerPC
      (stagePhaseRouterCode j phIdx (subNumCallers + phIdx) (PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC))
    {st : σ_ext} {c0 c1 postReserve : ℕ} {c_up : CCfg r_A} (hFitsSnap : RAMDataFits w snap.data)
    (hCert : StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut p₀ T₀ qs post₀ snap qBits)
    (hGUp : GlobalStateInv w c_up) (hPUp : parentInv st c_up)
    (hC0Up : c_up.data.regs (capReg 0) = c0) (hC1Up : c_up.data.regs (capReg 1) = c1)
    (hBkUp : c_up.data.regs (sBank j) = stageBank w j)
    (hOPUp : c_up.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOLUp : c_up.data.regs regOutLen = qBits.length)
    (hUnpUp : unpackWords w c_up.data.mem (upGQSlot w slotWords j.val) qBits.length = qBits)
    (hRegsUp : ∀ idx : Fin r₀, c_up.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hMemUp : ∀ u < bankSz w, c_up.data.mem (stageBank w j + u) = snap.data.mem u)
    (hExtraDec : extraInv ⟨loadPC, c_up.data.set fuelReg fuel', c_up.time + tDec, c_up.queries, c_up.touched⟩)
    (hTimeDec : (c_up.time + tDec) + (qBits.length + 21 * w + 15) +
      stagePhaseCost w subNumCallers n_out nAns_out T₀ qs + postReserve + parentReserve st ≤ maxTime)
    (K_exit : (List Bool × RAMSnapshot r₀) → σ_ext → OCompAns spec_out ansOut β)
    (hExit : ∀ (outBits : List Bool) (snap' : RAMSnapshot r₀) (st' : σ_ext) (c0' c1' : ℕ) (c_ex : CCfg r_A),
      RAMDataFits w snap'.data → post₀ outBits snap' → GlobalStateInv w c_ex → parentInv st' c_ex →
      (∀ rg, IsSavedBelow j.val rg → c_ex.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c_ex.data.mem addr = c_up.data.mem addr) →
      extraInv c_ex → c_ex.data.regs (capReg 0) = c0' → c_ex.data.regs (capReg 1) = c1' →
      c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = exitPC →
      (c_ex.data.regs regALen = outBits.length ∧ Fits w outBits.length) →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ idx : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ idx)) = snap'.data.regs idx) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
      c_ex.time + postReserve + parentReserve st' ≤ maxTime → c_up.queries ≤ c_ex.queries →
      CoupQB clsP Rel_final c0' c1' (SimExec spec_out ansOut w p maxTime c_ex) (K_exit (outBits, snap') st')) :
    CoupQB clsP Rel_final c0 c1
      (SimExec spec_out ansOut w p maxTime ⟨loadPC, c_up.data.set fuelReg fuel', c_up.time + tDec, c_up.queries, c_up.touched⟩)
      (foldSub PE.simPrim stepGame K_exit
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none p₀ T₀ snap qBits)) st) := by
  let c_dec : CCfg r_A := ⟨loadPC, c_up.data.set fuelReg fuel', c_up.time + tDec, c_up.queries, c_up.touched⟩
  have hGDec : GlobalStateInv w c_dec := by
    rcases hFR with rfl | rfl <;> exact globalStateInv_of_single_fR hGUp rfl rfl (Finset.Subset.refl _)
  have hNeFR : ∀ rg : CReg r_A, rg ≠ sFuel1 j → rg ≠ sFuel2 j → c_dec.data.regs rg = c_up.data.regs rg := fun rg h1 h2 => by
    dsimp only [c_dec, RAMData.set]; rcases hFR with rfl | rfl <;> rw [Function.update_of_ne (by assumption)]
  obtain ⟨c_hl, hsLoad, hGHl, hpcHl, hMemBankHl, hMemOutHl, hqHl, htHl, hFrHl⟩ :=
    loadGQWordsAtStageBankCode_exec (spec := spec_out) (maxTime := maxTime) j qBits E.G_geom
      pLoadGQ c_dec rfl hGDec (by rw [hNeFR _ (by stage_ne) (by stage_ne)]; exact hOPUp)
      (by rw [hNeFR _ (by stage_ne) (by stage_ne)]; exact hOLUp) hUnpUp hFitQL hSlotQ (by dsimp [c_dec]; omega)
  let localInv : CCfg r_A → Prop := fun c =>
    (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_up.data.regs rg) ∧
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_up.data.mem addr) ∧ extraInv c
  rw [hsLoad]
  exact stagePhase_exec_foldQB hr₀ E p₀ hPhLt hPhDisp hSitesLt hT₀Bank hwT₀ pUnit pRouter localInv
    (fun ⟨h1, h2, h3⟩ hR hM hF1 hF2 hMd hBt =>
      ⟨fun rg hB => (hR rg hB).trans (h1 rg hB), fun addr hMB => (hM addr hMB).trans (h2 addr hMB),
       hExtraPres h3 hF1 hF2 hMd hBt⟩)
    postReserve K_exit
    (fun outBits snap' st' c0' c1' c_ex hF hP hG hPE ⟨hSB, hSMB, hEx⟩ hC0 hC1 hBk hpc hAL hLo hHi hUnp hRg hMm hT hQ =>
      hExit outBits snap' st' c0' c1' c_ex hF hP hG hPE hSB hSMB hEx hC0 hC1 hBk hpc hAL hLo hHi hUnp hRg hMm hT
        (by dsimp [c_dec] at hqHl; omega))
    hFitsSnap hCert hGHl
    (E.hParentPres hPUp
      (fun rg hS => (hFrHl rg (by savedA_not_mem hS)).trans
        (hNeFR rg (isSavedAbove_ne_low_fR hS _ (by dsimp [sFuel1]; omega))
          (isSavedAbove_ne_low_fR hS _ (by dsimp [sFuel2]; omega))))
      (fun addr hMA => hMemOutHl addr (isSavedMemAbove_not_stageBank j hMA)))
    ⟨fun rg hB => (hFrHl rg (by savedB_not_mem hB)).trans
        (hNeFR rg (isSavedBelow_ne_high_fR hB _ (by dsimp [sFuel1]; omega) (by dsimp [sFuel1]; omega))
          (isSavedBelow_ne_high_fR hB _ (by dsimp [sFuel2]; omega) (by dsimp [sFuel2]; omega))),
     fun addr hMB => hMemOutHl addr (isSavedMemBelow_not_stageBank j le_rfl hMB),
     hExtraPres hExtraDec (hFrHl _ (by stage_not_mem)) (hFrHl _ (by stage_not_mem))
       (hFrHl _ (by stage_not_mem)) (hFrHl _ (by stage_not_mem))⟩
    ((hFrHl _ (by stage_not_mem)).trans ((hNeFR _ (by stage_ne) (by stage_ne)).trans hC0Up))
    ((hFrHl _ (by stage_not_mem)).trans ((hNeFR _ (by stage_ne) (by stage_ne)).trans hC1Up))
    ((hFrHl _ (by stage_not_mem)).trans ((hNeFR _ (by stage_ne) (by stage_ne)).trans hBkUp))
    (by omega)
    (fun idx => (hFrHl _ (by stage_not_mem)).trans ((hNeFR _ (by stage_ne) (by stage_ne)).trans (hRegsUp idx)))
    (fun u hu => (hMemBankHl u hu).trans (writeWords_zero_congr (hMemUp u hu))) (by dsimp [c_dec] at htHl; omega)

end StageRunHelpers

private theorem isSavedAbove_stage_fR {r_A : ℕ} (primCls : Fin 4) (j : Fin 8) (off : ℕ) (ho : off < 12) :
    IsSavedAbove primCls j.val (fR (r_A := r_A) ⟨16 + 12 * j.val + off, by have := j.isLt; unfold rChain; omega⟩) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp; omega, by have := j.isLt; dsimp; omega⟩, rfl⟩)))

private theorem isSavedAbove_embStage_self {r_A r₀ : ℕ} (primCls : Fin 4) (j : Fin 8)
    (hr₀ : r₀ ≤ 256) (idx : Fin r₀) :
    IsSavedAbove primCls j.val (fR (r_A := r_A) (embStage j hr₀ idx)) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨embStage j hr₀ idx, Or.inr (by dsimp [embStage]; omega), rfl⟩)))

private theorem isSavedMemAbove_stageBank_self {w slotWords u : ℕ} (j : Fin 8) (hu : u < bankSz w) :
    IsSavedMemAbove w slotWords j.val (stageBank w j + u) := by
  left; have hj8 := j.isLt
  have hEnd : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := by bound_solve
  have hEq : (4 + j.val) * bankSz w + bankSz w = (4 + j.val + 1) * bankSz w := by nat_ring
  unfold stageBank; exact ⟨by omega, by omega⟩

private theorem stage_fuelZero_jump_exec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w maxTime pc fzPC dstPC : ℕ} {p : CProg r_A} (j : Fin 8) (fuelReg : CReg r_A) {c : CCfg r_A}
    (hpc : c.pc = pc) (hF0 : c.data.regs fuelReg = 0) (hZ : c.data.regs regZero = 0)
    (hpBr : p[pc]? = some (.branch (.eq fuelReg regZero) fzPC))
    (hpSet0 : p[fzPC]? = some (.const (sBit j) 0))
    (hpJmp : p[fzPC + 1]? = some (.jump dstPC)) (hTime : c.time + 3 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime ⟨dstPC, c.data.set (sBit j) 0, c.time + 3, c.queries, c.touched⟩ :=
  (exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c (hpc ▸ hpBr) (by rw [hF0, hZ]) (by omega)).trans
    ((exec_const (spec := spec) (w := w) (maxTime := maxTime) ⟨fzPC, c.data, c.time + 1, c.queries, c.touched⟩
        hpSet0 (Nat.two_pow_pos w) (by dsimp only; omega)).trans
      (exec_jump (spec := spec) (w := w) (maxTime := maxTime)
        ⟨fzPC + 1, c.data.set (sBit j) 0, c.time + 2, c.queries, c.touched⟩ hpJmp (by dsimp only; omega)))

private theorem stage_fuelSucc_dec_exec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w maxTime pc fzPC fuel' : ℕ} {p : CProg r_A} (fuelReg : CReg r_A) {c : CCfg r_A}
    (hpc : c.pc = pc) (hF : c.data.regs fuelReg = fuel' + 1)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hFit : Fits w fuel')
    (hpBr : p[pc]? = some (.branch (.eq fuelReg regZero) fzPC))
    (hpSub : p[pc + 1]? = some (.bin .sub fuelReg fuelReg regOne)) (hTime : c.time + 2 ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime ⟨pc + 2, c.data.set fuelReg fuel', c.time + 2, c.queries, c.touched⟩ := by
  have h1 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c (hpc ▸ hpBr) (by rw [hF, hZ]; omega) (by omega)
  rw [hpc] at h1
  have h2 := exec_bin (spec := spec) (w := w) (maxTime := maxTime) ⟨pc + 1, c.data, c.time + 1, c.queries, c.touched⟩
    hpSub (by simp [RAMBinOp.eval, hF, hO]) hFit (by dsimp only; omega)
  simpa [Nat.add_assoc] using h1.trans h2

/-! ### Ambient-Primitive 1-Stage Kernel (`ambHandleLoop`, `ambEval1`) & L2 / L3 Commutation -/

/-- `Prim_amb`-preserving 1-stage handle loop: forwards coins (`.inl u`) and ambient primitives
(`.inr (.inl pa)`) unchanged, and handles `.inr (.inr t)` game queries via `liftComp G_out (evalRAMPhase ...)`. -/
@[expose] def ambHandleLoop {ιP ιA ιG ιW : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {aOut : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : GameWireCodec G_in) (cAOut : WireCodec aOut) (oa : OComp (Prim_amb + G_in) aOut) :
    ℕ → RAMSnapshot r → OComp (Prim_amb + G_out) (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OComp (Prim_amb + G_out) (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => OQ (Prim_amb + G_out) (.inl u) >>= fun r => rec r fuel snap
      | .inr (.inl pa) => OQ (Prim_amb + G_out) (.inr (.inl pa)) >>= fun r => rec r fuel snap
      | .inr (.inr t) => match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => liftComp G_out (evalRAMPhase (spec := Prim + G_out) w M handleP (tStep t) snap (game.encQ t)) >>=
              fun (outBits, snap') => rec (game.decR t outBits) fuel' snap')
    oa

/-- Ambient-primitive 1-stage transducer evaluation over `unifSpec + (Prim_amb + G_out)`.
Definitionally equal (`rfl`) to `liftEval1` when `Prim_amb = Prim` and `liftComp := fun _ X => X` (L2),
and commutes with `simPrimAdv (Sum.elim baseImpl primImpl)` to `R.evalKernel` when
`Prim_amb = Base + Prim` and `liftComp := fun W X => simulateQ (liftPrimInrAdv Base Prim W) X` (L3/Main). -/
@[expose] def ambEval1 {ιP ιA ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn aOut Out)
    (A : aIn → OComp (Prim_amb + G_in) aOut) (x : In) (qFuel : ℕ) : OComp (Prim_amb + G_out) Out := do
  let (aBits, snap₀) ← liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn.encode x))
  let (b, snap₁) ← ambHandleLoop liftComp wd M R.handleP (stepFuel wd R.tStep R.tStepK ws.game) ws.game ws.cAOut (A (ws.cAIn.decodeOut aBits)) qFuel snap₀
  let (outBits, _) ← liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M R.finishP R.tFin snap₁ (ws.cAOut.encode b))
  pure (ws.cOut.decodeOut outBits)

@[simp] theorem ambEval1_id_eq_liftEval1 {ιP ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn aOut Out)
    (A : aIn → OComp (Prim + G_in) aOut) (x : In) (qFuel : ℕ) :
    ambEval1 (Prim_amb := Prim) (fun _ X => X) R wd M ws A x qFuel =
      liftEval1 R wd M ws A x qFuel := rfl

private theorem runRAMHandleLoop_liftM_bind_c {ιG ιW : Type} {G : OracleSpec ιG}
    {W_chal : OracleSpec ιW} {α aOut : Type} [BitCodec W_chal.Domain] [BitPair W_chal]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OComp G aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut ((liftM m : OComp G α) >>= k) fuel snap =
      (liftM m : OComp W_chal α) >>= fun a => runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
          (OQ G (.inl u) >>= fun v => (liftM (mx v) : OComp G α) >>= k) fuel snap =
        (OQ W_chal (.inl u) >>= fun v =>
          (liftM (mx v) : OComp W_chal α) >>= fun a => runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (k a) fuel snap)
      dsimp only [runRAMHandleLoop]; simp only [OracleComp.construct_query_bind]
      exact bind_congr fun v => ih v

private theorem simulateQ_simPrimAdv_liftM_c {ιP ιW α : Type} {Prim : OracleSpec ιP}
    (primImpl : QueryImpl Prim ProbComp) (W : OracleSpec ιW) (m : ProbComp α) :
    simulateQ (simPrimAdv primImpl W) (liftM m : OComp (Prim + W) α) = (liftM m : OComp W α) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change simulateQ (simPrimAdv primImpl W)
          (OQ (Prim + W) (.inl u) >>= fun v => (liftM (mx v) : OComp (Prim + W) α)) =
        (OQ W (.inl u) >>= fun v => (liftM (mx v) : OComp W α))
      simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]; exact bind_congr fun v => ih v

theorem simulateQ_simPrimAdv_ambHandleLoop_l3 {ιB ιP ιG ιW : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {aOut : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    {r : ℕ} (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : GameWireCodec G_in) (cAOut : WireCodec aOut) (oa : OComp ((Base + Prim) + G_in) aOut) :
    let ambImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq
    ∀ (fuel : ℕ) (snap : RAMSnapshot r),
      simulateQ (simPrimAdv ambImpl G_out)
          (ambHandleLoop (fun W X => simulateQ (liftPrimInrAdv Base Prim W) X)
            w M handleP tStep game cAOut oa fuel snap) =
        simulateQ (simPrimAdv primImpl G_out)
          (runRAMHandleLoop (W_chal := Prim + G_out) w M handleP tStep game cAOut
            (simulateQ (simPrimAdv ambImpl G_in) oa) fuel snap) := by
  intro ambImpl
  let liftL3 : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp ((Base + Prim) + W) α :=
    fun W X => simulateQ (liftPrimInrAdv Base Prim W) X
  have hComm : ∀ {α : Type} (X : OComp (Prim + G_out) α),
      simulateQ (simPrimAdv ambImpl G_out) (simulateQ (liftPrimInrAdv Base Prim G_out) X) =
      simulateQ (simPrimAdv primImpl G_out) X := fun X => simulateQ_liftPrimInrAdv_comm baseImpl primImpl X
  induction oa with
  | pure b => intro _ _; rfl
  | queryBind q mx ih =>
      intro fuel snap; rcases q with u | (pa | t)
      · change simulateQ _ (LOQ ((Base + Prim) + G_out) (.inl u) >>= _) =
          simulateQ _ (LOQ (Prim + G_out) (.inl u) >>= _)
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        exact bind_congr fun r => ih r fuel snap
      · change simulateQ _ (LOQ ((Base + Prim) + G_out) (.inr (.inl pa)) >>= _) =
          simulateQ _ (runRAMHandleLoop w M handleP tStep game cAOut ((liftM (ambImpl pa) : OComp G_in _) >>= _) fuel snap)
        rw [runRAMHandleLoop_liftM_bind_c, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simPrimAdv, simulateQ_simPrimAdv_liftM_c]
        exact bind_congr fun r => ih r fuel snap
      · cases fuel with
        | zero => rfl
        | succ fuel' =>
            change simulateQ _ (liftL3 G_out _ >>= _) = simulateQ _ (_ >>= _)
            rw [simulateQ_bind, simulateQ_bind, hComm]
            exact bind_congr fun p => ih (game.decR t p.1) fuel' p.2

/-- **Exact `=` L3/Main commutation for `ambEval1`:** simulating `Base + Prim` via `ambImpl` on
`ambEval1` equals simulating `Prim` via `primImpl` on `R.evalKernel` applied to the simulated
child adversary `fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)`. -/
theorem simulateQ_simPrimAdv_ambEval1_l3 {ιB ιP ιG ιW ιT : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn aOut Out)
    (A : aIn → OComp ((Base + Prim) + G_in) aOut) (x : In) (qFuel : ℕ) :
    let ambImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq
    simulateQ (simPrimAdv ambImpl G_out)
        (ambEval1 (fun W X => simulateQ (liftPrimInrAdv Base Prim W) X) R wd M ws A x qFuel) =
      simulateQ (simPrimAdv primImpl G_out)
        (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel) := by
  intro ambImpl
  have hComm : ∀ {α : Type} (X : OComp (Prim + G_out) α),
      simulateQ (simPrimAdv ambImpl G_out) (simulateQ (liftPrimInrAdv Base Prim G_out) X) =
      simulateQ (simPrimAdv primImpl G_out) X := fun X => simulateQ_liftPrimInrAdv_comm baseImpl primImpl X
  unfold ambEval1 OracleRAMTransducer.evalKernel; dsimp only
  rw [simulateQ_bind, simulateQ_bind, hComm]
  refine bind_congr fun ⟨aBits, snap₀⟩ => ?_
  rw [simulateQ_bind, simulateQ_bind, simulateQ_simPrimAdv_ambHandleLoop_l3 baseImpl primImpl wd M R.handleP]
  refine bind_congr fun ⟨b, snap₁⟩ => ?_
  rw [simulateQ_bind, simulateQ_bind, hComm]
  exact bind_congr fun ⟨_, _⟩ => by simp only [simulateQ_pure]

/-! ### `AmbEnvLiftSupp`, `Step1Spec`, & `step1AdvSub` -/

/-- Support-inclusion and query-domain-predicate preservation certificate for `AE.liftComp`. -/
@[expose] def AmbEnvLiftSupp {ιP ιA ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP) : Prop :=
  (∀ {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitPair W] {ansW : W.Domain → ℕ} {α : Type}
    (X : OComp (Prim + W) α),
    support (SimAns (Prim_amb + W) (ansBudgetSum bAmb ansW) (AE.liftComp W X)) ⊆
      support (SimAns (Prim + W) (ansBudgetSum bPrim ansW) X)) ∧
  (∀ {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitPair W]
    {ansW : W.Domain → ℕ} {n_W : ℕ} {qPred : W.Domain → Prop} {α : Type} {X : OComp (Prim + W) α},
    AllGameQueriesShortWhere Prim W bPrim ansW n_W qPred X →
    AllGameQueriesShortWhere Prim_amb W bAmb ansW n_W qPred (AE.liftComp W X))

theorem ambEnvLiftSupp_l2Adv {ιP ιW : Type} (Prim : OracleSpec ιP) (W_leaf : OracleSpec ιW)
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec W_leaf.Domain] [BitPair W_leaf]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    AmbEnvLiftSupp (BankedChainStep.ambEnv_l2Adv Prim W_leaf bPrim bChal) :=
  ⟨fun _ => Set.Subset.rfl, fun h => h⟩

theorem ambEnvLiftSupp_l2Coin {ιP : Type} (Prim : OracleSpec ιP) [BitCodec Prim.Domain] [BitPair Prim]
    (bPrim : Prim.Domain → ℕ) : AmbEnvLiftSupp (BankedChainStep.ambEnv_l2Coin Prim bPrim) :=
  ⟨fun _ => Set.Subset.rfl, fun h => h⟩

theorem support_restrictAnsAt_liftPrimInrAdv_subset {ιB ιP ιW : Type}
    (Base : OracleSpec ιB) (Prim : OracleSpec ιP) (W : OracleSpec ιW)
    [BitCodec Base.Domain] [BitPair Base] [BitCodec Prim.Domain] [BitPair Prim] [BitCodec W.Domain] [BitPair W]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) {ansW : W.Domain → ℕ} {α : Type}
    (X : OComp (Prim + W) α) :
    support (SimAns ((Base + Prim) + W) (ansBudgetSum (ansBudgetSum bBase bPrim) ansW)
        (simulateQ (liftPrimInrAdv Base Prim W) X)) ⊆
      support (SimAns (Prim + W) (ansBudgetSum bPrim ansW) X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      intro x hx; rcases q with u | (pq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt, mem_support_bind_iff] at hx ⊢
        obtain ⟨r, hr, hx'⟩ := hx; exact ⟨r, hr, ih r hx'⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, mem_support_bind_iff] at hx ⊢
        obtain ⟨ans, _, hx'⟩ := hx
        have hShP := (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1
          ((shortAnsAt_sum_inl_iff (ansBudgetSum bBase bPrim) ansW (.inr pq) ans.1).1 ans.2)
        exact ⟨⟨ans.1, (shortAnsAt_sum_inl_iff bPrim ansW pq ans.1).2 hShP⟩, by simp, ih ans.1 hx'⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, mem_support_bind_iff] at hx ⊢
        obtain ⟨ans, _, hx'⟩ := hx
        have hShW := (shortAnsAt_sum_inr_iff (ansBudgetSum bBase bPrim) ansW wq ans.1).1 ans.2
        exact ⟨⟨ans.1, (shortAnsAt_sum_inr_iff bPrim ansW wq ans.1).2 hShW⟩, by simp, ih ans.1 hx'⟩

theorem ambEnvLiftSupp_l3Adv {ιB ιP ιW : Type} (Base : OracleSpec ιB) (Prim : OracleSpec ιP) (W_leaf : OracleSpec ιW)
    [BitCodec Base.Domain] [BitPair Base] [BitCodec Prim.Domain] [BitPair Prim] [BitCodec W_leaf.Domain] [BitPair W_leaf]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    AmbEnvLiftSupp (BankedChainStep.ambEnv_l3Adv Base Prim W_leaf bBase bPrim bChal) :=
  ⟨fun X => support_restrictAnsAt_liftPrimInrAdv_subset Base Prim _ bBase bPrim X,
   fun h => allGameQueriesShortWhere_liftPrimInrAdv Base Prim _ bBase bPrim h⟩

theorem ambEnvLiftSupp_l3Coin {ιB ιP : Type} (Base : OracleSpec ιB) (Prim : OracleSpec ιP)
    [BitCodec Base.Domain] [BitPair Base] [BitCodec Prim.Domain] [BitPair Prim]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    AmbEnvLiftSupp (BankedChainStep.ambEnv_l3Coin Base Prim bBase bPrim) :=
  ⟨fun X => support_restrictAnsAt_liftPrimInrAdv_subset Base Prim _ bBase bPrim X,
   fun h => allGameQueriesShortWhere_liftPrimInrAdv Base Prim _ bBase bPrim h⟩

section AdvSubWhereDef

variable {ιP ιA ιG ιOut : Type}
  {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
  [BitCodec G.Domain] [BitPair G] [BitCodec spec_out.Domain] [BitPair spec_out]
  {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}

/-- Query-predicate-aware refinement of `BankedChainStep.AdvSub`: tracks `qPred : G.Domain → Prop`
in `hShort` (`AllGameQueriesShortWhere`) and passes `qPred gq` into `_hStepGame`, without editing
`BankedChainStep.lean`. -/
structure AdvSubWhere (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop) (aIn : Type) [BitCodec aIn]
    (r_A w slotWords : ℕ) (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop) (depth : ℕ) where
  aInLen : ℕ
  comp : aIn → OComp (Prim_amb + G) Bool
  hShort : ∀ a : aIn, AllGameQueriesShortWhere Prim_amb G bAmb ansG n_G qPred (comp a)
  numCallers : ℕ
  mkRetTargets : ℕ → List ℕ
  hRetLen : ∀ basePC, (mkRetTargets basePC).length = numCallers
  codeLen : ℕ
  entryOff : ℕ
  qRetOff : ℕ
  hEntryOff : entryOff ≤ codeLen
  hQRetOff : qRetOff ≤ codeLen
  mkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A
  hCodeLen : ∀ basePC qUpPC hDonePC midPrimPC faultPC, (mkCode basePC qUpPC hDonePC midPrimPC faultPC).length = codeLen
  hRetBounds : ∀ basePC t, t ∈ mkRetTargets basePC → basePC ≤ t ∧ t ≤ basePC + codeLen
  hProgAllowed : ∀ {tgtOK : ℕ → Prop} (basePC qUpPC hDonePC midPrimPC faultPC : ℕ),
    tgtOK qUpPC → tgtOK hDonePC → tgtOK midPrimPC → tgtOK faultPC →
    (∀ t, basePC ≤ t → tgtOK t) → (∀ t, 21 ≤ t → tgtOK t) →
    ProgAllowed (CAllow r_A) tgtOK (mkCode basePC qUpPC hDonePC midPrimPC faultPC)
  instrBitsBound : ℕ
  hInstrBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    basePC + codeLen + 10 < immCapC →
    qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
    ((mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ instrBitsBound
  timeBudget : ℕ
  queryBudget : ℕ
  exec : ∀ {σ_ext β : Type} {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : CProg r_A} (_hMode : ModeSpec mode spec_out w clsP)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (mkRetTargets basePC ++ extraRets) faultPC p)
    (_hCallerFit : Fits w (numCallers + extraRets.length))
    (_hProg : ProgAt p basePC (mkCode basePC qUpPC hDonePC (AE.PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop)
    (_hParentPres : ∀ {st : σ_ext} {c₁ c₂ : CCfg r_A}, parentInv st c₁ →
      (∀ rg, IsSavedAbove AE.PE.primCls depth rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords depth addr → c₂.data.mem addr = c₁.data.mem addr) → parentInv st c₂)
    (stepGame : StepGFn(G, ansG, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β)
    (_hStepGame : ∀ (gq : G.Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ) (c_up : CCfg r_A)
      (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext → OCompAns spec_out ansOut β),
      qPred gq → (BitCodec.encode gq).length ≤ n_G → GlobalStateInv w c_up → parentInv st c_up →
      c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 → c_up.pc = qUpPC →
      c_up.data.regs regOutPtr = upGQSlot w slotWords depth →
      c_up.data.regs regOutLen = (BitCodec.encode gq).length →
      unpackWords w c_up.data.mem (upGQSlot w slotWords depth) (BitCodec.encode gq).length = BitCodec.encode gq →
      c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ queryBudget →
      (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a }) (ansBits : List Bool)
        (st' : σ_ext) (cap0' cap1' qParent : ℕ) (cRet : CCfg r_A),
        BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
        ansBits.length ≤ ansG gq → GlobalStateInv w cRet → parentInv st' cRet →
        cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
        cRet.pc = basePC + qRetOff → cRet.data.regs regALen = ansBits.length →
        unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
        (4 + depth) * bankSz w ≤ cRet.data.regs regAPtr →
        (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
          (slotBase w slotWords (4 + 3 * depth) ≤ cRet.data.regs regAPtr ∧
            cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
        (∀ rg, IsSavedBelow depth rg → cRet.data.regs rg = c_up.data.regs rg) →
        (∀ addr, IsSavedMemBelow w slotWords depth addr → cRet.data.mem addr = c_up.data.mem addr) →
        cRet.time + bRem + parentReserve st' ≤ maxTime → cRet.queries = c_up.queries + qParent →
        CoupQB clsP Rel_final cap0' cap1' (SimExec spec_out ansOut w p maxTime cRet) (K_after ans st')) →
      CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_up) (stepGame gq st K_after))
    (_hExit : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ) (c_done : CCfg r_A),
      GlobalStateInv w c_done → parentInv st c_done →
      c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 → c_done.pc = hDonePC →
      Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
      (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr) (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
        x < (4 + depth) * bankSz w) →
      decodeOrDefault false (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
      c_done.time + parentReserve st ≤ maxTime → qUsed ≤ queryBudget →
      CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_done) (K_halt b st))
    (a : aIn) (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : CCfg r_A),
    GlobalStateInv w c_in → InitBelow w initP0 depth c_in → parentInv st₀ c_in →
    c_in.data.regs (capReg 0) = cap0 → c_in.data.regs (capReg 1) = cap1 → c_in.pc = basePC + entryOff →
    unpackWords w c_in.data.mem (upGQSlot w slotWords depth) aInLen = BitCodec.encode a →
    c_in.time + timeBudget + parentReserve st₀ ≤ maxTime →
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_in)
      (foldSub AE.simAmb stepGame K_halt (SimAns (Prim_amb + G) (ansBudgetSum bAmb ansG) (comp a)) st₀)

/-- Lift an unconstrained `BankedChainStep.AdvSub` to `AdvSubWhere ... (fun _ => True)`. -/
@[expose] def advSubToWhere {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG : G.Domain → ℕ} {n_G : ℕ} {aIn : Type} [BitCodec aIn] {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSub AE ansG n_G aIn r_A w slotWords initP0 depth) :
    AdvSubWhere AE ansG n_G (fun _ => True) aIn r_A w slotWords initP0 depth where
  aInLen := sub.aInLen; comp := sub.comp
  hShort := fun a => allGameQueriesShortWhere_true_iff.2 (sub.hShort a)
  numCallers := sub.numCallers; mkRetTargets := sub.mkRetTargets; hRetLen := sub.hRetLen
  codeLen := sub.codeLen; entryOff := sub.entryOff; qRetOff := sub.qRetOff
  hEntryOff := sub.hEntryOff; hQRetOff := sub.hQRetOff; mkCode := sub.mkCode
  hCodeLen := sub.hCodeLen; hRetBounds := sub.hRetBounds; hProgAllowed := sub.hProgAllowed
  instrBitsBound := sub.instrBitsBound; hInstrBits := sub.hInstrBits
  timeBudget := sub.timeBudget; queryBudget := sub.queryBudget
  exec hMode H hCF hProg Rel pR pI hPP stepG KH hSG hEx :=
    sub.exec hMode H hCF hProg Rel pR pI hPP stepG KH
      (fun gq st c0 c1 bR qU cU KA => hSG gq st c0 c1 bR qU cU KA trivial) hEx

end AdvSubWhereDef

/-- Immediate-bound predicate on `StageInMode` ensuring `< immCapC` instruction immediates. -/
@[expose] def StageInSmall (w slotWords : ℕ) : StageInMode → Prop
  | .constBits bs => bs.length < immCapC ∧ (packBits w bs).length < bankSz w
  | .ctxPlusConst ctxLen tailBits => ctxLen < immCapC ∧ tailBits.length < immCapC ∧ (packBits w tailBits).length ≤ slotWords
  | .ctxPlusSlot ctxLen slotAddr slotLen => ctxLen < immCapC ∧ slotAddr < immCapC ∧ slotLen < immCapC

/-- Validated specification for wrapping a 1-stage `R : OracleRAMTransducer` around child `sub` at
stage `j : Fin 8`. Parametric in an abstract snapshot invariant `Inv : ℕ → RAMSnapshot R.r → Prop`
indexed by remaining query fuel `≤ qFuel`. -/
structure Step1Spec {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec G_in.Domain] [BitPair G_in] [BitCodec G_out.Domain] [BitPair G_out]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ) {qPredIn : G_in.Domain → Prop}
    (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ) (qPredOut : G_out.Domain → Prop)
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) (Inv : ℕ → RAMSnapshot R.r → Prop) : Prop where
  hLiftSupp : AmbEnvLiftSupp AE
  hLawPrim : LawfulBitCodec Prim.Domain
  hLawOut : LawfulBitCodec G_out.Domain
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hAOutDef : ws.cAOut.defaultVal = false
  hOutDec : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G_in.Domain, ws.game.encQ gq = BitCodec.encode gq
  hSlotIn : wordsFor w n_in ≤ slotWords
  hFitIn : Fits w n_in
  hSlotOut : wordsFor w n_out ≤ slotWords
  hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out
  hFitTotOut : Fits w (n_out + nAns_out + 1)
  hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w
  hInFits : StageInFits w slotWords j.val inMode
  hInSmall : StageInSmall w slotWords inMode
  hInSpec : ∀ (x_out : outIn) (c : CCfg r_A), InitBelow w initP0 (j.val + 1) c →
    unpackWords w c.data.mem (upGQSlot w slotWords (j.val + 1)) outInLen = BitCodec.encode x_out →
    stageInBits w slotWords c.data.mem inMode = ws.cIn.encode (toIn x_out)
  hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂
  hPassAFits : match paMode with | .unitAIn => True | .slotAIn aLen => Fits w aLen ∧ wordsFor w aLen ≤ slotWords
  hSubAInLen : sub.aInLen = paMode.bitLen
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesHandle : (advQuerySitesAux 0 R.handleP).length < 2 ^ w
  hSitesFin : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hTInitBank : R.tInit ≤ bankSz w
  hwTInit : w * R.tInit < 2 ^ w
  hTStepBank : R.tStep ≤ bankSz w
  hwTStep : w * R.tStep < 2 ^ w
  hTFinBank : R.tFin ≤ bankSz w
  hwTFin : w * R.tFin < 2 ^ w
  hQFuelFit : Fits w qFuel
  hQFuelSmall : qFuel < immCapC
  hInit : ∀ x_out : outIn,
    StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut R.initP R.tInit Q_init
      (fun aBits snap₀ =>
        (match paMode with
          | .unitAIn => BitCodec.encode (ws.cAIn.decodeOut aBits) = []
          | .slotAIn aLen => aBits.length = aLen ∧ aBits = BitCodec.encode (ws.cAIn.decodeOut aBits)) ∧
        Inv qFuel snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn.encode (toIn x_out))
  hStep : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv (fuel + 1) snap →
    ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut
        R.handleP (stepFuel w R.tStep R.tStepK ws.game gq) Q_step
        (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ outBits ∧
          Inv fuel snap')
        snap (ws.game.encQ gq)
  hFin : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv fuel snap → ∀ b : Bool,
    StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut
      R.finishP R.tFin Q_fin (fun _ _ => True) snap (ws.cAOut.encode b)

section Step1LogicHelpers

variable {ιP ιA ιG ιW ιOut : Type}
  {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
  {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {spec_out : OracleSpec ιOut}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
  [BitCodec G_in.Domain] [BitPair G_in] [BitCodec G_out.Domain] [BitPair G_out]
  [BitCodec spec_out.Domain] [BitPair spec_out]
  {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out : ℕ} {qPredOut : G_out.Domain → Prop}

/-- Shared `AllGameQueriesShortWhere` induction for `ambHandleLoop >>= finCont` (used by both
`step1_allGameQueriesShortWhere` and Stage 2 of `step2_allGameQueriesShortWhere_core`). -/
private theorem allGameQueriesShortWhere_ambHandleLoop
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (hLawOut : LawfulBitCodec G_out.Domain) (hLiftSupp : AmbEnvLiftSupp AE)
    {r w Q_step S_sp : ℕ} (hw0 : 0 < w)
    (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : GameWireCodec G_in) (cAOut : WireCodec Bool)
    (finCont : Bool × RAMSnapshot r → OComp (Prim_amb + G_out) Bool)
    (Inv : ℕ → RAMSnapshot r → Prop)
    (hFin : ∀ fuel snap, Inv fuel snap → ∀ b,
      AllGameQueriesShortWhere Prim_amb G_out bAmb ansG_out n_out qPredOut (finCont (b, snap)))
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      RAMPhaseHaltsStepAt (Prim + G_out) w handleP (tStep gq) Q_step S_sp (ansBudgetSum bPrim ansG_out)
        (fun s => ∀ x ∈ s, x < S_sp)
        (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ outBits ∧
          Inv fuel' snap') snap (game.encQ gq) ∧
      RAMPhaseCanonQueriesWhere (Prim + G_out) w (stageQBufOKWhere Prim G_out n_out qPredOut)
        handleP (tStep gq) (ansBudgetSum bPrim ansG_out) snap (game.encQ gq))
    (oa : OComp (Prim_amb + G_in) Bool)
    (hOA : AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa)
    (fuel : ℕ) (snap : RAMSnapshot r) (hInv : Inv fuel snap) :
    AllGameQueriesShortWhere Prim_amb G_out bAmb ansG_out n_out qPredOut
      (ambHandleLoop AE.liftComp w RAMMacros.none handleP tStep game cAOut oa fuel snap >>= finCont) := by
  induction oa generalizing fuel snap with
  | pure b => exact hFin fuel snap hInv b
  | queryBind q mx ih =>
      rcases q with u | (pa | gq)
      · exact fun r => ih r (hOA r) fuel snap hInv
      · exact fun a ha => ih a (hOA a ha) fuel snap hInv
      · obtain ⟨hGQPred, hGQLen, hNextShort⟩ := hOA
        cases fuel with
        | zero => exact hFin 0 snap hInv cAOut.defaultVal
        | succ fuel' =>
            obtain ⟨hSH, hSC⟩ := hStep fuel' snap hInv gq hGQPred hGQLen
            change AllGameQueriesShortWhere _ _ _ _ _ _ ((AE.liftComp G_out _ >>= _) >>= _)
            rw [bind_assoc]
            refine allGameQueriesShortWhere_bind
              (hLiftSupp.2 (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon hLawOut hw0 hSH hSC)) fun res hRes => ?_
            obtain ⟨hOutLen, hPairEnc, hInvNext⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hSH res (hLiftSupp.1 _ hRes)
            exact ih _ (hNextShort _ (shortAnsAt_of_pair_encode_append hOutLen hPairEnc)) fuel' res.2 hInvNext

/-- Shared CPS `foldSub` induction for `ambHandleLoop >>= finCont` (used by both
`foldSub_ambEval1_eq` and Stage 2 of `foldSub_ambEval2_eq_core`). -/
private theorem foldSub_ambHandleLoop_eq
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP) {r w Q_step S_sp : ℕ}
    (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : GameWireCodec G_in) (cAOut : WireCodec Bool)
    (finCont : Bool × RAMSnapshot r → OComp (Prim_amb + G_out) Bool)
    {σ_ext σ_sub β : Type} (mkSt : ℕ → RAMSnapshot r → σ_ext → σ_sub)
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β)
    (subSG : StepGFn(G_in, ansG_in, spec_out, ansOut, σ_sub, β))
    (subKH : Bool → σ_sub → OCompAns spec_out ansOut β) (Inv : ℕ → RAMSnapshot r → Prop)
    (hPure : ∀ fuel snap b st,
      foldSub AE.simAmb stepGame K_halt (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out) (finCont (b, snap))) st =
      subKH b (mkSt fuel snap st))
    (hZeroEq : ∀ gq snap st K, subSG gq (mkSt 0 snap st) K = subKH cAOut.defaultVal (mkSt 0 snap st))
    (hSuccEq : ∀ gq fuel' snap st K,
      subSG gq (mkSt (fuel' + 1) snap st) K =
      foldSub AE.PE.simPrim stepGame
        (fun (outBits, snap') st' =>
          if hSh : ShortAnsAt G_in ansG_in gq (game.decR gq outBits) then
            K ⟨game.decR gq outBits, hSh⟩ (mkSt fuel' snap' st')
          else K_halt false st')
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none handleP (tStep gq) snap (game.encQ gq))) st)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      RAMPhaseHaltsStepAt (Prim + G_out) w handleP (tStep gq) Q_step S_sp (ansBudgetSum bPrim ansG_out)
        (fun s => ∀ x ∈ s, x < S_sp)
        (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ outBits ∧
          Inv fuel' snap') snap (game.encQ gq))
    (oa : OComp (Prim_amb + G_in) Bool)
    (hOA : AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa)
    (fuel : ℕ) (snap : RAMSnapshot r) (hInv : Inv fuel snap) (st : σ_ext) :
    foldSub AE.simAmb stepGame K_halt
      (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
        (ambHandleLoop AE.liftComp w RAMMacros.none handleP tStep game cAOut oa fuel snap >>= finCont)) st =
    foldSub AE.simAmb subSG subKH (SimAns (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in) oa) (mkSt fuel snap st) := by
  induction oa generalizing fuel snap st with
  | pure b => exact hPure fuel snap b st
  | queryBind q mx ih =>
      rcases q with u | (pa | gq)
      · change foldSub _ _ _ (SimAns _ _ ((LOQ (Prim_amb + G_out) (.inl u) >>= _) >>= finCont)) st =
          foldSub _ _ _ (SimAns _ _ (LOQ (Prim_amb + G_in) (.inl u) >>= mx)) _
        rw [bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
        dsimp only [restrictAnsAt]; exact bind_congr fun r => ih r (hOA r) fuel snap hInv st
      · change foldSub _ _ _ (SimAns _ _ ((LOQ (Prim_amb + G_out) (.inr (.inl pa)) >>= _) >>= finCont)) st =
          foldSub _ _ _ (SimAns _ _ (LOQ (Prim_amb + G_in) (.inr (.inl pa)) >>= mx)) _
        rw [bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
        dsimp only [restrictAnsAt]
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        exact bind_congr fun ans => ih ans.1 (hOA ans.1 ans.2) fuel snap hInv st
      · obtain ⟨hGQPred, hGQLen, hNextShort⟩ := hOA
        change _ = foldSub _ _ _ (SimAns _ _ (LOQ (Prim_amb + G_in) (.inr (.inr gq)) >>= mx)) _
        conv_rhs =>
          rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
          simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change _ = subSG gq (mkSt fuel snap st) fun ans st' => foldSub AE.simAmb subSG subKH (SimAns _ _ (mx ans.1)) st'
        cases fuel with
        | zero => rw [hZeroEq]; exact hPure 0 snap cAOut.defaultVal st
        | succ fuel' =>
            obtain hSH := hStep fuel' snap hInv gq hGQPred hGQLen
            change foldSub AE.simAmb stepGame K_halt (SimAns _ _ ((AE.liftComp G_out _ >>= _) >>= finCont)) st = _
            rw [bind_assoc, simulateQ_bind, foldSub_bind, AE.foldSub_liftComp, hSuccEq]
            refine foldSub_congr_support _ _ _ _ _ _ fun ⟨outBits, snap'⟩ hSupp st' => ?_
            obtain ⟨hOutLen, hPairEnc, hInvNext⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hSH (outBits, snap') hSupp
            have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
            simp only [hSh, ↓reduceDIte]; exact ih _ (hNextShort _ hSh) fuel' snap' hInvNext st'

section Step1SpecUsers

variable {ιT : Type} {T : OracleSpec ιT}
  {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
  {nAns_out : ℕ} {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
  {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
  {j : Fin 8} {G_geom : BankGeom w slotWords}
  {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
  {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
  {ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool}
  {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
  {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}

theorem step1_allGameQueriesShortWhere
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen toIn
      inMode paMode qFuel Q_init Q_step Q_fin Inv) (x_out : outIn) :
    AllGameQueriesShortWhere Prim_amb G_out bAmb ansG_out n_out qPredOut
      (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  unfold ambEval1; obtain ⟨hIH, hIC, _⟩ := S.hInit x_out
  refine allGameQueriesShortWhere_bind
    (S.hLiftSupp.2 (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hIH hIC)) fun res hRes => ?_
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hIH res (S.hLiftSupp.1 _ hRes)
  exact allGameQueriesShortWhere_ambHandleLoop AE S.hLawOut S.hLiftSupp (w := w) (Q_step := Q_step.qTotal)
    (S_sp := bankSz w) hw0 R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
    (fun (b, snap₁) => AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap₁
      (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) Inv
    (fun fuel snap hInv b => by
      obtain ⟨hFH, hFC, _⟩ := S.hFin fuel snap hInv b
      exact allGameQueriesShortWhere_bind (S.hLiftSupp.2 (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hFH hFC)) fun _ _ => trivial)
    (fun fuel' snap hInv gq hP hL => let ⟨h1, h2, _⟩ := S.hStep fuel' snap hInv gq hP hL; ⟨h1, h2⟩)
    (sub.comp (ws.cAIn.decodeOut res.1)) (sub.hShort _) qFuel res.2 hInv₀

/-- Child `stepGame` CPS handler induced by `R.handleP` / `R.finishP` on `(fuel, snap) × σ_ext`. -/
private def step1SubStepGame (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (ansG_in : G_in.Domain → ℕ) (ansG_out : G_out.Domain → ℕ) (w : ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool) {σ_ext β : Type}
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β)
    (gq : G_in.Domain) (st : (ℕ × RAMSnapshot R.r) × σ_ext)
    (K_sub : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } → ((ℕ × RAMSnapshot R.r) × σ_ext) →
      OCompAns spec_out ansOut β) : OCompAns spec_out ansOut β :=
  match st.1.1 with
  | 0 => foldSub AE.PE.simPrim stepGame (fun (outBits, _) st' => K_halt (ws.cOut.decodeOut outBits) st')
      (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
        (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin st.1.2
          (ws.cAOut.encode ws.cAOut.defaultVal))) st.2
  | fuel' + 1 => foldSub AE.PE.simPrim stepGame
      (fun (outBits, snap') st' =>
        if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq outBits) then
          K_sub ⟨ws.game.decR gq outBits, hSh⟩ ((fuel', snap'), st')
        else K_halt false st')
      (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
        (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game gq) st.1.2 (ws.game.encQ gq))) st.2

/-- Exact CPS `foldSub` decomposition of `ambEval1` into `R.initP` followed by `sub.comp` under
`step1SubStepGame` and `R.finishP`. -/
private theorem foldSub_ambEval1_eq
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen toIn
      inMode paMode qFuel Q_init Q_step Q_fin Inv)
    {σ_ext β : Type} (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β) (x_out : outIn) (st₀ : σ_ext) :
    foldSub AE.simAmb stepGame K_halt
        (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
          (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel)) st₀ =
      foldSub AE.PE.simPrim stepGame
        (fun (aBits, snap₀) st₁ =>
          foldSub AE.simAmb (step1SubStepGame AE ansG_in ansG_out w R ws stepGame K_halt)
            (fun b st₂ =>
              foldSub AE.PE.simPrim stepGame (fun (outBits, _) st₃ => K_halt (ws.cOut.decodeOut outBits) st₃)
                (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
                  (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin st₂.1.2 (ws.cAOut.encode b))) st₂.2)
            (SimAns (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in) (sub.comp (ws.cAIn.decodeOut aBits)))
            ((qFuel, snap₀), st₁))
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (ws.cIn.encode (toIn x_out)))) st₀ := by
  unfold ambEval1; rw [simulateQ_bind, foldSub_bind, AE.foldSub_liftComp]
  obtain ⟨hIH, _⟩ := S.hInit x_out
  refine foldSub_congr_support _ _ _ _ _ _ fun ⟨aBits, snap₀⟩ hSupp st₁ => ?_
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hIH (aBits, snap₀) hSupp
  exact foldSub_ambHandleLoop_eq AE (w := w) (Q_step := Q_step.qTotal) (S_sp := bankSz w)
    R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
    (fun (b, snap₁) => AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap₁
      (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    (fun f sn st => ((f, sn), st)) stepGame K_halt
    (step1SubStepGame AE ansG_in ansG_out w R ws stepGame K_halt) _ Inv
    (fun _ snap b st => by rw [simulateQ_bind, foldSub_bind, AE.foldSub_liftComp]; exact foldSub_congr_support _ _ _ _ _ _ fun ⟨_, _⟩ _ _ => by simp [foldSub])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun f' sn hI gq hP hL => (S.hStep f' sn hI gq hP hL).1)
    (sub.comp (ws.cAIn.decodeOut aBits)) (sub.hShort _) qFuel snap₀ hInv₀ st₁

end Step1SpecUsers

end Step1LogicHelpers

/-! ### `step1MkCode` Layout, Offsets, Structural Certificates, & Finish Helper -/

@[expose] def step1PhaseDispPCs {r_A : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode) (basePC : ℕ) : List ℕ :=
  let entryOff := subCodeLen
  let initUnitOff := entryOff + 2 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let handleUnitOff := handleEntryOff + 41
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP
  let finUnitOff := handleUnitOff + uHandle + 11
  [ relocCallDispPC2 (basePC + initUnitOff) R.initP,
    relocCallDispPC2 (basePC + handleUnitOff) R.handleP,
    relocCallDispPC2 (basePC + finUnitOff) R.finishP ]

@[simp] theorem step1PhaseDispPCs_length {r_A : ℕ} (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode) (basePC : ℕ) :
    (step1PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC).length = 3 := rfl

@[expose] def step1RawBridgeOff (r_A : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode) : ℕ :=
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP
  subCodeLen + 2 + stageInCodeLen w inMode + uInit + passAInCodeLen paMode + 1 + 41 + uHandle + 11 + uFin + 18

@[expose] def step1CodeLen (r_A : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode) : ℕ :=
  step1RawBridgeOff r_A j R hr₀ subCodeLen w inMode paMode + 158

/-- Complete linked stage-`j` code block for a 1-stage `OracleRAMTransducer` around child `sub`. -/
@[expose] def step1MkCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel : ℕ)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) : CProg r_A :=
  let entryOff := subCodeLen
  let initUnitOff := entryOff + 2 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let handleUnitOff := handleEntryOff + 41
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP
  let childHaltOff := handleUnitOff + uHandle
  let fuelZeroOff := childHaltOff + 6
  let loadFinOff := fuelZeroOff + 1
  let finUnitOff := loadFinOff + 4
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP
  let initRouterOff := finUnitOff + uFin
  let handleRouterOff := initRouterOff + 6
  let finRouterOff := handleRouterOff + 6
  let rawBridgeOff := finRouterOff + 6
  let phaseDispPCs := step1PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC
  subMkCode basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC ++
  ([ .const (sFuel1 j) qFuel, .const (sBank j) (stageBank w j) ] ++
    stageInCode w slotWords j.val (stageBank w j) (basePC + entryOff + 2) inMode) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + initUnitOff) (basePC + initRouterOff) (basePC + passAOff) faultPC R.initP ++
  (passAInCode w slotWords j.val (basePC + passAOff) paMode ++ [.jump (basePC + subEntryOff)]) ++
  ([ .branch (.eq (sFuel1 j) regZero) (basePC + fuelZeroOff), .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
    loadGQWordsAtStageBankCode w j (basePC + handleEntryOff + 2)) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + handleUnitOff) (basePC + handleRouterOff) (basePC + subQRetOff) faultPC R.handleP ++
  (extractBoolBitCode (sBit j) (basePC + childHaltOff) ++
    [.jump (basePC + loadFinOff), .const (sBit j) 0] ++ loadBoolForStageCode w j) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + finUnitOff) (basePC + finRouterOff) hDonePC faultPC R.finishP ++
  (stagePhaseRouterCode j 0 (subNumCallers + 0) midPrimPC (basePC + rawBridgeOff) ++
    stagePhaseRouterCode j 1 (subNumCallers + 1) midPrimPC (basePC + rawBridgeOff) ++
    stagePhaseRouterCode j 2 (subNumCallers + 2) midPrimPC (basePC + rawBridgeOff)) ++
  stageRawQBridgeAndRetCode w slotWords j (basePC + rawBridgeOff) qUpPC phaseDispPCs faultPC

theorem step1MkCode_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel : ℕ)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    (step1MkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
      R hr₀ inMode paMode qFuel basePC qUpPC hDonePC midPrimPC faultPC).length =
      step1CodeLen r_A j R hr₀ subCodeLen w inMode paMode := by
  dsimp only [step1MkCode, step1CodeLen, step1RawBridgeOff]
  simp only [List.length_append, hSubLen, stageInCode_length, relocCallUnit2_stage_length,
    passAInCode_length, loadGQWordsAtStageBankCode_length, extractBoolBitCode_length,
    loadBoolForStageCode_length, stagePhaseRouterCode_length, stageRawQBridgeAndRetCode_length,
    step1PhaseDispPCs_length, List.length_cons, List.length_nil]; omega

theorem step1PhaseDispPCs_bounds {r_A : ℕ} (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode) (basePC : ℕ) :
    ∀ t ∈ step1PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC,
      basePC ≤ t ∧ t ≤ basePC + step1CodeLen r_A j R hr₀ subCodeLen w inMode paMode := by
  intro t ht; dsimp only [step1PhaseDispPCs, step1CodeLen, step1RawBridgeOff] at ht ⊢
  have b0 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + (subCodeLen + 2 + stageInCodeLen w inMode)) R.initP
  have b1 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀
    (basePC + (subCodeLen + 2 + stageInCodeLen w inMode + stageUnitLen2 r_A j hr₀ R.initP + passAInCodeLen paMode + 1 + 41)) R.handleP
  have b2 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀
    (basePC + (subCodeLen + 2 + stageInCodeLen w inMode + stageUnitLen2 r_A j hr₀ R.initP +
      passAInCodeLen paMode + 1 + 41 + stageUnitLen2 r_A j hr₀ R.handleP + 11)) R.finishP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

theorem step1MkCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (hSubAllow : ∀ (b q h m f : ℕ), tgtOK q → tgtOK h → tgtOK m → tgtOK f →
      (∀ t, b ≤ t → tgtOK t) → (∀ t, 21 ≤ t → tgtOK t) → ProgAllowed (CAllow r_A) tgtOK (subMkCode b q h m f))
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (inMode : StageInMode) (paMode : PassAInMode) (qFuel : ℕ)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hMid : tgtOK midPrimPC) (hFlt : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) (hGe21 : ∀ t, 21 ≤ t → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK
      (step1MkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ inMode paMode qFuel basePC qUpPC hDonePC midPrimPC faultPC) := by
  have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pBk : isProtectedCapReg (sBank (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  dsimp only [step1MkCode]; repeat' (with_reducible apply progAllowed_append)
  · exact hSubAllow _ _ _ _ _ (hGe _ (by omega)) (hGe _ (by omega)) hMid hFlt hGe hGe21
  · simp [ProgAllowed, InstrAllowed, pF1, pBk]
  · exact stageInCode_progAllowed _ _ _ _ _ inMode fun t ht1 _ => hGe t (by omega)
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.initP (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · exact passAInCode_progAllowed _ _ _ _ paMode fun t ht1 _ => hGe t (by omega)
  · simp [ProgAllowed, InstrAllowed, hGe (basePC + subEntryOff) (by omega)]
  · simp [ProgAllowed, InstrAllowed, pF1]; exact hGe _ (by omega)
  · exact loadGQWordsAtStageBankCode_progAllowed w j _ fun t ht1 _ => hGe t (by omega)
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.handleP (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · exact extractBoolBitCode_progAllowed (sBit j) _ (by simp [pBit]) (hGe _ (by omega))
  · simp [ProgAllowed, InstrAllowed, pBit]; exact hGe _ (by omega)
  · exact loadBoolForStageCode_progAllowed w j
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.finishP (hGe _ (by omega)) hHD hFlt (fun t ht => hGe t (by omega))
  · exact stagePhaseRouterCode_progAllowed j 0 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stagePhaseRouterCode_progAllowed j 1 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stagePhaseRouterCode_progAllowed j 2 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stageRawQBridgeAndRetCode_progAllowed w slotWords j _ qUpPC _ faultPC hQUp hFlt
      (fun t ht => hGe t (step1PhaseDispPCs_bounds j R hr₀ subCodeLen w inMode paMode basePC t ht).1)
      (fun t ht1 _ => hGe t (by omega))

private theorem cLt_immCapC (k : ℕ) (hk : k ≤ 6) : k < immCapC :=
  lt_of_le_of_lt hk (by unfold immCapC; decide)

private theorem relocCallUnit2_stage_bits_le (r_A : ℕ) {r₀ w slotWords : ℕ}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (G_geom : BankGeom w slotWords)
    {unitPC callPC exitPC faultPC : ℕ} (p₀ : RAMProgram r₀)
    (hEnd : unitPC + stageUnitLen2 r_A j hr₀ p₀ < immCapC)
    (hCall : callPC < immCapC) (hExit : exitPC < immCapC) (hFlt : faultPC < immCapC) :
    ((relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
      unitPC callPC exitPC faultPC p₀).map ramInstrBits).sum ≤
      ramProgramBits p₀ + 10000 * p₀.length + 1000 := by
  have hj8 := j.isLt
  exact relocCallUnit2_instrSum_le_len_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) unitPC callPC exitPC faultPC p₀ (regSmall_fR_chain _)
    (G_geom.bank_lt_immCap (by omega)) (by simpa using G_geom.bank_lt_immCap (k := 1) (by decide))
    (by rw [relocCallUnit2_stage_length]; exact hEnd) hCall hExit hFlt

private theorem stageBank_end_lt_immCap {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (j : Fin 8) :
    stageBank w j + bankSz w < immCapC := by
  have hj8 := j.isLt; have h12 := G_geom.bank_lt_immCap (k := 12) (by decide)
  have hLe : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := by bound_solve
  have hEq : (4 + j.val) * bankSz w + bankSz w = (4 + j.val + 1) * bankSz w := by nat_ring
  unfold stageBank; omega

theorem step1MkCode_instrBits {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (hSubEntry : subEntryOff ≤ subCodeLen) (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubCallers : subNumCallers + 3 < immCapC)
    (hSubBits : ∀ b q h m f, b + subCodeLen + 10 < immCapC →
      q < immCapC → h < immCapC → m < immCapC → f < immCapC → ((subMkCode b q h m f).map ramInstrBits).sum ≤ subBitsBound)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (inMode : StageInMode) (paMode : PassAInMode) (qFuel : ℕ)
    (hQFSmall : qFuel < immCapC) (hInSmall : StageInSmall w slotWords inMode)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + step1CodeLen r_A j R hr₀ subCodeLen w inMode paMode + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC) (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((step1MkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ inMode paMode qFuel basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
      subBitsBound + (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
        11500 * (R.initP.length + R.handleP.length + R.finishP.length) +
        500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000 := by
  have hj8 := j.isLt; have hBankEnd := stageBank_end_lt_immCap G_geom j
  have hBank : stageBank w j < immCapC := by omega
  have rsF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBk : RegSmall (sBank (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit (r_A := r_A) j) = true := regSmall_fR_chain _
  let entryOff := subCodeLen; let initUnitOff := entryOff + 2 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP; let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let handleUnitOff := handleEntryOff + 41
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP; let childHaltOff := handleUnitOff + uHandle
  let fuelZeroOff := childHaltOff + 6; let loadFinOff := fuelZeroOff + 1
  let finUnitOff := loadFinOff + 4
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP; let initRouterOff := finUnitOff + uFin
  let handleRouterOff := initRouterOff + 6; let finRouterOff := handleRouterOff + 6
  let rawBridgeOff := finRouterOff + 6
  dsimp only [step1CodeLen, step1RawBridgeOff] at hEnd
  have hSub := hSubBits basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC (by omega) (by omega) (by omega) hMid hFlt
  have hG1 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .const (sFuel1 (r_A := r_A) j) qFuel, .const (sBank j) (stageBank w j) ])
    (by simp [ProgSmallC, InstrSmallC, rsF1, rsBk, hQFSmall, hBank])
    (stageInCode_progSmallC (r_A := r_A) (depth := j.val) (bankBase := stageBank w j)
      (basePC := basePC + entryOff + 2) G_geom (by omega) inMode hBankEnd (by rw [stageInCode_length]; omega) (by cases inMode <;> exact hInSmall)))
  have hUInit := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.initP (unitPC := basePC + initUnitOff) (callPC := basePC + initRouterOff) (exitPC := basePC + passAOff) (faultPC := faultPC) (by omega) (by omega) (by omega) hFlt
  have hG2 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (passAInCode_progSmallC (r_A := r_A) G_geom (d_sub := j.val) (by omega) paMode (basePC := basePC + passAOff) (by omega))
    (p₂ := [.jump (basePC + subEntryOff)]) (by simp [ProgSmallC, InstrSmallC, show basePC + subEntryOff < immCapC by omega]))
  have hG3 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (sFuel1 (r_A := r_A) j) regZero) (basePC + fuelZeroOff), .bin .sub (sFuel1 j) (sFuel1 j) regOne ])
    (by simp [ProgSmallC, InstrSmallC, rsF1, regSmall_sys, show basePC + fuelZeroOff < immCapC by omega])
    (loadGQWordsAtStageBankCode_progSmallC j (basePC + handleEntryOff + 2) G_geom (by omega)))
  have hUHandle := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.handleP (unitPC := basePC + handleUnitOff) (callPC := basePC + handleRouterOff) (exitPC := basePC + subQRetOff) (faultPC := faultPC) (by omega) (by omega) (by omega) hFlt
  have hG4 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append (progSmallC_append
    (extractBoolBitCode_progSmallC (r_A := r_A) (sBit j) (basePC + childHaltOff) rsBit (by omega))
    (p₂ := [ .jump (basePC + loadFinOff), .const (sBit j) 0 ])
    (by simp [ProgSmallC, InstrSmallC, rsBit, cLt_immCapC 0 (by decide), show basePC + loadFinOff < immCapC by omega]))
    (loadBoolForStageCode_progSmallC j G_geom))
  have hUFin := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.finishP (unitPC := basePC + finUnitOff) (callPC := basePC + finRouterOff) (exitPC := hDonePC) (faultPC := faultPC) (by omega) (by omega) hHD hFlt
  have hG5 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A) (progSmallC_append (progSmallC_append
    (stagePhaseRouterCode_progSmallC j 0 (subNumCallers + 0) midPrimPC (basePC + rawBridgeOff) (cLt_immCapC 0 (by decide)) (by omega) hMid (by omega))
    (stagePhaseRouterCode_progSmallC j 1 (subNumCallers + 1) midPrimPC (basePC + rawBridgeOff) (cLt_immCapC 1 (by decide)) (by omega) hMid (by omega)))
    (stagePhaseRouterCode_progSmallC j 2 (subNumCallers + 2) midPrimPC (basePC + rawBridgeOff) (cLt_immCapC 2 (by decide)) (by omega) hMid (by omega)))
  have hG6 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (stageRawQBridgeAndRetCode_progSmallC j (basePC + rawBridgeOff) qUpPC
      (step1PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC) faultPC G_geom
      (by simp only [step1PhaseDispPCs_length]; omega) hQUp hFlt (by rw [step1PhaseDispPCs_length]; exact cLt_immCapC 3 (by decide))
      fun t ht => by
        have hb := (step1PhaseDispPCs_bounds j R hr₀ subCodeLen w inMode paMode basePC t ht).2
        dsimp [step1CodeLen, step1RawBridgeOff] at hb; omega)
  simp only [List.length_append, stageInCode_length, passAInCode_length, loadGQWordsAtStageBankCode_length,
    extractBoolBitCode_length, loadBoolForStageCode_length, stagePhaseRouterCode_length,
    stageRawQBridgeAndRetCode_length, step1PhaseDispPCs_length, List.length_cons, List.length_nil] at hG1 hG2 hG3 hG4 hG5 hG6
  dsimp only [entryOff, initUnitOff, uInit, passAOff, handleEntryOff, handleUnitOff, uHandle,
    childHaltOff, fuelZeroOff, loadFinOff, finUnitOff, uFin, initRouterOff, handleRouterOff,
    finRouterOff, rawBridgeOff] at hSub hG1 hUInit hG2 hG3 hUHandle hG4 hUFin hG5 hG6
  unfold step1MkCode; dsimp only
  simp only [List.map_append, List.sum_append] at hG1 hG2 hG3 hG4 hG5 hG6 ⊢; omega

section Step1AdvSubDef

variable {ιP ιA ιG ιW ιOut ιT : Type}
  {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
  {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
  [BitCodec G_in.Domain] [BitPair G_in] [BitCodec G_out.Domain] [BitPair G_out]
  [BitCodec spec_out.Domain] [BitPair spec_out]
  {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
  {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
  {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}

private theorem step1AdvSub_exec (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen toIn
      inMode paMode qFuel Q_init Q_step Q_fin Inv)
    {σ_ext β : Type} {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : CProg r_A} (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((sub.mkRetTargets basePC ++ step1PhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w inMode paMode basePC) ++ extraRets) faultPC p)
    (hCallerFit : Fits w (sub.numCallers + 3 + extraRets.length))
    (hProg : ProgAt p basePC (step1MkCode w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode R hr₀ inMode paMode qFuel basePC qUpPC hDonePC (AE.PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop)
    (hParentPres : StageParentPres w slotWords AE.PE.primCls j parentInv)
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β)
    (hStepGame : AdvSubStepGameOK ansG_out ansOut clsP w slotWords maxTime
      (basePC + (step1RawBridgeOff r_A j R hr₀ sub.codeLen w inMode paMode + 58)) qUpPC
      n_out qPredOut p j Rel_final parentReserve parentInv stepGame)
    (hExit : AdvSubExitOK ansOut clsP w maxTime hDonePC p j Rel_final parentReserve parentInv K_halt)
    (x_out : outIn) (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : CCfg r_A)
    (hGIn : GlobalStateInv w c_in) (hInitBelow : InitBelow w initP0 (j.val + 1) c_in)
    (hPIn : parentInv st₀ c_in) (hCap0In : c_in.data.regs (capReg 0) = cap0)
    (hCap1In : c_in.data.regs (capReg 1) = cap1) (hpcIn : c_in.pc = basePC + sub.codeLen)
    (hXIn : unpackWords w c_in.data.mem (upGQSlot w slotWords (j.val + 1)) outInLen = BitCodec.encode x_out)
    (hTimeIn : c_in.time + (2 + stageInStepBound w inMode +
        stagePhaseCost w sub.numCallers n_out nAns_out R.tInit Q_init + passAInStepBound paMode + 1 + sub.timeBudget +
        qFuel * (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tStep Q_step + 25) +
        (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin + 20) + 20) + parentReserve st₀ ≤ maxTime) :
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_in)
      (foldSub AE.simAmb stepGame K_halt (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
        (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel)) st₀) := by
  let cInit := stagePhaseCost w sub.numCallers n_out nAns_out R.tInit Q_init
  let cStep := stagePhaseCost w sub.numCallers n_out nAns_out R.tStep Q_step
  let cFin  := stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin
  let perSubQ := n_in + 21 * w + cStep + 25
  change c_in.time + (2 + stageInStepBound w inMode + cInit + passAInStepBound paMode + 1 +
    sub.timeBudget + qFuel * perSubQ + (cFin + 20) + 20) + parentReserve st₀ ≤ maxTime at hTimeIn
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
  let entryOff := sub.codeLen; let initUnitOff := entryOff + 2 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP; let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let handleUnitOff := handleEntryOff + 41
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP; let childHaltOff := handleUnitOff + uHandle
  let fuelZeroOff := childHaltOff + 6; let loadFinOff := fuelZeroOff + 1
  let finUnitOff := loadFinOff + 4
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP; let initRouterOff := finUnitOff + uFin
  let handleRouterOff := initRouterOff + 6; let finRouterOff := handleRouterOff + 6
  let rawBridgeOff := finRouterOff + 6
  let phaseDispPCs := step1PhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w inMode paMode basePC
  dsimp only [step1MkCode] at hProg
  obtain ⟨h08, pRawBr0⟩ := ProgAt.split_append hProg
  obtain ⟨h07, pRts⟩ := ProgAt.split_append h08
  obtain ⟨h06, pFinU0⟩ := ProgAt.split_append h07
  obtain ⟨h05, pChildH0⟩ := ProgAt.split_append h06
  obtain ⟨h04, pHandleU0⟩ := ProgAt.split_append h05
  obtain ⟨h03, pHandleE0⟩ := ProgAt.split_append h04
  obtain ⟨h02, pPassA0⟩ := ProgAt.split_append h03
  obtain ⟨h01, pInitU0⟩ := ProgAt.split_append h02
  obtain ⟨pSub, pEntry⟩ := ProgAt.split_append h01
  obtain ⟨pR01, pR20⟩ := ProgAt.split_append pRts; obtain ⟨pR00, pR10⟩ := ProgAt.split_append pR01
  simp only [List.length_append, sub.hCodeLen, stageInCode_length, relocCallUnit2_stage_length,
    passAInCode_length, loadGQWordsAtStageBankCode_length, extractBoolBitCode_length,
    loadBoolForStageCode_length, stagePhaseRouterCode_length, List.length_cons, List.length_nil]
    at pEntry pInitU0 pPassA0 pHandleE0 pHandleU0 pChildH0 pFinU0 pR00 pR10 pR20 pRawBr0
  have pInitU := progAt_of_eq pInitU0 (basePC + initUnitOff) (by omega)
  have pPassA := progAt_of_eq pPassA0 (basePC + passAOff) (by omega)
  have pHandleE := progAt_of_eq pHandleE0 (basePC + handleEntryOff) (by omega)
  have pHandleU := progAt_of_eq pHandleU0 (basePC + handleUnitOff) (by omega)
  have pChildH := progAt_of_eq pChildH0 (basePC + childHaltOff) (by omega)
  have pFinU := progAt_of_eq pFinU0 (basePC + finUnitOff) (by omega)
  have pR0 := progAt_of_eq pR00 (basePC + initRouterOff) (by omega)
  have pR1 := progAt_of_eq pR10 (basePC + handleRouterOff) (by omega)
  have pR2 := progAt_of_eq pR20 (basePC + finRouterOff) (by omega)
  have pRawBr := progAt_of_eq pRawBr0 (basePC + rawBridgeOff) (by omega)
  let E : StageRunEnv AE.PE r_A w slotWords maxTime sub.numCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame :=
    { abortPC, dPC, faultPC, rawBridgePC := basePC + rawBridgeOff, qUpPC, phaseDispPCs,
      subRets := sub.mkRetTargets basePC, extraRets,
      hLawPrim := S.hLawPrim, hLawOut := S.hLawOut, hPE_QB := AE.hPE_QB, G_geom, hMode,
      hSubRetsLen := sub.hRetLen basePC, hPhLe6 := by rw [step1PhaseDispPCs_length]; decide,
      H, hCallerFit := by rw [step1PhaseDispPCs_length]; exact hCallerFit,
      hSlotOut := S.hSlotOut, hAnsOutLe := S.hAnsOutLe, hFitTotOut := S.hFitTotOut,
      hBufOut := S.hBufOut, pRawBr, hParentPres,
      hStepGame := stageStepGame_of_advSub (rawBridgePC := basePC + rawBridgeOff) (by
        dsimp [rawBridgeOff, finRouterOff, handleRouterOff, initRouterOff, finUnitOff, loadFinOff,
          fuelZeroOff, childHaltOff, handleUnitOff, handleEntryOff, passAOff, initUnitOff,
          entryOff, step1RawBridgeOff]; omega) hStepGame }
  have hExitAdapted : StageExitOK ansOut clsP w maxTime hDonePC p j Rel_final parentReserve parentInv K_halt :=
    fun b st' c0' c1' c_d h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      hExit b st' c0' c1' 0 c_d h1 h2 h3 h4 h5 h6 h7 h8 h9 (Nat.zero_le _)
  rw [foldSub_ambEval1_eq S stepGame K_halt x_out st₀]
  obtain ⟨pSetQF, pStgIn⟩ := ProgAt.split_append pEntry
  let bIn : CProg r_A := [ .const (sFuel1 j) qFuel, .const (sBank j) (stageBank w j) ]
  have hsIn := ramExec_straight_noMem (spec := spec_out) (maxTime := maxTime) (is := bIn) pSetQF hpcIn rfl
    ⟨S.hQFuelFit, stageBank_fits G_geom j, trivial⟩ (by dsimp [bIn]; omega)
  let c_in2 : CCfg r_A := ⟨basePC + entryOff + 2, ⟨(straightData bIn c_in.data).regs, c_in.data.mem⟩, c_in.time + 2, c_in.queries, c_in.touched⟩
  have hFrIn2 := straightData_regs_of_not_mem bIn c_in.data
  dsimp only [bIn, straightWrittenRegs] at hFrIn2
  rw [hsIn]
  refine stage_run_init_to_sub (c_in0 := c_in2) hr₀ E S.hInitP0Pres R.initP ws.cAIn.decodeOut
    (ws.cIn.encode (toIn x_out)) (Inv qFuel) (fun c => c.data.regs (sFuel1 j) = qFuel)
    (fun h hF1 _ _ _ => hF1.trans h) (by rw [step1PhaseDispPCs_length]; omega) rfl (by dsimp [c_in2]; omega)
    S.hInFits S.hPassAFits S.hSitesInit S.hTInitBank S.hwTInit (by simpa using pStgIn) pInitU pR0
    pPassA (subReserve := sub.timeBudget + qFuel * perSubQ + (cFin + 20)) hInitBelow
    (globalStateInv_of_mem_eq hGIn hFrIn2 (by stage_not_mem) (by stage_not_mem) (by stage_not_mem)
      (fun _ => by stage_not_mem) rfl (Finset.Subset.refl _))
    (hParentPres hPIn (fun rg hS => hFrIn2 rg (by savedA_not_mem hS)) (fun _ _ => rfl))
    (by dsimp only [c_in2, bIn, sBank]; chain_upd)
    (fun rg hB => hFrIn2 rg (by savedB_not_mem hB)) rfl
    ((hFrIn2 _ (by stage_not_mem)).trans hCap0In) ((hFrIn2 _ (by stage_not_mem)).trans hCap1In)
    (by dsimp only [c_in2, bIn, sBank]; chain_upd) rfl
    (fun idx => (hFrIn2 _ (by stage_not_mem)).trans (hInitBelow.2.2 (embStage j hr₀ idx)
      (by dsimp [embStage]; omega) (by have := idx.isLt; dsimp [embStage]; omega)))
    (S.hInSpec x_out c_in hInitBelow hXIn) (by cases paMode <;> exact S.hInit x_out)
    (by dsimp [c_in2]; omega) _ fun aBits snap₀ st₁ c0_0 c1_0 c_sub hFits₀ hInv₀ hGSub
      hInitSub hPSub hQFSub hC0Sub hC1Sub hBkSub hpcSub hAUnpSub hRegsSub hMemSub hTimeSub => ?_
  let parentReserve_sub : ((ℕ × RAMSnapshot R.r) × σ_ext) → ℕ :=
    fun ((fuel, _), st_e) => fuel * perSubQ + (cFin + 20) + parentReserve st_e
  let parentInv_sub : ((ℕ × RAMSnapshot R.r) × σ_ext) → CCfg r_A → Prop :=
    fun ((fuel, snap), st_e) c =>
      parentInv st_e c ∧ fuel ≤ qFuel ∧ RAMDataFits w snap.data ∧ Inv fuel snap ∧
      c.data.regs (sFuel1 j) = fuel ∧ c.data.regs (sBank j) = stageBank w j ∧
      (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx) ∧
      (∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
  obtain ⟨pCH01, pLF⟩ := ProgAt.split_append pChildH
  obtain ⟨pCHExtr, pCHMid⟩ := ProgAt.split_append pCH01
  have pLoadFin : ProgAt p (basePC + loadFinOff) (loadBoolForStageCode w j) := by
    rw [show basePC + loadFinOff = basePC + childHaltOff +
      (extractBoolBitCode (r_R := rChain) (r_A := r_A) (sBit j) (basePC + childHaltOff) ++
        [RAMInstr.jump (basePC + loadFinOff), .const (sBit j) 0]).length by
      simp [extractBoolBitCode_length, loadFinOff, fuelZeroOff]; omega]; exact pLF
  refine sub.exec hMode (by simpa [List.append_assoc] using H)
    (by rw [List.length_append, step1PhaseDispPCs_length]; unfold Fits at hCallerFit ⊢; omega)
    pSub Rel_final parentReserve_sub parentInv_sub
    (fun ⟨hP1, hFLe1, hFit1, hI1, hQF1, hBk1, hRg1, hBm1⟩ hR hM =>
      ⟨hParentPres hP1 (fun rg hS => hR rg (isSavedAbove_mono (Nat.le_succ _) hS))
          (fun addr hMA => hM addr (isSavedMemAbove_mono (Nat.le_succ _) hMA)),
        hFLe1, hFit1, hI1, (hR _ (isSavedAbove_stage_fR _ j 0 (by decide))).trans hQF1,
        (hR _ (isSavedAbove_stage_fR _ j 8 (by decide))).trans hBk1,
        fun idx => (hR _ (isSavedAbove_embStage_self _ j hr₀ idx)).trans (hRg1 idx),
        fun u hu => (hM _ (isSavedMemAbove_stageBank_self j hu)).trans (hBm1 u hu)⟩)
    (step1SubStepGame AE ansG_in ansG_out w R ws stepGame K_halt)
    (fun b st₂ => foldSub AE.PE.simPrim stepGame (fun (outBits, _) st₃ => K_halt (ws.cOut.decodeOut outBits) st₃)
      (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
        (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin st₂.1.2 (ws.cAOut.encode b))) st₂.2)
    (?_) (?_) (ws.cAIn.decodeOut aBits) ((qFuel, snap₀), st₁) c0_0 c1_0 c_sub
    hGSub hInitSub ⟨hPSub, le_rfl, hFits₀, hInv₀, hQFSub, hBkSub, hRegsSub, hMemSub⟩
    hC0Sub hC1Sub hpcSub (by rw [S.hSubAInLen]; exact hAUnpSub) (by dsimp [parentReserve_sub]; omega)
  · intro gq ⟨⟨fuel, snap⟩, st_e⟩ c0 c1 bRem _ c_up K_sub
      hGQPred hGQLen hGUp ⟨hPUp, hFLeUp, hFitsSnap, hInvSnap, hQFUp, hBankUp, hRegsUp, hMemUp⟩
      hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp _ hSubCont
    obtain ⟨pHEBr, pHELoad⟩ := ProgAt.split_append pHandleE
    dsimp only [step1SubStepGame]; dsimp only [parentReserve_sub] at hTimeUp
    cases fuel with
    | zero =>
        let c_fz := RAMCfg.mk (basePC + fuelZeroOff) c_up.data (c_up.time + 1) c_up.queries c_up.touched
        have hsBrZ : ramExec (spec := spec_out) w p maxTime c_up = ramExec (spec := spec_out) w p maxTime c_fz := by
          simpa [c_fz, hpcUp] using exec_branch_eq_true (spec := spec_out) c_up
            (by rw [hpcUp]; exact pHEBr 0 (by simp)) (by rw [hQFUp, hGUp.hZero]) (by omega)
        let c_lf := RAMCfg.mk (basePC + loadFinOff) (c_fz.data.set (sBit j) 0) (c_fz.time + 1) c_fz.queries c_fz.touched
        have hsSetZ : ramExec (spec := spec_out) w p maxTime c_fz = ramExec (spec := spec_out) w p maxTime c_lf :=
          exec_const c_fz (by
            dsimp only [c_fz]; have h0 := pCHMid 1 (by simp); rw [extractBoolBitCode_length] at h0
            rw [show basePC + fuelZeroOff = basePC + childHaltOff + 5 + 1 by omega]; exact h0)
            (Nat.two_pow_pos w) (by dsimp [c_fz]; omega)
        obtain ⟨hGLf, hPLf, hC0Lf, hC1Lf, hBkLf, hBitLf, hRegsLf, hMemLf⟩ :=
          stage_after_setBit0 (parentInv := parentInv) hParentPres (pc' := basePC + loadFinOff) (t' := c_fz.time + 1)
            hGUp hPUp hC0Up hC1Up hBankUp hRegsUp hMemUp
        have hFCert := S.hFin 0 snap hInvSnap false; rw [S.hAOutEnc false] at hFCert
        rw [hsBrZ, hsSetZ, S.hAOutDef, S.hAOutEnc false]
        exact stage_fin_from_loadFin hr₀ E R.finishP (phIdx := 2) (by rw [step1PhaseDispPCs_length]; omega)
          rfl (by omega) S.hSitesFin S.hTFinBank S.hwTFin pLoadFin pFinU pR2 hExitAdapted
          ws.cOut.decodeOut S.hOutDec snap false st_e c0 c1 c_lf hFitsSnap hFCert
          hGLf hPLf hC0Lf hC1Lf hBkLf rfl hBitLf hRegsLf hMemLf (by dsimp [c_lf, c_fz]; omega)
    | succ fuel' =>
        have hPerQ : (fuel' + 1) * perSubQ = fuel' * perSubQ + perSubQ := by nat_ring
        rw [hPerQ] at hTimeUp
        have hsBrDec := stage_fuelSucc_dec_exec (spec := spec_out) (w := w) (maxTime := maxTime) (sFuel1 j)
          hpcUp hQFUp hGUp.hZero hGUp.hOne (by have := S.hQFuelFit; unfold Fits at this ⊢; omega)
          (pHEBr 0 (by simp)) (by simpa using pHEBr 1 (by simp)) (by omega)
        have hSCert := S.hStep fuel' snap hInvSnap gq hGQPred hGQLen
        rw [S.hGameEnc gq] at hSCert ⊢
        have hTStepLe := stepFuel_le_tStep w R.tStep R.tStepK ws.game gq
        have hCostLe : stagePhaseCost w sub.numCallers n_out nAns_out (stepFuel w R.tStep R.tStepK ws.game gq) Q_step ≤ cStep := by
          dsimp [cStep, stagePhaseCost]; omega
        rw [hsBrDec]
        exact stage_dec_loadGQ_execPhase hr₀ E (sFuel1 j) (Or.inl rfl) R.handleP (BitCodec.encode gq) snap
          (fun c => c.data.regs (sFuel1 j) = fuel') (fun h hF1 _ _ _ => hF1.trans h)
          (phIdx := 1) (by rw [step1PhaseDispPCs_length]; omega) rfl (by omega)
          S.hSitesHandle (le_trans hTStepLe S.hTStepBank) (lt_of_le_of_lt (by bound_solve) S.hwTStep)
          (by have := S.hFitIn; unfold Fits at this ⊢; omega) (le_trans (wordsFor_mono w hGQLen) S.hSlotIn)
          (by simpa using pHELoad) pHandleU pR1 hFitsSnap hSCert hGUp hPUp hC0Up hC1Up hBankUp
          hOPUp hOLUp hUnpUp hRegsUp hMemUp (by simp [RAMData.set])
          (postReserve := bRem + fuel' * perSubQ + (cFin + 20)) (by omega) _ fun outBits snap' st' c0' c1' c_ex
            hFits' ⟨hOutLen, hPairEnc, hInv'⟩ hGEx hPEx hSBEx hSMBEx hQFEx hC0Ex hC1Ex hBankEx hpcEx
            ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx hQUpLe => by
          have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
          simp only [hSh, ↓reduceDIte]
          exact hSubCont ⟨ws.game.decR gq outBits, hSh⟩ outBits ((fuel', snap'), st')
            c0' c1' (c_ex.queries - c_up.queries) c_ex hPairEnc hOutLen hGEx
            ⟨hPEx, by omega, hFits', hInv', hQFEx, hBankEx, hRegsEx, hMemEx⟩
            hC0Ex hC1Ex hpcEx hALEx hUnpEx (by unfold stageBank at hAPLoEx; exact hAPLoEx)
            (Or.inl (le_trans hAPHiEx hBankEnd12)) hSBEx hSMBEx (by dsimp [parentReserve_sub]; omega) (by omega)
  · intro b ⟨⟨fuel, snap₁⟩, st_e⟩ c0 c1 _ c_done
      hGDone ⟨hPDone, _, hFits₁, hInv₁, _, hBank₁, hRegs₁, hMem₁⟩ hC0Done hC1Done hpcDone _ hIcoDone hDecDone hTimeDone _
    dsimp only [parentReserve_sub] at hTimeDone
    obtain ⟨c_eb, hsEB, hpcEB, hBitEB, hFrEB, hmemEB, _, hTcZ, hTcSub, htEB⟩ :=
      extractBoolBitCode_exec (spec := spec_out) (maxTime := maxTime) (regBit := sBit j) hw1
        (by stage_ne) (by stage_ne) (by stage_ne) (by stage_ne) pCHExtr c_done hpcDone hGDone.hZero hGDone.hOne (by omega)
    rw [hDecDone] at hBitEB
    let c_lf := RAMCfg.mk (basePC + loadFinOff) c_eb.data (c_eb.time + 1) c_eb.queries c_eb.touched
    have hsJmpLF : ramExec (spec := spec_out) w p maxTime c_eb = ramExec (spec := spec_out) w p maxTime c_lf := by
      simpa [c_lf, hpcEB] using exec_jump (spec := spec_out) c_eb
        (by rw [hpcEB]; have h0 := pCHMid 0 (by simp); rw [extractBoolBitCode_length] at h0; simpa using h0) (by omega)
    have hGEB := globalStateInv_after_extractBoolBit (slotWords := slotWords) hw0 j hGDone hFrEB hmemEB hTcZ hTcSub
      (fun x hx => Or.inl (hIcoDone x hx))
    have hFCert := S.hFin fuel snap₁ hInv₁ b; rw [S.hAOutEnc b] at hFCert
    rw [hsEB, hsJmpLF, S.hAOutEnc b]
    exact stage_fin_from_loadFin hr₀ E R.finishP (phIdx := 2) (by rw [step1PhaseDispPCs_length]; omega)
      rfl (by omega) S.hSitesFin S.hTFinBank S.hwTFin pLoadFin pFinU pR2 hExitAdapted
      ws.cOut.decodeOut S.hOutDec snap₁ b st_e c0 c1 c_lf hFits₁ hFCert
      ⟨hGEB.hZero, hGEB.hOne, hGEB.hW, hGEB.hMemFits, hGEB.hTouched, hGEB.hCapsFit⟩
      (hParentPres hPDone (fun rg hS => hFrEB rg (isSavedAbove_ne_low_fR hS _ (by dsimp [sBit]; omega)))
        (fun addr _ => congrFun hmemEB addr))
      ((hFrEB _ (by stage_ne)).trans hC0Done) ((hFrEB _ (by stage_ne)).trans hC1Done)
      ((hFrEB _ (by stage_ne)).trans hBank₁) rfl hBitEB
      (fun idx => (hFrEB _ (by stage_ne)).trans (hRegs₁ idx))
      (fun u hu => by dsimp [c_lf]; rw [hmemEB]; exact hMem₁ u hu) (by dsimp [c_lf]; omega)

/-- **Inductive 1-Stage Coroutine Wrapper (`step1AdvSub`):**
wraps any 1-stage `R : OracleRAMTransducer` (`R.r ≤ 256`) around child `sub` at stage `j : Fin 8`,
returning a `depth = j.val + 1` `AdvSub` computing
`fun x_out => ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel`
with `numCallers = sub.numCallers + 3`. -/
@[expose] def step1AdvSub (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen toIn
      inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  { aInLen := outInLen
    comp := fun x_out => ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel
    hShort := step1_allGameQueriesShortWhere S
    numCallers := sub.numCallers + 3
    mkRetTargets := fun basePC => sub.mkRetTargets basePC ++ step1PhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w inMode paMode basePC
    hRetLen := fun basePC => by rw [List.length_append, sub.hRetLen, step1PhaseDispPCs_length]
    codeLen := step1CodeLen r_A j R hr₀ sub.codeLen w inMode paMode
    entryOff := sub.codeLen
    qRetOff := step1RawBridgeOff r_A j R hr₀ sub.codeLen w inMode paMode + 58
    hEntryOff := by dsimp [step1CodeLen, step1RawBridgeOff]; omega
    hQRetOff := by dsimp [step1CodeLen, step1RawBridgeOff]; omega
    mkCode := step1MkCode w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode R hr₀ inMode paMode qFuel
    hCodeLen := step1MkCode_length w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode sub.hCodeLen R hr₀ inMode paMode qFuel
    hRetBounds := fun basePC t ht => by
      rcases List.mem_append.1 ht with hSub | hPh
      · obtain ⟨h1, h2⟩ := sub.hRetBounds basePC t hSub
        dsimp [step1CodeLen, step1RawBridgeOff]; exact ⟨h1, by omega⟩
      · exact step1PhaseDispPCs_bounds j R hr₀ sub.codeLen w inMode paMode basePC t hPh
    hProgAllowed := fun {tgtOK} basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe hGe21 =>
      step1MkCode_progAllowed w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.mkCode sub.hProgAllowed R hr₀ inMode paMode qFuel basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe hGe21
    instrBitsBound := sub.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      11500 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000
    hInstrBits := fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      step1MkCode_instrBits j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits
        R hr₀ inMode paMode qFuel S.hQFuelSmall S.hInSmall basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt
    timeBudget := 2 + stageInStepBound w inMode + stagePhaseCost w sub.numCallers n_out nAns_out R.tInit Q_init +
      passAInStepBound paMode + 1 + sub.timeBudget +
      qFuel * (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tStep Q_step + 25) +
      (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin + 20) + 20
    queryBudget := 0
    exec := by
      intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
        hMode H hCF hProg Rel pR pI hPP stepG KH hSG hEx
      exact step1AdvSub_exec j G_geom sub R hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin S
        hMode H hCF hProg Rel pR pI hPP stepG KH hSG hEx }

end Step1AdvSubDef

end Step1Wrapper

/-! ## §4. Inductive 2-Stage Wrapper (`step2AdvSub`) -/

section Step2Wrapper

/-- `2`-instruction empty-bitstring (`[]`) loader at `stageBank w j`: sets `regBank := stageBank w j`
and writes `0 = [].length` at word `0` of `stageBank w j` (`ramLoad w snap []`). -/
@[expose] def loadEmptyAtStageBankCode {r_A : ℕ} (w : ℕ) (j : Fin 8) : CProg r_A :=
  [ .const regBank (stageBank w j), .store regBank regZero ]

@[simp] theorem loadEmptyAtStageBankCode_length {r_A : ℕ} (w : ℕ) (j : Fin 8) :
    (loadEmptyAtStageBankCode (r_A := r_A) w j).length = 2 := rfl

theorem loadEmptyAtStageBankCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w : ℕ) (j : Fin 8) :
    ProgAllowed (CAllow r_A) tgtOK (loadEmptyAtStageBankCode w j) := by
  simp [loadEmptyAtStageBankCode, ProgAllowed, InstrAllowed, regBank, not_isProtectedCapReg_sys]

theorem loadEmptyAtStageBankCode_progSmallC {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords) :
    ProgSmallC (loadEmptyAtStageBankCode (r_A := r_A) w j) := by
  have hBank : stageBank w j < immCapC := G_geom.bank_lt_immCap (by have := j.isLt; omega)
  simp [loadEmptyAtStageBankCode, ProgSmallC, InstrSmallC, regSmall_sys, hBank]

theorem loadEmptyAtStageBankCode_exec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r₀ r_A w slotWords maxTime basePC : ℕ} (j : Fin 8) {p : CProg r_A} (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (loadEmptyAtStageBankCode w j)) (snap : RAMSnapshot r₀) (c : CCfg r_A)
    (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hMemSnap : ∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
    (hTime : c.time + 2 ≤ maxTime) :
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 2 ∧
      (∀ u < bankSz w, c'.data.mem (stageBank w j + u) =
        (writeWords snap.data.mem 0 (([] : List Bool).length :: packBits w [])) u) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + 2 ∧
      ∀ rg : CReg r_A, rg ≠ regBank → c'.data.regs rg = c.data.regs rg := by
  let bankBase := stageBank w j
  have hBankEnd : bankBase + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hB4 := G_geom.bank_ge_four
  let b0 : CProg r_A := [ .const regBank bankBase, .store regBank regZero ]
  have hs := ramExec_straight (spec := spec) (maxTime := maxTime) (is := b0) hProg hpc
    ⟨stageBank_fits G_geom j, trivial⟩ (by dsimp [b0]; omega)
  let c₂ : CCfg r_A := ⟨basePC + 2, straightData b0 c.data, c.time + 2, c.queries, straightTouched b0 c.data c.touched⟩
  have hFr2 : ∀ rg : CReg r_A, rg ∉ ([regBank] : List _) → c₂.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem b0 c.data rg hrg
  have hMem2 : c₂.data.mem = Function.update c.data.mem bankBase 0 := by
    dsimp only [c₂, b0, straightData, RAMData.set]
    rw [regUpdate_self, Function.update_of_ne (by chain_ne), hGInv.hZero]
  have hTc2 : c₂.touched = insert bankBase c.touched := by
    dsimp only [c₂, b0, straightTouched, RAMData.set]; rw [regUpdate_self]
  have hG₂ : GlobalStateInv w c₂ :=
    globalStateInv_of_frame hGInv hFr2 (by chain_not_mem) (by chain_not_mem) (by chain_not_mem)
      (fun _ => by chain_not_mem)
      (fun a => by
        rw [hMem2]; by_cases ha : a = bankBase
        · subst ha; rw [Function.update_self]; exact Nat.two_pow_pos w
        · rw [Function.update_of_ne ha]; exact hGInv.hMemFits a)
      (fun a ha => by
        rw [hTc2] at ha; rcases Finset.mem_insert.1 ha with rfl | ha0
        · omega
        · exact hGInv.hTouched a ha0)
  refine ⟨c₂, by simpa [c₂, b0] using hs, hG₂, rfl, fun u hu => ?_, fun addr hOut => ?_,
    rfl, by dsimp [c₂]; omega, fun rg hne => hFr2 rg (by simp [hne])⟩
  · rw [hMem2, packBits_nil]; dsimp only [List.length_nil]
    by_cases hu0 : u = 0
    · subst hu0; rw [Nat.add_zero, Function.update_self]
      exact (writeWords_in snap.data.mem 0 [0] 0 (by simp)).symm
    · rw [Function.update_of_ne (by dsimp [bankBase]; omega), writeWords_out snap.data.mem 0 [0] u (by simp; omega)]
      exact hMemSnap u hu
  · rw [hMem2, Function.update_of_ne (by dsimp [bankBase]; omega)]

private theorem and_one_eq_ite_testBit_zero (v : ℕ) : v &&& 1 = if v.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- `34`-instruction post-`R.handlePreP` exit dispatcher at `basePC`:
- If `outBits = []` (`regALen == 0`): jumps directly to `qRetPC`.
- If `outBits = true :: chBits` (bit `0` of `mem[regAPtr]` is `1`): jumps to `resEntryPC`.
- If `outBits = false :: respBits` (bit `0` is `0`): strips bit `0` via `wordShiftRight1PackCode`
  into `sRawQSlot w slotWords j`, sets `(regAPtr, regALen) := (sRawQSlot w slotWords j, respBits.length)`,
  and jumps to `qRetPC`. -/
@[expose] def preExitCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (basePC qRetPC resEntryPC : ℕ) : CProg r_A :=
  [ .branch (.eq regALen regZero) qRetPC, .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regOne) resEntryPC, .copy regOutPtr regAPtr, .copy regOutLen regALen,
    .const regStage (sRawQSlot w slotWords j) ] ++
  wordShiftRight1PackCode (basePC + 7) ++ [ .copy regAPtr regStage, .copy regALen regSrcB, .jump qRetPC ]

@[simp] theorem preExitCode_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (basePC qRetPC resEntryPC : ℕ) :
    (preExitCode (r_A := r_A) w slotWords j basePC qRetPC resEntryPC).length = 34 := rfl

theorem preExitCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ) (j : Fin 8)
    (basePC qRetPC resEntryPC : ℕ) (hQRet : tgtOK qRetPC) (hRes : tgtOK resEntryPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 34 → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK (preExitCode w slotWords j basePC qRetPC resEntryPC) :=
  progAllowed_append
    (progAllowed_append
      (by simp [ProgAllowed, InstrAllowed, regStage, regOutPtr, regOutLen, regTmp1, not_isProtectedCapReg_sys, hQRet, hRes])
      (wordShiftRight1PackCode_progAllowed (basePC + 7) (hIn _ (by omega) (by omega))
        (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))))
    (by simp [ProgAllowed, InstrAllowed, regAPtr, regALen, not_isProtectedCapReg_sys, hQRet])

theorem preExitCode_progSmallC {r_A w slotWords : ℕ} (j : Fin 8) (basePC qRetPC resEntryPC : ℕ)
    (G_geom : BankGeom w slotWords) (hPC : basePC + 36 < immCapC)
    (hQRet : qRetPC < immCapC) (hRes : resEntryPC < immCapC) :
    ProgSmallC (preExitCode (r_A := r_A) w slotWords j basePC qRetPC resEntryPC) := by
  have hRaw : sRawQSlot w slotWords j < immCapC := by unfold sRawQSlot; exact G_geom.slot_lt_immCap (by have := j.isLt; omega)
  dsimp only [preExitCode]
  exact progSmallC_append (progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hQRet, hRes, hRaw])
    (wordShiftRight1PackCode_progSmallC (by omega))) (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hQRet])

theorem preExitCode_exec_nil {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime basePC qRetPC resEntryPC : ℕ} (j : Fin 8) {p : CProg r_A}
    (hProg : ProgAt p basePC (preExitCode w slotWords j basePC qRetPC resEntryPC))
    (c : CCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hAL0 : c.data.regs regALen = 0) (hTime : c.time + 1 ≤ maxTime) :
    let c' := RAMCfg.mk qRetPC c.data (c.time + 1) c.queries c.touched
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' := by
  dsimp only [preExitCode] at hProg
  obtain ⟨hP01, _⟩ := ProgAt.split_append hProg; obtain ⟨hP0, _⟩ := ProgAt.split_append hP01
  simpa [hpc] using exec_branch_eq_true (spec := spec) c (by rw [hpc]; exact hP0 0 (by simp)) (by rw [hAL0, hGInv.hZero]) hTime

theorem preExitCode_exec_true {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime basePC qRetPC resEntryPC : ℕ} (j : Fin 8) {p : CProg r_A}
    (chBits : List Bool) (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (preExitCode w slotWords j basePC qRetPC resEntryPC))
    (c : CCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hALen : c.data.regs regALen = chBits.length + 1)
    (hAPHi : c.data.regs regAPtr + wordsFor w (chBits.length + 1) ≤ stageBank w j + bankSz w)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (chBits.length + 1) = true :: chBits)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = resEntryPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + 4 ∧ ∀ rg : CReg r_A, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hWFPos := wordsFor_pos_of_pos hw0 (n := chBits.length + 1) (by omega)
  have hBankEnd : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hBit0 := testBit0_of_unpackWords hw0 c.data.mem (c.data.regs regAPtr) hUnp
  dsimp only [preExitCode] at hProg
  obtain ⟨hP01, _⟩ := ProgAt.split_append hProg; obtain ⟨hP0, _⟩ := ProgAt.split_append hP01
  let b0 : CProg r_A := [ .branch (.eq regALen regZero) qRetPC, .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne ]
  have hP0b : ProgAt p basePC (b0 ++ [.branch (.eq regTmp1 regOne) resEntryPC]) := fun k hk => by
    rcases k with _ | _ | _ | _ | k
    · exact hP0 0 (by simp)
    · exact hP0 1 (by simp)
    · exact hP0 2 (by simp)
    · exact hP0 3 (by simp)
    · simp [b0] at hk; omega
  have h2pow : 2 ≤ 2 ^ w := by bound_solve
  have hs := ramExec_straight_branch_true (spec := spec) (w := w) (maxTime := maxTime) hP0b hpc
    ⟨by dsimp only [AutoLinkNativeRamExec.ramCondProp]; rw [hALen, hGInv.hZero]; omega,
     by
       chain_upd; rw [hGInv.hOne, and_one_eq_ite_testBit_zero, hBit0]; simp only [↓reduceIte]
       unfold Fits; omega, trivial⟩
    (by dsimp only [AutoLinkNativeRamExec.ramCondProp, b0, straightData, RAMBinOp.eval]; chain_upd; rw [hGInv.hOne, and_one_eq_ite_testBit_zero, hBit0]; rfl)
    (by dsimp [b0]; omega)
  let c₄ : CCfg r_A := ⟨resEntryPC, straightData b0 c.data, c.time + 4, c.queries, straightTouched b0 c.data c.touched⟩
  have hFr4 : ∀ rg : CReg r_A, rg ∉ ([regTmp1] : List _) → c₄.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem b0 c.data rg (by simpa [b0, straightWrittenRegs] using hrg)
  have hMem4 : c₄.data.mem = c.data.mem := straightData_mem_of_no_store b0 c.data rfl
  have hG₄ : GlobalStateInv w c₄ :=
    globalStateInv_of_frame hGInv hFr4 (by chain_not_mem) (by chain_not_mem) (by chain_not_mem)
      (fun _ => by chain_not_mem) (fun a => by rw [hMem4]; exact hGInv.hMemFits a) fun a ha => by
        dsimp only [c₄, b0, straightTouched] at ha
        rcases Finset.mem_insert.1 ha with rfl | ha0
        · omega
        · exact hGInv.hTouched a ha0
  exact ⟨c₄, by simpa [c₄, b0] using hs, hG₄, rfl, hMem4, rfl, by dsimp [c₄]; omega, fun rg hne => hFr4 rg (by simp [hne])⟩

theorem preExitCode_exec_false {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime basePC qRetPC resEntryPC : ℕ} (j : Fin 8) {p : CProg r_A}
    (respBits : List Bool) (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (preExitCode w slotWords j basePC qRetPC resEntryPC))
    (c : CCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hALen : c.data.regs regALen = respBits.length + 1) (hFitLen1 : Fits w (respBits.length + 1))
    (hSlotResp : wordsFor w respBits.length ≤ slotWords)
    (hAPHi : c.data.regs regAPtr + wordsFor w (respBits.length + 1) ≤ stageBank w j + bankSz w)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (respBits.length + 1) = false :: respBits)
    (hTime : c.time + (respBits.length + 24) ≤ maxTime) :
    let rawSlot := sRawQSlot w slotWords j
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = qRetPC ∧ c'.data.regs regAPtr = rawSlot ∧
      c'.data.regs regALen = respBits.length ∧ unpackWords w c'.data.mem rawSlot respBits.length = respBits ∧
      (∀ addr, (addr < rawSlot ∨ rawSlot + slotWords ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (respBits.length + 24) ∧
      ∀ rg : CReg r_A,
        rg ∉ ([regAPtr, regALen, regOutPtr, regOutLen, regStage, regSrcB,
          regTmp1, regTmp2, regTmp3, regCur, regPaused] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw64 := G_geom.hw_lo; have hw2 : 2 ≤ w := by omega
  have hw0 : 0 < w := by omega
  have hj8 := j.isLt; have hPow := G_geom.pow_eq; have hBankPos := bankSz_pos w
  let rawSlot := sRawQSlot w slotWords j
  have hRawGe : 14 * bankSz w ≤ rawSlot := slotBase_ge w slotWords _
  have hRawEnd : rawSlot + slotWords ≤ 15 * bankSz w := slotBase_end G_geom (by omega)
  have hBankEnd : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hWFPos := wordsFor_pos_of_pos hw0 (n := respBits.length + 1) (by omega)
  have hBit0 := testBit0_of_unpackWords hw0 c.data.mem (c.data.regs regAPtr) hUnp
  dsimp only [preExitCode] at hProg
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hProg; obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  let b0a : CProg r_A := [ .branch (.eq regALen regZero) qRetPC, .load regTmp1 regAPtr,
    .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regOne) resEntryPC ]
  let b0b : CProg r_A := [ .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage rawSlot ]
  obtain ⟨hP0a, hP0b⟩ := ProgAt.split_append (show ProgAt p basePC (b0a ++ b0b) from hP0)
  have hs03 := ramExec_straight (spec := spec) (maxTime := maxTime) (is := b0a) hP0a hpc
    ⟨by dsimp only [AutoLinkNativeRamExec.ramCondProp]; rw [hALen, hGInv.hZero]; omega,
     by
       chain_upd; rw [hGInv.hOne, and_one_eq_ite_testBit_zero, hBit0]; simp
       exact Nat.two_pow_pos w,
     by
       dsimp only [AutoLinkNativeRamExec.ramCondProp]; chain_upd
       rw [hGInv.hOne, and_one_eq_ite_testBit_zero, hBit0]; decide, trivial⟩
    (by dsimp [b0a]; omega)
  let c₄ : CCfg r_A := ⟨basePC + 4, straightData b0a c.data, c.time + 4, c.queries, straightTouched b0a c.data c.touched⟩
  have hs46 := ramExec_straight_noMem (spec := spec) (w := w) (maxTime := maxTime) (is := b0b) (c := c₄)
    (by simpa [b0a] using hP0b) rfl rfl ⟨slotBase_fits G_geom (by omega), trivial⟩ (by dsimp [c₄, b0b]; omega)
  let c₇ : CCfg r_A := ⟨basePC + 7, ⟨(straightData b0b c₄.data).regs, c₄.data.mem⟩, c₄.time + 3, c₄.queries, c₄.touched⟩
  have hFr4 := straightData_regs_of_not_mem b0a c.data
  dsimp only [b0a, straightWrittenRegs] at hFr4
  have hFr7 : ∀ rg : CReg r_A, rg ∉ ([regOutPtr, regOutLen, regStage, regTmp1] : List _) → c₇.data.regs rg = c.data.regs rg := fun rg hrg => by
    rw [straightData_regs_of_not_mem b0b c₄.data rg (frame_list_subset (by simp [b0b, straightWrittenRegs]) hrg),
      hFr4 rg (frame_list_subset (by simp) hrg)]
  have hMem7 : c₇.data.mem = c.data.mem := straightData_mem_of_no_store b0a c.data rfl
  have hOP7 : c₇.data.regs regOutPtr = c.data.regs regAPtr := by
    dsimp only [c₇, b0b]; chain_upd; exact hFr4 _ (by chain_not_mem)
  have hOL7 : c₇.data.regs regOutLen = respBits.length + 1 := by
    dsimp only [c₇, b0b]; chain_upd; exact (hFr4 _ (by chain_not_mem)).trans hALen
  have hStg7 : c₇.data.regs regStage = rawSlot := by dsimp only [c₇, b0b]; chain_upd
  have h11DivLe : 11 * (respBits.length / w) ≤ respBits.length := mul_div_le_of_le (w := w) (by omega)
  obtain ⟨c_sh, hsSh, hpcSh, hStgSh, hSBSh, hmemSh, hqSh, htcSh, htSh, hfrSh⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) (basePC := basePC + 7)
      hw2 (by simpa using hP1) c₇ rfl ((hFr7 _ (by chain_not_mem)).trans hGInv.hZero)
      ((hFr7 _ (by chain_not_mem)).trans hGInv.hOne) ((hFr7 _ (by chain_not_mem)).trans hGInv.hW)
      (by rw [hOL7]; omega) (by rw [hOL7]; exact hFitLen1) (fun _ _ => by rw [hMem7]; exact hGInv.hMemFits _)
      (Or.inl (by rw [hOP7, hOL7, hStg7]; omega)) (by rw [hOP7, hOL7]; unfold Fits; omega)
      (by rw [hStg7, hOL7, Nat.add_sub_cancel]; unfold Fits; omega) (by rw [hOL7, Nat.add_sub_cancel]; dsimp [c₇, c₄]; omega)
  rw [hStg7] at hStgSh; rw [hOL7, Nat.add_sub_cancel] at hSBSh htSh
  rw [hOP7, hOL7, hStg7, hMem7, hUnp] at hmemSh
  rw [hOP7, hOL7, hStg7, Nat.add_sub_cancel] at htcSh
  simp only [List.drop_succ_cons, List.drop_zero] at hmemSh
  let b2 : CProg r_A := [ .copy regAPtr regStage, .copy regALen regSrcB ]
  have hsTail := ramExec_straight_jump_noMem (spec := spec) (w := w) (maxTime := maxTime) (is := b2) (target := qRetPC)
    (by simpa [b2, List.length_append] using hP2) (by omega) rfl trivial (by dsimp [b2, c₇, c₄] at htSh ⊢; omega)
  let c₁₀ : CCfg r_A := ⟨qRetPC, ⟨(straightData b2 c_sh.data).regs, c_sh.data.mem⟩, c_sh.time + 3, c_sh.queries, c_sh.touched⟩
  have hFrAll : ∀ rg : CReg r_A,
      rg ∉ ([regAPtr, regALen, regOutPtr, regOutLen, regStage, regSrcB,
        regTmp1, regTmp2, regTmp3, regCur, regPaused] : List _) → c₁₀.data.regs rg = c.data.regs rg := fun rg hrg => by
    rw [straightData_regs_of_not_mem b2 c_sh.data rg (frame_list_subset (by simp [b2, straightWrittenRegs]) hrg),
      hfrSh rg (frame_list_subset (by simp) hrg), hFr7 rg (frame_list_subset (by simp) hrg)]
  have hPackLen : (packBits w respBits).length ≤ slotWords := by rw [packBits_length hw0]; exact hSlotResp
  have hG₁₀ : GlobalStateInv w c₁₀ :=
    globalStateInv_of_frame hGInv hFrAll (by chain_not_mem) (by chain_not_mem) (by chain_not_mem)
      (fun _ => by chain_not_mem) (fun a => by dsimp only [c₁₀]; rw [hmemSh]; exact memFits_writeWords_packBits hGInv.hMemFits a)
      fun a ha => by
        have ha' := htcSh ha
        simp only [c₇, c₄, b0a, straightTouched, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
        rcases ha' with ((rfl | ha0) | _) | _ <;> first | exact hGInv.hTouched a ha0 | omega
  exact ⟨c₁₀, Eq.trans (by simpa [c₄, b0a] using hs03) (hs46.trans (hsSh.trans hsTail)), hG₁₀, rfl,
    by dsimp only [c₁₀, b2]; chain_upd; exact hStgSh,
    by dsimp only [c₁₀, b2]; chain_upd; exact hSBSh,
    by
      dsimp only [c₁₀]; rw [hmemSh]
      exact unpackWords_writeWords_packBits hw0 c.data.mem rawSlot respBits,
    fun addr hOut => by dsimp only [c₁₀]; rw [hmemSh, writeWords_out _ _ _ _ (by omega)],
    hqSh, by dsimp [c₁₀]; dsimp [c₇, c₄] at htSh; omega, hFrAll⟩

/-! ### Ambient-Primitive 2-Stage Kernel (`ambStage1Loop`, `ambEval2`) & L2 / L3 Commutation -/

/-- `Prim_amb`-preserving Stage-1 loop for a 2-stage transducer (`W_chal₁ = Prim + G_out`). -/
@[expose] def ambStage1Loop {ιP ιA ιG ιW : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {Ch aOut : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    {r : ℕ} (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G_in.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G_in) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OComp (Prim_amb + G_in) aOut) :
    ℕ → RAMSnapshot r → OComp (Prim_amb + G_out) (Ch × RAMTransducerMid (Prim_amb + G_in) aOut r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OComp (Prim_amb + G_out) (Ch × RAMTransducerMid (Prim_amb + G_in) aOut r))
    (fun b _ snap => do
      let (chBits, snap') ← liftComp G_out (evalRAMPhase (spec := Prim + G_out) w M chDoneP tCD snap (cAOut.encode b))
      pure (cCh.decodeOut chBits, .done b snap'))
    (fun q cont rec fuel snap =>
      match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + (Prim_amb + G_out)) (.inl u) : OComp (Prim_amb + G_out) _) >>= fun r => rec r fuel snap
      | .inr (.inl pa) => (OracleSpec.query (spec := unifSpec + (Prim_amb + G_out)) (.inr (.inl pa)) : OComp (Prim_amb + G_out) _) >>= fun r => rec r fuel snap
      | .inr (.inr t) => match fuel with
          | 0 => do
              let (chBits, snap') ← liftComp G_out (evalRAMPhase (spec := Prim + G_out) w M chDoneP tCD snap (cAOut.encode cAOut.defaultVal))
              pure (cCh.decodeOut chBits, .done cAOut.defaultVal snap')
          | fuel' + 1 => do
              let (outBits, snap') ← liftComp G_out (evalRAMPhase (spec := Prim + G_out) w M handlePreP (tPre t) snap (game.encQ t))
              match outBits with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused (.inr t) snap' cont)
              | false :: respBits => rec (game.decR t respBits) fuel' snap'
              | [] => rec (game.decR t []) fuel' snap')
    oa

/-- Post-resume finish continuation of `ambEval2` on `(b, snap₂)`. -/
@[expose] def ambPostCont {ιP ιA ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (p : aOut × RAMSnapshot R.r) : OComp (Prim_amb + G_out) Out :=
  liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M R.finishP R.tFin p.2
    (ws.cAOut.encode p.1 ++ ws.cIn₂.encode ())) >>= fun r => pure (ws.cOut.decodeOut r.1)

/-- Stage-2 continuation of `ambEval2` on `(ch, mid)` returned by `ambStage1Loop`. -/
@[expose] def ambStage2Cont {ιP ιA ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (qFuel₂ : ℕ) (p : Unit × RAMTransducerMid (Prim_amb + G_in) aOut R.r) : OComp (Prim_amb + G_out) Out :=
  match p.2 with
  | .done b snap => ambPostCont liftComp R wd M ws (b, snap)
  | .paused pt snap cont =>
      match pt with
      | .inr t =>
          liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M R.resumeP R.tRes snap (ws.cIn₂.encode ())) >>=
            fun r => ambHandleLoop liftComp wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game)
              ws.game ws.cAOut (cont (ws.game.decR t r.1)) qFuel₂ r.2 >>= ambPostCont liftComp R wd M ws
      | .inl _ => pure ws.cOut.defaultVal

/-- Ambient-primitive 2-stage transducer evaluation (`Ch = Unit, In₂ = Unit`) over
`unifSpec + (Prim_amb + G_out)`. Equal to `liftEval2` when `Prim_amb = Prim` and
`liftComp := fun _ X => X` (L2), and commutes with `simPrimAdv (Sum.elim baseImpl primImpl)` to
`R.eval1Kernel >>= R.eval2Kernel` when `Prim_amb = Base + Prim` (L3/Main). -/
@[expose] def ambEval2 {ιP ιA ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (A : aIn → OComp (Prim_amb + G_in) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) : OComp (Prim_amb + G_out) Out :=
  liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
    (ws.cIn₁.encode x)) >>= fun p₀ =>
    ambStage1Loop liftComp wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD
      ws.game ws.cCh ws.cAOut (A (ws.cAIn.decodeOut p₀.1)) qFuel₁ p₀.2 >>= ambStage2Cont liftComp R wd M ws qFuel₂

/-- Shared-fuel Stage-1 loop returning `(fuelRem, (ch, mid))`, so Stage 2 continues from `fuelRem`
under a single shared game-query fuel counter `sFuel1 j`. -/
@[expose] def ambStage1LoopShared {ιP ιA ιG ιW : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {Ch aOut : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    {r : ℕ} (wd : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G_in.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G_in) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OComp (Prim_amb + G_in) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    OComp (Prim_amb + G_out) (ℕ × (Ch × RAMTransducerMid (Prim_amb + G_in) aOut r)) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OComp (Prim_amb + G_out) (ℕ × (Ch × RAMTransducerMid (Prim_amb + G_in) aOut r)))
    (fun b fuel snap =>
      liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M chDoneP tCD snap (cAOut.encode b)) >>=
        fun p => pure (fuel, (cCh.decodeOut p.1, .done b p.2)))
    (fun q mx rec fuel snap =>
      match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + (Prim_amb + G_out)) (.inl u) : OComp (Prim_amb + G_out) _) >>= fun u_ans => rec u_ans fuel snap
      | .inr (.inl pa) => (OracleSpec.query (spec := unifSpec + (Prim_amb + G_out)) (.inr (.inl pa)) : OComp (Prim_amb + G_out) _) >>= fun a => rec a fuel snap
      | .inr (.inr t) => match fuel with
          | 0 => liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M chDoneP tCD snap (cAOut.encode cAOut.defaultVal)) >>=
              fun p => pure (0, (cCh.decodeOut p.1, .done cAOut.defaultVal p.2))
          | fuel' + 1 => liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M handlePreP (tPre t) snap (game.encQ t)) >>=
              fun (outBits, snap') => match outBits with
                | true :: chBits => pure (fuel', (cCh.decodeOut chBits, .paused (.inr t) snap' mx))
                | false :: respBits => rec (game.decR t respBits) fuel' snap'
                | [] => rec (game.decR t []) fuel' snap')
    oa fuel snap

/-- Shared-fuel 2-stage ambient transducer evaluation (`ambEval2Shared`): passes Stage 1's remaining
fuel `fr.1` directly to `ambStage2Cont` on pause, bounding the combined pre+post game-query loop by
`qFuel * max cPre cPost` instead of `qFuel * cPre + qFuel * cPost`. -/
@[expose] def ambEval2Shared {ιP ιA ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (A : aIn → OComp (Prim_amb + G_in) aOut) (x : In) (qFuel : ℕ) : OComp (Prim_amb + G_out) Out :=
  liftComp G_out (evalRAMPhase (spec := Prim + G_out) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
    (ws.cIn₁.encode x)) >>= fun p₀ =>
    ambStage1LoopShared liftComp wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP
      R.tCD ws.game ws.cCh ws.cAOut (A (ws.cAIn.decodeOut p₀.1)) qFuel p₀.2 >>=
      fun fr => ambStage2Cont liftComp R wd M ws fr.1 fr.2

theorem ambEval2_id_eq_liftEval2 {ιP ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (A : aIn → OComp (Prim + G_in) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    ambEval2 (Prim_amb := Prim) (fun _ X => X) R wd M ws A x qFuel₁ qFuel₂ =
      liftEval2 R wd M ws A x qFuel₁ qFuel₂ := by
  unfold ambEval2 liftEval2 ambStage2Cont ambPostCont
  refine bind_congr fun ⟨aBits, snap₀⟩ => bind_congr fun ⟨(), mid⟩ => ?_
  rcases mid with ⟨b, snap⟩ | ⟨_ | t, snap, cont⟩
  · exact bind_congr fun ⟨_, _⟩ => rfl
  · rfl
  · exact bind_congr fun ⟨_, _⟩ => bind_congr fun ⟨_, _⟩ => bind_congr fun ⟨_, _⟩ => rfl

private theorem runRAMStage1Loop_liftM_bind_c {ιG ιW₁ : Type} {G : OracleSpec ιG}
    {W_chal₁ : OracleSpec ιW₁} {α Ch aOut : Type} [BitCodec W_chal₁.Domain] [BitPair W_chal₁]
    {r : ℕ} (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OComp G aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
        ((liftM m : OComp G α) >>= k) fuel snap =
      (liftM m : OComp W_chal₁ α) >>= fun a =>
        runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
          (OQ G (.inl u) >>= fun v => (liftM (mx v) : OComp G α) >>= k) fuel snap =
        (OQ W_chal₁ (.inl u) >>= fun v =>
          (liftM (mx v) : OComp W_chal₁ α) >>= fun a =>
            runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut (k a) fuel snap)
      dsimp only [runRAMStage1Loop]; simp only [OracleComp.construct_query_bind]
      exact bind_congr fun v => ih v

private theorem simulateQ_simPrimAdv_ambStage1Loop_l3 {ιB ιP ιG ιW ιT : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (qFuel₂ : ℕ) (oa : OComp ((Base + Prim) + G_in) aOut) :
    let ambImpl : QueryImpl (Base + Prim) ProbComp := fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq
    let liftL3 : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp ((Base + Prim) + W) α :=
      fun W X => simulateQ (liftPrimInrAdv Base Prim W) X
    ∀ (qFuel₁ : ℕ) (snap₀ : RAMSnapshot R.r),
      simulateQ (simPrimAdv ambImpl G_out)
          (ambStage1Loop liftL3 wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game)
            R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa qFuel₁ snap₀ >>= ambStage2Cont liftL3 R wd M ws qFuel₂) =
        simulateQ (simPrimAdv primImpl G_out)
          (runRAMStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game)
            R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (simulateQ (simPrimAdv ambImpl G_in) oa) qFuel₁ snap₀ >>=
            fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  intro ambImpl liftL3
  have hComm : ∀ {α : Type} (X : OComp (Prim + G_out) α),
      simulateQ (simPrimAdv ambImpl G_out) (simulateQ (liftPrimInrAdv Base Prim G_out) X) =
      simulateQ (simPrimAdv primImpl G_out) X := fun X => simulateQ_liftPrimInrAdv_comm baseImpl primImpl X
  have hDone : ∀ (b : aOut) (snap₀ : RAMSnapshot R.r),
      let stepCh := evalRAMPhase (spec := Prim + G_out) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b)
      simulateQ (simPrimAdv ambImpl G_out)
          ((liftL3 G_out stepCh >>= fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>=
            ambStage2Cont liftL3 R wd M ws qFuel₂) =
        simulateQ (simPrimAdv primImpl G_out)
          ((stepCh >>= fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>=
            fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := fun b snap₀ => by
    dsimp only [liftL3]; rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
    refine bind_congr fun ⟨_, _⟩ => ?_
    simp only [pure_bind, ambStage2Cont, ambPostCont, TwoStageRAMTransducer.eval2Kernel]
    rw [simulateQ_bind, simulateQ_bind, hComm]
    exact bind_congr fun ⟨_, _⟩ => by simp only [simulateQ_pure]
  induction oa with
  | pure b => intro _ snap₀; exact hDone b snap₀
  | queryBind q mx ih =>
      intro qFuel₁ snap₀; rcases q with u | (pa | t)
      · change simulateQ _ ((LOQ ((Base + Prim) + G_out) (.inl u) >>= _) >>= _) =
          simulateQ _ ((LOQ (Prim + G_out) (.inl u) >>= _) >>= _)
        rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
        dsimp only [simPrimAdv]; exact bind_congr fun r => ih r qFuel₁ snap₀
      · change simulateQ _ ((LOQ ((Base + Prim) + G_out) (.inr (.inl pa)) >>= _) >>= _) =
          simulateQ _ (runRAMStage1Loop wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut ((liftM (ambImpl pa) : OComp G_in _) >>= _) qFuel₁ snap₀ >>= _)
        rw [runRAMStage1Loop_liftM_bind_c, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind,
          simulateQ_spec_query, simPrimAdv, simulateQ_simPrimAdv_liftM_c]
        exact bind_congr fun r => ih r qFuel₁ snap₀
      · cases qFuel₁ with
        | zero => exact hDone ws.cAOut.defaultVal snap₀
        | succ fuel' =>
            change simulateQ _ ((liftL3 G_out _ >>= _) >>= _) = simulateQ _ ((_ >>= _) >>= _)
            dsimp only [liftL3]
            rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
            refine bind_congr fun ⟨outBits, snap'⟩ => ?_
            rcases outBits with _ | ⟨hd, tl⟩
            · exact ih (ws.game.decR t []) fuel' snap'
            · cases hd
              · exact ih (ws.game.decR t tl) fuel' snap'
              · simp only [pure_bind, ambStage2Cont, TwoStageRAMTransducer.eval2Kernel]
                rw [simulateQ_bind, simulateQ_bind, hComm]
                refine bind_congr fun ⟨respBits, snap₁⟩ => ?_
                rw [simulateQ_bind, simulateQ_bind, simulateQ_simPrimAdv_ambHandleLoop_l3 baseImpl primImpl wd M R.handlePostP]
                refine bind_congr fun ⟨b, snap₂⟩ => ?_
                dsimp only [ambPostCont]; rw [simulateQ_bind, simulateQ_bind, hComm]
                exact bind_congr fun ⟨_, _⟩ => by simp only [simulateQ_pure]

/-- **Exact `=` L3/Main commutation for `ambEval2`.** -/
theorem simulateQ_simPrimAdv_ambEval2_l3 {ιB ιP ιG ιW ιT : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (A : aIn → OComp ((Base + Prim) + G_in) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    let ambImpl : QueryImpl (Base + Prim) ProbComp := fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq
    simulateQ (simPrimAdv ambImpl G_out)
        (ambEval2 (fun W X => simulateQ (liftPrimInrAdv Base Prim W) X) R wd M ws A x qFuel₁ qFuel₂) =
      simulateQ (simPrimAdv primImpl G_out)
        (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel₁ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  intro ambImpl
  have hComm : ∀ {α : Type} (X : OComp (Prim + G_out) α),
      simulateQ (simPrimAdv ambImpl G_out) (simulateQ (liftPrimInrAdv Base Prim G_out) X) =
      simulateQ (simPrimAdv primImpl G_out) X := fun X => simulateQ_liftPrimInrAdv_comm baseImpl primImpl X
  unfold ambEval2 TwoStageRAMTransducer.eval1Kernel
  rw [bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
  exact bind_congr fun p₀ => simulateQ_simPrimAdv_ambStage1Loop_l3 baseImpl primImpl R wd M ws qFuel₂
    (A (ws.cAIn.decodeOut p₀.1)) qFuel₁ p₀.2

/-! ### `Mode2State`, `Step2Spec`, `step2_allGameQueriesShortAt`, & `foldSub_ambEval2_eq` -/

/-- Coroutine phase mode and remaining fuel/snapshot for a 2-stage transducer at stage `j`:
- `.pre fuel₁ snap`: before pause (`sMode j = 0`, `sFuel1 j = fuel₁`, `sFuel2 j = qFuel₂`).
- `.post fuel₂ snap`: after resume (`sMode j = 1`, `sFuel2 j = fuel₂`). -/
inductive Mode2State (r₀ : ℕ) : Type
  | pre (fuel₁ : ℕ) (snap : RAMSnapshot r₀)
  | post (fuel₂ : ℕ) (snap : RAMSnapshot r₀)

/-- Validated specification for wrapping a 2-stage `R : TwoStageRAMTransducer` (`Ch = Unit, In₂ = Unit`)
around child `sub` at stage `j : Fin 8`. Parametric in pre-pause invariant `InvPre`, post-resume
invariant `InvPost`, and pre-finish invariant `InvFin`. -/
structure Step2Spec {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec G_in.Domain] [BitPair G_in] [BitCodec G_out.Domain] [BitPair G_out]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (ansG_in : G_in.Domain → ℕ) (n_in nAns_in : ℕ) {qPredIn : G_in.Domain → Prop}
    (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ) (qPredOut : G_out.Domain → Prop)
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    (InvPre : ℕ → RAMSnapshot R.r → Prop) (InvPost : ℕ → RAMSnapshot R.r → Prop)
    (InvFin : RAMSnapshot R.r → Prop) : Prop where
  hLiftSupp : AmbEnvLiftSupp AE
  hLawPrim : LawfulBitCodec Prim.Domain
  hLawOut : LawfulBitCodec G_out.Domain
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hAOutDef : ws.cAOut.defaultVal = false
  hIn2Enc : ws.cIn₂.encode () = []
  hOutDec : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G_in.Domain, ws.game.encQ gq = BitCodec.encode gq
  hSlotIn : wordsFor w n_in ≤ slotWords
  hFitIn : Fits w n_in
  hAnsInLe : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in
  hSlotAnsIn : wordsFor w nAns_in ≤ slotWords
  hSlotOut : wordsFor w n_out ≤ slotWords
  hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out
  hFitTotOut : Fits w (n_out + nAns_out + 1)
  hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w
  hInFits : StageInFits w slotWords j.val inMode
  hInSmall : StageInSmall w slotWords inMode
  hInSpec : ∀ (x_out : outIn) (c : CCfg r_A), InitBelow w initP0 (j.val + 1) c →
    unpackWords w c.data.mem (upGQSlot w slotWords (j.val + 1)) outInLen = BitCodec.encode x_out →
    stageInBits w slotWords c.data.mem inMode = ws.cIn₁.encode (toIn x_out)
  hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂
  hPassAFits : match paMode with | .unitAIn => True | .slotAIn aLen => Fits w aLen ∧ wordsFor w aLen ≤ slotWords
  hSubAInLen : sub.aInLen = paMode.bitLen
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesPre  : (advQuerySitesAux 0 R.handlePreP).length < 2 ^ w
  hSitesRes  : (advQuerySitesAux 0 R.resumeP).length < 2 ^ w
  hSitesPost : (advQuerySitesAux 0 R.handlePostP).length < 2 ^ w
  hSitesCD   : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ w
  hSitesFin  : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hQFuel1Fit : Fits w qFuel₁
  hQFuel1Small : qFuel₁ < immCapC
  hQFuel2Fit : Fits w qFuel₂
  hQFuel2Small : qFuel₂ < immCapC
  hTInitBank : R.tInit ≤ bankSz w
  hwTInit    : w * R.tInit < 2 ^ w
  hTPreBank  : R.tPre ≤ bankSz w
  hwTPre     : w * R.tPre < 2 ^ w
  hTResBank  : R.tRes ≤ bankSz w
  hwTRes     : w * R.tRes < 2 ^ w
  hTPostBank : R.tPost ≤ bankSz w
  hwTPost    : w * R.tPost < 2 ^ w
  hTCDBank   : R.tCD ≤ bankSz w
  hwTCD      : w * R.tCD < 2 ^ w
  hTFinBank  : R.tFin ≤ bankSz w
  hwTFin     : w * R.tFin < 2 ^ w
  hInit : ∀ x_out : outIn,
    StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut R.initP R.tInit Q_init
      (fun aBits snap₀ =>
        (match paMode with
          | .unitAIn => BitCodec.encode (ws.cAIn.decodeOut aBits) = []
          | .slotAIn aLen => aBits.length = aLen ∧ aBits = BitCodec.encode (ws.cAIn.decodeOut aBits)) ∧
        InvPre qFuel₁ snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn₁.encode (toIn x_out))
  hPre : ∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre (fuel₁' + 1) snap →
    ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut
        R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) Q_pre
        (fun outBits snap' => match outBits with
          | true :: _ =>
              StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut R.resumeP R.tRes Q_res
                (fun respBits snap₁ => respBits.length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ respBits ∧
                  InvPost qFuel₂ snap₁) snap' (ws.cIn₂.encode ())
          | false :: respBits =>
              respBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ respBits ∧
              InvPre fuel₁' snap'
          | [] =>
              ([] : List Bool).length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ∧
              InvPre fuel₁' snap')
        snap (ws.game.encQ gq)
  hPost : ∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r), InvPost (fuel₂' + 1) snap →
    ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut
        R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) Q_post
        (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ outBits ∧
          InvPost fuel₂' snap') snap (ws.game.encQ gq)
  hCD : ∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre fuel₁ snap → ∀ b : Bool,
    StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut
      R.chDoneP R.tCD Q_cd (fun _ snap' => InvFin snap') snap (ws.cAOut.encode b)
  hPostFin : ∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost fuel₂ snap → InvFin snap
  hFin : ∀ (snap : RAMSnapshot R.r), InvFin snap → ∀ b : Bool,
    StagePhaseCert Prim G_out w bPrim ansG_out n_out qPredOut
      R.finishP R.tFin Q_fin (fun _ _ => True) snap (ws.cAOut.encode b ++ ws.cIn₂.encode ())

theorem ramPhaseHaltsStepAt_post_mono {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitPair spec]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsStepAt spec w p T Q S ansB memOK post₁ snap bs)
    (hImp : ∀ out s, post₁ out s → post₂ out s) :
    RAMPhaseHaltsStepAt spec w p T Q S ansB memOK post₂ snap bs := by
  obtain ⟨c₀, hL, hR⟩ := hH; refine ⟨c₀, hL, ?_⟩
  have hAux : ∀ fuel c, ramRunHaltsAt spec w p T Q S ansB memOK post₁ fuel c →
      ramRunHaltsAt spec w p T Q S ansB memOK post₂ fuel c := by
    intro fuel; induction fuel with
    | zero => intro _ h; exact h
    | succ f ih =>
        intro c ⟨t1, t2, t3, t4, t5, t6⟩
        refine ⟨t1, t2, t3, t4, t5, fun st hst => ?_⟩
        have hN := t6 st hst
        cases st with
        | fault => exact hN
        | next c' => exact ih c' hN
        | halt out c' => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hImp out _ hN.2.2.2.2⟩
  exact hAux T c₀ hR

@[expose] def invPostMono (qFuel₂ : ℕ) {r : ℕ} (InvPost : ℕ → RAMSnapshot r → Prop) (f : ℕ) (snap : RAMSnapshot r) : Prop :=
  ∃ d : ℕ, f + d ≤ qFuel₂ ∧ InvPost (f + d) snap

theorem invPostMono_le {qFuel₂ r : ℕ} {InvPost : ℕ → RAMSnapshot r → Prop} {f₁ f₂ : ℕ} {snap : RAMSnapshot r}
    (h12 : f₁ ≤ f₂) (_h2Q : f₂ ≤ qFuel₂) (hI : invPostMono qFuel₂ InvPost f₂ snap) :
    invPostMono qFuel₂ InvPost f₁ snap := by
  rcases hI with ⟨d, hd, hP⟩
  exact ⟨f₂ - f₁ + d, by omega, by rwa [show f₁ + (f₂ - f₁ + d) = f₂ + d by omega]⟩

/-- Transparent shared/non-shared Stage-1 + Stage-2 runner, avoiding duplicated `if shared then ...` branches. -/
private abbrev ambStage1Run (shared : Bool) {ιP ιA ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    (R : TwoStageRAMTransducer) (w : ℕ)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (oa : OComp (Prim_amb + G_in) aOut) (fuel₁ qFuel₂ : ℕ) (snap : RAMSnapshot R.r) : OComp (Prim_amb + G_out) Out :=
  if shared then
    ambStage1LoopShared liftComp w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
      R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa fuel₁ snap >>= fun fr => ambStage2Cont liftComp R w RAMMacros.none ws fr.1 fr.2
  else
    ambStage1Loop liftComp w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
      R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa fuel₁ snap >>= ambStage2Cont liftComp R w RAMMacros.none ws qFuel₂

private theorem ambStage1LoopG_step_bind_eq (shared : Bool) {ιP ιA ιG ιW ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type} [BitCodec (Prim + G_out).Domain] [BitPair (Prim + G_out)]
    (liftComp : ∀ {ιX α : Type} (W : OracleSpec ιX), OComp (Prim + W) α → OComp (Prim_amb + W) α)
    (R : TwoStageRAMTransducer) (w : ℕ)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (gq : G_in.Domain) (mx : G_in.Range gq → OComp (Prim_amb + G_in) aOut)
    (fuel₁' qFuel₂ : ℕ) (snap : RAMSnapshot R.r) :
    ambStage1Run shared liftComp R w ws (OracleComp.queryBind (.inr (.inr gq)) mx) (fuel₁' + 1) qFuel₂ snap =
    liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game gq) snap (ws.game.encQ gq)) >>= fun res =>
      match res.1 with
      | true :: chBits => ambStage2Cont liftComp R w RAMMacros.none ws (if shared then fuel₁' else qFuel₂)
          (ws.cCh.decodeOut chBits, .paused (.inr gq) res.2 mx)
      | false :: respBits => ambStage1Run shared liftComp R w ws (mx (ws.game.decR gq respBits)) fuel₁' qFuel₂ res.2
      | [] => ambStage1Run shared liftComp R w ws (mx (ws.game.decR gq [])) fuel₁' qFuel₂ res.2 := by
  cases shared <;> (
    simp only [ambStage1Run, Bool.false_eq_true, ↓reduceIte]
    change (liftComp G_out _ >>= _) >>= _ = _; rw [bind_assoc]
    exact bind_congr fun ⟨outBits, _⟩ => by cases outBits with | nil => rfl | cons hd _ => cases hd with | false => rfl | true => exact pure_bind _ _)

section Step2LogicHelpers

variable {ιP ιA ιG ιW ιOut ιT : Type}
  {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
  {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
  [BitCodec G_in.Domain] [BitPair G_in] [BitCodec G_out.Domain] [BitPair G_out]
  [BitCodec spec_out.Domain] [BitPair spec_out]
  {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
  {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
  {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
  {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
  {j : Fin 8} {G_geom : BankGeom w slotWords}
  {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
  {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
  {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
  {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
  {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
  {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}

theorem Step2Spec.withMonoPost
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin) :
    Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre (invPostMono qFuel₂ InvPost) InvFin :=
  { S with
    hPre := fun fuel₁' snap hIP gq hqP hgq => by
      obtain ⟨hPrH, hPrC, hPrQ⟩ := S.hPre fuel₁' snap hIP gq hqP hgq
      refine ⟨ramPhaseHaltsStepAt_post_mono hPrH fun outBits s' hO => ?_, hPrC, hPrQ⟩
      rcases outBits with _ | ⟨hd, tl⟩
      · exact hO
      · cases hd
        · exact hO
        · exact ⟨ramPhaseHaltsStepAt_post_mono hO.1 fun respBits snap₁ ⟨h1, h2, h3⟩ =>
            ⟨h1, h2, 0, by omega, by simpa using h3⟩, hO.2.1, hO.2.2⟩
    hPost := fun fuel₂' snap ⟨d, hd, hIP⟩ gq hqP hgq => by
      have hEq : (fuel₂' + 1) + d = (fuel₂' + d) + 1 := by omega
      rw [hEq] at hIP; obtain ⟨hPoH, hPoC, hPoQ⟩ := S.hPost (fuel₂' + d) snap hIP gq hqP hgq
      exact ⟨ramPhaseHaltsStepAt_post_mono hPoH fun outBits s' ⟨h1, h2, h3⟩ => ⟨h1, h2, d, by omega, h3⟩, hPoC, hPoQ⟩
    hPostFin := fun _ snap ⟨_, _, hIP⟩ => S.hPostFin _ snap hIP }

theorem step2_allGameQueriesShortWhere_core (shared : Bool)
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (hShEq : shared = true → qFuel₁ = qFuel₂)
    (hMono : shared = true → ∀ {f₁ f₂ : ℕ} {snap : RAMSnapshot R.r}, f₁ ≤ f₂ → f₂ ≤ qFuel₂ → InvPost f₂ snap → InvPost f₁ snap)
    (x_out : outIn) :
    AllGameQueriesShortWhere Prim_amb G_out bAmb ansG_out n_out qPredOut
      (if shared then ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁
       else ambEval2 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁ qFuel₂) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hFinShort : ∀ snap, InvFin snap → ∀ b,
      AllGameQueriesShortWhere Prim_amb G_out bAmb ansG_out n_out qPredOut
        (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap)) := fun snap hF b => by
    obtain ⟨hFH, hFC, _⟩ := S.hFin snap hF b
    exact allGameQueriesShortWhere_bind
      (S.hLiftSupp.2 (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hFH hFC)) fun _ _ => trivial
  have hPostLoop := fun oa hOA fuel₂ snap hInv =>
    allGameQueriesShortWhere_ambHandleLoop AE S.hLawOut S.hLiftSupp (w := w) (Q_step := Q_post.qTotal)
      (S_sp := bankSz w) hw0 R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
      (ambPostCont AE.liftComp R w RAMMacros.none ws) InvPost
      (fun f sn hI b => hFinShort sn (S.hPostFin f sn hI) b)
      (fun f' sn hI gq hP hL => let ⟨h1, h2, _⟩ := S.hPost f' sn hI gq hP hL; ⟨h1, h2⟩)
      oa hOA fuel₂ snap hInv
  have hDoneShort : ∀ fuel₁ snap, InvPre fuel₁ snap → ∀ b (f₂ : ℕ),
      AllGameQueriesShortWhere Prim_amb G_out bAmb ansG_out n_out qPredOut
        ((AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.chDoneP R.tCD snap
            (ws.cAOut.encode b)) >>= fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>=
          ambStage2Cont AE.liftComp R w RAMMacros.none ws f₂) := fun fuel₁ snap hInv b f₂ => by
    obtain ⟨hCDH, hCDC, _⟩ := S.hCD fuel₁ snap hInv b; rw [bind_assoc]
    refine allGameQueriesShortWhere_bind
      (S.hLiftSupp.2 (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hCDH hCDC)) fun res hRes => ?_
    simp only [pure_bind]
    exact hFinShort res.2 (support_restrictAnsAt_evalRAMPhase_of_halts hCDH res (S.hLiftSupp.1 _ hRes)) b
  have hPreLoop : ∀ (oa : OComp (Prim_amb + G_in) Bool),
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      ∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), fuel₁ ≤ qFuel₁ → InvPre fuel₁ snap →
      AllGameQueriesShortWhere Prim_amb G_out bAmb ansG_out n_out qPredOut
        (ambStage1Run shared AE.liftComp R w ws oa fuel₁ qFuel₂ snap) := by
    intro oa hOA; induction oa with
    | pure b =>
        intro fuel₁ snap _ hInv; cases shared
        · exact hDoneShort fuel₁ snap hInv b qFuel₂
        · change AllGameQueriesShortWhere _ _ _ _ _ _ ((AE.liftComp G_out _ >>= _) >>= _)
          rw [bind_assoc]; simpa [bind_assoc] using hDoneShort fuel₁ snap hInv b fuel₁
    | queryBind q mx ih =>
        intro fuel₁ snap hFLe hInv; rcases q with u | (pa | gq)
        · cases shared <;> exact fun r => ih r (hOA r) fuel₁ snap hFLe hInv
        · cases shared <;> exact fun a ha => ih a (hOA a ha) fuel₁ snap hFLe hInv
        · obtain ⟨hGQPred, hGQLen, hNextShort⟩ := hOA
          cases fuel₁ with
          | zero =>
              cases shared
              · exact hDoneShort 0 snap hInv ws.cAOut.defaultVal qFuel₂
              · change AllGameQueriesShortWhere _ _ _ _ _ _ ((AE.liftComp G_out _ >>= _) >>= _)
                rw [bind_assoc]; simpa [bind_assoc] using hDoneShort 0 snap hInv ws.cAOut.defaultVal 0
          | succ fuel₁' =>
              obtain ⟨hPrH, hPrC, _⟩ := S.hPre fuel₁' snap hInv gq hGQPred hGQLen
              rw [ambStage1LoopG_step_bind_eq shared AE.liftComp R w ws gq mx fuel₁' qFuel₂ snap]
              refine allGameQueriesShortWhere_bind
                (S.hLiftSupp.2 (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hPrH hPrC)) fun res hRes => ?_
              have hPostPr := support_restrictAnsAt_evalRAMPhase_of_halts hPrH res (S.hLiftSupp.1 _ hRes)
              rcases res with ⟨outBits, snap'⟩; rcases outBits with _ | ⟨hd, tl⟩
              · obtain ⟨hL, hEnc, hInv'⟩ := hPostPr
                exact ih _ (hNextShort _ (shortAnsAt_of_pair_encode_append hL (by rw [List.append_nil]; exact hEnc))) fuel₁' snap' (by omega) hInv'
              · cases hd
                · obtain ⟨hL, hEnc, hInv'⟩ := hPostPr
                  exact ih _ (hNextShort _ (shortAnsAt_of_pair_encode_append hL hEnc)) fuel₁' snap' (by omega) hInv'
                · obtain ⟨hResH, hResC, _⟩ := hPostPr
                  refine allGameQueriesShortWhere_bind
                    (S.hLiftSupp.2 (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hResH hResC)) fun rRes hrRes => ?_
                  obtain ⟨hRL, hREnc, hInvPost⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hResH rRes (S.hLiftSupp.1 _ hrRes)
                  have hSh := shortAnsAt_of_pair_encode_append hRL hREnc
                  cases shared
                  · exact hPostLoop _ (hNextShort _ hSh) qFuel₂ rRes.2 hInvPost
                  · exact hPostLoop _ (hNextShort _ hSh) fuel₁' rRes.2 (hMono rfl (by have := hShEq rfl; omega) le_rfl hInvPost)
  obtain ⟨hIH, hIC, _⟩ := S.hInit x_out
  cases shared <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, ambEval2, ambEval2Shared]
    refine allGameQueriesShortWhere_bind
      (S.hLiftSupp.2 (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hIH hIC)) fun res hRes => ?_
    obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hIH res (S.hLiftSupp.1 _ hRes)
    exact hPreLoop _ (sub.hShort _) qFuel₁ res.2 le_rfl hInv₀)

/-- Child `K_halt` continuation supplied to `sub.exec` by `step2AdvSub` on `Mode2State R.r × σ_ext`. -/
private def step2SubKHalt (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (ansG_out : G_out.Domain → ℕ) (w : ℕ) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool) {σ_ext β : Type}
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β)
    (b : Bool) (st : Mode2State R.r × σ_ext) : OCompAns spec_out ansOut β :=
  match st.1 with
  | .pre _ snap =>
      foldSub AE.PE.simPrim stepGame
        (fun (_, snap') st₁ =>
          foldSub AE.PE.simPrim stepGame (fun (outBits, _) st₂ => K_halt (ws.cOut.decodeOut outBits) st₂)
            (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
              (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap'
                (ws.cAOut.encode b ++ ws.cIn₂.encode ()))) st₁)
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.chDoneP R.tCD snap (ws.cAOut.encode b))) st.2
  | .post _ snap =>
      foldSub AE.PE.simPrim stepGame (fun (outBits, _) st₁ => K_halt (ws.cOut.decodeOut outBits) st₁)
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap
            (ws.cAOut.encode b ++ ws.cIn₂.encode ()))) st.2

/-- Child `stepGame` CPS handler supplied to `sub.exec` by `step2AdvSub` / `step2AdvSubShared`
on `Mode2State R.r × σ_ext` (`sharedFuel = true` transitions to `.post fuel₁'` on pause). -/
private def step2SubStepGameG (sharedFuel : Bool)
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (ansG_in : G_in.Domain → ℕ) (ansG_out : G_out.Domain → ℕ) (w : ℕ) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (qFuel₂ : ℕ) {σ_ext β : Type}
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β)
    (gq : G_in.Domain) (st : Mode2State R.r × σ_ext)
    (K_sub : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } → (Mode2State R.r × σ_ext) →
      OCompAns spec_out ansOut β) : OCompAns spec_out ansOut β :=
  match st.1 with
  | .pre 0 snap => step2SubKHalt AE ansG_out w R ws stepGame K_halt ws.cAOut.defaultVal (.pre 0 snap, st.2)
  | .pre (fuel₁' + 1) snap =>
      foldSub AE.PE.simPrim stepGame
        (fun (outBits, snap') st₁ => match outBits with
          | true :: _ => foldSub AE.PE.simPrim stepGame
              (fun (respBits, snap₁) st₂ =>
                if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                  K_sub ⟨ws.game.decR gq respBits, hSh⟩ (.post (if sharedFuel then fuel₁' else qFuel₂) snap₁, st₂)
                else K_halt false st₂)
              (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
                (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.resumeP R.tRes snap' (ws.cIn₂.encode ()))) st₁
          | false :: respBits =>
              if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                K_sub ⟨ws.game.decR gq respBits, hSh⟩ (.pre fuel₁' snap', st₁)
              else K_halt false st₁
          | [] =>
              if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq []) then
                K_sub ⟨ws.game.decR gq [], hSh⟩ (.pre fuel₁' snap', st₁)
              else K_halt false st₁)
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game gq) snap (ws.game.encQ gq))) st.2
  | .post 0 snap => step2SubKHalt AE ansG_out w R ws stepGame K_halt ws.cAOut.defaultVal (.post 0 snap, st.2)
  | .post (fuel₂' + 1) snap =>
      foldSub AE.PE.simPrim stepGame
        (fun (outBits, snap') st₁ =>
          if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq outBits) then
            K_sub ⟨ws.game.decR gq outBits, hSh⟩ (.post fuel₂' snap', st₁)
          else K_halt false st₁)
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK ws.game gq) snap (ws.game.encQ gq))) st.2

/-- **Monad-Associativity Decomposition of `foldSub` on `ambEval2`:**
unfolds `foldSub AE.simAmb stepGame K_halt (simulateQ restrictAnsAt (ambEval2 ...))` into `R.initP`
followed by `foldSub AE.simAmb step2SubStepGame step2SubKHalt` on `sub.comp`! -/
private theorem foldSub_ambEval2_eq_core (shared : Bool)
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (hShEq : shared = true → qFuel₁ = qFuel₂)
    (hMono : shared = true → ∀ {f₁ f₂ : ℕ} {snap : RAMSnapshot R.r}, f₁ ≤ f₂ → f₂ ≤ qFuel₂ → InvPost f₂ snap → InvPost f₁ snap)
    {σ_ext β : Type} (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β) (x_out : outIn) (st₀ : σ_ext) :
    foldSub AE.simAmb stepGame K_halt
        (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
          (if shared then ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁
           else ambEval2 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁ qFuel₂)) st₀ =
      foldSub AE.PE.simPrim stepGame
        (fun (aBits, snap₀) st₁ =>
          foldSub AE.simAmb
            (step2SubStepGameG shared AE ansG_in ansG_out w R ws qFuel₂ stepGame K_halt)
            (step2SubKHalt AE ansG_out w R ws stepGame K_halt)
            (SimAns (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in) (sub.comp (ws.cAIn.decodeOut aBits)))
            (.pre qFuel₁ snap₀, st₁))
        (SimAns (Prim + G_out) (ansBudgetSum bPrim ansG_out)
          (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (ws.cIn₁.encode (toIn x_out)))) st₀ := by
  let subSG := step2SubStepGameG shared AE ansG_in ansG_out w R ws qFuel₂ stepGame K_halt
  let subKH := step2SubKHalt AE ansG_out w R ws stepGame K_halt
  have hFinEq : ∀ (snap : RAMSnapshot R.r) (b : Bool) (st : σ_ext),
      foldSub AE.simAmb stepGame K_halt (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
        (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap))) st = subKH b (.post 0 snap, st) := by
    intro snap b st; unfold ambPostCont; rw [simulateQ_bind, foldSub_bind, AE.foldSub_liftComp]
    dsimp only [subKH, step2SubKHalt]
    exact foldSub_congr_support _ _ _ _ _ _ fun ⟨_, _⟩ _ _ => by simp [foldSub]
  have hPost := fun oa hOA fuel₂ snap hInv st =>
    foldSub_ambHandleLoop_eq AE (w := w) (Q_step := Q_post.qTotal) (S_sp := bankSz w)
      R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
      (ambPostCont AE.liftComp R w RAMMacros.none ws) (fun f sn s => (.post f sn, s))
      stepGame K_halt subSG subKH InvPost (fun _ sn b s => hFinEq sn b s)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun f' sn hI gq hP hL => (S.hPost f' sn hI gq hP hL).1) oa hOA fuel₂ snap hInv st
  have hDoneEq : ∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r) (b : Bool) (f₂ : ℕ) (st : σ_ext),
      foldSub AE.simAmb stepGame K_halt (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
          ((AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.chDoneP R.tCD snap
              (ws.cAOut.encode b)) >>= fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>=
            ambStage2Cont AE.liftComp R w RAMMacros.none ws f₂)) st =
      subKH b (.pre fuel₁ snap, st) := by
    intro fuel₁ snap b f₂ st; rw [bind_assoc, simulateQ_bind, foldSub_bind, AE.foldSub_liftComp]
    dsimp only [subKH, step2SubKHalt]
    exact foldSub_congr_support _ _ _ _ _ _ fun ⟨_, snap'⟩ _ st₁ => by simp only [pure_bind, ambStage2Cont]; exact hFinEq snap' b st₁
  have hPre : ∀ (oa : OComp (Prim_amb + G_in) Bool), AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      ∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), fuel₁ ≤ qFuel₁ → InvPre fuel₁ snap → ∀ (st : σ_ext),
        foldSub AE.simAmb stepGame K_halt (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
            (ambStage1Run shared AE.liftComp R w ws oa fuel₁ qFuel₂ snap)) st =
        foldSub AE.simAmb subSG subKH (SimAns (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in) oa) (.pre fuel₁ snap, st) := by
    intro oa hOA; induction oa with
    | pure b =>
        intro fuel₁ snap _ _ st; cases shared
        · exact hDoneEq fuel₁ snap b qFuel₂ st
        · change foldSub AE.simAmb stepGame K_halt (SimAns _ _ ((AE.liftComp G_out _ >>= _) >>= _)) st = _
          rw [bind_assoc]; simpa [bind_assoc] using hDoneEq fuel₁ snap b fuel₁ st
    | queryBind q mx ih =>
        intro fuel₁ snap hFLe hInv st; rcases q with u | (pa | gq)
        · cases shared <;> (
            change foldSub _ _ _ (SimAns _ _ ((LOQ (Prim_amb + G_out) (.inl u) >>= _) >>= _)) st =
              foldSub _ _ _ (SimAns _ _ (LOQ (Prim_amb + G_in) (.inl u) >>= mx)) _
            rw [bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
            dsimp only [restrictAnsAt]
            exact bind_congr fun r => ih r (hOA r) fuel₁ snap hFLe hInv st)
        · cases shared <;> (
            change foldSub _ _ _ (SimAns _ _ ((LOQ (Prim_amb + G_out) (.inr (.inl pa)) >>= _) >>= _)) st =
              foldSub _ _ _ (SimAns _ _ (LOQ (Prim_amb + G_in) (.inr (.inl pa)) >>= mx)) _
            rw [bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
            dsimp only [restrictAnsAt]
            simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
            exact bind_congr fun ans => ih ans.1 (hOA ans.1 ans.2) fuel₁ snap hFLe hInv st)
        · obtain ⟨hGQPred, hGQLen, hNextShort⟩ := hOA
          change _ = foldSub _ _ _ (SimAns _ _ (LOQ (Prim_amb + G_in) (.inr (.inr gq)) >>= mx)) _
          conv_rhs => rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
          simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
          change _ = subSG gq (.pre fuel₁ snap, st) fun ans st' => foldSub AE.simAmb subSG subKH (SimAns _ _ (mx ans.1)) st'
          cases fuel₁ with
          | zero =>
              cases shared
              · exact hDoneEq 0 snap ws.cAOut.defaultVal qFuel₂ st
              · change foldSub AE.simAmb stepGame K_halt (SimAns _ _ ((AE.liftComp G_out _ >>= _) >>= _)) st = _
                have h := hDoneEq 0 snap ws.cAOut.defaultVal 0 st
                simp only [bind_assoc, pure_bind] at h ⊢; exact h
          | succ fuel₁' =>
              obtain ⟨hPrH, _⟩ := S.hPre fuel₁' snap hInv gq hGQPred hGQLen
              rw [ambStage1LoopG_step_bind_eq shared AE.liftComp R w ws gq mx fuel₁' qFuel₂ snap,
                simulateQ_bind, foldSub_bind, AE.foldSub_liftComp]
              dsimp only [subSG, step2SubStepGameG]
              refine foldSub_congr_support _ _ _ _ _ _ fun ⟨outBits, snap'⟩ hSupp st₁ => ?_
              have hPostPr := support_restrictAnsAt_evalRAMPhase_of_halts hPrH (outBits, snap') hSupp
              rcases outBits with _ | ⟨hd, tl⟩
              · obtain ⟨hL, hEnc, hInv'⟩ := hPostPr
                have hSh := shortAnsAt_of_pair_encode_append hL (by rw [List.append_nil]; exact hEnc)
                simp only [hSh, ↓reduceDIte]
                exact ih _ (hNextShort _ hSh) fuel₁' snap' (by omega) hInv' st₁
              · cases hd
                · obtain ⟨hL, hEnc, hInv'⟩ := hPostPr
                  have hSh := shortAnsAt_of_pair_encode_append hL hEnc
                  simp only [hSh, ↓reduceDIte]
                  exact ih _ (hNextShort _ hSh) fuel₁' snap' (by omega) hInv' st₁
                · obtain ⟨hResH, _⟩ := hPostPr
                  dsimp only [ambStage2Cont]
                  rw [simulateQ_bind, foldSub_bind, AE.foldSub_liftComp]
                  refine foldSub_congr_support _ _ _ _ _ _ fun ⟨respBits, snap₁⟩ hSuppR st₂ => ?_
                  obtain ⟨hRL, hREnc, hInvPost⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hResH (respBits, snap₁) hSuppR
                  have hSh := shortAnsAt_of_pair_encode_append hRL hREnc
                  simp only [hSh, ↓reduceDIte]
                  cases shared
                  · exact hPost _ (hNextShort _ hSh) qFuel₂ snap₁ hInvPost st₂
                  · exact hPost _ (hNextShort _ hSh) fuel₁' snap₁ (hMono rfl (by have := hShEq rfl; omega) le_rfl hInvPost) st₂
  cases shared <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, ambEval2, ambEval2Shared]
    rw [simulateQ_bind, foldSub_bind, AE.foldSub_liftComp]
    obtain ⟨hIH, _⟩ := S.hInit x_out
    refine foldSub_congr_support _ _ _ _ _ _ fun ⟨aBits, snap₀⟩ hSupp st₁ => ?_
    obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hIH (aBits, snap₀) hSupp
    exact hPre _ (sub.hShort _) qFuel₁ snap₀ le_rfl hInv₀ st₁)

end Step2LogicHelpers

/-! ### `step2MkCode` Layout, Structural Certificates, Finish Helpers, & `step2AdvSub` -/

@[expose] def step2PhaseDispPCs {r_A : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode)
    (basePC : ℕ) : List ℕ :=
  let initUnitOff := subCodeLen + 4 + stageInCodeLen w inMode
  let handleEntryOff := initUnitOff + stageUnitLen2 r_A j hr₀ R.initP + passAInCodeLen paMode + 1
  let preUnitOff := handleEntryOff + 42
  let resUnitOff := preUnitOff + stageUnitLen2 r_A j hr₀ R.handlePreP + 37
  let postUnitOff := resUnitOff + stageUnitLen2 r_A j hr₀ R.resumeP + 41
  let cdUnitOff := postUnitOff + stageUnitLen2 r_A j hr₀ R.handlePostP + 15
  let finUnitOff := cdUnitOff + stageUnitLen2 r_A j hr₀ R.chDoneP + 4
  [ relocCallDispPC2 (basePC + initUnitOff) R.initP,
    relocCallDispPC2 (basePC + preUnitOff) R.handlePreP,
    relocCallDispPC2 (basePC + resUnitOff) R.resumeP,
    relocCallDispPC2 (basePC + postUnitOff) R.handlePostP,
    relocCallDispPC2 (basePC + cdUnitOff) R.chDoneP,
    relocCallDispPC2 (basePC + finUnitOff) R.finishP ]

@[simp] theorem step2PhaseDispPCs_length {r_A : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode)
    (basePC : ℕ) :
    (step2PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC).length = 6 := rfl

@[expose] def step2RawBridgeOff (r_A : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode) : ℕ :=
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let uPre  := stageUnitLen2 r_A j hr₀ R.handlePreP
  let uRes  := stageUnitLen2 r_A j hr₀ R.resumeP
  let uPost := stageUnitLen2 r_A j hr₀ R.handlePostP
  let uCD   := stageUnitLen2 r_A j hr₀ R.chDoneP
  let uFin  := stageUnitLen2 r_A j hr₀ R.finishP
  subCodeLen + 4 + stageInCodeLen w inMode + uInit + passAInCodeLen paMode + 1 +
    42 + uPre + 34 + 3 + uRes + 41 + uPost + 15 + uCD + 4 + uFin + 36

@[expose] def step2CodeLen (r_A : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode) : ℕ :=
  step2RawBridgeOff r_A j R hr₀ subCodeLen w inMode paMode + 164

/-- Complete linked stage-`j` code block for a 2-stage `TwoStageRAMTransducer` around child `sub`,
parametric in `sharedFuel` (`false` decrements `sFuel2 j` in Stage 2; `true` shares `sFuel1 j`). -/
@[expose] def step2MkCodeG (sharedFuel : Bool) {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel₁ qFuel₂ : ℕ)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) : CProg r_A :=
  let entryOff := subCodeLen
  let initUnitOff := entryOff + 4 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let preUnitOff := handleEntryOff + 42
  let uPre := stageUnitLen2 r_A j hr₀ R.handlePreP
  let preExitOff := preUnitOff + uPre
  let resEntryOff := preExitOff + 34
  let resUnitOff := resEntryOff + 3
  let uRes := stageUnitLen2 r_A j hr₀ R.resumeP
  let postEntryOff := resUnitOff + uRes
  let postUnitOff := postEntryOff + 41
  let uPost := stageUnitLen2 r_A j hr₀ R.handlePostP
  let childHaltOff := postUnitOff + uPost
  let fuelZeroPreOff := childHaltOff + 7
  let fuelZeroPostOff := childHaltOff + 9
  let loadCDOff := childHaltOff + 11
  let cdUnitOff := loadCDOff + 4
  let uCD := stageUnitLen2 r_A j hr₀ R.chDoneP
  let loadFinOff := cdUnitOff + uCD
  let finUnitOff := loadFinOff + 4
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP
  let initRouterOff := finUnitOff + uFin
  let preRouterOff := initRouterOff + 6
  let resRouterOff := preRouterOff + 6
  let postRouterOff := resRouterOff + 6
  let cdRouterOff := postRouterOff + 6
  let finRouterOff := cdRouterOff + 6
  let rawBridgeOff := finRouterOff + 6
  let phaseDispPCs := step2PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC
  let postFuelReg := if sharedFuel then sFuel1 j else sFuel2 j
  subMkCode basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC ++
  ( [ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂,
      .const (sMode j) 0, .const (sBank j) (stageBank w j) ] ++
    stageInCode w slotWords j.val (stageBank w j) (basePC + entryOff + 4) inMode ) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + initUnitOff) (basePC + initRouterOff) (basePC + passAOff) faultPC R.initP ++
  ( passAInCode w slotWords j.val (basePC + passAOff) paMode ++ [ .jump (basePC + subEntryOff) ] ) ++
  ( [ .branch (.eq (sMode j) regOne) (basePC + postEntryOff),
      .branch (.eq (sFuel1 j) regZero) (basePC + fuelZeroPreOff),
      .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
    loadGQWordsAtStageBankCode w j (basePC + handleEntryOff + 3) ) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + preUnitOff) (basePC + preRouterOff) (basePC + preExitOff) faultPC R.handlePreP ++
  preExitCode w slotWords j (basePC + preExitOff) (basePC + subQRetOff) (basePC + resEntryOff) ++
  ( [ .const (sMode j) 1 ] ++ loadEmptyAtStageBankCode w j ) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + resUnitOff) (basePC + resRouterOff) (basePC + subQRetOff) faultPC R.resumeP ++
  ( [ .branch (.eq postFuelReg regZero) (basePC + fuelZeroPostOff),
      .bin .sub postFuelReg postFuelReg regOne ] ++
    loadGQWordsAtStageBankCode w j (basePC + postEntryOff + 2) ) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + postUnitOff) (basePC + postRouterOff) (basePC + subQRetOff) faultPC R.handlePostP ++
  ( extractBoolBitCode (sBit j) (basePC + childHaltOff) ++
    [ .branch (.eq (sMode j) regOne) (basePC + loadFinOff), .jump (basePC + loadCDOff),
      .const (sBit j) 0, .jump (basePC + loadCDOff),
      .const (sBit j) 0, .jump (basePC + loadFinOff) ] ++
    loadBoolForStageCode w j ) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + cdUnitOff) (basePC + cdRouterOff) (basePC + loadFinOff) faultPC R.chDoneP ++
  loadBoolForStageCode w j ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + finUnitOff) (basePC + finRouterOff) hDonePC faultPC R.finishP ++
  ( stagePhaseRouterCode j 0 (subNumCallers + 0) midPrimPC (basePC + rawBridgeOff) ++
    stagePhaseRouterCode j 1 (subNumCallers + 1) midPrimPC (basePC + rawBridgeOff) ++
    stagePhaseRouterCode j 2 (subNumCallers + 2) midPrimPC (basePC + rawBridgeOff) ++
    stagePhaseRouterCode j 3 (subNumCallers + 3) midPrimPC (basePC + rawBridgeOff) ++
    stagePhaseRouterCode j 4 (subNumCallers + 4) midPrimPC (basePC + rawBridgeOff) ++
    stagePhaseRouterCode j 5 (subNumCallers + 5) midPrimPC (basePC + rawBridgeOff) ) ++
  stageRawQBridgeAndRetCode w slotWords j (basePC + rawBridgeOff) qUpPC phaseDispPCs faultPC

@[expose] def step2MkCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel₁ qFuel₂ : ℕ)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) : CProg r_A :=
  step2MkCodeG false w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
    R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC hDonePC midPrimPC faultPC

theorem step2MkCodeG_length (sharedFuel : Bool) {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel₁ qFuel₂ : ℕ)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    (step2MkCodeG sharedFuel w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
      R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC hDonePC midPrimPC faultPC).length =
      step2CodeLen r_A j R hr₀ subCodeLen w inMode paMode := by
  dsimp only [step2MkCodeG, step2CodeLen, step2RawBridgeOff]
  simp only [List.length_append, hSubLen, stageInCode_length, relocCallUnit2_stage_length,
    passAInCode_length, loadGQWordsAtStageBankCode_length, preExitCode_length,
    loadEmptyAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length,
    stagePhaseRouterCode_length, stageRawQBridgeAndRetCode_length, step2PhaseDispPCs_length,
    List.length_cons, List.length_nil]
  omega

theorem step2PhaseDispPCs_bounds {r_A : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w : ℕ) (inMode : StageInMode) (paMode : PassAInMode)
    (basePC : ℕ) :
    ∀ t ∈ step2PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC,
      basePC ≤ t ∧ t ≤ basePC + step2CodeLen r_A j R hr₀ subCodeLen w inMode paMode := by
  intro t ht
  dsimp only [step2PhaseDispPCs, step2CodeLen, step2RawBridgeOff] at ht ⊢
  let o0 := subCodeLen + 4 + stageInCodeLen w inMode
  let o1 := o0 + stageUnitLen2 r_A j hr₀ R.initP + passAInCodeLen paMode + 1 + 42
  let o2 := o1 + stageUnitLen2 r_A j hr₀ R.handlePreP + 37
  let o3 := o2 + stageUnitLen2 r_A j hr₀ R.resumeP + 41
  let o4 := o3 + stageUnitLen2 r_A j hr₀ R.handlePostP + 15
  let o5 := o4 + stageUnitLen2 r_A j hr₀ R.chDoneP + 4
  have b0 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + o0) R.initP
  have b1 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + o1) R.handlePreP
  have b2 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + o2) R.resumeP
  have b3 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + o3) R.handlePostP
  have b4 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + o4) R.chDoneP
  have b5 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + o5) R.finishP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  dsimp only [o0, o1, o2, o3, o4, o5] at b0 b1 b2 b3 b4 b5
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

theorem step2MkCodeG_progAllowed (sharedFuel : Bool) {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (hSubAllow : ∀ (b q h m f : ℕ), tgtOK q → tgtOK h → tgtOK m → tgtOK f →
      (∀ t, b ≤ t → tgtOK t) → (∀ t, 21 ≤ t → tgtOK t) →
      ProgAllowed (CAllow r_A) tgtOK (subMkCode b q h m f))
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel₁ qFuel₂ : ℕ)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hMid : tgtOK midPrimPC) (hFlt : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) (hGe21 : ∀ t, 21 ≤ t → tgtOK t) :
    ProgAllowed (CAllow r_A) tgtOK
      (step2MkCodeG sharedFuel w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC hDonePC midPrimPC faultPC) := by
  have pF1  : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pF2  : isProtectedCapReg (sFuel2 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pMd  : isProtectedCapReg (sMode  (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pBk  : isProtectedCapReg (sBank  (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pBit : isProtectedCapReg (sBit   (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pPF  : isProtectedCapReg (if sharedFuel then sFuel1 (r_A := r_A) j else sFuel2 j) = false := by
    cases sharedFuel <;> simp [pF1, pF2]
  dsimp only [step2MkCodeG]; repeat' (with_reducible apply progAllowed_append)
  · exact hSubAllow _ _ _ _ _ (hGe _ (by omega)) (hGe _ (by omega)) hMid hFlt hGe hGe21
  · simp [ProgAllowed, InstrAllowed, pF1, pF2, pMd, pBk]
  · exact stageInCode_progAllowed _ _ _ _ _ inMode fun t ht1 _ => hGe t (by omega)
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.initP
      (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · exact passAInCode_progAllowed _ _ _ _ paMode fun t ht1 _ => hGe t (by omega)
  · simp [ProgAllowed, InstrAllowed, hGe (basePC + subEntryOff) (by omega)]
  · simp [ProgAllowed, InstrAllowed, pF1]
    exact ⟨hGe _ (by omega), hGe _ (by omega)⟩
  · exact loadGQWordsAtStageBankCode_progAllowed w j _ fun t ht1 _ => hGe t (by omega)
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.handlePreP
      (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · exact preExitCode_progAllowed w slotWords j _ _ _
      (hGe _ (by omega)) (hGe _ (by omega)) (fun t ht1 _ => hGe t (by omega))
  · simp [ProgAllowed, InstrAllowed, pMd]
  · exact loadEmptyAtStageBankCode_progAllowed w j
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.resumeP
      (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · simp [ProgAllowed, InstrAllowed, pPF]; exact hGe _ (by omega)
  · exact loadGQWordsAtStageBankCode_progAllowed w j _ fun t ht1 _ => hGe t (by omega)
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.handlePostP
      (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · exact extractBoolBitCode_progAllowed (sBit j) _ (by simp [pBit]) (hGe _ (by omega))
  · simp [ProgAllowed, InstrAllowed, pBit]
    repeat' (first | apply And.intro | exact hGe _ (by omega))
  · exact loadBoolForStageCode_progAllowed w j
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.chDoneP
      (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · exact loadBoolForStageCode_progAllowed w j
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.finishP
      (hGe _ (by omega)) hHD hFlt (fun t ht => hGe t (by omega))
  · exact stagePhaseRouterCode_progAllowed j 0 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stagePhaseRouterCode_progAllowed j 1 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stagePhaseRouterCode_progAllowed j 2 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stagePhaseRouterCode_progAllowed j 3 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stagePhaseRouterCode_progAllowed j 4 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stagePhaseRouterCode_progAllowed j 5 _ midPrimPC _ hMid (hGe _ (by omega))
  · exact stageRawQBridgeAndRetCode_progAllowed w slotWords j _ qUpPC _ faultPC hQUp hFlt
      (fun t ht => hGe t (step2PhaseDispPCs_bounds j R hr₀ subCodeLen w inMode paMode basePC t ht).1)
      (fun t ht1 _ => hGe t (by omega))

theorem step2MkCodeG_instrBits (sharedFuel : Bool) {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A)
    (hSubEntry : subEntryOff ≤ subCodeLen) (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubCallers : subNumCallers + 6 < immCapC)
    (hSubBits : ∀ b q h m f, b + subCodeLen + 10 < immCapC →
      q < immCapC → h < immCapC → m < immCapC → f < immCapC →
      ((subMkCode b q h m f).map ramInstrBits).sum ≤ subBitsBound)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel₁ qFuel₂ : ℕ)
    (hQF1Small : qFuel₁ < immCapC) (hQF2Small : qFuel₂ < immCapC)
    (hInSmall : StageInSmall w slotWords inMode)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + step2CodeLen r_A j R hr₀ subCodeLen w inMode paMode + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((step2MkCodeG sharedFuel w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC hDonePC midPrimPC faultPC).map
          ramInstrBits).sum ≤
      subBitsBound +
        (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
          ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
        11500 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
          R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
        500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000 := by
  have hj8 := j.isLt; have hBankEnd := stageBank_end_lt_immCap G_geom j
  have hBank : stageBank w j < immCapC := by omega
  have rsF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsF2 : RegSmall (sFuel2 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsMd : RegSmall (sMode (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBk : RegSmall (sBank (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsPF : RegSmall (if sharedFuel then sFuel1 (r_A := r_A) j else sFuel2 j) = true := by
    cases sharedFuel <;> simp [rsF1, rsF2]
  let entryOff := subCodeLen; let initUnitOff := entryOff + 4 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP; let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let preUnitOff := handleEntryOff + 42
  let uPre := stageUnitLen2 r_A j hr₀ R.handlePreP; let preExitOff := preUnitOff + uPre
  let resEntryOff := preExitOff + 34; let resUnitOff := resEntryOff + 3
  let uRes := stageUnitLen2 r_A j hr₀ R.resumeP; let postEntryOff := resUnitOff + uRes
  let postUnitOff := postEntryOff + 41; let uPost := stageUnitLen2 r_A j hr₀ R.handlePostP
  let childHaltOff := postUnitOff + uPost; let fuelZeroPreOff := childHaltOff + 7
  let fuelZeroPostOff := childHaltOff + 9; let loadCDOff := childHaltOff + 11
  let cdUnitOff := loadCDOff + 4; let uCD := stageUnitLen2 r_A j hr₀ R.chDoneP
  let loadFinOff := cdUnitOff + uCD; let finUnitOff := loadFinOff + 4
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP; let initRouterOff := finUnitOff + uFin
  let preRouterOff := initRouterOff + 6; let resRouterOff := preRouterOff + 6
  let postRouterOff := resRouterOff + 6; let cdRouterOff := postRouterOff + 6
  let finRouterOff := cdRouterOff + 6; let rawBridgeOff := finRouterOff + 6
  have hEnd' : basePC + rawBridgeOff + 164 + 10 < immCapC := by
    dsimp only [step2CodeLen, step2RawBridgeOff, rawBridgeOff, finRouterOff, cdRouterOff,
      postRouterOff, resRouterOff, preRouterOff, initRouterOff, uFin, finUnitOff, loadFinOff,
      uCD, cdUnitOff, loadCDOff, fuelZeroPostOff, fuelZeroPreOff, childHaltOff, uPost,
      postUnitOff, postEntryOff, uRes, resUnitOff, resEntryOff, preExitOff, uPre, preUnitOff,
      handleEntryOff, passAOff, uInit, initUnitOff, entryOff] at hEnd ⊢
    omega
  have bLt : ∀ x, x ≤ basePC + rawBridgeOff + 164 + 10 → x < immCapC :=
    fun x hx => lt_of_le_of_lt hx hEnd'
  have hSub := hSubBits basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC
    (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)) hMid hFlt
  have hG1 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .const (sFuel1 (r_A := r_A) j) qFuel₁, .const (sFuel2 j) qFuel₂,
             .const (sMode j) 0, .const (sBank j) (stageBank w j) ])
    (by simp [ProgSmallC, InstrSmallC, rsF1, rsF2, rsMd, rsBk,
          hQF1Small, hQF2Small, cLt_immCapC 0 (by decide), hBank])
    (stageInCode_progSmallC (r_A := r_A) (depth := j.val) (bankBase := stageBank w j)
      (basePC := basePC + entryOff + 4) G_geom (by omega) inMode hBankEnd
      (by rw [stageInCode_length]; exact bLt _ (by omega)) (by cases inMode <;> exact hInSmall)))
  have hUInit := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.initP
    (unitPC := basePC + initUnitOff) (callPC := basePC + initRouterOff)
    (exitPC := basePC + passAOff) (faultPC := faultPC)
    (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG2 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (passAInCode_progSmallC (r_A := r_A) G_geom (d_sub := j.val) (by omega) paMode
      (basePC := basePC + passAOff) (bLt _ (by omega)))
    (p₂ := [.jump (basePC + subEntryOff)]) (by simp [ProgSmallC, InstrSmallC]; exact bLt _ (by omega)))
  have hG3 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (sMode (r_A := r_A) j) regOne) (basePC + postEntryOff),
             .branch (.eq (sFuel1 j) regZero) (basePC + fuelZeroPreOff),
             .bin .sub (sFuel1 j) (sFuel1 j) regOne ])
    (by simp [ProgSmallC, InstrSmallC, rsMd, rsF1, regSmall_sys]
        exact ⟨bLt _ (by omega), bLt _ (by omega)⟩)
    (loadGQWordsAtStageBankCode_progSmallC j (basePC + handleEntryOff + 3) G_geom (bLt _ (by omega))))
  have hUPre := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.handlePreP
    (unitPC := basePC + preUnitOff) (callPC := basePC + preRouterOff)
    (exitPC := basePC + preExitOff) (faultPC := faultPC)
    (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG4 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (preExitCode_progSmallC j (basePC + preExitOff) (basePC + subQRetOff) (basePC + resEntryOff)
      G_geom (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)))
  have hG5 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [.const (sMode (r_A := r_A) j) 1])
    (by simp [ProgSmallC, InstrSmallC, rsMd, cLt_immCapC 1 (by decide)])
    (loadEmptyAtStageBankCode_progSmallC j G_geom))
  have hURes := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.resumeP
    (unitPC := basePC + resUnitOff) (callPC := basePC + resRouterOff)
    (exitPC := basePC + subQRetOff) (faultPC := faultPC)
    (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG6 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (if sharedFuel then sFuel1 (r_A := r_A) j else sFuel2 j) regZero)
               (basePC + fuelZeroPostOff),
             .bin .sub (if sharedFuel then sFuel1 j else sFuel2 j)
               (if sharedFuel then sFuel1 j else sFuel2 j) regOne ])
    (by simp [ProgSmallC, InstrSmallC, rsPF, regSmall_sys]; exact bLt _ (by omega))
    (loadGQWordsAtStageBankCode_progSmallC j (basePC + postEntryOff + 2) G_geom (bLt _ (by omega))))
  have hUPost := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.handlePostP
    (unitPC := basePC + postUnitOff) (callPC := basePC + postRouterOff)
    (exitPC := basePC + subQRetOff) (faultPC := faultPC)
    (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG7 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append (progSmallC_append
    (extractBoolBitCode_progSmallC (r_A := r_A) (sBit j) (basePC + childHaltOff) rsBit
      (bLt _ (by omega)))
    (p₂ := [ .branch (.eq (sMode j) regOne) (basePC + loadFinOff), .jump (basePC + loadCDOff),
             .const (sBit j) 0, .jump (basePC + loadCDOff),
             .const (sBit j) 0, .jump (basePC + loadFinOff) ])
    (by simp [ProgSmallC, InstrSmallC, rsMd, rsBit, regSmall_sys, cLt_immCapC 0 (by decide)]
        repeat' (first | apply And.intro | exact bLt _ (by omega))))
    (loadBoolForStageCode_progSmallC j G_geom))
  have hUCD := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.chDoneP
    (unitPC := basePC + cdUnitOff) (callPC := basePC + cdRouterOff)
    (exitPC := basePC + loadFinOff) (faultPC := faultPC)
    (bLt _ (by omega)) (bLt _ (by omega)) (bLt _ (by omega)) hFlt
  have hG8 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (loadBoolForStageCode_progSmallC j G_geom)
  have hUFin := relocCallUnit2_stage_bits_le r_A j hr₀ G_geom R.finishP
    (unitPC := basePC + finUnitOff) (callPC := basePC + finRouterOff)
    (exitPC := hDonePC) (faultPC := faultPC) (bLt _ (by omega)) (bLt _ (by omega)) hHD hFlt
  have mkR := fun (k : ℕ) (hk : k < 6) => stagePhaseRouterCode_progSmallC (r_A := r_A) j k
    (subNumCallers + k) midPrimPC (basePC + rawBridgeOff) (cLt_immCapC k (by omega))
    (by omega) hMid (bLt _ (by omega))
  have hG9 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
      (mkR 0 (by decide)) (mkR 1 (by decide))) (mkR 2 (by decide))) (mkR 3 (by decide)))
      (mkR 4 (by decide))) (mkR 5 (by decide)))
  have hG10 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (stageRawQBridgeAndRetCode_progSmallC j (basePC + rawBridgeOff) qUpPC
      (step2PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC) faultPC G_geom
      (by rw [step2PhaseDispPCs_length]; exact bLt _ (by omega)) hQUp hFlt
      (by rw [step2PhaseDispPCs_length]; exact cLt_immCapC 6 (by decide))
      fun t ht => lt_of_le_of_lt (step2PhaseDispPCs_bounds j R hr₀ subCodeLen w inMode paMode basePC t ht).2
        (lt_trans (Nat.lt_add_of_pos_right (by decide)) hEnd))
  simp only [List.length_append, stageInCode_length, passAInCode_length,
    loadGQWordsAtStageBankCode_length, preExitCode_length, loadEmptyAtStageBankCode_length,
    extractBoolBitCode_length, loadBoolForStageCode_length, stagePhaseRouterCode_length,
    stageRawQBridgeAndRetCode_length, step2PhaseDispPCs_length,
    List.length_cons, List.length_nil] at hG1 hG2 hG3 hG4 hG5 hG6 hG7 hG8 hG9 hG10
  dsimp only [entryOff, initUnitOff, uInit, passAOff, handleEntryOff, preUnitOff, uPre, preExitOff,
    resEntryOff, resUnitOff, uRes, postEntryOff, postUnitOff, uPost, childHaltOff, fuelZeroPreOff,
    fuelZeroPostOff, loadCDOff, cdUnitOff, uCD, loadFinOff, finUnitOff, uFin, initRouterOff,
    preRouterOff, resRouterOff, postRouterOff, cdRouterOff, finRouterOff, rawBridgeOff] at hSub hG1 hUInit hG2 hG3 hUPre hG4 hG5 hURes hG6 hUPost hG7 hUCD hG8 hUFin hG9 hG10
  unfold step2MkCodeG; dsimp only
  simp only [List.map_append, List.sum_append] at hG1 hG2 hG3 hG4 hG5 hG6 hG7 hG8 hG9 hG10 ⊢; omega

section Step2StepHelpers

variable {ιP ιA ιG ιW ιOut ιT : Type}
  {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
  {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
  [BitCodec G_in.Domain] [BitPair G_in] [BitCodec G_out.Domain] [BitPair G_out]
  [BitCodec spec_out.Domain] [BitPair spec_out]
  {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
  {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
  {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
  {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
  {j : Fin 8} {G_geom : BankGeom w slotWords}
  {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
  {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
  {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
  {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
  {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
  {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
  {InvFin : RAMSnapshot R.r → Prop}

private structure Step2ExecEnv (sharedFuel : Bool)
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    {σ_ext β : Type} {maxTime : ℕ} {p : CProg r_A}
    {Rel_final : Option (List Bool × CCfg r_A) → β → Prop}
    {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → CCfg r_A → Prop}
    {stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β)}
    (E : StageRunEnv AE.PE r_A w slotWords maxTime sub.numCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame)
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β)
    (perPreQ pauseReserve : ℕ) where
  hDonePC : ℕ
  handleEntryPC : ℕ
  preUnitPC : ℕ
  preExitPC : ℕ
  resEntryPC : ℕ
  resUnitPC : ℕ
  postEntryPC : ℕ
  postUnitPC : ℕ
  childHaltPC : ℕ
  fuelZeroPrePC : ℕ
  fuelZeroPostPC : ℕ
  loadCDPC : ℕ
  cdUnitPC : ℕ
  loadFinPC : ℕ
  finUnitPC : ℕ
  preRouterPC : ℕ
  resRouterPC : ℕ
  postRouterPC : ℕ
  cdRouterPC : ℕ
  finRouterPC : ℕ
  subQRetPC : ℕ
  hPhLen : E.phaseDispPCs.length = 6
  hPhDisp1 : E.phaseDispPCs[1]'(by omega) = relocCallDispPC2 preUnitPC R.handlePreP
  hPhDisp2 : E.phaseDispPCs[2]'(by omega) = relocCallDispPC2 resUnitPC R.resumeP
  hPhDisp3 : E.phaseDispPCs[3]'(by omega) = relocCallDispPC2 postUnitPC R.handlePostP
  hPhDisp4 : E.phaseDispPCs[4]'(by omega) = relocCallDispPC2 cdUnitPC R.chDoneP
  hPhDisp5 : E.phaseDispPCs[5]'(by omega) = relocCallDispPC2 finUnitPC R.finishP
  hPreEq : preUnitPC = handleEntryPC + 42
  hResEq : resUnitPC = resEntryPC + 3
  hPostEq : postUnitPC = postEntryPC + 41
  hCDEq : cdUnitPC = loadCDPC + 4
  hFinEq : finUnitPC = loadFinPC + 4
  hpBrMd : p[handleEntryPC]? = some (.branch (.eq (sMode j) regOne) postEntryPC)
  hpBrF1 : p[handleEntryPC + 1]? = some (.branch (.eq (sFuel1 j) regZero) fuelZeroPrePC)
  hpSubF1 : p[handleEntryPC + 2]? = some (.bin .sub (sFuel1 j) (sFuel1 j) regOne)
  pHELoad : ProgAt p (handleEntryPC + 3) (loadGQWordsAtStageBankCode w j (handleEntryPC + 3))
  hpFZPre0 : p[fuelZeroPrePC]? = some (.const (sBit j) 0)
  hpFZPre1 : p[fuelZeroPrePC + 1]? = some (.jump loadCDPC)
  pPreU : ProgAt p preUnitPC
    (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
      preUnitPC preRouterPC preExitPC E.faultPC R.handlePreP)
  pPreEx : ProgAt p preExitPC (preExitCode w slotWords j preExitPC subQRetPC resEntryPC)
  pResE : ProgAt p resEntryPC ([.const (sMode j) 1] ++ loadEmptyAtStageBankCode w j)
  pResU : ProgAt p resUnitPC
    (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
      resUnitPC resRouterPC subQRetPC E.faultPC R.resumeP)
  hpBrF2 : p[postEntryPC]? = some (.branch
    (.eq (if sharedFuel then sFuel1 j else sFuel2 j) regZero) fuelZeroPostPC)
  hpSubF2 : p[postEntryPC + 1]? = some (.bin .sub
    (if sharedFuel then sFuel1 j else sFuel2 j) (if sharedFuel then sFuel1 j else sFuel2 j) regOne)
  pPELoad : ProgAt p (postEntryPC + 2) (loadGQWordsAtStageBankCode w j (postEntryPC + 2))
  hpFZPost0 : p[fuelZeroPostPC]? = some (.const (sBit j) 0)
  hpFZPost1 : p[fuelZeroPostPC + 1]? = some (.jump loadFinPC)
  pPostU : ProgAt p postUnitPC
    (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
      postUnitPC postRouterPC subQRetPC E.faultPC R.handlePostP)
  pCHExtr : ProgAt p childHaltPC (extractBoolBitCode (sBit j) childHaltPC)
  hpCHBr : p[childHaltPC + 5]? = some (.branch (.eq (sMode j) regOne) loadFinPC)
  hpCHJmpCD : p[childHaltPC + 6]? = some (.jump loadCDPC)
  pLoadCD : ProgAt p loadCDPC (loadBoolForStageCode w j)
  pCDU : ProgAt p cdUnitPC
    (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
      cdUnitPC cdRouterPC loadFinPC E.faultPC R.chDoneP)
  pLoadFin : ProgAt p loadFinPC (loadBoolForStageCode w j)
  pFinU : ProgAt p finUnitPC
    (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
      finUnitPC finRouterPC hDonePC E.faultPC R.finishP)
  pR1 : ProgAt p preRouterPC
    (stagePhaseRouterCode j 1 (sub.numCallers + 1)
      (AE.PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC)
  pR2 : ProgAt p resRouterPC
    (stagePhaseRouterCode j 2 (sub.numCallers + 2)
      (AE.PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC)
  pR3 : ProgAt p postRouterPC
    (stagePhaseRouterCode j 3 (sub.numCallers + 3)
      (AE.PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC)
  pR4 : ProgAt p cdRouterPC
    (stagePhaseRouterCode j 4 (sub.numCallers + 4)
      (AE.PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC)
  pR5 : ProgAt p finRouterPC
    (stagePhaseRouterCode j 5 (sub.numCallers + 5)
      (AE.PE.midPrimHubPC (E.dPC + queryDispatchLen mode)) E.rawBridgePC)
  hExit : StageExitOK ansOut clsP w maxTime hDonePC p j Rel_final parentReserve parentInv K_halt
  hPerPreGe : n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPre Q_pre +
    nAns_in + 45 ≤ perPreQ
  hPauseGe : stagePhaseCost w sub.numCallers n_out nAns_out R.tCD Q_cd + 20 ≤ pauseReserve
  hPauseSplit : ∀ fuel₁' : ℕ,
    (if sharedFuel then fuel₁' else qFuel₂) *
      (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post + 25) +
      stagePhaseCost w sub.numCallers n_out nAns_out R.tRes Q_res + 30 ≤
      fuel₁' * perPreQ + pauseReserve
  hSharedEq : sharedFuel = true → qFuel₁ = qFuel₂
  hMonoPost : sharedFuel = true →
    ∀ {f₁ f₂ : ℕ} {snap : RAMSnapshot R.r},
      f₁ ≤ f₂ → f₂ ≤ qFuel₂ → InvPost f₂ snap → InvPost f₁ snap

private def step2ParentReserve {r₀ : ℕ} {σ_ext : Type}
    (perPreQ pauseReserve perPostQ cFin : ℕ) (parentReserve : σ_ext → ℕ) :
    (Mode2State r₀ × σ_ext) → ℕ :=
  fun (ms, st_e) => match ms with
    | .pre fuel₁ _ => fuel₁ * perPreQ + pauseReserve + (cFin + 20) + parentReserve st_e
    | .post fuel₂ _ => fuel₂ * perPostQ + (cFin + 20) + parentReserve st_e

private def step2ParentInvG (sharedFuel : Bool) {r_A : ℕ} (w : ℕ) (j : Fin 8)
    {R : TwoStageRAMTransducer} (hr₀ : R.r ≤ 256) (qFuel₁ qFuel₂ : ℕ)
    (InvPre : ℕ → RAMSnapshot R.r → Prop) (InvPost : ℕ → RAMSnapshot R.r → Prop)
    {σ_ext : Type} (parentInv : σ_ext → CCfg r_A → Prop) :
    (Mode2State R.r × σ_ext) → CCfg r_A → Prop :=
  fun (ms, st_e) c =>
    parentInv st_e c ∧ c.data.regs (sBank j) = stageBank w j ∧
    match ms with
    | .pre fuel₁ snap =>
        fuel₁ ≤ qFuel₁ ∧ RAMDataFits w snap.data ∧ InvPre fuel₁ snap ∧
        c.data.regs (sMode j) = 0 ∧ c.data.regs (sFuel1 j) = fuel₁ ∧ c.data.regs (sFuel2 j) = qFuel₂ ∧
        (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx) ∧
        (∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
    | .post fuel₂ snap =>
        fuel₂ ≤ qFuel₂ ∧ RAMDataFits w snap.data ∧ InvPost fuel₂ snap ∧
        c.data.regs (sMode j) = 1 ∧
        c.data.regs (if sharedFuel then sFuel1 j else sFuel2 j) = fuel₂ ∧
        (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx) ∧
        (∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)

private theorem step2ParentInvG_pres (sharedFuel : Bool) {r_A w slotWords : ℕ}
    (primCls : Fin 4) (j : Fin 8) {R : TwoStageRAMTransducer} (hr₀ : R.r ≤ 256)
    (qFuel₁ qFuel₂ : ℕ) (InvPre : ℕ → RAMSnapshot R.r → Prop) (InvPost : ℕ → RAMSnapshot R.r → Prop)
    {σ_ext : Type} {parentInv : σ_ext → CCfg r_A → Prop}
    (hParentPres : StageParentPres w slotWords primCls j parentInv) :
    ∀ {st : Mode2State R.r × σ_ext} {c₁ c₂ : CCfg r_A},
      step2ParentInvG sharedFuel w j hr₀ qFuel₁ qFuel₂ InvPre InvPost parentInv st c₁ →
      (∀ rg, IsSavedAbove primCls j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      step2ParentInvG sharedFuel w j hr₀ qFuel₁ qFuel₂ InvPre InvPost parentInv st c₂ := by
  intro ⟨ms, st_e⟩ c₁ c₂ ⟨hP1, hBk1, hRest⟩ hR hM
  refine ⟨hParentPres hP1 (fun rg hS => hR rg (isSavedAbove_mono (Nat.le_succ _) hS))
      (fun addr hMA => hM addr (isSavedMemAbove_mono (Nat.le_succ _) hMA)),
    (hR _ (isSavedAbove_stage_fR _ j 8 (by decide))).trans hBk1, ?_⟩
  cases ms with
  | pre fuel₁ snap =>
      obtain ⟨hFLe, hFit, hInv, hMd, hQF1, hQF2, hRg, hBm⟩ := hRest
      exact ⟨hFLe, hFit, hInv, (hR _ (isSavedAbove_stage_fR _ j 2 (by decide))).trans hMd,
        (hR _ (isSavedAbove_stage_fR _ j 0 (by decide))).trans hQF1,
        (hR _ (isSavedAbove_stage_fR _ j 1 (by decide))).trans hQF2,
        fun idx => (hR _ (isSavedAbove_embStage_self _ j hr₀ idx)).trans (hRg idx),
        fun u hu => (hM _ (isSavedMemAbove_stageBank_self j hu)).trans (hBm u hu)⟩
  | post fuel₂ snap =>
      obtain ⟨hFLe, hFit, hInv, hMd, hQF2, hRg, hBm⟩ := hRest
      exact ⟨hFLe, hFit, hInv, (hR _ (isSavedAbove_stage_fR _ j 2 (by decide))).trans hMd,
        (hR _ (by cases sharedFuel; exact isSavedAbove_stage_fR _ j 1 (by decide)
                  exact isSavedAbove_stage_fR _ j 0 (by decide))).trans hQF2,
        fun idx => (hR _ (isSavedAbove_embStage_self _ j hr₀ idx)).trans (hRg idx),
        fun u hu => (hM _ (isSavedMemAbove_stageBank_self j hu)).trans (hBm u hu)⟩

section Step2Runners

variable {sharedFuel : Bool}
  {S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
    outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin}
  {σ_ext β : Type} {maxTime : ℕ} {p : CProg r_A}
  {Rel_final : Option (List Bool × CCfg r_A) → β → Prop}
  {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → CCfg r_A → Prop}
  {stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β)}
  {K_halt : Bool → σ_ext → OCompAns spec_out ansOut β}
  {perPreQ pauseReserve : ℕ}

/-- Shared pre-pause tail helper from `W.loadCDPC`: executes `loadBoolForStageCode` + `R.chDoneP`
(`phIdx = 4`, preserving `sBit j`) followed by `stage_fin_from_loadFin` (`phIdx = 5`). -/
private theorem step2_cd_and_fin
    {E : StageRunEnv AE.PE r_A w slotWords maxTime sub.numCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame}
    (W : Step2ExecEnv sharedFuel S E K_halt perPreQ pauseReserve)
    (fuel₁ : ℕ) (snap : RAMSnapshot R.r) (b : Bool) (st : σ_ext)
    (cap0 cap1 : ℕ) (c_cd : CCfg r_A) (hFits : RAMDataFits w snap.data) (hInvPre : InvPre fuel₁ snap)
    (hGCD : GlobalStateInv w c_cd) (hPCD : parentInv st c_cd)
    (hC0CD : c_cd.data.regs (capReg 0) = cap0) (hC1CD : c_cd.data.regs (capReg 1) = cap1)
    (hBankCD : c_cd.data.regs (sBank j) = stageBank w j) (hpcCD : c_cd.pc = W.loadCDPC)
    (hBitCD : c_cd.data.regs (sBit j) = (if b then 1 else 0))
    (hRegsCD : ∀ idx : Fin R.r, c_cd.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hMemCD : ∀ u < bankSz w, c_cd.data.mem (stageBank w j + u) = snap.data.mem u)
    (hTimeCD : c_cd.time + 4 + stagePhaseCost w sub.numCallers n_out nAns_out R.tCD Q_cd +
      4 + stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin + parentReserve st ≤ maxTime) :
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_cd)
      (step2SubKHalt AE ansG_out w R ws stepGame K_halt b (.pre fuel₁ snap, st)) := by
  dsimp only [step2SubKHalt]
  obtain ⟨c_cu, hExLCD, hGCu, hpcCu, hMemInCu, hMemOutCu, _, htCu, hFrCu⟩ :=
    loadBoolForStageCode_exec (spec := spec_out) (maxTime := maxTime) j E.G_geom W.pLoadCD
      snap b c_cd hpcCD hGCD hBitCD hMemCD (by omega)
  rw [hExLCD]
  exact stagePhase_exec_foldQB hr₀ E R.chDoneP (phIdx := 4) (by have := W.hPhLen; omega) W.hPhDisp4
    S.hSitesCD S.hTCDBank S.hwTCD W.pCDU W.pR4
    (fun c => c.data.regs (sBit j) = (if b then 1 else 0)) (fun hB _ _ _ _ _ hBitEq => hBitEq.trans hB)
    (4 + stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin) _
    (fun _ snap' st₁ cap0' cap1' c_lf hFits' hInvF hGLf hPLf hBitLf hC0Lf hC1Lf hBankLf hpcLf
      _ _ _ _ hRegsLf hMemLf hTimeLf _ => by
      have hCertF := S.hFin snap' hInvF b
      have hInEnc : ws.cAOut.encode b ++ ws.cIn₂.encode () = [b] := by
        rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
      rw [hInEnc] at hCertF ⊢
      exact stage_fin_from_loadFin hr₀ E R.finishP (phIdx := 5) (by have := W.hPhLen; omega)
        W.hPhDisp5 W.hFinEq S.hSitesFin S.hTFinBank S.hwTFin W.pLoadFin W.pFinU W.pR5 W.hExit
        ws.cOut.decodeOut S.hOutDec snap' b st₁ cap0' cap1' c_lf hFits' hCertF
        hGLf hPLf hC0Lf hC1Lf hBankLf hpcLf hBitLf hRegsLf hMemLf (by omega))
    hFits (S.hCD fuel₁ snap hInvPre b) hGCu
    (E.hParentPres hPCD (fun rg hS => hFrCu rg (fun h => by subst h; chain_saved_work hS)
        (fun h => by subst h; chain_saved_work hS))
      (fun addr hM => hMemOutCu addr (isSavedMemAbove_not_stageBank j hM)))
    ((hFrCu _ (by stage_ne) (by stage_ne)).trans hBitCD)
    ((hFrCu _ (by stage_ne) (by stage_ne)).trans hC0CD)
    ((hFrCu _ (by stage_ne) (by stage_ne)).trans hC1CD)
    ((hFrCu _ (by stage_ne) (by stage_ne)).trans hBankCD) (by have := W.hCDEq; omega)
    (fun idx => (hFrCu _ (by stage_ne) (by stage_ne)).trans (hRegsCD idx))
    (fun u hu => by rw [S.hAOutEnc b]; exact hMemInCu u hu) (by omega)

/-- Stage-1 (`pre`) child query handler, handling fuel-zero exit, `nil`/`false::tl` return,
and `true::tl` pause-to-resume transition. -/
private theorem step2_sub_preQuery
    {E : StageRunEnv AE.PE r_A w slotWords maxTime sub.numCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame}
    (W : Step2ExecEnv sharedFuel S E K_halt perPreQ pauseReserve)
    (gq : G_in.Domain) (fuel₁ : ℕ) (snap : RAMSnapshot R.r)
    (st_e : σ_ext) (c0 c1 bRem : ℕ) (c_up : CCfg r_A)
    (K_sub : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      (Mode2State R.r × σ_ext) → OCompAns spec_out ansOut β)
    (hGQPred : qPredIn gq) (hGQLen : (BitCodec.encode gq).length ≤ n_in)
    (hGUp : GlobalStateInv w c_up)
    (hPSubUp : step2ParentInvG sharedFuel w j hr₀ qFuel₁ qFuel₂ InvPre InvPost parentInv
      (.pre fuel₁ snap, st_e) c_up)
    (hC0Up : c_up.data.regs (capReg 0) = c0) (hC1Up : c_up.data.regs (capReg 1) = c1)
    (hpcUp : c_up.pc = W.handleEntryPC)
    (hOPUp : c_up.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOLUp : c_up.data.regs regOutLen = (BitCodec.encode gq).length)
    (hUnpUp : unpackWords w c_up.data.mem (upGQSlot w slotWords j.val) (BitCodec.encode gq).length =
      BitCodec.encode gq)
    (hTimeUp : c_up.time + bRem +
      step2ParentReserve perPreQ pauseReserve
        (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post + 25)
        (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin)
        parentReserve (.pre fuel₁ snap, st_e) ≤ maxTime)
    (hSubCont : ∀ ans ansBits st' c0' c1' qP cRet,
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG_in gq → GlobalStateInv w cRet →
      step2ParentInvG sharedFuel w j hr₀ qFuel₁ qFuel₂ InvPre InvPost parentInv st' cRet →
      cRet.data.regs (capReg 0) = c0' → cRet.data.regs (capReg 1) = c1' →
      cRet.pc = W.subQRetPC → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + j.val) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * j.val) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow j.val rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem +
        step2ParentReserve perPreQ pauseReserve
          (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post + 25)
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin)
          parentReserve st' ≤ maxTime →
      cRet.queries = c_up.queries + qP →
      CoupQB clsP Rel_final c0' c1' (SimExec spec_out ansOut w p maxTime cRet) (K_sub ans st')) :
    CoupQB clsP Rel_final c0 c1 (SimExec spec_out ansOut w p maxTime c_up)
      (step2SubStepGameG sharedFuel AE ansG_in ansG_out w R ws qFuel₂ stepGame K_halt gq
        (.pre fuel₁ snap, st_e) K_sub) := by
  have hj8 := j.isLt; have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have h2pow : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
  let cPre := stagePhaseCost w sub.numCallers n_out nAns_out R.tPre Q_pre
  let cRes := stagePhaseCost w sub.numCallers n_out nAns_out R.tRes Q_res
  let cPost := stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post
  let cFin := stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin
  let perPostQ := n_in + 21 * w + cPost + 25
  obtain ⟨hPUp, hBkUp, hFLeUp, hFitsSnap, hInvSnap, hMdUp, hQF1Up, hQF2Up, hRegsUp, hMemUp⟩ := hPSubUp
  dsimp only [step2ParentReserve] at hTimeUp
  let c_he1 := RAMCfg.mk (W.handleEntryPC + 1) c_up.data (c_up.time + 1) c_up.queries c_up.touched
  have hsBrMd : ramExec (spec := spec_out) w p maxTime c_up =
      ramExec (spec := spec_out) w p maxTime c_he1 := by
    simpa [c_he1, hpcUp] using exec_branch_eq_false (spec := spec_out) c_up
      (by rw [hpcUp]; exact W.hpBrMd) (by rw [hMdUp, hGUp.hOne]; decide) (by omega)
  cases fuel₁ with
  | zero =>
      dsimp only [step2SubStepGameG]; have hCDPauseLe := W.hPauseGe
      have hsFZ := stage_fuelZero_jump_exec (spec := spec_out) (w := w) (maxTime := maxTime) j (sFuel1 j)
        (c := c_he1) rfl hQF1Up hGUp.hZero W.hpBrF1 W.hpFZPre0 W.hpFZPre1 (by dsimp [c_he1]; omega)
      obtain ⟨hGCD, hPCD, hC0CD, hC1CD, hBkCD, hBitCD, hRegsCD, hMemCD⟩ :=
        stage_after_setBit0 (parentInv := parentInv) E.hParentPres (pc' := W.loadCDPC) (t' := c_he1.time + 3)
          hGUp hPUp hC0Up hC1Up hBkUp hRegsUp hMemUp
      rw [hsBrMd, hsFZ, S.hAOutDef]
      exact step2_cd_and_fin W 0 snap false st_e c0 c1 _ hFitsSnap hInvSnap hGCD hPCD hC0CD hC1CD hBkCD
        rfl hBitCD hRegsCD hMemCD (by dsimp [c_he1]; omega)
  | succ fuel₁' =>
      dsimp only [step2SubStepGameG]
      have hPerQ : (fuel₁' + 1) * perPreQ = fuel₁' * perPreQ + perPreQ := by nat_ring
      rw [hPerQ] at hTimeUp; have hPerPreGe := W.hPerPreGe
      have hsDec : ramExec (spec := spec_out) w p maxTime c_he1 =
          ramExec (spec := spec_out) w p maxTime
            ⟨W.handleEntryPC + 3, c_up.data.set (sFuel1 j) fuel₁',
              c_up.time + 3, c_up.queries, c_up.touched⟩ := by
        simpa [c_he1, Nat.add_assoc] using stage_fuelSucc_dec_exec (spec := spec_out) (w := w)
          (maxTime := maxTime) (sFuel1 j) (c := c_he1) rfl hQF1Up hGUp.hZero hGUp.hOne
          (by have := S.hQFuel1Fit; unfold Fits at this ⊢; omega)
          W.hpBrF1 W.hpSubF1 (by dsimp [c_he1]; omega)
      have hCertP := S.hPre fuel₁' snap hInvSnap gq hGQPred hGQLen
      rw [S.hGameEnc gq] at hCertP ⊢
      have hTPreLe := stepFuel_le_tStep w R.tPre R.tPreK ws.game gq
      have hCostPreLe : stagePhaseCost w sub.numCallers n_out nAns_out
          (stepFuel w R.tPre R.tPreK ws.game gq) Q_pre ≤ cPre := by dsimp [cPre, stagePhaseCost]; omega
      rw [hsBrMd, hsDec]
      exact stage_dec_loadGQ_execPhase hr₀ E (sFuel1 j) (Or.inl rfl) R.handlePreP (BitCodec.encode gq) snap
        (fun c => c.data.regs (sMode j) = 0 ∧ c.data.regs (sFuel1 j) = fuel₁' ∧ c.data.regs (sFuel2 j) = qFuel₂)
        (fun ⟨h1, h2, h3⟩ hF1 hF2 hMd _ => ⟨hMd.trans h1, hF1.trans h2, hF2.trans h3⟩)
        (phIdx := 1) (by have := W.hPhLen; omega) W.hPhDisp1 (by have := W.hPreEq; omega)
        S.hSitesPre (le_trans hTPreLe S.hTPreBank)
        (lt_of_le_of_lt (by bound_solve) S.hwTPre)
        (by have := S.hFitIn; unfold Fits at this ⊢; omega) (le_trans (wordsFor_mono w hGQLen) S.hSlotIn)
        W.pHELoad W.pPreU W.pR1 hFitsSnap hCertP hGUp hPUp hC0Up hC1Up hBkUp
        hOPUp hOLUp hUnpUp hRegsUp hMemUp
        ⟨by dsimp only [RAMData.set]; rw [Function.update_of_ne (by stage_ne)]; exact hMdUp,
         by simp [RAMData.set],
         by dsimp only [RAMData.set]; rw [Function.update_of_ne (by stage_ne)]; exact hQF2Up⟩
        (postReserve := bRem + fuel₁' * perPreQ + pauseReserve + (cFin + 20) + (nAns_in + 25))
        (by omega) _ fun outBits snap' st₁ c0' c1' c_ex hFits' hPostPr
          hGEx hPEx hSBEx hSMBEx ⟨hMdEx, hQF1Ex, hQF2Ex⟩ hC0Ex hC1Ex hBkEx hpcEx
          ⟨hALEx, hFitOut⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx hQUpLe => by
        rcases outBits with _ | ⟨hd, tl⟩
        · obtain ⟨hL, hEnc, hInv'⟩ := hPostPr
          have hEnc' : BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ [] := by rw [List.append_nil]; exact hEnc
          have hSh := shortAnsAt_of_pair_encode_append hL hEnc'; simp only [hSh, ↓reduceDIte]
          rw [preExitCode_exec_nil (spec := spec_out) (maxTime := maxTime) j W.pPreEx c_ex hpcEx hGEx
            (by simp at hALEx; exact hALEx) (by omega)]
          let cRet := RAMCfg.mk W.subQRetPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
          exact hSubCont ⟨ws.game.decR gq [], hSh⟩ [] (.pre fuel₁' snap', st₁)
            c0' c1' (cRet.queries - c_up.queries) cRet hEnc' hL
            ⟨hGEx.hZero, hGEx.hOne, hGEx.hW, hGEx.hMemFits, hGEx.hTouched, hGEx.hCapsFit⟩
            ⟨E.hParentPres hPEx (fun _ _ => rfl) (fun _ _ => rfl), hBkEx,
              by omega, hFits', hInv', hMdEx, hQF1Ex, hQF2Ex, hRegsEx, hMemEx⟩
            hC0Ex hC1Ex rfl (by dsimp [cRet]; simp at hALEx; exact hALEx)
            (by dsimp [cRet, List.length]; simp [unpackWords])
            (by unfold stageBank at hAPLoEx; exact hAPLoEx) (Or.inl (le_trans hAPHiEx hBankEnd12))
            hSBEx hSMBEx (by dsimp [cRet, step2ParentReserve]; omega) (by dsimp [cRet]; omega)
        · cases hd
          · obtain ⟨hL, hEnc, hInv'⟩ := hPostPr
            have hSh := shortAnsAt_of_pair_encode_append hL hEnc; simp only [hSh, ↓reduceDIte]
            have hTlMax : tl.length ≤ nAns_in := le_trans hL (S.hAnsInLe gq hGQPred hGQLen)
            have hSlotTl : wordsFor w tl.length ≤ slotWords :=
              le_trans (wordsFor_mono w hTlMax) S.hSlotAnsIn
            obtain ⟨cRet, hsFl, hGRet, hpcRet, hAPRet, hALRet, hUnpRet, hMemOutRet, hqRet, htRet, hFrRet⟩ :=
              preExitCode_exec_false (spec := spec_out) (maxTime := maxTime) j tl G_geom W.pPreEx c_ex hpcEx
                hGEx (by simp at hALEx; exact hALEx) (by simp at hFitOut; exact hFitOut)
                hSlotTl (by simp at hAPHiEx; exact hAPHiEx) (by simp at hUnpEx; exact hUnpEx) (by omega)
            have hRawGe := slotBase_ge w slotWords (4 + 3 * j.val)
            have hRawEnd15 := slotBase_end G_geom (s := 4 + 3 * j.val) (by omega)
            rw [hsFl]
            exact hSubCont ⟨ws.game.decR gq tl, hSh⟩ tl (.pre fuel₁' snap', st₁)
              c0' c1' (cRet.queries - c_up.queries) cRet hEnc hL hGRet
              ⟨E.hParentPres hPEx (fun rg hS => hFrRet rg (by savedA_not_mem hS))
                  (fun addr hMA => hMemOutRet addr (isSavedMemAbove_not_slot hMA (by omega) (by omega))),
               (hFrRet _ (by stage_not_mem)).trans hBkEx, by omega, hFits', hInv',
               (hFrRet _ (by stage_not_mem)).trans hMdEx, (hFrRet _ (by stage_not_mem)).trans hQF1Ex,
               (hFrRet _ (by stage_not_mem)).trans hQF2Ex,
               fun idx => (hFrRet _ (by stage_not_mem)).trans (hRegsEx idx),
               fun u hu => (hMemOutRet _ (Or.inl (by unfold sRawQSlot; omega))).trans (hMemEx u hu)⟩
              ((hFrRet _ (by stage_not_mem)).trans hC0Ex) ((hFrRet _ (by stage_not_mem)).trans hC1Ex)
              hpcRet hALRet (by rw [hAPRet]; exact hUnpRet)
              (by rw [hAPRet]; unfold sRawQSlot; have : (4 + j.val) * bankSz w ≤ 14 * bankSz w := by bound_solve
                  omega)
              (Or.inr ⟨by rw [hAPRet]; exact le_rfl, by rw [hAPRet]; unfold sRawQSlot; omega⟩)
              (fun rg hB => (hFrRet rg (by savedB_not_mem hB)).trans (hSBEx rg hB))
              (fun addr hMB => (hMemOutRet addr (Or.inl (isSavedMemBelow_not_slot (by omega) (by omega) hMB))).trans
                (hSMBEx addr hMB))
              (by dsimp [step2ParentReserve]; omega) (by omega)
          · have hPauseSplit := W.hPauseSplit fuel₁'
            obtain ⟨c_re, hsTr, hGRe, hpcRe, hmemRe, hqRe, htRe, hFrRe⟩ :=
              preExitCode_exec_true (spec := spec_out) (maxTime := maxTime) j tl G_geom W.pPreEx c_ex hpcEx
                hGEx (by simp at hALEx; exact hALEx) (by simp at hAPHiEx; exact hAPHiEx)
                (by simp at hUnpEx; exact hUnpEx) (by omega)
            obtain ⟨pSetMd1, pLoadEmp⟩ := ProgAt.split_append W.pResE
            let c_re1 := RAMCfg.mk (W.resEntryPC + 1) (c_re.data.set (sMode j) 1)
              (c_re.time + 1) c_re.queries c_re.touched
            have hsMd1 : ramExec (spec := spec_out) w p maxTime c_re =
                ramExec (spec := spec_out) w p maxTime c_re1 := by
              simpa [c_re1, hpcRe] using exec_const (spec := spec_out) c_re
                (by rw [hpcRe]; exact pSetMd1 0 (by simp)) (by unfold Fits; omega) (by omega)
            obtain ⟨c_ru, hsEmp, hGRu, hpcRu, hMemBankRu, hMemOutRu, hqRu, htRu, hFrRu⟩ :=
              loadEmptyAtStageBankCode_exec (spec := spec_out) (maxTime := maxTime) j G_geom
                (by simpa using pLoadEmp) snap' c_re1 rfl
                (globalStateInv_of_single_fR hGRe rfl rfl (Finset.Subset.refl _))
                (fun u hu => by dsimp [c_re1, RAMData.set]; rw [hmemRe]; exact hMemEx u hu)
                (by dsimp [c_re1]; omega)
            rw [S.hIn2Enc] at hPostPr ⊢
            let pfReg : CReg r_A := if sharedFuel then sFuel1 j else sFuel2 j
            let fInit : ℕ := if sharedFuel then fuel₁' else qFuel₂
            have hPresRe : ∀ rg : CReg r_A, rg ≠ regBank → rg ≠ sMode j → rg ≠ regTmp1 →
                c_ru.data.regs rg = c_ex.data.regs rg := fun rg h1 h2 h3 => by
              rw [hFrRu rg h1]; dsimp only [c_re1, RAMData.set]
              rw [Function.update_of_ne h2]; exact hFrRe rg h3
            let localResInv : CCfg r_A → Prop := fun c =>
              (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_up.data.regs rg) ∧
              (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_up.data.mem addr) ∧
              c.data.regs (sMode j) = 1 ∧ c.data.regs pfReg = fInit
            rw [hsTr, hsMd1, hsEmp]
            exact stagePhase_exec_foldQB hr₀ E R.resumeP (phIdx := 2) (by have := W.hPhLen; omega)
              W.hPhDisp2 S.hSitesRes S.hTResBank S.hwTRes W.pResU W.pR2 localResInv
              (fun ⟨h1, h2, h3, h4⟩ hR hM hF1 hF2 hMd _ =>
                ⟨fun rg hB => (hR rg hB).trans (h1 rg hB), fun addr hMB => (hM addr hMB).trans (h2 addr hMB),
                 hMd.trans h3, by cases sharedFuel; exact hF2.trans h4; exact hF1.trans h4⟩)
              (bRem + fInit * perPostQ + (cFin + 20)) _
              (fun respBits snap₁ st₂ c0_2 c1_2 cRet hFits₁ ⟨hRL, hREnc, hInvPost⟩
                hGRet hPRet ⟨hSBRet, hSMBRet, hMdRet, hQF2Ret⟩ hC0Ret hC1Ret hBkRet hpcRet
                ⟨hALRet, _⟩ hAPLoRet hAPHiRet hUnpRet hRegsRet hMemRet hTimeRet hQLeRet => by
                have hSh := shortAnsAt_of_pair_encode_append hRL hREnc
                simp only [hSh, ↓reduceDIte]
                have hQUpLe' : c_up.queries ≤ cRet.queries := by dsimp [c_re1] at hqRu; omega
                exact hSubCont ⟨ws.game.decR gq respBits, hSh⟩ respBits (.post fInit snap₁, st₂)
                  c0_2 c1_2 (cRet.queries - c_up.queries) cRet hREnc hRL hGRet
                  ⟨hPRet, hBkRet,
                   by
                     cases sharedFuel; exact le_rfl
                     have := W.hSharedEq rfl; dsimp [fInit]; omega,
                   hFits₁,
                   by cases sharedFuel; exact hInvPost
                      cases W.hSharedEq rfl
                      exact W.hMonoPost rfl (by dsimp [fInit]; omega) le_rfl hInvPost,
                   hMdRet, hQF2Ret, hRegsRet, hMemRet⟩
                  hC0Ret hC1Ret hpcRet hALRet hUnpRet (by unfold stageBank at hAPLoRet; exact hAPLoRet)
                  (Or.inl (le_trans hAPHiRet hBankEnd12)) hSBRet hSMBRet
                  (by dsimp [step2ParentReserve, fInit, perPostQ, cPost, cFin] at hTimeRet ⊢; omega) (by omega))
              hFits' hPostPr hGRu
              (E.hParentPres hPEx (fun rg hS => hPresRe rg (fun h => by subst h; chain_saved_work hS)
                  (isSavedAbove_ne_low_fR hS _ (by dsimp [sMode]; omega))
                  (fun h => by subst h; chain_saved_work hS))
                (fun addr hMA => (hMemOutRu addr (isSavedMemAbove_not_stageBank j hMA)).trans
                  (congrFun hmemRe addr)))
              ⟨fun rg hB => (hPresRe rg (isSavedBelow_ne_sys hB (by decide))
                  (isSavedBelow_ne_high_fR hB _ (by dsimp [sMode]; omega) (by dsimp [sMode]; omega))
                  (isSavedBelow_ne_sys hB (by decide))).trans (hSBEx rg hB),
               fun addr hMB => (hMemOutRu addr (isSavedMemBelow_not_stageBank j le_rfl hMB)).trans
                 (by dsimp [c_re1, RAMData.set]; rw [hmemRe]; exact hSMBEx addr hMB),
               (hFrRu _ (by stage_ne)).trans (by simp [c_re1, RAMData.set]),
               by dsimp only [pfReg, fInit]; cases sharedFuel <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · exact (hPresRe _ (by stage_ne) (by stage_ne) (by stage_ne)).trans hQF2Ex
                  · exact (hPresRe _ (by stage_ne) (by stage_ne) (by stage_ne)).trans hQF1Ex⟩
              ((hPresRe _ (by stage_ne) (by stage_ne) (by stage_ne)).trans hC0Ex)
              ((hPresRe _ (by stage_ne) (by stage_ne) (by stage_ne)).trans hC1Ex)
              ((hPresRe _ (by stage_ne) (by stage_ne) (by stage_ne)).trans hBkEx)
              (by have := W.hResEq; dsimp [c_re1] at hpcRu; omega)
              (fun idx => (hPresRe _ (by stage_ne) (by stage_ne) (by stage_ne)).trans (hRegsEx idx))
              hMemBankRu (by dsimp [c_re1, fInit, perPostQ, cPost, cRes, cFin] at htRu hPauseSplit ⊢; omega)

private theorem step2_sub_postQuery
    {E : StageRunEnv AE.PE r_A w slotWords maxTime sub.numCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame}
    (W : Step2ExecEnv sharedFuel S E K_halt perPreQ pauseReserve)
    (gq : G_in.Domain) (fuel₂ : ℕ) (snap : RAMSnapshot R.r)
    (st_e : σ_ext) (c0 c1 bRem : ℕ) (c_up : CCfg r_A)
    (K_sub : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      (Mode2State R.r × σ_ext) → OCompAns spec_out ansOut β)
    (hGQPred : qPredIn gq) (hGQLen : (BitCodec.encode gq).length ≤ n_in)
    (hGUp : GlobalStateInv w c_up)
    (hPSubUp : step2ParentInvG sharedFuel w j hr₀ qFuel₁ qFuel₂ InvPre InvPost parentInv
      (.post fuel₂ snap, st_e) c_up)
    (hC0Up : c_up.data.regs (capReg 0) = c0) (hC1Up : c_up.data.regs (capReg 1) = c1)
    (hpcUp : c_up.pc = W.handleEntryPC)
    (hOPUp : c_up.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOLUp : c_up.data.regs regOutLen = (BitCodec.encode gq).length)
    (hUnpUp : unpackWords w c_up.data.mem (upGQSlot w slotWords j.val) (BitCodec.encode gq).length =
      BitCodec.encode gq)
    (hTimeUp : c_up.time + bRem +
      step2ParentReserve perPreQ pauseReserve
        (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post + 25)
        (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin)
        parentReserve (.post fuel₂ snap, st_e) ≤ maxTime)
    (hSubCont : ∀ ans ansBits st' c0' c1' qP cRet,
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG_in gq → GlobalStateInv w cRet →
      step2ParentInvG sharedFuel w j hr₀ qFuel₁ qFuel₂ InvPre InvPost parentInv st' cRet →
      cRet.data.regs (capReg 0) = c0' → cRet.data.regs (capReg 1) = c1' →
      cRet.pc = W.subQRetPC → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + j.val) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * j.val) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow j.val rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem +
        step2ParentReserve perPreQ pauseReserve
          (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post + 25)
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin)
          parentReserve st' ≤ maxTime →
      cRet.queries = c_up.queries + qP →
      CoupQB clsP Rel_final c0' c1' (SimExec spec_out ansOut w p maxTime cRet) (K_sub ans st')) :
    CoupQB clsP Rel_final c0 c1 (SimExec spec_out ansOut w p maxTime c_up)
      (step2SubStepGameG sharedFuel AE ansG_in ansG_out w R ws qFuel₂ stepGame K_halt gq
        (.post fuel₂ snap, st_e) K_sub) := by
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
  let pfReg : CReg r_A := if sharedFuel then sFuel1 j else sFuel2 j
  let cPost := stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post
  let cFin  := stagePhaseCost w sub.numCallers n_out nAns_out R.tFin  Q_fin
  let perPostQ := n_in + 21 * w + cPost + 25
  obtain ⟨hPUp, hBkUp, hFLeUp, hFitsSnap, hInvSnap, hMdUp, hQF2Up, hRegsUp, hMemUp⟩ := hPSubUp
  dsimp only [step2ParentReserve] at hTimeUp
  let c_pe0 := RAMCfg.mk W.postEntryPC c_up.data (c_up.time + 1) c_up.queries c_up.touched
  have hsBrMd : ramExec (spec := spec_out) w p maxTime c_up =
      ramExec (spec := spec_out) w p maxTime c_pe0 := by
    simpa [c_pe0, hpcUp] using exec_branch_eq_true (spec := spec_out) c_up
      (by rw [hpcUp]; exact W.hpBrMd) (by rw [hMdUp, hGUp.hOne]) (by omega)
  cases fuel₂ with
  | zero =>
      dsimp only [step2SubStepGameG, step2SubKHalt]
      have hsFZ := stage_fuelZero_jump_exec (spec := spec_out) (w := w) (maxTime := maxTime) j pfReg
        (c := c_pe0) rfl hQF2Up hGUp.hZero W.hpBrF2 W.hpFZPost0 W.hpFZPost1 (by dsimp [c_pe0]; omega)
      obtain ⟨hGLf, hPLf, hC0Lf, hC1Lf, hBkLf, hBitLf, hRegsLf, hMemLf⟩ :=
        stage_after_setBit0 (parentInv := parentInv) E.hParentPres (pc' := W.loadFinPC) (t' := c_pe0.time + 3)
          hGUp hPUp hC0Up hC1Up hBkUp hRegsUp hMemUp
      have hCertF := S.hFin snap (S.hPostFin 0 snap hInvSnap) false
      have hInEnc : ws.cAOut.encode false ++ ws.cIn₂.encode () = [false] := by
        rw [S.hAOutEnc false, S.hIn2Enc, List.append_nil]
      rw [hInEnc] at hCertF; rw [hsBrMd, hsFZ, S.hAOutDef, hInEnc]
      exact stage_fin_from_loadFin hr₀ E R.finishP (phIdx := 5) (by have := W.hPhLen; omega)
        W.hPhDisp5 W.hFinEq S.hSitesFin S.hTFinBank S.hwTFin W.pLoadFin W.pFinU W.pR5 W.hExit
        ws.cOut.decodeOut S.hOutDec snap false st_e c0 c1 _ hFitsSnap hCertF
        hGLf hPLf hC0Lf hC1Lf hBkLf rfl hBitLf hRegsLf hMemLf (by dsimp [c_pe0]; omega)
  | succ fuel₂' =>
      dsimp only [step2SubStepGameG]
      have hPerQ : (fuel₂' + 1) * perPostQ = fuel₂' * perPostQ + perPostQ := by nat_ring
      dsimp only [perPostQ, cPost, cFin] at hPerQ ⊢; rw [hPerQ] at hTimeUp
      have hsDecF2 := stage_fuelSucc_dec_exec (spec := spec_out) (w := w) (maxTime := maxTime) pfReg
        (c := c_pe0) rfl hQF2Up hGUp.hZero hGUp.hOne
        (by have := S.hQFuel2Fit; unfold Fits at this ⊢; omega)
        W.hpBrF2 W.hpSubF2 (by dsimp [c_pe0]; omega)
      simp only [c_pe0, Nat.add_assoc] at hsDecF2
      have hCertS := S.hPost fuel₂' snap hInvSnap gq hGQPred hGQLen
      rw [S.hGameEnc gq] at hCertS ⊢
      have hTPostLe := stepFuel_le_tStep w R.tPost R.tPostK ws.game gq
      have hCostPostLe : stagePhaseCost w sub.numCallers n_out nAns_out
          (stepFuel w R.tPost R.tPostK ws.game gq) Q_post ≤ cPost := by dsimp [cPost, stagePhaseCost]; omega
      have hFR : pfReg = sFuel1 j ∨ pfReg = sFuel2 j := by cases sharedFuel <;> simp [pfReg]
      rw [hsBrMd, hsDecF2]
      exact stage_dec_loadGQ_execPhase hr₀ E pfReg hFR R.handlePostP (BitCodec.encode gq) snap
        (fun c => c.data.regs (sMode j) = 1 ∧ c.data.regs pfReg = fuel₂')
        (fun ⟨hMd, hF⟩ hF1 hF2 hM _ =>
          ⟨hM.trans hMd, by cases sharedFuel; exact hF2.trans hF; exact hF1.trans hF⟩)
        (phIdx := 3) (by have := W.hPhLen; omega) W.hPhDisp3 (by have := W.hPostEq; omega)
        S.hSitesPost (le_trans hTPostLe S.hTPostBank)
        (lt_of_le_of_lt (by bound_solve) S.hwTPost)
        (by have := S.hFitIn; unfold Fits at this ⊢; omega) (le_trans (wordsFor_mono w hGQLen) S.hSlotIn)
        W.pPELoad W.pPostU W.pR3
        (postReserve := bRem + step2ParentReserve perPreQ pauseReserve perPostQ cFin
          (fun _ : Unit => 0) (.post fuel₂' snap, ()))
        hFitsSnap hCertS hGUp hPUp hC0Up hC1Up hBkUp hOPUp hOLUp hUnpUp hRegsUp hMemUp
        ⟨by dsimp only [RAMData.set]
            rw [Function.update_of_ne (by rcases hFR with h | h <;> rw [h] <;> stage_ne)]
            exact hMdUp,
         by simp [RAMData.set]⟩
        (by dsimp [step2ParentReserve, perPostQ, cPost, cFin] at hTimeUp hCostPostLe ⊢; omega) _
        fun outBits snap' st' c0' c1' c_ex hFits' ⟨hOutLen, hPairEnc, hInv'⟩
          hGEx hPEx hSBEx hSMBEx ⟨hMdEx, hQF2Ex⟩ hC0Ex hC1Ex hBkEx hpcEx ⟨hALEx, _⟩
          hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx hQUpLe => by
        have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
        simp only [hSh, ↓reduceDIte]
        exact hSubCont ⟨ws.game.decR gq outBits, hSh⟩ outBits (.post fuel₂' snap', st')
          c0' c1' (c_ex.queries - c_up.queries) c_ex hPairEnc hOutLen hGEx
          ⟨hPEx, hBkEx, by omega, hFits', hInv', hMdEx, hQF2Ex, hRegsEx, hMemEx⟩
          hC0Ex hC1Ex hpcEx hALEx hUnpEx (by unfold stageBank at hAPLoEx; exact hAPLoEx)
          (Or.inl (le_trans hAPHiEx hBankEnd12)) hSBEx hSMBEx
          (by dsimp [step2ParentReserve, perPostQ, cPost, cFin] at hTimeEx ⊢; omega) (by omega)

private theorem step2_sub_halt
    {E : StageRunEnv AE.PE r_A w slotWords maxTime sub.numCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame}
    (W : Step2ExecEnv sharedFuel S E K_halt perPreQ pauseReserve)
    (perPostQ : ℕ) (b : Bool) (ms : Mode2State R.r) (st_e : σ_ext)
    (c0 c1 : ℕ) (c_done : CCfg r_A) (hGDone : GlobalStateInv w c_done)
    (hPDoneSub : step2ParentInvG sharedFuel w j hr₀ qFuel₁ qFuel₂ InvPre InvPost parentInv (ms, st_e) c_done)
    (hC0Done : c_done.data.regs (capReg 0) = c0) (hC1Done : c_done.data.regs (capReg 1) = c1)
    (hpcDone : c_done.pc = W.childHaltPC)
    (hIcoDone : ∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
      x < (4 + j.val) * bankSz w ∨
        (slotBase w slotWords (4 + 3 * j.val) ≤ x ∧ x < 15 * bankSz w))
    (hDecDone : decodeOrDefault false
      (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b)
    (hTimeDone : c_done.time +
      step2ParentReserve perPreQ pauseReserve perPostQ
        (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin) parentReserve (ms, st_e) ≤ maxTime) :
    CoupQB clsP Rel_final c0 c1 (SimExec spec_out ansOut w p maxTime c_done)
      (step2SubKHalt AE ansG_out w R ws stepGame K_halt b (ms, st_e)) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hPauseGe := W.hPauseGe
  obtain ⟨hPDone, hBkDone, hRestDone⟩ := hPDoneSub
  obtain ⟨c_eb, hsEB, hpcEB, hBitEB, hFrEB, hmemEB, _, hTcZ, hTcSub, htEB⟩ :=
    extractBoolBitCode_exec (spec := spec_out) (maxTime := maxTime) (regBit := sBit j) hw1
      (by stage_ne) (by stage_ne) (by stage_ne) (by stage_ne)
      W.pCHExtr c_done hpcDone hGDone.hZero hGDone.hOne
      (by cases ms <;> (dsimp only [step2ParentReserve] at hTimeDone; omega))
  rw [hDecDone] at hBitEB
  have hGEB := globalStateInv_after_extractBoolBit hw0 j hGDone hFrEB hmemEB hTcZ hTcSub hIcoDone
  have hPEB : parentInv st_e c_eb :=
    E.hParentPres hPDone (fun rg hS => hFrEB rg (isSavedAbove_ne_low_fR hS _ (by dsimp [sBit]; omega)))
      (fun addr _ => congrFun hmemEB addr)
  cases ms with
  | pre fuel₁ snap₁ =>
      obtain ⟨_, hFits₁, hInv₁, hMd₁, _, _, hRegs₁, hMem₁⟩ := hRestDone
      dsimp only [step2ParentReserve] at hTimeDone
      let c_eb1 := RAMCfg.mk (W.childHaltPC + 6) c_eb.data (c_eb.time + 1) c_eb.queries c_eb.touched
      have hsBrF : ramExec (spec := spec_out) w p maxTime c_eb =
          ramExec (spec := spec_out) w p maxTime c_eb1 := by
        simpa [c_eb1, hpcEB] using exec_branch_eq_false (spec := spec_out) c_eb
          (by rw [hpcEB]; exact W.hpCHBr) (by rw [hFrEB _ (by stage_ne), hMd₁, hGEB.hOne]; decide) (by omega)
      let c_cd := RAMCfg.mk W.loadCDPC c_eb1.data (c_eb1.time + 1) c_eb1.queries c_eb1.touched
      have hsJmpCD := exec_jump (spec := spec_out) (w := w) (maxTime := maxTime) c_eb1 W.hpCHJmpCD
        (by dsimp [c_eb1]; omega)
      rw [hsEB, hsBrF, hsJmpCD]
      exact step2_cd_and_fin W fuel₁ snap₁ b st_e c0 c1 c_cd hFits₁ hInv₁
        ⟨hGEB.hZero, hGEB.hOne, hGEB.hW, hGEB.hMemFits, hGEB.hTouched, hGEB.hCapsFit⟩
        (E.hParentPres hPEB (fun _ _ => rfl) (fun _ _ => rfl))
        ((hFrEB _ (by stage_ne)).trans hC0Done) ((hFrEB _ (by stage_ne)).trans hC1Done)
        ((hFrEB _ (by stage_ne)).trans hBkDone) rfl hBitEB
        (fun idx => (hFrEB _ (by stage_ne)).trans (hRegs₁ idx))
        (fun u hu => by dsimp [c_cd, c_eb1]; rw [hmemEB]; exact hMem₁ u hu) (by dsimp [c_cd, c_eb1]; omega)
  | post fuel₂ snap₁ =>
      obtain ⟨_, hFits₁, hInv₁, hMd₁, _, hRegs₁, hMem₁⟩ := hRestDone
      dsimp only [step2ParentReserve] at hTimeDone; dsimp only [step2SubKHalt]
      let c_lf := RAMCfg.mk W.loadFinPC c_eb.data (c_eb.time + 1) c_eb.queries c_eb.touched
      have hsBrT : ramExec (spec := spec_out) w p maxTime c_eb =
          ramExec (spec := spec_out) w p maxTime c_lf := by
        simpa [c_lf, hpcEB] using exec_branch_eq_true (spec := spec_out) c_eb
          (by rw [hpcEB]; exact W.hpCHBr) (by rw [hFrEB _ (by stage_ne), hMd₁, hGEB.hOne]) (by omega)
      have hCertF := S.hFin snap₁ (S.hPostFin fuel₂ snap₁ hInv₁) b
      have hInEnc : ws.cAOut.encode b ++ ws.cIn₂.encode () = [b] := by
        rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
      rw [hInEnc] at hCertF; rw [hsEB, hsBrT, hInEnc]
      exact stage_fin_from_loadFin hr₀ E R.finishP (phIdx := 5) (by have := W.hPhLen; omega)
        W.hPhDisp5 W.hFinEq S.hSitesFin S.hTFinBank S.hwTFin W.pLoadFin W.pFinU W.pR5 W.hExit
        ws.cOut.decodeOut S.hOutDec snap₁ b st_e c0 c1 c_lf hFits₁ hCertF
        ⟨hGEB.hZero, hGEB.hOne, hGEB.hW, hGEB.hMemFits, hGEB.hTouched, hGEB.hCapsFit⟩
        (E.hParentPres hPEB (fun _ _ => rfl) (fun _ _ => rfl))
        ((hFrEB _ (by stage_ne)).trans hC0Done) ((hFrEB _ (by stage_ne)).trans hC1Done)
        ((hFrEB _ (by stage_ne)).trans hBkDone) rfl hBitEB
        (fun idx => (hFrEB _ (by stage_ne)).trans (hRegs₁ idx))
        (fun u hu => by dsimp [c_lf]; rw [hmemEB]; exact hMem₁ u hu) (by dsimp [c_lf]; omega)

end Step2Runners

end Step2StepHelpers

section Step2AdvSubDefs

variable {ιP ιA ιG ιW ιOut ιT : Type}
  {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
  {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
  [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
  [BitCodec G_in.Domain] [BitPair G_in] [BitCodec G_out.Domain] [BitPair G_out]
  [BitCodec spec_out.Domain] [BitPair spec_out]
  {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
  {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
  {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
  {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}

private theorem step2AdvSubCore_exec (sharedFuel : Bool) (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (hSharedEq : sharedFuel = true → qFuel₁ = qFuel₂)
    (hMonoPost : sharedFuel = true →
      ∀ {f₁ f₂ : ℕ} {snap : RAMSnapshot R.r},
        f₁ ≤ f₂ → f₂ ≤ qFuel₂ → InvPost f₂ snap → InvPost f₁ snap)
    {σ_ext β : Type} {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : CProg r_A} (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((sub.mkRetTargets basePC ++
        step2PhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w inMode paMode basePC) ++ extraRets)
      faultPC p)
    (hCallerFit : Fits w (sub.numCallers + 6 + extraRets.length))
    (hProg : ProgAt p basePC (step2MkCodeG sharedFuel w slotWords j sub.codeLen sub.entryOff sub.qRetOff
      sub.numCallers sub.mkCode R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC hDonePC
      (AE.PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → CCfg r_A → Prop)
    (hParentPres : StageParentPres w slotWords AE.PE.primCls j parentInv)
    (stepGame : StepGFn(G_out, ansG_out, spec_out, ansOut, σ_ext, β))
    (K_halt : Bool → σ_ext → OCompAns spec_out ansOut β)
    (hStepGame : AdvSubStepGameOK ansG_out ansOut clsP w slotWords maxTime
      (basePC + (step2RawBridgeOff r_A j R hr₀ sub.codeLen w inMode paMode + 58)) qUpPC
      n_out qPredOut p j Rel_final parentReserve parentInv stepGame)
    (hExit : AdvSubExitOK ansOut clsP w maxTime hDonePC p j Rel_final parentReserve parentInv K_halt)
    (x_out : outIn) (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : CCfg r_A)
    (hGIn : GlobalStateInv w c_in) (hInitBelow : InitBelow w initP0 (j.val + 1) c_in)
    (hPIn : parentInv st₀ c_in) (hCap0In : c_in.data.regs (capReg 0) = cap0)
    (hCap1In : c_in.data.regs (capReg 1) = cap1) (hpcIn : c_in.pc = basePC + sub.codeLen)
    (hXIn : unpackWords w c_in.data.mem (upGQSlot w slotWords (j.val + 1)) outInLen =
      BitCodec.encode x_out)
    (hTimeIn : c_in.time + (if sharedFuel then
        4 + stageInStepBound w inMode + stagePhaseCost w sub.numCallers n_out nAns_out R.tInit Q_init +
          passAInStepBound paMode + 1 + sub.timeBudget +
          qFuel₁ * (n_in + 21 * w +
            max (stagePhaseCost w sub.numCallers n_out nAns_out R.tPre Q_pre)
                (stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post) + nAns_in + 45) +
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tRes Q_res +
            stagePhaseCost w sub.numCallers n_out nAns_out R.tCD Q_cd + 30) +
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin + 20) + 20
      else
        4 + stageInStepBound w inMode + stagePhaseCost w sub.numCallers n_out nAns_out R.tInit Q_init +
          passAInStepBound paMode + 1 + sub.timeBudget +
          qFuel₁ * (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPre Q_pre +
            nAns_in + 45) +
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tRes Q_res +
            qFuel₂ * (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post + 25) +
            stagePhaseCost w sub.numCallers n_out nAns_out R.tCD Q_cd + 30) +
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin + 20) + 20) +
      parentReserve st₀ ≤ maxTime) :
    CoupQB clsP Rel_final cap0 cap1 (SimExec spec_out ansOut w p maxTime c_in)
      (foldSub AE.simAmb stepGame K_halt (SimAns (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
        (if sharedFuel then
          ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁
        else
          ambEval2 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁ qFuel₂)) st₀) := by
  let cInit := stagePhaseCost w sub.numCallers n_out nAns_out R.tInit Q_init
  let cPre  := stagePhaseCost w sub.numCallers n_out nAns_out R.tPre  Q_pre
  let cRes  := stagePhaseCost w sub.numCallers n_out nAns_out R.tRes  Q_res
  let cPost := stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post
  let cCD   := stagePhaseCost w sub.numCallers n_out nAns_out R.tCD   Q_cd
  let cFin  := stagePhaseCost w sub.numCallers n_out nAns_out R.tFin  Q_fin
  let perPreQ    := n_in + 21 * w + cPre + nAns_in + 45
  let perPostQ   := n_in + 21 * w + cPost + 25
  let perSharedQ := n_in + 21 * w + max cPre cPost + nAns_in + 45
  let perQ1      := if sharedFuel then perSharedQ else perPreQ
  let pauseReserve := if sharedFuel then cRes + cCD + 30 else cRes + qFuel₂ * perPostQ + cCD + 30
  have hTimeIn' : c_in.time + (4 + stageInStepBound w inMode + cInit + passAInStepBound paMode + 1 +
      sub.timeBudget + qFuel₁ * perQ1 + pauseReserve + (cFin + 20) + 20) +
      parentReserve st₀ ≤ maxTime := by cases sharedFuel <;> exact hTimeIn
  let entryOff := sub.codeLen; let initUnitOff := entryOff + 4 + stageInCodeLen w inMode
  let uInit := stageUnitLen2 r_A j hr₀ R.initP; let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + passAInCodeLen paMode + 1
  let preUnitOff := handleEntryOff + 42
  let uPre := stageUnitLen2 r_A j hr₀ R.handlePreP; let preExitOff := preUnitOff + uPre
  let resEntryOff := preExitOff + 34; let resUnitOff := resEntryOff + 3
  let uRes := stageUnitLen2 r_A j hr₀ R.resumeP; let postEntryOff := resUnitOff + uRes
  let postUnitOff := postEntryOff + 41; let uPost := stageUnitLen2 r_A j hr₀ R.handlePostP
  let childHaltOff := postUnitOff + uPost; let fuelZeroPreOff := childHaltOff + 7
  let fuelZeroPostOff := childHaltOff + 9; let loadCDOff := childHaltOff + 11
  let cdUnitOff := loadCDOff + 4; let uCD := stageUnitLen2 r_A j hr₀ R.chDoneP
  let loadFinOff := cdUnitOff + uCD; let finUnitOff := loadFinOff + 4
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP; let initRouterOff := finUnitOff + uFin
  let preRouterOff := initRouterOff + 6; let resRouterOff := preRouterOff + 6
  let postRouterOff := resRouterOff + 6; let cdRouterOff := postRouterOff + 6
  let finRouterOff := cdRouterOff + 6; let rawBridgeOff := finRouterOff + 6
  let phaseDispPCs := step2PhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w inMode paMode basePC
  dsimp only [step2MkCodeG] at hProg
  obtain ⟨h0_15, pRawBr0⟩ := ProgAt.split_append hProg
  obtain ⟨h0_14, pRts⟩ := ProgAt.split_append h0_15
  obtain ⟨h0_13, pFinU0⟩ := ProgAt.split_append h0_14
  obtain ⟨h0_12, pLoadFin0⟩ := ProgAt.split_append h0_13
  obtain ⟨h0_11, pCDU0⟩ := ProgAt.split_append h0_12
  obtain ⟨h0_10, pChildH0⟩ := ProgAt.split_append h0_11
  obtain ⟨h0_9, pPostU0⟩ := ProgAt.split_append h0_10
  obtain ⟨h0_8, pPostE0⟩ := ProgAt.split_append h0_9
  obtain ⟨h0_7, pResU0⟩ := ProgAt.split_append h0_8
  obtain ⟨h0_6, pResE0⟩ := ProgAt.split_append h0_7
  obtain ⟨h0_5, pPreEx0⟩ := ProgAt.split_append h0_6
  obtain ⟨h0_4, pPreU0⟩ := ProgAt.split_append h0_5
  obtain ⟨h0_3, pHandleE0⟩ := ProgAt.split_append h0_4
  obtain ⟨h0_2, pPassA0⟩ := ProgAt.split_append h0_3
  obtain ⟨h0_1, pInitU0⟩ := ProgAt.split_append h0_2
  obtain ⟨pSub, pEntry⟩ := ProgAt.split_append h0_1
  obtain ⟨r0_4, pR50⟩ := ProgAt.split_append pRts; obtain ⟨r0_3, pR40⟩ := ProgAt.split_append r0_4
  obtain ⟨r0_2, pR30⟩ := ProgAt.split_append r0_3; obtain ⟨r0_1, pR20⟩ := ProgAt.split_append r0_2
  obtain ⟨pR00, pR10⟩ := ProgAt.split_append r0_1
  simp only [List.length_append, sub.hCodeLen, stageInCode_length, relocCallUnit2_stage_length,
    passAInCode_length, loadGQWordsAtStageBankCode_length, preExitCode_length,
    loadEmptyAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length,
    stagePhaseRouterCode_length, List.length_cons, List.length_nil]
    at pEntry pInitU0 pPassA0 pHandleE0 pPreU0 pPreEx0 pResE0 pResU0 pPostE0 pPostU0 pChildH0 pCDU0
      pLoadFin0 pFinU0 pR00 pR10 pR20 pR30 pR40 pR50 pRawBr0
  have pInitU := progAt_of_eq pInitU0 (basePC + initUnitOff) (by omega)
  have pPassA := progAt_of_eq pPassA0 (basePC + passAOff) (by omega)
  have pHandleE := progAt_of_eq pHandleE0 (basePC + handleEntryOff) (by omega)
  have pPreU := progAt_of_eq pPreU0 (basePC + preUnitOff) (by omega)
  have pPreEx := progAt_of_eq pPreEx0 (basePC + preExitOff) (by omega)
  have pResE := progAt_of_eq pResE0 (basePC + resEntryOff) (by omega)
  have pResU := progAt_of_eq pResU0 (basePC + resUnitOff) (by omega)
  have pPostE := progAt_of_eq pPostE0 (basePC + postEntryOff) (by omega)
  have pPostU := progAt_of_eq pPostU0 (basePC + postUnitOff) (by omega)
  have pChildH := progAt_of_eq pChildH0 (basePC + childHaltOff) (by omega)
  have pCDU := progAt_of_eq pCDU0 (basePC + cdUnitOff) (by omega)
  have pLoadFin := progAt_of_eq pLoadFin0 (basePC + loadFinOff) (by omega)
  have pFinU := progAt_of_eq pFinU0 (basePC + finUnitOff) (by omega)
  have pR0 := progAt_of_eq pR00 (basePC + initRouterOff) (by omega)
  have pR1 := progAt_of_eq pR10 (basePC + preRouterOff) (by omega)
  have pR2 := progAt_of_eq pR20 (basePC + resRouterOff) (by omega)
  have pR3 := progAt_of_eq pR30 (basePC + postRouterOff) (by omega)
  have pR4 := progAt_of_eq pR40 (basePC + cdRouterOff) (by omega)
  have pR5 := progAt_of_eq pR50 (basePC + finRouterOff) (by omega)
  have pRawBr := progAt_of_eq pRawBr0 (basePC + rawBridgeOff) (by omega)
  let E : StageRunEnv AE.PE r_A w slotWords maxTime sub.numCallers n_out nAns_out qPredOut p j
      σ_ext β Rel_final parentReserve parentInv stepGame :=
    { abortPC, dPC, faultPC, rawBridgePC := basePC + rawBridgeOff, qUpPC, phaseDispPCs,
      subRets := sub.mkRetTargets basePC, extraRets,
      hLawPrim := S.hLawPrim, hLawOut := S.hLawOut, hPE_QB := AE.hPE_QB, G_geom, hMode,
      hSubRetsLen := sub.hRetLen basePC, hPhLe6 := by rw [step2PhaseDispPCs_length],
      H, hCallerFit := by rw [step2PhaseDispPCs_length]; exact hCallerFit,
      hSlotOut := S.hSlotOut, hAnsOutLe := S.hAnsOutLe, hFitTotOut := S.hFitTotOut,
      hBufOut := S.hBufOut, pRawBr, hParentPres,
      hStepGame := stageStepGame_of_advSub (rawBridgePC := basePC + rawBridgeOff) (by
        dsimp [rawBridgeOff, finRouterOff, cdRouterOff, postRouterOff, resRouterOff, preRouterOff,
          initRouterOff, finUnitOff, loadFinOff, cdUnitOff, loadCDOff, fuelZeroPostOff,
          fuelZeroPreOff, childHaltOff, postUnitOff, postEntryOff, resUnitOff, resEntryOff,
          preExitOff, preUnitOff, handleEntryOff, passAOff, initUnitOff, entryOff,
          step2RawBridgeOff]; omega) hStepGame }
  rw [foldSub_ambEval2_eq_core sharedFuel S hSharedEq hMonoPost stepGame K_halt x_out st₀]
  obtain ⟨pSet3, pStgIn⟩ := ProgAt.split_append pEntry
  let bIn : CProg r_A :=
    [ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂,
      .const (sMode j) 0, .const (sBank j) (stageBank w j) ]
  have hsIn := AutoLinkNativeRamExec.ramExec_straight_noMem (spec := spec_out) (maxTime := maxTime)
    (is := bIn) pSet3 hpcIn rfl
    ⟨S.hQFuel1Fit, S.hQFuel2Fit, Nat.two_pow_pos w, stageBank_fits G_geom j, trivial⟩ (by dsimp [bIn]; omega)
  let c_in3 : CCfg r_A :=
    ⟨basePC + entryOff + 4, ⟨(straightData bIn c_in.data).regs, c_in.data.mem⟩,
      c_in.time + 4, c_in.queries, c_in.touched⟩
  have hFrIn3 := straightData_regs_of_not_mem bIn c_in.data
  dsimp only [bIn, straightWrittenRegs] at hFrIn3
  rw [hsIn]
  refine stage_run_init_to_sub (c_in0 := c_in3) (Q_init := Q_init) hr₀ E S.hInitP0Pres R.initP ws.cAIn.decodeOut
    (ws.cIn₁.encode (toIn x_out)) (InvPre qFuel₁)
    (fun c => c.data.regs (sFuel1 j) = qFuel₁ ∧ c.data.regs (sFuel2 j) = qFuel₂ ∧ c.data.regs (sMode j) = 0)
    (fun ⟨h1, h2, h3⟩ hF1 hF2 hMd _ => ⟨hF1.trans h1, hF2.trans h2, hMd.trans h3⟩)
    (by rw [step2PhaseDispPCs_length]; omega) rfl (by dsimp [c_in3]; omega) S.hInFits S.hPassAFits
    S.hSitesInit S.hTInitBank S.hwTInit (by simpa using pStgIn) pInitU pR0 pPassA
    (subReserve := sub.timeBudget + qFuel₁ * perQ1 + pauseReserve + (cFin + 20)) hInitBelow
    (globalStateInv_of_mem_eq hGIn hFrIn3
      (by stage_not_mem) (by stage_not_mem) (by stage_not_mem) (fun _ => by stage_not_mem)
      rfl (Finset.Subset.refl _))
    (hParentPres hPIn (fun rg hS => hFrIn3 rg (by savedA_not_mem hS)) (fun _ _ => rfl))
    ⟨by dsimp only [c_in3, bIn, sBank]; chain_upd,
     by dsimp only [c_in3, bIn, sBank]; chain_upd,
     by dsimp only [c_in3, bIn, sBank]; chain_upd⟩
    (fun rg hB => hFrIn3 rg (by savedB_not_mem hB)) rfl
    ((hFrIn3 _ (by stage_not_mem)).trans hCap0In) ((hFrIn3 _ (by stage_not_mem)).trans hCap1In)
    (by dsimp only [c_in3, bIn, sBank]; chain_upd) rfl
    (fun idx => (hFrIn3 _ (by stage_not_mem)).trans (hInitBelow.2.2 (embStage j hr₀ idx)
      (by dsimp [embStage]; omega) (by have := idx.isLt; dsimp [embStage]; omega)))
    (S.hInSpec x_out c_in hInitBelow hXIn) (by cases paMode <;> exact S.hInit x_out) (by dsimp [c_in3]; omega) _
    fun aBits snap₀ st₁ c0_0 c1_0 c_sub hFits₀ hInv₀ hGSub hInitSub hPSub
      ⟨hQF1Sub, hQF2Sub, hMdSub⟩ hC0Sub hC1Sub hBkSub hpcSub hAUnpSub hRegsSub hMemSub hTimeSub => ?_
  let parentReserve_sub := step2ParentReserve (r₀ := R.r) perQ1 pauseReserve perPostQ cFin parentReserve
  let parentInv_sub := step2ParentInvG sharedFuel w j hr₀ qFuel₁ qFuel₂ InvPre InvPost parentInv
  obtain ⟨pCH01, pLoadCD0⟩ := ProgAt.split_append pChildH
  obtain ⟨pCHExtr, pCHMid⟩ := ProgAt.split_append pCH01
  obtain ⟨pHEBr, pHELoad⟩ := ProgAt.split_append pHandleE
  obtain ⟨pPEBr, pPELoad⟩ := ProgAt.split_append pPostE
  have pLoadCD : ProgAt p (basePC + loadCDOff) (loadBoolForStageCode w j) := by
    rw [show basePC + loadCDOff = basePC + childHaltOff +
      (extractBoolBitCode (r_R := rChain) (r_A := r_A) (sBit j) (basePC + childHaltOff) ++
        ([ .branch (.eq (sMode j) regOne) (basePC + loadFinOff), .jump (basePC + loadCDOff),
           .const (sBit j) 0, .jump (basePC + loadCDOff), .const (sBit j) 0,
           .jump (basePC + loadFinOff) ] : CProg r_A)).length by
      simp [extractBoolBitCode_length, loadCDOff]; omega]
    exact pLoadCD0
  have hMidAt : ∀ (k : ℕ) (hk : k < 6) (pc : ℕ), pc = basePC + childHaltOff + 5 + k →
      p[pc]? = ([ .branch (.eq (sMode j) regOne) (basePC + loadFinOff), .jump (basePC + loadCDOff),
        .const (sBit j) 0, .jump (basePC + loadCDOff), .const (sBit j) 0,
        .jump (basePC + loadFinOff) ] : CProg r_A)[k]? := fun k hk pc hpc => by
    have h0 := pCHMid k (by simpa using hk); rw [extractBoolBitCode_length] at h0
    rw [hpc, h0, List.getElem?_eq_getElem (by simpa using hk)]
  let W : Step2ExecEnv sharedFuel S E K_halt perQ1 pauseReserve :=
    { hDonePC, handleEntryPC := basePC + handleEntryOff, preUnitPC := basePC + preUnitOff,
      preExitPC := basePC + preExitOff, resEntryPC := basePC + resEntryOff,
      resUnitPC := basePC + resUnitOff, postEntryPC := basePC + postEntryOff,
      postUnitPC := basePC + postUnitOff, childHaltPC := basePC + childHaltOff,
      fuelZeroPrePC := basePC + fuelZeroPreOff, fuelZeroPostPC := basePC + fuelZeroPostOff,
      loadCDPC := basePC + loadCDOff, cdUnitPC := basePC + cdUnitOff,
      loadFinPC := basePC + loadFinOff, finUnitPC := basePC + finUnitOff,
      preRouterPC := basePC + preRouterOff, resRouterPC := basePC + resRouterOff,
      postRouterPC := basePC + postRouterOff, cdRouterPC := basePC + cdRouterOff,
      finRouterPC := basePC + finRouterOff, subQRetPC := basePC + sub.qRetOff,
      hPhLen := step2PhaseDispPCs_length .., hPhDisp1 := rfl, hPhDisp2 := rfl,
      hPhDisp3 := rfl, hPhDisp4 := rfl, hPhDisp5 := rfl,
      hPreEq := by dsimp [preUnitOff]; omega, hResEq := by dsimp [resUnitOff]; omega,
      hPostEq := by dsimp [postUnitOff]; omega, hCDEq := by dsimp [cdUnitOff]; omega,
      hFinEq := by dsimp [finUnitOff]; omega,
      hpBrMd := pHEBr 0 (by simp), hpBrF1 := pHEBr 1 (by simp), hpSubF1 := pHEBr 2 (by simp),
      pHELoad := by simpa using pHELoad,
      hpFZPre0 := hMidAt 2 (by decide) _ (by dsimp [fuelZeroPreOff]; omega),
      hpFZPre1 := hMidAt 3 (by decide) _ (by dsimp [fuelZeroPreOff]; omega),
      pPreU, pPreEx, pResE, pResU, hpBrF2 := pPEBr 0 (by simp), hpSubF2 := pPEBr 1 (by simp),
      pPELoad := by simpa using pPELoad,
      hpFZPost0 := hMidAt 4 (by decide) _ (by dsimp [fuelZeroPostOff]; omega),
      hpFZPost1 := hMidAt 5 (by decide) _ (by dsimp [fuelZeroPostOff]; omega),
      pPostU, pCHExtr, hpCHBr := hMidAt 0 (by decide) _ (by clear * -; omega),
      hpCHJmpCD := hMidAt 1 (by decide) _ (by clear * -; omega),
      pLoadCD, pCDU, pLoadFin, pFinU, pR1, pR2, pR3, pR4, pR5,
      hExit := fun b st' c0' c1' c_d h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        hExit b st' c0' c1' 0 c_d h1 h2 h3 h4 h5 h6 h7 h8 h9 (Nat.zero_le _),
      hPerPreGe := by cases sharedFuel <;> dsimp [perQ1, perSharedQ, perPreQ] <;> omega,
      hPauseGe := by cases sharedFuel <;> (dsimp [pauseReserve]; clear * -; omega),
      hPauseSplit := fun fuel₁' => by
        cases sharedFuel
        · dsimp [perQ1, pauseReserve, perPostQ, cPost, cRes, cCD]; omega
        · have hLe : fuel₁' * perPostQ ≤ fuel₁' * perSharedQ := by
            dsimp [perPostQ, perSharedQ]; bound_solve
          dsimp [perQ1, pauseReserve, perPostQ, perSharedQ, cPre, cPost, cRes, cCD] at hLe ⊢
          omega,
      hSharedEq, hMonoPost }
  refine sub.exec hMode (by simpa [List.append_assoc] using H)
    (by rw [List.length_append, step2PhaseDispPCs_length]; unfold Fits at hCallerFit ⊢; omega)
    pSub Rel_final parentReserve_sub parentInv_sub
    (step2ParentInvG_pres sharedFuel AE.PE.primCls j hr₀ qFuel₁ qFuel₂ InvPre InvPost hParentPres)
    (step2SubStepGameG sharedFuel AE ansG_in ansG_out w R ws qFuel₂ stepGame K_halt)
    (step2SubKHalt AE ansG_out w R ws stepGame K_halt)
    (?_) (?_) (ws.cAIn.decodeOut aBits) (.pre qFuel₁ snap₀, st₁) c0_0 c1_0 c_sub
    hGSub hInitSub ⟨hPSub, hBkSub, le_rfl, hFits₀, hInv₀, hMdSub, hQF1Sub, hQF2Sub, hRegsSub, hMemSub⟩
    hC0Sub hC1Sub hpcSub (by rw [S.hSubAInLen]; exact hAUnpSub)
    (by dsimp [parentReserve_sub, step2ParentReserve]; omega)
  · intro gq ⟨ms, st_e⟩ c0 c1 bRem _ c_up K_sub
      hGQPred hGQLen hGUp hPSubUp hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp _ hSubCont
    cases ms with
    | pre fuel₁ snap =>
        exact step2_sub_preQuery W gq fuel₁ snap st_e c0 c1 bRem c_up K_sub hGQPred hGQLen
          hGUp hPSubUp hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp hSubCont
    | post fuel₂ snap =>
        exact step2_sub_postQuery W gq fuel₂ snap st_e c0 c1 bRem c_up K_sub hGQPred hGQLen
          hGUp hPSubUp hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp hSubCont
  · intro b ⟨ms, st_e⟩ c0 c1 _ c_done hGDone hPDoneSub hC0Done hC1Done hpcDone _ hIcoDone hDecDone hTimeDone _
    exact step2_sub_halt W perPostQ b ms st_e c0 c1 c_done hGDone hPDoneSub hC0Done
      hC1Done hpcDone (fun x hx => Or.inl (hIcoDone x hx)) hDecDone hTimeDone

@[expose] def step2AdvSubCore (sharedFuel : Bool) (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (hSharedEq : sharedFuel = true → qFuel₁ = qFuel₂)
    (hMonoPost : sharedFuel = true →
      ∀ {f₁ f₂ : ℕ} {snap : RAMSnapshot R.r},
        f₁ ≤ f₂ → f₂ ≤ qFuel₂ → InvPost f₂ snap → InvPost f₁ snap) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  { aInLen := outInLen
    comp := fun x_out =>
      if sharedFuel then
        ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁
      else
        ambEval2 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁ qFuel₂
    hShort := fun x_out =>
      step2_allGameQueriesShortWhere_core sharedFuel S hSharedEq hMonoPost x_out
    numCallers := sub.numCallers + 6
    mkRetTargets := fun basePC =>
      sub.mkRetTargets basePC ++
        step2PhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w inMode paMode basePC
    hRetLen := fun basePC => by rw [List.length_append, sub.hRetLen, step2PhaseDispPCs_length]
    codeLen := step2CodeLen r_A j R hr₀ sub.codeLen w inMode paMode
    entryOff := sub.codeLen
    qRetOff := step2RawBridgeOff r_A j R hr₀ sub.codeLen w inMode paMode + 58
    hEntryOff := by dsimp [step2CodeLen, step2RawBridgeOff]; omega
    hQRetOff := by dsimp [step2CodeLen, step2RawBridgeOff]; omega
    mkCode := step2MkCodeG sharedFuel w slotWords j sub.codeLen sub.entryOff sub.qRetOff
      sub.numCallers sub.mkCode R hr₀ inMode paMode qFuel₁ qFuel₂
    hCodeLen := step2MkCodeG_length sharedFuel w slotWords j sub.codeLen sub.entryOff sub.qRetOff
      sub.numCallers sub.mkCode sub.hCodeLen R hr₀ inMode paMode qFuel₁ qFuel₂
    hRetBounds := fun basePC t ht => by
      rcases List.mem_append.1 ht with hSub | hPh
      · obtain ⟨h1, h2⟩ := sub.hRetBounds basePC t hSub
        dsimp [step2CodeLen, step2RawBridgeOff]; exact ⟨h1, by omega⟩
      · exact step2PhaseDispPCs_bounds j R hr₀ sub.codeLen w inMode paMode basePC t hPh
    hProgAllowed := fun {tgtOK} basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe hGe21 =>
      step2MkCodeG_progAllowed sharedFuel w slotWords j sub.codeLen sub.entryOff sub.qRetOff
        sub.numCallers sub.mkCode sub.hProgAllowed R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC
        hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe hGe21
    instrBitsBound := sub.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      11500 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000
    hInstrBits := fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      step2MkCodeG_instrBits sharedFuel j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits
        R hr₀ inMode paMode qFuel₁ qFuel₂ S.hQFuel1Small S.hQFuel2Small S.hInSmall
        basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt
    timeBudget :=
      if sharedFuel then
        4 + stageInStepBound w inMode +
          stagePhaseCost w sub.numCallers n_out nAns_out R.tInit Q_init +
          passAInStepBound paMode + 1 + sub.timeBudget +
          qFuel₁ * (n_in + 21 * w +
            max (stagePhaseCost w sub.numCallers n_out nAns_out R.tPre Q_pre)
                (stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post) + nAns_in + 45) +
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tRes Q_res +
            stagePhaseCost w sub.numCallers n_out nAns_out R.tCD Q_cd + 30) +
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin + 20) + 20
      else
        4 + stageInStepBound w inMode +
          stagePhaseCost w sub.numCallers n_out nAns_out R.tInit Q_init +
          passAInStepBound paMode + 1 + sub.timeBudget +
          qFuel₁ * (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPre Q_pre +
            nAns_in + 45) +
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tRes Q_res +
            qFuel₂ * (n_in + 21 * w + stagePhaseCost w sub.numCallers n_out nAns_out R.tPost Q_post + 25) +
            stagePhaseCost w sub.numCallers n_out nAns_out R.tCD Q_cd + 30) +
          (stagePhaseCost w sub.numCallers n_out nAns_out R.tFin Q_fin + 20) + 20
    queryBudget := 0
    exec := by
      intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
        hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres
        stepGame K_halt hStepGame hExit x_out st₀ cap0 cap1 c_in
        hGIn hInitBelow hPIn hCap0In hCap1In hpcIn hXIn hTimeIn
      exact step2AdvSubCore_exec sharedFuel j G_geom sub R hr₀ ws outInLen toIn inMode paMode
        qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S hSharedEq hMonoPost hMode H
        hCallerFit hProg Rel_final parentReserve parentInv hParentPres stepGame K_halt
        hStepGame hExit x_out st₀ cap0 cap1 c_in hGIn hInitBelow hPIn hCap0In hCap1In
        hpcIn hXIn hTimeIn }

/-- **Inductive 2-Stage Coroutine Wrapper (`step2AdvSub`):**
wraps any 2-stage `R : TwoStageRAMTransducer` (`R.r ≤ 256`, `Ch = Unit, In₂ = Unit`) around child
`sub` at stage `j : Fin 8` with zero-copy pause/resume via `sMode j`, returning a `depth = j.val + 1`
`AdvSubWhere` computing
`fun x_out => ambEval2 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel₁ qFuel₂`
with `numCallers = sub.numCallers + 6`. -/
@[expose] def step2AdvSub (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  step2AdvSubCore false j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel₁ qFuel₂
    Q_init Q_pre Q_res Q_post Q_cd Q_fin S (fun h => by cases h) (fun h => by cases h)

/-- **Shared-Fuel 2-Stage Coroutine Wrapper (`step2AdvSubShared`):**
shares `sFuel1 j` across Stage 1 (`handlePreP`) and Stage 2 (`handlePostP`), bounding the combined
game-query cost by `qFuel * (n_in + 21 * w + max cPre cPost + nAns_in + 45)` and computing
`fun x_out => ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel`. -/
@[expose] def step2AdvSubShared (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  step2AdvSubCore true j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel qFuel
    Q_init Q_pre Q_res Q_post Q_cd Q_fin S.withMonoPost (fun _ => rfl) (fun _ => invPostMono_le)

end Step2AdvSubDefs

end Step2Wrapper

end Computational.Proofs.WordRAM.Link.BankedChainStages
