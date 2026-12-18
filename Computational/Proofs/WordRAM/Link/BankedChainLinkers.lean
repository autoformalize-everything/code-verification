/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSub, AmbEnv, BankGeom, PhaseQSpec, StageInMode, PassAInMode, rChain appear in public signatures
public import Computational.Specifications.Session.AbstractInSec -- proof-setup: allow-public-import SessOracleAdvRAMWithin, SessPrgAdvRAMWithin, sessionTimeH, sessionDescH appear in public witness theorems
public import Computational.Specifications.LibsignalCli.CliBudgets -- proof-setup: allow-public-import X25519Pt, cliSessPrimsA appear in public §5 witness theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked
import Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
import ProofLib.Solvers

/-!
# Top-Level Single-Hub Banked Chain Closers (`BankedChainLinkers`)

Untrusted companion module to `BankedChainStages` (`0` `ReductionDsl/` or `Proofs/WordRAM/Session/`
imports; `std3` axioms only) closing banked coroutine chains into standalone `OracleWordRAM`
programs (`TargetRAMWithin` + syntactic `IsQueryBoundP` with zero behavioural hypotheses):

1. **§1. Top-Level Bank-`14` Slots (`28..31`), `dropPrefixPackCode`, `canonBoolHaltCode`, &
   `simPrimAdv` / `simPrimCoin` Answer-Restriction Bridges.**
2. **§2. Parametric `TopPrologue` & `SubSkel` Interface + Concrete L2 Prologues (`l2AdvPrologue`,
   `l2CoinPrologue`):** unifies static-context L2 chains (`Ctx = Unit`) and dynamic-context L3/Main
   2-stage prefix chains (`Ctx = PrefixCtx × St` in `BankedPrefixLink`).
3. **§3. Top-Level Challenger Closer (`closeAdvSub` & `closeAdvSub_single`):** links any `d ≤ 8`
   `AdvSub` (`CapMode.twoSum`, covering both `ambEnv_l2Adv` and `ambEnv_l3Adv`) into a single-hub
   `RAMProgram (linkRegs rChain r_A)` with unconditional syntactic `IsQueryBoundP` on `.inr (.inl _)`
   (`q_prim`) and `.inr (.inr _)` (`q_chal`), `TargetRAMWithin`, and `eqOnAnsAt` commutation.
4. **§4. Top-Level PRG Distinguisher Closers (`CoinTopEnv`, `closeCoin1`, `closeCoin2`):** links
   any outer 1-stage (`OracleRAMTransducer`, `liftCoin1`) or 2-stage (`TwoStageRAMTransducer`,
   `liftCoin2`) `Prim`-only distinguisher around a `d ≤ 7` `AdvSub` (`CapMode.one`, covering both
   `ambEnv_l2Coin` and `ambEnv_l3Coin`) with unconditional syntactic `IsQueryBoundP` (`q_prim`),
   `TargetRAMWithin`, and exact `=` / `eqOnAnsAt` commutation.
5. **§5. Real-Hook Session Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`)
   Satisfiability Witnesses:** instantiates `closeAdvSub_single` and `closeCoin1_single` over real
   `sessPrimSpec ℓ Pt`, `sessPrimAnsBudget ℓ`, `WireGA ℓ`, `wireAnsBudget ℓ`, `bPrimWords = 2 ^ 18`
   (`> 2 ^ 23 / 64` words), and `wPrimExtra`, proving `T_H ≤ sessionTimeH` and `D_H ≤ sessionDescH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.BankedChainLinkers

open Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics (regUpdate_self)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_jump straightData straightData_mem_of_no_store straightData_regs_of_not_mem
  straightTouched straightWrittenRegs)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked (bankSz_pos globalStateInv_of_frame
  globalStateInv_of_mem_eq globalStateInv_of_single_fR memFits_writeWords_packBits
  outBank_bound_of_ico slotBase_end slotBase_ge stageBank_end writeWords_stageBank_eq writeWords_zero_congr)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop (bitCopyLoopCode bitCopyLoop_exec)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall (ramDataFits_of_stepWithin_gen)

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (SessAdvA SessGA SessOracleAdvRAMWithin SessPrgAdvRAMWithin
  SessPrimBundle WireGA cliSessPrimsA fsQA instBitCodecX25519PtAbstract
  instInhabitedX25519PtAbstract ratchetFsAdapterBudgetA sessPrimAnsBudget
  sessionAdviceBudget sessionAnsSlack sessionCostSum sessionDescH sessionGameAnsBound
  sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH sessionWireMin simSessAdv
  simSessCoin wireAnsBudget)
open SessionPrim (sessPrimImpl sessPrimSpec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAns GameAdvRAMWithinAt
  GameWireCodec LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum bitCodecPt bitsToNat capQ
  decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma linkOverhead
  natFieldBits natToBits nativeWire packBits ramCanonQueriesWhere ramComposeD ramInstrBits
  ramInstrPreCost ramLinkFactor ramLoad ramProgramBits ramQueryIOK ramQueryPreOK ramRunHaltsAt
  ramRunPhase ramRunWithin ramStep ramStepWithin ramTime ramTime0 ramTimeK ramWireMax
  restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel supportAnsAt unifBridge
  unpackWords wordBits wordsFor writeWords)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len
  encode_prod_len sessPrimImpl_shortAnsAt x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey
  lawful_sessG_domain lawful_sessPrimDomain lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  binTreeAux_length_le isQueryBoundP_mono_nat liftPred natFieldBits_le_of_lt_pow
  natFieldBits_mono natToBits_length_mono ramExec ramExec_det_halt ramExec_step
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec RAMDataFits
  ShortAnsNonemptyAt StreamAppendRegs ValidCapTarget and_two_pow_div bitsToNat_append_single
  capLeafCode capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne clsPredTwoSum concatPackToACode
  concatPackToACode_exec concatPackToACode_length constBootHeader constBootHeader_exec
  constBootHeader_length copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem
  exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true
  exec_const exec_copy exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg leafBitTag linkRegs modeNumClasses modeSpec_one modeSpec_twoSum
  natFieldBits_pos_two not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys
  packBits_length packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep
  ramDataFits_ramStepWithin ramInstrBits_ge_six ramLoadAtBankCode ramLoadAtBankCode_exec
  ramLoadAtBankCode_length regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2
  regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR tailBits tailBits_length
  tailBits_nil tail_word_lt tail_word_writeWords unpackWords_bank_eq unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_ge wordsFor_gt_div_of_lt wordsFor_le_self
  wordsFor_mono wordsFor_succ wordsFor_zero writeWords_bank_eq writeWords_cons writeWords_in
  writeWords_nil writeWords_out writeWords_packBits_snoc)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt AllQueriesFitShortAt
  CoupPure InstrAllowed ProgAllowed advDispBasePC advDispFuel advDispFuel_le_of_lt_pow
  advDispLeaves advHaltSitesAux advQuerySitesAux adv_step_classify_at
  allQueriesFitShortAt_of_allQueriesFit compileAdvUnit
  compileAdvUnit_progAllowed coupPure_simulateQ_of_ansAt np_ramRunHaltsAt_iff progAllowed_append
  progAllowed_cons progAllowed_nil ramCanonQueriesAt_at_query ramCanonQueriesAt_of_det
  ramCanonQueriesAt_of_rand ramLoadAtBankCode_progAllowed streamAppendCode_progAllowed
  unpackWords_writeWords_packBits writeConstWordsCode writeConstWordsCode_exec
  writeConstWordsCode_length writeConstWordsCode_progAllowed zeroMemRange zeroWordsCode
  zeroWordsCode_exec zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (RelocCallStepOutcome callDispLeaves
  callInstrLen callOff callOff_zero extractBoolBitCode extractBoolBitCode_exec
  extractBoolBitCode_length extractBoolBitCode_progAllowed halts_and_eqOnAnsAt_of_coup
  hubFlipTagEntryPC hubLiftInrRawEntryPC hubPassEntryPC hubRetTreePC hubStripFalseEntryPC
  idxTableCode idxTableCode_exec idxTableCode_length idxTableCode_progAllowed liftCoin1 liftCoin2
  liftCoinHandleLoop liftCoinStage1Loop liftEval1 liftEval2 liftHandleLoop liftPrimInrAdv
  liftPrimInrCoin liftStage1Loop loadBoolAtBankCode loadBoolAtBankCode_exec
  loadBoolAtBankCode_length loadBoolAtBankCode_progAllowed packBits_singleton_bool
  primHubTailCode primHubTailCode_length primHubTailCode_progAllowed regHubCaller regHubSaveOut
  regHubWrap relocCallDispPC relocCallDisp_exec relocCallUnit relocCallUnit_length_le_linear
  relocCallUnit_progAllowed relocCall_step_classify shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  simPrimAdv simPrimCoin simulateQ_liftPrimInrAdv_comm
  simulateQ_simPrimAdv_liftEval1 simulateQ_simPrimAdv_liftEval2 simulateQ_simPrimCoin_liftCoin1
  simulateQ_simPrimCoin_liftCoin2 singleHub_isQueryBoundP_one singleHub_isQueryBoundP_twoSum_inl
  singleHub_isQueryBoundP_twoSum_inr)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_liftInrRaw hubExec_pass isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap
  isHubSavedReg_regOne isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero
  regSmall_cap regSmall_fR regSmall_sys unpackWords_update_out writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (AllGameQueriesShortAt BankGeom
  GlobalStateInv InitBelow InstrSmallC IsSavedAbove IsSavedMemAbove PrimEnv ProgSmallC
  bankSz constBootHeader_progSmallC copyWordsCode_progSmallC ctxSlotAddr embStage
  embStage_injective extractBoolBitCode_progSmallC foldSub globalStateInv_of_hubNext hrChain
  hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC immCapC isHubSavedReg_of_isSavedAbove isSavedAbove_mono
  isSavedAbove_ne_embStage isSavedAbove_ne_fA isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work
  isSavedMemAbove_mono isSavedMemAbove_not_hub liftGameToPrim primEnv_l2Adv primEnv_l2Coin
  primEnv_l3Adv primEnv_l3Coin primHubTailCode_progSmallC progSmallC_append
  queryDispatchCode_progSmallC rChain ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain
  sBit sFuel1 sFuel2 sMode sRawQSlot slotBase stageBank streamAppendCode_progSmallC
  writeConstWordsCode_progSmallC zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AdvSub AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow PassAInMode PrimEnvQB StageInFits StageInMode advSubOfGameAdv ambEnv_l2Adv
  ambEnv_l2Coin ambEnv_l3Adv ambEnv_l3Coin bankGeom_regimeB foldSub_bind
  foldSub_pure isHubSavedReg_of_isSavedBelow isQueryBoundP_inr_step isSavedBelow_mono
  isSavedBelow_ne_cap isSavedBelow_ne_embStage isSavedBelow_ne_high_fR isSavedBelow_ne_sys
  isSavedMemBelow_mono isSavedMemBelow_not_highSlot isSavedMemBelow_not_hub
  isSavedMemBelow_not_stageBank passAInCode passAInCode_exec passAInCode_progAllowed
  passAInCode_progSmallC passAInStepBound stageInBits stageInCode stageInCode_exec
  stageInCode_progAllowed stageInCode_progSmallC stageInStepBound stageScratchSlot upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  AmbEnvLiftSupp Mode2State PhaseQSpec
  SplitQWithin StageInSmall StagePhaseQBound Step1Spec Step2Spec advSubToWhere ambEnvLiftSupp_l2Adv
  ambEnvLiftSupp_l2Coin ambEnvLiftSupp_l3Adv ambEnvLiftSupp_l3Coin ambEval1
  fits_succ_and_wordsFor_succ_of_wordsFor_lt foldSub_congr_support
  loadBoolForStageCode loadBoolForStageCode_exec loadBoolForStageCode_length
  loadBoolForStageCode_progAllowed loadBoolForStageCode_progSmallC
  loadEmptyAtStageBankCode loadEmptyAtStageBankCode_exec loadEmptyAtStageBankCode_length
  loadEmptyAtStageBankCode_progAllowed loadEmptyAtStageBankCode_progSmallC
  loadGQAtStageBankCode loadGQAtStageBankCode_exec loadGQAtStageBankCode_length
  loadGQAtStageBankCode_progAllowed loadGQAtStageBankCode_progSmallC
  preExitCode preExitCode_exec_false preExitCode_exec_nil
  preExitCode_exec_true preExitCode_length preExitCode_progAllowed preExitCode_progSmallC
  primCallWords relocCallDispPC_bounds
  relocCallUnit_instrSum_le_len_immCapC
  relocCallUnit_length_eq_zero relocCallUnit_stage_length shortAnsAt_of_pair_encode_append
  splitQWithin_of_bind_pure stageGameQueryGlue stageInCodeLen stageInCode_length stagePhaseCost
  stagePrimQueryGlue
  stageUnitLen step1AdvSub step2AdvSub stepFuel_le_tStep
  support_restrictAnsAt_evalRAMPhase_of_halts)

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
local notation:max "OQA " sp:arg b:arg q:arg =>
  (OracleSpec.query (spec := unifSpec + specAnsAt sp b) q : OCompAns sp b _)
local notation:max "LOQA " sp:arg b:arg q:arg =>
  (liftM (OracleSpec.query (spec := unifSpec + specAnsAt sp b) q) : OCompAns sp b _)

/-! ## §1. Top-Level Bank-`14` Slots (`28..31`), `dropPrefixPackCode`, `canonBoolHaltCode`,
& Answer-Restriction Bridges -/

/-- Top-level control register (`fR 112`, disjoint from `IsSavedBelow d` for all `d ≤ 8` and
from `embStage j` `≥ 128`, and preserved by `PrimHub` since `112 ≠ 1, 2`). -/
@[expose] def regTopQLen {r_A : ℕ} : CReg r_A := fR ⟨112, by decide⟩

/-- Top-level Bank-`14` scratch slots (`28..31`, disjoint from `IsSavedMemBelow w slotWords d`
`< slotBase 27` for all `d ≤ 8`, and `< 15 * bankSz w` by `32 * slotWords ≤ bankSz w`):
* `topSlot28` (`slots 28..29`, `2 * slotWords` capacity): raw `PrimHub` `.inr` answer buffer in
  `closeAdvSub`, and unpacked challenge input `rc` buffer in `closeCoin1` / `closeCoin2`.
* `topSlot30` (`slot 30`, `slotWords` capacity): prefix-stripped `ansBits` buffer (`≥ slotBase 28`,
  satisfying `AdvSub.exec`'s `slotBase (4 + 3 * d) ≤ regAPtr` requirement for all `d ≤ 8`).
* `topBoolSlot` (`slot 31`, `1`-word capacity): canonical `[b]` `.halt` output buffer. -/
@[expose] def topSlot28 (w slotWords : ℕ) : ℕ := slotBase w slotWords 28
@[expose] def topSlot30 (w slotWords : ℕ) : ℕ := slotBase w slotWords 30
@[expose] def topBoolSlot (w slotWords : ℕ) : ℕ := slotBase w slotWords 31

theorem isHubSavedReg_topF {r_A : ℕ} (clsL : Fin 4) (k : ℕ) (hk1 : 112 ≤ k) (hk2 : k < 128) :
    IsHubSavedReg (r_A := r_A) hrChain clsL (fR ⟨k, by unfold rChain; omega⟩) :=
  isHubSavedReg_fR hrChain clsL ⟨k, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)

local macro "linker_ne" : tactic =>
  `(tactic| ((try dsimp only [regTopQLen]); chain_ne))

local macro "linker_not_mem" : tactic =>
  `(tactic| ((try dsimp only [regTopQLen]); chain_not_mem))

local macro "linker_upd" : tactic =>
  `(tactic| ((try dsimp only [regTopQLen]); chain_upd))

private theorem isSavedBelow_not_mem_work {r_A depth : ℕ} (_hd : depth ≤ 8)
    {rg : CReg r_A} {xs : List (CReg r_A)}
    (hB : IsSavedBelow depth rg)
    (h : ∀ x ∈ xs, x.val < 22 ∨
      ∃ i : Fin rChain, x = fR i ∧ (i.val < 3 ∨ (16 + 12 * depth ≤ i.val ∧ i.val < 128))) :
    rg ∉ xs := by
  intro hM
  rcases h rg hM with hSys | ⟨i, rfl, hi⟩
  · exact isSavedBelow_ne_sys hB hSys rfl
  · rcases hi with h1 | ⟨hLo, hHi⟩
    · rcases hB with ⟨k, hk⟩ | ⟨i', hi', hEq⟩
      · exact fR_ne_fA i k hk
      · have := congrArg Fin.val (fR_injective hEq); omega
    · exact isSavedBelow_ne_high_fR hB i hLo hHi rfl

local macro "linker_savedB_not_mem" hd:term "," hB:term : tactic =>
  `(tactic| (
    refine isSavedBelow_not_mem_work $hd $hB ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | (left; simp only [sysReg, regZero, regOne, regW, regBank, regBankSz, regAPtr, regALen,
          regAOut, regOutPtr, regOutLen, regStage, regSrcB, regCur, regPaused, regRetIdx,
          regTmp1, regTmp2, regTmp3, Fin.val_mk]; omega)
      | (right
         dsimp only [regHubCaller, regTopQLen, sFuel1, sFuel2, sMode, sBit]
         refine ⟨_, rfl, ?_⟩; dsimp only [Fin.val_mk]; omega)))

private theorem touched_of_extractBool {r_A w : ℕ} (hw0 : 0 < w)
    {c c_ext : CCfg r_A}
    (hTcC : ∀ a ∈ c.touched, a < 15 * bankSz w)
    (hTcZ : c.data.regs regALen = 0 → c_ext.touched = c.touched)
    (hTcSub : c_ext.touched ⊆ insert (c.data.regs regAPtr) c.touched)
    (hIcoD : ∀ x ∈ Finset.Ico (c.data.regs regAPtr)
      (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)), x < 15 * bankSz w) :
    ∀ a ∈ c_ext.touched, a < 15 * bankSz w := fun a ha => by
  by_cases hAL0 : c.data.regs regALen = 0
  · rw [hTcZ hAL0] at ha; exact hTcC a ha
  · rcases Finset.mem_insert.1 (hTcSub ha) with rfl | ha0
    · have hWFPos : 1 ≤ wordsFor w (c.data.regs regALen) := by
        unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
        exact Nat.div_pos (by omega) hw0
      exact hIcoD (c.data.regs regAPtr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    · exact hTcC a ha0

private theorem globalStateInv_of_extractBool {r_A w slotWords : ℕ} (j : Fin 8)
    {c c_ext : CCfg r_A}
    (G_geom : BankGeom w slotWords) (hGDone : GlobalStateInv w c)
    (hFrExt : ∀ rg : CReg r_A, rg ≠ sBit j → c_ext.data.regs rg = c.data.regs rg)
    (hMemExt : c_ext.data.mem = c.data.mem)
    (hTcZ : c.data.regs regALen = 0 → c_ext.touched = c.touched)
    (hTcSub : c_ext.touched ⊆ insert (c.data.regs regAPtr) c.touched)
    (hIcoD : ∀ x ∈ Finset.Ico (c.data.regs regAPtr)
      (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)), x < (4 + j.val) * bankSz w) :
    GlobalStateInv w c_ext :=
  { hZero := (hFrExt regZero (by linker_ne)).trans hGDone.hZero
    hOne := (hFrExt regOne (by linker_ne)).trans hGDone.hOne
    hW := (hFrExt regW (by linker_ne)).trans hGDone.hW
    hMemFits := fun a => by rw [hMemExt]; exact hGDone.hMemFits a
    hTouched := touched_of_extractBool (by have := G_geom.hw_lo; omega) hGDone.hTouched hTcZ hTcSub
      (fun x hx => lt_of_lt_of_le (hIcoD x hx) (Nat.mul_le_mul_right _ (by have := j.isLt; omega)))
    hCapsFit := fun cls => by rw [hFrExt (capReg cls) (by linker_ne)]; exact hGDone.hCapsFit cls }

private theorem globalStateInv_of_hubNext_at15 {r_A w clsLen outLen : ℕ} {clsL : Fin 4}
    {c cN : CCfg r_A} (hG : GlobalStateInv w c)
    (hSaved : ∀ rg, IsHubSavedReg hrChain clsL rg → cN.data.regs rg = c.data.regs rg)
    (hCap : cN.data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1)
    (hFits : ∀ a, cN.data.mem a < 2 ^ w)
    (hAP : c.data.regs regAPtr < 15 * bankSz w)
    (hInB : c.data.regs regAPtr + clsLen ≤ 15 * bankSz w)
    (hOutB : c.data.regs regAOut + outLen ≤ 15 * bankSz w)
    (hTc : cN.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
      Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + clsLen) ∪
      Finset.Ico (c.data.regs regAOut) (c.data.regs regAOut + outLen) ∪
      Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w)) :
    GlobalStateInv w cN :=
  { hZero := (hSaved regZero (isHubSavedReg_regZero hrChain clsL)).trans hG.hZero
    hOne := (hSaved regOne (isHubSavedReg_regOne hrChain clsL)).trans hG.hOne
    hW := (hSaved regW (isHubSavedReg_regW hrChain clsL)).trans hG.hW
    hMemFits := hFits
    hTouched := fun a ha => by
      have ha' := hTc ha
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
      unfold hubBuf2Addr at ha'
      rcases ha' with (((rfl | hOld) | hIn) | hOut) | hHub
      · exact hAP
      · exact hG.hTouched a hOld
      · omega
      · omega
      · omega
    hCapsFit := fun cls => by
      by_cases hc : cls = clsL
      · subst hc; rw [hCap]; have := hG.hCapsFit cls; unfold Fits at *; omega
      · rw [hSaved (capReg cls) (isHubSavedReg_otherCap hrChain hc)]; exact hG.hCapsFit cls }

private theorem initBelow_of_saved {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (j : Fin 8)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {rf₁ rf₂ : Fin r_A → ℕ}, initP0 m₁ rf₁ →
      (∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr) →
      (∀ k, rf₂ k = rf₁ k) → initP0 m₂ rf₂)
    {c_ent c_sub : CCfg r_A}
    (hInitB : InitBelow w initP0 (j.val + 1) c_ent)
    (hRSub : ∀ rg, IsSavedBelow j.val rg → c_sub.data.regs rg = c_ent.data.regs rg)
    (hMSub : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c_sub.data.mem addr = c_ent.data.mem addr) :
    InitBelow w initP0 j.val c_sub :=
  ⟨hInitP0Pres hInitB.1 (fun addr hM0 => hMSub addr (isSavedMemBelow_mono (Nat.zero_le _) hM0))
     (fun k => hRSub (fA k) (Or.inl ⟨k, rfl⟩)),
   fun a ha1 ha2 => (hMSub a (Or.inl ha2)).trans
     (hInitB.2.1 a ha1 (lt_of_lt_of_le ha2 (by bound_solve))),
   fun i hi1 hi2 => (hRSub (fR i) (Or.inr ⟨i, Or.inr ⟨hi1, hi2⟩, rfl⟩)).trans
     (hInitB.2.2 i hi1 (by omega))⟩

private theorem progAt_of_eq_zero {r : ℕ} {p q : RAMProgram r} (h : p = q) : ProgAt p 0 q := by
  rw [← h]; exact fun k hk => by simp [hk]

private theorem progAt_of_eq_off {r : ℕ} {p seg : RAMProgram r} {o₁ o₂ : ℕ}
    (h : ProgAt p o₁ seg) (heq : o₁ = o₂) : ProgAt p o₂ seg := heq ▸ h

private theorem progAt_split_off {r : ℕ} {p p₁ p₂ : RAMProgram r} {off : ℕ} (off' : ℕ)
    (h : ProgAt p off (p₁ ++ p₂)) (hOff : off + p₁.length = off') :
    ProgAt p off p₁ ∧ ProgAt p off' p₂ :=
  let ⟨h1, h2⟩ := ProgAt.split_append h; ⟨h1, progAt_of_eq_off h2 hOff⟩

private theorem mkTopHubCtx {r_A w slotWords T_linked abortPC : ℕ} {mode : CapMode}
    {retTargets : List ℕ} {p : CProg r_A}
    (G_geom : BankGeom w slotWords) (hNotU : mode ≠ .uncapped)
    (hPDisp : ProgAt p 8 (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8))
    (hPTail : ProgAt p (8 + queryDispatchLen mode)
      (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 (8 + queryDispatchLen mode) retTargets abortPC))
    (hRetsFit : Fits w retTargets.length) :
    HubCtx hrChain w T_linked abortPC 8 mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets abortPC p :=
  have hw := G_geom.hw_lo; have hPow := G_geom.pow_eq
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by bound_solve
  { hw := by omega, hNotU := hNotU, hDisp := hPDisp, hTail := hPTail, hBufPos := G_geom.bank_ge_four,
    hBufDisj := by unfold hubBuf1Addr hubBuf2Addr; omega,
    hFitBuf1End := by unfold Fits hubBuf1Addr; omega,
    hFitBuf2End := by unfold Fits hubBuf2Addr; omega,
    hFitDPC := by unfold Fits; have : 64 ≤ 2 ^ w := le_trans (by decide : 64 ≤ 2 ^ 64) hPow64; omega,
    hRetsFit := hRetsFit }

private theorem set_regs_ne {r : ℕ} (d : RAMData r) {a b : Fin r} {v : ℕ} (h : b ≠ a) :
    (d.set a v).regs b = d.regs b := by dsimp only [RAMData.set]; exact Function.update_of_ne h v d.regs

private theorem set_regs_self {r : ℕ} (d : RAMData r) (a : Fin r) (v : ℕ) :
    (d.set a v).regs a = v := by dsimp only [RAMData.set]; exact Function.update_self a v d.regs

private theorem stageBank_add_lt_12 {w : ℕ} (j : Fin 8) {u : ℕ} (hu : u < bankSz w) :
    stageBank w j + u < 12 * bankSz w :=
  lt_of_lt_of_le (Nat.add_lt_add_left hu _) (stageBank_end j)

private theorem isSavedAbove_sReg {r_A : ℕ} {primCls : Fin 4} (j : Fin 8) {k : ℕ}
    (hk1 : 16 + 12 * j.val ≤ k) (hk2 : k < 112) :
    IsSavedAbove (r_A := r_A) primCls j.val (fR ⟨k, by unfold rChain; omega⟩) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨hk1, hk2⟩, rfl⟩)))

private theorem isSavedAbove_embStage {r₀ r_A : ℕ} {primCls : Fin 4} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (idx : Fin r₀) :
    IsSavedAbove (r_A := r_A) primCls j.val (fR (embStage j hr₀ idx)) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inr (by dsimp [embStage]; omega), rfl⟩)))

private theorem isSavedMemAbove_stageBank {w slotWords : ℕ} (j : Fin 8) {u : ℕ} (hu : u < bankSz w) :
    IsSavedMemAbove w slotWords j.val (stageBank w j + u) :=
  Or.inl ⟨Nat.le_add_right _ _, stageBank_add_lt_12 j hu⟩

private theorem getElem_append_tail {α : Type} {l₁ l₂ : List α} {k i : ℕ}
    (hk : l₁.length = k) (hi : i < l₂.length) :
    (l₁ ++ l₂)[k + i]'(by rw [List.length_append, hk]; omega) = l₂[i]'hi := by
  rw [List.getElem_append_right (by omega)]; simp [hk]

private theorem initBelow_pred {r_A w : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : ℕ} {c : CCfg r_A} (h : InitBelow w initP0 (j + 1) c) :
    InitBelow w initP0 j c :=
  ⟨h.1, fun a h1 h2 => h.2.1 a h1 (lt_of_lt_of_le h2 (by bound_solve)),
   fun i h1 h2 => h.2.2 i h1 (by omega)⟩

/-- Unbounded-`r_A` self-delimiting register-count bit bound (`linkRegs rChain r_A = 2201 + r_A`),
requiring zero upper bound on `r_A` (`r_A` may exceed `2 ^ 64` or `2 ^ 192` when `w = 192`). -/
theorem natFieldBits_linkRegs_rChain_le (r_A : ℕ) :
    natFieldBits (linkRegs rChain r_A) ≤ 28 + natFieldBits r_A := by
  by_cases hSmall : r_A < 2 ^ 12
  · have hLt : linkRegs rChain r_A < 2 ^ 13 := by
      unfold linkRegs rChain; omega
    have h1 := le_trans (natFieldBits_le_of_lt_pow hLt) (by decide : 2 * 13 + 2 ≤ 28)
    omega
  · rcases r_A with _ | k
    · omega
    · have hLe : linkRegs rChain (k + 1) ≤ 2 * (k + 1) := by
        unfold linkRegs rChain; omega
      have hMono := natFieldBits_mono hLe
      have hTwo : natFieldBits (2 * (k + 1)) = natFieldBits (k + 1) + 2 := by
        have hEq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        have hDiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
        unfold natFieldBits
        rw [hEq, natToBits]
        simp only [List.length_cons, hDiv]
        omega
      omega

private theorem ramProgramBits_linkRegs_le {r_A : ℕ} {p : CProg r_A} {S : ℕ}
    (hLen : p.length < immCapC) (hSum : (p.map ramInstrBits).sum ≤ S) :
    ramProgramBits p + (BitCodec.encode false).length ≤ natFieldBits r_A + S + 421 := by
  have hNfbReg := natFieldBits_linkRegs_rChain_le r_A
  have hNfbLen : natFieldBits p.length ≤ 392 := le_trans (natFieldBits_le_of_lt_pow hLen) (by decide)
  unfold ramProgramBits
  rw [show (BitCodec.encode false).length = 1 from rfl]
  omega

section TopLevelGadgets

/-- **`dropPrefixPackCode` (`25` instructions, `≤ 21 * ansBits.length + 5` steps, `0` `.query`s):**
given `qBits ++ ansBits` unpacked at `srcAddr` (`regs regTopQLen = qBits.length`,
`regs regOutLen = (qBits ++ ansBits).length`), copies bits `qBits.length .. regOutLen - 1` into
`dstAddr`, leaving `regAPtr = dstAddr`, `regALen = ansBits.length`, and `packBits w ansBits` written
at `dstAddr`. Mutates only `[regStage, regAPtr, regALen, regCur, regTmp1, regTmp2, regTmp3]`. -/
@[expose] def dropPrefixPackCode {r_A : ℕ} (srcAddr dstAddr basePC : ℕ) :
    CProg r_A :=
  let o := basePC + 5
  [ .const regStage srcAddr,
    .const regAPtr dstAddr,
    .const regALen 0,
    .copy regCur regTopQLen,
    .branch (.eq regCur regOutLen) (basePC + 25),
    .bin .mod regTmp1 regCur regW,
    .bin .shiftLeft regTmp1 regOne regTmp1,
    .bin .div regTmp2 regCur regW,
    .bin .add regTmp2 regStage regTmp2,
    .load regTmp2 regTmp2,
    .bin .and regTmp2 regTmp2 regTmp1,
    .bin .div regTmp1 regTmp2 regTmp1,
    .bin .add regCur regCur regOne,
    .bin .div regTmp3 regALen regW,
    .bin .add regTmp3 regAPtr regTmp3,
    .bin .mod regTmp2 regALen regW,
    .branch (.eq regTmp2 regZero) (o + 13),
    .jump (o + 14),
    .store regTmp3 regZero,
    .bin .shiftLeft regTmp1 regTmp1 regTmp2,
    .load regTmp2 regTmp3,
    .bin .or regTmp2 regTmp2 regTmp1,
    .store regTmp3 regTmp2,
    .bin .add regALen regALen regOne,
    .jump (basePC + 4) ]

@[simp] theorem dropPrefixPackCode_length {r_A : ℕ} (srcAddr dstAddr basePC : ℕ) :
    (dropPrefixPackCode (r_A := r_A) srcAddr dstAddr basePC).length = 25 := rfl

theorem dropPrefixPackCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (srcAddr dstAddr basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 25 → tgtOK t) :
    ProgAllowed CAllow r_A tgtOK
      (dropPrefixPackCode srcAddr dstAddr basePC) := by
  simp only [dropPrefixPackCode, ProgAllowed, InstrAllowed,
    regStage, regAPtr, regALen, regTmp1, regTmp2, regTmp3, regCur,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals first | exact hIn _ (by omega) (by omega) | trivial

theorem dropPrefixPackCode_progSmallC {r_A srcAddr dstAddr basePC : ℕ}
    (hSrc : srcAddr < immCapC) (hDst : dstAddr < immCapC) (hPC : basePC + 26 < immCapC) :
    ProgSmallC (dropPrefixPackCode (r_A := r_A) srcAddr dstAddr basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have t25 : basePC + 25 < immCapC := by omega
  have t18 : basePC + 5 + 13 < immCapC := by omega
  have t19 : basePC + 5 + 14 < immCapC := by omega
  have t4  : basePC + 4 < immCapC := by omega
  have rsT : RegSmall (regTopQLen (r_A := r_A)) = true := regSmall_fR_chain _
  simp [dropPrefixPackCode, ProgSmallC, InstrSmallC, regSmall_sys, rsT,
    hSrc, hDst, c0, t25, t18, t19, t4]

/-- Full execution specification of `dropPrefixPackCode` (`≤ 21 * ansBits.length + 5` steps). -/
theorem dropPrefixPackCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r_A w maxTime srcAddr dstAddr basePC : ℕ} {p : CProg r_A}
    (hw : 1 ≤ w)
    (hProg : ProgAt p basePC (dropPrefixPackCode srcAddr dstAddr basePC))
    (qBits ansBits : List Bool)
    (c : CCfg r_A) (hpc : c.pc = basePC)
    (hGInv : GlobalStateInv w c)
    (hTopQ : c.data.regs regTopQLen = qBits.length)
    (hOutL : c.data.regs regOutLen = qBits.length + ansBits.length)
    (hUnp : unpackWords w c.data.mem srcAddr (qBits.length + ansBits.length) = qBits ++ ansBits)
    (hLenFit : Fits w (qBits.length + ansBits.length))
    (hDisj : srcAddr + wordsFor w (qBits.length + ansBits.length) ≤ dstAddr ∨
      dstAddr + wordsFor w ansBits.length ≤ srcAddr)
    (hSrcBound : srcAddr + wordsFor w (qBits.length + ansBits.length) ≤ 15 * bankSz w)
    (hDstBound : dstAddr + wordsFor w ansBits.length ≤ 15 * bankSz w)
    (hPow : 16 * bankSz w = 2 ^ w)
    (hTime : c.time + (21 * ansBits.length + 5) ≤ maxTime) :
    ∃ c' : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 25 ∧
      c'.data.regs regAPtr = dstAddr ∧
      c'.data.regs regALen = ansBits.length ∧
      unpackWords w c'.data.mem dstAddr ansBits.length = ansBits ∧
      (∀ addr, addr < dstAddr ∨ dstAddr + wordsFor w ansBits.length ≤ addr →
        c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * ansBits.length + 5) ∧
      ∀ rg : CReg r_A,
        rg ∉ ([regStage, regAPtr, regALen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  have hBankPos := bankSz_pos w
  have hFitSrc : Fits w (srcAddr + wordsFor w (qBits.length + ansBits.length)) := by unfold Fits; omega
  have hFitDst : Fits w (dstAddr + wordsFor w ansBits.length) := by unfold Fits; omega
  let bSetup : CProg r_A :=
    [ .const regStage srcAddr, .const regAPtr dstAddr, .const regALen 0, .copy regCur regTopQLen ]
  obtain ⟨hPSetup, hPLoop0⟩ := ProgAt.split_append (show ProgAt p basePC (bSetup ++
    bitCopyLoopCode regStage regOutLen regAPtr regALen regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 4)) from hProg)
  have hs4 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bSetup) hPSetup hpc
    ⟨by unfold Fits at hFitSrc ⊢; omega, by unfold Fits at hFitDst ⊢; omega, Nat.two_pow_pos w, trivial⟩ (by dsimp [bSetup]; omega)
  let s4 : CCfg r_A := ⟨basePC + 4, straightData bSetup c.data, c.time + 4, c.queries, c.touched⟩
  have hs4' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s4 := by simpa [s4, bSetup, straightTouched] using hs4
  have hMem4 : s4.data.mem = c.data.mem := straightData_mem_of_no_store bSetup c.data rfl
  have hFr4 : ∀ rg : CReg r_A, rg ∉ ([regStage, regAPtr, regALen, regCur] : List _) → s4.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem bSetup c.data rg hrg
  have hS4St : s4.data.regs regStage = srcAddr := by dsimp only [s4, bSetup, straightData]; linker_upd
  have hS4AP : s4.data.regs regAPtr = dstAddr := by dsimp only [s4, bSetup, straightData]; linker_upd
  have hS4AL : s4.data.regs regALen = 0 := by dsimp only [s4, bSetup, straightData]; linker_upd
  have hS4Cur : s4.data.regs regCur = qBits.length := by dsimp only [s4, bSetup, straightData]; linker_upd; exact hTopQ
  have hS4OL : s4.data.regs regOutLen = qBits.length + ansBits.length := (hFr4 _ (by linker_not_mem)).trans hOutL
  have hSR : StreamAppendRegs (r := linkRegs rChain r_A) regStage regOutLen regAPtr regALen regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
    ⟨by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]; exact ⟨by linker_not_mem, by linker_not_mem, by linker_not_mem, by linker_not_mem⟩,
     fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> linker_not_mem⟩
  obtain ⟨c', hsL, hpcL, hALL, hMemL, hqL, hTcL, htL, hFrL⟩ :=
    bitCopyLoop_exec (spec := spec) (maxTime := maxTime) hw0 hSR (by simpa [bSetup] using hPLoop0)
      c.data.mem s4.data.regs c.touched qBits.length []
      (by rw [hS4OL]; omega) ((hFr4 _ (by linker_not_mem)).trans hGInv.hZero)
      ((hFr4 _ (by linker_not_mem)).trans hGInv.hOne) ((hFr4 _ (by linker_not_mem)).trans hGInv.hW)
      (by rw [hS4St, hS4OL, hS4AP]; simpa using hDisj) (by rw [hS4OL]; exact hLenFit)
      (by rw [hS4St, hS4OL]; exact hFitSrc) (by rw [hS4OL]; unfold Fits at hLenFit ⊢; simp; omega)
      (by rw [hS4AP, hS4OL]; simpa using hFitDst) ansBits.length qBits.length s4 le_rfl (by rw [hS4OL]) rfl hS4Cur
      (by simp [hS4AL]) (by rw [hMem4]; simp [packBits_nil, writeWords_nil])
      (fun _ _ => rfl) (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [s4]; omega)
  rw [hS4OL, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left] at hALL
  rw [hS4St, hS4OL, hS4AP, hUnp, List.nil_append, List.drop_left] at hMemL
  rw [hS4St, hS4OL, hS4AP, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left] at hTcL
  have hFrAll : ∀ rg : CReg r_A, rg ∉ ([regStage, regAPtr, regALen, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg :=
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact (hFrL rg (by simp [h3, h4, h5, h6, h7])).trans (hFr4 rg (by simp [h1, h2, h3, h4]))
  exact ⟨c', hs4'.trans hsL,
    globalStateInv_of_frame hGInv hFrAll (by linker_not_mem) (by linker_not_mem) (by linker_not_mem) (fun _ => by linker_not_mem)
      (fun a => by rw [hMemL]; exact memFits_writeWords_packBits hGInv.hMemFits a)
      (fun a ha => by have ha' := hTcL ha; simp only [Finset.mem_union, Finset.mem_Ico] at ha'; rcases ha' with (hc | hs) | hd; exact hGInv.hTouched a hc; omega; omega),
    by omega, (hFrL regAPtr (by linker_not_mem)).trans hS4AP, hALL,
    by rw [hMemL]; exact unpackWords_writeWords_packBits hw0 _ _ ansBits,
    fun addr hOut => by rw [hMemL]; exact writeWords_out _ _ _ addr (by rw [packBits_length hw0]; exact hOut),
    hqL, by dsimp [s4] at htL; omega, hFrAll⟩

/-- **`canonBoolHaltCode` (`8` instructions, `≤ 9` steps):** extracts `decodeOrDefault false` of
`(regAPtr, regALen)`, writes `[b]` to `topBoolSlot w slotWords`, and `.halt`s cleanly. -/
@[expose] def canonBoolHaltCode {r_A : ℕ} (w slotWords basePC : ℕ) :
    CProg r_A :=
  extractBoolBitCode regTmp1 basePC ++
  [ .const regAPtr (topBoolSlot w slotWords),
    .store regAPtr regTmp1,
    .halt regAPtr regOne ]

@[simp] theorem canonBoolHaltCode_length {r_A : ℕ} (w slotWords basePC : ℕ) :
    (canonBoolHaltCode (r_A := r_A) w slotWords basePC).length = 8 := by
  simp [canonBoolHaltCode]

theorem canonBoolHaltCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords basePC : ℕ) (h5 : tgtOK (basePC + 5)) :
    ProgAllowed CAllow r_A tgtOK
      (canonBoolHaltCode w slotWords basePC) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have r16 : (!isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A))) = true := rfl
  exact progAllowed_append (extractBoolBitCode_progAllowed regTmp1 basePC r16 h5)
    (by simp [ProgAllowed, InstrAllowed, p10])

theorem canonBoolHaltCode_progSmallC {r_A w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hPC : basePC + 8 < immCapC) :
    ProgSmallC (canonBoolHaltCode (r_A := r_A) w slotWords basePC) := by
  have hB : topBoolSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  exact progSmallC_append
    (extractBoolBitCode_progSmallC regTmp1 basePC (regSmall_sys _) (by omega))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hB])

private theorem storeBoolAndHalt_exec_at15 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime basePC : ℕ} {p : CProg r_A}
    {rVal : CReg r_A} (hValNe : rVal ≠ regAPtr)
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC [ .const regAPtr (topBoolSlot w slotWords), .store regAPtr rVal, .halt regAPtr regOne ])
    (b : Bool) (c : CCfg r_A) (hpc : c.pc = basePC)
    (hOne : c.data.regs regOne = 1) (hVal : c.data.regs rVal = if b then 1 else 0)
    (hTcC : ∀ a ∈ c.touched, a < 15 * bankSz w) (hTime : c.time + 4 ≤ maxTime) :
    ∃ c_end : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = pure (some ([b], c_end)) ∧
      c_end.time ≤ c.time + 4 ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      BitCodec.decode (α := Bool) ([b] : List Bool) = some (b, []) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hBankPos := bankSz_pos w
  have hBoolEnd : topBoolSlot w slotWords + 1 ≤ 15 * bankSz w := by unfold topBoolSlot slotBase; omega
  have hFitBool : Fits w (topBoolSlot w slotWords) := by unfold Fits; omega
  have hWf1 : wordsFor w 1 = 1 := by unfold wordsFor; simp [show w ≠ 0 by omega, Nat.div_self hw0]
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regAPtr (topBoolSlot w slotWords)) (c.time + 1) c.queries c.touched
  let c₂ := RAMCfg.mk (basePC + 2)
    ⟨c₁.data.regs, Function.update c.data.mem (topBoolSlot w slotWords) (if b then 1 else 0)⟩
    (c₁.time + 1) c₁.queries (insert (topBoolSlot w slotWords) c₁.touched)
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hProg 0 (by simp)) hFitBool (by omega)
  have hs2 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
    exec_store c₁ (hProg 1 (by simp)) (by simp [c₁, RAMData.set])
      (by simp [c₁, RAMData.set, Function.update_of_ne hValNe, hVal]) (by dsimp [c₁]; omega)
  have hC2AP : c₂.data.regs regAPtr = topBoolSlot w slotWords := by simp [c₂, c₁, RAMData.set]
  have hC2O : c₂.data.regs regOne = 1 := by dsimp only [c₂, c₁]; linker_upd; exact hOne
  let out := unpackWords w c₂.data.mem (topBoolSlot w slotWords) 1
  let c_end := RAMCfg.mk (basePC + 2) c₂.data (c₂.time + 1 + 1) c₂.queries
    (c₂.touched ∪ Finset.Ico (topBoolSlot w slotWords) (topBoolSlot w slotWords + 1))
  have hs3 : ramExec (spec := spec) w p maxTime c₂ = pure (some (out, c_end)) :=
    ramExec_det_halt (hProg 2 (by simp))
      (by simp [ramInstrPreCost, hC2O, hWf1]; dsimp [c₂, c₁]; omega)
      (by
        have hFitEnd1 : Fits w (topBoolSlot w slotWords + 1) := by unfold Fits; omega
        dsimp only [ramStep]
        rw [show p[c₂.pc]? = some (.halt regAPtr regOne) from hProg 2 (by simp)]
        dsimp only; rw [hC2AP, hC2O, hWf1]; simp only [hFitEnd1, ↓reduceIte]; rfl)
      (by dsimp [c_end, c₂, c₁]; omega)
  have hOutEq : out = [b] := by
    have hWriteEq : c₂.data.mem = writeWords c.data.mem (topBoolSlot w slotWords) (packBits w [b]) := by
      rw [packBits_singleton_bool hw0 b]; funext x
      by_cases hx : x = topBoolSlot w slotWords
      · subst hx; simp [c₂, writeWords]
      · dsimp [c₂]; rw [Function.update_of_ne hx, writeWords_out _ _ _ x (by simp; omega)]
    dsimp [out]; rw [hWriteEq]; exact unpackWords_writeWords_packBits hw0 _ _ [b]
  refine ⟨c_end, hs1.trans (hs2.trans (by rwa [hOutEq] at hs3)), by dsimp [c_end, c₂, c₁]; omega, rfl,
    fun a ha => by
      dsimp [c_end, c₂, c₁] at ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha
      rcases ha with (rfl | ha0) | ⟨_, haHi⟩
      · omega
      · exact hTcC a ha0
      · omega,
    by cases b <;> rfl⟩

theorem canonBoolHaltCode_exec_at15 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime basePC : ℕ} {p : CProg r_A}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (canonBoolHaltCode w slotWords basePC))
    (b : Bool) (c : CCfg r_A)
    (hpc : c.pc = basePC)
    (hGInv : GlobalStateInv w c)
    (_hFitAP : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hIcoAP : ∀ x ∈ Finset.Ico (c.data.regs regAPtr)
      (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)), x < 15 * bankSz w)
    (hDec : decodeOrDefault false
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = b)
    (hTime : c.time + 9 ≤ maxTime) :
    ∃ c_end : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = pure (some ([b], c_end)) ∧
      c_end.time ≤ c.time + 9 ∧
      c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      BitCodec.decode (α := Bool) ([b] : List Bool) = some (b, []) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  obtain ⟨hEx, hTl0⟩ := ProgAt.split_append hProg
  obtain ⟨c₁, hs1, hpc1, hBit1, hFr1, _, hq1, hAL0Tc, hTc1, ht1⟩ :=
    extractBoolBitCode_exec (spec := spec) (w := w) (maxTime := maxTime) (by omega)
      (by linker_ne) (by linker_ne) (by linker_ne) (by linker_ne)
      hEx c hpc hGInv.hZero hGInv.hOne (by omega)
  rw [hDec] at hBit1
  obtain ⟨c_end, hsEnd, htEnd, hqEnd, hTcEnd, hDecEnd⟩ :=
    storeBoolAndHalt_exec_at15 (spec := spec) (maxTime := maxTime) (by linker_ne) G_geom
      (by simpa [extractBoolBitCode_length] using hTl0) b c₁ hpc1
      ((hFr1 regOne (by linker_ne)).trans hGInv.hOne) hBit1
      (touched_of_extractBool hw0 hGInv.hTouched hAL0Tc hTc1 hIcoAP) (by omega)
  exact ⟨c_end, hs1.trans hsEnd, by omega, hqEnd.trans hq1, hTcEnd, hDecEnd⟩

/-- **`abortHaltCode` (`3` instructions):** clean `[false]` `.halt` sink at the end of `p` for
`queryDispatchCode` cap exhaustion / fault targets. -/
@[expose] def abortHaltCode {r_A : ℕ} (w slotWords : ℕ) : CProg r_A :=
  [ .const regAPtr (topBoolSlot w slotWords),
    .store regAPtr regZero,
    .halt regAPtr regOne ]

@[simp] theorem abortHaltCode_length {r_A : ℕ} (w slotWords : ℕ) :
    (abortHaltCode (r_A := r_A) w slotWords).length = 3 := rfl

theorem abortHaltCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ) :
    ProgAllowed CAllow r_A tgtOK
      (abortHaltCode w slotWords) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [abortHaltCode, ProgAllowed, InstrAllowed, p10]

theorem abortHaltCode_progSmallC {r_A w slotWords : ℕ} (G_geom : BankGeom w slotWords) :
    ProgSmallC (abortHaltCode (r_A := r_A) w slotWords) := by
  have hB : topBoolSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  simp [abortHaltCode, ProgSmallC, InstrSmallC, regSmall_sys, hB]

theorem abortHaltCode_exec_at15 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime abortPC : ℕ} {p : CProg r_A}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p abortPC (abortHaltCode w slotWords))
    (c : CCfg r_A)
    (hpc : c.pc = abortPC)
    (hGInv : GlobalStateInv w c)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c_end : CCfg r_A,
      ramExec (spec := spec) w p maxTime c = pure (some ([false], c_end)) ∧
      c_end.time ≤ c.time + 4 ∧
      c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      BitCodec.decode (α := Bool) ([false] : List Bool) = some (false, []) :=
  storeBoolAndHalt_exec_at15 (spec := spec) (maxTime := maxTime) (by linker_ne) G_geom hProg false c hpc
    hGInv.hOne hGInv.hZero hGInv.hTouched hTime

/-! ### Answer-Restriction & Query-Bound Commutation Bridges (`simPrimAdv`, `simPrimCoin`) -/

private def simPrimAdvResImpl {ι₀ ιW : Type} {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec W_leaf.Domain] [BitPair W_leaf]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW))
      (OCompAns W_leaf ansW)
  | .inl u =>
      (OracleSpec.query (spec := unifSpec + specAnsAt W_leaf ansW) (.inl u) :
        OCompAns W_leaf ansW (unifSpec.Range u))
  | .inr (.inl pq) =>
      (fun x : { a : S₀.Range pq // a ∈ support (s0Impl pq) } =>
        (⟨x.1, (shortAnsAt_sum_inl_iff bS₀ ansW pq x.1).2 (hShort pq x.1 x.2)⟩ :
          { a : (S₀ + W_leaf).Range (.inl pq) //
            ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inl pq) a })) <$>
        liftM (MonadAttach.attach (s0Impl pq))
  | .inr (.inr wq) =>
      (fun a : { x : W_leaf.Range wq // ShortAnsAt W_leaf ansW wq x } =>
        (⟨a.1, (shortAnsAt_sum_inr_iff bS₀ ansW wq a.1).2 a.2⟩ :
          { x : (S₀ + W_leaf).Range (.inr wq) //
            ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inr wq) x })) <$>
        (OracleSpec.query (spec := unifSpec + specAnsAt W_leaf ansW) (.inr wq) :
          OCompAns W_leaf ansW ((specAnsAt W_leaf ansW).Range wq))

/-- When `s0Impl` always emits `ShortAnsAt S₀ bS₀` answers, `eqOnAnsAt (ansBudgetSum bS₀ ansW)`
commutes through `simulateQ (simPrimAdv s0Impl W_leaf)` to `eqOnAnsAt ansW`. -/
theorem eqOnAnsAt_simPrimAdv_of_short {ι₀ ιW : Type} {S₀ : OracleSpec ι₀}
    {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec W_leaf.Domain] [BitPair W_leaf]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {α : Type} {oa₁ oa₂ : OComp (S₀ + W_leaf) α}
    (hEq : eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ ansW) oa₁ oa₂) :
    eqOnAnsAt (spec := W_leaf) ansW
      (simulateQ (simPrimAdv s0Impl W_leaf) oa₁)
      (simulateQ (simPrimAdv s0Impl W_leaf) oa₂) := by
  have hSub : ∀ {β : Type} (u : ProbComp β),
      SimAns W_leaf ansW (liftM u : OComp W_leaf β) = (liftM u : OCompAns W_leaf ansW β) := by
    intro β u; rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind n _ ihu =>
        simp only [liftComp_bind, liftComp_query, simulateQ_bind]
        exact bind_congr fun r => ihu r
  have hFactor : ∀ X : OComp (S₀ + W_leaf) α,
      SimAns W_leaf ansW (simulateQ (simPrimAdv s0Impl W_leaf) X) =
        simulateQ (simPrimAdvResImpl s0Impl hShort) (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) X) := by
    intro X; induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        rcases q with u | (pq | wq)
        · simp [simPrimAdv, restrictAnsAt, simPrimAdvResImpl]; exact bind_congr fun r => ih r
        · conv_lhs => simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]; rw [← WeaklyLawfulMonadAttach.map_attach (x := s0Impl pq), liftM_map, simulateQ_map]; simp only [map_eq_bind_pure_comp, bind_assoc, hSub, Function.comp_def, pure_bind]
          conv_rhs => simp [restrictAnsAt, simPrimAdvResImpl]
          exact bind_congr fun x => ih x.1
        · conv_lhs => simp [simPrimAdv, restrictAnsAt]
          conv_rhs => simp [restrictAnsAt, simPrimAdvResImpl]
          exact bind_congr fun a => ih a.1
  unfold eqOnAnsAt at hEq ⊢; rw [hFactor oa₁, hFactor oa₂, hEq]

private def simPrimCoinResImpl {ι₀ : Type} {S₀ : OracleSpec ι₀}
    [BitCodec S₀.Domain] [BitPair S₀]
    {bS₀ : S₀.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt S₀ bS₀) ProbComp
  | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u))
  | .inr pq =>
      (fun x =>
        (⟨x.1, hShort pq x.1 x.2⟩ : { a : S₀.Range pq // ShortAnsAt S₀ bS₀ pq a })) <$>
        MonadAttach.attach (s0Impl pq)

/-- When `s0Impl` always emits `ShortAnsAt S₀ bS₀` answers, `eqOnAnsAt bS₀` implies **exact `=`**
under `simulateQ (simPrimCoin s0Impl)`. -/
theorem eq_simPrimCoin_of_eqOnAnsAt {ι₀ : Type} {S₀ : OracleSpec ι₀}
    [BitCodec S₀.Domain] [BitPair S₀]
    {bS₀ : S₀.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {α : Type} {oa₁ oa₂ : OComp S₀ α}
    (hEq : eqOnAnsAt (spec := S₀) bS₀ oa₁ oa₂) :
    simulateQ (simPrimCoin s0Impl) oa₁ = simulateQ (simPrimCoin s0Impl) oa₂ := by
  have hFactor : ∀ X : OComp S₀ α,
      simulateQ (simPrimCoin s0Impl) X = simulateQ (simPrimCoinResImpl s0Impl hShort) (SimAns S₀ bS₀ X) := by
    intro X; induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | pq
        · simp [simPrimCoin, restrictAnsAt, simPrimCoinResImpl]; exact bind_congr fun r => ih r
        · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt, simPrimCoin]
          rw [simulateQ_bind]; simp [simPrimCoinResImpl]
          rw [show (MonadAttach.attach (s0Impl pq) >>= fun a => simulateQ (simPrimCoinResImpl s0Impl hShort) (simulateQ (restrictAnsAt bS₀) (mx a.1))) =
            (MonadAttach.attach (s0Impl pq) >>= fun a => simulateQ (simPrimCoin s0Impl) (mx a.1)) from bind_congr fun a => (ih a.1).symm]
          exact (WeaklyLawfulMonadAttach.attach_bind_val (x := s0Impl pq) (f := fun u => simulateQ (simPrimCoin s0Impl) (mx u))).symm
  unfold eqOnAnsAt at hEq; rw [hFactor oa₁, hFactor oa₂, hEq]

/-- `IsQueryBoundP` on `.inr (.inr _)` transfers across `simulateQ (simPrimAdv s0Impl W_leaf)`. -/
theorem isQueryBoundP_simPrimAdv_inr {ι₀ ιW : Type} {S₀ : OracleSpec ι₀}
    {W_leaf : OracleSpec ιW}
    (s0Impl : QueryImpl S₀ ProbComp) {α : Type}
    {oa : OComp (S₀ + W_leaf) α} {Q : ℕ}
    (h : IsQueryBoundP oa (fun q => q matches .inr (.inr _)) Q) :
    IsQueryBoundP (simulateQ (simPrimAdv s0Impl W_leaf) oa)
      (fun q : (unifSpec + W_leaf).Domain => q.isRight = true) Q := by
  have hInl0 : ∀ {β : Type} (u : ProbComp β) (k : β → OComp W_leaf α) (c : ℕ),
      (∀ x, IsQueryBoundP (k x) (fun q : (unifSpec + W_leaf).Domain => q.isRight = true) c) →
      IsQueryBoundP ((liftM u : OComp W_leaf β) >>= k) (fun q : (unifSpec + W_leaf).Domain => q.isRight = true) c := by
    intro β u k c hk; rw [← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure x => simpa using hk x
    | query_bind n _ ihu =>
        simp only [liftComp_bind, liftComp_query, bind_assoc]
        change IsQueryBoundP (LOQ W_leaf (.inl n) >>= _) _ c
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun r => ihu r⟩
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure _ => simp
  | query_bind q _ ih =>
      obtain ⟨hPos, hNext⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rcases q with u | (pq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun r => ih r (by simpa using hNext r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        exact hInl0 (s0Impl pq) _ Q fun a => ih a (by simpa using hNext a)
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (hPos.resolve_left (fun h => absurd rfl h)), fun a => by simpa using ih a (by simpa using hNext a)⟩

theorem isQueryBoundP_map_iff {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (oa : OracleComp spec α) (P : spec.Domain → Prop) [DecidablePred P] (Q : ℕ) :
    IsQueryBoundP (f <$> oa) P Q ↔ IsQueryBoundP oa P Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure _ => simp
  | query_bind q _ ih =>
      rw [map_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      exact and_congr_right fun _ => forall_congr' fun r => ih r _

theorem isQueryBoundP_or_add {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp spec α} {P P₀ P₁ : spec.Domain → Prop} [DecidablePred P] [DecidablePred P₀] [DecidablePred P₁]
    {Q₀ Q₁ : ℕ} (hOr : ∀ q, P q → P₀ q ∨ P₁ q) (h₀ : IsQueryBoundP oa P₀ Q₀) (h₁ : IsQueryBoundP oa P₁ Q₁) :
    IsQueryBoundP oa P (Q₀ + Q₁) := by
  induction oa using OracleComp.inductionOn generalizing Q₀ Q₁ with
  | pure _ => simp
  | query_bind q _ ih =>
      obtain ⟨hp0, hn0⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h₀
      obtain ⟨hp1, hn1⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h₁
      rw [isQueryBoundP_query_bind_iff]
      by_cases hPq : P q
      · rcases hOr q hPq with hP0 | hP1
        · have := hp0.resolve_left (not_not.2 hP0)
          refine ⟨Or.inr (by omega), fun r => ?_⟩
          simp only [hPq, ↓reduceIte]
          exact isQueryBoundP_mono_nat (ih r (hn0 r) (hn1 r)) (by cond_solve!)
        · have := hp1.resolve_left (not_not.2 hP1)
          refine ⟨Or.inr (by omega), fun r => ?_⟩
          simp only [hPq, ↓reduceIte]
          exact isQueryBoundP_mono_nat (ih r (hn0 r) (hn1 r)) (by cond_solve!)
      · refine ⟨Or.inl hPq, fun r => ?_⟩
        simp only [hPq, ↓reduceIte]
        exact isQueryBoundP_mono_nat (ih r (hn0 r) (hn1 r)) (by cond_solve!)

theorem isQueryBoundP_restrictAnsAt {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitPair spec]
    (ansBudget : spec.Domain → ℕ) {α : Type} {oa : OComp spec α}
    (P : spec.Domain → Bool) {Q : ℕ} (h : IsQueryBoundP oa (fun q => liftPred P q = true) Q) :
    IsQueryBoundP (SimAns spec ansBudget oa) (fun q => liftPred P q = true) Q := by
  let S' := unifSpec + specAnsAt spec ansBudget
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure _ => simp
  | query_bind q _ ih =>
      obtain ⟨hp, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rcases q with u | wq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        change IsQueryBoundP ((OracleSpec.query (spec := S') (.inl u) : OracleComp S' _) >>= _) _ Q
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp [liftPred]), fun r => ih r (by simpa [liftPred] using hn r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        change IsQueryBoundP ((OracleSpec.query (spec := S') (.inr wq) : OracleComp S' _) >>= _) _ Q
        rw [isQueryBoundP_query_bind_iff]; exact ⟨hp, fun a => ih a.1 (hn a.1)⟩

theorem isQueryBoundP_false_cls1 {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OComp spec α) :
    IsQueryBoundP oa (fun q => liftPred (clsPredOne 1) q = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by rcases q with u | wq <;> simp [liftPred, clsPredOne]), fun r => by simpa using ih r⟩

theorem bind_congr_of_mem_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (oa : OracleComp spec α) {f g : α → OracleComp spec β} (h : ∀ a ∈ support oa, f a = g a) :
    (oa >>= f) = (oa >>= g) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [pure_bind]; exact h a (by simp)
  | query_bind q _ ih =>
      simp only [bind_assoc]; exact bind_congr fun r => ih r fun a ha => h a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)

private theorem ramRunWithin_queries_le_of_qb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (Q : ℕ),
      IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)
        (fun q : (unifSpec + spec).Domain => q.isRight = true) Q →
      ∀ (out : List Bool) (c_end : RAMCfg r),
        some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
        c_end.queries ≤ c.queries + Q
  | 0, _, _, _, _, _, hMem => by simp [ramRunWithin] at hMem
  | fuel + 1, c, Q, hQB, out, c_end, hMem => by
      dsimp only [ramRunWithin, ramStepWithin] at hQB hMem
      rcases hp0 : p[c.pc]? with _ | instr
      · simp [hp0] at hMem
      · simp only [hp0] at hQB hMem; split_ifs at hQB hMem with hPre
        · dsimp only [ramStep] at hQB hMem; rw [hp0] at hQB hMem
          cases instr with
          | const _ _ | bin _ _ _ _ | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
              repeat (simp only [pure_bind] at hQB hMem; split_ifs at hQB hMem)
              all_goals first
                | (simp at hMem; done)
                | (simp only [pure_bind] at hQB hMem
                   exact ramRunWithin_queries_le_of_qb fuel _ Q hQB out c_end hMem)
          | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hMem
          | halt ptr len =>
              repeat (simp only [pure_bind] at hQB hMem; split_ifs at hQB hMem)
              all_goals first
                | (simp at hMem; done)
                | (simp only [pure_bind, support_pure, Set.mem_singleton_iff, Option.some.injEq,
                    Prod.mk.injEq] at hMem
                   rcases hMem with ⟨_, rfl⟩; exact Nat.le_add_right _ _)
          | rand d s =>
              simp only [bind_assoc] at hQB hMem
              obtain ⟨_, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
              rw [mem_support_bind_iff] at hMem; obtain ⟨v, _, hMemV⟩ := hMem
              have hQBV := hn v; simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hQBV
              repeat (simp only [pure_bind] at hQBV hMemV; split_ifs at hQBV hMemV)
              all_goals first
                | (simp at hMemV; done)
                | (simp only [pure_bind] at hQBV hMemV
                   exact ramRunWithin_queries_le_of_qb fuel _ Q hQBV out c_end hMemV)
          | query ptr len outR outLen =>
              dsimp only at hQB hMem; split_ifs at hQB hMem with hFitIn
              · rcases hDec : BitCodec.decode (α := spec.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rem⟩
                · simp [hDec] at hMem
                · simp only [hDec, bind_assoc] at hQB hMem
                  obtain ⟨hPos, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
                  have hQPos : 0 < Q := hPos.resolve_left (fun h => absurd rfl h)
                  rw [mem_support_bind_iff] at hMem; obtain ⟨ans, _, hMemA⟩ := hMem
                  have hQBA := hn ans; simp only [Sum.isRight_inr, ↓reduceIte] at hQBA
                  split_ifs at hQBA hMemA
                  · simp only [pure_bind] at hQBA hMemA; split_ifs at hQBA hMemA
                    · simp only [pure_bind] at hQBA hMemA
                      have := ramRunWithin_queries_le_of_qb fuel _ (Q - 1) hQBA out c_end hMemA
                      dsimp only at this; omega
                    · simp at hMemA
                  · simp at hMemA
              · simp at hMem
        · simp at hMem

/-- Under `ramRunHaltsAt W w p T ... (fuel + 1) c` and `T ≤ T'`, `ramStepWithin` at `T'` agrees
identically with `ramStepWithin` at `T` under `simulateQ (restrictAnsAt ansB)` (no `ShortAnsNonemptyAt`
needed!). -/
theorem restrictAnsAt_ramStepWithin_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitPair W]
    {r w T T' Q S fuel : ℕ} {p : RAMProgram r}
    {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (hH : ramRunHaltsAt W w p T Q S ansB memOK post (fuel + 1) c)
    (hT : T ≤ T') :
    SimAns W ansB
      (ramStepWithin (spec := W) w RAMMacros.none T' p c) =
    SimAns W ansB
      (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
  have hNoFault : .fault ∉ supportAnsAt (spec := W) ansB (ramStepWithin (spec := W) w RAMMacros.none T p c) :=
    fun hf => hH.2.2.2.2.2 .fault hf
  unfold ramStepWithin; rcases hp : p[c.pc]? with _ | instr
  · exact absurd (by simp [supportAnsAt, ramStepWithin, hp]) hNoFault
  · dsimp only; by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
    · have hPre' : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T' := le_trans hPre hT
      simp only [hPre, hPre', ↓reduceIte, simulateQ_bind]
      refine bind_congr_of_mem_support _ fun st hst => ?_
      cases st with
      | fault => simp
      | next c' | halt _ c' =>
          dsimp only; by_cases hPost : c'.time ≤ T
          · simp [hPost, le_trans hPost hT]
          · exfalso; apply hNoFault; unfold supportAnsAt
            simp only [ramStepWithin, hp, hPre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
            exact ⟨_, hst, by simp [hPost]⟩
    · exact absurd (by unfold supportAnsAt; simp [ramStepWithin, hp, hPre]) hNoFault

private theorem ramRunHaltsAt_mono_aux {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitPair W]
    {r w T T' Q Q' S S' : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK memOK' : Finset ℕ → Prop}
    {post post' : List Bool → RAMSnapshot r → Prop} (hT : T ≤ T') (hQ : Q ≤ Q') (hS : S ≤ S')
    (hMem : ∀ s, memOK s → memOK' s) (hPost : ∀ out sn, post out sn → post' out sn) :
    ∀ {fuel fuel' : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansB memOK post fuel c → fuel ≤ fuel' →
      ramRunHaltsAt W w p T' Q' S' ansB memOK' post' fuel' c
  | 0, _, _, hH, _ => False.elim hH
  | _ + 1, 0, _, _, hF => by omega
  | fuel + 1, fuel' + 1, c, hH, hF => by
      have hStepEq := restrictAnsAt_ramStepWithin_eq_of_halts_le hH hT
      obtain ⟨ht, hq, hs, hm, hPre, hNext⟩ := hH
      refine ⟨le_trans ht hT, le_trans hq hQ, le_trans hs hS, hMem _ hm, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK at hPre ⊢; rcases hp : p[c.pc]? with _ | instr
        · simp
        · simp only [hp] at hPre ⊢; cases instr <;> try trivial
          exact ⟨le_trans hPre.1 hQ, le_trans hPre.2.1 hS, hMem _ hPre.2.2⟩
      · have hBranch := hNext st (by unfold supportAnsAt at hst ⊢; rwa [← hStepEq])
        cases st with
        | fault => exact hBranch
        | next c' => exact ramRunHaltsAt_mono_aux hT hQ hS hMem hPost hBranch (by omega)
        | halt _ _ => exact ⟨le_trans hBranch.1 hT, le_trans hBranch.2.1 hQ, le_trans hBranch.2.2.1 hS, hMem _ hBranch.2.2.2.1, hPost _ _ hBranch.2.2.2.2⟩

/-- Monotonicity of `RAMPhaseHaltsStepAt` in `(T, Q, S)`, `memOK`, and `post`. -/
theorem ramPhaseHaltsStepAt_mono {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitPair W]
    {r w T T' Q Q' S S' : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK memOK' : Finset ℕ → Prop}
    {post post' : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansB memOK post snap bs)
    (hT : T ≤ T') (hQ : Q ≤ Q') (hS : S ≤ S') (hMem : ∀ s, memOK s → memOK' s)
    (hPost : ∀ out sn, post out sn → post' out sn) :
    RAMPhaseHaltsStepAt W w p T' Q' S' ansB memOK' post' snap bs :=
  let ⟨c₀, hLoad, hRun⟩ := hH; ⟨c₀, hLoad, ramRunHaltsAt_mono_aux hT hQ hS hMem hPost hRun hT⟩

private abbrev ramPhaseHaltsStepAt_mono_memOK {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hImpl : ∀ s, memOK₁ s → memOK₂ s) (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK₁ post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK₂ post snap bs :=
  ramPhaseHaltsStepAt_mono h le_rfl le_rfl le_rfl hImpl (fun _ _ hp => hp)

private abbrev TopRelNoQ (w r_A T : ℕ)
    (o_L : Option (List Bool × CCfg r_A)) (y : Bool) : Prop :=
  ∃ (out : List Bool) (c_end : CCfg r_A) (y' : Bool) (rem : List Bool),
    o_L = some (out, c_end) ∧ c_end.time ≤ T ∧
    (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
    BitCodec.decode (α := Bool) out = some (y', rem) ∧ y' = y

theorem halts_and_eqOnAnsAt_of_coup_at15 {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitPair spec]
    {r : ℕ} {w T Q addrMax : ℕ} {ansBudget : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (p : RAMProgram r) (dOut : Out) (f : In → OComp spec Out)
    (x : In) {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀)
    (hCoup : CoupPure
      (fun o_L y => ∃ (out : List Bool) (c_end : RAMCfg r) (y' : Out) (rem : List Bool),
          o_L = some (out, c_end) ∧ c_end.time ≤ T ∧ c_end.queries ≤ Q ∧
          (∀ a ∈ c_end.touched, a < addrMax) ∧ BitCodec.decode (α := Out) out = some (y', rem) ∧ y' = y)
      (SimAns spec ansBudget (ramExec (spec := spec) w p T c₀))
      (SimAns spec ansBudget (f x))) :
    RAMPhaseHaltsStepAt spec w p T Q addrMax ansBudget (fun s => ∀ a ∈ s, a < addrMax)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
    eqOnAnsAt (spec := spec) ansBudget (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) (f x) := by
  refine ⟨⟨c₀, hLoad, ?_⟩, (halts_and_eqOnAnsAt_of_coup spec hNE p dOut f x hLoad hCoup).2⟩
  rw [← np_ramRunHaltsAt_iff]
  refine Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt
    spec hNE (fun hSub h2 a ha => h2 a (hSub ha)) fun o ho => ?_
  have ho' : o ∈ support (SimAns spec ansBudget (ramExec (spec := spec) w p T c₀)) := by
    dsimp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt] at ho
    rwa [ramRunWithin_eq_ramExec w p T T c₀ (by omega)] at ho
  obtain ⟨J, h1, _, hR⟩ := hCoup; rw [← h1, support_map] at ho'; obtain ⟨pq, hpq, rfl⟩ := ho'
  obtain ⟨out, c_end, y', rem, hO1, ht, hq, hAd, hDec, -⟩ := hR pq hpq
  exact ⟨out, c_end, hO1, ht, hq, le_trans (Finset.card_le_card fun a ha => Finset.mem_range.2 (hAd a ha)) (by simp), ⟨y', rem, hDec⟩, hAd⟩

theorem halts_and_eqOnAnsAt_of_coup_noQ_at15 {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitPair spec]
    {r : ℕ} {w T Q addrMax : ℕ} {ansBudget : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (p : RAMProgram r) (dOut : Out) (f : In → OComp spec Out)
    (x : In) {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀)
    (hQBEval : IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun q : (unifSpec + spec).Domain => q.isRight = true) Q)
    (hCoup : CoupPure
      (fun o_L y => ∃ (out : List Bool) (c_end : RAMCfg r) (y' : Out) (rem : List Bool),
          o_L = some (out, c_end) ∧ c_end.time ≤ T ∧ (∀ a ∈ c_end.touched, a < addrMax) ∧
          BitCodec.decode (α := Out) out = some (y', rem) ∧ y' = y)
      (SimAns spec ansBudget (ramExec (spec := spec) w p T c₀))
      (SimAns spec ansBudget (f x))) :
    RAMPhaseHaltsStepAt spec w p T Q addrMax ansBudget (fun s => ∀ a ∈ s, a < addrMax)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
    eqOnAnsAt (spec := spec) ansBudget (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) (f x) := by
  have hc0 : c₀.time = 0 ∧ c₀.queries = 0 := by unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; exact ⟨rfl, rfl⟩
  have hEqRun : ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ = ramExec (spec := spec) w p T c₀ :=
    ramRunWithin_eq_ramExec w p T T c₀ (by omega)
  have hEvalEq : evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x =
      (fun o : Option (List Bool × RAMCfg r) => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
      ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ := by
    unfold evalOracleRAM; rw [ramRunPhase_eq_ramExec, hLoad, hEqRun]; dsimp only; rw [map_eq_bind_pure_comp]
    refine bind_congr fun o => by cases o with | none => simp | some oc => dsimp only [Function.comp, decodeOrDefault]; cases BitCodec.decode (α := Out) oc.1 <;> simp
  have hQBRun := (isQueryBoundP_map_iff _ _ (fun q : (unifSpec + spec).Domain => q.isRight = true) Q).1 (hEvalEq ▸ hQBEval)
  obtain ⟨J, h1, h2, hR⟩ := hCoup
  refine halts_and_eqOnAnsAt_of_coup_at15 spec hNE p dOut f x hLoad ⟨J, h1, h2, fun pq hpq => ?_⟩
  obtain ⟨out, c_end, y', rem, hO, ht, hAd, hDec, hY⟩ := hR pq hpq
  have hInSupp := supportAnsAt_subset_support ansBudget (ramRunWithin w RAMMacros.none p T T c₀)
    (show some (out, c_end) ∈ support (SimAns spec ansBudget (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀)) by
      rw [hEqRun, ← h1, ← hO, support_map]; exact Set.mem_image_of_mem Prod.fst hpq)
  have hQEnd : c_end.queries ≤ Q := by have := ramRunWithin_queries_le_of_qb T c₀ Q hQBRun out c_end hInSupp; omega
  exact ⟨out, c_end, y', rem, hO, ht, hQEnd, hAd, hDec, hY⟩

theorem halts_and_eqOnAnsAt_of_coup_noQ {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitPair spec]
    {r : ℕ} {w T Q addrMax : ℕ} {ansBudget : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (p : RAMProgram r) (dOut : Out) (f : In → OComp spec Out)
    (x : In) {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀)
    (hQBEval : IsQueryBoundP
      (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun q : (unifSpec + spec).Domain => q.isRight = true) Q)
    (hCoup : CoupPure
      (fun o_L y =>
        ∃ (out : List Bool) (c_end : RAMCfg r) (y' : Out) (rem : List Bool),
          o_L = some (out, c_end) ∧
          c_end.time ≤ T ∧
          (∀ a ∈ c_end.touched, a < addrMax) ∧
          BitCodec.decode (α := Out) out = some (y', rem) ∧
          y' = y)
      (SimAns spec ansBudget (ramExec (spec := spec) w p T c₀))
      (SimAns spec ansBudget (f x))) :
    RAMPhaseHaltsStepAt spec w p T Q addrMax ansBudget (fun _ => True)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
    eqOnAnsAt (spec := spec) ansBudget
      (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) (f x) :=
  let ⟨hH, hEq⟩ := halts_and_eqOnAnsAt_of_coup_noQ_at15 spec hNE p dOut f x hLoad hQBEval hCoup
  ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) hH, hEq⟩

end TopLevelGadgets

/-! ## §2. Parametric `TopPrologue` & `SubSkel` Interface + Concrete L2 Prologues -/

section ProloguesAndSkeleton

/-- Context-extended `initP0` storing `ctxBits o` (`768`-bit `(idA, (idB, s))`) at `ctxSlotAddr`:
preserved automatically by `IsSavedMemBelow w slotWords 0` whenever `baseInitP0` only reads
addresses `< 4 * bankSz w` and `wordsFor w (ctxBits o).length ≤ slotWords`! -/
@[expose] def ctxExtendedInitP0 {Ctx : Type} {r_A : ℕ} (w slotWords : ℕ)
    (ctxBits : Ctx → List Bool)
    (baseInitP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (o : Ctx) (mem : ℕ → ℕ) (regsA : Fin r_A → ℕ) : Prop :=
  baseInitP0 o mem regsA ∧
  unpackWords w mem (ctxSlotAddr w slotWords) (ctxBits o).length = ctxBits o

theorem ctxExtendedInitP0_pres {Ctx : Type} {r_A : ℕ} {w slotWords : ℕ}
    {ctxBits : Ctx → List Bool}
    {baseInitP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {o : Ctx}
    (hBasePres : ∀ (m₁ m₂ : ℕ → ℕ) (regsA : Fin r_A → ℕ),
      (∀ addr, addr < 4 * bankSz w → m₂ addr = m₁ addr) →
      baseInitP0 o m₁ regsA → baseInitP0 o m₂ regsA)
    (hCtxSlot : wordsFor w (ctxBits o).length ≤ slotWords) :
    ∀ (m₁ m₂ : ℕ → ℕ) (regsA : Fin r_A → ℕ),
      (∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr) →
      ctxExtendedInitP0 w slotWords ctxBits baseInitP0 o m₁ regsA →
      ctxExtendedInitP0 w slotWords ctxBits baseInitP0 o m₂ regsA := by
  intro m₁ m₂ regsA hSaved ⟨hBase, hCtx⟩
  refine ⟨hBasePres m₁ m₂ regsA (fun addr ha => hSaved addr (Or.inl ha)) hBase, ?_⟩
  have hUnpEq : unpackWords w m₂ (ctxSlotAddr w slotWords) (ctxBits o).length =
      unpackWords w m₁ (ctxSlotAddr w slotWords) (ctxBits o).length := by
    refine unpackWords_congr w (ctxSlotAddr w slotWords) (ctxBits o).length fun j hj => ?_
    refine hSaved _ (Or.inr ?_)
    unfold ctxSlotAddr slotBase
    exact ⟨by omega, by omega⟩
  exact hUnpEq.trans hCtx

/-- Context-independent code skeleton of an `AdvSub` coroutine block (`step1AdvSub` and
`step2AdvSub` have identical `(mkCode, mkRetTargets, codeLen, entryOff, qRetOff, numCallers)`
across all `o : Ctx`). -/
structure SubSkel (r_A : ℕ) where
  numCallers : ℕ
  mkRetTargets : ℕ → List ℕ
  hRetLen : ∀ basePC, (mkRetTargets basePC).length = numCallers
  codeLen : ℕ
  entryOff : ℕ
  qRetOff : ℕ
  hEntryOff : entryOff ≤ codeLen
  hQRetOff : qRetOff ≤ codeLen
  mkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → CProg r_A
  hCodeLen : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    (mkCode basePC qUpPC hDonePC midPrimPC faultPC).length = codeLen
  hRetBounds : ∀ basePC t, t ∈ mkRetTargets basePC → basePC ≤ t ∧ t ≤ basePC + codeLen
  hProgAllowed : ∀ {tgtOK : ℕ → Prop} (basePC qUpPC hDonePC midPrimPC faultPC : ℕ),
    tgtOK qUpPC → tgtOK hDonePC → tgtOK midPrimPC → tgtOK faultPC →
    (∀ t, basePC ≤ t → tgtOK t) →
    (∀ t, 21 ≤ t → tgtOK t) →
    ProgAllowed CAllow r_A tgtOK
      (mkCode basePC qUpPC hDonePC midPrimPC faultPC)
  instrBitsBound : ℕ
  hInstrBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    basePC + codeLen + 10 < immCapC →
    qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
    ((mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ instrBitsBound
  timeBudget : ℕ
  queryBudget : ℕ

@[expose] def SubMatchesSkel {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitPair G]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (skel : SubSkel r_A)
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth) : Prop :=
  sub.numCallers = skel.numCallers ∧
  sub.mkRetTargets = skel.mkRetTargets ∧
  sub.codeLen = skel.codeLen ∧
  sub.entryOff = skel.entryOff ∧
  sub.qRetOff = skel.qRetOff ∧
  sub.mkCode = skel.mkCode

/-- Trivial `SubSkel` projection for a single static `AdvSubWhere` (`Ctx = Unit` in L2). -/
@[expose] def skelOfAdvSub {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitPair G]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth) : SubSkel r_A where
  numCallers := sub.numCallers
  mkRetTargets := sub.mkRetTargets
  hRetLen := sub.hRetLen
  codeLen := sub.codeLen
  entryOff := sub.entryOff
  qRetOff := sub.qRetOff
  hEntryOff := sub.hEntryOff
  hQRetOff := sub.hQRetOff
  mkCode := sub.mkCode
  hCodeLen := sub.hCodeLen
  hRetBounds := sub.hRetBounds
  hProgAllowed := sub.hProgAllowed
  instrBitsBound := sub.instrBitsBound
  hInstrBits := sub.hInstrBits
  timeBudget := sub.timeBudget
  queryBudget := sub.queryBudget

theorem subMatchesSkel_self {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitPair G]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth) :
    SubMatchesSkel (skelOfAdvSub sub) sub :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `2`-instruction pre-dispatch boot body (`PC = 6..7` → `dPC = 8`): sets `regW := w` and jumps
past `queryDispatchCode` + `primHubTailCode` to `prolEntryPC`. -/
@[expose] def bootPreBody {r_A : ℕ} (w prolEntryPC : ℕ) : CProg r_A :=
  [ .const regW w, .jump prolEntryPC ]

@[simp] theorem bootPreBody_length {r_A : ℕ} (w prolEntryPC : ℕ) :
    (bootPreBody (r_A := r_A) w prolEntryPC).length = 2 := rfl

private theorem validCapTarget_ge {r_A w prolPC : ℕ} (mode : CapMode) {t : ℕ}
    (ht : 8 + queryDispatchLen mode ≤ t) :
    ValidCapTarget 6 (queryDispatchLen mode) [6 + (bootPreBody (r_A := r_A) w prolPC).length] t :=
  ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩

private theorem validCapTarget_8 {r_A w prolPC : ℕ} (mode : CapMode) :
    ValidCapTarget 6 (queryDispatchLen mode) [6 + (bootPreBody (r_A := r_A) w prolPC).length] 8 :=
  ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩

theorem bootPreBody_progAllowed {r_A : ℕ} {dLen : ℕ} (w prolEntryPC : ℕ)
    (hEntry : 8 + dLen ≤ prolEntryPC) :
    ProgAllowed CAllow r_A
      (ValidCapTarget 6 dLen [8]) (bootPreBody w prolEntryPC) := by
  have p2 : isProtectedCapReg (regW (r_R := rChain) (r_A := r_A)) = false := rfl
  have hV : ValidCapTarget 6 dLen [8] prolEntryPC := ⟨by omega, fun _ hm => by simp at hm; omega⟩
  simp [bootPreBody, ProgAllowed, InstrAllowed, p2, hV]

theorem bootPreBody_progSmallC {r_A w prolEntryPC : ℕ} (hw : w ≤ 192)
    (hEntry : prolEntryPC < immCapC) :
    ProgSmallC (bootPreBody (r_A := r_A) w prolEntryPC) := by
  have hwC : w < immCapC := by unfold immCapC; omega
  simp [bootPreBody, ProgSmallC, InstrSmallC, regSmall_sys, hwC, hEntry]

/-- Combined `ramLoad` + `constBootHeader` + `bootPreBody` execution (`8` steps, `0` `.query`s),
establishing `GlobalStateInv` and exact `(capReg 0, capReg 1)` values when `Fits w cap0`, `Fits w cap1`. -/
theorem bootHeaderAndPre_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r_A w slotWords maxTime cap0 cap1 prolEntryPC : ℕ}
    {p : CProg r_A}
    (G_geom : BankGeom w slotWords)
    (hBoot : ProgAt p 0 (constBootHeader w cap0 cap1 0 0))
    (hPre : ProgAt p 6 (bootPreBody w prolEntryPC))
    (hCap0Fit : Fits w cap0) (hCap1Fit : Fits w cap1)
    (inBits : List Bool) (hInLenFit : Fits w inBits.length)
    (hInWords : 1 + wordsFor w inBits.length ≤ 4 * bankSz w)
    (hMaxTime : 8 ≤ maxTime) :
    ∃ c₀ c_prol : CCfg r_A,
      ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) inBits = some c₀ ∧
      ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c_prol ∧
      GlobalStateInv w c_prol ∧
      c_prol.pc = prolEntryPC ∧
      c_prol.data.regs (capReg 0) = cap0 ∧
      c_prol.data.regs (capReg 1) = cap1 ∧
      (∀ i : Fin rChain, c_prol.data.regs (fR i) = 0) ∧
      (∀ k : Fin r_A, c_prol.data.regs (fA k) = 0) ∧
      c_prol.data.mem 0 = inBits.length ∧
      (∀ j (hj : j < (packBits w inBits).length),
        c_prol.data.mem (1 + j) = (packBits w inBits)[j]) ∧
      (∀ a, 1 + wordsFor w inBits.length ≤ a → c_prol.data.mem a = 0) ∧
      c_prol.queries = 0 ∧
      c_prol.time = 8 := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq; have hlt_pow : w < 2 ^ w := Nat.lt_two_pow_self
  have hPackLen : (packBits w inBits).length = wordsFor w inBits.length := packBits_length hw0 inBits
  have hFitWs1 : Fits w ((packBits w inBits).length + 1) := by unfold Fits; rw [hPackLen]; omega
  let ws := packBits w inBits
  let c₀ : CCfg r_A :=
    { pc := 0, data := ⟨(RAMSnapshot.empty (linkRegs rChain r_A)).data.regs,
        writeWords (RAMSnapshot.empty (linkRegs rChain r_A)).data.mem 0 (inBits.length :: ws)⟩,
      time := 0, queries := 0, touched := (RAMSnapshot.empty (linkRegs rChain r_A)).touched ∪ Finset.range (ws.length + 1) }
  have hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) inBits = some c₀ := by
    unfold ramLoad; simp only [hInLenFit, hFitWs1, and_self, ↓reduceIte]; rfl
  have hDataFits0 := ramDataFits_ramLoad (ramDataFits_empty w (linkRegs rChain r_A)) hLoad
  obtain ⟨c₁, hsB, hpc1, hMem1, hq1, hTc1, ht1, hZ1, hO1, hC01, hC11, hC21, hC31, hFr1⟩ :=
    constBootHeader_exec (spec := spec) hw1 hBoot c₀ rfl (by change 0 + 6 ≤ maxTime; omega)
  let c₂ := RAMCfg.mk 7 (c₁.data.set regW w) (c₁.time + 1) c₁.queries c₁.touched
  let c_prol := RAMCfg.mk prolEntryPC c₂.data (c₂.time + 1) c₂.queries c₂.touched
  have hs6 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ := by
    simpa [c₂, hpc1] using exec_const (spec := spec) c₁ (by rw [hpc1]; exact hPre 0 (by simp)) hlt_pow (by rw [ht1]; dsimp [c₀]; omega)
  have hs7 : ramExec (spec := spec) w p maxTime c₂ = ramExec (spec := spec) w p maxTime c_prol :=
    exec_jump c₂ (hPre 1 (by simp)) (by dsimp [c₂]; rw [ht1]; dsimp [c₀]; omega)
  have hMin0 : min cap0 (2 ^ w - 1) = cap0 := Nat.min_eq_left (by unfold Fits at hCap0Fit; omega)
  have hMin1 : min cap1 (2 ^ w - 1) = cap1 := Nat.min_eq_left (by unfold Fits at hCap1Fit; omega)
  have hGProl : GlobalStateInv w c_prol :=
    { hZero := by dsimp only [c_prol, c₂]; linker_upd; exact hZ1
      hOne := by dsimp only [c_prol, c₂]; linker_upd; exact hO1
      hW := by simp [c_prol, c₂, RAMData.set]
      hMemFits := fun a => by change c₁.data.mem a < 2 ^ w; rw [hMem1]; exact hDataFits0.2 a
      hTouched := fun a ha => by
        change a ∈ c₁.touched at ha; rw [hTc1] at ha
        simp only [c₀, ws, RAMSnapshot.empty, Finset.empty_union, Finset.mem_range, hPackLen] at ha; omega
      hCapsFit := fun cls => by
        dsimp only [c_prol, c₂]; linker_upd; fin_cases cls
        · change Fits w (c₁.data.regs regCap0); rw [hC01, hMin0]; exact hCap0Fit
        · change Fits w (c₁.data.regs regCap1); rw [hC11, hMin1]; exact hCap1Fit
        · change Fits w (c₁.data.regs regCap2); rw [hC21]; simp only [Nat.zero_min]; exact Nat.two_pow_pos w
        · change Fits w (c₁.data.regs regCap3); rw [hC31]; simp only [Nat.zero_min]; exact Nat.two_pow_pos w }
  exact ⟨c₀, c_prol, hLoad, hsB.trans (hs6.trans hs7), hGProl, rfl,
    by dsimp only [c_prol, c₂]; linker_upd; simpa [regCap0, capReg] using hC01.trans hMin0,
    by dsimp only [c_prol, c₂]; linker_upd; simpa [regCap1, capReg] using hC11.trans hMin1,
    fun i => by dsimp only [c_prol, c₂]; linker_upd; exact (hFr1 (fR i) (by linker_not_mem)).trans rfl,
    fun k => by dsimp only [c_prol, c₂]; linker_upd; exact (hFr1 (fA k) (by linker_not_mem)).trans rfl,
    by change c₁.data.mem 0 = _; rw [hMem1]; dsimp [c₀]; rw [writeWords_cons, writeWords_out _ 1 ws 0 (Or.inl (by decide)), Function.update_self],
    fun j hj => by change c₁.data.mem (1 + j) = ws[j]; rw [hMem1]; dsimp [c₀]; rw [writeWords_cons]; exact writeWords_in _ 1 ws j hj,
    fun a ha => by change c₁.data.mem a = 0; rw [hMem1]; dsimp [c₀]; rw [writeWords_out _ 0 (inBits.length :: ws) a (by simp [ws, hPackLen]; omega)]; rfl,
    hq1, by dsimp [c_prol, c₂]; rw [ht1]⟩

/-- Parametric top-level prologue decoupling `closeAdvSub` / `closeCoin1` / `closeCoin2` from
whether `(idA, (idB, s))` and bank-0 initial state come from static constants (L2 `Ctx = Unit`)
or from running Stage-1 `p₁` over `PrimHub` (L3/Main `Ctx = PrefixCtx × St`). -/
structure TopPrologue {ιOut : Type} (spec_out : OracleSpec ιOut)
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode)
    (clsP : Fin 4 → spec_out.Domain → Bool)
    [BitCodec spec_out.Domain] [BitPair spec_out]
    (In_top Ctx : Type) [BitCodec In_top]
    (inBitLen r_A w slotWords depth : ℕ)
    (initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (saveTopSlot28 : Bool) where
  comp : In_top → OComp spec_out Ctx
  numCallers : ℕ
  callerBase : ℕ
  mkRetTargets : ℕ → List ℕ
  hRetLen : ∀ basePC, (mkRetTargets basePC).length = numCallers
  codeLen : ℕ
  mkCode : (basePC nextPC afterDPC faultPC : ℕ) → CProg r_A
  hCodeLen : ∀ basePC nextPC afterDPC faultPC,
    (mkCode basePC nextPC afterDPC faultPC).length = codeLen
  hRetBounds : ∀ basePC t, t ∈ mkRetTargets basePC → basePC ≤ t ∧ t ≤ basePC + codeLen
  hProgAllowed : ∀ {tgtOK : ℕ → Prop} (basePC nextPC afterDPC faultPC : ℕ),
    tgtOK nextPC →
    (∀ off, off ≤ 447 → tgtOK (afterDPC + off)) →
    tgtOK faultPC →
    (∀ t, basePC ≤ t → t ≤ basePC + codeLen → tgtOK t) →
    ProgAllowed CAllow r_A tgtOK
      (mkCode basePC nextPC afterDPC faultPC)
  instrBitsBound : ℕ
  hInstrBits : ∀ basePC nextPC afterDPC faultPC,
    basePC + codeLen + 10 < immCapC →
    nextPC < immCapC → afterDPC + 460 < immCapC → faultPC < immCapC →
    ((mkCode basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤ instrBitsBound
  subTime : Ctx → ℕ
  subQueries : Ctx → ℕ
  totalBudget : ℕ
  totalQueries : ℕ
  exec : ∀ {β : Type}
    {maxTime abortPC dPC faultPC basePC nextPC : ℕ}
    {preRets postRets : List ℕ} {p : CProg r_A}
    (_hMode : ModeSpec mode spec_out w clsP)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ mkRetTargets basePC ++ postRets) faultPC p)
    (_hPreLen : preRets.length = callerBase)
    (_hCallerFit : Fits w (preRets.length + numCallers + postRets.length))
    (_hProg : ProgAt p basePC (mkCode basePC nextPC (dPC + queryDispatchLen mode) faultPC))
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (postReserve : ℕ)
    (K_next : Ctx → OCompAns spec_out ansOut β)
    (x : In_top) (_hInEq : (BitCodec.encode x).length = inBitLen)
    (cap0 cap1 : ℕ) (c_prol : CCfg r_A),
    GlobalStateInv w c_prol →
    c_prol.pc = basePC →
    c_prol.data.regs (capReg 0) = cap0 →
    c_prol.data.regs (capReg 1) = cap1 →
    (∀ i : Fin rChain, c_prol.data.regs (fR i) = 0) →
    (∀ k : Fin r_A, c_prol.data.regs (fA k) = 0) →
    c_prol.data.mem 0 = inBitLen →
    (∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j]) →
    (∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0) →
    c_prol.queries = 0 →
    c_prol.time + totalBudget + postReserve ≤ maxTime →
    (∀ (o : Ctx) (cap0' cap1' : ℕ) (c_next : CCfg r_A),
      GlobalStateInv w c_next →
      InitBelow w (initP0 o) depth c_next →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0' →
      c_next.data.regs (capReg 1) = cap1' →
      cap1' = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_next.time + subTime o + postReserve ≤ maxTime →
      c_next.queries + subQueries o ≤ totalQueries →
      CoupQB clsP Rel_final cap0' cap1'
        (SimExec spec_out ansOut w p maxTime c_next)
        (K_next o)) →
    CoupQB clsP Rel_final cap0 cap1
      (SimExec spec_out ansOut w p maxTime c_prol)
      (SimAns spec_out ansOut (comp x) >>= K_next)

/-- Empty-memory + zero-registers bank-0 predicate (`RAMSnapshot.empty` on banks `0..3` + `fA`). -/
@[expose] def emptyBank0InitP0 {r_A : ℕ} (w : ℕ) (mem : ℕ → ℕ) (regsA : Fin r_A → ℕ) : Prop :=
  (∀ a, a < 4 * bankSz w → mem a = 0) ∧ (∀ k : Fin r_A, regsA k = 0)

private theorem l2Ctx_progSmallC {r_A w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (ctxBits : List Bool) (hCtxSlot : wordsFor w ctxBits.length ≤ slotWords) :
    ProgSmallC (writeConstWordsCode (r := linkRegs rChain r_A) regTmp1 regTmp2
      (ctxSlotAddr w slotWords) (packBits w ctxBits)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hEnd : ctxSlotAddr w slotWords + (packBits w ctxBits).length < immCapC := by
    have hS2 : slotBase w slotWords 2 < immCapC := G_geom.slot_lt_immCap (by decide)
    rw [packBits_length hw0]; unfold ctxSlotAddr slotBase at *; omega
  have hV : ∀ v ∈ packBits w ctxBits, v < immCapC := fun v hv => by
    have := packBits_mem_lt ctxBits hv
    have : 2 ^ w ≤ immCapC := by
      unfold immCapC; have := G_geom.hw_hi; bound_solve
    omega
  exact writeConstWordsCode_progSmallC regTmp1 regTmp2 (regSmall_sys _) (regSmall_sys _) _ _ hEnd hV

private theorem l2CtxJump_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {r_A w slotWords maxTime basePC nextPC : ℕ} {p : CProg r_A}
    (G_geom : BankGeom w slotWords) (ctxBits : List Bool)
    (hCtxSlot : wordsFor w ctxBits.length ≤ slotWords)
    (hProg : ProgAt p basePC (writeConstWordsCode (r := linkRegs rChain r_A)
      regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++ [ .jump nextPC ]))
    (c : CCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hTime : c.time + (3 * (packBits w ctxBits).length + 1) ≤ maxTime) :
    ∃ c_next : CCfg r_A,
      ramExec (spec := spec_out) w p maxTime c = ramExec (spec := spec_out) w p maxTime c_next ∧
      GlobalStateInv w c_next ∧ c_next.pc = nextPC ∧
      c_next.data.mem = writeWords c.data.mem (ctxSlotAddr w slotWords) (packBits w ctxBits) ∧
      c_next.queries = c.queries ∧ c_next.time ≤ c.time + 3 * (packBits w ctxBits).length + 1 ∧
      ∀ rg : CReg r_A, rg ≠ regTmp1 → rg ≠ regTmp2 →
        c_next.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hBankPos := bankSz_pos w; have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit
  have hCtxEnd : ctxSlotAddr w slotWords + (packBits w ctxBits).length ≤ 15 * bankSz w := by
    rw [packBits_length hw0]; unfold ctxSlotAddr slotBase; omega
  obtain ⟨hWr, hJmp0⟩ := ProgAt.split_append hProg
  obtain ⟨c₁, hs1, hpc1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
    writeConstWordsCode_exec (spec := spec_out) (maxTime := maxTime) regTmp1 regTmp2 (by linker_ne)
      (packBits w ctxBits) (ctxSlotAddr w slotWords) basePC c hWr
      (fun v hv => packBits_mem_lt ctxBits hv) (by unfold Fits; omega) hpc (by omega)
  let c_next := RAMCfg.mk nextPC c₁.data (c₁.time + 1) c₁.queries c₁.touched
  have hs2 : ramExec (spec := spec_out) w p maxTime c₁ = ramExec (spec := spec_out) w p maxTime c_next := by
    simpa [c_next, hpc1] using exec_jump (spec := spec_out) c₁
      (by rw [hpc1]; exact (by simpa [writeConstWordsCode_length, Nat.add_assoc] using hJmp0 : ProgAt p _ [.jump nextPC]) 0 (by simp))
      (by omega)
  refine ⟨c_next, hs1.trans hs2,
    { hZero := (hFr1 regZero (by linker_ne) (by linker_ne)).trans hGInv.hZero
      hOne := (hFr1 regOne (by linker_ne) (by linker_ne)).trans hGInv.hOne
      hW := (hFr1 regW (by linker_ne) (by linker_ne)).trans hGInv.hW
      hMemFits := fun a => by change c₁.data.mem a < 2 ^ w; rw [hMem1]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a
      hTouched := fun a ha => by rcases Finset.mem_union.1 (hTc1 ha) with hc | hctx; exact hGInv.hTouched a hc; rw [Finset.mem_Ico] at hctx; omega
      hCapsFit := fun cls => by rw [hFr1 (capReg cls) (by linker_ne) (by linker_ne)]; exact hGInv.hCapsFit cls },
    rfl, hMem1, hq1, by dsimp [c_next]; omega, hFr1⟩

/-- **Concrete L2 Challenger Prologue (`l2AdvPrologue`):** writes static `ctxBits` (`768` bits, or
`[]` if unused) into `ctxSlotAddr w slotWords` (`3 * wordsFor w ctxBits.length + 1` instructions,
`0` queries) and jumps to `nextPC`. -/
@[expose] def l2AdvPrologue {ιOut : Type} {spec_out : OracleSpec ιOut}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {r_A w slotWords depth : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (callerBase subBudget subQ : ℕ)
    (ctxBits : List Bool)
    (hCtxSlot : wordsFor w ctxBits.length ≤ slotWords) :
    TopPrologue spec_out ansOut mode clsP Unit Unit 0 r_A w slotWords depth
      (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w)) false where
  comp _ := pure ()
  numCallers := 0
  callerBase := callerBase
  mkRetTargets _ := []
  hRetLen _ := rfl
  codeLen := 3 * (packBits w ctxBits).length + 1
  mkCode _ nextPC _ _ :=
    writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++
      [ .jump nextPC ]
  hCodeLen _ _ _ _ := by simp [writeConstWordsCode_length]
  hRetBounds _ _ hm := by simp at hm
  hProgAllowed _ nextPC _ _ hNext _ _ _ :=
    progAllowed_append (writeConstWordsCode_progAllowed regTmp1 regTmp2 rfl rfl (ctxSlotAddr w slotWords) (packBits w ctxBits))
      (by simp [ProgAllowed, InstrAllowed, hNext])
  instrBitsBound := 500 * (3 * (packBits w ctxBits).length + 1)
  hInstrBits _ nextPC _ _ _ hNext _ _ := by
    have hSm : ProgSmallC (writeConstWordsCode (r := linkRegs rChain r_A) regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++ [ .jump nextPC ]) :=
      progSmallC_append (l2Ctx_progSmallC G_geom ctxBits hCtxSlot) (by simp [ProgSmallC, InstrSmallC, hNext])
    simpa [writeConstWordsCode_length] using ramInstrBits_sum_le_of_progSmallC hSm
  subTime _ := subBudget
  subQueries _ := subQ
  totalBudget := 3 * (packBits w ctxBits).length + 1 + subBudget
  totalQueries := subQ
  exec {_ maxTime _ _ _ basePC nextPC _ _ p} _ _ _ _ hProg Rel_final postReserve K_next
      x _ cap0 cap1 c_prol hGInv hpc hCap0 hCap1 hFR0 hFA0 hM0 _ hMZero hQ0 hTime hCont := by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    obtain ⟨c_next, hs, hGN, hpcN, hMemN, hqN, htN, hFrN⟩ :=
      l2CtxJump_exec (spec_out := spec_out) (maxTime := maxTime) G_geom ctxBits hCtxSlot hProg c_prol hpc hGInv (by omega)
    have hInitBelow : InitBelow w (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w) ()) depth c_next := by
      have hMul : (4 + depth) * bankSz w ≤ 12 * bankSz w := by bound_solve
      refine ⟨⟨⟨fun a ha => ?_, fun k => (hFrN (fA k) (by linker_ne) (by linker_ne)).trans (hFA0 k)⟩,
          by rw [hMemN]; exact unpackWords_writeWords_packBits hw0 _ _ ctxBits⟩,
        fun a _ ha => ?_, fun i _ _ => (hFrN (fR i) (by linker_ne) (by linker_ne)).trans (hFR0 i)⟩
      · dsimp only; rw [hMemN, writeWords_out _ _ _ a (by unfold ctxSlotAddr slotBase; omega)]
        by_cases ha0 : a = 0; subst ha0; exact hM0; exact hMZero a (by rw [wordsFor_zero]; omega)
      · rw [hMemN, writeWords_out _ _ _ a (by unfold ctxSlotAddr slotBase; omega)]
        exact hMZero a (by rw [wordsFor_zero]; have := G_geom.bank_ge_four; omega)
    have hStep := hCont () cap0 cap1 c_next hGN hInitBelow hpcN
      ((hFrN (capReg 0) (by linker_ne) (by linker_ne)).trans hCap0)
      ((hFrN (capReg 1) (by linker_ne) (by linker_ne)).trans hCap1) rfl (fun h => by cases h)
      (by omega) (by rw [hqN, hQ0]; omega)
    intro hB0 hB1; rw [hs]; simpa using hStep (by simpa using hB0) (by simpa using hB1)

/-- **Concrete L2 PRG Distinguisher Prologue (`l2CoinPrologue`):** copies the `inBitLen`-bit
challenge `rc` from `mem[1..]` into `topSlot28 w slotWords`, zeros `mem[0 .. 1 + wordsFor w inBitLen]`,
writes `ctxBits` into `ctxSlotAddr w slotWords`, and jumps to `nextPC`. -/
@[expose] def l2CoinPrologue {ιOut : Type} {spec_out : OracleSpec ιOut}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {In_c : Type} [BitCodec In_c] {inBitLen r_A w slotWords depth : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8) (callerBase subBudget subQ : ℕ)
    (hInSlot : wordsFor w inBitLen ≤ 2 * slotWords) (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (ctxBits : List Bool) (hCtxSlot : wordsFor w ctxBits.length ≤ slotWords) :
    TopPrologue spec_out ansOut mode clsP In_c Unit inBitLen r_A w slotWords depth
      (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w)) true where
  comp _ := pure ()
  numCallers := 0
  callerBase := callerBase
  mkRetTargets _ := []
  hRetLen _ := rfl
  codeLen := 18 + 3 * (packBits w ctxBits).length
  mkCode basePC nextPC _ _ :=
    let nw := wordsFor w inBitLen
    [ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen nw ] ++
    copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
    zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + nw) (basePC + 11) ++
    writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++
    [ .jump nextPC ]
  hCodeLen _ _ _ _ := by simp [copyWordsCode_length, zeroWordsCode_length, writeConstWordsCode_length]; omega
  hRetBounds _ _ hm := by simp at hm
  hProgAllowed basePC nextPC _ _ hNext _ _ hIn := by
    have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
    have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
    have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
    have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
    have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
    have p19 : isProtectedCapReg (regCur (r_R := rChain) (r_A := r_A)) = false := rfl
    repeat' (with_reducible apply progAllowed_append)
    · simp [ProgAllowed, InstrAllowed, p10, p14, p11]
    · simp [copyWordsCode, ProgAllowed, InstrAllowed, p19, p16, p17,
        hIn (basePC + 3 + 8) (by omega) (by omega), hIn (basePC + 3 + 1) (by omega) (by omega)]
    · exact zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11) rfl rfl
        (hIn (basePC + 11 + 2) (by omega) (by omega)) (hIn (basePC + 11 + 6) (by omega) (by omega))
    · exact writeConstWordsCode_progAllowed regTmp1 regTmp2 rfl rfl (ctxSlotAddr w slotWords) (packBits w ctxBits)
    · simp [ProgAllowed, InstrAllowed, hNext]
  instrBitsBound := 500 * (18 + 3 * (packBits w ctxBits).length)
  hInstrBits basePC nextPC _ _ hEnd hNext _ _ := by
    have hT28 : topSlot28 w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
    have hB4 : 4 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
    have hSm : ProgSmallC
        (([ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen (wordsFor w inBitLen) ] : CProg r_A) ++
        copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
        zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11) ++
        writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++
        [ .jump nextPC ]) :=
      progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, show (1 : ℕ) < immCapC by unfold immCapC; decide, hT28, show wordsFor w inBitLen < immCapC by omega])
        (copyWordsCode_progSmallC _ _ _ _ _ _ _ (basePC + 3) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
        (zeroWordsCode_progSmallC _ _ _ _ 0 (1 + wordsFor w inBitLen) (basePC + 11) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega) (by omega)))
        (l2Ctx_progSmallC G_geom ctxBits hCtxSlot))
        (by simp [ProgSmallC, InstrSmallC, hNext])
    have hSum := ramInstrBits_sum_le_of_progSmallC hSm
    simp only [List.length_append, copyWordsCode_length, zeroWordsCode_length, writeConstWordsCode_length,
      List.length_cons, List.length_nil] at hSum
    dsimp only; omega
  subTime _ := subBudget
  subQueries _ := subQ
  totalBudget := 11 * wordsFor w inBitLen + 3 * (packBits w ctxBits).length + 13 + subBudget
  totalQueries := subQ
  exec {_ maxTime _ _ _ basePC nextPC _ _ p} _ _ _ _ hProg Rel_final postReserve K_next
      x hInEq cap0 cap1 c_prol hGInv hpc hCap0 hCap1 hFR0 hFA0 _ hMIn hMZero hQ0 hTime hCont := by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hBankPos := bankSz_pos w; have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit
    let nw := wordsFor w inBitLen
    have hPackXLen : (packBits w (BitCodec.encode x)).length = nw := by rw [packBits_length hw0, hInEq]
    have hT28B15 : topSlot28 w slotWords + nw ≤ 15 * bankSz w := by unfold topSlot28 slotBase; omega
    have hProgR : ProgAt p basePC (([ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen nw ] : CProg r_A) ++
        (copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
        (zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + nw) (basePC + 11) ++
        (writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++ [ .jump nextPC ])))) := by
      simpa only [List.append_assoc] using hProg
    obtain ⟨hHd, hR1⟩ := progAt_split_off (basePC + 3) hProgR rfl
    obtain ⟨hCp0, hR2⟩ := progAt_split_off (basePC + 11) hR1 (by simp only [copyWordsCode_length])
    obtain ⟨hZr0, hWrJ⟩ := progAt_split_off (basePC + 17) hR2 (by simp only [zeroWordsCode_length])
    let bHd : CProg r_A := [ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen nw ]
    have hs3 := ramExec_straight (spec := spec_out) (w := w) (maxTime := maxTime) (is := bHd) hHd hpc
      ⟨by unfold Fits; have := G_geom.hw_lo; exact Nat.one_lt_two_pow (by omega), by unfold Fits; omega, by unfold Fits; omega, trivial⟩ (by dsimp [bHd]; omega)
    let s3 : CCfg r_A := ⟨basePC + 3, straightData bHd c_prol.data, c_prol.time + 3, c_prol.queries, c_prol.touched⟩
    have hs3' : ramExec (spec := spec_out) w p maxTime c_prol = ramExec (spec := spec_out) w p maxTime s3 := by simpa [s3, bHd, straightTouched] using hs3
    have hS3Mem : s3.data.mem = c_prol.data.mem := straightData_mem_of_no_store bHd c_prol.data rfl
    have hS3AP : s3.data.regs regAPtr = 1 := by dsimp only [s3, bHd, straightData]; linker_upd
    have hS3OP : s3.data.regs regOutPtr = topSlot28 w slotWords := by dsimp only [s3, bHd, straightData]; linker_upd
    have hS3AL : s3.data.regs regALen = nw := by dsimp only [s3, bHd, straightData]; linker_upd
    have hFr3 : ∀ rg : CReg r_A, rg ∉ ([regAPtr, regOutPtr, regALen] : List _) → s3.data.regs rg = c_prol.data.regs rg :=
      fun rg hrg => straightData_regs_of_not_mem bHd c_prol.data rg hrg
    have hCR : CopyWordsRegs (r := linkRegs rChain r_A) regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 := by constructor <;> linker_ne
    obtain ⟨c_cp, hsCp, hpcCp, hMemCp, hqCp, hTcCp, htCp, hFrCp⟩ :=
      copyWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hCR hCp0 s3 rfl
        ((hFr3 regOne (by linker_not_mem)).trans hGInv.hOne) (by rw [hS3AP, hS3AL, hS3OP]; left; unfold topSlot28 slotBase; omega)
        (by rw [hS3AP, hS3AL]; unfold Fits; dsimp [nw] at *; omega) (by rw [hS3OP, hS3AL]; unfold Fits; dsimp [nw] at *; omega) (by rw [hS3AL]; dsimp [s3, nw] at *; omega)
    have hNDZ : List.Nodup ([regZero, regOne, regTmp1, regTmp2] : List (CReg r_A)) := by
      simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]; exact ⟨by linker_not_mem, by linker_not_mem, by linker_not_mem⟩
    obtain ⟨c_zr, hsZr, hpcZr, hMemZr, hqZr, hTcZr, htZr, hFrZr⟩ :=
      zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) regZero regOne regTmp1 regTmp2 hNDZ 0 (1 + nw) (basePC + 11)
        (by unfold Fits; dsimp [nw] at *; omega) hZr0 c_cp hpcCp
        ((hFrCp regZero (by linker_ne) (by linker_ne) (by linker_ne)).trans ((hFr3 regZero (by linker_not_mem)).trans hGInv.hZero))
        ((hFrCp regOne (by linker_ne) (by linker_ne) (by linker_ne)).trans ((hFr3 regOne (by linker_not_mem)).trans hGInv.hOne))
        (by rw [hS3AL] at htCp; dsimp [s3] at htCp; omega)
    have hFrZrAll : ∀ rg : CReg r_A, rg ∉ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List _) → c_zr.data.regs rg = c_prol.data.regs rg :=
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; rcases hrg with ⟨h1, h2, h3, h4, h5, h6⟩
        exact (hFrZr rg h5 h6).trans ((hFrCp rg h4 h5 h6).trans (hFr3 rg (by simp [h1, h2, h3])))
    have hGZr : GlobalStateInv w c_zr :=
      globalStateInv_of_frame hGInv hFrZrAll (by linker_not_mem) (by linker_not_mem) (by linker_not_mem) (fun _ => by linker_not_mem)
        (fun a => by
          rw [hMemZr]; dsimp [zeroMemRange]; split_ifs
          · exact Nat.two_pow_pos w
          · rw [hMemCp, hS3AP, hS3OP, hS3AL, hS3Mem]; dsimp [copyWordsMem]; split_ifs <;> exact hGInv.hMemFits _)
        (fun a ha => by
          rw [hTcZr] at ha; simp only [Finset.mem_union, Finset.mem_Ico] at ha
          rcases ha with haCp | haZ
          · have haCp' := hTcCp haCp; rw [hS3AP, hS3OP, hS3AL] at haCp'; dsimp [s3] at haCp'
            simp only [Finset.mem_union, Finset.mem_Ico] at haCp'; rcases haCp' with (hc | hs) | hd; exact hGInv.hTouched a hc; omega; omega
          · omega)
    obtain ⟨c_next, hsWrJ, hGN, hpcN, hMemN, hqN, htN, hFrN⟩ :=
      l2CtxJump_exec (spec_out := spec_out) (maxTime := maxTime) G_geom ctxBits hCtxSlot hWrJ c_zr (by omega) hGZr
        (by rw [hS3AL] at htCp; dsimp [s3] at htCp; omega)
    have hFrAll : ∀ rg : CReg r_A, rg ∉ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List _) → c_next.data.regs rg = c_prol.data.regs rg :=
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; rcases hrg with ⟨h1, h2, h3, h4, h5, h6⟩
        exact (hFrN rg h5 h6).trans (hFrZrAll rg (by simp [h1, h2, h3, h4, h5, h6]))
    have hInitBelow : InitBelow w (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w) ()) depth c_next := by
      have hMul : (4 + depth) * bankSz w ≤ 12 * bankSz w := by bound_solve
      have hZeroLow : ∀ a < 12 * bankSz w, c_next.data.mem a = 0 := fun a ha => by
        rw [hMemN, writeWords_out _ _ _ a (by unfold ctxSlotAddr slotBase; omega), hMemZr]
        dsimp [zeroMemRange]; split_ifs with hz; rfl
        rw [hMemCp, hS3AP, hS3OP, hS3AL, hS3Mem]; dsimp [copyWordsMem]; split_ifs with hc
        unfold topSlot28 slotBase at hc; omega; exact hMZero a (by omega)
      exact ⟨⟨⟨fun a ha => hZeroLow a (by omega), fun k => (hFrAll (fA k) (by linker_not_mem)).trans (hFA0 k)⟩,
          by rw [hMemN]; exact unpackWords_writeWords_packBits hw0 _ _ ctxBits⟩,
        fun a _ haHi => hZeroLow a (by omega), fun i _ _ => (hFrAll (fR i) (by linker_not_mem)).trans (hFR0 i)⟩
    have hUnpSlot28 : unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x := by
      have hMemEq : unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen =
          unpackWords w (writeWords c_prol.data.mem (topSlot28 w slotWords) (packBits w (BitCodec.encode x))) (topSlot28 w slotWords) inBitLen :=
        unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j hj => by
          rw [hMemN, writeWords_out _ _ _ _ (by rw [packBits_length hw0]; unfold topSlot28 ctxSlotAddr slotBase at *; omega), hMemZr]
          dsimp [zeroMemRange]; split_ifs with hz; unfold topSlot28 slotBase at hz; omega
          rw [hMemCp, hS3AP, hS3OP, hS3AL, hS3Mem]; dsimp [copyWordsMem]; split_ifs with hc
          · rw [Nat.add_sub_cancel_left, writeWords_in _ _ _ j (by rw [hPackXLen]; exact hj)]; exact hMIn j (by rw [hPackXLen]; exact hj)
          · omega
      rw [hMemEq, ← hInEq]; exact unpackWords_writeWords_packBits hw0 _ _ (BitCodec.encode x)
    have hStep := hCont () cap0 cap1 c_next hGN hInitBelow hpcN
      ((hFrAll (capReg 0) (by linker_not_mem)).trans hCap0) ((hFrAll (capReg 1) (by linker_not_mem)).trans hCap1) rfl (fun _ => hUnpSlot28)
      (by rw [hS3AL] at htCp; dsimp [s3] at htCp; omega)
      (by rw [hqN, hqZr, hqCp]; dsimp [s3]; rw [hQ0]; omega)
    intro hB0 hB1; rw [hs3', hsCp, hsZr, hsWrJ]; simpa using hStep (by simpa using hB0) (by simpa using hB1)

section TopPrefixHelpers

variable {ιOut : Type} {spec_out : OracleSpec ιOut}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  [BitCodec spec_out.Domain] [BitPair spec_out]
  {In_top Ctx : Type} [BitCodec In_top] {inBitLen r_A w slotWords depth : ℕ}
  {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {save28 : Bool}

private theorem topRetTargets_ge
    (prol : TopPrologue spec_out ansOut mode clsP In_top Ctx inBitLen r_A w slotWords depth initP0 save28)
    (skel : SubSkel r_A) {lo prolPC subBasePC : ℕ} {extra : List ℕ}
    (hProl : lo ≤ prolPC) (hSub : lo ≤ subBasePC) (hExtra : ∀ t ∈ extra, lo ≤ t) :
    ∀ t ∈ skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ extra, lo ≤ t := by
  intro t ht; simp only [List.mem_append] at ht
  rcases ht with (h1 | h2) | h3
  · exact le_trans hSub (skel.hRetBounds subBasePC t h1).1
  · exact le_trans hProl (prol.hRetBounds prolPC t h2).1
  · exact hExtra t h3

private theorem topRetTargets_lt
    (prol : TopPrologue spec_out ansOut mode clsP In_top Ctx inBitLen r_A w slotWords depth initP0 save28)
    (skel : SubSkel r_A) {hi prolPC subBasePC : ℕ} {extra : List ℕ}
    (hProl : prolPC + prol.codeLen < hi) (hSub : subBasePC + skel.codeLen < hi)
    (hExtra : ∀ t ∈ extra, t < hi) :
    ∀ t ∈ skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ extra, t < hi := by
  intro t ht; simp only [List.mem_append] at ht
  rcases ht with (h1 | h2) | h3
  · exact lt_of_le_of_lt (skel.hRetBounds subBasePC t h1).2 hSub
  · exact lt_of_le_of_lt (prol.hRetBounds prolPC t h2).2 hProl
  · exact hExtra t h3

private theorem topPrefix_sum_le (G_geom : BankGeom w slotWords)
    (prol : TopPrologue spec_out ansOut mode clsP In_top Ctx inBitLen r_A w slotWords depth initP0 save28)
    {q_prim q_chal prolPC nextPC afterDPC abortPC : ℕ} {retTargets : List ℕ}
    (hAfter : afterDPC = 8 + queryDispatchLen mode) (hModeLen : afterDPC ≤ 21)
    (hProlSm : prolPC < immCapC) (hAbSm : abortPC < immCapC)
    (hRetFit : retTargets.length < 2 ^ 64) (hRetSm : ∀ t ∈ retTargets, t < immCapC)
    (hProlEndSm : prolPC + prol.codeLen + 10 < immCapC) (hNextSm : nextPC < immCapC) :
    ((constBootHeader (r_R := rChain) (r_A := r_A) w q_prim q_chal 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
      primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 afterDPC retTargets abortPC ++
      prol.mkCode prolPC nextPC afterDPC abortPC).map ramInstrBits).sum ≤
      500 * (456 + queryDispatchLen mode + 2 * retTargets.length) + prol.instrBitsBound := by
  have hB1C : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hB2C : hubBuf2Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hImm : 500 < immCapC := by unfold immCapC; decide
  have s0 := ramInstrBits_sum_le_of_progSmallC (constBootHeader_progSmallC (r_R := rChain) (r_A := r_A)
    (w := w) (cap0 := q_prim) (cap1 := q_chal) (cap2 := 0) (cap3 := 0) G_geom.hw_hi)
  have s1 := ramInstrBits_sum_le_of_progSmallC (bootPreBody_progSmallC (r_A := r_A) G_geom.hw_hi hProlSm)
  have s2 := ramInstrBits_sum_le_of_progSmallC (queryDispatchCode_progSmallC (n_q := 2 ^ w - 1) mode
    (regALen (r_R := rChain) (r_A := r_A)) regOutLen abortPC 8 G_geom.hw_hi (regSmall_sys _) (regSmall_sys _) hAbSm (by omega))
  have s3 := ramInstrBits_sum_le_of_progSmallC (primHubTailCode_progSmallC (r_A := r_A) hrChain
    (hubBuf1Addr w) (hubBuf2Addr w) 8 afterDPC retTargets abortPC hB1C hB2C (by omega) (by omega) hAbSm hRetFit hRetSm)
  have s4 := prol.hInstrBits prolPC nextPC afterDPC abortPC hProlEndSm hNextSm (by omega) hAbSm
  simp only [constBootHeader_length, bootPreBody_length, queryDispatchCode_length, primHubTailCode_length] at s0 s1 s2 s3
  simp only [List.map_append, List.sum_append]; omega

private theorem topEnd_sum_le {r_A w slotWords topHDonePC : ℕ}
    (G_geom : BankGeom w slotWords) (hPC : topHDonePC + 8 < immCapC) :
    ((canonBoolHaltCode (r_A := r_A) w slotWords topHDonePC ++ abortHaltCode w slotWords).map ramInstrBits).sum ≤ 500 * 11 := by
  have h1 := ramInstrBits_sum_le_of_progSmallC (canonBoolHaltCode_progSmallC (r_A := r_A) (basePC := topHDonePC) G_geom hPC)
  have h2 := ramInstrBits_sum_le_of_progSmallC (abortHaltCode_progSmallC (r_A := r_A) G_geom)
  simp only [canonBoolHaltCode_length, abortHaltCode_length] at h1 h2; list_sum_solve

private theorem closeTop_boot_prol_at15
    {T_linked Q_syn abortPC prolPC nextPC cap0 cap1 postRes : ℕ}
    {preRets postRets : List ℕ} {p : CProg r_A}
    (G_geom : BankGeom w slotWords) (hNE : ShortAnsNonemptyAt spec_out ansOut)
    (hMode : ModeSpec mode spec_out w clsP)
    (prol : TopPrologue spec_out ansOut mode clsP In_top Ctx inBitLen r_A w slotWords depth initP0 save28)
    (H_hub : HubCtx hrChain w T_linked abortPC 8 mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ prol.mkRetTargets prolPC ++ postRets) abortPC p)
    (hPreLen : preRets.length = prol.callerBase)
    (hCallerFit : Fits w (preRets.length + prol.numCallers + postRets.length))
    (hPBoot : ProgAt p 0 (constBootHeader w cap0 cap1 0 0))
    (hPPre : ProgAt p 6 (bootPreBody w prolPC))
    (hPProl : ProgAt p prolPC (prol.mkCode prolPC nextPC (8 + queryDispatchLen mode) abortPC))
    (hCap0Fit : Fits w cap0) (hCap1Fit : Fits w cap1)
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (hInLenFit : Fits w inBitLen) (hInWords : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hTime : 8 + prol.totalBudget + postRes ≤ T_linked)
    (k_sub : Ctx → OComp spec_out Bool)
    (hSynAll : IsQueryBoundP (evalOracleRAM (spec := spec_out) w RAMMacros.none p false T_linked x)
      (fun q : (unifSpec + spec_out).Domain => q.isRight = true) Q_syn)
    (hSem0 : IsQueryBoundP (SimAns spec_out ansOut (prol.comp x >>= k_sub))
      (fun q => liftPred (clsP 0) q = true) cap0)
    (hSem1 : IsQueryBoundP (SimAns spec_out ansOut (prol.comp x >>= k_sub))
      (fun q => liftPred (clsP 1) q = true) cap1)
    (hCont : ∀ (o : Ctx) (cap0' cap1' : ℕ) (c_next : CCfg r_A),
      GlobalStateInv w c_next → InitBelow w (initP0 o) depth c_next →
      c_next.pc = nextPC → c_next.data.regs (capReg 0) = cap0' →
      c_next.data.regs (capReg 1) = cap1' → cap1' = cap1 →
      (save28 = true → unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_next.time + prol.subTime o + postRes ≤ T_linked →
      c_next.queries + prol.subQueries o ≤ prol.totalQueries →
      CoupQB clsP (TopRelNoQ w r_A T_linked) cap0' cap1'
        (SimExec spec_out ansOut w p T_linked c_next)
        (SimAns spec_out ansOut (k_sub o))) :
    RAMPhaseHaltsStepAt spec_out w p T_linked Q_syn (15 * bankSz w) ansOut
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) ∧
    eqOnAnsAt (spec := spec_out) ansOut
      (evalOracleRAM (spec := spec_out) w RAMMacros.none p false T_linked x) (prol.comp x >>= k_sub) := by
  obtain ⟨c₀, c_prol, hLoad0, hsBoot, hGProl, hpcProl, hC0P, hC1P, hFRP, hFAP, hM0P, hMInP, hMAftP, hQP, hTP⟩ :=
    bootHeaderAndPre_exec (spec := spec_out) (maxTime := T_linked) G_geom hPBoot hPPre hCap0Fit hCap1Fit
      (BitCodec.encode x) (by rwa [hInEq]) (by rwa [hInEq]) (by omega)
  have hCoupQB := prol.exec hMode H_hub hPreLen hCallerFit hPProl (TopRelNoQ w r_A T_linked) postRes
    (fun o => SimAns spec_out ansOut (k_sub o))
    x hInEq cap0 cap1 c_prol hGProl hpcProl hC0P hC1P hFRP hFAP
    (by rwa [hInEq] at hM0P) hMInP (by rwa [hInEq] at hMAftP) hQP (by omega) hCont
  rw [simulateQ_bind] at hSem0 hSem1
  exact halts_and_eqOnAnsAt_of_coup_noQ_at15 spec_out hNE p false (fun y => prol.comp y >>= k_sub) x hLoad0 hSynAll
    (by rw [hsBoot, simulateQ_bind]; exact hCoupQB hSem0 hSem1)

end TopPrefixHelpers

end ProloguesAndSkeleton

/-! ## §3. Top-Level Challenger Closer (`closeAdvSub` & `closeAdvSub_single`) -/

section TopChallengerCloser

/-- `7`-instruction top-level challenger query entry stub: branches to `abortPC` if `capReg 1 = 0`,
otherwise saves `regOutLen` into `regTopQLen` and prepares `(regAPtr, regALen, regAOut, regHubCaller)`
for `hubLiftInrRawEntryPC 21` (`clsL = 1`), writing `BitCodec.encode ⟨wq, a⟩` into `topSlot28 w slotWords`. -/
@[expose] def topChalUpCode {r_A : ℕ} (w slotWords topCallerID abortPC : ℕ) :
    CProg r_A :=
  [ .branch (.eq (capReg 1) regZero) abortPC,
    .copy regAPtr regOutPtr,
    .copy regALen regOutLen,
    .copy regTopQLen regOutLen,
    .const regAOut (topSlot28 w slotWords),
    .const (regHubCaller hrChain) topCallerID,
    .jump (hubLiftInrRawEntryPC 21) ]

@[simp] theorem topChalUpCode_length {r_A : ℕ} (w slotWords topCallerID abortPC : ℕ) :
    (topChalUpCode (r_A := r_A) w slotWords topCallerID abortPC).length = 7 := rfl

theorem topChalUpCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords topCallerID abortPC : ℕ)
    (hHub : tgtOK (hubLiftInrRawEntryPC 21)) (hAb : tgtOK abortPC) :
    ProgAllowed CAllow r_A tgtOK
      (topChalUpCode w slotWords topCallerID abortPC) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
  have p12 : isProtectedCapReg (regAOut (r_R := rChain) (r_A := r_A)) = false := rfl
  have pQL : isProtectedCapReg (regTopQLen (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pHC : isProtectedCapReg (regHubCaller (r_A := r_A) hrChain) = false :=
    not_isProtectedCapReg_fR _
  simp [topChalUpCode, ProgAllowed, InstrAllowed, p10, p11, p12, pQL, pHC, hHub, hAb]

theorem topChalUpCode_progSmallC {r_A w slotWords topCallerID abortPC : ℕ}
    (G_geom : BankGeom w slotWords) (hID : topCallerID < immCapC) (hAb : abortPC < immCapC) :
    ProgSmallC (topChalUpCode (r_A := r_A) w slotWords topCallerID abortPC) := by
  have hT28 : topSlot28 w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  have rsQL : RegSmall (regTopQLen (r_A := r_A)) = true := regSmall_fR_chain _
  have rsHC : RegSmall (regHubCaller (r_A := r_A) hrChain) = true := regSmall_fR_chain _
  have rsC1 : RegSmall (capReg (r_R := rChain) (r_A := r_A) 1) = true := regSmall_cap 1
  have hHub : hubLiftInrRawEntryPC 21 < immCapC := by
    unfold hubLiftInrRawEntryPC immCapC; decide
  simp [topChalUpCode, ProgSmallC, InstrSmallC, regSmall_sys, rsQL, rsHC, rsC1, hT28, hID, hHub, hAb]

/-- Per-challenger-query linked step cost at the top of `closeAdvSub`: covers `topChalUpCode` (`7`),
`hubExec_liftInrRaw` (`≤ 75 + 2 * (topCallerID + 1) + 12 * nw_q + 12 * nw_qa`),
`dropPrefixPackCode` (`≤ 21 * nAns_W + 5`), and `.jump` (`1`). -/
@[expose] def topChalStepCost (w numCallers n_W nAns_W : ℕ) : ℕ :=
  90 + 2 * (numCallers + 1) + 12 * wordsFor w n_W + 12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W

/-- Assembled single-hub `CapMode.twoSum` challenger program (`dPC = 8, afterDPC = 21`). -/
@[expose] def closeAdvSubProg {ιOut : Type} {spec_out : OracleSpec ιOut}
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool} {Ctx : Type}
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (midPrimHubPC : ℕ → ℕ)
    (prol : TopPrologue spec_out ansOut .twoSum clsP Unit Ctx 0 r_A w slotWords depth
      initP0 false)
    (skel : SubSkel r_A)
    (q_prim q_chal : ℕ) : CProg r_A :=
  let topCallerID := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (topCallerID + 1)
  let prolPC := 21 + hubTailLen
  let subBasePC := prolPC + prol.codeLen
  let topQUpPC := subBasePC + skel.codeLen
  let topQRetPC := topQUpPC + 7
  let topHDonePC := topQRetPC + 26
  let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ [topQRetPC]
  constBootHeader w q_prim q_chal 0 0 ++
  bootPreBody w prolPC ++
  queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++
  primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++
  prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++
  skel.mkCode subBasePC topQUpPC topHDonePC (midPrimHubPC 21) abortPC ++
  topChalUpCode w slotWords topCallerID abortPC ++
  (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++
    [ .jump (subBasePC + skel.qRetOff) ]) ++
  canonBoolHaltCode w slotWords topHDonePC ++
  abortHaltCode w slotWords

/-- Challenger-query (`.inr (.inr _)`) fuel capper on `unifSpec + (S₀ + W_leaf)` returning `pure false`
when fuel hits `0`, leaving coin (`.inl _`) and primitive (`.inr (.inl _)`) queries untouched. -/
@[expose] def capInrChal {ι₀ ιW : Type} {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    (fuel : ℕ) (oa : OComp (S₀ + W_leaf) Bool) :
    OComp (S₀ + W_leaf) Bool :=
  OracleComp.construct
    (C := fun _ => ℕ → OComp (S₀ + W_leaf) Bool)
    (fun b _ => pure b)
    (fun q _ rec st =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + (S₀ + W_leaf)) (.inl u) :
            OComp (S₀ + W_leaf) _) >>= fun r => rec r st
      | .inr (.inl pq) =>
          (OracleSpec.query (spec := unifSpec + (S₀ + W_leaf)) (.inr (.inl pq)) :
            OComp (S₀ + W_leaf) _) >>= fun a => rec a st
      | .inr (.inr wq) =>
          match st with
          | 0 => pure false
          | st' + 1 =>
              (OracleSpec.query (spec := unifSpec + (S₀ + W_leaf)) (.inr (.inr wq)) :
                OComp (S₀ + W_leaf) _) >>= fun a => rec a st')
    oa fuel

section CapInrChalHelpers

variable {ι₀ ιW : Type} {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
  [BitCodec S₀.Domain] [BitPair S₀]
  [BitCodec W_leaf.Domain] [BitPair W_leaf]

private theorem isQueryBoundP_restrictAnsAt_capInrChal_inl
    (bS₀ : S₀.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    {fuel m : ℕ} {oa : OComp (S₀ + W_leaf) Bool}
    (h : IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) oa)
      (fun q => liftPred (clsPredTwoSum 0) q = true) m) :
    IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (capInrChal fuel oa))
      (fun q => liftPred (clsPredTwoSum 0) q = true) m := by
  induction oa using OracleComp.inductionOn generalizing fuel m with
  | pure _ => simp [capInrChal]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt] at h ⊢
        exact ⟨h.1, fun r => ih r (h.2 r)⟩
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
        exact ⟨h.1, fun a => ih a.1 (h.2 a)⟩
      · cases fuel with
        | zero => simp [capInrChal]
        | succ fuel' =>
            simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
              simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
              Function.comp, pure_bind] at h ⊢
            exact ⟨h.1, fun a => ih a.1 (h.2 a)⟩

private theorem isQueryBoundP_bind_capInrChal_inl {Ctx : Type}
    (bS₀ : S₀.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (X : OComp (S₀ + W_leaf) Ctx)
    (k : Ctx → OComp (S₀ + W_leaf) Bool) {fuel m : ℕ}
    (h : IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (X >>= k))
      (fun q => liftPred (clsPredTwoSum 0) q = true) m) :
    IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
        (X >>= fun o => capInrChal fuel (k o)))
      (fun q => liftPred (clsPredTwoSum 0) q = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure o =>
      simpa only [pure_bind] using
        isQueryBoundP_restrictAnsAt_capInrChal_inl bS₀ bChal (by simpa only [pure_bind] using h)
  | query_bind q mx ih =>
      rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h ⊢; dsimp only [restrictAnsAt] at h ⊢
      rcases q with u | (pq | wq)
      · exact ⟨h.1, fun r => ih r (h.2 r)⟩
      · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
        exact ⟨h.1, fun a => ih a.1 (h.2 a)⟩
      · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
        exact ⟨h.1, fun a => ih a.1 (h.2 a)⟩

private theorem isQueryBoundP_restrictAnsAt_capInrChal_inr
    (bS₀ : S₀.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (fuel : ℕ) (oa : OComp (S₀ + W_leaf) Bool) :
    IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (capInrChal fuel oa))
      (fun q => liftPred (clsPredTwoSum 1) q = true) fuel := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp [capInrChal]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · simp [capInrChal, OracleComp.construct_query_bind, restrictAnsAt, liftPred, clsPredTwoSum]
        exact fun r => ih r fuel
      · simp [capInrChal, OracleComp.construct_query_bind, restrictAnsAt, map_eq_bind_pure_comp,
          bind_assoc, Function.comp, pure_bind, liftPred, clsPredTwoSum]
        exact fun a _ => ih a fuel
      · cases fuel with
        | zero => simp [capInrChal]
        | succ fuel' =>
            simp [capInrChal, OracleComp.construct_query_bind, restrictAnsAt, map_eq_bind_pure_comp,
              bind_assoc, Function.comp, pure_bind, liftPred, clsPredTwoSum]
            exact fun a _ => ih a fuel'

private theorem isQueryBoundP_bind_zero_left {ι : Type} {S : OracleSpec ι} {α β : Type}
    {P : S.Domain → Prop} [DecidablePred P] {X : OracleComp S α} {k : α → OracleComp S β} {m : ℕ}
    (hX : IsQueryBoundP X P 0) (hk : ∀ a, IsQueryBoundP (k a) P m) :
    IsQueryBoundP (X >>= k) P m := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind q _ ih =>
      obtain ⟨hPos, hNext⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hX
      have hNotP : ¬ P q := hPos.resolve_right (by omega)
      rw [bind_assoc]
      refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl hNotP, fun r => ?_⟩
      simp only [hNotP, ↓reduceIte]
      exact ih r (by simpa [hNotP] using hNext r)

/-- Identity law for `foldSub` when `simPrim = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim` and
`stepGame` caps `.inr wq` queries at `st` (returning `pure false` at `0`), matching `capInrChal st`. -/
private theorem foldSub_topChal_cap_eq
    (bS₀ : S₀.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (oa : OComp (S₀ + W_leaf) Bool) :
    ∀ st : ℕ,
      foldSub (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim
        (fun (wq : W_leaf.Domain) (st : ℕ) K_after =>
          match st with
          | 0 => pure false
          | st' + 1 =>
              (OracleSpec.query
                (spec := unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
                (.inr (.inr wq)) :
                OCompAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) _) >>=
                fun ansW =>
                  K_after ⟨ansW.1, (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2⟩ st')
        (fun b _ => pure b)
        (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) oa) st =
      SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
        (capInrChal st oa) := by
  let S_ans := unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
  let simP := (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim
  let stepG : (wq : W_leaf.Domain) → ℕ → (({ a : W_leaf.Range wq // ShortAnsAt W_leaf bChal wq a } → ℕ → OracleComp S_ans Bool) → OracleComp S_ans Bool) :=
    fun wq st K_after => match st with
      | 0 => pure false
      | st' + 1 =>
        (OracleSpec.query (spec := S_ans) (.inr (.inr wq)) : OracleComp S_ans _) >>= fun ansW =>
          K_after ⟨ansW.1, (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2⟩ st'
  let kh : Bool → ℕ → OracleComp S_ans Bool := fun b _ => pure b
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; rfl
  | query_bind q mx ih =>
      intro st; rcases q with u | (pq | wq)
      · dsimp only [capInrChal]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact bind_congr fun r => ih r st
      · dsimp only [capInrChal]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        change (simP pq >>= fun ans => foldSub simP stepG kh (simulateQ (restrictAnsAt (ansBudgetSum bS₀ bChal)) (mx ans.1)) st) = _
        dsimp only [simP, primEnv_l2Adv]
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        exact bind_congr fun (ansW : S_ans.Range (.inr (.inl pq))) => ih ansW.1 st
      · cases st with
        | zero =>
            dsimp only [capInrChal]
            simp only [OracleComp.construct_query_bind, simulateQ_pure, simulateQ_bind, simulateQ_spec_query,
              restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]; rfl
        | succ st' =>
            dsimp only [capInrChal]
            simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
            change (stepG wq (st' + 1) (fun ans s' => foldSub simP stepG kh (simulateQ (restrictAnsAt (ansBudgetSum bS₀ bChal)) (mx ans.1)) s')) = _
            dsimp only [stepG]; exact bind_congr fun (ansW : S_ans.Range (.inr (.inr wq))) => ih ansW.1 st'

end CapInrChalHelpers

/-- **`closeAdvSub`:** links any `TopPrologue` + `depth ≤ 8` `AdvSubWhere` family over `S₀ + W_leaf`
(handling BOTH `ambEnv_l2Adv` where `S₀ = Prim` AND `ambEnv_l3Adv` where `S₀ = Base + Prim`!)
into a single-hub `OracleWordRAM` computation `g : Unit → OComp (S₀ + W_leaf) Bool`
with **unconditional syntactic `IsQueryBoundP`** on `.inr (.inl _)` (`q_prim`) and `.inr (.inr _)`
(`q_chal`), `TargetRAMWithin (S₀ + W_leaf) w 0`, and `eqOnAnsAt` equivalence to
`prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ())` (no syntactic `q_chal` pre-bound
required on `sub`; `simPrimAdv_capInrChal_eq_of_isQueryBoundP` strips `capInrChal q_chal` after
`simPrimAdv` from semantic `IsQueryBoundP`!). -/
theorem closeAdvSub_prog_at15 {ι₀ ιP₀ : Type} {S₀ : OracleSpec ι₀} {Prim : OracleSpec ιP₀}
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec W_leaf.Domain] [BitPair W_leaf]
    {bS₀ : S₀.Domain → ℕ} {bPrim : Prim.Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    (AE : AmbEnv Prim bPrim S₀ bS₀ (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum)
    (hSimAmbEq : AE.simAmb = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim)
    {Ctx : Type} {n_W nAns_W r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNE : ShortAnsNonemptyAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords)
    (hSlotAns : wordsFor w nAns_W ≤ slotWords)
    (hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w)
    (hFitQA : Fits w (n_W + nAns_W + 1))
    (prol : TopPrologue (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
      Unit Ctx 0 r_A w slotWords depth initP0 false)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) → AdvSubWhere (G := W_leaf) AE bChal n_W (fun _ => True) Unit r_A w slotWords
      (initP0 o) depth)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (q_prim q_chal : ℕ)
    (hFitQPrim : Fits w q_prim) (hFitQChal : Fits w q_chal)
    (hCallersFit : skel.numCallers + prol.numCallers + 1 < 2 ^ 64)
    (hProgLenSmall : 535 + 2 * (skel.numCallers + prol.numCallers) +
      prol.codeLen + skel.codeLen < immCapC)
    (hProlNoChal : IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (prol.comp ()))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0)
    (hQBPrim : IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
        (prol.comp () >>= fun o => (sub o).comp ()))
      (fun q => liftPred (clsPredTwoSum 0) q = true) q_prim) :
    let topCallerID := skel.numCallers + prol.numCallers
    let T_linked := 8 + prol.totalBudget +
      (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      500 * (515 + 2 * topCallerID) + 800
    let p := closeAdvSubProg AE.PE.midPrimHubPC prol skel q_prim q_chal
    let g : Unit → OComp (S₀ + W_leaf) Bool :=
      fun () => evalOracleRAM (spec := S₀ + W_leaf) w RAMMacros.none p false T_linked ()
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim ∧
    ramProgramBits p + (BitCodec.encode false).length ≤ D_linked ∧
    RAMPhaseHaltsStepAt (S₀ + W_leaf) w p T_linked (q_chal + q_prim) (15 * bankSz w)
      (ansBudgetSum bS₀ bChal) (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode ()) ∧
    eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
      (g ()) (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ())) := by
  intro topCallerID T_linked D_linked p g
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hBank4 := G_geom.bank_ge_four
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := G_geom.hw_lo; bound_solve
  let hubTailLen := 448 + 2 * (topCallerID + 1); let prolPC := 21 + hubTailLen
  let subBasePC := prolPC + prol.codeLen; let topQUpPC := subBasePC + skel.codeLen
  let topQRetPC := topQUpPC + 7; let topHDonePC := topQRetPC + 26; let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ [topQRetPC]
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  have hRetLen : retTargets.length = topCallerID + 1 := by simp [retTargets, skel.hRetLen, prol.hRetLen, topCallerID]; omega
  let postBody :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++
    prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++
    skel.mkCode subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC ++
    topChalUpCode w slotWords topCallerID abortPC ++
    (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++ [ .jump (subBasePC + skel.qRetOff) ]) ++
    canonBoolHaltCode w slotWords topHDonePC ++ abortHaltCode w slotWords
  have hpEq : p = constBootHeader w q_prim q_chal 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody := by
    dsimp only [p, closeAdvSubProg, postBody, topCallerID, hubTailLen, prolPC, subBasePC, topQUpPC, topQRetPC, topHDonePC, abortPC, retTargets]
    simp only [List.append_assoc]
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe21 : ∀ t, 21 ≤ t → tgtOK t := fun _ ht => validCapTarget_ge .twoSum ht
  have hEntryOffLe := skel.hEntryOff; have hQRetOffLe := skel.hQRetOff; have hMidOff := AE.PE.hMidHubOff 21
  have hGeProl : 21 ≤ prolPC := Nat.le_add_right 21 _
  have hGeSub : 21 ≤ subBasePC := le_trans hGeProl (Nat.le_add_right _ _)
  have hGeUp : 21 ≤ topQUpPC := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeRet : 21 ≤ topQRetPC := le_trans hGeUp (Nat.le_add_right _ _)
  have hGeHD : 21 ≤ topHDonePC := le_trans hGeRet (Nat.le_add_right _ _)
  have hGeAb : 21 ≤ abortPC := le_trans hGeHD (Nat.le_add_right _ _)
  have hPreAllow : ProgAllowed CAllow r_A tgtOK (bootPreBody w prolPC) :=
    bootPreBody_progAllowed w prolPC hGeProl
  have hPostAllow : ProgAllowed CAllow r_A tgtOK postBody := by
    dsimp only [postBody]; repeat' (with_reducible apply progAllowed_append)
    · exact primHubTailCode_progAllowed hrChain _ _ 8 21 retTargets abortPC (validCapTarget_8 .twoSum) (hTgtGe21 _ hGeAb)
        (fun t ht _ => hTgtGe21 t ht) fun t ht =>
          hTgtGe21 t (topRetTargets_ge prol skel hGeProl hGeSub (fun _ h => by simp at h; subst h; exact hGeRet) t ht)
    · exact prol.hProgAllowed prolPC (subBasePC + skel.entryOff) 21 abortPC
        (hTgtGe21 _ (le_trans hGeSub (Nat.le_add_right _ _))) (fun _ _ => hTgtGe21 _ (Nat.le_add_right 21 _))
        (hTgtGe21 _ hGeAb) (fun t ht _ => hTgtGe21 t (le_trans hGeProl ht))
    · exact skel.hProgAllowed subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC
        (hTgtGe21 _ hGeUp) (hTgtGe21 _ hGeHD) (hTgtGe21 _ hMidOff.1) (hTgtGe21 _ hGeAb) (fun t ht => hTgtGe21 t (le_trans hGeSub ht)) hTgtGe21
    · exact topChalUpCode_progAllowed w slotWords topCallerID abortPC (hTgtGe21 _ (by unfold hubLiftInrRawEntryPC; omega)) (hTgtGe21 _ hGeAb)
    · exact dropPrefixPackCode_progAllowed _ _ topQRetPC (fun t ht _ => hTgtGe21 t (le_trans hGeRet ht))
    · simp [ProgAllowed, InstrAllowed, hTgtGe21 (subBasePC + skel.qRetOff) (le_trans hGeSub (Nat.le_add_right _ _))]
    · exact canonBoolHaltCode_progAllowed w slotWords topHDonePC (hTgtGe21 _ (le_trans hGeHD (Nat.le_add_right _ _)))
    · exact abortHaltCode_progAllowed w slotWords
  have hAbortGe : 6 + (bootPreBody (r_A := r_A) w prolPC).length + queryDispatchLen .twoSum ≤ abortPC := by
    dsimp [bootPreBody_length, queryDispatchLen, abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega
  have hSynInl : IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim := by
    dsimp only [g]
    rw [hpEq]; exact singleHub_isQueryBoundP_twoSum_inl S₀ W_leaf hw1 hAbortGe hPreAllow hPostAllow false ()
  have hSynInr : IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal := by
    dsimp only [g]
    rw [hpEq]; exact singleHub_isQueryBoundP_twoSum_inr S₀ W_leaf hw1 hAbortGe hPreAllow hPostAllow false ()
  have hSynAll : IsQueryBoundP (g ()) (fun q => q.isRight = true) (q_chal + q_prim) :=
    isQueryBoundP_or_add (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hSynInr hSynInl
  have hpLen : p.length = 515 + 2 * topCallerID + prol.codeLen + skel.codeLen := by
    rw [hpEq]; dsimp only [postBody, bootPreBody, retTargets]
    simp only [List.length_append, constBootHeader_length, queryDispatchCode_length, hDispLen, primHubTailCode_length,
      skel.hRetLen, prol.hRetLen, prol.hCodeLen, skel.hCodeLen, topChalUpCode_length, dropPrefixPackCode_length,
      canonBoolHaltCode_length, abortHaltCode_length, List.length_cons, List.length_nil]
    dsimp only [topCallerID]; omega
  have hDescLe : ramProgramBits p + (BitCodec.encode false).length ≤ D_linked := by
    have hAllPC : abortPC + 15 < immCapC := by
      dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen, topCallerID]
      omega
    have sPfx := topPrefix_sum_le (q_prim := q_prim) (q_chal := q_chal) (prolPC := prolPC)
      (nextPC := subBasePC + skel.entryOff) (afterDPC := 21) (abortPC := abortPC) (retTargets := retTargets)
      G_geom prol (by simp [hDispLen]) (by decide)
      (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC] at hAllPC; omega)
      (by omega) (by rw [hRetLen]; exact hCallersFit)
      (topRetTargets_lt prol skel
        (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC] at hAllPC; omega)
        (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC] at hAllPC; omega)
        (fun _ h => by simp at h; subst h; dsimp [abortPC, topHDonePC] at hAllPC; omega))
      (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC] at hAllPC; omega)
      (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC] at hAllPC; omega)
    have sSkel := skel.hInstrBits subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC
      (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC] at hAllPC; omega)
      (by dsimp [abortPC, topHDonePC, topQRetPC] at hAllPC; omega)
      (by dsimp [abortPC] at hAllPC; omega) (by unfold immCapC; omega) (by omega)
    have sUp := ramInstrBits_sum_le_of_progSmallC (topChalUpCode_progSmallC (r_A := r_A) G_geom
      (topCallerID := topCallerID) (abortPC := abortPC)
      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_of_lt_of_le hCallersFit (by unfold immCapC; norm_num))) (by omega))
    have sDrop := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
      (p₁ := dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC)
      (p₂ := [ .jump (subBasePC + skel.qRetOff) ])
      (dropPrefixPackCode_progSmallC (r_A := r_A) (G_geom.slot_lt_immCap (s := 28) (by decide))
        (G_geom.slot_lt_immCap (s := 30) (by decide)) (by dsimp [abortPC, topHDonePC] at hAllPC; omega))
      (by simp only [ProgSmallC, List.mem_singleton, forall_eq, InstrSmallC]
          dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC] at hAllPC; omega))
    have sEnd := topEnd_sum_le (r_A := r_A) (topHDonePC := topHDonePC) G_geom (by dsimp [abortPC] at hAllPC; omega)
    simp only [hDispLen, hRetLen, topChalUpCode_length, List.length_append, dropPrefixPackCode_length,
      List.length_cons, List.length_nil] at sPfx sUp sDrop
    have hMapSum : (p.map ramInstrBits).sum ≤ 500 * (469 + 2 * (skel.numCallers + prol.numCallers + 1)) +
        prol.instrBitsBound + skel.instrBitsBound + 500 * 7 + 500 * 26 + 500 * 11 := by
      rw [hpEq]; dsimp only [postBody, topCallerID] at sPfx sUp sDrop sEnd ⊢
      simp only [List.map_append, List.sum_append] at sPfx sDrop sEnd ⊢; omega
    exact le_trans (ramProgramBits_linkRegs_le (by rw [hpLen]; dsimp only [topCallerID]; omega) hMapSum)
      (by dsimp only [D_linked, topCallerID]; clear * -; omega)
  have hProgR := progAt_of_eq_zero (show p = constBootHeader w q_prim q_chal 0 0 ++ (bootPreBody w prolPC ++ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++ (prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++ (skel.mkCode subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC ++ (topChalUpCode w slotWords topCallerID abortPC ++ (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++ ([ .jump (subBasePC + skel.qRetOff) ] ++ (canonBoolHaltCode w slotWords topHDonePC ++ abortHaltCode w slotWords))))))))) by rw [hpEq]; dsimp only [postBody]; simp only [List.append_assoc])
  obtain ⟨hPBoot, hR1⟩ := progAt_split_off 6 hProgR (by simp only [constBootHeader_length])
  obtain ⟨hPPre, hR2⟩ := progAt_split_off 8 hR1 (by simp only [bootPreBody_length])
  obtain ⟨hPDisp, hR3⟩ := progAt_split_off 21 hR2 (by simp only [queryDispatchCode_length, hDispLen])
  obtain ⟨hPTail, hR4⟩ := progAt_split_off prolPC hR3 (by simp only [primHubTailCode_length, hRetLen]; rfl)
  obtain ⟨hPProl, hR5⟩ := progAt_split_off subBasePC hR4 (by simp only [prol.hCodeLen]; rfl)
  obtain ⟨hPSkel, hR6⟩ := progAt_split_off topQUpPC hR5 (by simp only [skel.hCodeLen]; rfl)
  obtain ⟨hPUp, hR7⟩ := progAt_split_off topQRetPC hR6 (by simp only [topChalUpCode_length]; rfl)
  obtain ⟨hPDrop, hR8⟩ := progAt_split_off (topQRetPC + 25) hR7 (by simp only [dropPrefixPackCode_length])
  obtain ⟨hPRetJmp, hR9⟩ := progAt_split_off topHDonePC hR8 (by simp only [List.length_singleton]; rfl)
  obtain ⟨hPHalt, hPAb⟩ := progAt_split_off abortPC hR9 (by simp only [canonBoolHaltCode_length]; rfl)
  have hMode : ModeSpec .twoSum (S₀ + W_leaf) w clsPredTwoSum := modeSpec_twoSum S₀ W_leaf hw1
  have H_hub : HubCtx hrChain w T_linked abortPC 8 .twoSum (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) retTargets abortPC p :=
    mkTopHubCtx G_geom (by decide) hPDisp hPTail (by rw [hRetLen]; exact lt_of_lt_of_le hCallersFit hPow64)
  let stepCost := topChalStepCost w topCallerID n_W nAns_W; let postReserve := q_chal * stepCost + 10
  have hSem0 := isQueryBoundP_bind_capInrChal_inl (fuel := q_chal) bS₀ bChal (prol.comp ()) (fun o => (sub o).comp ()) hQBPrim
  have hSem1 : IsQueryBoundP (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))) (fun q => liftPred (clsPredTwoSum 1) q = true) q_chal := by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_zero_left hProlNoChal (fun o => isQueryBoundP_restrictAnsAt_capInrChal_inr bS₀ bChal q_chal ((sub o).comp ()))
  have hMain := closeTop_boot_prol_at15 (postRes := postReserve) G_geom hNE hMode prol H_hub
    (by rw [skel.hRetLen, hProlCaller])
    (by rw [skel.hRetLen]; simp only [List.length_singleton]; exact lt_of_lt_of_le hCallersFit hPow64)
    hPBoot hPPre hPProl hFitQPrim hFitQChal () rfl (Nat.two_pow_pos w)
    (by rw [wordsFor_zero]; omega) (by dsimp [T_linked, postReserve, stepCost]; omega)
    (fun o => capInrChal q_chal ((sub o).comp ())) hSynAll hSem0 hSem1
    fun o cap0' cap1' c_next hGNext hInitB hpcN hCap0N hCap1N hCap1Eq _ hTimeN _ => by
      obtain ⟨hNumEq, hRetEq, _, hEntEq, hQREq, hMkEq⟩ := hSkelMatch o; have hSubTB := hSubTime o
      let parentReserve : ℕ → ℕ := fun st => st * stepCost + 10
      let stepGame_top : (wq : W_leaf.Domain) → ℕ →
          (({ a : W_leaf.Range wq // ShortAnsAt W_leaf bChal wq a } → ℕ → OCompAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) Bool) →
            OCompAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) Bool) := fun wq st K_after =>
        match st with
        | 0 => pure false
        | st' + 1 =>
          OQA (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (.inr (.inr wq)) >>=
            fun ansW => K_after ⟨ansW.1, (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2⟩ st'
      rw [← hCap1Eq, ← foldSub_topChal_cap_eq bS₀ bChal ((sub o).comp ()) cap1', ← hSimAmbEq]
      have H_sub : HubCtx hrChain w T_linked abortPC 8 .twoSum (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
          ((sub o).mkRetTargets subBasePC ++ (prol.mkRetTargets prolPC ++ [topQRetPC])) abortPC p := by
        rw [hRetEq, ← List.append_assoc]; exact H_hub
      refine (sub o).exec hMode H_sub (by rw [hNumEq, List.length_append, prol.hRetLen, List.length_singleton]; exact lt_of_lt_of_le hCallersFit hPow64)
        (hMkEq.symm ▸ hPSkel) (TopRelNoQ w r_A T_linked) parentReserve (fun st c => c.data.regs (capReg 1) = st)
        (fun {st c₁ c₂} hInv hAbv _ => (hAbv (capReg 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by rw [AE.hPE_QB.hPrimCls0]; decide, rfl⟩))))).trans hInv)
        stepGame_top (fun b _ => pure b)
        (fun wq st cap0_u cap1_u bRem _ c_up K_after _ hWQLen hGUp hPInv hCap0U hCap1U hpcUp hOPUp hOLUp hUnpUp hTimeUp _ hResume => ?_)
        (fun b st cap0_d cap1_d _ c_done hGDone _ _ _ hpcDone hFitDone hIcoDone hDecDone hTimeDone _ => ?_)
        () cap1' cap0' cap1' c_next hGNext hInitB hCap1N hCap0N hCap1N (by rw [hpcN, hEntEq]) (by rw [hSubAIn0 o]; rfl)
        (by dsimp [parentReserve, postReserve] at hTimeN ⊢; rw [hCap1Eq]; omega)
      · cases cap1_u with
        | zero =>
            have hStEq : st = 0 := hPInv.symm.trans hCap1U; subst hStEq; intro _ _
            let c_ab := RAMCfg.mk abortPC c_up.data (c_up.time + 1) c_up.queries c_up.touched
            have hsBr : ramExec (spec := S₀ + W_leaf) w p T_linked c_up = ramExec (spec := S₀ + W_leaf) w p T_linked c_ab := by
              simpa [c_ab, hpcUp] using exec_branch_eq_true (spec := S₀ + W_leaf) c_up (by rw [hpcUp]; exact hPUp 0 (by simp))
                (by rw [hCap1U, hGUp.hZero]) (by dsimp [parentReserve] at hTimeUp; omega)
            obtain ⟨c_end, hsEnd, htEnd, _, hTcEnd, hDecEnd⟩ := abortHaltCode_exec_at15 (spec := S₀ + W_leaf) (maxTime := T_linked) G_geom hPAb
              c_ab rfl ⟨hGUp.hZero, hGUp.hOne, hGUp.hW, hGUp.hMemFits, hGUp.hTouched, hGUp.hCapsFit⟩ (by dsimp [c_ab, parentReserve] at hTimeUp ⊢; omega)
            rw [hsBr, hsEnd, simulateQ_pure]; dsimp only [stepGame_top]
            exact CoupPure.pure ⟨[false], c_end, false, [], rfl, by dsimp [c_ab] at htEnd; dsimp [parentReserve] at hTimeUp; omega, hTcEnd, hDecEnd, rfl⟩
        | succ cap1' =>
            have hStEq : st = cap1' + 1 := hPInv.symm.trans hCap1U; subst hStEq; intro hB0 hB1
            dsimp only [stepGame_top] at hB0 hB1 ⊢
            obtain ⟨_, hNext1⟩ := isQueryBoundP_inr_step (spec := specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (liftPred (clsPredTwoSum 1)) (.inr wq) _ (cap1' + 1) hB1
            obtain ⟨_, hNext0⟩ := isQueryBoundP_inr_step (spec := specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (liftPred (clsPredTwoSum 0)) (.inr wq) _ cap0_u hB0
            simp only [show liftPred (clsPredTwoSum 1) (.inr (.inr wq : (S₀ + W_leaf).Domain)) = true from rfl, ↓reduceIte, Nat.add_sub_cancel] at hNext1
            simp only [show liftPred (clsPredTwoSum 0) (.inr (.inr wq : (S₀ + W_leaf).Domain)) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hNext0
            have hStepBudget : c_up.time + bRem + cap1' * stepCost + stepCost + 10 ≤ T_linked := by
              dsimp only [parentReserve] at hTimeUp
              have : (cap1' + 1) * stepCost = cap1' * stepCost + stepCost := by nat_ring
              omega
            let qLen := (BitCodec.encode wq).length
            have hUpSlotEnd : upGQSlot w slotWords depth + wordsFor w qLen ≤ 15 * bankSz w := by
              have hSW : wordsFor w qLen ≤ 2 * slotWords := le_trans (wordsFor_mono w (le_trans hWQLen (Nat.le_add_right _ _))) hSlotQA
              unfold upGQSlot slotBase
              have h32 : (3 + 3 * depth + 2) * slotWords ≤ 32 * slotWords := by bound_solve
              have : (3 + 3 * depth + 2) * slotWords = (3 + 3 * depth) * slotWords + 2 * slotWords := by nat_ring
              omega
            let bUp : CProg r_A :=
              [ .branch (.eq (capReg 1) regZero) abortPC, .copy regAPtr regOutPtr, .copy regALen regOutLen,
                .copy regTopQLen regOutLen, .const regAOut (topSlot28 w slotWords), .const (regHubCaller hrChain) topCallerID ]
            have hsUp := ramExec_straight_jump (spec := S₀ + W_leaf) (w := w) (maxTime := T_linked) (is := bUp) hPUp hpcUp
              ⟨by dsimp only [AutoLinkNativeRamExec.ramCondProp]; rw [hCap1U, hGUp.hZero]; omega,
               by unfold Fits topSlot28 slotBase; omega, lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) hCallersFit) hPow64, trivial⟩
              (by dsimp [bUp, stepCost, topChalStepCost] at hStepBudget ⊢; omega)
            let c_hub : CCfg r_A := ⟨hubLiftInrRawEntryPC 21, straightData bUp c_up.data, c_up.time + 7, c_up.queries, c_up.touched⟩
            have hsUp' : ramExec (spec := S₀ + W_leaf) w p T_linked c_up = ramExec (spec := S₀ + W_leaf) w p T_linked c_hub := by simpa [c_hub, bUp, straightTouched] using hsUp
            have hMemHub : c_hub.data.mem = c_up.data.mem := straightData_mem_of_no_store bUp c_up.data rfl
            have hFrHub : ∀ rg : CReg r_A, rg ∉ ([regAPtr, regALen, regTopQLen, regAOut, regHubCaller hrChain] : List _) → c_hub.data.regs rg = c_up.data.regs rg :=
              fun rg hrg => straightData_regs_of_not_mem bUp c_up.data rg hrg
            have hGHub := globalStateInv_of_mem_eq hGUp hFrHub (by linker_not_mem) (by linker_not_mem) (by linker_not_mem) (fun _ => by linker_not_mem) hMemHub (Finset.Subset.refl _)
            have hCap1Hub : c_hub.data.regs (capReg 1) = cap1' + 1 := (hFrHub _ (by linker_not_mem)).trans hCap1U
            have hCap0Hub : c_hub.data.regs (capReg 0) = cap0_u := (hFrHub _ (by linker_not_mem)).trans hCap0U
            have hHubAP : c_hub.data.regs regAPtr = upGQSlot w slotWords depth := by dsimp only [c_hub, bUp, straightData]; linker_upd; exact hOPUp
            have hHubAL : c_hub.data.regs regALen = qLen := by dsimp only [c_hub, bUp, straightData]; linker_upd; exact hOLUp
            have hHubAO : c_hub.data.regs regAOut = topSlot28 w slotWords := by dsimp only [c_hub, bUp, straightData]; linker_upd
            have hHubHC : c_hub.data.regs (regHubCaller hrChain) = topCallerID := by dsimp only [c_hub, bUp, straightData]; linker_upd
            have hHubQL : c_hub.data.regs regTopQLen = qLen := by dsimp only [c_hub, bUp, straightData]; linker_upd; exact hOLUp
            have hCallerLt : topCallerID < retTargets.length := by rw [hRetLen]; omega
            have hRetTgtEq : retTargets[topCallerID]'hCallerLt = topQRetPC := by
              dsimp [retTargets]
              rw [List.getElem_append_right (by simp [skel.hRetLen, prol.hRetLen, topCallerID])]
              simp [skel.hRetLen, prol.hRetLen, topCallerID]
            have hW1 : wordsFor w qLen ≤ wordsFor w n_W := wordsFor_mono w hWQLen
            obtain ⟨nextW, hSimW, hPropsW⟩ :=
              hubExec_liftInrRaw (Base := S₀) (Prim := W_leaf) (ansBudget := ansBudgetSum bS₀ bChal)
                hMode hCallerLt H_hub (clsL := 1) (by decide) (pq := wq) rfl c_hub rfl
                hGHub.hZero hGHub.hOne hGHub.hW hHubHC (by rw [hCap1Hub]; exact Nat.succ_pos _) (hGHub.hCapsFit 1)
                (by rw [hHubAL]; unfold Fits at hFitQA ⊢; omega) (by rw [hHubAP, hHubAL]; unfold Fits; omega)
                (by rw [hHubAL]; exact le_trans (wordsFor_mono w (by omega)) hBufQA)
                (Or.inr (by rw [hHubAP]; unfold hubBuf2Addr upGQSlot slotBase; omega)) hGHub.hMemFits
                (by rw [hMemHub, hHubAP, hHubAL, hUnpUp]; simpa using hLawW wq [])
                (fun ansW => by
                  have hSh := (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2; obtain ⟨ansB, hEncPair⟩ := hSigmaW wq ansW.1
                  have hAnsBLen : ansB.length ≤ nAns_W := by unfold ShortAnsAt at hSh; have := hAnsWLe wq hWQLen; rw [hEncPair, List.length_append] at hSh; omega
                  have hPairLen : (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q')).length ≤ n_W + nAns_W := by rw [hEncPair, List.length_append]; omega
                  have hPWords : (packBits w (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q'))).length ≤ wordsFor w (n_W + nAns_W) := by rw [packBits_length hw0]; exact wordsFor_mono w hPairLen
                  refine ⟨by unfold Fits at hFitQA ⊢; omega, le_trans (wordsFor_mono w (by omega)) hBufQA,
                    by rw [hHubAO]; unfold Fits topSlot28 slotBase; omega, Or.inr (by rw [hHubAO]; unfold hubBuf2Addr topSlot28 slotBase; omega),
                    by rw [hHubAL]; dsimp [c_hub]; dsimp [stepCost, topChalStepCost] at hStepBudget; omega⟩)
                (by rw [hHubAL]; dsimp [c_hub]; dsimp [stepCost, topChalStepCost] at hStepBudget; omega)
            rw [hsUp', hSimW]
            refine CoupPure.bind (CoupPure.refl LOQA (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (.inr (.inr wq))) fun ansW ansW' hAnsEq => by
              subst ansW'
              obtain ⟨hpcN, hOLN, _, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ := hPropsW ansW
              rw [hRetTgtEq] at hpcN
              have hSh := (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2
              obtain ⟨ansBits, hEncPair⟩ := hSigmaW wq ansW.1
              have hAnsBLen : ansBits.length ≤ bChal wq := by unfold ShortAnsAt at hSh; rw [hEncPair, List.length_append] at hSh; omega
              have hAnsBN := le_trans hAnsBLen (hAnsWLe wq hWQLen)
              have hPWords : (packBits w (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q'))).length ≤ wordsFor w (n_W + nAns_W) := by
                rw [packBits_length hw0, hEncPair, List.length_append]; exact wordsFor_mono w (by omega)
              have hGN : GlobalStateInv w (nextW ansW) :=
                globalStateInv_of_hubNext_at15 hGHub hSavedN hCapN hFitsN
                  (by rw [hHubAP]; unfold upGQSlot slotBase
                      have : (3 + 3 * depth) * slotWords ≤ 27 * slotWords := by bound_solve
                      omega)
                  (by rw [hHubAP, hHubAL]; exact hUpSlotEnd)
                  (by rw [hHubAO]; unfold topSlot28 slotBase; omega) hTcN
              have hUnpT28 : unpackWords w (nextW ansW).data.mem (topSlot28 w slotWords) (qLen + ansBits.length) = BitCodec.encode wq ++ ansBits := by
                have hEqW := unpackWords_congr (mem₁ := (nextW ansW).data.mem) (mem₂ := writeWords c_hub.data.mem (topSlot28 w slotWords) (packBits w (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q')))) w (topSlot28 w slotWords) (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q')).length fun j hj => by
                  have hj' : j < (packBits w (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q'))).length := by rwa [packBits_length hw0]
                  rw [writeWords_in _ _ _ j hj', ← hHubAO]; exact hInN j hj'
                have h2 := hEqW.trans (unpackWords_writeWords_packBits hw0 c_hub.data.mem (topSlot28 w slotWords) _)
                rwa [hEncPair, List.length_append] at h2
              have hWQA : wordsFor w ((BitCodec.encode wq).length + ansBits.length) ≤ 2 * slotWords := le_trans (wordsFor_mono w (by dsimp [qLen] at *; omega)) hSlotQA
              have hWAns := le_trans (wordsFor_mono w hAnsBN) hSlotAns
              obtain ⟨c_dr, hsDr, hGDr, hpcDr, hAPDr, hALDr, hUnpDr, hMemDr, hqDr, htDr, hFrDr⟩ :=
                dropPrefixPackCode_exec (spec := S₀ + W_leaf) (maxTime := T_linked) hw1 hPDrop (BitCodec.encode wq) ansBits (nextW ansW) hpcN hGN
                  ((hSavedN regTopQLen (isHubSavedReg_topF 1 112 (by decide) (by decide))).trans hHubQL)
                  (by rw [hOLN, hEncPair, List.length_append]) hUnpT28 (by unfold Fits at hFitQA ⊢; dsimp [qLen] at *; omega)
                  (Or.inl (by unfold topSlot28 topSlot30 slotBase; omega)) (by unfold topSlot28 slotBase; omega) (by unfold topSlot30 slotBase; omega) hPow
                  (by rw [hHubAL] at htN; dsimp [c_hub] at htN; dsimp [stepCost, topChalStepCost] at hStepBudget; omega)
              let cRet := RAMCfg.mk (subBasePC + (sub o).qRetOff) c_dr.data (c_dr.time + 1) c_dr.queries c_dr.touched
              have hsJ : ramExec (spec := S₀ + W_leaf) w p T_linked c_dr = ramExec (spec := S₀ + W_leaf) w p T_linked cRet := by
                have hpJ : p[topQRetPC + 25]? = some (.jump (subBasePC + (sub o).qRetOff)) := by have h0 := hPRetJmp 0 (by simp); rw [Nat.add_zero] at h0; simpa [hQREq] using h0
                simpa [cRet, hpcDr] using exec_jump (spec := S₀ + W_leaf) c_dr (by rw [hpcDr]; exact hpJ)
                  (by rw [hHubAL] at htN; dsimp [c_hub] at htN; dsimp [stepCost, topChalStepCost] at hStepBudget; omega)
              have hCap1Ret : cRet.data.regs (capReg 1) = cap1' := by change c_dr.data.regs (capReg 1) = _; rw [hFrDr _ (by linker_not_mem), hCapN, hCap1Hub, Nat.add_sub_cancel]
              rw [hsDr, hsJ]
              exact hResume ⟨ansW.1, hSh⟩ ansBits cap1' cap0_u cap1' 1 cRet hEncPair hAnsBLen ⟨hGDr.hZero, hGDr.hOne, hGDr.hW, hGDr.hMemFits, hGDr.hTouched, hGDr.hCapsFit⟩
                hCap1Ret (by change c_dr.data.regs (capReg 0) = _; rw [hFrDr _ (by linker_not_mem), hSavedN (capReg 0) (isHubSavedReg_otherCap hrChain (by decide)), hCap0Hub])
                hCap1Ret rfl hALDr (by rw [hAPDr]; exact hUnpDr)
                (by
                  rw [hAPDr]; unfold topSlot30 slotBase
                  have : (4 + depth) * bankSz w ≤ 12 * bankSz w := by bound_solve
                  omega)
                (Or.inr ⟨by
                  rw [hAPDr]; unfold topSlot30 slotBase
                  have : (4 + 3 * depth) * slotWords ≤ 30 * slotWords := by bound_solve
                  omega, by rw [hAPDr]; unfold topSlot30 slotBase; omega⟩)
                (fun rg hSB => by change c_dr.data.regs rg = _; rw [hFrDr rg (by linker_savedB_not_mem hd, hSB), hSavedN rg (isHubSavedReg_of_isSavedBelow 1 hSB), hFrHub rg (by linker_savedB_not_mem hd, hSB)])
                (fun addr hSMB => by
                  have hLt27 := isSavedMemBelow_not_highSlot hd hSMB; change c_dr.data.mem addr = _
                  rw [hMemDr addr (Or.inl (by
                        unfold topSlot30 slotBase at *
                        have : (3 + 3 * depth) * slotWords ≤ 30 * slotWords := by bound_solve
                        omega)),
                    hOutN addr (isSavedMemBelow_not_hub hd hSMB) (Or.inl (by
                        rw [hHubAO]; unfold topSlot28 slotBase at *
                        have : (3 + 3 * depth) * slotWords ≤ 28 * slotWords := by bound_solve
                        omega))]
                  exact congrFun hMemHub addr)
                (by dsimp [cRet, parentReserve, stepCost, topChalStepCost]; rw [hHubAL] at htN; dsimp [c_hub] at htN; dsimp [stepCost, topChalStepCost] at hStepBudget; omega)
                (by dsimp [cRet]; rw [hqDr, hqN]) (hNext0 ansW) (hNext1 ansW)
      · obtain ⟨c_end, hsEnd, htEnd, _, hTcEnd, hDecEnd⟩ :=
          canonBoolHaltCode_exec_at15 (spec := S₀ + W_leaf) (maxTime := T_linked) G_geom hPHalt b c_done hpcDone hGDone hFitDone
            (fun x hx => lt_of_lt_of_le (hIcoDone x hx) (by bound_solve)) hDecDone (by dsimp [parentReserve] at hTimeDone; omega)
        rw [hsEnd, simulateQ_pure]; exact CoupPureQB.pure ⟨[b], c_end, b, [], rfl, by dsimp [parentReserve] at hTimeDone; omega, hTcEnd, hDecEnd, rfl⟩
  exact ⟨hSynInr, hSynInl, hDescLe, hMain.1, hMain.2⟩

theorem closeAdvSub {ι₀ ιP₀ : Type} {S₀ : OracleSpec ι₀} {Prim : OracleSpec ιP₀}
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec W_leaf.Domain] [BitPair W_leaf]
    {bS₀ : S₀.Domain → ℕ} {bPrim : Prim.Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    (AE : AmbEnv Prim bPrim S₀ bS₀ (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum)
    (hSimAmbEq : AE.simAmb = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim)
    {Ctx : Type} {n_W nAns_W r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNE : ShortAnsNonemptyAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords)
    (hSlotAns : wordsFor w nAns_W ≤ slotWords)
    (hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w)
    (hFitQA : Fits w (n_W + nAns_W + 1))
    (prol : TopPrologue (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
      Unit Ctx 0 r_A w slotWords depth initP0 false)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) → AdvSubWhere (G := W_leaf) AE bChal n_W (fun _ => True) Unit r_A w slotWords
      (initP0 o) depth)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (q_prim q_chal : ℕ)
    (hFitQPrim : Fits w q_prim) (hFitQChal : Fits w q_chal)
    (hCallersFit : skel.numCallers + prol.numCallers + 1 < 2 ^ 64)
    (hProgLenSmall : 535 + 2 * (skel.numCallers + prol.numCallers) +
      prol.codeLen + skel.codeLen < immCapC)
    (hProlNoChal : IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (prol.comp ()))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0)
    (hQBPrim : IsQueryBoundP
      (SimAns (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
        (prol.comp () >>= fun o => (sub o).comp ()))
      (fun q => liftPred (clsPredTwoSum 0) q = true) q_prim) :
    let topCallerID := skel.numCallers + prol.numCallers
    let T_linked := 8 + prol.totalBudget +
      (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      500 * (515 + 2 * topCallerID) + 800
    ∃ g : Unit → OComp (S₀ + W_leaf) Bool,
      IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
      IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim ∧
      TargetRAMWithin (S₀ + W_leaf) w 0 (ansBudgetSum bS₀ bChal) T_linked (q_chal + q_prim)
        D_linked g ∧
      eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
        (g ()) (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ())) := by
  intro topCallerID T_linked D_linked
  obtain ⟨hInr, hInl, hDesc, hHalt, hEq⟩ :=
    closeAdvSub_prog_at15 AE hSimAmbEq G_geom hd hLawW hNE hSigmaW hAnsWLe
      hSlotQA hSlotAns hBufQA hFitQA prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      q_prim q_chal hFitQPrim hFitQChal hCallersFit hProgLenSmall hProlNoChal hQBPrim
  refine ⟨_, hInr, hInl,
    ⟨15 * bankSz w, linkRegs rChain r_A, closeAdvSubProg AE.PE.midPrimHubPC prol skel q_prim q_chal,
      false, hDesc, fun () _ => ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) hHalt, rfl⟩⟩,
    hEq⟩

end TopChallengerCloser

/-! ## §4. Top-Level PRG Distinguisher Closers (`CoinTopEnv`, `closeCoin1`, `closeCoin2`) -/

section CoinDistinguisherCloser

/-- Top-level `CapMode.one` environment for closing outer `Prim`-only distinguishers (`closeCoin1`,
`closeCoin2`) over either `S₀ = Prim` (`coinTopEnv_l2`) or `S₀ = Base + Prim` (`coinTopEnv_l3`). -/
structure CoinTopEnv {ιP ι₀ : Type}
    (Prim : OracleSpec ιP) (bPrim : Prim.Domain → ℕ)
    (S₀ : OracleSpec ι₀) (bS₀ : S₀.Domain → ℕ)
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀] where
  AE : AmbEnv Prim bPrim S₀ bS₀ S₀ bS₀ .one clsPredOne
  hSimAmbEq : AE.simAmb = (primEnv_l2Coin S₀ bS₀).simPrim
  hLiftSupp : AmbEnvLiftSupp AE
  rawPrimHubPC : ℕ → ℕ
  hRawHubOff : ∀ afterDPC, afterDPC ≤ rawPrimHubPC afterDPC ∧ rawPrimHubPC afterDPC ≤ afterDPC + 447
  liftCoin : ∀ {α : Type}, OComp Prim α → OComp S₀ α
  restrict_liftCoin_eq : ∀ {α : Type} (X : OComp Prim α),
    SimAns S₀ bS₀ (liftCoin X) =
      simulateQ
        (fun q : (unifSpec + specAnsAt Prim bPrim).Domain =>
          match q with
          | .inl u =>
              (OracleSpec.query (spec := unifSpec + specAnsAt S₀ bS₀) (.inl u) :
                OCompAns S₀ bS₀ (unifSpec.Range u))
          | .inr pq => AE.PE.simPrim pq)
        (SimAns Prim bPrim X)
  exec_rawPrim : ∀ {r_A w slotWords maxTime abortPC dPC faultPC callerID : ℕ}
    {retTargets : List ℕ} {p : CProg r_A}
    (_G_geom : BankGeom w slotWords)
    (_hMode : ModeSpec .one S₀ w clsPredOne)
    (_hCaller : callerID < retTargets.length)
    (_H : HubCtx hrChain w maxTime abortPC dPC .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (pq : Prim.Domain) (rem : List Bool)
    (c : CCfg r_A),
    GlobalStateInv w c →
    c.pc = rawPrimHubPC (dPC + queryDispatchLen .one) →
    c.data.regs (regHubCaller hrChain) = callerID →
    0 < c.data.regs (capReg 0) →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w →
    Fits w (c.data.regs regALen + 1) →
    wordsFor w (c.data.regs regALen + 1) ≤ bankSz w →
    BitCodec.decode (α := Prim.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (pq, rem) →
    (∀ a : { x : Prim.Range pq // ShortAnsAt Prim bPrim pq x },
      let bits := BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')
      Fits w (bits.length + 1) ∧
      wordsFor w (bits.length + 1) ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w bits).length ≤ 12 * bankSz w ∧
      c.time + 150 + 2 * (callerID + 1) +
        34 * wordsFor w (c.data.regs regALen) + 34 * (packBits w bits).length ≤ maxTime) →
    c.time + 150 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) ≤ maxTime →
    ∃ next : { x : Prim.Range pq // ShortAnsAt Prim bPrim pq x } → CCfg r_A,
      SimExec S₀ bS₀ w p maxTime c =
        (AE.PE.simPrim pq >>= fun a =>
          SimAns S₀ bS₀
            (ramExec (spec := S₀) w p maxTime (next a))) ∧
      ∀ a,
        GlobalStateInv w (next a) ∧
        (next a).pc = retTargets[callerID]'_hCaller ∧
        (next a).data.regs regOutLen =
          (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')).length ∧
        (next a).data.regs regAOut = c.data.regs regAOut ∧
        (next a).data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg, IsHubSavedReg hrChain 0 rg → (next a).data.regs rg = c.data.regs rg) ∧
        (∀ j : ℕ, (hj : j < (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length) →
          (next a).data.mem (c.data.regs regAOut + j) =
            (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')))[j]) ∧
        (∀ addr, (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
          (addr < c.data.regs regAOut ∨
            c.data.regs regAOut +
              (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length ≤ addr) →
          (next a).data.mem addr = c.data.mem addr) ∧
        (next a).queries = c.queries + 1 ∧
        (next a).time ≤ c.time + 150 + 2 * (callerID + 1) +
          34 * wordsFor w (c.data.regs regALen) +
          34 * (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length

/-- L2 `CoinTopEnv` (`S₀ = Prim`, raw `Prim` queries routed via `hubPassEntryPC`). -/
@[expose] def coinTopEnv_l2 {ιP : Type} (Prim : OracleSpec ιP)
    [BitCodec Prim.Domain] [BitPair Prim]
    (bPrim : Prim.Domain → ℕ) :
    CoinTopEnv Prim bPrim Prim bPrim where
  AE := ambEnv_l2Coin Prim bPrim
  hSimAmbEq := rfl
  hLiftSupp := ambEnvLiftSupp_l2Coin Prim bPrim
  rawPrimHubPC := hubPassEntryPC
  hRawHubOff afterDPC := by unfold hubPassEntryPC; omega
  liftCoin X := X
  restrict_liftCoin_eq X := by
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | pq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          exact bind_congr fun r => ih r
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
          dsimp only [ambEnv_l2Coin, primEnv_l2Coin]
          exact bind_congr fun a => ih a.1
  exec_rawPrim := by
    intro r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit1 _ hDec hAns hTimePre
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    obtain ⟨next, hSim, hProps⟩ :=
      hubExec_pass (spec := Prim) (ansBudget := bPrim) hMode hCaller H (clsL := 0) (by decide)
        (q := pq) (rem := rem) rfl c
        hpc hGInv.hZero hGInv.hOne hHC hCapPos (hGInv.hCapsFit 0)
        (by unfold Fits at hLenFit1 ⊢; omega)
        (by unfold Fits; omega)
        hGInv.hMemFits hDec
        (fun a => ⟨by have := (hAns a).1; unfold Fits at *; omega,
          by have := (hAns a).2.2.1; unfold Fits; omega,
          by have := (hAns a).2.2.2; omega⟩)
        (by omega)
    refine ⟨next, hSim, fun a => ?_⟩
    obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ := hProps a
    have hGN : GlobalStateInv w (next a) :=
      globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN hInBank (hAns a).2.2.1 hTcN
    exact ⟨hGN, hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN, by omega⟩

/-- L3/Main `CoinTopEnv` (`S₀ = Base + Prim`, raw `Prim` queries lifted via `hubLiftInrRawEntryPC`). -/
@[expose] def coinTopEnv_l3 {ιB ιP : Type} (Base : OracleSpec ιB) (Prim : OracleSpec ιP)
    [BitCodec Base.Domain] [BitPair Base]
    [BitCodec Prim.Domain] [BitPair Prim]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    CoinTopEnv Prim bPrim (Base + Prim) (ansBudgetSum bBase bPrim) where
  AE := ambEnv_l3Coin Base Prim bBase bPrim
  hSimAmbEq := rfl
  hLiftSupp := ambEnvLiftSupp_l3Coin Base Prim bBase bPrim
  rawPrimHubPC := hubLiftInrRawEntryPC
  hRawHubOff afterDPC := by unfold hubLiftInrRawEntryPC; omega
  liftCoin X := simulateQ (liftPrimInrCoin Base Prim) X
  restrict_liftCoin_eq X := by
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | pq
        · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt]
          exact bind_congr fun r => ih r
        · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
          dsimp only [ambEnv_l3Coin, primEnv_l3Coin]
          simp only [map_eq_bind_pure_comp, Function.comp_def]
          exact bind_congr fun (a : { x : (Base + Prim).Range (.inr pq) //
            ShortAnsAt (Base + Prim) (ansBudgetSum bBase bPrim) (.inr pq) x }) => ih a.1
  exec_rawPrim := by
    intro r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit1 hInBuf1 hDec hAns
      hTimePre
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    obtain ⟨next, hSim, hProps⟩ :=
      hubExec_liftInrRaw (Base := Base) (Prim := Prim) (ansBudget := ansBudgetSum bBase bPrim)
        hMode hCaller H (clsL := 0) (by decide) (pq := pq) (rem := rem) rfl c hpc
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit 0)
        hLenFit1 (by unfold Fits; omega) hInBuf1
        (Or.inl (by unfold hubBuf1Addr; omega)) hGInv.hMemFits hDec
        (fun ans => by
          have hSh : ShortAnsAt Prim bPrim pq ans.1 :=
            (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1 ans.2
          obtain ⟨hF, hB, hAO, hT⟩ := hAns ⟨ans.1, hSh⟩
          exact ⟨hF, hB, by dsimp only at hAO ⊢; unfold Fits; omega,
            Or.inl (by dsimp only at hAO ⊢; unfold hubBuf1Addr; omega),
            by dsimp only at hT ⊢; omega⟩)
        (by omega)
    let liftAns : { x : Prim.Range pq // ShortAnsAt Prim bPrim pq x } →
        { x : (Base + Prim).Range (.inr pq) //
          ShortAnsAt (Base + Prim) (ansBudgetSum bBase bPrim) (.inr pq) x } :=
      fun a => ⟨a.1, (shortAnsAt_sum_inr_iff bBase bPrim pq a.1).2 a.2⟩
    refine ⟨fun a => next (liftAns a), ?_, fun a => ?_⟩
    · rw [hSim]
      dsimp only [ambEnv_l3Coin, primEnv_l3Coin]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      refine bind_congr fun ans => ?_
      have hEq : liftAns ⟨ans.1, (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1 ans.2⟩ = ans :=
        Subtype.ext rfl
      rw [hEq]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ :=
        hProps (liftAns a)
      have hGN : GlobalStateInv w (next (liftAns a)) :=
        globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN hInBank (hAns a).2.2.1 hTcN
      refine ⟨hGN, hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN, ?_⟩
      dsimp only
      change (next (liftAns a)).time ≤ c.time + 67 + 2 * (callerID + 1) +
        12 * wordsFor w (c.data.regs regALen) +
        12 * (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length at htN
      omega

/-- Split primitive-query budget for a `Prim`-only transducer phase (`qPrim` calls at base word
allowance `bPrimWords` plus optional aggregate `wPrimExtra` excess words). -/
structure CoinPhaseQSpec where
  qPrim : ℕ
  bPrimWords : ℕ
  wPrimExtra : ℕ := 0

/-- Tree-inductive `Prim` query-word accounting on `unifSpec + specAnsAt Prim bPrim`. -/
@[expose] def CoinQWithin {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitPair Prim]
    (w : ℕ) (bPrim : Prim.Domain → ℕ) (bPrimWords : ℕ) {α : Type}
    (oa : OCompAns Prim bPrim α) : ℕ → ℕ → Prop :=
  OracleComp.construct
    (C := fun _ => ℕ → ℕ → Prop)
    (fun _ _ _ => True)
    (fun q _ rec qP wEx =>
      match q with
      | .inl _ => ∀ v, rec v qP wEx
      | .inr pq =>
          let cw := primCallWords w bPrim pq
          1 ≤ qP ∧ cw ≤ bPrimWords + wEx ∧
            ∀ a, rec a (qP - 1) (wEx - (cw - bPrimWords)))
    oa

/-- Per-phase `CoinQWithin` certificate on `evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀`. -/
@[expose] def CoinPhaseQBound {ιP : Type} (Prim : OracleSpec ιP)
    [BitCodec Prim.Domain] [BitPair Prim]
    {r₀ : ℕ} (w : ℕ) (bPrim : Prim.Domain → ℕ) (p₀ : RAMProgram r₀) (T₀ : ℕ)
    (qs : CoinPhaseQSpec) (snap : RAMSnapshot r₀) (bs : List Bool) : Prop :=
  CoinQWithin w bPrim qs.bPrimWords
    (SimAns Prim bPrim
      (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs))
    qs.qPrim qs.wPrimExtra

theorem coinQWithin_of_bind_pure {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitPair Prim]
    {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {α β : Type}
    {t : OCompAns Prim bPrim α}
    {g : α → β} {qP wEx : ℕ}
    (h : CoinQWithin w bPrim bPrimWords (t >>= fun x => pure (g x)) qP wEx) :
    CoinQWithin w bPrim bPrimWords t qP wEx := by
  induction t using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => trivial
  | query_bind q mx ih =>
      rw [bind_assoc] at h
      simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
      rcases q with u | pq
      · exact fun v => ih v (h v)
      · exact ⟨h.1, h.2.1, fun a => ih a (h.2.2 a)⟩

/-- Linked step cost of a `Prim`-only phase `(T₀, qs)` at `totalCallers` (`3 * T₀` non-query slope). -/
@[expose] def coinPhaseCost (w totalCallers T₀ : ℕ) (qs : CoinPhaseQSpec) : ℕ :=
  3 * T₀ +
    qs.qPrim * (36 * qs.bPrimWords + 2 * w + 2 * (totalCallers + 1) + 200) +
    36 * qs.wPrimExtra +
    20

local syntax "CoinCert(" term "," term "," term "," term "," term "," term "," term "," term "," term ")" : term
local macro_rules
  | `(CoinCert($P, $w, $bP, $prog, $T, $qs, $post, $snap, $bs)) =>
      `(RAMPhaseHaltsStepAt $P $w $prog $T ($qs).qPrim (bankSz $w) $bP
          (fun s => ∀ a ∈ s, a < bankSz $w) $post $snap $bs ∧
        RAMPhaseCanonQueriesWhere $P $w
          (fun rawLen qbs => ∃ pq : ($P).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
          $prog $T $bP $snap $bs ∧
        CoinPhaseQBound $P $w $bP $prog $T $qs $snap $bs)

private theorem coinQWithin_query_inl {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitPair Prim]
    {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {α : Type}
    (u : ℕ)
    (k : unifSpec.Range u → OCompAns Prim bPrim α)
    {qP wEx : ℕ}
    (h : CoinQWithin w bPrim bPrimWords
      ((OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inl u) :
        OCompAns Prim bPrim (unifSpec.Range u)) >>= k) qP wEx) :
    ∀ v, CoinQWithin w bPrim bPrimWords (k v) qP wEx := by
  change CoinQWithin w bPrim bPrimWords
    (liftM ((unifSpec + specAnsAt Prim bPrim).query (.inl u)) >>= k) qP wEx at h
  simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
  exact fun v => h v

private theorem coinQWithin_query_inr {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitPair Prim]
    {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {α : Type}
    (pq : Prim.Domain)
    (k : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
      OCompAns Prim bPrim α)
    {qP wEx : ℕ}
    (h : CoinQWithin w bPrim bPrimWords
      ((OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inr pq) :
        OCompAns Prim bPrim _) >>= k) qP wEx) :
    let cw := primCallWords w bPrim pq
    1 ≤ qP ∧ cw ≤ bPrimWords + wEx ∧
      ∀ a, CoinQWithin w bPrim bPrimWords (k a) (qP - 1) (wEx - (cw - bPrimWords)) := by
  change CoinQWithin w bPrim bPrimWords
    (liftM ((unifSpec + specAnsAt Prim bPrim).query (.inr pq)) >>= k) qP wEx at h
  simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
  exact ⟨h.1, h.2.1, fun a => h.2.2 a⟩

/-- `2`-instruction `.query` call stub for a `Prim`-only coin phase at stage `j`: sets
`regHubCaller := callerID` and jumps to `rawPrimPC` (`hubPassEntryPC 14` or `hubLiftInrRawEntryPC 14`),
returning directly to `relocCallDispPC unitPC p₀`! -/
@[expose] def coinQCallCode {r_A : ℕ} (callerID rawPrimPC : ℕ) :
    CProg r_A :=
  [ .const (regHubCaller hrChain) callerID,
    .jump rawPrimPC ]

@[simp] theorem coinQCallCode_length {r_A : ℕ} (callerID rawPrimPC : ℕ) :
    (coinQCallCode (r_A := r_A) callerID rawPrimPC).length = 2 := rfl

theorem coinQCallCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (callerID rawPrimPC : ℕ) (hHub : tgtOK rawPrimPC) :
    ProgAllowed CAllow r_A tgtOK
      (coinQCallCode callerID rawPrimPC) := by
  have pHC : isProtectedCapReg (regHubCaller (r_A := r_A) hrChain) = false :=
    not_isProtectedCapReg_fR _
  simp [coinQCallCode, ProgAllowed, InstrAllowed, pHC, hHub]

theorem coinQCallCode_progSmallC {r_A callerID rawPrimPC : ℕ}
    (hID : callerID < immCapC) (hHub : rawPrimPC < immCapC) :
    ProgSmallC (coinQCallCode (r_A := r_A) callerID rawPrimPC) := by
  have rsHC : RegSmall (regHubCaller (r_A := r_A) hrChain) = true := regSmall_fR_chain _
  simp [coinQCallCode, ProgSmallC, InstrSmallC, rsHC, hID, hHub]

private structure CoinPhaseLoopInv {r_A : ℕ} (w bankBase maxTime postReserve primGlue : ℕ)
    (localInv : CCfg r_A → Prop) (cap1Start qStart : ℕ)
    (tRem qP wEx c0 : ℕ) (c_L : CCfg r_A) : Prop where
  hZero : c_L.data.regs regZero = 0
  hOne : c_L.data.regs regOne = 1
  hW : c_L.data.regs regW = w
  hMemOut : ∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → c_L.data.mem addr < 2 ^ w
  hTouched : ∀ addr ∈ c_L.touched, addr < 15 * bankSz w
  hCapsFit : ∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))
  hLocal : localInv c_L
  hC0 : c_L.data.regs (capReg 0) = c0
  hC1 : c_L.data.regs (capReg 1) = cap1Start
  hQLe : qStart ≤ c_L.queries
  hTime : c_L.time + (3 * tRem + qP * primGlue + 36 * wEx + 20) + postReserve ≤ maxTime

private theorem CoinPhaseLoopInv.toGlobal {r₀ r_A w bankBase maxTime postReserve primGlue cap1Start qStart tRem qP wEx c0 : ℕ}
    {localInv : CCfg r_A → Prop} {c_m : RAMCfg r₀} {c_L c' : CCfg r_A}
    {ws : List (CReg r_A)}
    (hInv : CoinPhaseLoopInv w bankBase maxTime postReserve primGlue localInv cap1Start qStart tRem qP wEx c0 c_L)
    (hFm : RAMDataFits w c_m.data)
    (hBm : ∀ u < bankSz w, c'.data.mem (bankBase + u) = c_m.data.mem u)
    (hFr : ∀ rg, rg ∉ ws → c'.data.regs rg = c_L.data.regs rg)
    (hZ : regZero ∉ ws) (hO : regOne ∉ ws) (hW : regW ∉ ws) (hC : ∀ cls : Fin 4, capReg cls ∉ ws)
    (hMemEq : c'.data.mem = c_L.data.mem) (hTcEq : c'.touched = c_L.touched) :
    GlobalStateInv w c' :=
  ⟨(hFr regZero hZ).trans hInv.hZero, (hFr regOne hO).trans hInv.hOne, (hFr regW hW).trans hInv.hW,
   fun addr => by
     by_cases hIn : bankBase ≤ addr ∧ addr < bankBase + bankSz w
     · rw [show addr = bankBase + (addr - bankBase) by omega, hBm _ (by omega)]; exact hFm.2 _
     · rw [hMemEq]; exact hInv.hMemOut addr (by omega),
   fun addr ha => by rw [hTcEq] at ha; exact hInv.hTouched addr ha,
   fun cls => by rw [hFr (capReg cls) (hC cls)]; exact hInv.hCapsFit cls⟩

/-- High-level `Prim`-only phase execution theorem (`coinPhase_exec`) at stage `j : Fin 8`
(`dPC = 8, afterDPC = 14`, `CapMode.one`): couples `ramExec` on `relocCallUnit` + `coinQCallCode`
against `CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs) >>= K_exit`,
preserving `localInv` (`IsSavedBelow j.val`, `IsSavedMemBelow w slotWords j.val`, `sFuel1..sBit j`). -/
theorem coinPhase_exec {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (hLawPrim : LawfulBitCodec Prim.Domain)
    {r₀ r_A w slotWords maxTime abortPC faultPC unitPC qCallPC exitPC callerID : ℕ}
    {retTargets : List ℕ} {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {p : CProg r_A} {β : Type}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀) {T₀ Q₀ : ℕ} (qs : CoinPhaseQSpec)
    (G_geom : BankGeom w slotWords)
    (hMode : ModeSpec .one S₀ w clsPredOne)
    (hCaller : callerID < retTargets.length)
    (hRetEq : retTargets[callerID]'hCaller = relocCallDispPC unitPC p₀)
    (H : HubCtx hrChain w maxTime abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (hCallerFit : Fits w callerID)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hT0Bank : T₀ ≤ bankSz w)
    (hwT0 : w * T₀ < 2 ^ w)
    (hProgUnit : ProgAt p unitPC
      (relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
        unitPC qCallPC exitPC faultPC p₀))
    (hProgCall : ProgAt p qCallPC (coinQCallCode callerID (CE.rawPrimHubPC 14)))
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (localInv : CCfg r_A → Prop)
    (hLocalPres : ∀ {c₁ c₂ : CCfg r_A},
      localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) →
      c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) →
      c₂.data.regs (sBit j) = c₁.data.regs (sBit j) →
      localInv c₂)
    (postReserve : ℕ)
    {snap : RAMSnapshot r₀} {bs : List Bool} {cap0 : ℕ}
    {c_start : CCfg r_A}
    (K_exit : (List Bool × RAMSnapshot r₀) → OCompAns S₀ bS₀ β)
    (hExit : ∀ (out₀ : List Bool) (snap' : RAMSnapshot r₀) (cap0' : ℕ)
        (c_ex : CCfg r_A),
      RAMDataFits w snap'.data →
      post₀ out₀ snap' →
      GlobalStateInv w c_ex →
      localInv c_ex →
      c_ex.data.regs (capReg 0) = cap0' →
      c_ex.data.regs (capReg 1) = c_start.data.regs (capReg 1) →
      c_start.queries ≤ c_ex.queries →
      c_ex.pc = exitPC →
      (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
      (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = snap'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
      c_ex.time + postReserve ≤ maxTime →
      CoupQB clsPredOne Rel_final cap0' 0
        (SimExec S₀ bS₀ w p maxTime c_ex)
        (K_exit (out₀, snap')))
    (hSnapFits : RAMDataFits w snap.data)
    (hHalts : RAMPhaseHaltsStepAt Prim w p₀ T₀ Q₀ (bankSz w) bPrim
      (fun s => ∀ x ∈ s, x < bankSz w) post₀ snap bs)
    (hCanon : RAMPhaseCanonQueriesWhere Prim w
      (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      p₀ T₀ bPrim snap bs)
    (hQBound : CoinPhaseQBound Prim w bPrim p₀ T₀ qs snap bs)
    (hGStart : GlobalStateInv w c_start)
    (hLStart : localInv c_start)
    (hC0Start : c_start.data.regs (capReg 0) = cap0)
    (hpcStart : c_start.pc = unitPC)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w,
      c_start.data.mem (stageBank w j + u) =
        (writeWords snap.data.mem 0 (bs.length :: packBits w bs)) u)
    (hTimeStart : c_start.time + coinPhaseCost w (retTargets.length - 1) T₀ qs + postReserve ≤
      maxTime) :
    CoupQB clsPredOne Rel_final cap0 0
      (SimExec S₀ bS₀ w p maxTime c_start)
      (SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs)) >>= K_exit) := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hw0 : 0 < w := by omega
  have hj8 := j.isLt; have hPow := G_geom.pow_eq; let bankBase := stageBank w j
  have hBankEnd12 : bankBase + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hEndBank : bankBase + bankSz w ≤ 2 ^ w := by omega
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts; have hC₀ := hCanon c₀ hLoad
  have hFits₀ := ramDataFits_ramLoad hSnapFits hLoad
  have hc₀Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hc₀pc, hc₀t, _, hc₀regs, hc₀mem⟩ := hc₀Props
  have hEvalEq : evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs =
      (ramExec (spec := Prim) w p₀ T₀ c₀ >>= fun o => match o with
        | some (out, c_end) => pure (out, ⟨c_end.data, c_end.touched⟩)
        | none => pure ([], RAMSnapshot.empty r₀)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
    exact bind_congr fun o => by cases o <;> rfl
  have hQSp₀ : CoinQWithin w bPrim qs.bPrimWords
      (SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ c₀))
      qs.qPrim qs.wPrimExtra := by
    unfold CoinPhaseQBound at hQBound; rw [hEvalEq, simulateQ_bind] at hQBound
    have hMP : (fun x : Option (List Bool × RAMCfg r₀) =>
        SimAns Prim bPrim (match x with
          | some (out, c_end) => pure (out, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot r₀))
          | none => pure ([], RAMSnapshot.empty r₀))) =
        (fun x => pure (match x with
          | some (out, c_end) => (out, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot r₀))
          | none => ([], RAMSnapshot.empty r₀))) := funext fun x => by cases x <;> rfl
    rw [hMP] at hQBound; exact coinQWithin_of_bind_pure hQBound
  let simP_top : QueryImpl (unifSpec + specAnsAt Prim bPrim)
      (OCompAns S₀ bS₀) := fun q => match q with
    | .inl u => OQA S₀ bS₀ (.inl u)
    | .inr pq => CE.AE.PE.simPrim pq
  have hRhsEq : (SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs)) >>= K_exit) =
      (simulateQ simP_top
        (SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ c₀)) >>=
        fun o₀ => match o₀ with
          | some (out₀, c₀_end) => K_exit (out₀, ⟨c₀_end.data, c₀_end.touched⟩)
          | none => K_exit ([], RAMSnapshot.empty r₀)) := by
    rw [CE.restrict_liftCoin_eq, hEvalEq, simulateQ_bind, simulateQ_bind, bind_assoc]
    exact OracleComp.bind_congr' (congrArg (fun so => simulateQ so _) (funext fun q => by cases q <;> rfl))
      fun o₀ => by rcases o₀ with _ | ⟨_, _⟩ <;> simp only [simulateQ_pure, pure_bind]
  rw [hRhsEq]
  let primGlue := 36 * qs.bPrimWords + 2 * w + 2 * (retTargets.length - 1 + 1) + 200
  let Inv := CoinPhaseLoopInv w bankBase maxTime postReserve primGlue localInv (c_start.data.regs (capReg 1)) c_start.queries
  have hInvStep : ∀ {tRem₁ tRem₂ qP wEx c0 : ℕ} {c₁ c₂ : CCfg r_A},
      Inv tRem₁ qP wEx c0 c₁ → tRem₂ + 1 ≤ tRem₁ → c₂.time ≤ c₁.time + 3 → c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSz w) →
      (∀ rg : CReg r_A,
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (embStage j hr₀ i)) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → c₂.data.mem addr = c₁.data.mem addr) →
      Inv tRem₂ qP wEx c0 c₂ :=
    fun hI _ ht hq htcSub hFr hMemO =>
      { hZero := (hFr regZero (by linker_ne) fun _ => sysReg_ne_fR 0 (by decide) _).trans hI.hZero
        hOne := (hFr regOne (by linker_ne) fun _ => sysReg_ne_fR 1 (by decide) _).trans hI.hOne
        hW := (hFr regW (by linker_ne) fun _ => sysReg_ne_fR 2 (by decide) _).trans hI.hW
        hMemOut := fun addr hOut => by rw [hMemO addr hOut]; exact hI.hMemOut addr hOut
        hTouched := fun addr ha => by
          rcases Finset.mem_union.1 (htcSub ha) with ha1 | ha2
          · exact hI.hTouched addr ha1
          · simp only [Finset.mem_Ico] at ha2; omega
        hCapsFit := fun cls => by rw [hFr (capReg cls) (by linker_ne) fun _ => capReg_ne_fR cls _]; exact hI.hCapsFit cls
        hLocal := hLocalPres hI.hLocal
          (fun rg hB => hFr rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_embStage hB j le_rfl hr₀))
          (fun addr hM => hMemO addr (isSavedMemBelow_not_stageBank j le_rfl hM))
          (hFr (sFuel1 j) (by linker_ne) fun _ h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel1, embStage] at this; omega)
          (hFr (sFuel2 j) (by linker_ne) fun _ h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel2, embStage] at this; omega)
          (hFr (sMode j) (by linker_ne) fun _ h => by have := congrArg Fin.val (fR_injective h); dsimp [sMode, embStage] at this; omega)
          (hFr (sBit j) (by linker_ne) fun _ h => by have := congrArg Fin.val (fR_injective h); dsimp [sBit, embStage] at this; omega)
        hC0 := (hFr (capReg 0) (by linker_ne) fun _ => capReg_ne_fR 0 _).trans hI.hC0
        hC1 := (hFr (capReg 1) (by linker_ne) fun _ => capReg_ne_fR 1 _).trans hI.hC1
        hQLe := by rw [hq]; exact hI.hQLe
        hTime := by have := hI.hTime; omega }
  have hLoop : ∀ (fuel : ℕ) {c₀ : RAMCfg r₀} {c_L : CCfg r_A} {qP wEx c0 : ℕ},
      RAMDataFits w c₀.data →
      ramRunHaltsAt Prim w p₀ T₀ Q₀ (bankSz w) bPrim (fun s => ∀ x ∈ s, x < bankSz w) post₀ fuel c₀ →
      ramCanonQueriesWhere Prim w
        (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        p₀ T₀ bPrim fuel c₀ →
      CoinQWithin w bPrim qs.bPrimWords
        (SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ c₀)) qP wEx →
      c_L.pc = unitPC + callOff p₀ c₀.pc →
      (∀ i : Fin r₀, c_L.data.regs (fR (embStage j hr₀ i)) = c₀.data.regs i) →
      (∀ u < bankSz w, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv (T₀ - c₀.time) qP wEx c0 c_L →
      CoupQB clsPredOne Rel_final c0 0
        (SimExec S₀ bS₀ w p maxTime c_L)
        (simulateQ simP_top
          (SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ c₀)) >>=
          fun o₀ => match o₀ with
            | some (out₀, c₀_end) => K_exit (out₀, ⟨c₀_end.data, c₀_end.touched⟩)
            | none => K_exit ([], RAMSnapshot.empty r₀)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ hH; exact False.elim hH
    | succ fuel ih =>
        intro c₀ c_L qP wEx c0 hFits₀ hH hCanon hQSp hpcL hRegs hMem hInv
        have hc₀T : c₀.time ≤ T₀ := hH.1
        have hTB : c_L.time + 16 ≤ maxTime := by have := hInv.hTime; omega
        obtain ⟨hCanonHere, hCanonNext⟩ := hCanon
        rcases relocCall_step_classify Prim S₀ (embStage j hr₀) (embStage_injective j hr₀)
            (maxTime_L := maxTime) (by omega) hEndBank (by unfold Fits; omega) (by unfold Fits; omega)
            hProgUnit hH hpcL hInv.hZero hRegs hMem with
          ⟨c₀', hSW, hH', hts, _, hStepL⟩ | ⟨d, s, c₀_next, hp₀, _, hSW, hHv, hTQv, hStepL⟩ |
          ⟨ptr, len, outR, outLen, k, pq, rem, hp₀, ⟨hk, hSite⟩, _, hPreT, hFitIn₀, _, hDec, hAns₀, hStubL⟩ |
          ⟨ptr, len, outBits, c₀', hp₀, hSW, hts, hPreT, hFitH, _, hPost, hStubL⟩
        · obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ := hStepL (by omega)
          have hc₀T_lt : c₀.time < T₀ := by
            cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega
          have hEx₀ : ramExec (spec := Prim) w p₀ T₀ c₀ = ramExec (spec := Prim) w p₀ T₀ c₀' := by
            rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, pure_bind]
          rw [hEx₀] at hQSp ⊢; rw [hExL]
          exact ih (ramDataFits_of_stepWithin_gen hFits₀ (by rw [hSW]; simp)) hH'
            (hCanonNext (.next c₀') (by rw [hSW]; simp [supportAnsAt])) hQSp hpcL' hRegs' hMem'
            (hInvStep hInv (by omega) htL' hqL' hTcL' hFrR hMemO)
        · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
          have hSimL : SimExec S₀ bS₀ w p maxTime c_L =
              (OQA S₀ bS₀ (.inl (c₀.data.regs s)) >>= fun v =>
                SimAns S₀ bS₀ (ramExec (spec := S₀) w p maxTime (c_L_next v))) := by
            rw [hExL, simulateQ_bind]
            change (restrictAnsAt (spec := S₀) bS₀ (.inl (c₀.data.regs s)) >>= _) = _; simp [restrictAnsAt]
          have hSimR : SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ c₀) =
              (OQA Prim bPrim (.inl (c₀.data.regs s)) >>= fun v =>
                SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ (c₀_next v))) := by
            rw [ramExec_step w p₀ T₀ c₀ (by omega), hSW, bind_assoc]
            simp only [pure_bind, simulateQ_bind]; rfl
          rw [hSimR] at hQSp ⊢; have hQSpNext := coinQWithin_query_inl _ _ hQSp
          rw [hSimL]; simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc, simP_top]
          refine CoupPureQB.query_inl (c₀.data.regs s) rfl rfl _ _ fun v => ?_
          obtain ⟨htv, _, hMem₀v⟩ := hTQv v
          obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htLv, hqLv, hTcLv⟩ := hBrL v
          have hMemSv : RAMStep.next (c₀_next v) ∈
              supportAnsAt (spec := Prim) bPrim (ramStepWithin (spec := Prim) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hSW, supportAnsAt, simulateQ_bind]
            change _ ∈ support (liftM (OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inl _)) >>= _)
            rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
          exact ih (ramDataFits_of_stepWithin_gen hFits₀ (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩))
            (hHv v) (hCanonNext (.next (c₀_next v)) hMemSv) (hQSpNext v) hpcLv hRegsv
            (fun u hu => by rw [hMemv, hMem₀v, hMem u hu])
            (hInvStep hInv (by omega) (by omega) hqLv (by rw [hTcLv]; exact Finset.subset_union_left)
              (fun rg _ hEmb => hFrv rg hEmb) (fun _ _ => by rw [hMemv]))
        · have hQB := by rw [hp₀] at hCanonHere; exact hCanonHere hPreT
          obtain ⟨pq', hUnpEq, _⟩ := hQB
          have hDecPq' : BitCodec.decode (α := Prim.Domain) (BitCodec.encode pq') = some (pq', []) := by
            simpa using hLawPrim pq' []
          rw [hUnpEq, hDecPq'] at hDec; injection hDec with hPairEq
          have hpqEq := (Prod.mk.inj hPairEq).1; subst pq'
          have hRemNil := (Prod.mk.inj hPairEq).2.symm; subst rem
          obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hALQ, hAP_lo, hAP_hi, hUnpQ, hAOQ, hRIQ, hFrQ⟩ :=
            hStubL (by unfold Fits at *; omega) (by omega)
          let c₀_after : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } → RAMCfg r₀ := fun ans =>
            let bits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q', Prim.Range q'); let ws := packBits w bits
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
              queries := c₀.queries + 1
              touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
          have hStepQ₀ : SimAns Prim bPrim
                (ramStepWithin (spec := Prim) w RAMMacros.none T₀ p₀ c₀) =
              (OQA Prim bPrim (.inr pq) >>= fun ans => pure (.next (c₀_after ans))) := by
            unfold ramStepWithin ramStep
            simp only [hp₀, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega,
              ↓reduceIte, hFitIn₀, hUnpEq, hDecPq', bind_assoc, simulateQ_bind]
            change (Subtype.val <$> OQA Prim bPrim (.inr pq)) >>= _ = _
            rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
            exact bind_congr fun ans => by
              obtain ⟨hFBAns, hFOAns, hTAns, _, _⟩ := hAns₀ ans.1 ans.2
              simp [hFBAns, hFOAns, hTAns, c₀_after]
          have hSimExec₀ : SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ c₀) =
              (OQA Prim bPrim (.inr pq) >>= fun ans =>
                SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ (c₀_after ans))) := by
            rw [ramExec_step w p₀ T₀ c₀ (by omega), simulateQ_bind, hStepQ₀, bind_assoc]
            simp only [pure_bind]
          rw [hSimExec₀] at hQSp ⊢; obtain ⟨hqP1, hcwLe, hQSpAfter⟩ := coinQWithin_query_inr pq _ hQSp
          rw [simulateQ_bind, simulateQ_spec_query, bind_assoc]; dsimp only [simP_top]; rw [hExQ]
          intro hB0 hB1
          obtain ⟨hPos0, hNext0⟩ := CE.AE.hPE_QB.hSimQB pq _ c0 0 hB0 hB1
          have hRegsQ : ∀ i : Fin r₀, c_q.data.regs (fR (embStage j hr₀ i)) = c₀.data.regs i :=
            fun i => (hFrQ (fR (embStage j hr₀ i)) (by linker_not_mem)).trans (hRegs i)
          have hMemBankQ : ∀ u < bankSz w, c_q.data.mem (bankBase + u) = c₀.data.mem u :=
            fun u hu => by rw [hmemQ]; exact hMem u hu
          have hGQ := hInv.toGlobal hFits₀ hMemBankQ hFrQ (by linker_not_mem) (by linker_not_mem) (by linker_not_mem)
            (fun _ => by linker_not_mem) hmemQ htcQ
          have hC0Q : c_q.data.regs (capReg 0) = c0 := (hFrQ (capReg 0) (by linker_not_mem)).trans hInv.hC0
          have hLenP : c₀.data.regs len = (BitCodec.encode pq).length := by
            have hUL := unpackWords_length hw0 c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
            rw [hUnpEq] at hUL; omega
          have hPMul : qP * primGlue = (qP - 1) * primGlue + primGlue := by
            conv_lhs => rw [show qP = (qP - 1) + 1 by omega]
            nat_ring
          have hCWLe : wordsFor w (c₀.data.regs len + 1) ≤ primCallWords w bPrim pq := by rw [hLenP]; exact Nat.le_add_right _ _
          have hCWReq : wordsFor w (c₀.data.regs len) ≤ wordsFor w (c₀.data.regs len + 1) := wordsFor_mono w (Nat.le_succ _)
          let c_q1 := RAMCfg.mk (qCallPC + 1) (c_q.data.set (regHubCaller hrChain) callerID) (c_q.time + 1) c_q.queries c_q.touched
          let c_hub := RAMCfg.mk (CE.rawPrimHubPC 14) c_q1.data (c_q1.time + 1) c_q1.queries c_q1.touched
          have hTPre := hInv.hTime
          have hs0 : ramExec (spec := S₀) w p maxTime c_q = ramExec (spec := S₀) w p maxTime c_q1 := by
            simpa [c_q1, hpcQ] using exec_const (spec := S₀) c_q (by rw [hpcQ]; exact hProgCall 0 (by simp))
              hCallerFit (by rw [hPMul] at hTPre; dsimp [primGlue] at hTPre; omega)
          have hs1 : ramExec (spec := S₀) w p maxTime c_q1 = ramExec (spec := S₀) w p maxTime c_hub :=
            exec_jump c_q1 (hProgCall 1 (by simp)) (by dsimp [c_q1]; rw [hPMul] at hTPre; dsimp [primGlue] at hTPre; omega)
          have hGHub : GlobalStateInv w c_hub := globalStateInv_of_single_fR hGQ rfl rfl (Finset.Subset.refl _)
          have hHubAP : c_hub.data.regs regAPtr = c_q.data.regs regAPtr := by dsimp only [c_hub, c_q1]; linker_upd
          have hHubAL : c_hub.data.regs regALen = c₀.data.regs len := by dsimp only [c_hub, c_q1]; linker_upd; exact hALQ
          have hHubAO : c_hub.data.regs regAOut = c_q.data.regs regAOut := by dsimp only [c_hub, c_q1]; linker_upd
          have hHubRI : c_hub.data.regs regRetIdx = k := by dsimp only [c_hub, c_q1]; linker_upd; exact hRIQ
          have hHubC0 : c_hub.data.regs (capReg 0) = c0 := by dsimp only [c_hub, c_q1]; linker_upd; exact hC0Q
          have hMulCal : 2 * (callerID + 1) ≤ 2 * (retTargets.length - 1 + 1) := by omega
          obtain ⟨hLen1Fit, hLen1Buf⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := c₀.data.regs len) hw2 hT0Bank hwT0 (by omega)
          have hAnsMeta : ∀ a : { x : Prim.Range pq // ShortAnsAt Prim bPrim pq x },
              c_hub.data.regs regAOut + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length ≤ bankBase + bankSz w ∧
              wordsFor w (c₀.data.regs len) + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length ≤ primCallWords w bPrim pq := by
            intro a; obtain ⟨_, _, _, hIcoA, _⟩ := hAns₀ a.1 a.2
            refine ⟨by rw [hHubAO, hAOQ]; exact outBank_bound_of_ico hIcoA, ?_⟩
            have hSh := a.2; unfold ShortAnsAt at hSh; rw [packBits_length hw0, hLenP]; unfold primCallWords
            exact Nat.add_le_add (wordsFor_mono w (Nat.le_succ _)) (wordsFor_mono w (by omega))
          obtain ⟨nextP, hSimP, hPropsP⟩ :=
            CE.exec_rawPrim G_geom hMode hCaller H pq [] c_hub hGHub rfl (by simp [c_hub, c_q1, RAMData.set])
              (by rw [hHubC0]; exact hPos0) (by rw [hHubAP, hHubAL, ← hALQ]; omega) (by rwa [hHubAL]) (by rwa [hHubAL])
              (by change BitCodec.decode (unpackWords w c_q.data.mem _ _) = _; rw [hHubAP, hHubAL, ← hALQ, hUnpQ, hUnpEq]; exact hDecPq')
              (fun a => by
                obtain ⟨_, _, hTA, _, _⟩ := hAns₀ a.1 a.2; dsimp only at hTA
                obtain ⟨hOutBankAns, hCW_tot⟩ := hAnsMeta a
                obtain ⟨hAns1Fit, hAns1Buf⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt
                  (m := (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')).length) hw2 hT0Bank hwT0 (by rw [← packBits_length hw0]; omega)
                exact ⟨hAns1Fit, hAns1Buf, le_trans hOutBankAns hBankEnd12,
                  by rw [hHubAL]; dsimp only [c_hub, c_q1]; rw [hPMul] at hTPre; dsimp only [primGlue] at hTPre; omega⟩)
              (by rw [hHubAL]; dsimp only [c_hub, c_q1]; rw [hPMul] at hTPre; dsimp only [primGlue] at hTPre; omega)
          rw [hs0, hs1, hSimP]
          refine CoupPure.bind (CoupPure.refl (CE.AE.PE.simPrim pq)) fun a a' haEq => by
            subst a'; obtain ⟨hGN, hpcN, hOLN, _, hCapN, hSavedN, hInN, hOutN, hqN, htN⟩ := hPropsP a
            rw [hRetEq] at hpcN; obtain ⟨_, _, hTA, hIcoA, hHNext₀⟩ := hAns₀ a.1 a.2
            dsimp only at hTA hIcoA
            obtain ⟨hOutBankAns, hCW_tot⟩ := hAnsMeta a
            have hTSubLe := Nat.mul_le_mul_left 3 (Nat.sub_le_sub_left (by clear * -; omega :
              c₀.time ≤ c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length) T₀)
            have hBankEq := writeWords_bank_eq (bankBase := bankBase) (bankSize := bankSz w)
              (outR := c₀.data.regs outR) (mem_R := c₀.data.mem) (mem_L := c_hub.data.mem)
              (ws := packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))) hMemBankQ hIcoA
            dsimp only at hBankEq; rw [← hAOQ, ← hHubAO] at hBankEq
            have hMemBankN : ∀ u < bankSz w, (nextP a).data.mem (bankBase + u) =
                (writeWords c₀.data.mem (c₀.data.regs outR) (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')))) u := fun u hu => by
              rw [← hBankEq.1 u hu]
              by_cases hInW : c_hub.data.regs regAOut ≤ bankBase + u ∧
                  bankBase + u < c_hub.data.regs regAOut + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length
              · rw [show bankBase + u = c_hub.data.regs regAOut + (bankBase + u - c_hub.data.regs regAOut) by omega, writeWords_in _ _ _ _ (by omega)]
                exact hInN _ (by omega)
              · rw [writeWords_out _ _ _ _ (by omega)]; exact hOutN _ (Or.inl (by unfold hubBuf1Addr; omega)) (by omega)
            have hTimeNext2W : (nextP a).time + (2 * w + 4) +
                (3 * (T₀ - (c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length)) +
                (qP - 1) * primGlue + 36 * (wEx - (primCallWords w bPrim pq - qs.bPrimWords)) + 20) + postReserve ≤ maxTime := by
              rw [hHubAL] at htN; dsimp only [c_hub, c_q1] at htN; rw [hPMul] at hTPre
              dsimp only [primGlue] at hTPre ⊢
              have hcwLe' : primCallWords w bPrim pq - qs.bPrimWords ≤ wEx := by omega
              omega
            have hDispLe := le_trans (advDispFuel_le_of_lt_pow hw1 hSitesLt) (Nat.le_succ w)
            obtain ⟨c_L', hExDisp, hpcL', hMemDisp, hqDisp, hTcDisp, htDisp, hOL_set, hFrDisp⟩ :=
              relocCallDisp_exec (spec := S₀) (maxTime := maxTime) (embStage j hr₀) bankBase (bankSz w)
                unitPC qCallPC exitPC faultPC p₀ hProgUnit hk hSite (by unfold Fits; exact hSitesLt)
                (nextP a) hpcN ((hSavedN regRetIdx (isHubSavedReg_regRetIdx hrChain 0)).trans hHubRI) (by omega)
            have hStepSuppAns : RAMStep.next (c₀_after a) ∈
                supportAnsAt bPrim (ramStepWithin (spec := Prim) w RAMMacros.none T₀ p₀ c₀) := by
              rw [supportAnsAt, hStepQ₀, mem_support_bind_iff]; exact ⟨a, by change a ∈ support (liftM _); simp, by simp⟩
            have hKeepReg : ∀ rg : CReg r_A, rg ≠ regTmp1 → rg ≠ fR (embStage j hr₀ outLen) →
                IsHubSavedReg hrChain 0 rg → rg ≠ regHubCaller hrChain →
                rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
                c_L'.data.regs rg = c_L.data.regs rg := fun rg h1 h2 h3 h4 h5 =>
              (hFrDisp rg h1 h2).trans ((hSavedN rg h3).trans ((set_regs_ne c_q.data h4).trans (hFrQ rg h5)))
            have hKeepSReg : ∀ (i_s : Fin rChain), 16 ≤ i_s.val → i_s.val < 112 →
                c_L'.data.regs (fR i_s) = c_L.data.regs (fR i_s) := fun i_s hLo hHi =>
              hKeepReg (fR i_s) (by linker_ne) (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [embStage] at this; omega)
                (isHubSavedReg_fR hrChain 0 i_s (by omega) (by omega))
                (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [regHubCaller] at this; omega) (by linker_not_mem)
            rw [hExDisp]
            exact ih (ramDataFits_of_stepWithin_gen hFits₀ (supportAnsAt_subset_support bPrim _ hStepSuppAns))
              hHNext₀ (hCanonNext _ hStepSuppAns) (hQSpAfter a) hpcL'
              (fun idx => by
                by_cases hi : idx = outLen
                · subst hi; rw [hOL_set, hOLN]; simp [c₀_after]
                · rw [hKeepReg _ (sysReg_ne_fR 16 (by decide) _).symm (fun h => hi (embStage_injective j hr₀ (fR_injective h)))
                    (isHubSavedReg_fR hrChain 0 _ (by dsimp [embStage]; omega) (by dsimp [embStage]; omega))
                    (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [embStage, regHubCaller] at this; omega) (by linker_not_mem),
                    hRegs idx]; simp [c₀_after, Function.update_of_ne hi])
              (fun u hu => by rw [hMemDisp]; exact hMemBankN u hu)
              { hZero := (hFrDisp regZero (by linker_ne) (sysReg_ne_fR 0 (by decide) _)).trans hGN.hZero
                hOne := (hFrDisp regOne (by linker_ne) (sysReg_ne_fR 1 (by decide) _)).trans hGN.hOne
                hW := (hFrDisp regW (by linker_ne) (sysReg_ne_fR 2 (by decide) _)).trans hGN.hW
                hMemOut := fun addr _ => by rw [hMemDisp]; exact hGN.hMemFits addr
                hTouched := fun addr ha => by rw [hTcDisp] at ha; exact hGN.hTouched addr ha
                hCapsFit := fun cls => by rw [hFrDisp (capReg cls) (by linker_ne) (capReg_ne_fR cls _)]; exact hGN.hCapsFit cls
                hLocal := hLocalPres hInv.hLocal
                  (fun rg hB => hKeepReg rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_embStage hB j le_rfl hr₀ outLen)
                    (isHubSavedReg_of_isSavedBelow 0 hB)
                    (by rcases hB with ⟨k0, rfl⟩ | ⟨i0, hi0, rfl⟩; exact (fR_ne_fA _ k0).symm
                        intro h; have := congrArg Fin.val (fR_injective h); dsimp [regHubCaller] at this; omega)
                    (by linker_savedB_not_mem (by omega), hB))
                  (fun addr hM => by
                    have hNotB := isSavedMemBelow_not_stageBank j le_rfl hM; have hNotH := isSavedMemBelow_not_hub (by omega) hM
                    have hAOGe : bankBase ≤ c_hub.data.regs regAOut := by rw [hHubAO, hAOQ]; cond_solve!
                    rw [hMemDisp, hOutN addr (by rcases hNotH with h1 | h2; exact Or.inl h1; exact Or.inr h2)
                      (by dsimp only [bankBase] at hAOGe hOutBankAns; omega)]; exact congrFun hmemQ addr)
                  (hKeepSReg _ (by dsimp [sFuel1]; omega) (by dsimp [sFuel1]; omega))
                  (hKeepSReg _ (by dsimp [sFuel2]; omega) (by dsimp [sFuel2]; omega))
                  (hKeepSReg _ (by dsimp [sMode]; omega) (by dsimp [sMode]; omega))
                  (hKeepSReg _ (by dsimp [sBit]; omega) (by dsimp [sBit]; omega))
                hC0 := (hFrDisp (capReg 0) (by linker_ne) (capReg_ne_fR 0 _)).trans (hCapN.trans (by rw [hHubC0]))
                hC1 := (hKeepReg (capReg 1) (by linker_ne) (capReg_ne_fR 1 _) (isHubSavedReg_otherCap hrChain (by decide))
                  (capReg_ne_fR 1 _) (by linker_not_mem)).trans hInv.hC1
                hQLe := by rw [hqDisp, hqN]; dsimp only [c_hub, c_q1]; have := hInv.hQLe; omega
                hTime := by dsimp only [c₀_after]; clear * - hTimeNext2W htDisp hDispLe; omega }
              (hNext0 a).1 (hNext0 a).2
        · obtain ⟨c_ex, hExH, hpcEx, hmemEx, hqEx, htcEx, htEx, hALEx, hAPEx_lo, hAPEx_hi, hUnpEx, hFrEx⟩ := hStubL (by omega)
          have hSimH : SimAns Prim bPrim (ramExec (spec := Prim) w p₀ T₀ c₀) = pure (some (outBits, c₀')) := by
            rw [ramExec_step w p₀ T₀ c₀ (by omega), hSW]; simp
          rw [hExH, hSimH, simulateQ_pure, pure_bind]
          have hOutLen : c_ex.data.regs regALen = outBits.length := by rw [hALEx, hts, unpackWords_length (by omega)]
          have hc₀'_eq : c₀' = RAMCfg.mk c₀.pc c₀.data (c₀.time + 1 + wordsFor w (c₀.data.regs len)) c₀.queries
              (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))) := by
            unfold ramStepWithin ramStep at hSW
            simp only [hp₀, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega,
              ↓reduceIte, hFitH, pure_bind, hPreT] at hSW
            injection hSW with hStepEq; cases hStepEq; rfl
          have hc₀_data : c₀'.data = c₀.data := by rw [hc₀'_eq]
          have hMemBankEx : ∀ u < bankSz w, c_ex.data.mem (bankBase + u) = c₀'.data.mem u :=
            fun u hu => by rw [hc₀_data, hmemEx]; exact hMem u hu
          have hGEx := hInv.toGlobal (hc₀_data ▸ hFits₀) hMemBankEx hFrEx (by linker_not_mem) (by linker_not_mem)
            (by linker_not_mem) (fun _ => by linker_not_mem) hmemEx htcEx
          have hLEx := hLocalPres hInv.hLocal (fun rg hB => hFrEx rg (by linker_savedB_not_mem (by omega), hB))
            (fun addr _ => congrFun hmemEx addr) (hFrEx (sFuel1 j) (by linker_not_mem))
            (hFrEx (sFuel2 j) (by linker_not_mem)) (hFrEx (sMode j) (by linker_not_mem))
            (hFrEx (sBit j) (by linker_not_mem))
          rw [hOutLen] at hAPEx_hi hUnpEx
          exact hExit outBits ⟨c₀'.data, c₀'.touched⟩ c0 c_ex (hc₀_data ▸ hFits₀) hPost hGEx hLEx
            ((hFrEx (capReg 0) (by linker_not_mem)).trans hInv.hC0) ((hFrEx (capReg 1) (by linker_not_mem)).trans hInv.hC1)
            (by rw [hqEx]; exact hInv.hQLe) hpcEx ⟨hOutLen, by rw [← hOutLen, hALEx]; exact hFits₀.1 len⟩
            hAPEx_lo hAPEx_hi hUnpEx
            (fun i => by rw [hc₀_data, hFrEx (fR (embStage j hr₀ i)) (by linker_not_mem)]; exact hRegs i)
            hMemBankEx (by have := hInv.hTime; omega)
  exact hLoop T₀ hFits₀ hH₀ hC₀ hQSp₀ (by rw [hc₀pc, callOff_zero, Nat.add_zero]; exact hpcStart)
    (fun i => by rw [hc₀regs]; exact hRegsStart i) (fun u hu => by rw [hc₀mem]; exact hMemStart u hu)
    { hZero := hGStart.hZero, hOne := hGStart.hOne, hW := hGStart.hW, hMemOut := fun addr _ => hGStart.hMemFits addr,
      hTouched := hGStart.hTouched, hCapsFit := hGStart.hCapsFit, hLocal := hLStart, hC0 := hC0Start, hC1 := rfl,
      hQLe := le_rfl, hTime := by rw [hc₀t, Nat.sub_zero]; dsimp [coinPhaseCost, primGlue] at hTimeStart ⊢; omega }

/-! ### `ambCoinEval1`, `coinFinAndHalt_exec`, `Coin1Spec`, `closeCoin1`, & `closeCoin1_single` -/

/-- Ambient-primitive 1-stage `Coin` handle loop over `unifSpec + S₀` (`rfl` with
`liftCoinHandleLoop` when `S₀ = Prim` and `liftCoin = fun X => X`). -/
@[expose] def ambCoinHandleLoop {ιP ι₀ ιG : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG}
    {aOut : Type} [BitCodec Prim.Domain] [BitPair Prim]
    {r : ℕ}
    (liftCoin : OComp Prim (List Bool × RAMSnapshot r) →
      OComp S₀ (List Bool × RAMSnapshot r))
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OComp (S₀ + G) aOut) :
    ℕ → RAMSnapshot r → OComp S₀ (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OComp S₀ (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => do
          let v ← OQ S₀ (.inl u)
          rec v fuel snap
      | .inr (.inl spq) => do
          let v ← OQ S₀ (.inr spq)
          rec v fuel snap
      | .inr (.inr t) =>
          match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => do
              let (outBits, snap') ←
                liftCoin (evalRAMPhase (spec := Prim) w M handleP (tStep t) snap (game.encQ t))
              rec (game.decR t outBits) fuel' snap')
    oa

/-- Ambient-primitive 1-stage `Coin` transducer evaluation over `unifSpec + S₀`. -/
@[expose] def ambCoinEval1 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (liftCoin : ∀ {α : Type}, OComp Prim α → OComp S₀ α)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G Prim T In aIn aOut Out)
    (A : aIn → OComp (S₀ + G) aOut) (x : In) (qFuel : ℕ) :
    OComp S₀ Out := do
  let (aBits, snap₀) ←
    liftCoin (evalRAMPhase (spec := Prim) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
      (ws.cIn.encode x))
  let (b, snap₁) ←
    ambCoinHandleLoop liftCoin wd M R.handleP (stepFuel wd R.tStep R.tStepK ws.game) ws.game
      ws.cAOut (A (ws.cAIn.decodeOut aBits)) qFuel snap₀
  let (outBits, _) ←
    liftCoin (evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap₁ (ws.cAOut.encode b))
  pure (ws.cOut.decodeOut outBits)

@[simp] theorem ambCoinEval1_id_eq_liftCoin1 {ιP ιG ιT : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G Prim T In aIn aOut Out)
    (A : aIn → OComp (Prim + G) aOut) (x : In) (qFuel : ℕ) :
    ambCoinEval1 (S₀ := Prim) (fun X => X) R wd M ws A x qFuel =
      liftCoin1 R wd M ws A x qFuel := rfl

private theorem simPrimCoin_liftPrimInrCoin_comm {ιB ιP : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {α : Type}
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (X : OComp Prim α) :
    simulateQ (simPrimCoin (fun q : (Base + Prim).Domain => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p))
      (simulateQ (liftPrimInrCoin Base Prim) X) = simulateQ (simPrimCoin primImpl) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q' mx' ih' =>
      rcases q' with u | p <;> simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, simPrimCoin] <;>
        exact bind_congr fun r => ih' r

private theorem simPrimCoin_liftM_probComp {ιP : Type} {Prim : OracleSpec ιP} {α : Type}
    (primImpl : QueryImpl Prim ProbComp) (m : ProbComp α) :
    simulateQ (simPrimCoin primImpl) (liftM m : OComp Prim α) = m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change simulateQ (simPrimCoin primImpl) ((OracleSpec.query (spec := unifSpec + Prim) (.inl u) :
        OComp Prim (unifSpec.Range u)) >>= fun v => (liftM (mx v) : OComp Prim α)) = _
      simp only [simulateQ_bind, simulateQ_spec_query, simPrimCoin]; exact bind_congr fun v => ih v

private theorem construct_liftM_probComp {ιG ιP : Type} {G : OracleSpec ιG} {Prim : OracleSpec ιP}
    {α β γ St : Type} (F : OComp G α → St → OComp Prim γ)
    (hInl : ∀ (u : ℕ) (k : unifSpec.Range u → OComp G α) (st : St),
      F (LOQ G (.inl u) >>= k) st =
        (query (spec := unifSpec + Prim) (.inl u) : OComp Prim (unifSpec.Range u)) >>=
          fun v => F (k v) st)
    (m : ProbComp β) (k : β → OComp G α) (st : St) :
    F ((liftM m : OComp G β) >>= k) st =
      (liftM m : OComp Prim β) >>= fun a => F (k a) st := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change F (LOQ G (.inl u) >>=
          fun v => (liftM (mx v) : OComp G β) >>= k) st =
        ((query (spec := unifSpec + Prim) (.inl u) : OComp Prim (unifSpec.Range u)) >>=
          fun v => (liftM (mx v) : OComp Prim β) >>= fun a => F (k a) st)
      rw [hInl]; exact bind_congr fun v => ih v

private theorem simPrimCoin_l3_ind {ιB ιP ιG : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {G : OracleSpec ιG} {aOut γ St : Type}
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (FL : OComp ((Base + Prim) + G) aOut → St → OComp (Base + Prim) γ)
    (FR : OComp G aOut → St → OComp Prim γ)
    (hPure : ∀ b st,
      simulateQ (simPrimCoin (fun q : (Base + Prim).Domain => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p)) (FL (pure b) st) =
      simulateQ (simPrimCoin primImpl) (FR (pure b) st))
    (hLInl : ∀ u (mx : unifSpec.Range u → OComp ((Base + Prim) + G) aOut) st,
      FL (LOQ ((Base + Prim) + G) (.inl u) >>= mx) st =
        LOQ (Base + Prim) (.inl u) >>= fun v => FL (mx v) st)
    (hLBP : ∀ bp (mx : (Base + Prim).Range bp → OComp ((Base + Prim) + G) aOut) st,
      FL (LOQ ((Base + Prim) + G) (.inr (.inl bp)) >>= mx) st =
        LOQ (Base + Prim) (.inr bp) >>= fun v => FL (mx v) st)
    (hRInl : ∀ u (k : unifSpec.Range u → OComp G aOut) st,
      FR (LOQ G (.inl u) >>= k) st =
        (query (spec := unifSpec + Prim) (.inl u) : OComp Prim _) >>= fun v => FR (k v) st)
    (hGame : ∀ (gq : G.Domain) (mx : G.Range gq → OComp ((Base + Prim) + G) aOut) (st : St),
      (∀ r st',
        simulateQ (simPrimCoin (fun q : (Base + Prim).Domain => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p)) (FL (mx r) st') =
        simulateQ (simPrimCoin primImpl) (FR (simulateQ (simPrimAdv (fun q : (Base + Prim).Domain => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p) G) (mx r)) st')) →
      simulateQ (simPrimCoin (fun q : (Base + Prim).Domain => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p))
        (FL ((liftM (OracleSpec.query (spec := unifSpec + ((Base + Prim) + G)) (.inr (.inr gq))) : OComp ((Base + Prim) + G) _) >>= mx) st) =
      simulateQ (simPrimCoin primImpl)
        (FR ((liftM (OracleSpec.query (spec := unifSpec + G) (.inr gq)) : OComp G _) >>= fun r =>
          simulateQ (simPrimAdv (fun q : (Base + Prim).Domain => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p) G) (mx r)) st))
    (oa : OComp ((Base + Prim) + G) aOut) (st : St) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    simulateQ (simPrimCoin sumImpl) (FL oa st) =
    simulateQ (simPrimCoin primImpl) (FR (simulateQ (simPrimAdv sumImpl G) oa) st) := by
  intro sumImpl
  induction oa using OracleComp.inductionOn generalizing st with
  | pure b => exact hPure b st
  | query_bind q mx ih =>
      rcases q with u | (bp | gq)
      · change simulateQ (simPrimCoin sumImpl) (FL ((liftM (OracleSpec.query (spec := unifSpec + ((Base + Prim) + G)) (.inl u)) : OracleComp _ _) >>= mx) st) =
          simulateQ (simPrimCoin primImpl) (FR ((liftM (OracleSpec.query (spec := unifSpec + G) (.inl u)) : OracleComp _ _) >>= fun v => simulateQ (simPrimAdv sumImpl G) (mx v)) st)
        rw [hLInl, hRInl]
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simPrimCoin]
        exact bind_congr fun v => ih v st
      · change simulateQ (simPrimCoin sumImpl) (FL ((liftM (OracleSpec.query (spec := unifSpec + ((Base + Prim) + G)) (.inr (.inl bp))) : OracleComp _ _) >>= mx) st) =
          simulateQ (simPrimCoin primImpl) (FR ((liftM (sumImpl bp) : OComp G _) >>= fun v => simulateQ (simPrimAdv sumImpl G) (mx v)) st)
        rw [hLBP, construct_liftM_probComp FR hRInl, simulateQ_bind, simulateQ_bind,
          simulateQ_spec_query, simPrimCoin, simPrimCoin_liftM_probComp]
        exact bind_congr fun v => ih v st
      · exact hGame gq mx st (fun r st' => ih r st')

theorem simulateQ_simPrimCoin_ambCoinHandleLoop_l3 {ιB ιP ιG : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {G : OracleSpec ιG} {aOut : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OComp ((Base + Prim) + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    simulateQ (simPrimCoin sumImpl)
      (ambCoinHandleLoop (fun X => simulateQ (liftPrimInrCoin Base Prim) X)
        w M handleP tStep game cAOut oa fuel snap) =
    simulateQ (simPrimCoin primImpl)
      (runRAMHandleLoop (W_chal := Prim) w M handleP tStep game cAOut
        (simulateQ (simPrimAdv sumImpl G) oa) fuel snap) :=
  simPrimCoin_l3_ind baseImpl primImpl
    (fun X (st : ℕ × RAMSnapshot r) => ambCoinHandleLoop (fun Y => simulateQ (liftPrimInrCoin Base Prim) Y) w M handleP tStep game cAOut X st.1 st.2)
    (fun X (st : ℕ × RAMSnapshot r) => runRAMHandleLoop (W_chal := Prim) w M handleP tStep game cAOut X st.1 st.2)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => by dsimp only [runRAMHandleLoop]; simp only [OracleComp.construct_query_bind])
    (fun gq mx st ih => by
      rcases st with ⟨_ | fuel', snap'⟩
      · rfl
      · dsimp only [ambCoinHandleLoop, runRAMHandleLoop]
        simp only [OracleComp.construct_query_bind, simulateQ_bind]
        rw [simPrimCoin_liftPrimInrCoin_comm baseImpl primImpl]
        exact bind_congr fun p => ih (game.decR gq p.1) (fuel', p.2))
    oa (fuel, snap)

theorem simulateQ_simPrimCoin_ambCoinEval1_l3 {ιB ιP ιG ιT : Type}
    {Base : OracleSpec.{0, 0} ιB} {Prim : OracleSpec.{0, 0} ιP}
    {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G Prim T In aIn aOut Out)
    (A : aIn → OComp ((Base + Prim) + G) aOut) (x : In) (qFuel : ℕ) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    simulateQ (simPrimCoin sumImpl)
      (ambCoinEval1 (fun X => simulateQ (liftPrimInrCoin Base Prim) X) R wd M ws A x qFuel) =
    simulateQ (simPrimCoin primImpl)
      (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv sumImpl G) (A a)) x qFuel) := by
  intro sumImpl
  have hComm : ∀ {α : Type} (X : OComp Prim α),
      simulateQ (simPrimCoin sumImpl) (simulateQ (liftPrimInrCoin Base Prim) X) = simulateQ (simPrimCoin primImpl) X :=
    fun X => simPrimCoin_liftPrimInrCoin_comm baseImpl primImpl X
  unfold ambCoinEval1 OracleRAMTransducer.evalKernel
  rw [simulateQ_bind, simulateQ_bind, hComm]
  refine bind_congr fun ⟨aBits, snap₀⟩ => ?_
  have hLoop : simulateQ (simPrimCoin sumImpl)
      (ambCoinHandleLoop (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handleP
        (stepFuel wd R.tStep R.tStepK ws.game) ws.game ws.cAOut (A (ws.cAIn.decodeOut aBits)) qFuel snap₀) =
      simulateQ (simPrimCoin primImpl)
      (runRAMHandleLoop (W_chal := Prim) wd M R.handleP (stepFuel wd R.tStep R.tStepK ws.game) ws.game ws.cAOut
        (simulateQ (simPrimAdv sumImpl G) (A (ws.cAIn.decodeOut aBits))) qFuel snap₀) :=
    simulateQ_simPrimCoin_ambCoinHandleLoop_l3 baseImpl primImpl wd M R.handleP _ ws.game ws.cAOut _ qFuel snap₀
  rw [simulateQ_bind, simulateQ_bind, hLoop]
  refine bind_congr fun ⟨b, snap₁⟩ => ?_
  rw [simulateQ_bind, simulateQ_bind, hComm]
  exact bind_congr fun _ => by simp only [simulateQ_pure]

section CoinDistHelpers

variable {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
  [BitCodec Prim.Domain] [BitPair Prim]
  [BitCodec S₀.Domain] [BitPair S₀]
  {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}

/-- Shared finish + `canonBoolHaltCode` tail for `closeCoin1` and `closeCoin2`: from `loadFinPC`,
loads `[b]` (`sBit j`) into `stageBank w j`, executes `finishP`, and halts cleanly with `[b_out]`. -/
private theorem coinFinAndHalt_exec_at15
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) (hLawPrim : LawfulBitCodec Prim.Domain)
    {r₀ r_A w slotWords maxTime abortPC faultPC loadFinPC finCallPC topHDonePC finCallerID : ℕ}
    {retTargets : List ℕ} {p : CProg r_A}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (finishP : RAMProgram r₀) {tFin QFin : ℕ} (Q_fin : CoinPhaseQSpec)
    (decodeOut : List Bool → Bool) (hOutDec : ∀ bs : List Bool, decodeOut bs = decodeOrDefault false bs)
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec .one S₀ w clsPredOne)
    (hCaller : finCallerID < retTargets.length)
    (hRetEq : retTargets[finCallerID]'hCaller = relocCallDispPC (loadFinPC + 4) finishP)
    (H : HubCtx hrChain w maxTime abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) retTargets faultPC p)
    (hCallerFit : Fits w finCallerID) (hSitesFin : (advQuerySitesAux 0 finishP).length < 2 ^ w)
    (hTFinBank : tFin ≤ bankSz w) (hwTFin : w * tFin < 2 ^ w)
    (hProgLoad : ProgAt p loadFinPC (loadBoolForStageCode w j))
    (hProgFin : ProgAt p (loadFinPC + 4)
      (relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
        (loadFinPC + 4) finCallPC topHDonePC faultPC finishP))
    (hProgFinCall : ProgAt p finCallPC (coinQCallCode finCallerID (CE.rawPrimHubPC 14)))
    (hProgHalt : ProgAt p topHDonePC (canonBoolHaltCode w slotWords topHDonePC))
    {snap : RAMSnapshot r₀} (b : Bool) {cap0 : ℕ} (c_lf : CCfg r_A)
    (hFitsSnap : RAMDataFits w snap.data)
    (hHaltsFin : RAMPhaseHaltsStepAt Prim w finishP tFin QFin (bankSz w) bPrim
      (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b])
    (hCanonFin : RAMPhaseCanonQueriesWhere Prim w
      (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      finishP tFin bPrim snap [b])
    (hQBFin : CoinPhaseQBound Prim w bPrim finishP tFin Q_fin snap [b])
    (hGLf : GlobalStateInv w c_lf) (hpcLf : c_lf.pc = loadFinPC)
    (hC0Lf : c_lf.data.regs (capReg 0) = cap0) (hBitLf : c_lf.data.regs (sBit j) = (if b then 1 else 0))
    (hRegsLf : ∀ idx : Fin r₀, c_lf.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hMemLf : ∀ u < bankSz w, c_lf.data.mem (stageBank w j + u) = snap.data.mem u)
    (hTimeLf : c_lf.time + 4 + coinPhaseCost w (retTargets.length - 1) tFin Q_fin + 10 ≤ maxTime) :
    CoupQB clsPredOne (TopRelNoQ w r_A maxTime) cap0 0
      (SimExec S₀ bS₀ w p maxTime c_lf)
      (SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none finishP tFin snap [b]) >>=
          fun (outBits, _) => pure (decodeOut outBits))) := by
  have hj8 := j.isLt; have hPow := G_geom.pow_eq
  obtain ⟨c_fu, hExLF, hGFu, hpcFu, hMemInFu, _, _, htFu, hFrFu⟩ :=
    loadBoolForStageCode_exec (spec := S₀) (maxTime := maxTime) j G_geom hProgLoad snap b c_lf hpcLf hGLf hBitLf hMemLf (by omega)
  rw [hExLF, simulateQ_bind, show (fun x : List Bool × RAMSnapshot r₀ => SimAns S₀ bS₀ (pure (decodeOut x.1))) = (fun x => pure (decodeOut x.1)) from funext fun _ => rfl]
  exact coinPhase_exec CE hLawPrim j hr₀ finishP Q_fin G_geom hMode hCaller hRetEq H hCallerFit
    hSitesFin hTFinBank hwTFin hProgFin hProgFinCall _ (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) 10
    (fun x => pure (decodeOut x.1))
    (fun out₀ _ _ c_ex _ _ hGEx _ _ _ _ hpcEx ⟨hALEx, _⟩ _ hAPHiEx hUnpEx _ _ hTimeEx => by
      have hBankEnd : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
      obtain ⟨c_end, hsEnd, htEnd, _, hTcEnd, hDecEnd⟩ :=
        canonBoolHaltCode_exec_at15 (spec := S₀) (maxTime := maxTime) G_geom hProgHalt (decodeOut out₀) c_ex hpcEx hGEx
          (by rw [hALEx]; unfold Fits; omega) (fun x hx => by rw [hALEx] at hx; have := (Finset.mem_Ico.1 hx).2; omega)
          (by rw [hALEx, hUnpEx, hOutDec]) (by omega)
      rw [hsEnd, simulateQ_pure]; exact CoupPureQB.pure ⟨[decodeOut out₀], c_end, decodeOut out₀, [], rfl, by omega, hTcEnd, hDecEnd, rfl⟩)
    hFitsSnap hHaltsFin hCanonFin hQBFin hGFu trivial ((hFrFu (capReg 0) (by linker_ne) (by linker_ne)).trans hC0Lf) hpcFu
    (fun idx => (hFrFu _ (by linker_ne) (by linker_ne)).trans (hRegsLf idx)) hMemInFu (by omega)

private theorem closeCoin_boot_prol_at15
    {Ctx : Type} {r_A w slotWords T_linked abortPC prolPC entryPC subBasePC q_prim postRes : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {postRets : List ℕ} {p : CProg r_A}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (hMode : ModeSpec .one S₀ w clsPredOne)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (H_hub : HubCtx hrChain w T_linked abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ postRets) abortPC p)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hCallersFit : skel.numCallers + prol.numCallers + postRets.length < 2 ^ 64)
    (hPBoot : ProgAt p 0 (constBootHeader w q_prim 0 0 0))
    (hPPre : ProgAt p 6 (bootPreBody w prolPC))
    (hPProl : ProgAt p prolPC (prol.mkCode prolPC entryPC 14 abortPC))
    (hFitQPrim : Fits w q_prim) (hTime : 8 + prol.totalBudget + postRes ≤ T_linked)
    (rc : BitVec 256 × BitVec 256)
    (k_sub : Ctx → OComp S₀ Bool)
    (hSynOne : IsQueryBoundP (evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc)
      (fun q => q.isRight = true) q_prim)
    (hQBPrim : IsQueryBoundP (SimAns S₀ bS₀ (prol.comp rc >>= k_sub))
      (fun q => liftPred (clsPredOne 0) q = true) q_prim)
    (hCont : ∀ (o : Ctx) (cap0' : ℕ) (c_ent : CCfg r_A),
      GlobalStateInv w c_ent → InitBelow w (initP0 o) (j.val + 1) c_ent →
      c_ent.pc = entryPC → c_ent.data.regs (capReg 0) = cap0' →
      c_ent.data.regs (capReg 1) = 0 →
      unpackWords w c_ent.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
      c_ent.time + prol.subTime o + postRes ≤ T_linked →
      CoupQB clsPredOne (TopRelNoQ w r_A T_linked) cap0' 0
        (SimExec S₀ bS₀ w p T_linked c_ent)
        (SimAns S₀ bS₀ (k_sub o))) :
    RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
    eqOnAnsAt (spec := S₀) bS₀
      (evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc)
      (prol.comp rc >>= k_sub) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := G_geom.hw_lo; bound_solve
  have hEncRC : (BitCodec.encode rc).length = 512 := by rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
  refine closeTop_boot_prol_at15 (postRes := postRes) G_geom hNE hMode prol H_hub
    (by rw [skel.hRetLen]; exact hProlCaller.symm)
    (by rw [skel.hRetLen]; exact lt_of_lt_of_le hCallersFit hPow64)
    hPBoot hPPre hPProl hFitQPrim (Nat.two_pow_pos w) rc hEncRC
    (lt_of_lt_of_le (by decide : 512 < 2 ^ 64) hPow64)
    (by have hw64 := G_geom.hw_lo; have hb4 := G_geom.bank_ge_four
        have hle : wordsFor w 512 ≤ 9 := by
          simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_le_of_le_mul (by omega)
        omega)
    hTime k_sub hSynOne hQBPrim (isQueryBoundP_false_cls1 _)
    fun o cap0' cap1' c_ent hGEnt hInitB hpcEnt hC0Ent hC1Ent hC1Le hSlot28 hTimeEnt _ => ?_
  subst hC1Le; exact hCont o cap0' c_ent hGEnt hInitB hpcEnt hC0Ent hC1Ent (hSlot28 rfl) hTimeEnt

private abbrev CoinStageLocalInv {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (cRef : CCfg r_A) (vF1 vF2 vMd : ℕ) (c : CCfg r_A) : Prop :=
  (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = cRef.data.regs rg) ∧
  (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = cRef.data.mem addr) ∧
  c.data.regs (sFuel1 j) = vF1 ∧ c.data.regs (sFuel2 j) = vF2 ∧ c.data.regs (sMode j) = vMd

private theorem coinStageLocalInv_pres {r_A w slotWords : ℕ} {j : Fin 8}
    {cRef : CCfg r_A} {vF1 vF2 vMd : ℕ}
    {c₁ c₂ : CCfg r_A}
    (h : CoinStageLocalInv w slotWords j cRef vF1 vF2 vMd c₁)
    (hR : ∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg)
    (hM : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr)
    (hF1 : c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j))
    (hF2 : c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j))
    (hMd : c₂.data.regs (sMode j) = c₁.data.regs (sMode j))
    (_ : c₂.data.regs (sBit j) = c₁.data.regs (sBit j)) :
    CoinStageLocalInv w slotWords j cRef vF1 vF2 vMd c₂ :=
  ⟨fun rg hB => (hR rg hB).trans (h.1 rg hB),
   fun a hMB => (hM a hMB).trans (h.2.1 a hMB),
   hF1.trans h.2.2.1, hF2.trans h.2.2.2.1, hMd.trans h.2.2.2.2⟩

private theorem coinQCalls3_sum_le {r_A c0 c1 c2 rawPC : ℕ}
    (h0 : c0 < immCapC) (h1 : c1 < immCapC) (h2 : c2 < immCapC) (hRaw : rawPC < immCapC) :
    ((coinQCallCode (r_A := r_A) c0 rawPC ++ coinQCallCode c1 rawPC ++
      coinQCallCode c2 rawPC).map ramInstrBits).sum ≤ 500 * 6 := by
  have mk := fun {cid : ℕ} (hc : cid < immCapC) =>
    show ((coinQCallCode (r_A := r_A) cid rawPC).map ramInstrBits).sum ≤ 500 * 2 by
      simpa [coinQCallCode_length] using ramInstrBits_sum_le_of_progSmallC (coinQCallCode_progSmallC (r_A := r_A) hc hRaw)
  have s0 := mk h0; have s1 := mk h1; have s2 := mk h2
  list_sum_solve

private theorem closeCoin_singleHub_qb {Ctx : Type} {r_A w slotWords prolPC entryPC subBasePC abortPC q_prim T_linked : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (j : Fin 8) (hw1 : 1 ≤ w)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (extraRets : List ℕ) (midBody : CProg r_A)
    (hProlGe : 14 ≤ prolPC) (hEntryGe : 14 ≤ entryPC) (hSubGe : 14 ≤ subBasePC) (hAbGe : 14 ≤ abortPC)
    (hExtraGe : ∀ t ∈ extraRets, 14 ≤ t)
    (hMidAllow : ProgAllowed CAllow r_A
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]) midBody) :
    let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ extraRets
    let p := constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
        prol.mkCode prolPC entryPC 14 abortPC ++ midBody ++
        canonBoolHaltCode w slotWords (abortPC - 8) ++ abortHaltCode w slotWords)
    14 + 8 ≤ abortPC →
    ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP (evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc)
        (fun q => q.isRight = true) q_prim := by
  intro retTargets p hAb22 rc
  have hTgt : ∀ t, 14 ≤ t → ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length] t :=
    fun _ ht => validCapTarget_ge .one ht
  have hPost : ProgAllowed CAllow r_A
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length])
      (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
        prol.mkCode prolPC entryPC 14 abortPC ++ midBody ++
        canonBoolHaltCode w slotWords (abortPC - 8) ++ abortHaltCode w slotWords) := by
    repeat' (with_reducible apply progAllowed_append)
    · exact primHubTailCode_progAllowed hrChain _ _ 8 14 retTargets abortPC (validCapTarget_8 .one)
        (hTgt _ hAbGe) (fun t ht _ => hTgt t ht) fun t ht =>
          hTgt t (topRetTargets_ge prol skel hProlGe hSubGe hExtraGe t ht)
    · exact prol.hProgAllowed prolPC entryPC 14 abortPC (hTgt _ hEntryGe)
        (fun _ _ => hTgt _ (by omega)) (hTgt _ hAbGe) (fun t ht _ => hTgt t (le_trans hProlGe ht))
    · exact hMidAllow
    · exact canonBoolHaltCode_progAllowed w slotWords (abortPC - 8) (hTgt _ (by omega))
    · exact abortHaltCode_progAllowed w slotWords
  exact singleHub_isQueryBoundP_one S₀ hw1 (by rw [bootPreBody_length]; change 6 + 2 + 6 ≤ abortPC; omega)
    (bootPreBody_progAllowed w prolPC hProlGe) hPost false rc

private theorem stageIn_with_consts_sum_le {r_A w slotWords basePC : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (inMode : StageInMode)
    (hdr : CProg r_A) (hHdr : ProgSmallC hdr)
    (hEnd : basePC + stageInCodeLen w inMode + 10 < immCapC) (hInSmall : StageInSmall w slotWords inMode) :
    ((hdr ++ stageInCode (r_A := r_A) w slotWords j.val (stageBank w j) basePC inMode).map ramInstrBits).sum ≤
      500 * (hdr.length + stageInCodeLen w inMode) := by
  have hj8 := j.isLt
  have hStgBkEndC : stageBank w j + bankSz w < immCapC := by
    unfold stageBank; have h1 := G_geom.bank_lt_immCap (by omega : 4 + j.val + 1 ≤ 15)
    rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  simpa only [List.length_append, stageInCode_length] using
    ramInstrBits_sum_le_of_progSmallC (progSmallC_append hHdr
      (stageInCode_progSmallC (r_A := r_A) (basePC := basePC) G_geom (le_of_lt hj8) inMode hStgBkEndC
        (by rw [stageInCode_length]; omega) (by cases inMode <;> exact hInSmall)))

private theorem loadGQ_with_hdr_sum_le {r_A w slotWords basePC : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hdr : CProg r_A) (hHdr : ProgSmallC hdr)
    (hEnd : basePC + 30 < immCapC) :
    ((hdr ++ loadGQAtStageBankCode (r_A := r_A) w j basePC).map ramInstrBits).sum ≤
      500 * (hdr.length + 28) := by
  simpa only [List.length_append, loadGQAtStageBankCode_length] using
    ramInstrBits_sum_le_of_progSmallC (progSmallC_append hHdr (loadGQAtStageBankCode_progSmallC j basePC G_geom hEnd))

private theorem extractBool_with_tail_sum_le {r_A basePC : ℕ} (j : Fin 8)
    (tail : CProg r_A) (hTail : ProgSmallC tail) (hEnd : basePC + 6 < immCapC) :
    ((extractBoolBitCode (r_A := r_A) (sBit j) basePC ++ tail).map ramInstrBits).sum ≤
      500 * (5 + tail.length) := by
  simpa only [List.length_append, extractBoolBitCode_length] using
    ramInstrBits_sum_le_of_progSmallC (progSmallC_append
      (extractBoolBitCode_progSmallC (sBit j) basePC (regSmall_fR_chain _) hEnd) hTail)

private theorem coin_stageIn_and_init_exec
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) (hLawPrim : LawfulBitCodec Prim.Domain)
    {r₀ r_A w slotWords maxTime abortPC stgInPC initUnitPC initCallPC subEntryPC cBase : ℕ}
    {retTargets : List ℕ} {p : CProg r_A}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {β : Type} (j : Fin 8) (hr₀ : r₀ ≤ 256) (inMode : StageInMode) (initP : RAMProgram r₀)
    {tInit QInit : ℕ} (Q_init : CoinPhaseQSpec) (G_geom : BankGeom w slotWords)
    (hMode : ModeSpec .one S₀ w clsPredOne) (hCal0 : cBase + 0 < retTargets.length)
    (hRet0 : retTargets[cBase + 0]'hCal0 = relocCallDispPC initUnitPC initP)
    (H_hub : HubCtx hrChain w maxTime abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) retTargets abortPC p)
    (hCal0Fit : Fits w (cBase + 0)) (hSites : (advQuerySitesAux 0 initP).length < 2 ^ w)
    (hTBank : tInit ≤ bankSz w) (hwT : w * tInit < 2 ^ w)
    (hInFits : StageInFits w slotWords j.val inMode)
    (hPStgIn : ProgAt p stgInPC (stageInCode w slotWords j.val (stageBank w j) stgInPC inMode))
    (hPUInit : ProgAt p initUnitPC (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) initUnitPC initCallPC subEntryPC abortPC initP))
    (hPCall0 : ProgAt p initCallPC (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14)))
    (hInitUnitEq : stgInPC + stageInCodeLen w inMode = initUnitPC)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {rf₁ rf₂ : Fin r_A → ℕ}, initP0 m₁ rf₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, rf₂ k = rf₁ k) → initP0 m₂ rf₂)
    (inBits : List Bool) {cap0' postRes : ℕ}
    (c_ent c_e : CCfg r_A)
    (hInitB : InitBelow w initP0 (j.val + 1) c_ent)
    (hGE : GlobalStateInv w c_e) (hpcE : c_e.pc = stgInPC)
    (hMemE : c_e.data.mem = c_ent.data.mem)
    (hSavedE : ∀ rg, IsSavedBelow j.val rg → c_e.data.regs rg = c_ent.data.regs rg)
    (hInSpec : stageInBits w slotWords c_ent.data.mem inMode = inBits)
    (hC0E : c_e.data.regs (capReg 0) = cap0') (hC1E : c_e.data.regs (capReg 1) = 0)
    (hEmbE : ∀ idx : Fin r₀, c_e.data.regs (fR (embStage j hr₀ idx)) = 0)
    (hIH : RAMPhaseHaltsStepAt Prim w initP tInit QInit (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w) post₀ (RAMSnapshot.empty r₀) inBits)
    (hIC : RAMPhaseCanonQueriesWhere Prim w (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length) initP tInit bPrim (RAMSnapshot.empty r₀) inBits)
    (hIQ : CoinPhaseQBound Prim w bPrim initP tInit Q_init (RAMSnapshot.empty r₀) inBits)
    (hTime : c_e.time + stageInStepBound w inMode + coinPhaseCost w (retTargets.length - 1) tInit Q_init + postRes ≤ maxTime)
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    (K_exit : List Bool × RAMSnapshot r₀ → OCompAns S₀ bS₀ β)
    (hCont : ∀ (aBits : List Bool) (snap₀ : RAMSnapshot r₀) (cap0_0 : ℕ) (c_sub : CCfg r_A),
      RAMDataFits w snap₀.data → post₀ aBits snap₀ → GlobalStateInv w c_sub → InitBelow w initP0 j.val c_sub →
      c_sub.data.regs (sFuel1 j) = c_e.data.regs (sFuel1 j) →
      c_sub.data.regs (sFuel2 j) = c_e.data.regs (sFuel2 j) →
      c_sub.data.regs (sMode j) = c_e.data.regs (sMode j) →
      c_sub.data.regs (capReg 0) = cap0_0 → c_sub.data.regs (capReg 1) = 0 →
      c_sub.pc = subEntryPC → (∀ idx : Fin r₀, c_sub.data.regs (fR (embStage j hr₀ idx)) = snap₀.data.regs idx) →
      (∀ u < bankSz w, c_sub.data.mem (stageBank w j + u) = snap₀.data.mem u) →
      c_sub.time + postRes ≤ maxTime →
      CoupQB clsPredOne Rel_final cap0_0 0
        (SimExec S₀ bS₀ w p maxTime c_sub) (K_exit (aBits, snap₀))) :
    CoupQB clsPredOne Rel_final cap0' 0
      (SimExec S₀ bS₀ w p maxTime c_e)
      (SimAns S₀ bS₀ (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none initP tInit (RAMSnapshot.empty r₀) inBits)) >>= K_exit) := by
  have hj8 := j.isLt
  obtain ⟨c_si, hsSi, hGSi, hpcSi, _, _, _, hMemBankSi0, hMemOutSi, _, htSi, hFrSi⟩ :=
    stageInCode_exec (spec := S₀) (maxTime := maxTime) (depth := j.val) j inMode G_geom hInFits hPStgIn c_e hpcE hGE (by omega)
  rw [hMemE, hInSpec] at hMemBankSi0
  have hSnap0Mem : ∀ u < bankSz w, c_ent.data.mem (stageBank w j + u) = (RAMSnapshot.empty r₀).data.mem u := fun u hu =>
    hInitB.2.1 _ (by
        unfold stageBank
        have : 4 * bankSz w ≤ (4 + j.val) * bankSz w := by bound_solve
        omega)
      (by
        unfold stageBank
        have : (4 + j.val + 1) * bankSz w ≤ (4 + (j.val + 1)) * bankSz w := by bound_solve
        rw [Nat.add_mul, Nat.one_mul] at this; omega)
  have hC1Si : c_si.data.regs (capReg 1) = 0 := (hFrSi _ (by linker_not_mem)).trans hC1E
  let localInv := CoinStageLocalInv w slotWords j c_ent (c_e.data.regs (sFuel1 j))
    (c_e.data.regs (sFuel2 j)) (c_e.data.regs (sMode j))
  rw [hsSi]
  exact coinPhase_exec CE hLawPrim j hr₀ initP Q_init G_geom hMode hCal0 hRet0 H_hub hCal0Fit hSites hTBank hwT
    hPUInit hPCall0 Rel_final localInv coinStageLocalInv_pres postRes K_exit
    (fun aBits snap₀ cap0_0 c_sub hFits₀ hPost₀ hGSub ⟨hRSub, hMSub, hF1, hF2, hMd⟩ hC0Sub hC1Sub0 _ hpcSub _ _ _ _ hRegsSub hMemSub hTimeSub =>
      hCont aBits snap₀ cap0_0 c_sub hFits₀ hPost₀ hGSub (initBelow_of_saved j hInitP0Pres hInitB hRSub hMSub)
        hF1 hF2 hMd hC0Sub (hC1Sub0.trans hC1Si) hpcSub hRegsSub hMemSub hTimeSub)
    (ramDataFits_empty w r₀) hIH hIC hIQ hGSi
    ⟨fun rg hB => (hFrSi rg (by linker_savedB_not_mem (by omega), hB)).trans (hSavedE rg hB),
     fun addr hM => (hMemOutSi addr (isSavedMemBelow_not_stageBank j le_rfl hM) (Or.inl (by
       have hLt := isSavedMemBelow_not_highSlot (by omega) hM; unfold stageScratchSlot slotBase at hLt ⊢
       have : (3 + 3 * j.val) * slotWords ≤ (4 + 3 * j.val) * slotWords := by bound_solve
       omega))).trans (congrFun hMemE addr),
     hFrSi _ (by linker_not_mem), hFrSi _ (by linker_not_mem), hFrSi _ (by linker_not_mem)⟩
    ((hFrSi _ (by linker_not_mem)).trans hC0E) (by rw [hpcSi, stageInCode_length, hInitUnitEq])
    (fun idx => (hFrSi _ (by linker_not_mem)).trans (hEmbE idx))
    (fun u hu => (hMemBankSi0 u hu).trans (writeWords_zero_congr (hSnap0Mem u hu))) (by omega)

private theorem coin_decFuel_loadGQ_and_phase
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) (hLawPrim : LawfulBitCodec Prim.Domain)
    {r₀ r_A w slotWords maxTime abortPC basePC zeroPC qCallPC exitPC callerID : ℕ}
    {retTargets : List ℕ} {p : CProg r_A}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop} {β : Type}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (iFuel : Fin rChain) (hiLo : 16 + 12 * j.val ≤ iFuel.val) (hiHi : iFuel.val < 128)
    (p₀ : RAMProgram r₀) {T₀ Q₀ : ℕ} (Q_p : CoinPhaseQSpec) (G_geom : BankGeom w slotWords)
    (hMode : ModeSpec .one S₀ w clsPredOne) (hCal : callerID < retTargets.length)
    (hRetEq : retTargets[callerID]'hCal = relocCallDispPC (basePC + 30) p₀)
    (H_hub : HubCtx hrChain w maxTime abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) retTargets abortPC p)
    (hCalFit : Fits w callerID) (hSites : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hTBank : T₀ ≤ bankSz w) (hwT : w * T₀ < 2 ^ w)
    (hPHdr : ProgAt p basePC [ .branch (.eq (fR iFuel) regZero) zeroPC, .bin .sub (fR iFuel) (fR iFuel) regOne ])
    (hPLoad : ProgAt p (basePC + 2) (loadGQAtStageBankCode w j (basePC + 2)))
    (hPUnit : ProgAt p (basePC + 30) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (basePC + 30) qCallPC exitPC abortPC p₀))
    (hPCall : ProgAt p qCallPC (coinQCallCode callerID (CE.rawPrimHubPC 14)))
    (Rel_final : Option (List Bool × CCfg r_A) → β → Prop)
    {fuel' cap0_u cap1_u postRes : ℕ} {qBits : List Bool} {snap : RAMSnapshot r₀}
    (c_hdr : CCfg r_A)
    (hFuelFit : Fits w fuel') (hFitsSn : RAMDataFits w snap.data)
    (hPH : RAMPhaseHaltsStepAt Prim w p₀ T₀ Q₀ (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w) post₀ snap qBits)
    (hPC : RAMPhaseCanonQueriesWhere Prim w (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length) p₀ T₀ bPrim snap qBits)
    (hPQ : CoinPhaseQBound Prim w bPrim p₀ T₀ Q_p snap qBits)
    (hG : GlobalStateInv w c_hdr) (hpc : c_hdr.pc = basePC)
    (hFuel : c_hdr.data.regs (fR iFuel) = fuel' + 1) (hC0 : c_hdr.data.regs (capReg 0) = cap0_u)
    (hC1 : c_hdr.data.regs (capReg 1) = cap1_u)
    (hOP : c_hdr.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOL : c_hdr.data.regs regOutLen = qBits.length)
    (hUnp : unpackWords w c_hdr.data.mem (upGQSlot w slotWords j.val) qBits.length = qBits)
    (hFitQL : Fits w qBits.length) (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hRg : ∀ idx : Fin r₀, c_hdr.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hBm : ∀ u < bankSz w, c_hdr.data.mem (stageBank w j + u) = snap.data.mem u)
    (hTime : c_hdr.time + (21 * qBits.length + 12) + coinPhaseCost w (retTargets.length - 1) T₀ Q_p + postRes ≤ maxTime)
    (K_exit : List Bool × RAMSnapshot r₀ → OCompAns S₀ bS₀ β)
    (hExit : ∀ (out₀ : List Bool) (snap' : RAMSnapshot r₀) (cap0' : ℕ) (c_ex : CCfg r_A),
      RAMDataFits w snap'.data → post₀ out₀ snap' → GlobalStateInv w c_ex →
      (∀ rg, IsSavedBelow j.val rg → c_ex.data.regs rg = c_hdr.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c_ex.data.mem addr = c_hdr.data.mem addr) →
      c_ex.data.regs (sFuel1 j) = (c_hdr.data.set (fR iFuel) fuel').regs (sFuel1 j) →
      c_ex.data.regs (sFuel2 j) = (c_hdr.data.set (fR iFuel) fuel').regs (sFuel2 j) →
      c_ex.data.regs (sMode j) = (c_hdr.data.set (fR iFuel) fuel').regs (sMode j) →
      c_ex.data.regs (capReg 0) = cap0' → c_ex.data.regs (capReg 1) = cap1_u → c_hdr.queries ≤ c_ex.queries →
      c_ex.pc = exitPC → (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
      stageBank w j ≤ c_ex.data.regs regAPtr → c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
      (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = snap'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) → c_ex.time + postRes ≤ maxTime →
      CoupQB clsPredOne Rel_final cap0' 0
        (SimExec S₀ bS₀ w p maxTime c_ex) (K_exit (out₀, snap'))) :
    CoupQB clsPredOne Rel_final cap0_u 0
      (SimExec S₀ bS₀ w p maxTime c_hdr)
      (SimAns S₀ bS₀ (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap qBits)) >>= K_exit) := by
  have hj8 := j.isLt
  let c₁ := RAMCfg.mk (basePC + 1) c_hdr.data (c_hdr.time + 1) c_hdr.queries c_hdr.touched
  let c₂ := RAMCfg.mk (basePC + 2) (c_hdr.data.set (fR iFuel) fuel') (c_hdr.time + 2) c_hdr.queries c_hdr.touched
  have hs1 : ramExec (spec := S₀) w p maxTime c_hdr = ramExec (spec := S₀) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_branch_eq_false (spec := S₀) c_hdr (by rw [hpc]; exact hPHdr 0 (by simp))
      (by rw [hFuel, hG.hZero]; omega) (by omega)
  have hs2 : ramExec (spec := S₀) w p maxTime c₁ = ramExec (spec := S₀) w p maxTime c₂ :=
    exec_bin c₁ (hPHdr 1 (by simp)) (by dsimp only [c₁]; simp [RAMBinOp.eval, hFuel, hG.hOne])
      hFuelFit (by dsimp [c₁]; omega)
  obtain ⟨c_hl, hsL, hGHl, hpcHl, hMemBankHl, hMemOutHl, hqHl, htHl, hFrHl⟩ :=
    loadGQAtStageBankCode_exec (spec := S₀) (maxTime := maxTime) j qBits G_geom hPLoad c₂ rfl
      (globalStateInv_of_single_fR hG rfl rfl (Finset.Subset.refl _))
      ((set_regs_ne c_hdr.data (sysReg_ne_fR 14 (by decide) _)).trans hOP)
      ((set_regs_ne c_hdr.data (sysReg_ne_fR 15 (by decide) _)).trans hOL)
      hUnp hFitQL hSlotQ (by dsimp [c₂]; omega)
  have hC1Hl : c_hl.data.regs (capReg 1) = cap1_u :=
    (hFrHl (capReg 1) (by linker_not_mem)).trans ((set_regs_ne c_hdr.data (capReg_ne_fR 1 _)).trans hC1)
  let localInv := CoinStageLocalInv w slotWords j c_hdr ((c_hdr.data.set (fR iFuel) fuel').regs (sFuel1 j))
    ((c_hdr.data.set (fR iFuel) fuel').regs (sFuel2 j)) ((c_hdr.data.set (fR iFuel) fuel').regs (sMode j))
  rw [hs1, hs2, hsL]
  exact coinPhase_exec CE hLawPrim j hr₀ p₀ Q_p G_geom hMode hCal hRetEq H_hub hCalFit hSites hTBank hwT
    hPUnit hPCall Rel_final localInv coinStageLocalInv_pres postRes K_exit
    (fun out₀ snap' cap0' c_ex hF' hP' hG' ⟨hR', hM', hF1', hF2', hMd'⟩ hC0' hC1' hQ' hpc' hAL' hLo' hHi' hU' hRg' hBm' hT' =>
      hExit out₀ snap' cap0' c_ex hF' hP' hG' hR' hM' hF1' hF2' hMd' hC0' (hC1'.trans hC1Hl)
        (by dsimp [c₂] at hqHl; omega) hpc' hAL' hLo' hHi' hU' hRg' hBm' hT')
    hFitsSn hPH hPC hPQ hGHl
    ⟨fun rg hB => (hFrHl rg (by linker_savedB_not_mem (by omega), hB)).trans
        (set_regs_ne c_hdr.data (isSavedBelow_ne_high_fR hB iFuel hiLo hiHi)),
     fun addr hM => hMemOutHl addr (isSavedMemBelow_not_stageBank j le_rfl hM),
     hFrHl _ (by linker_not_mem), hFrHl _ (by linker_not_mem), hFrHl _ (by linker_not_mem)⟩
    ((hFrHl (capReg 0) (by linker_not_mem)).trans ((set_regs_ne c_hdr.data (capReg_ne_fR 0 _)).trans hC0))
    (by omega)
    (fun idx => (hFrHl _ (by linker_not_mem)).trans
      ((set_regs_ne c_hdr.data fun h => by have := congrArg Fin.val (fR_injective h); dsimp [embStage] at this; omega).trans (hRg idx)))
    (fun u hu => (hMemBankHl u hu).trans (writeWords_zero_congr (hBm u hu)))
    (by dsimp [c₂] at htHl; omega)

end CoinDistHelpers

/-- Validated specification for closing an outer 1-stage `Prim`-only distinguisher `R` around a
`Ctx`-indexed `AdvSub` family `sub` at stage `j : Fin 8` (`aIn = Unit`, covering `hop2PrgRedK`,
`epoch0Red`, and `uniformStartRed` across both L2 and L3/Main). -/
structure Coin1Spec {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec G_in.Domain] [BitPair G_in]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type}
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    (Inv : Ctx → ℕ → RAMSnapshot R.r → Prop) : Prop where
  hLawPrim : LawfulBitCodec Prim.Domain
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hAOutDef : ws.cAOut.defaultVal = false
  hOutDec : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G_in.Domain, ws.game.encQ gq = BitCodec.encode gq
  hSlotIn : wordsFor w n_in ≤ slotWords
  hFitIn : Fits w n_in
  hInFits : StageInFits w slotWords j.val inMode
  hInSmall : StageInSmall w slotWords inMode
  hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : CCfg r_A),
    InitBelow w (initP0 o) j.val c →
    unpackWords w c.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
    stageInBits w slotWords c.data.mem inMode = ws.cIn.encode (toIn o rc)
  hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
    initP0 o m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0 o m₂ r₂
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
  hInit : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256),
    CoinCert(Prim, w, bPrim, R.initP, R.tInit, Q_init,
      (fun _ snap₀ => Inv o qFuel snap₀), (RAMSnapshot.empty R.r), (ws.cIn.encode (toIn o rc)))
  hStep : ∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R.r),
    Inv o (fuel + 1) snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      let T_g := stepFuel w R.tStep R.tStepK ws.game gq
      CoinCert(Prim, w, bPrim, R.handleP, T_g, Q_step,
        (fun outBits snap' =>
          outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧
          Inv o fuel snap'),
        snap, (ws.game.encQ gq))
  hFin : ∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R.r),
    Inv o fuel snap →
    ∀ b : Bool,
      CoinCert(Prim, w, bPrim, R.finishP, R.tFin, Q_fin, (fun _ _ => True), snap, [b])

private theorem support_simulateQ_subset_univ {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {α : Type}
    (impl : QueryImpl spec₁ (OracleComp spec₂))
    (Y : OracleComp spec₁ α) :
    support (simulateQ impl Y) ⊆ support Y := by
  induction Y using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      intro x hx
      rw [simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨a, _, hx'⟩ := hx
      rw [mem_support_bind_iff]
      exact ⟨a, by simp, ih a hx'⟩

private theorem foldSub_l2Coin_ind {ι₀ ιG : Type}
    {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG}
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec G_in.Domain] [BitPair G_in]
    {bS₀ : S₀.Domain → ℕ} {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {St St₀ : Type} (mkSt : St₀ → St)
    (stepG : (gq : G_in.Domain) → St →
      (({ a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } → St →
          OCompAns S₀ bS₀ Bool) →
        OCompAns S₀ bS₀ Bool))
    (kh : Bool → St → OCompAns S₀ bS₀ Bool)
    (R : OComp (S₀ + G_in) Bool → St₀ → OComp S₀ Bool)
    (Inv : St₀ → Prop)
    (hPure : ∀ b st, Inv st → kh b (mkSt st) = SimAns S₀ bS₀ (R (pure b) st))
    (hInl : ∀ u (mx : unifSpec.Range u → OComp (S₀ + G_in) Bool) st, Inv st →
      R (LOQ (S₀ + G_in) (.inl u) >>= mx) st =
        LOQ S₀ (.inl u) >>= fun v => R (mx v) st)
    (hPrim : ∀ spq (mx : S₀.Range spq → OComp (S₀ + G_in) Bool) st, Inv st →
      R (LOQ (S₀ + G_in) (.inr (.inl spq)) >>= mx) st =
        LOQ S₀ (.inr spq) >>= fun v => R (mx v) st)
    (hGame : ∀ (gq : G_in.Domain) (mx : G_in.Range gq → OComp (S₀ + G_in) Bool) (st : St₀),
      Inv st → qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      (∀ ans (_hSh : ShortAnsAt G_in ansG_in gq ans), AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn (mx ans)) →
      (∀ ans (_hSh : ShortAnsAt G_in ansG_in gq ans) st', Inv st' →
        foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
          (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in) (mx ans)) (mkSt st') =
        SimAns S₀ bS₀ (R (mx ans) st')) →
      stepG gq (mkSt st) (fun ans st' =>
        foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
          (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in) (mx ans.1)) st') =
      SimAns S₀ bS₀
        (R (LOQ (S₀ + G_in) (.inr (.inr gq)) >>= mx) st))
    (oa : OComp (S₀ + G_in) Bool)
    (hShortOA : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa)
    (st : St₀) (hInv : Inv st) :
    foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
      (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in) oa) (mkSt st) =
    SimAns S₀ bS₀ (R oa st) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure b =>
      simp only [simulateQ_pure, foldSub_pure]; exact hPure b st hInv
  | query_bind q mx ih =>
      rcases q with u | (spq | gq)
      · change (LOQA S₀ bS₀ (.inl u) >>= fun v =>
            foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
              (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in) (mx v)) (mkSt st)) =
          SimAns S₀ bS₀ (R (LOQ (S₀ + G_in) (.inl u) >>= mx) st)
        rw [hInl u mx st hInv, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        exact bind_congr fun v => ih v (hShortOA v) st hInv
      · change foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
            (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)
              (LOQ (S₀ + G_in) (.inr (.inl spq)) >>= mx)) (mkSt st) =
          SimAns S₀ bS₀ (R (LOQ (S₀ + G_in) (.inr (.inl spq)) >>= mx) st)
        rw [hPrim spq mx st hInv, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictAnsAt]
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        change ((primEnv_l2Coin S₀ bS₀).simPrim spq >>= _) = _; dsimp only [primEnv_l2Coin]
        exact bind_congr fun ans => ih ans.1 (hShortOA ans.1 ans.2) st hInv
      · obtain ⟨hGQPred, hGQLen, hNextShort⟩ := hShortOA
        change foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
            (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)
              (LOQ (S₀ + G_in) (.inr (.inr gq)) >>= mx)) (mkSt st) = _
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        exact hGame gq mx st hInv hGQPred hGQLen hNextShort (fun ans hSh st' hI' => ih ans (hNextShort ans hSh) st' hI')

/-- Generic CPS folding identity for `ambCoinHandleLoop` over `primEnv_l2Coin S₀ bS₀`
(instantiated by both `foldSub_coin1_eq` and Stage-2 of `foldSub_coin2_eq`). -/
private theorem foldSub_coinHandleLoop_eq {ιP ι₀ ιG : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec G_in.Domain] [BitPair G_in]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in w r Q_step S_sp : ℕ} {qPredIn : G_in.Domain → Prop}
    (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : GameWireCodec G_in) (cAOut : WireCodec Bool)
    (finCont : Bool × RAMSnapshot r → OComp S₀ Bool)
    {St : Type} (mkSt : ℕ → RAMSnapshot r → St)
    (stepG : (gq : G_in.Domain) → St →
      (({ a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } → St →
          OCompAns S₀ bS₀ Bool) →
        OCompAns S₀ bS₀ Bool))
    (kh : Bool → St → OCompAns S₀ bS₀ Bool)
    (Inv : ℕ → RAMSnapshot r → Prop)
    (hKh : ∀ b f sn, kh b (mkSt f sn) = SimAns S₀ bS₀ (finCont (b, sn)))
    (hZero : ∀ gq sn K, stepG gq (mkSt 0 sn) K =
      SimAns S₀ bS₀ (finCont (cAOut.defaultVal, sn)))
    (hSucc : ∀ gq f' sn K, stepG gq (mkSt (f' + 1) sn) K =
      SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none handleP (tStep gq) sn (game.encQ gq))) >>=
        fun (outBits, snap') =>
          if hSh : ShortAnsAt G_in ansG_in gq (game.decR gq outBits) then
            K ⟨game.decR gq outBits, hSh⟩ (mkSt f' snap')
          else pure false)
    (hStep : ∀ f' sn, Inv (f' + 1) sn → ∀ gq, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      RAMPhaseHaltsStepAt Prim w handleP (tStep gq) Q_step S_sp bPrim (fun s => ∀ a ∈ s, a < S_sp)
        (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧ Inv f' snap') sn (game.encQ gq))
    (oa : OComp (S₀ + G_in) Bool)
    (hShortOA : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa)
    (fuel : ℕ) (snap : RAMSnapshot r) (hInv : Inv fuel snap) :
    foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
      (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in) oa)
      (mkSt fuel snap) =
    SimAns S₀ bS₀
      (ambCoinHandleLoop CE.liftCoin w RAMMacros.none handleP tStep game cAOut oa fuel snap >>= finCont) :=
  foldSub_l2Coin_ind (fun (p : ℕ × RAMSnapshot r) => mkSt p.1 p.2) stepG kh
    (fun X p => ambCoinHandleLoop CE.liftCoin w RAMMacros.none handleP tStep game cAOut X p.1 p.2 >>= finCont)
    (fun p => Inv p.1 p.2)
    (fun b p _ => by dsimp only [ambCoinHandleLoop]; simp only [OracleComp.construct_pure, pure_bind, hKh])
    (fun _ _ _ _ => bind_assoc _ _ _) (fun _ _ _ _ => bind_assoc _ _ _)
    (fun gq mx st hI hGQPred hGQLen _ ih => by
      rcases st with ⟨_ | fuel', snap'⟩
      · dsimp only [ambCoinHandleLoop]; simp only [OracleComp.construct_query_bind, pure_bind, hZero]
      · rw [hSucc]
        change _ = SimAns S₀ bS₀
          ((CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none handleP (tStep gq) snap' (game.encQ gq)) >>= _) >>= finCont)
        rw [bind_assoc, simulateQ_bind]
        refine bind_congr_of_mem_support _ fun ⟨outBits, snap₁⟩ hSupp => ?_
        obtain ⟨hOutLen, hPairEnc, hInvNext⟩ := support_restrictAnsAt_evalRAMPhase_of_halts
          (hStep fuel' snap' hI gq hGQLen hGQPred) (outBits, snap₁)
          (by rw [CE.restrict_liftCoin_eq] at hSupp; exact support_simulateQ_subset_univ _ _ hSupp)
        have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
        simp only [hSh, ↓reduceDIte]; exact ih (game.decR gq outBits) hSh (fuel', snap₁) hInvNext)
    oa hShortOA (fuel, snap) hInv

/-- Assembled single-hub `CapMode.one` program for `closeCoin1` (`dPC = 8, afterDPC = 14`). -/
@[expose] def closeCoin1ProgBody {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel q_prim : ℕ)
    (cBase prolPC entryPC initUnitPC subBasePC handleEntryPC handleUnitPC childHaltPC
     fuelZeroPC loadFinPC finUnitPC initCallPC handleCallPC finCallPC topHDonePC abortPC : ℕ)
    (retTargets : List ℕ) : CProg r_A :=
  constBootHeader w q_prim 0 0 0 ++
  bootPreBody w prolPC ++
  queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
  primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
  prol.mkCode prolPC entryPC 14 abortPC ++
  ([ .const (sFuel1 j) qFuel ] ++
    stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
  skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
  ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC,
     .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
    loadGQAtStageBankCode w j (handleEntryPC + 2)) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP ++
  (extractBoolBitCode (sBit j) childHaltPC ++
    [ .jump loadFinPC,
      .const (sBit j) 0 ]) ++
  loadBoolForStageCode w j ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    finUnitPC finCallPC topHDonePC abortPC R.finishP ++
  (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
  canonBoolHaltCode w slotWords topHDonePC ++
  abortHaltCode w slotWords

private theorem coin1_reassoc_right {α : Type}
    (a0 a1 a2 a3 a4 b5 c5 a6 a7 b8 c8 a9 b10 c10 a11 a12 c0 c1 c2 a13 a14 : List α) :
    a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ (b5 ++ c5) ++ a6 ++ a7 ++ (b8 ++ c8) ++ a9 ++
      (b10 ++ c10) ++ a11 ++ a12 ++ (c0 ++ c1 ++ c2) ++ a13 ++ a14 =
    a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (b5 ++ (c5 ++ (a6 ++ (a7 ++ (b8 ++ (c8 ++ (a9 ++
      (b10 ++ (c10 ++ (a11 ++ (a12 ++ (c0 ++ (c1 ++ (c2 ++ (a13 ++ a14))))))))))))))))))) := by
  simp only [List.append_assoc]

private theorem coinQCallCode_sum_le {r_A callerID rawPC : ℕ}
    (hID : callerID < immCapC) (hHub : rawPC < immCapC) :
    ((coinQCallCode (r_A := r_A) callerID rawPC).map ramInstrBits).sum ≤ 500 * 2 := by
  simpa [coinQCallCode_length] using ramInstrBits_sum_le_of_progSmallC (coinQCallCode_progSmallC (r_A := r_A) hID hHub)

private theorem relocCallUnit_stage_bits_le {r₀ r_A w slotWords : ℕ}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (G_geom : BankGeom w slotWords)
    {unitPC callPC exitPC abortPC : ℕ} (p₀ : RAMProgram r₀)
    (hEnd : unitPC + stageUnitLen r_A j hr₀ p₀ < immCapC)
    (hCall : callPC < immCapC) (hExit : exitPC < immCapC) (hAb : abortPC < immCapC) :
    ((relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      unitPC callPC exitPC abortPC p₀).map ramInstrBits).sum ≤
      ramProgramBits p₀ + 10000 * p₀.length + 1000 := by
  have hj8 := j.isLt
  have hB1C : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  exact relocCallUnit_instrSum_le_len_immCapC (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
    unitPC callPC exitPC abortPC p₀ (G_geom.bank_lt_immCap (by omega))
    (lt_of_le_of_lt (by unfold hubBuf1Addr; omega) hB1C)
    (by rwa [relocCallUnit_stage_length]) hCall hExit hAb

@[expose] def closeCoin1Prog {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel q_prim : ℕ) : CProg r_A :=
  let cBase := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (cBase + 3)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  let uInit := stageUnitLen r_A j hr₀ R.initP
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let handleUnitPC := handleEntryPC + 30
  let uHandle := stageUnitLen r_A j hr₀ R.handleP
  let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6
  let loadFinPC := childHaltPC + 7
  let finUnitPC := loadFinPC + 4
  let uFin := stageUnitLen r_A j hr₀ R.finishP
  let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2
  let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2
  let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC handleUnitPC R.handleP,
      relocCallDispPC finUnitPC R.finishP ]
  closeCoin1ProgBody CE j prol skel R hr₀ inMode qFuel q_prim
    cBase prolPC entryPC initUnitPC subBasePC handleEntryPC handleUnitPC childHaltPC
    fuelZeroPC loadFinPC finUnitPC initCallPC handleCallPC finCallPC topHDonePC abortPC retTargets

private theorem relocCallUnit_stage_progAllowed {r₀ r_A w : ℕ} {tgtOK : ℕ → Prop}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) {unitPC callPC exitPC abortPC : ℕ} (p₀ : RAMProgram r₀)
    (hTgt : ∀ t, 14 ≤ t → tgtOK t)
    (hU : 14 ≤ unitPC) (hC : 14 ≤ callPC) (hE : 14 ≤ exitPC) (hA : 14 ≤ abortPC) :
    ProgAllowed CAllow r_A tgtOK
      (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) unitPC callPC exitPC abortPC p₀) :=
  relocCallUnit_progAllowed _ _ _ unitPC callPC exitPC abortPC p₀
    (hTgt _ hC) (hTgt _ hE) (hTgt _ hA) (fun t ht => hTgt t (le_trans hU ht))

private structure Coin1Layout where
  cBase : ℕ
  prolLen : ℕ
  skelLen : ℕ
  stgInLen : ℕ
  uInit : ℕ
  uHandle : ℕ
  uFin : ℕ

private def Coin1Layout.prolPC (L : Coin1Layout) := 14 + (448 + 2 * (L.cBase + 3))
private def Coin1Layout.entryPC (L : Coin1Layout) := L.prolPC + L.prolLen
private def Coin1Layout.initUnitPC (L : Coin1Layout) := L.entryPC + 1 + L.stgInLen
private def Coin1Layout.subBasePC (L : Coin1Layout) := L.initUnitPC + L.uInit
private def Coin1Layout.handleEntryPC (L : Coin1Layout) := L.subBasePC + L.skelLen
private def Coin1Layout.handleUnitPC (L : Coin1Layout) := L.handleEntryPC + 30
private def Coin1Layout.childHaltPC (L : Coin1Layout) := L.handleUnitPC + L.uHandle
private def Coin1Layout.fuelZeroPC (L : Coin1Layout) := L.childHaltPC + 6
private def Coin1Layout.loadFinPC (L : Coin1Layout) := L.childHaltPC + 7
private def Coin1Layout.finUnitPC (L : Coin1Layout) := L.loadFinPC + 4
private def Coin1Layout.initCallPC (L : Coin1Layout) := L.finUnitPC + L.uFin
private def Coin1Layout.handleCallPC (L : Coin1Layout) := L.initCallPC + 2
private def Coin1Layout.finCallPC (L : Coin1Layout) := L.handleCallPC + 2
private def Coin1Layout.topHDonePC (L : Coin1Layout) := L.finCallPC + 2
private def Coin1Layout.abortPC (L : Coin1Layout) := L.topHDonePC + 8

private theorem Coin1Layout.pcEqs (L : Coin1Layout) :
    L.prolPC = 14 + (448 + 2 * (L.cBase + 3)) ∧ L.entryPC = L.prolPC + L.prolLen ∧
    L.initUnitPC = L.entryPC + 1 + L.stgInLen ∧ L.subBasePC = L.initUnitPC + L.uInit ∧
    L.handleEntryPC = L.subBasePC + L.skelLen ∧ L.handleUnitPC = L.handleEntryPC + 30 ∧
    L.childHaltPC = L.handleUnitPC + L.uHandle ∧ L.fuelZeroPC = L.childHaltPC + 6 ∧
    L.loadFinPC = L.childHaltPC + 7 ∧ L.finUnitPC = L.loadFinPC + 4 ∧
    L.initCallPC = L.finUnitPC + L.uFin ∧ L.handleCallPC = L.initCallPC + 2 ∧
    L.finCallPC = L.handleCallPC + 2 ∧ L.topHDonePC = L.finCallPC + 2 ∧
    L.abortPC = L.topHDonePC + 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private structure Coin1Ge14 (L : Coin1Layout) : Prop where
  prol : 14 ≤ L.prolPC
  entry : 14 ≤ L.entryPC
  entry1 : 14 ≤ L.entryPC + 1
  initUnit : 14 ≤ L.initUnitPC
  subBase : 14 ≤ L.subBasePC
  handleEntry : 14 ≤ L.handleEntryPC
  handleEntry2 : 14 ≤ L.handleEntryPC + 2
  handleUnit : 14 ≤ L.handleUnitPC
  childHalt : 14 ≤ L.childHaltPC
  fuelZero : 14 ≤ L.fuelZeroPC
  loadFin : 14 ≤ L.loadFinPC
  finUnit : 14 ≤ L.finUnitPC
  initCall : 14 ≤ L.initCallPC
  handleCall : 14 ≤ L.handleCallPC
  finCall : 14 ≤ L.finCallPC
  topHDone : 14 ≤ L.topHDonePC
  abort : 14 ≤ L.abortPC
  abortGe22 : 22 ≤ L.abortPC
  abortSub8 : L.abortPC - 8 = L.topHDonePC

private theorem Coin1Layout.ge14 (L : Coin1Layout) : Coin1Ge14 L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := L.pcEqs
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

private structure Coin1Lt (L : Coin1Layout) : Prop where
  prol : L.prolPC < immCapC
  prolEnd : L.prolPC + L.prolLen < immCapC
  prolEnd10 : L.prolPC + L.prolLen + 10 < immCapC
  entry : L.entryPC < immCapC
  stgInEnd : L.entryPC + 1 + L.stgInLen + 10 < immCapC
  initUnitEnd : L.initUnitPC + L.uInit < immCapC
  subEnd : L.subBasePC + L.skelLen < immCapC
  subEnd10 : L.subBasePC + L.skelLen + 10 < immCapC
  handleEntry : L.handleEntryPC < immCapC
  handleEntry32 : L.handleEntryPC + 2 + 30 < immCapC
  handleUnitEnd : L.handleUnitPC + L.uHandle < immCapC
  childHalt : L.childHaltPC < immCapC
  childHalt6 : L.childHaltPC + 6 < immCapC
  fuelZero : L.fuelZeroPC < immCapC
  loadFin : L.loadFinPC < immCapC
  finUnitEnd : L.finUnitPC + L.uFin < immCapC
  initCall : L.initCallPC < immCapC
  handleCall : L.handleCallPC < immCapC
  finCall : L.finCallPC < immCapC
  topHDone : L.topHDonePC < immCapC
  topHDone8 : L.topHDonePC + 8 < immCapC
  abort : L.abortPC < immCapC
  abort3 : L.abortPC + 3 < immCapC

private theorem Coin1Layout.ltCap (L : Coin1Layout) (hAll : L.abortPC + 15 < immCapC) : Coin1Lt L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := L.pcEqs
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

section Coin1LayoutHelpers

variable {ιP ι₀ ιG ιT : Type}
  {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
  [BitCodec Prim.Domain] [BitPair Prim]
  [BitCodec S₀.Domain] [BitPair S₀]
  [BitCodec G_in.Domain] [BitPair G_in]
  {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
  {Ctx In : Type} {r_A w slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}

private theorem closeCoin1Prog_queryBound (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (inMode : StageInMode) (qFuel q_prim T_linked : ℕ) :
    ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP (evalOracleRAM (spec := S₀) w RAMMacros.none
        (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim) false T_linked rc)
        (fun q => q.isRight = true) q_prim := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨L, hL⟩ : ∃ L : Coin1Layout, L = ⟨skel.numCallers + prol.numCallers, prol.codeLen, skel.codeLen,
      stageInCodeLen w inMode, stageUnitLen r_A j hr₀ R.initP, stageUnitLen r_A j hr₀ R.handleP,
      stageUnitLen r_A j hr₀ R.finishP⟩ := ⟨_, rfl⟩
  have g := L.ge14
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w L.prolPC).length]
  have hTgt : ∀ t, 14 ≤ t → tgtOK t := fun _ ht => validCapTarget_ge .one ht
  have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have rBit : (!isProtectedCapReg (sBit (r_A := r_A) j)) = true := by rw [pBit]; rfl
  let midBody :=
    ([ .const (sFuel1 j) qFuel ] ++ stageInCode w slotWords j.val (stageBank w j) (L.entryPC + 1) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) L.initUnitPC L.initCallPC (L.subBasePC + skel.entryOff) L.abortPC R.initP ++
    skel.mkCode L.subBasePC L.handleEntryPC L.childHaltPC (CE.AE.PE.midPrimHubPC 14) L.abortPC ++
    ([ .branch (.eq (sFuel1 j) regZero) L.fuelZeroPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++ loadGQAtStageBankCode w j (L.handleEntryPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) L.handleUnitPC L.handleCallPC (L.subBasePC + skel.qRetOff) L.abortPC R.handleP ++
    (extractBoolBitCode (sBit j) L.childHaltPC ++ [ .jump L.loadFinPC, .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) L.finUnitPC L.finCallPC L.topHDonePC L.abortPC R.finishP ++
    (coinQCallCode (L.cBase + 0) (CE.rawPrimHubPC 14) ++ coinQCallCode (L.cBase + 1) (CE.rawPrimHubPC 14) ++ coinQCallCode (L.cBase + 2) (CE.rawPrimHubPC 14))
  have hMidAllow : ProgAllowed CAllow r_A tgtOK midBody := by
    dsimp only [midBody]; repeat' (with_reducible apply progAllowed_append)
    · simp [ProgAllowed, InstrAllowed, pF1]
    · exact stageInCode_progAllowed w slotWords j.val (stageBank w j) (L.entryPC + 1) inMode (fun t ht _ => hTgt t (le_trans g.entry1 ht))
    · exact relocCallUnit_stage_progAllowed j hr₀ R.initP hTgt g.initUnit g.initCall (le_trans g.subBase (Nat.le_add_right _ _)) g.abort
    · exact skel.hProgAllowed L.subBasePC L.handleEntryPC L.childHaltPC (CE.AE.PE.midPrimHubPC 14) L.abortPC
        (hTgt _ g.handleEntry) (hTgt _ g.childHalt) (hTgt _ (CE.AE.PE.hMidHubOff 14).1) (hTgt _ g.abort)
        (fun t ht => hTgt t (le_trans g.subBase ht)) (fun t ht => hTgt t (le_trans (by decide) ht))
    · simp [ProgAllowed, InstrAllowed, pF1, hTgt L.fuelZeroPC g.fuelZero]
    · exact loadGQAtStageBankCode_progAllowed w j (L.handleEntryPC + 2) (fun t ht _ => hTgt t (le_trans g.handleEntry2 ht))
    · exact relocCallUnit_stage_progAllowed j hr₀ R.handleP hTgt g.handleUnit g.handleCall (le_trans g.subBase (Nat.le_add_right _ _)) g.abort
    · exact extractBoolBitCode_progAllowed (sBit j) L.childHaltPC rBit (hTgt _ (le_trans g.childHalt (Nat.le_add_right _ _)))
    · simp [ProgAllowed, InstrAllowed, pBit, hTgt L.loadFinPC g.loadFin]
    · exact loadBoolForStageCode_progAllowed w j
    · exact relocCallUnit_stage_progAllowed j hr₀ R.finishP hTgt g.finUnit g.finCall g.topHDone g.abort
    all_goals exact coinQCallCode_progAllowed _ _ (hTgt _ (CE.hRawHubOff 14).1)
  have hQb := closeCoin_singleHub_qb (T_linked := T_linked) (q_prim := q_prim) (prolPC := L.prolPC)
    (entryPC := L.entryPC) (subBasePC := L.subBasePC) (abortPC := L.abortPC) j hw1 prol skel
    [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.handleUnitPC R.handleP, relocCallDispPC L.finUnitPC R.finishP ]
    midBody g.prol g.entry g.subBase g.abort
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl
      · exact le_trans g.initUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.initUnitPC R.initP).1
      · exact le_trans g.handleUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.handleUnitPC R.handleP).1
      · exact le_trans g.finUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.finUnitPC R.finishP).1)
    hMidAllow (le_trans (by decide) g.abortGe22)
  have hpEq : closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w L.prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen L.abortPC 8 ++
      (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14
          (skel.mkRetTargets L.subBasePC ++ prol.mkRetTargets L.prolPC ++
            [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.handleUnitPC R.handleP, relocCallDispPC L.finUnitPC R.finishP ]) L.abortPC ++
        prol.mkCode L.prolPC L.entryPC 14 L.abortPC ++ midBody ++
        canonBoolHaltCode w slotWords (L.abortPC - 8) ++ abortHaltCode w slotWords) := by
    rw [g.abortSub8]; subst hL
    dsimp only [closeCoin1Prog, closeCoin1ProgBody, midBody,
      Coin1Layout.prolPC, Coin1Layout.entryPC, Coin1Layout.initUnitPC, Coin1Layout.subBasePC,
      Coin1Layout.handleEntryPC, Coin1Layout.handleUnitPC, Coin1Layout.childHaltPC, Coin1Layout.fuelZeroPC,
      Coin1Layout.loadFinPC, Coin1Layout.finUnitPC, Coin1Layout.initCallPC, Coin1Layout.handleCallPC,
      Coin1Layout.finCallPC, Coin1Layout.topHDonePC, Coin1Layout.abortPC]
    simp only [List.append_assoc]
  intro rc; rw [hpEq]; exact hQb rc

private theorem closeCoin1Prog_instrBits (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec) {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * (skel.numCallers + prol.numCallers)) + 30000
    ramProgramBits (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim) + (BitCodec.encode false).length ≤ D_linked := by
  intro D_linked
  obtain ⟨L, hL⟩ : ∃ L : Coin1Layout, L = ⟨skel.numCallers + prol.numCallers, prol.codeLen, skel.codeLen,
      stageInCodeLen w inMode, stageUnitLen r_A j hr₀ R.initP, stageUnitLen r_A j hr₀ R.handleP,
      stageUnitLen r_A j hr₀ R.finishP⟩ := ⟨_, rfl⟩
  have hLF : L.cBase = skel.numCallers + prol.numCallers ∧ L.prolLen = prol.codeLen ∧
      L.skelLen = skel.codeLen ∧ L.stgInLen = stageInCodeLen w inMode ∧
      L.uInit = stageUnitLen r_A j hr₀ R.initP ∧ L.uHandle = stageUnitLen r_A j hr₀ R.handleP ∧
      L.uFin = stageUnitLen r_A j hr₀ R.finishP := by subst hL; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hcB, hpL, hsL, hsiL, huInit, huHandle, huFin⟩ := hLF
  obtain ⟨hProl, hEntry, hInitUnit, hSubBase, hHandleEntry, hHandleUnit, hChildHalt, hFuelZero,
    hLoadFin, hFinUnit, hInitCall, hHandleCall, hFinCall, hTopHDone, hAbort⟩ := L.pcEqs
  let retTargets := skel.mkRetTargets L.subBasePC ++ prol.mkRetTargets L.prolPC ++
    [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.handleUnitPC R.handleP, relocCallDispPC L.finUnitPC R.finishP ]
  have hAllPC : L.abortPC + 15 < immCapC := by omega
  have b := L.ltCap hAllPC
  have hSubEntry : L.subBasePC + skel.entryOff < immCapC := lt_of_le_of_lt (Nat.add_le_add_left skel.hEntryOff _) (hsL ▸ b.subEnd)
  have hSubQRet : L.subBasePC + skel.qRetOff < immCapC := lt_of_le_of_lt (Nat.add_le_add_left skel.hQRetOff _) (hsL ▸ b.subEnd)
  have h2_64_imm : 2 ^ 64 ≤ immCapC := by unfold immCapC; decide
  have hMidSm : CE.AE.PE.midPrimHubPC 14 < immCapC := lt_of_lt_of_le (lt_of_le_of_lt (CE.AE.PE.hMidHubOff 14).2 (by decide)) h2_64_imm
  have hRawSm : CE.rawPrimHubPC 14 < immCapC := lt_of_lt_of_le (lt_of_le_of_lt (CE.hRawHubOff 14).2 (by decide)) h2_64_imm
  have hRetLen : retTargets.length = L.cBase + 3 := by simp [retTargets, skel.hRetLen, prol.hRetLen, hcB]; omega
  have hCF : L.cBase + 3 < 2 ^ 64 := hcB.symm ▸ hCallersFit
  have hRetAllSm : ∀ t ∈ retTargets, t < immCapC :=
    topRetTargets_lt prol skel (hpL ▸ b.prolEnd) (hsL ▸ b.subEnd) fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.initUnitPC R.initP).2 (huInit ▸ b.initUnitEnd)
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.handleUnitPC R.handleP).2 (huHandle ▸ b.handleUnitEnd)
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.finUnitPC R.finishP).2 (huFin ▸ b.finUnitEnd)
  obtain ⟨p, hpDef⟩ : ∃ p, p = closeCoin1ProgBody CE j prol skel R hr₀ inMode qFuel q_prim
      L.cBase L.prolPC L.entryPC L.initUnitPC L.subBasePC L.handleEntryPC L.handleUnitPC L.childHaltPC
      L.fuelZeroPC L.loadFinPC L.finUnitPC L.initCallPC L.handleCallPC L.finCallPC L.topHDonePC L.abortPC retTargets := ⟨_, rfl⟩
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have hpLen : p.length = L.abortPC + 3 := by
    rw [hpDef]; unfold closeCoin1ProgBody
    simp only [List.length_append, constBootHeader_length, bootPreBody_length, queryDispatchCode_length, hDispLen,
      primHubTailCode_length, hRetLen, prol.hCodeLen, stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen,
      loadGQAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length, coinQCallCode_length,
      canonBoolHaltCode_length, abortHaltCode_length, List.length_cons, List.length_nil]
    omega
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have rsF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit (r_A := r_A) j) = true := regSmall_fR_chain _
  have sPfx := topPrefix_sum_le (q_prim := q_prim) (q_chal := 0) (prolPC := L.prolPC) (nextPC := L.entryPC)
    (afterDPC := 14) (abortPC := L.abortPC) (retTargets := retTargets) G_geom prol rfl (by decide)
    b.prol b.abort (hRetLen.symm ▸ hCF) hRetAllSm (hpL ▸ b.prolEnd10) b.entry
  have sIn := stageIn_with_consts_sum_le (r_A := r_A) (basePC := L.entryPC + 1) j G_geom inMode
    [ .const (sFuel1 j) qFuel ] (by simp [ProgSmallC, InstrSmallC, rsF1, S.hQFuelSmall]) (hsiL ▸ b.stgInEnd) S.hInSmall
  have sUInit := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.initP (unitPC := L.initUnitPC) (callPC := L.initCallPC) (exitPC := L.subBasePC + skel.entryOff) (abortPC := L.abortPC) (huInit ▸ b.initUnitEnd) b.initCall hSubEntry b.abort
  have sSkel := skel.hInstrBits L.subBasePC L.handleEntryPC L.childHaltPC (CE.AE.PE.midPrimHubPC 14) L.abortPC (hsL ▸ b.subEnd10) b.handleEntry b.childHalt hMidSm b.abort
  have sHE := loadGQ_with_hdr_sum_le (r_A := r_A) (basePC := L.handleEntryPC + 2) j G_geom
    [ .branch (.eq (sFuel1 j) regZero) L.fuelZeroPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ]
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsF1, b.fuelZero]) b.handleEntry32
  have sUHandle := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.handleP (unitPC := L.handleUnitPC) (callPC := L.handleCallPC) (exitPC := L.subBasePC + skel.qRetOff) (abortPC := L.abortPC) (huHandle ▸ b.handleUnitEnd) b.handleCall hSubQRet b.abort
  have sCH := extractBool_with_tail_sum_le (r_A := r_A) (basePC := L.childHaltPC) j
    [ .jump L.loadFinPC, .const (sBit j) 0 ]
    (by simp [ProgSmallC, InstrSmallC, rsBit, b.loadFin, c0]) b.childHalt6
  have sLB := ramInstrBits_sum_le_of_progSmallC (loadBoolForStageCode_progSmallC (r_A := r_A) j G_geom)
  have sUFin := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.finishP (unitPC := L.finUnitPC) (callPC := L.finCallPC) (exitPC := L.topHDonePC) (abortPC := L.abortPC) (huFin ▸ b.finUnitEnd) b.finCall b.topHDone b.abort
  have sCalls := coinQCalls3_sum_le (r_A := r_A) (c0 := L.cBase + 0) (c1 := L.cBase + 1) (c2 := L.cBase + 2)
    (rawPC := CE.rawPrimHubPC 14)
    (lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hCF) h2_64_imm)
    (lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hCF) h2_64_imm)
    (lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hCF) h2_64_imm) hRawSm
  have sEnd := topEnd_sum_le (r_A := r_A) (topHDonePC := L.topHDonePC) G_geom b.topHDone8
  simp only [loadBoolForStageCode_length, List.length_cons, List.length_nil] at sIn sHE sCH sLB
  have hMapSum : (p.map ramInstrBits).sum ≤
      500 * (462 + 2 * (L.cBase + 3)) + prol.instrBitsBound + 500 * (1 + stageInCodeLen w inMode) +
      (ramProgramBits R.initP + 10000 * R.initP.length + 1000) + skel.instrBitsBound +
      500 * 30 + (ramProgramBits R.handleP + 10000 * R.handleP.length + 1000) + 500 * 7 + 500 * 4 +
      (ramProgramBits R.finishP + 10000 * R.finishP.length + 1000) + 500 * 6 + 500 * 11 := by
    rw [hpDef]; unfold closeCoin1ProgBody
    simp only [List.map_append, List.sum_append, hDispLen] at sPfx sIn sHE sCH sCalls sEnd ⊢
    rw [hRetLen] at sPfx; omega
  rw [show closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim = p by rw [hpDef]; subst hL; rfl]
  exact le_trans (ramProgramBits_linkRegs_le (hpLen.symm ▸ b.abort3) hMapSum)
    (by dsimp only [D_linked]; clear * - hcB; omega)

end Coin1LayoutHelpers

/-- **`closeCoin1`:** links any `TopPrologue` + outer 1-stage `Prim`-only distinguisher `R` +
`depth ≤ 7` `AdvSub` family (`coinTopEnv_l2` or `coinTopEnv_l3`) into a single-hub `CapMode.one`
`OracleWordRAM` distinguisher `g : (BitVec 256 × BitVec 256) → OComp S₀ Bool`
with **unconditional syntactic `IsQueryBoundP`** (`q_prim`), `TargetRAMWithin S₀ w sessionWireMin`,
and `eqOnAnsAt` equivalence! -/
theorem closeCoin1_prog_at15 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec G_in.Domain] [BitPair G_in]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (SimAns S₀ bS₀
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * cBase) + 30000
    let p := closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim
    let g : (BitVec 256 × BitVec 256) → OComp S₀ Bool :=
      fun rc => evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
    ramProgramBits p + (BitCodec.encode false).length ≤ D_linked ∧
    (∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (g rc)
        (prol.comp rc >>= fun o =>
          ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)) := by
  intro cBase cInit cStep cFin T_linked D_linked p₀ g₀
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hj8 := j.isLt; have hBank4 := G_geom.bank_ge_four
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := G_geom.hw_lo; bound_solve
  obtain ⟨L, hL⟩ : ∃ L : Coin1Layout, L = ⟨cBase, prol.codeLen, skel.codeLen, stageInCodeLen w inMode,
      stageUnitLen r_A j hr₀ R.initP, stageUnitLen r_A j hr₀ R.handleP, stageUnitLen r_A j hr₀ R.finishP⟩ := ⟨_, rfl⟩
  have hLF : L.cBase = cBase ∧ L.prolLen = prol.codeLen ∧ L.skelLen = skel.codeLen ∧
      L.stgInLen = stageInCodeLen w inMode ∧ L.uInit = stageUnitLen r_A j hr₀ R.initP ∧
      L.uHandle = stageUnitLen r_A j hr₀ R.handleP ∧ L.uFin = stageUnitLen r_A j hr₀ R.finishP := by
    subst hL; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hcB, hpL, hsL, hsiL, huInit, huHandle, huFin⟩ := hLF
  let retTargets := skel.mkRetTargets L.subBasePC ++ prol.mkRetTargets L.prolPC ++
    [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.handleUnitPC R.handleP, relocCallDispPC L.finUnitPC R.finishP ]
  have hSyn0 := closeCoin1Prog_queryBound CE j G_geom prol skel R hr₀ inMode qFuel q_prim T_linked
  have hDesc0 := closeCoin1Prog_instrBits CE j G_geom prol skel R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hCallersFit hProgLenSmall
  obtain ⟨p, hpDef⟩ : ∃ p, p = closeCoin1ProgBody CE j prol skel R hr₀ inMode qFuel q_prim
      L.cBase L.prolPC L.entryPC L.initUnitPC L.subBasePC L.handleEntryPC L.handleUnitPC L.childHaltPC
      L.fuelZeroPC L.loadFinPC L.finUnitPC L.initCallPC L.handleCallPC L.finCallPC L.topHDonePC L.abortPC retTargets := ⟨_, rfl⟩
  have hpEq0 : p₀ = p := by rw [hpDef]; subst hL; rfl
  let g : (BitVec 256 × BitVec 256) → OComp S₀ Bool :=
    fun rc => evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc
  have hSynOne : ∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim := fun rc => by dsimp only [g]; rw [← hpEq0]; exact hSyn0 rc
  have hDescLe : ramProgramBits p + (BitCodec.encode false).length ≤ D_linked := by rw [← hpEq0]; exact hDesc0
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have hRetLen : retTargets.length = L.cBase + 3 := by simp [retTargets, skel.hRetLen, prol.hRetLen, hcB, cBase]; omega
  have hProgR := progAt_of_eq_zero (hpDef.trans (coin1_reassoc_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  obtain ⟨hPBoot, hR1⟩ := progAt_split_off 6 hProgR (by simp only [constBootHeader_length])
  obtain ⟨hPPre, hR2⟩ := progAt_split_off 8 hR1 (by simp only [bootPreBody_length])
  obtain ⟨hPDisp, hR3⟩ := progAt_split_off 14 hR2 (by simp only [queryDispatchCode_length, hDispLen])
  obtain ⟨hPTail, hR4⟩ := progAt_split_off L.prolPC hR3 (by simp only [primHubTailCode_length, hRetLen]; rfl)
  obtain ⟨hPProl, hR5⟩ := progAt_split_off L.entryPC hR4 (by simp only [prol.hCodeLen, ← hpL]; rfl)
  obtain ⟨hPFuelC, hR6⟩ := progAt_split_off (L.entryPC + 1) hR5 rfl
  obtain ⟨hPStgIn, hR7⟩ := progAt_split_off L.initUnitPC hR6 (by simp only [stageInCode_length, ← hsiL]; rfl)
  obtain ⟨hPUInit, hR8⟩ := progAt_split_off L.subBasePC hR7 (by simp only [relocCallUnit_stage_length, ← huInit]; rfl)
  obtain ⟨hPSkel, hR9⟩ := progAt_split_off L.handleEntryPC hR8 (by simp only [skel.hCodeLen, ← hsL]; rfl)
  obtain ⟨hPHEHdr, hR10⟩ := progAt_split_off (L.handleEntryPC + 2) hR9 rfl
  obtain ⟨hPHELoad, hR11⟩ := progAt_split_off L.handleUnitPC hR10 (by simp only [loadGQAtStageBankCode_length]; rfl)
  obtain ⟨hPUHandle, hR12⟩ := progAt_split_off L.childHaltPC hR11 (by simp only [relocCallUnit_stage_length, ← huHandle]; rfl)
  obtain ⟨hPCHExt, hR13⟩ := progAt_split_off (L.childHaltPC + 5) hR12 (by simp only [extractBoolBitCode_length])
  obtain ⟨hPCHTail, hR14⟩ := progAt_split_off L.loadFinPC hR13 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hPLB, hR15⟩ := progAt_split_off L.finUnitPC hR14 (by simp only [loadBoolForStageCode_length]; rfl)
  obtain ⟨hPUFin, hR16⟩ := progAt_split_off L.initCallPC hR15 (by simp only [relocCallUnit_stage_length, ← huFin]; rfl)
  obtain ⟨hPCall0, hR17⟩ := progAt_split_off L.handleCallPC hR16 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall1, hR18⟩ := progAt_split_off L.finCallPC hR17 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall2, hR19⟩ := progAt_split_off L.topHDonePC hR18 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPHalt, _⟩ := progAt_split_off L.abortPC hR19 (by simp only [canonBoolHaltCode_length]; rfl)
  have hMode : ModeSpec .one S₀ w clsPredOne := modeSpec_one S₀ hw1
  have H_hub := mkTopHubCtx (T_linked := T_linked) G_geom (by decide) hPDisp hPTail
    (by rw [hRetLen, hcB]; dsimp only [cBase]; exact lt_of_lt_of_le hCallersFit hPow64)
  have hL12Len : (skel.mkRetTargets L.subBasePC ++ prol.mkRetTargets L.prolPC).length = L.cBase := by
    simp [skel.hRetLen, prol.hRetLen, hcB, cBase]
  have hCal0Lt : L.cBase + 0 < retTargets.length := by rw [hRetLen]; omega
  have hCal1Lt : L.cBase + 1 < retTargets.length := by rw [hRetLen]; omega
  have hCal2Lt : L.cBase + 2 < retTargets.length := by rw [hRetLen]; omega
  have hRet0 : retTargets[L.cBase + 0]'hCal0Lt = relocCallDispPC L.initUnitPC R.initP := getElem_append_tail hL12Len (by simp)
  have hRet1 : retTargets[L.cBase + 1]'hCal1Lt = relocCallDispPC L.handleUnitPC R.handleP := getElem_append_tail hL12Len (by simp)
  have hRet2 : retTargets[L.cBase + 2]'hCal2Lt = relocCallDispPC L.finUnitPC R.finishP := getElem_append_tail hL12Len (by simp)
  let postRes := 1 + stageInStepBound w inMode + cInit + qFuel * (21 * n_in + cStep + 20) + cFin + 35
  have hMain : ∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀ (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (g rc)
        (prol.comp rc >>= fun o => ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel) := fun rc => by
    refine closeCoin_boot_prol_at15 (postRes := postRes) j G_geom hNE hMode prol skel H_hub
      hProlCaller hCallersFit hPBoot hPPre hPProl hFitQPrim (by dsimp [T_linked, postRes]; omega) rc
      (fun o => ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)
      (hSynOne rc) (hQBPrim rc)
      fun o cap0' c_ent hGEnt hInitB hpcEnt hC0Ent hC1Ent hSlot28 hTimeEnt => ?_
    obtain ⟨hNumEq, hRetEq, _, hEntEq, hQREq, hMkEq⟩ := hSkelMatch o
    let c_ent1 := RAMCfg.mk (L.entryPC + 1) (c_ent.data.set (sFuel1 j) qFuel) (c_ent.time + 1) c_ent.queries c_ent.touched
    have hsF1 : ramExec (spec := S₀) w p T_linked c_ent = ramExec (spec := S₀) w p T_linked c_ent1 := by
      simpa [c_ent1, hpcEnt] using exec_const (spec := S₀) c_ent (by rw [hpcEnt]; exact hPFuelC 0 (by simp)) S.hQFuelFit
        (by dsimp [postRes] at hTimeEnt; omega)
    obtain ⟨hIH, hIC, hIQ⟩ := S.hInit o rc; have hSubTB := hSubTime o
    rw [hsF1]; unfold ambCoinEval1; rw [simulateQ_bind]
    refine coin_stageIn_and_init_exec (postRes := (sub o).timeBudget + qFuel * (21 * n_in + cStep + 20) + cFin + 30) CE S.hLawPrim j hr₀ inMode R.initP Q_init G_geom hMode hCal0Lt hRet0 H_hub
      (lt_of_lt_of_le (by omega : L.cBase + 0 < 2 ^ 64) hPow64) S.hSitesInit S.hTInitBank S.hwTInit S.hInFits
      hPStgIn hPUInit hPCall0 (by rw [← hsiL]; rfl) (S.hInitP0Pres o)
      (ws.cIn.encode (toIn o rc)) c_ent c_ent1 hInitB (globalStateInv_of_single_fR hGEnt rfl rfl (Finset.Subset.refl _))
      rfl rfl
      (fun rg hB => set_regs_ne c_ent.data (isSavedBelow_ne_high_fR hB _ (by dsimp [sFuel1]; omega) (by dsimp [sFuel1]; omega)))
      (S.hInSpec o rc c_ent (initBelow_pred hInitB) hSlot28)
      ((set_regs_ne c_ent.data (by linker_ne)).trans hC0Ent) ((set_regs_ne c_ent.data (by linker_ne)).trans hC1Ent)
      (fun idx => (set_regs_ne c_ent.data (by linker_ne)).trans
        (hInitB.2.2 (embStage j hr₀ idx) (by dsimp [embStage]; omega) (by have := idx.isLt; dsimp [embStage]; omega)))
      hIH hIC hIQ
      (by rw [hRetLen, show L.cBase + 3 - 1 = cBase + 2 by omega]; dsimp [c_ent1, postRes, cInit] at hTimeEnt ⊢; omega)
      (TopRelNoQ w r_A T_linked)
      (fun x => SimAns S₀ bS₀
        (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
          ((sub o).comp (ws.cAIn.decodeOut x.1)) qFuel x.2 >>= fun (b, snap₁) =>
          CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
      fun aBits snap₀ cap0_0 c_sub hFits₀ hInv₀ hGSub hInitBelowSub hF1Sub _ _ hC0Sub hC1Sub hpcSub hRegsSub hMemSub hTimeSub => ?_
    have hQFSub : c_sub.data.regs (sFuel1 j) = qFuel := hF1Sub.trans (set_regs_self c_ent.data (sFuel1 j) qFuel)
    let stepG : (gq : G_in.Domain) → (ℕ × RAMSnapshot R.r) →
        (({ a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } → (ℕ × RAMSnapshot R.r) →
            OCompAns S₀ bS₀ Bool) →
          OCompAns S₀ bS₀ Bool) := fun gq fs K_after =>
      match fs.1 with
      | 0 => SimAns S₀ bS₀
          (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin fs.2 [false]) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
      | fuel' + 1 => SimAns S₀ bS₀
          (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game gq) fs.2 (ws.game.encQ gq))) >>=
          fun (outBits, snap') =>
            if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq outBits) then
              K_after ⟨ws.game.decR gq outBits, hSh⟩ (fuel', snap')
            else pure false
    let kh : Bool → (ℕ × RAMSnapshot R.r) → OCompAns S₀ bS₀ Bool := fun b fs =>
      SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin fs.2 [b]) >>=
          fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    rw [Subsingleton.elim (ws.cAIn.decodeOut aBits) (),
      ← foldSub_coinHandleLoop_eq CE (w := w) (Q_step := Q_step.qPrim) (S_sp := bankSz w)
          R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut _ Prod.mk stepG kh (Inv o)
          (fun b _ _ => by simp only [kh, S.hAOutEnc]) (fun _ _ _ => by simp only [stepG, S.hAOutDef, S.hAOutEnc])
          (fun _ _ _ _ => rfl) (fun f' sn hI gq hL hP => (S.hStep o f' sn hI gq hL hP).1)
          ((sub o).comp ()) ((sub o).hShort ()) qFuel snap₀ hInv₀, ← CE.hSimAmbEq]
    let parentInv : (ℕ × RAMSnapshot R.r) → CCfg r_A → Prop := fun fs c =>
      fs.1 ≤ qFuel ∧ RAMDataFits w fs.2.data ∧ Inv o fs.1 fs.2 ∧ c.data.regs (sFuel1 j) = fs.1 ∧
      (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = fs.2.data.regs idx) ∧
      (∀ u < bankSz w, c.data.mem (stageBank w j + u) = fs.2.data.mem u)
    let parentReserve : (ℕ × RAMSnapshot R.r) → ℕ := fun fs => fs.1 * (21 * n_in + cStep + 20) + cFin + 30
    have H_sub : HubCtx hrChain w T_linked L.abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
        ((sub o).mkRetTargets L.subBasePC ++ (prol.mkRetTargets L.prolPC ++
          [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.handleUnitPC R.handleP, relocCallDispPC L.finUnitPC R.finishP ])) L.abortPC p := by
      rw [hRetEq, ← List.append_assoc]; exact H_hub
    refine (sub o).exec hMode H_sub
      (by rw [hNumEq, List.length_append, prol.hRetLen]; simp only [List.length_cons, List.length_nil]; exact lt_of_lt_of_le hCallersFit hPow64)
      (hMkEq.symm ▸ hPSkel) (TopRelNoQ w r_A T_linked) parentReserve parentInv
      (fun ⟨hFL, hFD, hIv, hQF1, hRg1, hBm1⟩ hAbv hMemAbv =>
        ⟨hFL, hFD, hIv, (hAbv (sFuel1 j) (isSavedAbove_sReg j (by omega) (by omega))).trans hQF1,
         fun idx => (hAbv _ (isSavedAbove_embStage j hr₀ idx)).trans (hRg1 idx),
         fun u hu => (hMemAbv _ (isSavedMemAbove_stageBank j hu)).trans (hBm1 u hu)⟩)
      _ _
      (fun gq ⟨fuel, snap⟩ cap0_u cap1_u bRem _ c_up K_after hGQPred hGQLen hGUp
          ⟨hFL, hFitsSn, hInvSn, hQFUp, hRgUp, hBmUp⟩ hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp _ hResume => ?_)
      (fun b ⟨fuel, snap⟩ cap0_d cap1_d _ c_done hGDone ⟨_, hFitsSn, hInvSn, _, hRgD, hBmD⟩
          hC0D _ hpcD _ hIcoD hDecD hTimeD _ => ?_)
      () (qFuel, snap₀) cap0_0 0 c_sub hGSub hInitBelowSub
      ⟨le_rfl, hFits₀, hInv₀, hQFSub, hRegsSub, hMemSub⟩ hC0Sub hC1Sub
      (by rw [hpcSub, hEntEq]) (by rw [hSubAIn0 o]; rfl) (by dsimp [parentReserve]; omega)
    · dsimp only at hFL hFitsSn hInvSn hQFUp hRgUp hBmUp hTimeUp ⊢
      cases fuel with
      | zero =>
          let c_fz := RAMCfg.mk L.fuelZeroPC c_up.data (c_up.time + 1) c_up.queries c_up.touched
          let c_lf := RAMCfg.mk L.loadFinPC (c_fz.data.set (sBit j) 0) (c_fz.time + 1) c_fz.queries c_fz.touched
          have hsBrZ : ramExec (spec := S₀) w p T_linked c_up = ramExec (spec := S₀) w p T_linked c_fz := by
            simpa [c_fz, hpcUp] using exec_branch_eq_true (spec := S₀) c_up (by rw [hpcUp]; exact hPHEHdr 0 (by simp))
              (by rw [hQFUp, hGUp.hZero]) (by dsimp [parentReserve] at hTimeUp; omega)
          have hsSetZ : ramExec (spec := S₀) w p T_linked c_fz = ramExec (spec := S₀) w p T_linked c_lf :=
            exec_const c_fz (hPCHTail 1 (by simp)) (Nat.two_pow_pos w) (by dsimp [c_fz, parentReserve] at hTimeUp ⊢; omega)
          obtain ⟨hFH, hFC, hFQ⟩ := S.hFin o 0 snap hInvSn false
          rw [hsBrZ, hsSetZ]; intro hB0 _
          exact coinFinAndHalt_exec_at15 CE S.hLawPrim j hr₀ R.finishP Q_fin ws.cOut.decodeOut S.hOutDec G_geom hMode
            hCal2Lt hRet2 H_hub (lt_of_lt_of_le (by omega : L.cBase + 2 < 2 ^ 64) hPow64) S.hSitesFin S.hTFinBank S.hwTFin
            hPLB hPUFin hPCall2 hPHalt false c_lf hFitsSn hFH hFC hFQ (globalStateInv_of_single_fR hGUp rfl rfl (Finset.Subset.refl _))
            rfl ((set_regs_ne c_up.data (by linker_ne)).trans hC0Up) (set_regs_self c_up.data (sBit j) 0)
            (fun idx => (set_regs_ne c_up.data (by linker_ne)).trans (hRgUp idx)) hBmUp
            (by rw [hRetLen, show L.cBase + 3 - 1 = cBase + 2 by omega]; dsimp [c_lf, c_fz, parentReserve, cFin] at hTimeUp ⊢; omega)
            hB0 (isQueryBoundP_false_cls1 _)
      | succ fuel' =>
          have hFMul : (fuel' + 1) * (21 * n_in + cStep + 20) = fuel' * (21 * n_in + cStep + 20) + (21 * n_in + cStep + 20) := by ring
          obtain ⟨hSH, hSC, hSQ⟩ := S.hStep o fuel' snap hInvSn gq hGQLen hGQPred
          rw [S.hGameEnc gq] at hSH hSC hSQ
          have hTStepLe := stepFuel_le_tStep w R.tStep R.tStepK ws.game gq
          intro hB0 _; dsimp only [stepG] at hB0 ⊢; rw [S.hGameEnc gq] at hB0 ⊢
          exact (coin_decFuel_loadGQ_and_phase (postRes := bRem + fuel' * (21 * n_in + cStep + 20) + cFin + 30 + 4) CE S.hLawPrim j hr₀ ⟨16 + 12 * j.val, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)
            R.handleP Q_step G_geom hMode hCal1Lt hRet1 H_hub (lt_of_lt_of_le (by omega : L.cBase + 1 < 2 ^ 64) hPow64)
            S.hSitesHandle (le_trans hTStepLe S.hTStepBank) (lt_of_le_of_lt (by bound_solve) S.hwTStep)
            hPHEHdr hPHELoad hPUHandle hPCall1 (TopRelNoQ w r_A T_linked)
            c_up (by have := S.hQFuelFit; unfold Fits at *; omega) hFitsSn hSH hSC hSQ
            hGUp hpcUp hQFUp hC0Up hC1Up hOPUp hOLUp hUnpUp (by have := S.hFitIn; unfold Fits at *; omega)
            (le_trans (wordsFor_mono w hGQLen) S.hSlotIn) hRgUp hBmUp
            (by have hCP : coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tStep R.tStepK ws.game gq) Q_step ≤ cStep := by
                  rw [hRetLen, show L.cBase + 3 - 1 = cBase + 2 by omega]; dsimp [cStep, coinPhaseCost]; omega
                dsimp [parentReserve] at hTimeUp; omega)
            _ (fun outBits snap' cap0_r c_ex hFits' ⟨hOutLen, hPairEnc, hInv'⟩ hGEx hREx hMEx hF1Ex _ _ hC0Ex hC1Ex hQLeEx hpcEx
                ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
              have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
              have hQFEx : c_ex.data.regs (sFuel1 j) = fuel' := hF1Ex.trans (set_regs_self c_up.data (sFuel1 j) fuel')
              simp only [hSh, ↓reduceDIte]; intro hB0' _
              exact hResume ⟨ws.game.decR gq outBits, hSh⟩ outBits (fuel', snap') cap0_r cap1_u (c_ex.queries - c_up.queries) c_ex
                hPairEnc hOutLen hGEx ⟨by omega, hFits', hInv', hQFEx, hRegsEx, hMemEx⟩ hC0Ex hC1Ex
                (by rw [hpcEx, hQREq]) hALEx hUnpEx hAPLoEx (Or.inl (le_trans hAPHiEx (stageBank_end j))) hREx hMEx
                (by dsimp [parentReserve]; omega) (by omega) hB0' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u))))
            hB0 (isQueryBoundP_false_cls1 _)
    · dsimp only at hFitsSn hInvSn hRgD hBmD hTimeD ⊢
      obtain ⟨c_ext, hsExt, hpcExt, hBitExt, hFrExt, hMemExt, _, hTcZ, hTcSub, htExt⟩ :=
        extractBoolBitCode_exec (spec := S₀) (maxTime := T_linked) (regBit := sBit j) hw1
          (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
          hPCHExt c_done hpcD hGDone.hZero hGDone.hOne (by dsimp [parentReserve] at hTimeD; omega)
      rw [hDecD] at hBitExt
      let c_lf := RAMCfg.mk L.loadFinPC c_ext.data (c_ext.time + 1) c_ext.queries c_ext.touched
      have hsJmp : ramExec (spec := S₀) w p T_linked c_ext = ramExec (spec := S₀) w p T_linked c_lf := by
        simpa [c_lf, hpcExt] using exec_jump (spec := S₀) c_ext (by rw [hpcExt]; exact hPCHTail 0 (by simp)) (by dsimp [parentReserve] at hTimeD; omega)
      obtain ⟨hFH, hFC, hFQ⟩ := S.hFin o fuel snap hInvSn b
      rw [hsExt, hsJmp]; intro hB0 _
      exact coinFinAndHalt_exec_at15 CE S.hLawPrim j hr₀ R.finishP Q_fin ws.cOut.decodeOut S.hOutDec G_geom hMode hCal2Lt hRet2 H_hub
        (lt_of_lt_of_le (by omega : L.cBase + 2 < 2 ^ 64) hPow64) S.hSitesFin S.hTFinBank S.hwTFin hPLB hPUFin hPCall2 hPHalt b c_lf
        hFitsSn hFH hFC hFQ (globalStateInv_of_extractBool j G_geom hGDone hFrExt hMemExt hTcZ hTcSub hIcoD) rfl
        ((hFrExt (capReg 0) (by linker_ne)).trans hC0D) hBitExt
        (fun idx => (hFrExt _ (by linker_ne)).trans (hRgD idx)) (fun u hu => by change c_ext.data.mem _ = _; rw [hMemExt]; exact hBmD u hu)
        (by rw [hRetLen, show L.cBase + 3 - 1 = cBase + 2 by omega]; dsimp [c_lf, parentReserve, cFin] at hTimeD ⊢; omega) hB0 (isQueryBoundP_false_cls1 _)
  have hgEq0 : g₀ = g := by funext rc; dsimp only [g₀, g]; rw [hpEq0]
  rw [hpEq0, hgEq0]; exact ⟨hSynOne, hDescLe, hMain⟩

theorem closeCoin1 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec G_in.Domain] [BitPair G_in]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (SimAns S₀ bS₀
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * cBase) + 30000
    ∃ g : (BitVec 256 × BitVec 256) → OComp S₀ Bool,
      (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀ T_linked q_prim D_linked g ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g rc)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel) := by
  intro cBase cInit cStep cFin T_linked D_linked
  obtain ⟨hSynOne, hDesc, hMain⟩ :=
    closeCoin1_prog_at15 CE j G_geom hNE prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hFitQPrim hCallersFit hProgLenSmall
      hQBPrim
  refine ⟨_, hSynOne,
    ⟨15 * bankSz w, linkRegs rChain r_A, closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim,
      false, hDesc, fun rc _ =>
        ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) (hMain rc).1, rfl⟩⟩,
    fun rc _ => (hMain rc).2⟩

/-! ### `ambCoinStage1Loop`, `ambCoinEval2`, `Coin2Spec`, `closeCoin2`, & `closeCoin2_single` -/

/-- Ambient-primitive Stage-1 loop for a 2-stage `Coin` transducer (`rfl` with
`liftCoinStage1Loop` when `S₀ = Prim` and `liftCoin = fun X => X`). -/
@[expose] def ambCoinStage1Loop {ιP ι₀ ιG : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG}
    {Ch aOut : Type} [BitCodec Prim.Domain] [BitPair Prim]
    {r : ℕ}
    (liftCoin : OComp Prim (List Bool × RAMSnapshot r) →
      OComp S₀ (List Bool × RAMSnapshot r))
    (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OComp (S₀ + G) aOut) :
    ℕ → RAMSnapshot r →
      OComp S₀ (Ch × RAMTransducerMid (S₀ + G) aOut r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r →
      OComp S₀ (Ch × RAMTransducerMid (S₀ + G) aOut r))
    (fun b _ snap => do
      let (chBits, snap') ← liftCoin (evalRAMPhase (spec := Prim) w M chDoneP tCD snap (cAOut.encode b))
      pure (cCh.decodeOut chBits, .done b snap'))
    (fun q cont rec fuel snap =>
      match q with
      | .inl u => do
          let v ← OQ S₀ (.inl u)
          rec v fuel snap
      | .inr (.inl spq) => do
          let v ← OQ S₀ (.inr spq)
          rec v fuel snap
      | .inr (.inr t) =>
          match fuel with
          | 0 => do
              let (chBits, snap') ←
                liftCoin (evalRAMPhase (spec := Prim) w M chDoneP tCD snap (cAOut.encode cAOut.defaultVal))
              pure (cCh.decodeOut chBits, .done cAOut.defaultVal snap')
          | fuel' + 1 => do
              let (outBits, snap') ←
                liftCoin (evalRAMPhase (spec := Prim) w M handlePreP (tPre t) snap (game.encQ t))
              match outBits with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused (.inr t) snap' cont)
              | false :: respBits => rec (game.decR t respBits) fuel' snap'
              | [] => rec (game.decR t []) fuel' snap')
    oa

/-- Post-Stage-1 continuation of `ambCoinEval2` (`Ch = Unit, In₂ = Unit`). -/
@[expose] def ambCoinEval2Cont {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (R : TwoStageRAMTransducer)
    (liftCoin : OComp Prim (List Bool × RAMSnapshot R.r) →
      OComp S₀ (List Bool × RAMSnapshot R.r))
    (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (qFuel₂ : ℕ) (x : Unit × RAMTransducerMid (S₀ + G) aOut R.r) :
    OComp S₀ Out :=
  match x.2 with
  | .done b snap =>
      liftCoin (evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap
        (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
        fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  | .paused (.inr t) snap cont =>
      liftCoin (evalRAMPhase (spec := Prim) wd M R.resumeP R.tRes snap (ws.cIn₂.encode ())) >>=
        fun (respBits, snap₁) =>
          ambCoinHandleLoop liftCoin wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game)
            ws.game ws.cAOut (cont (ws.game.decR t respBits)) qFuel₂ snap₁ >>=
            fun (b, snap₂) =>
              liftCoin (evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap₂
                (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
                fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  | .paused (.inl _) _ _ => pure ws.cOut.defaultVal

/-- Ambient-primitive 2-stage `Coin` evaluation (`Ch = Unit, In₂ = Unit`) over `unifSpec + S₀`. -/
@[expose] def ambCoinEval2 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (liftCoin : ∀ {α : Type}, OComp Prim α → OComp S₀ α)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OComp (S₀ + G) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    OComp S₀ Out :=
  liftCoin (evalRAMPhase (spec := Prim) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
    (ws.cIn₁.encode x)) >>= fun p₀ =>
    ambCoinStage1Loop liftCoin wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game)
      R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (A (ws.cAIn.decodeOut p₀.1)) qFuel₁ p₀.2 >>=
      ambCoinEval2Cont R liftCoin wd M ws qFuel₂

@[simp] theorem ambCoinEval2_id_eq_liftCoin2 {ιP ιG ιT : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OComp (Prim + G) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    ambCoinEval2 (S₀ := Prim) (fun X => X) R wd M ws A x qFuel₁ qFuel₂ =
      liftCoin2 R wd M ws A x qFuel₁ qFuel₂ := by
  unfold ambCoinEval2 ambCoinEval2Cont liftCoin2
  refine congrArg (Bind.bind _) (funext fun ⟨_, _⟩ => congrArg (Bind.bind _) (funext fun ⟨_, mid⟩ => ?_))
  cases mid with
  | done _ _ => rfl
  | paused q _ _ => cases q <;> rfl

private theorem simulateQ_simPrimCoin_ambCoinStage1Loop_eval2_l3 {ιB ιP ιG ιT : Type}
    {Base : OracleSpec.{0, 0} ιB} {Prim : OracleSpec.{0, 0} ιP}
    {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (qFuel₂ : ℕ) (oa : OComp ((Base + Prim) + G) aOut) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    ∀ (qFuel₁ : ℕ) (snap₀ : RAMSnapshot R.r),
      simulateQ (simPrimCoin sumImpl)
        (ambCoinStage1Loop (S₀ := Base + Prim)
          (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handlePreP
          (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa
          qFuel₁ snap₀ >>=
          ambCoinEval2Cont R (S₀ := Base + Prim)
            (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M ws qFuel₂) =
      simulateQ (simPrimCoin primImpl)
        (runRAMStage1Loop (W_chal₁ := Prim) wd M R.handlePreP
          (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
          (simulateQ (simPrimAdv sumImpl G) oa) qFuel₁ snap₀ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  intro sumImpl
  have hComm : ∀ {α : Type} (X : OComp Prim α),
      simulateQ (simPrimCoin sumImpl) (simulateQ (liftPrimInrCoin Base Prim) X) = simulateQ (simPrimCoin primImpl) X :=
    fun X => simPrimCoin_liftPrimInrCoin_comm baseImpl primImpl X
  have hDoneTail : ∀ (b : aOut) (snap₀ : RAMSnapshot R.r),
      simulateQ (simPrimCoin sumImpl) ((simulateQ (liftPrimInrCoin Base Prim) (evalRAMPhase (spec := Prim) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b)) >>=
          fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>= ambCoinEval2Cont R (S₀ := Base + Prim) (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M ws qFuel₂) =
      simulateQ (simPrimCoin primImpl) ((evalRAMPhase (spec := Prim) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b) >>=
          fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>= fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := fun b snap₀ => by
    rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
    refine bind_congr fun ⟨_, _⟩ => ?_
    rw [pure_bind, pure_bind]; dsimp only [ambCoinEval2Cont, TwoStageRAMTransducer.eval2Kernel]
    rw [simulateQ_bind, simulateQ_bind, hComm]; exact bind_congr fun _ => by simp only [simulateQ_pure]
  intro qFuel₁ snap₀
  exact simPrimCoin_l3_ind baseImpl primImpl
    (fun X (st : ℕ × RAMSnapshot R.r) =>
      ambCoinStage1Loop (S₀ := Base + Prim) (fun Y => simulateQ (liftPrimInrCoin Base Prim) Y)
        wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut X st.1 st.2 >>=
        ambCoinEval2Cont R (S₀ := Base + Prim) (fun Y => simulateQ (liftPrimInrCoin Base Prim) Y) wd M ws qFuel₂)
    (fun X (st : ℕ × RAMSnapshot R.r) =>
      runRAMStage1Loop (W_chal₁ := Prim) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game)
        R.chDoneP R.tCD ws.game ws.cCh ws.cAOut X st.1 st.2 >>= fun r => R.eval2Kernel wd M ws r.2 () qFuel₂)
    (fun b st => hDoneTail b st.2)
    (fun _ _ _ => bind_assoc _ _ _) (fun _ _ _ => bind_assoc _ _ _)
    (fun _ _ _ => by dsimp only [runRAMStage1Loop]; simp only [OracleComp.construct_query_bind, bind_assoc])
    (fun t mx st ih => by
      rcases st with ⟨_ | fuel', snap'⟩
      · exact hDoneTail ws.cAOut.defaultVal snap'
      · dsimp only [ambCoinStage1Loop, runRAMStage1Loop]
        simp only [OracleComp.construct_query_bind]
        rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
        refine bind_congr fun ⟨outBits, snap₁⟩ => ?_
        rcases outBits with _ | ⟨_ | _, tl⟩
        · exact ih (ws.game.decR t []) (fuel', snap₁)
        · exact ih (ws.game.decR t tl) (fuel', snap₁)
        · dsimp only; rw [pure_bind, pure_bind]; dsimp only [ambCoinEval2Cont, TwoStageRAMTransducer.eval2Kernel]
          rw [simulateQ_bind, simulateQ_bind, hComm]
          refine bind_congr fun ⟨respBits, snap₂⟩ => ?_
          dsimp only
          rw [simulateQ_bind, simulateQ_bind]
          refine OracleComp.bind_congr'
            (simulateQ_simPrimCoin_ambCoinHandleLoop_l3 baseImpl primImpl wd M R.handlePostP
              (stepFuel wd R.tPost R.tPostK ws.game) ws.game ws.cAOut (mx (ws.game.decR t respBits)) qFuel₂ snap₂)
            fun ⟨_, _⟩ => ?_
          rw [simulateQ_bind, simulateQ_bind, hComm]; exact bind_congr fun _ => by simp only [simulateQ_pure])
    oa (qFuel₁, snap₀)

/-- **Exact `=` L3 commutation for 2-stage `ambCoinEval2`** (`S₀ = Base + Prim`). -/
theorem simulateQ_simPrimCoin_ambCoinEval2_l3 {ιB ιP ιG ιT : Type}
    {Base : OracleSpec.{0, 0} ιB} {Prim : OracleSpec.{0, 0} ιP}
    {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OComp ((Base + Prim) + G) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    simulateQ (simPrimCoin sumImpl)
      (ambCoinEval2 (S₀ := Base + Prim)
        (fun X => simulateQ (liftPrimInrCoin Base Prim) X) R wd M ws A x qFuel₁ qFuel₂) =
    simulateQ (simPrimCoin primImpl)
      (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv sumImpl G) (A a)) x qFuel₁ >>=
        fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  intro sumImpl
  have hComm : ∀ {α : Type} (X : OComp Prim α),
      simulateQ (simPrimCoin sumImpl) (simulateQ (liftPrimInrCoin Base Prim) X) = simulateQ (simPrimCoin primImpl) X :=
    fun X => simPrimCoin_liftPrimInrCoin_comm baseImpl primImpl X
  unfold ambCoinEval2 TwoStageRAMTransducer.eval1Kernel
  rw [bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
  congr 1; funext ⟨aBits, snap₀⟩
  exact simulateQ_simPrimCoin_ambCoinStage1Loop_eval2_l3 baseImpl primImpl R wd M ws qFuel₂
    (A (ws.cAIn.decodeOut aBits)) qFuel₁ snap₀

/-- Validated specification for closing an outer 2-stage `Prim`-only distinguisher `R`
(`Ch = Unit, In₂ = Unit, aIn = Unit`, covering `FsRAMReds.prgRedZero` and `FsRAMReds.prgRedAuth`)
around a `Ctx`-indexed `AdvSub` family `sub` at stage `j : Fin 8`. -/
structure Coin2Spec {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec G_in.Domain] [BitPair G_in]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (ansG_in : G_in.Domain → ℕ) (n_in nAns_in : ℕ)
    {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type}
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    (InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop)
    (InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop)
    (InvFin : Ctx → RAMSnapshot R.r → Prop) : Prop where
  hLawPrim : LawfulBitCodec Prim.Domain
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hAOutDef : ws.cAOut.defaultVal = false
  hIn2Enc : ws.cIn₂.encode () = []
  hOutDec : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G_in.Domain, ws.game.encQ gq = BitCodec.encode gq
  hSlotIn : wordsFor w n_in ≤ slotWords
  hFitIn : Fits w n_in
  hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in
  hSlotAnsIn : wordsFor w nAns_in ≤ slotWords
  hFitAnsIn1 : Fits w (nAns_in + 1)
  hInFits : StageInFits w slotWords j.val inMode
  hInSmall : StageInSmall w slotWords inMode
  hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : CCfg r_A),
    InitBelow w (initP0 o) j.val c →
    unpackWords w c.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
    stageInBits w slotWords c.data.mem inMode = ws.cIn₁.encode (toIn o rc)
  hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
    initP0 o m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0 o m₂ r₂
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesPre  : (advQuerySitesAux 0 R.handlePreP).length < 2 ^ w
  hSitesRes  : (advQuerySitesAux 0 R.resumeP).length < 2 ^ w
  hSitesPost : (advQuerySitesAux 0 R.handlePostP).length < 2 ^ w
  hSitesCD   : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ w
  hSitesFin  : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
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
  hQFuel1Fit : Fits w qFuel₁
  hQFuel1Small : qFuel₁ < immCapC
  hQFuel2Fit : Fits w qFuel₂
  hQFuel2Small : qFuel₂ < immCapC
  hInit : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256),
    CoinCert(Prim, w, bPrim, R.initP, R.tInit, Q_init,
      (fun _ snap₀ => InvPre o qFuel₁ snap₀), (RAMSnapshot.empty R.r), (ws.cIn₁.encode (toIn o rc)))
  hPre : ∀ (o : Ctx) (fuel₁' : ℕ) (snap : RAMSnapshot R.r),
    InvPre o (fuel₁' + 1) snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      let T_g := stepFuel w R.tPre R.tPreK ws.game gq
      CoinCert(Prim, w, bPrim, R.handlePreP, T_g, Q_pre,
        (fun outBits snap' =>
          match outBits with
          | true :: _ =>
              CoinCert(Prim, w, bPrim, R.resumeP, R.tRes, Q_res,
                (fun respBits snap₁ =>
                  respBits.length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ++ respBits ∧
                  InvPost o qFuel₂ snap₁),
                snap', (ws.cIn₂.encode ()))
          | false :: respBits =>
              respBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ++ respBits ∧
              InvPre o fuel₁' snap'
          | [] =>
              ([] : List Bool).length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ∧
              InvPre o fuel₁' snap'),
        snap, (ws.game.encQ gq))
  hPost : ∀ (o : Ctx) (fuel₂' : ℕ) (snap : RAMSnapshot R.r),
    InvPost o (fuel₂' + 1) snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      let T_g := stepFuel w R.tPost R.tPostK ws.game gq
      CoinCert(Prim, w, bPrim, R.handlePostP, T_g, Q_post,
        (fun outBits snap' =>
          outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧
          InvPost o fuel₂' snap'),
        snap, (ws.game.encQ gq))
  hCD : ∀ (o : Ctx) (fuel₁ : ℕ) (snap : RAMSnapshot R.r),
    InvPre o fuel₁ snap →
    ∀ b : Bool,
      CoinCert(Prim, w, bPrim, R.chDoneP, R.tCD, Q_cd, (fun _ snap' => InvFin o snap'), snap, [b])
  hPostFin : ∀ (o : Ctx) (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost o fuel₂ snap → InvFin o snap
  hFin : ∀ (o : Ctx) (snap : RAMSnapshot R.r),
    InvFin o snap →
    ∀ b : Bool,
      CoinCert(Prim, w, bPrim, R.finishP, R.tFin, Q_fin, (fun _ _ => True), snap, [b])

/-- Post-dispatch body of `closeCoin2ProgBody` without nested `let`-bindings so `unfold` is `O(1)`. -/
@[expose] def closeCoin2PostBody {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel₁ qFuel₂ : ℕ)
    (cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
     resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
     loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
     cdCallPC finCallPC topHDonePC abortPC : ℕ)
    (retTargets : List ℕ) : CProg r_A :=
  primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
  prol.mkCode prolPC entryPC 14 abortPC ++
  ([ .const (sFuel1 j) qFuel₁,
     .const (sFuel2 j) qFuel₂,
     .const (sMode j) 0 ] ++
    stageInCode w slotWords j.val (stageBank w j) (entryPC + 3) inMode) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
  skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
  ([ .branch (.eq (sMode j) regOne) postCheckPC,
     .branch (.eq (sFuel1 j) regZero) preZeroPC,
     .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
    loadGQAtStageBankCode w j (handleEntryPC + 3)) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    preUnitPC preCallPC preExitPC abortPC R.handlePreP ++
  preExitCode w slotWords j preExitPC (subBasePC + skel.qRetOff) resEntryPC ++
  ([ .const (sMode j) 1 ] ++ loadEmptyAtStageBankCode w j) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    resUnitPC resCallPC (subBasePC + skel.qRetOff) abortPC R.resumeP ++
  ([ .branch (.eq (sFuel2 j) regZero) postZeroPC,
     .bin .sub (sFuel2 j) (sFuel2 j) regOne ] ++
    loadGQAtStageBankCode w j (postCheckPC + 2)) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    postUnitPC postCallPC (subBasePC + skel.qRetOff) abortPC R.handlePostP ++
  (extractBoolBitCode (sBit j) childHaltPC ++
    [ .branch (.eq (sMode j) regOne) loadFinPC,
      .jump loadCDPC,
      .const (sBit j) 0,
      .jump loadFinPC,
      .const (sBit j) 0 ]) ++
  loadBoolForStageCode w j ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    cdUnitPC cdCallPC loadFinPC abortPC R.chDoneP ++
  loadBoolForStageCode w j ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    finUnitPC finCallPC topHDonePC abortPC R.finishP ++
  (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14)) ++
  canonBoolHaltCode w slotWords topHDonePC ++
  abortHaltCode w slotWords

/-- Flat body of `closeCoin2` without nested `let`-bindings so `unfold` is `O(1)`. -/
@[expose] def closeCoin2ProgBody {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel₁ qFuel₂ q_prim : ℕ)
    (cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
     resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
     loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
     cdCallPC finCallPC topHDonePC abortPC : ℕ)
    (retTargets : List ℕ) : CProg r_A :=
  constBootHeader w q_prim 0 0 0 ++
  bootPreBody w prolPC ++
  queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
  closeCoin2PostBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂
    cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
    resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
    loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
    cdCallPC finCallPC topHDonePC abortPC retTargets

@[expose] def closeCoin2Prog {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel₁ qFuel₂ q_prim : ℕ) : CProg r_A :=
  let cBase := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (cBase + 6)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 3 + stageInCodeLen w inMode
  let uInit := stageUnitLen r_A j hr₀ R.initP
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let preUnitPC := handleEntryPC + 31
  let uPre := stageUnitLen r_A j hr₀ R.handlePreP
  let preExitPC := preUnitPC + uPre
  let resEntryPC := preExitPC + 34
  let resUnitPC := resEntryPC + 3
  let uRes := stageUnitLen r_A j hr₀ R.resumeP
  let postCheckPC := resUnitPC + uRes
  let postUnitPC := postCheckPC + 30
  let uPost := stageUnitLen r_A j hr₀ R.handlePostP
  let childHaltPC := postUnitPC + uPost
  let postZeroPC := childHaltPC + 7
  let preZeroPC := childHaltPC + 9
  let loadCDPC := childHaltPC + 10
  let cdUnitPC := loadCDPC + 4
  let uCD := stageUnitLen r_A j hr₀ R.chDoneP
  let loadFinPC := cdUnitPC + uCD
  let finUnitPC := loadFinPC + 4
  let uFin := stageUnitLen r_A j hr₀ R.finishP
  let initCallPC := finUnitPC + uFin
  let preCallPC := initCallPC + 2
  let resCallPC := preCallPC + 2
  let postCallPC := resCallPC + 2
  let cdCallPC := postCallPC + 2
  let finCallPC := cdCallPC + 2
  let topHDonePC := finCallPC + 2
  let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC preUnitPC R.handlePreP,
      relocCallDispPC resUnitPC R.resumeP,
      relocCallDispPC postUnitPC R.handlePostP,
      relocCallDispPC cdUnitPC R.chDoneP,
      relocCallDispPC finUnitPC R.finishP ]
  closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
    cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
    resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
    loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
    cdCallPC finCallPC topHDonePC abortPC retTargets

private structure Coin2Layout where
  cBase : ℕ
  prolLen : ℕ
  skelLen : ℕ
  stgInLen : ℕ
  uInit : ℕ
  uPre : ℕ
  uRes : ℕ
  uPost : ℕ
  uCD : ℕ
  uFin : ℕ

private def Coin2Layout.prolPC (L : Coin2Layout) := 14 + (448 + 2 * (L.cBase + 6))
private def Coin2Layout.entryPC (L : Coin2Layout) := L.prolPC + L.prolLen
private def Coin2Layout.initUnitPC (L : Coin2Layout) := L.entryPC + 3 + L.stgInLen
private def Coin2Layout.subBasePC (L : Coin2Layout) := L.initUnitPC + L.uInit
private def Coin2Layout.handleEntryPC (L : Coin2Layout) := L.subBasePC + L.skelLen
private def Coin2Layout.preUnitPC (L : Coin2Layout) := L.handleEntryPC + 31
private def Coin2Layout.preExitPC (L : Coin2Layout) := L.preUnitPC + L.uPre
private def Coin2Layout.resEntryPC (L : Coin2Layout) := L.preExitPC + 34
private def Coin2Layout.resUnitPC (L : Coin2Layout) := L.resEntryPC + 3
private def Coin2Layout.postCheckPC (L : Coin2Layout) := L.resUnitPC + L.uRes
private def Coin2Layout.postUnitPC (L : Coin2Layout) := L.postCheckPC + 30
private def Coin2Layout.childHaltPC (L : Coin2Layout) := L.postUnitPC + L.uPost
private def Coin2Layout.postZeroPC (L : Coin2Layout) := L.childHaltPC + 7
private def Coin2Layout.preZeroPC (L : Coin2Layout) := L.childHaltPC + 9
private def Coin2Layout.loadCDPC (L : Coin2Layout) := L.childHaltPC + 10
private def Coin2Layout.cdUnitPC (L : Coin2Layout) := L.loadCDPC + 4
private def Coin2Layout.loadFinPC (L : Coin2Layout) := L.cdUnitPC + L.uCD
private def Coin2Layout.finUnitPC (L : Coin2Layout) := L.loadFinPC + 4
private def Coin2Layout.initCallPC (L : Coin2Layout) := L.finUnitPC + L.uFin
private def Coin2Layout.preCallPC (L : Coin2Layout) := L.initCallPC + 2
private def Coin2Layout.resCallPC (L : Coin2Layout) := L.preCallPC + 2
private def Coin2Layout.postCallPC (L : Coin2Layout) := L.resCallPC + 2
private def Coin2Layout.cdCallPC (L : Coin2Layout) := L.postCallPC + 2
private def Coin2Layout.finCallPC (L : Coin2Layout) := L.cdCallPC + 2
private def Coin2Layout.topHDonePC (L : Coin2Layout) := L.finCallPC + 2
private def Coin2Layout.abortPC (L : Coin2Layout) := L.topHDonePC + 8

private theorem Coin2Layout.pcEqs (L : Coin2Layout) :
    L.prolPC = 14 + (448 + 2 * (L.cBase + 6)) ∧ L.entryPC = L.prolPC + L.prolLen ∧
    L.initUnitPC = L.entryPC + 3 + L.stgInLen ∧ L.subBasePC = L.initUnitPC + L.uInit ∧
    L.handleEntryPC = L.subBasePC + L.skelLen ∧ L.preUnitPC = L.handleEntryPC + 31 ∧
    L.preExitPC = L.preUnitPC + L.uPre ∧ L.resEntryPC = L.preExitPC + 34 ∧
    L.resUnitPC = L.resEntryPC + 3 ∧ L.postCheckPC = L.resUnitPC + L.uRes ∧
    L.postUnitPC = L.postCheckPC + 30 ∧ L.childHaltPC = L.postUnitPC + L.uPost ∧
    L.postZeroPC = L.childHaltPC + 7 ∧ L.preZeroPC = L.childHaltPC + 9 ∧
    L.loadCDPC = L.childHaltPC + 10 ∧ L.cdUnitPC = L.loadCDPC + 4 ∧
    L.loadFinPC = L.cdUnitPC + L.uCD ∧ L.finUnitPC = L.loadFinPC + 4 ∧
    L.initCallPC = L.finUnitPC + L.uFin ∧ L.preCallPC = L.initCallPC + 2 ∧
    L.resCallPC = L.preCallPC + 2 ∧ L.postCallPC = L.resCallPC + 2 ∧
    L.cdCallPC = L.postCallPC + 2 ∧ L.finCallPC = L.cdCallPC + 2 ∧
    L.topHDonePC = L.finCallPC + 2 ∧ L.abortPC = L.topHDonePC + 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private structure Coin2Ge14 (L : Coin2Layout) : Prop where
  prol : 14 ≤ L.prolPC
  entry : 14 ≤ L.entryPC
  entry3 : 14 ≤ L.entryPC + 3
  initUnit : 14 ≤ L.initUnitPC
  subBase : 14 ≤ L.subBasePC
  handleEntry : 14 ≤ L.handleEntryPC
  handleEntry3 : 14 ≤ L.handleEntryPC + 3
  preUnit : 14 ≤ L.preUnitPC
  preExit : 14 ≤ L.preExitPC
  resEntry : 14 ≤ L.resEntryPC
  resUnit : 14 ≤ L.resUnitPC
  postCheck : 14 ≤ L.postCheckPC
  postCheck2 : 14 ≤ L.postCheckPC + 2
  postUnit : 14 ≤ L.postUnitPC
  childHalt : 14 ≤ L.childHaltPC
  postZero : 14 ≤ L.postZeroPC
  preZero : 14 ≤ L.preZeroPC
  loadCD : 14 ≤ L.loadCDPC
  cdUnit : 14 ≤ L.cdUnitPC
  loadFin : 14 ≤ L.loadFinPC
  finUnit : 14 ≤ L.finUnitPC
  initCall : 14 ≤ L.initCallPC
  preCall : 14 ≤ L.preCallPC
  resCall : 14 ≤ L.resCallPC
  postCall : 14 ≤ L.postCallPC
  cdCall : 14 ≤ L.cdCallPC
  finCall : 14 ≤ L.finCallPC
  topHDone : 14 ≤ L.topHDonePC
  abort : 14 ≤ L.abortPC
  abortGe20 : 20 ≤ L.abortPC

private theorem Coin2Layout.ge14 (L : Coin2Layout) : Coin2Ge14 L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := L.pcEqs
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private structure Coin2Lt (L : Coin2Layout) : Prop where
  prol : L.prolPC < immCapC
  prolEnd : L.prolPC + L.prolLen < immCapC
  prolEnd10 : L.prolPC + L.prolLen + 10 < immCapC
  entry : L.entryPC < immCapC
  stgInEnd : L.entryPC + 3 + L.stgInLen + 10 < immCapC
  initUnitEnd : L.initUnitPC + L.uInit < immCapC
  subEnd : L.subBasePC + L.skelLen < immCapC
  subEnd10 : L.subBasePC + L.skelLen + 10 < immCapC
  handleEntry : L.handleEntryPC < immCapC
  handleEntry33 : L.handleEntryPC + 3 + 30 < immCapC
  preUnitEnd : L.preUnitPC + L.uPre < immCapC
  preExit : L.preExitPC < immCapC
  preExit36 : L.preExitPC + 36 < immCapC
  resEntry : L.resEntryPC < immCapC
  resUnitEnd : L.resUnitPC + L.uRes < immCapC
  postCheck : L.postCheckPC < immCapC
  postCheck32 : L.postCheckPC + 2 + 30 < immCapC
  postUnitEnd : L.postUnitPC + L.uPost < immCapC
  childHalt : L.childHaltPC < immCapC
  childHalt6 : L.childHaltPC + 6 < immCapC
  postZero : L.postZeroPC < immCapC
  preZero : L.preZeroPC < immCapC
  loadCD : L.loadCDPC < immCapC
  cdUnitEnd : L.cdUnitPC + L.uCD < immCapC
  loadFin : L.loadFinPC < immCapC
  finUnitEnd : L.finUnitPC + L.uFin < immCapC
  initCall : L.initCallPC < immCapC
  preCall : L.preCallPC < immCapC
  resCall : L.resCallPC < immCapC
  postCall : L.postCallPC < immCapC
  cdCall : L.cdCallPC < immCapC
  finCall : L.finCallPC < immCapC
  topHDone : L.topHDonePC < immCapC
  topHDone8 : L.topHDonePC + 8 < immCapC
  abort : L.abortPC < immCapC
  abort3 : L.abortPC + 3 < immCapC

private theorem Coin2Layout.ltCap (L : Coin2Layout) (hAll : L.abortPC + 15 < immCapC) : Coin2Lt L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := L.pcEqs
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

private theorem coin2_reassoc_right {α : Type}
    (a0 a1 a2 a3 a4 b5 c5 a6 a7 b8 c8 a9 a10 b11 c11 a12 b13 c13 a14 b15 c15
     a16 a17 a16' a18 c0 c1 c2 c3 c4 c5' a19 a20 : List α) :
    a0 ++ a1 ++ a2 ++
      (a3 ++ a4 ++ (b5 ++ c5) ++ a6 ++ a7 ++ (b8 ++ c8) ++ a9 ++ a10 ++
        (b11 ++ c11) ++ a12 ++ (b13 ++ c13) ++ a14 ++ (b15 ++ c15) ++ a16 ++ a17 ++ a16' ++
        a18 ++ (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5') ++ a19 ++ a20) =
    a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (b5 ++ (c5 ++ (a6 ++ (a7 ++ (b8 ++ (c8 ++ (a9 ++
      (a10 ++ (b11 ++ (c11 ++ (a12 ++ (b13 ++ (c13 ++ (a14 ++ (b15 ++ (c15 ++ (a16 ++
        (a17 ++ (a16' ++ (a18 ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5' ++
          (a19 ++ a20))))))))))))))))))))))))))))))) := by
  simp only [List.append_assoc]

section Coin2StepHelpers

variable {ιP ι₀ ιG ιT : Type}
  {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
  [BitCodec Prim.Domain] [BitPair Prim]
  [BitCodec S₀.Domain] [BitPair S₀]
  [BitCodec G_in.Domain] [BitPair G_in]
  {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
  {CE : CoinTopEnv Prim bPrim S₀ bS₀}
  {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {Ctx In : Type} {r_A w slotWords : ℕ}
  {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
  {j : Fin 8} {G_geom : BankGeom w slotWords}
  {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
  {ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool}
  {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
  {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
  {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
  {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
  {InvFin : Ctx → RAMSnapshot R.r → Prop}

private def coin2StepG (CE : CoinTopEnv Prim bPrim S₀ bS₀) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (ansG_in : G_in.Domain → ℕ) (w : ℕ) (gq : G_in.Domain)
    (st : Bool × ℕ × ℕ × RAMSnapshot R.r)
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OCompAns S₀ bS₀ Bool) :
    OCompAns S₀ bS₀ Bool :=
  match st.1 with
  | false =>
      match st.2.1 with
      | 0 =>
          SimAns S₀ bS₀
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD st.2.2.2 [false]) >>=
              fun (_, snap') =>
                CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap' [false]) >>=
                  fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
      | fuel₁' + 1 =>
          SimAns S₀ bS₀
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK ws.game gq) st.2.2.2 (ws.game.encQ gq))) >>=
            fun (outBits, snap') =>
              match outBits with
              | true :: _ =>
                  SimAns S₀ bS₀
                    (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.resumeP R.tRes
                      snap' [])) >>=
                    fun (respBits, snap₁) =>
                      if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                        K_after ⟨ws.game.decR gq respBits, hSh⟩ (true, fuel₁', st.2.2.1, snap₁)
                      else pure false
              | false :: respBits =>
                  if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                    K_after ⟨ws.game.decR gq respBits, hSh⟩ (false, fuel₁', st.2.2.1, snap')
                  else pure false
              | [] =>
                  if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq []) then
                    K_after ⟨ws.game.decR gq [], hSh⟩ (false, fuel₁', st.2.2.1, snap')
                  else pure false
  | true =>
      match st.2.2.1 with
      | 0 =>
          SimAns S₀ bS₀
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin st.2.2.2 [false]) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
      | fuel₂' + 1 =>
          SimAns S₀ bS₀
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK ws.game gq) st.2.2.2 (ws.game.encQ gq))) >>=
            fun (outBits, snap') =>
              if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq outBits) then
                K_after ⟨ws.game.decR gq outBits, hSh⟩ (true, st.2.1, fuel₂', snap')
              else pure false

private def coin2KH (CE : CoinTopEnv Prim bPrim S₀ bS₀) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (w : ℕ) (b : Bool) (st : Bool × ℕ × ℕ × RAMSnapshot R.r) :
    OCompAns S₀ bS₀ Bool :=
  match st.1 with
  | false =>
      SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD st.2.2.2 [b]) >>=
          fun (_, snap') =>
            CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap' [b]) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
  | true =>
      SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin st.2.2.2 [b]) >>=
          fun (outBits, _) => pure (ws.cOut.decodeOut outBits))

/-- CPS folding identity for `ambCoinStage1Loop` + Stage-2 continuation over `primEnv_l2Coin S₀ bS₀`. -/
private theorem foldSub_coin2_eq
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (o : Ctx) (oa : OComp (S₀ + G_in) Bool)
    (hShortOA : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa)
    (fuel₁ : ℕ) (snap₀ : RAMSnapshot R.r) (hInv₀ : InvPre o fuel₁ snap₀) :
    foldSub (primEnv_l2Coin S₀ bS₀).simPrim (coin2StepG CE R ws ansG_in w) (coin2KH CE R ws w)
      (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in) oa)
      (false, fuel₁, qFuel₂, snap₀) =
    SimAns S₀ bS₀
      (ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa
        fuel₁ snap₀ >>=
        ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂) := by
  let stepG := coin2StepG CE R ws ansG_in w; let kh := coin2KH CE R ws w
  change foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
    (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in) oa) (false, fuel₁, qFuel₂, snap₀) = _
  have hFinIn : ∀ b : Bool, ws.cAOut.encode b ++ ws.cIn₂.encode () = [b] := fun b => by
    rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
  have hPost : ∀ (oa₂ : OComp (S₀ + G_in) Bool)
      (_hShort₂ : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa₂)
      (f₁ fuel₂ : ℕ) (snap : RAMSnapshot R.r) (_hInv₂ : InvPost o fuel₂ snap),
      foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
        (SimAns (S₀ + G_in) (ansBudgetSum bS₀ ansG_in) oa₂) (true, f₁, fuel₂, snap) =
      SimAns S₀ bS₀
        (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game)
          ws.game ws.cAOut oa₂ fuel₂ snap >>= fun (b, snap₂) =>
          CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₂
            (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) :=
    fun oa₂ hShort₂ f₁ fuel₂ snap hInv₂ =>
      foldSub_coinHandleLoop_eq CE (w := w) (Q_step := Q_post.qPrim) (S_sp := bankSz w) R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
        (fun (b, snap₂) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₂
          (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
        (fun f₂ sn => (true, f₁, f₂, sn)) stepG kh (InvPost o)
        (fun b _ _ => by simp only [kh, coin2KH, hFinIn])
        (fun _ _ _ => by simp only [stepG, coin2StepG, S.hAOutDef, hFinIn])
        (fun _ _ _ _ => rfl) (fun f' sn hI gq hL hP => (S.hPost o f' sn hI gq hL hP).1)
        oa₂ hShort₂ fuel₂ snap hInv₂
  exact foldSub_l2Coin_ind (fun (p : ℕ × RAMSnapshot R.r) => (false, p.1, qFuel₂, p.2)) stepG kh
    (fun X p => ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
      (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut X p.1 p.2 >>=
      ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂)
    (fun p => InvPre o p.1 p.2)
    (fun b _ _ => by
      dsimp only [ambCoinStage1Loop, kh]
      simp only [coin2KH, OracleComp.construct_pure, bind_assoc, pure_bind, ambCoinEval2Cont, S.hAOutEnc, S.hIn2Enc, List.append_nil])
    (fun _ _ _ _ => bind_assoc _ _ _) (fun _ _ _ _ => bind_assoc _ _ _)
    (fun gq mx st hI hGQPred hGQLen hNextShort ih => by
      rcases st with ⟨_ | fuel₁', snap'⟩
      · dsimp only [stepG, coin2StepG, ambCoinStage1Loop]
        simp only [OracleComp.construct_query_bind, bind_assoc, pure_bind, ambCoinEval2Cont,
          S.hAOutDef, S.hAOutEnc, S.hIn2Enc, List.append_nil]
      · obtain ⟨hPrH, _, _⟩ := S.hPre o fuel₁' snap' hI gq hGQLen hGQPred; dsimp only [stepG, coin2StepG]
        change _ = SimAns S₀ bS₀
          ((CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game gq) snap' (ws.game.encQ gq)) >>= _) >>= _)
        rw [bind_assoc, simulateQ_bind]
        refine bind_congr_of_mem_support _ fun ⟨outBits, snap₁⟩ hSupp => ?_
        have hPrPost := support_restrictAnsAt_evalRAMPhase_of_halts hPrH (outBits, snap₁)
          (by rw [CE.restrict_liftCoin_eq] at hSupp; exact support_simulateQ_subset_univ _ _ hSupp)
        rcases outBits with _ | ⟨_ | _, tl⟩
        · obtain ⟨hOutLen, hPairEnc, hInvNext⟩ := hPrPost
          have hSh := shortAnsAt_of_pair_encode_append hOutLen (by simpa using hPairEnc)
          simp only [hSh, ↓reduceDIte]; exact ih (ws.game.decR gq []) hSh (fuel₁', snap₁) hInvNext
        · obtain ⟨hOutLen, hPairEnc, hInvNext⟩ := hPrPost
          have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
          simp only [hSh, ↓reduceDIte]; exact ih (ws.game.decR gq tl) hSh (fuel₁', snap₁) hInvNext
        · obtain ⟨hResH, _, _⟩ := hPrPost; rw [pure_bind]; dsimp only [ambCoinEval2Cont]; rw [simulateQ_bind]
          conv in (evalRAMPhase _ _ R.resumeP _ _ (ws.cIn₂.encode ())) => rw [S.hIn2Enc]
          refine bind_congr_of_mem_support _ fun ⟨respBits, snap₂⟩ hSuppR => ?_
          have hResH' : RAMPhaseHaltsStepAt Prim w R.resumeP R.tRes Q_res.qPrim (bankSz w) bPrim
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun respBits snap₂ => respBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ respBits ∧ InvPost o qFuel₂ snap₂)
              snap₁ [] := by rwa [S.hIn2Enc] at hResH
          obtain ⟨hOutLen, hPairEnc, hInvPost₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hResH'
            (respBits, snap₂) (by rw [CE.restrict_liftCoin_eq] at hSuppR; exact support_simulateQ_subset_univ _ _ hSuppR)
          have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
          simp only [hSh, ↓reduceDIte]
          exact hPost (mx (ws.game.decR gq respBits)) (hNextShort _ hSh) fuel₁' qFuel₂ snap₂ hInvPost₀)
    oa hShortOA (fuel₁, snap₀) hInv₀

private theorem closeCoin2Layout_queryBound
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel₁ qFuel₂ : ℕ) (hw1 : 1 ≤ w)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (q_prim T_linked : ℕ) (L : Coin2Layout)
    (retTargets : List ℕ)
    (hretTargets : retTargets = skel.mkRetTargets L.subBasePC ++ prol.mkRetTargets L.prolPC ++
      [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.preUnitPC R.handlePreP,
        relocCallDispPC L.resUnitPC R.resumeP, relocCallDispPC L.postUnitPC R.handlePostP,
        relocCallDispPC L.cdUnitPC R.chDoneP, relocCallDispPC L.finUnitPC R.finishP ]) :
    ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP (evalOracleRAM (spec := S₀) w RAMMacros.none
        (closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
          L.cBase L.prolPC L.entryPC L.initUnitPC L.subBasePC L.handleEntryPC L.preUnitPC L.preExitPC
          L.resEntryPC L.resUnitPC L.postCheckPC L.postUnitPC L.childHaltPC L.postZeroPC L.preZeroPC
          L.loadCDPC L.cdUnitPC L.loadFinPC L.finUnitPC L.initCallPC L.preCallPC L.resCallPC L.postCallPC
          L.cdCallPC L.finCallPC L.topHDonePC L.abortPC retTargets) false T_linked rc)
        (fun q => q.isRight = true) q_prim := by
  have g := L.ge14
  have hDispLen : queryDispatchLen .one = 6 := rfl
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w L.prolPC).length]
  have hTgt : ∀ t, 14 ≤ t → tgtOK t := fun _ ht => validCapTarget_ge .one ht
  have hRawTgt := hTgt _ (CE.hRawHubOff 14).1
  have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pF2 : isProtectedCapReg (sFuel2 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pMd : isProtectedCapReg (sMode (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have rBit : (!isProtectedCapReg (sBit (r_A := r_A) j)) = true := by rw [pBit]; rfl
  have hPostAllow : ProgAllowed CAllow r_A tgtOK
      (closeCoin2PostBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂
        L.cBase L.prolPC L.entryPC L.initUnitPC L.subBasePC L.handleEntryPC L.preUnitPC L.preExitPC
        L.resEntryPC L.resUnitPC L.postCheckPC L.postUnitPC L.childHaltPC L.postZeroPC L.preZeroPC
        L.loadCDPC L.cdUnitPC L.loadFinPC L.finUnitPC L.initCallPC L.preCallPC L.resCallPC L.postCallPC
        L.cdCallPC L.finCallPC L.topHDonePC L.abortPC retTargets) := by
    unfold closeCoin2PostBody; repeat' (with_reducible apply progAllowed_append)
    · exact primHubTailCode_progAllowed (r_A := r_A) hrChain _ _ 8 14 retTargets L.abortPC (validCapTarget_8 .one)
        (hTgt _ g.abort) (fun t ht _ => hTgt t ht) fun t ht =>
          hTgt t (topRetTargets_ge prol skel g.prol g.subBase (fun t' ht' => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
            rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl
            · exact le_trans g.initUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.initUnitPC R.initP).1
            · exact le_trans g.preUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.preUnitPC R.handlePreP).1
            · exact le_trans g.resUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.resUnitPC R.resumeP).1
            · exact le_trans g.postUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.postUnitPC R.handlePostP).1
            · exact le_trans g.cdUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.cdUnitPC R.chDoneP).1
            · exact le_trans g.finUnit (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.finUnitPC R.finishP).1) t (hretTargets ▸ ht))
    · exact prol.hProgAllowed L.prolPC L.entryPC 14 L.abortPC (hTgt _ g.entry)
        (fun _ _ => hTgt _ (Nat.le_add_right _ _)) (hTgt _ g.abort) (fun t ht _ => hTgt t (le_trans g.prol ht))
    · simp [ProgAllowed, InstrAllowed, pF1, pF2, pMd]
    · exact stageInCode_progAllowed w slotWords j.val (stageBank w j) (L.entryPC + 3) inMode (fun t ht _ => hTgt t (le_trans g.entry3 ht))
    · exact relocCallUnit_stage_progAllowed j hr₀ R.initP hTgt g.initUnit g.initCall (le_trans g.subBase (Nat.le_add_right _ _)) g.abort
    · exact skel.hProgAllowed L.subBasePC L.handleEntryPC L.childHaltPC (CE.AE.PE.midPrimHubPC 14) L.abortPC
        (hTgt _ g.handleEntry) (hTgt _ g.childHalt) (hTgt _ (CE.AE.PE.hMidHubOff 14).1) (hTgt _ g.abort)
        (fun t ht => hTgt t (le_trans g.subBase ht)) (fun t ht => hTgt t (le_trans (by decide) ht))
    · simp [ProgAllowed, InstrAllowed, pF1, hTgt L.postCheckPC g.postCheck, hTgt L.preZeroPC g.preZero]
    · exact loadGQAtStageBankCode_progAllowed w j (L.handleEntryPC + 3) (fun t ht _ => hTgt t (le_trans g.handleEntry3 ht))
    · exact relocCallUnit_stage_progAllowed j hr₀ R.handlePreP hTgt g.preUnit g.preCall g.preExit g.abort
    · exact preExitCode_progAllowed (r_A := r_A) w slotWords j L.preExitPC (L.subBasePC + skel.qRetOff) L.resEntryPC
        (hTgt _ (le_trans g.subBase (Nat.le_add_right _ _))) (hTgt _ g.resEntry) (fun t ht _ => hTgt t (le_trans g.preExit ht))
    · simp [ProgAllowed, InstrAllowed, pMd]
    · exact loadEmptyAtStageBankCode_progAllowed w j
    · exact relocCallUnit_stage_progAllowed j hr₀ R.resumeP hTgt g.resUnit g.resCall (le_trans g.subBase (Nat.le_add_right _ _)) g.abort
    · simp [ProgAllowed, InstrAllowed, pF2, hTgt L.postZeroPC g.postZero]
    · exact loadGQAtStageBankCode_progAllowed w j (L.postCheckPC + 2) (fun t ht _ => hTgt t (le_trans g.postCheck2 ht))
    · exact relocCallUnit_stage_progAllowed j hr₀ R.handlePostP hTgt g.postUnit g.postCall (le_trans g.subBase (Nat.le_add_right _ _)) g.abort
    · exact extractBoolBitCode_progAllowed (sBit j) L.childHaltPC rBit (hTgt _ (le_trans g.childHalt (Nat.le_add_right _ _)))
    · simp [ProgAllowed, InstrAllowed, pBit, hTgt L.loadFinPC g.loadFin, hTgt L.loadCDPC g.loadCD]
    · exact loadBoolForStageCode_progAllowed w j
    · exact relocCallUnit_stage_progAllowed j hr₀ R.chDoneP hTgt g.cdUnit g.cdCall g.loadFin g.abort
    · exact loadBoolForStageCode_progAllowed w j
    · exact relocCallUnit_stage_progAllowed j hr₀ R.finishP hTgt g.finUnit g.finCall g.topHDone g.abort
    all_goals first
      | exact coinQCallCode_progAllowed _ _ hRawTgt
      | exact canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords L.topHDonePC (hTgt _ (le_trans g.topHDone (Nat.le_add_right _ _)))
      | exact abortHaltCode_progAllowed w slotWords
  intro rc; unfold closeCoin2ProgBody
  exact singleHub_isQueryBoundP_one S₀ hw1 (by rw [bootPreBody_length, hDispLen]; exact le_trans (by decide) g.abortGe20)
    (bootPreBody_progAllowed w L.prolPC g.prol) hPostAllow false rc

private theorem closeCoin2Layout_instrBits
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (q_prim : ℕ) (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hProgLenSmall : 650 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (L : Coin2Layout)
    (hL : L = ⟨skel.numCallers + prol.numCallers, prol.codeLen, skel.codeLen, stageInCodeLen w inMode,
      stageUnitLen r_A j hr₀ R.initP, stageUnitLen r_A j hr₀ R.handlePreP,
      stageUnitLen r_A j hr₀ R.resumeP, stageUnitLen r_A j hr₀ R.handlePostP,
      stageUnitLen r_A j hr₀ R.chDoneP, stageUnitLen r_A j hr₀ R.finishP⟩)
    (retTargets : List ℕ)
    (hretTargets : retTargets = skel.mkRetTargets L.subBasePC ++ prol.mkRetTargets L.prolPC ++
      [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.preUnitPC R.handlePreP,
        relocCallDispPC L.resUnitPC R.resumeP, relocCallDispPC L.postUnitPC R.handlePostP,
        relocCallDispPC L.cdUnitPC R.chDoneP, relocCallDispPC L.finUnitPC R.finishP ]) :
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * (skel.numCallers + prol.numCallers)) + 60000
    ramProgramBits
      (closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
        L.cBase L.prolPC L.entryPC L.initUnitPC L.subBasePC L.handleEntryPC L.preUnitPC L.preExitPC
        L.resEntryPC L.resUnitPC L.postCheckPC L.postUnitPC L.childHaltPC L.postZeroPC L.preZeroPC
        L.loadCDPC L.cdUnitPC L.loadFinPC L.finUnitPC L.initCallPC L.preCallPC L.resCallPC L.postCallPC
        L.cdCallPC L.finCallPC L.topHDonePC L.abortPC retTargets) + (BitCodec.encode false).length ≤ D_linked := by
  intro D_linked; have hj8 := j.isLt
  obtain ⟨hProl, hEntry, hInitUnit, hSubBase, hHandleEntry, hPreUnit, hPreExit, hResEntry, hResUnit,
    hPostCheck, hPostUnit, hChildHalt, hPostZero, hPreZero, hLoadCD, hCDUnit, hLoadFin, hFinUnit,
    hInitCall, hPreCall, hResCall, hPostCall, hCDCall, hFinCall, hTopHDone, hAbort⟩ := L.pcEqs
  have hLF : L.cBase = skel.numCallers + prol.numCallers ∧ L.prolLen = prol.codeLen ∧
      L.skelLen = skel.codeLen ∧ L.stgInLen = stageInCodeLen w inMode ∧
      L.uInit = stageUnitLen r_A j hr₀ R.initP ∧ L.uPre = stageUnitLen r_A j hr₀ R.handlePreP ∧
      L.uRes = stageUnitLen r_A j hr₀ R.resumeP ∧ L.uPost = stageUnitLen r_A j hr₀ R.handlePostP ∧
      L.uCD = stageUnitLen r_A j hr₀ R.chDoneP ∧ L.uFin = stageUnitLen r_A j hr₀ R.finishP := by
    subst hL; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hcB, hpL, hsL, hsiL, hu0, hu1, hu2, hu3, hu4, hu5⟩ := hLF
  have hAllPC : L.abortPC + 15 < immCapC := by omega
  have b := L.ltCap hAllPC
  have hSubEntry : L.subBasePC + skel.entryOff < immCapC := lt_of_le_of_lt (Nat.add_le_add_left skel.hEntryOff _) (hsL ▸ b.subEnd)
  have hSubQRet : L.subBasePC + skel.qRetOff < immCapC := lt_of_le_of_lt (Nat.add_le_add_left skel.hQRetOff _) (hsL ▸ b.subEnd)
  have h2_64_imm : 2 ^ 64 ≤ immCapC := by unfold immCapC; decide
  have hMidSm : CE.AE.PE.midPrimHubPC 14 < immCapC := lt_of_lt_of_le (lt_of_le_of_lt (CE.AE.PE.hMidHubOff 14).2 (by decide)) h2_64_imm
  have hRawSm : CE.rawPrimHubPC 14 < immCapC := lt_of_lt_of_le (lt_of_le_of_lt (CE.hRawHubOff 14).2 (by decide)) h2_64_imm
  have hRetLen : retTargets.length = L.cBase + 6 := by rw [hretTargets]; simp [skel.hRetLen, prol.hRetLen, hcB]; omega
  have hCF : L.cBase + 6 < 2 ^ 64 := hcB.symm ▸ hCallersFit
  have hRetAllSm : ∀ t ∈ retTargets, t < immCapC := fun t ht =>
    topRetTargets_lt prol skel (hpL ▸ b.prolEnd) (hsL ▸ b.subEnd) (fun t' ht' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'; rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.initUnitPC R.initP).2 (hu0 ▸ b.initUnitEnd)
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.preUnitPC R.handlePreP).2 (hu1 ▸ b.preUnitEnd)
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.resUnitPC R.resumeP).2 (hu2 ▸ b.resUnitEnd)
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.postUnitPC R.handlePostP).2 (hu3 ▸ b.postUnitEnd)
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.cdUnitPC R.chDoneP).2 (hu4 ▸ b.cdUnitEnd)
      · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ L.finUnitPC R.finishP).2 (hu5 ▸ b.finUnitEnd))
      t (hretTargets ▸ ht)
  obtain ⟨p, hpDef⟩ : ∃ p, p = closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
      L.cBase L.prolPC L.entryPC L.initUnitPC L.subBasePC L.handleEntryPC L.preUnitPC L.preExitPC
      L.resEntryPC L.resUnitPC L.postCheckPC L.postUnitPC L.childHaltPC L.postZeroPC L.preZeroPC
      L.loadCDPC L.cdUnitPC L.loadFinPC L.finUnitPC L.initCallPC L.preCallPC L.resCallPC L.postCallPC
      L.cdCallPC L.finCallPC L.topHDonePC L.abortPC retTargets := ⟨_, rfl⟩
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have hpLen : p.length = L.abortPC + 3 := by
    rw [hpDef]; unfold closeCoin2ProgBody closeCoin2PostBody
    simp only [List.length_append, constBootHeader_length, bootPreBody_length, queryDispatchCode_length, hDispLen,
      primHubTailCode_length, hRetLen, prol.hCodeLen, stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen,
      loadGQAtStageBankCode_length, preExitCode_length, loadEmptyAtStageBankCode_length, extractBoolBitCode_length,
      loadBoolForStageCode_length, coinQCallCode_length, canonBoolHaltCode_length, abortHaltCode_length,
      List.length_cons, List.length_nil, Nat.add_zero]
    omega
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have rsF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsF2 : RegSmall (sFuel2 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsMd : RegSmall (sMode (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit (r_A := r_A) j) = true := regSmall_fR_chain _
  have sPfx := topPrefix_sum_le (q_prim := q_prim) (q_chal := 0) (prolPC := L.prolPC) (nextPC := L.entryPC)
    (afterDPC := 14) (abortPC := L.abortPC) (retTargets := retTargets) G_geom prol rfl (by decide)
    b.prol b.abort (hRetLen.symm ▸ hCF) hRetAllSm (hpL ▸ b.prolEnd10) b.entry
  have sIn := stageIn_with_consts_sum_le (r_A := r_A) (basePC := L.entryPC + 3) j G_geom inMode
    [ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0 ]
    (by simp [ProgSmallC, InstrSmallC, rsF1, rsF2, rsMd, S.hQFuel1Small, S.hQFuel2Small, c0]) (hsiL ▸ b.stgInEnd) S.hInSmall
  have sUInit := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.initP (unitPC := L.initUnitPC) (callPC := L.initCallPC) (exitPC := L.subBasePC + skel.entryOff) (abortPC := L.abortPC) (hu0 ▸ b.initUnitEnd) b.initCall hSubEntry b.abort
  have sSkel := skel.hInstrBits L.subBasePC L.handleEntryPC L.childHaltPC (CE.AE.PE.midPrimHubPC 14) L.abortPC (hsL ▸ b.subEnd10) b.handleEntry b.childHalt hMidSm b.abort
  have sHE := loadGQ_with_hdr_sum_le (r_A := r_A) (basePC := L.handleEntryPC + 3) j G_geom
    [ .branch (.eq (sMode j) regOne) L.postCheckPC, .branch (.eq (sFuel1 j) regZero) L.preZeroPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ]
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsF1, rsMd, b.postCheck, b.preZero]) b.handleEntry33
  have sUPre := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.handlePreP (unitPC := L.preUnitPC) (callPC := L.preCallPC) (exitPC := L.preExitPC) (abortPC := L.abortPC) (hu1 ▸ b.preUnitEnd) b.preCall b.preExit b.abort
  have sPEx := ramInstrBits_sum_le_of_progSmallC (preExitCode_progSmallC (r_A := r_A) j L.preExitPC (L.subBasePC + skel.qRetOff) L.resEntryPC G_geom b.preExit36 hSubQRet b.resEntry)
  have sRsE := ramInstrBits_sum_le_of_progSmallC (progSmallC_append (p₁ := [ .const (sMode (r_A := r_A) j) 1 ]) (p₂ := loadEmptyAtStageBankCode w j) (by simp [ProgSmallC, InstrSmallC, rsMd, c1]) (loadEmptyAtStageBankCode_progSmallC j G_geom))
  have sURes := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.resumeP (unitPC := L.resUnitPC) (callPC := L.resCallPC) (exitPC := L.subBasePC + skel.qRetOff) (abortPC := L.abortPC) (hu2 ▸ b.resUnitEnd) b.resCall hSubQRet b.abort
  have sPoC := loadGQ_with_hdr_sum_le (r_A := r_A) (basePC := L.postCheckPC + 2) j G_geom
    [ .branch (.eq (sFuel2 j) regZero) L.postZeroPC, .bin .sub (sFuel2 j) (sFuel2 j) regOne ]
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsF2, b.postZero]) b.postCheck32
  have sUPost := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.handlePostP (unitPC := L.postUnitPC) (callPC := L.postCallPC) (exitPC := L.subBasePC + skel.qRetOff) (abortPC := L.abortPC) (hu3 ▸ b.postUnitEnd) b.postCall hSubQRet b.abort
  have sCH := extractBool_with_tail_sum_le (r_A := r_A) (basePC := L.childHaltPC) j
    [ .branch (.eq (sMode j) regOne) L.loadFinPC, .jump L.loadCDPC, .const (sBit j) 0, .jump L.loadFinPC, .const (sBit j) 0 ]
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsMd, rsBit, b.loadFin, b.loadCD, c0]) b.childHalt6
  have sLB := ramInstrBits_sum_le_of_progSmallC (loadBoolForStageCode_progSmallC (r_A := r_A) j G_geom)
  have sUCD := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.chDoneP (unitPC := L.cdUnitPC) (callPC := L.cdCallPC) (exitPC := L.loadFinPC) (abortPC := L.abortPC) (hu4 ▸ b.cdUnitEnd) b.cdCall b.loadFin b.abort
  have sUFin := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.finishP (unitPC := L.finUnitPC) (callPC := L.finCallPC) (exitPC := L.topHDonePC) (abortPC := L.abortPC) (hu5 ▸ b.finUnitEnd) b.finCall b.topHDone b.abort
  have hCk := fun (k : ℕ) (hk : k ≤ 6) =>
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left hk L.cBase) hCF) h2_64_imm
  have sCalls : ((coinQCallCode (r_A := r_A) (L.cBase + 0) (CE.rawPrimHubPC 14) ++ coinQCallCode (L.cBase + 1) (CE.rawPrimHubPC 14) ++ coinQCallCode (L.cBase + 2) (CE.rawPrimHubPC 14) ++ coinQCallCode (L.cBase + 3) (CE.rawPrimHubPC 14) ++ coinQCallCode (L.cBase + 4) (CE.rawPrimHubPC 14) ++ coinQCallCode (L.cBase + 5) (CE.rawPrimHubPC 14)).map ramInstrBits).sum ≤ 500 * 12 := by
    have hA := coinQCalls3_sum_le (r_A := r_A) (c0 := L.cBase + 0) (c1 := L.cBase + 1) (c2 := L.cBase + 2) (rawPC := CE.rawPrimHubPC 14)
      (hCk 0 (by decide)) (hCk 1 (by decide)) (hCk 2 (by decide)) hRawSm
    have hB := coinQCalls3_sum_le (r_A := r_A) (c0 := L.cBase + 3) (c1 := L.cBase + 4) (c2 := L.cBase + 5) (rawPC := CE.rawPrimHubPC 14)
      (hCk 3 (by decide)) (hCk 4 (by decide)) (hCk 5 (by decide)) hRawSm
    simp only [List.map_append, List.sum_append] at hA hB ⊢; omega
  have sEnd := topEnd_sum_le (r_A := r_A) (topHDonePC := L.topHDonePC) G_geom b.topHDone8
  simp only [List.length_append, preExitCode_length, loadEmptyAtStageBankCode_length, loadBoolForStageCode_length,
    List.length_cons, List.length_nil] at sIn sHE sPEx sRsE sPoC sCH sLB
  have hMapSum : (p.map ramInstrBits).sum ≤
      500 * (462 + 2 * (L.cBase + 6)) + prol.instrBitsBound + 500 * (3 + stageInCodeLen w inMode) +
      (ramProgramBits R.initP + 10000 * R.initP.length + 1000) + skel.instrBitsBound +
      500 * 31 + (ramProgramBits R.handlePreP + 10000 * R.handlePreP.length + 1000) +
      500 * 34 + 500 * 3 + (ramProgramBits R.resumeP + 10000 * R.resumeP.length + 1000) +
      500 * 30 + (ramProgramBits R.handlePostP + 10000 * R.handlePostP.length + 1000) +
      500 * 10 + 500 * 4 + (ramProgramBits R.chDoneP + 10000 * R.chDoneP.length + 1000) +
      500 * 4 + (ramProgramBits R.finishP + 10000 * R.finishP.length + 1000) + 500 * 12 + 500 * 11 := by
    rw [hpDef]; unfold closeCoin2ProgBody closeCoin2PostBody
    simp only [List.map_append, List.sum_append, hDispLen] at sPfx sIn sHE sRsE sPoC sCH sCalls sEnd ⊢
    rw [hRetLen] at sPfx; omega
  rw [← hpDef]
  exact le_trans (ramProgramBits_linkRegs_le (hpLen.symm ▸ b.abort3) hMapSum)
    (by dsimp only [D_linked]; clear * - hcB; omega)

private def coin2ParentInv (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (qFuel₁ qFuel₂ : ℕ) (InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop) (o : Ctx)
    (st : Bool × ℕ × ℕ × RAMSnapshot R.r) (c : CCfg r_A) : Prop :=
  RAMDataFits w st.2.2.2.data ∧
  (if st.1 = false then
     st.2.1 ≤ qFuel₁ ∧ st.2.2.1 = qFuel₂ ∧ InvPre o st.2.1 st.2.2.2 ∧ c.data.regs (sMode j) = 0
   else
     st.2.2.1 ≤ qFuel₂ ∧ InvPost o st.2.2.1 st.2.2.2 ∧ c.data.regs (sMode j) = 1) ∧
  c.data.regs (sFuel1 j) = st.2.1 ∧ c.data.regs (sFuel2 j) = st.2.2.1 ∧
  (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = st.2.2.2.data.regs idx) ∧
  (∀ u < bankSz w, c.data.mem (stageBank w j + u) = st.2.2.2.data.mem u)

private def coin2ParentReserve {α : Type}
    (preStepBudget pauseTransBudget postStepBudget tailCDBudget : ℕ)
    (st : Bool × ℕ × ℕ × α) : ℕ :=
  if st.1 = false then
    st.2.1 * preStepBudget + pauseTransBudget + qFuel₂ * postStepBudget + tailCDBudget
  else
    st.2.2.1 * postStepBudget + tailCDBudget

private theorem coin2ParentInv_pres (InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop) (o : Ctx)
    {primCls : Fin 4} {st : Bool × ℕ × ℕ × RAMSnapshot R.r} {c₁ c₂ : CCfg r_A}
    (hInv : coin2ParentInv (w := w) j R hr₀ qFuel₁ qFuel₂ InvPre InvPost o st c₁)
    (hAbv : ∀ rg, IsSavedAbove primCls j.val rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMemAbv : ∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) :
    coin2ParentInv (w := w) j R hr₀ qFuel₁ qFuel₂ InvPre InvPost o st c₂ := by
  have hj8 := j.isLt; rcases hInv with ⟨hF, hMdI, hSF1, hSF2, hRg, hBm⟩
  refine ⟨hF, ?_, (hAbv (sFuel1 j) (isSavedAbove_sReg j (by omega) (by omega))).trans hSF1,
    (hAbv (sFuel2 j) (isSavedAbove_sReg j (by omega) (by omega))).trans hSF2,
    fun idx => (hAbv _ (isSavedAbove_embStage j hr₀ idx)).trans (hRg idx),
    fun u hu => (hMemAbv _ (isSavedMemAbove_stageBank j hu)).trans (hBm u hu)⟩
  have hMdEq := hAbv (sMode j) (isSavedAbove_sReg j (by omega) (by omega))
  cases hst : st.1 <;> simp only [hst, ↓reduceIte] at hMdI ⊢
  · exact ⟨hMdI.1, hMdI.2.1, hMdI.2.2.1, hMdEq.trans hMdI.2.2.2⟩
  · exact ⟨hMdI.1, hMdI.2.1, hMdEq.trans hMdI.2.2⟩

private structure Coin2ExecCtx (n_in nAns_in : ℕ) where
  L : Coin2Layout
  T_linked : ℕ
  qRetPC : ℕ
  retTargets : List ℕ
  p : CProg r_A
  hMode : ModeSpec .one S₀ w clsPredOne
  H_hub : HubCtx hrChain w T_linked L.abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) retTargets L.abortPC p
  hRetLen : retTargets.length = L.cBase + 6
  hCallersFit : L.cBase + 6 < 2 ^ 64
  hRet1 : retTargets[L.cBase + 1]'(by rw [hRetLen]; omega) = relocCallDispPC (L.handleEntryPC + 31) R.handlePreP
  hRet2 : retTargets[L.cBase + 2]'(by rw [hRetLen]; omega) = relocCallDispPC (L.resEntryPC + 3) R.resumeP
  hRet3 : retTargets[L.cBase + 3]'(by rw [hRetLen]; omega) = relocCallDispPC (L.postCheckPC + 30) R.handlePostP
  hRet4 : retTargets[L.cBase + 4]'(by rw [hRetLen]; omega) = relocCallDispPC (L.childHaltPC + 10 + 4) R.chDoneP
  hRet5 : retTargets[L.cBase + 5]'(by rw [hRetLen]; omega) = relocCallDispPC (L.loadFinPC + 4) R.finishP
  hPHEHdr : ProgAt p L.handleEntryPC [ .branch (.eq (sMode j) regOne) L.postCheckPC, .branch (.eq (sFuel1 j) regZero) (L.childHaltPC + 9), .bin .sub (sFuel1 j) (sFuel1 j) regOne ]
  hPHELoad : ProgAt p (L.handleEntryPC + 3) (loadGQAtStageBankCode w j (L.handleEntryPC + 3))
  hPUPre : ProgAt p (L.handleEntryPC + 31) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (L.handleEntryPC + 31) L.preCallPC L.preExitPC L.abortPC R.handlePreP)
  hPPEx : ProgAt p L.preExitPC (preExitCode w slotWords j L.preExitPC qRetPC L.resEntryPC)
  hPRsHdr : ProgAt p L.resEntryPC [ .const (sMode j) 1 ]
  hPLoadE : ProgAt p (L.resEntryPC + 1) (loadEmptyAtStageBankCode w j)
  hPURes : ProgAt p (L.resEntryPC + 3) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (L.resEntryPC + 3) L.resCallPC qRetPC L.abortPC R.resumeP)
  hPPoHdr : ProgAt p L.postCheckPC [ .branch (.eq (sFuel2 j) regZero) (L.childHaltPC + 7), .bin .sub (sFuel2 j) (sFuel2 j) regOne ]
  hPPoLoad : ProgAt p (L.postCheckPC + 2) (loadGQAtStageBankCode w j (L.postCheckPC + 2))
  hPUPost : ProgAt p (L.postCheckPC + 30) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (L.postCheckPC + 30) L.postCallPC qRetPC L.abortPC R.handlePostP)
  hPCHExt : ProgAt p L.childHaltPC (extractBoolBitCode (sBit j) L.childHaltPC)
  hPCHTail : ProgAt p (L.childHaltPC + 5) [ .branch (.eq (sMode j) regOne) L.loadFinPC, .jump (L.childHaltPC + 10), .const (sBit j) 0, .jump L.loadFinPC, .const (sBit j) 0 ]
  hPLBCD : ProgAt p (L.childHaltPC + 10) (loadBoolForStageCode w j)
  hPUCD : ProgAt p (L.childHaltPC + 10 + 4) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (L.childHaltPC + 10 + 4) L.cdCallPC L.loadFinPC L.abortPC R.chDoneP)
  hPLBFin : ProgAt p L.loadFinPC (loadBoolForStageCode w j)
  hPUFin : ProgAt p (L.loadFinPC + 4) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (L.loadFinPC + 4) L.finCallPC L.topHDonePC L.abortPC R.finishP)
  hPCall1 : ProgAt p L.preCallPC (coinQCallCode (L.cBase + 1) (CE.rawPrimHubPC 14))
  hPCall2 : ProgAt p L.resCallPC (coinQCallCode (L.cBase + 2) (CE.rawPrimHubPC 14))
  hPCall3 : ProgAt p L.postCallPC (coinQCallCode (L.cBase + 3) (CE.rawPrimHubPC 14))
  hPCall4 : ProgAt p L.cdCallPC (coinQCallCode (L.cBase + 4) (CE.rawPrimHubPC 14))
  hPCall5 : ProgAt p L.finCallPC (coinQCallCode (L.cBase + 5) (CE.rawPrimHubPC 14))
  hPHalt : ProgAt p L.topHDonePC (canonBoolHaltCode w slotWords L.topHDonePC)
  cPre : ℕ
  cRes : ℕ
  cPost : ℕ
  cCD : ℕ
  cFin : ℕ
  preStepBudget : ℕ
  postStepBudget : ℕ
  hPreSB_eq : preStepBudget = 21 * n_in + cPre + 11 * nAns_in + 45
  hPostSB_eq : postStepBudget = 21 * n_in + cPost + 20
  hcRes_eq : coinPhaseCost w (L.cBase + 5) R.tRes Q_res = cRes
  hcCD_eq : coinPhaseCost w (L.cBase + 5) R.tCD Q_cd = cCD
  hcFin_eq : coinPhaseCost w (L.cBase + 5) R.tFin Q_fin = cFin
  hCP_pre : ∀ gq, coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tPre R.tPreK ws.game gq) Q_pre ≤ cPre
  hCP_post : ∀ gq, coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tPost R.tPostK ws.game gq) Q_post ≤ cPost

local notation "C2Spec" =>
  Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
    G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
    InvPre InvPost InvFin

local notation "C2Ctx" =>
  Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) (CE := CE) (j := j) (R := R)
    (hr₀ := hr₀) (ws := ws) (Q_pre := Q_pre) (Q_res := Q_res) (Q_post := Q_post) (Q_cd := Q_cd)
    (Q_fin := Q_fin) n_in nAns_in

private abbrev Coin2Resume (X : C2Ctx)
    (ansG_in : G_in.Domain → ℕ) (InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop)
    (o : Ctx) (gq : G_in.Domain) (bRem : ℕ) (c_up : CCfg r_A)
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OCompAns S₀ bS₀ Bool) : Prop :=
  ∀ (ans : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a })
    (ansBits : List Bool) (st' : Bool × ℕ × ℕ × RAMSnapshot R.r) (cap0' cap1' qParent : ℕ)
    (cRet : CCfg r_A),
    BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ ansBits →
    ansBits.length ≤ ansG_in gq → GlobalStateInv w cRet →
    coin2ParentInv (w := w) j R hr₀ qFuel₁ qFuel₂ InvPre InvPost o st' cRet →
    cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' → cRet.pc = X.qRetPC →
    cRet.data.regs regALen = ansBits.length →
    unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
    (4 + j.val) * bankSz w ≤ cRet.data.regs regAPtr →
    (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * j.val) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
    (∀ rg, IsSavedBelow j.val rg → cRet.data.regs rg = c_up.data.regs rg) →
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → cRet.data.mem addr = c_up.data.mem addr) →
    cRet.time + bRem + coin2ParentReserve (qFuel₂ := qFuel₂) X.preStepBudget (10 + X.cRes) X.postStepBudget (25 + X.cCD + X.cFin) st' ≤ X.T_linked →
    cRet.queries = c_up.queries + qParent →
    CoupQB clsPredOne (TopRelNoQ w r_A X.T_linked)
      cap0' cap1' (SimExec S₀ bS₀ w X.p X.T_linked cRet) (K_after ans st')

private theorem Coin2ExecCtx.runFinHalt (S : C2Spec) (X : C2Ctx)
    (o : Ctx) {snap : RAMSnapshot R.r} (b : Bool) {cap0 cap1 : ℕ} (c_lf : CCfg r_A)
    (hFitsSn : RAMDataFits w snap.data) (hInvFin : InvFin o snap) (hG : GlobalStateInv w c_lf)
    (hpc : c_lf.pc = X.L.loadFinPC) (hC0 : c_lf.data.regs (capReg 0) = cap0)
    (hBit : c_lf.data.regs (sBit j) = if b then 1 else 0)
    (hRg : ∀ idx : Fin R.r, c_lf.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hBm : ∀ u < bankSz w, c_lf.data.mem (stageBank w j + u) = snap.data.mem u)
    (hT : c_lf.time + 4 + X.cFin + 10 ≤ X.T_linked) :
    CoupQB clsPredOne (TopRelNoQ w r_A X.T_linked) cap0 cap1
      (SimExec S₀ bS₀ w X.p X.T_linked c_lf)
      (SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap [b]) >>=
          fun (outBits, _) => pure (ws.cOut.decodeOut outBits))) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := G_geom.hw_lo; bound_solve
  obtain ⟨hFH, hFC, hFQ⟩ := S.hFin o snap hInvFin b; intro hB0 _
  exact coinFinAndHalt_exec_at15 CE S.hLawPrim j hr₀ R.finishP Q_fin ws.cOut.decodeOut S.hOutDec G_geom X.hMode
    (by rw [X.hRetLen]; omega) X.hRet5 X.H_hub
    (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.L.cBase + 5 < 2 ^ 64) hPow64)
    S.hSitesFin S.hTFinBank S.hwTFin X.hPLBFin X.hPUFin X.hPCall5 X.hPHalt b c_lf hFitsSn hFH hFC hFQ
    hG hpc hC0 hBit hRg hBm (by rw [X.hRetLen, show X.L.cBase + 6 - 1 = X.L.cBase + 5 by omega, X.hcFin_eq]; omega)
    hB0 (isQueryBoundP_false_cls1 _)

private theorem Coin2ExecCtx.runCDAndFin (S : C2Spec) (X : C2Ctx)
    (o : Ctx) {f₁ : ℕ} {snap : RAMSnapshot R.r} (b : Bool) {cap0 cap1 : ℕ} (c_cd : CCfg r_A)
    (hFitsSn : RAMDataFits w snap.data) (hInvPre : InvPre o f₁ snap) (hG : GlobalStateInv w c_cd)
    (hpc : c_cd.pc = X.L.childHaltPC + 10) (hC0 : c_cd.data.regs (capReg 0) = cap0)
    (hBit : c_cd.data.regs (sBit j) = if b then 1 else 0)
    (hRg : ∀ idx : Fin R.r, c_cd.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hBm : ∀ u < bankSz w, c_cd.data.mem (stageBank w j + u) = snap.data.mem u)
    (hT : c_cd.time + 4 + X.cCD + 4 + X.cFin + 10 ≤ X.T_linked) :
    CoupQB clsPredOne (TopRelNoQ w r_A X.T_linked) cap0 cap1
      (SimExec S₀ bS₀ w X.p X.T_linked c_cd)
      (SimAns S₀ bS₀
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD snap [b]) >>=
          fun (_, snap') => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap' [b]) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits))) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := G_geom.hw_lo; bound_solve
  obtain ⟨hCDH, hCDC, hCDQ⟩ := S.hCD o f₁ snap hInvPre b
  obtain ⟨c_cu, hExLC, hGCu, hpcCu, hMemInCu, _, _, htCu, hFrCu⟩ :=
    loadBoolForStageCode_exec (spec := S₀) (maxTime := X.T_linked) j G_geom X.hPLBCD snap b c_cd hpc hG hBit hBm (by omega)
  rw [hExLC, simulateQ_bind]; intro hB0 _
  exact coinPhase_exec CE S.hLawPrim j hr₀ R.chDoneP Q_cd G_geom X.hMode (by rw [X.hRetLen]; omega) X.hRet4 X.H_hub
    (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.L.cBase + 4 < 2 ^ 64) hPow64)
    S.hSitesCD S.hTCDBank S.hwTCD X.hPUCD X.hPCall4 (TopRelNoQ w r_A X.T_linked)
    (fun c => c.data.regs (sBit j) = if b then 1 else 0) (fun hB _ _ _ _ _ hEq => hEq.trans hB) (4 + X.cFin + 10)
    (fun x => SimAns S₀ bS₀
      (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin x.2 [b]) >>=
        fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
    (fun _ snap' _ c_lf hFitsSn' hInvF hGLf hBitLf hC0Lf _ _ hpcLf _ _ _ _ hRegsLf hMemLf hTimeLf =>
      X.runFinHalt S o b c_lf hFitsSn' hInvF hGLf hpcLf hC0Lf hBitLf hRegsLf hMemLf (by omega))
    hFitsSn hCDH hCDC hCDQ hGCu ((hFrCu (sBit j) (by linker_ne) (by linker_ne)).trans hBit)
    ((hFrCu (capReg 0) (by linker_ne) (by linker_ne)).trans hC0) hpcCu
    (fun idx => (hFrCu _ (by linker_ne) (by linker_ne)).trans (hRg idx)) hMemInCu
    (by rw [X.hRetLen, show X.L.cBase + 6 - 1 = X.L.cBase + 5 by omega, X.hcCD_eq]; omega)
    hB0 (isQueryBoundP_false_cls1 _)

private theorem closeCoin2_stepStage1_at15 (S : C2Spec) (X : C2Ctx)
    (o : Ctx) (gq : G_in.Domain) (f₁ f₂ : ℕ) (snap : RAMSnapshot R.r) (cap0_u cap1_u bRem : ℕ) (c_up : CCfg r_A)
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OCompAns S₀ bS₀ Bool)
    (hGQPred : qPredIn gq) (hGQLen : (BitCodec.encode gq).length ≤ n_in) (hGUp : GlobalStateInv w c_up)
    (hPInv : coin2ParentInv (w := w) j R hr₀ qFuel₁ qFuel₂ InvPre InvPost o (false, f₁, f₂, snap) c_up)
    (hC0Up : c_up.data.regs (capReg 0) = cap0_u) (hC1Up : c_up.data.regs (capReg 1) = cap1_u)
    (hpcUp : c_up.pc = X.L.handleEntryPC) (hOPUp : c_up.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOLUp : c_up.data.regs regOutLen = (BitCodec.encode gq).length)
    (hUnpUp : unpackWords w c_up.data.mem (upGQSlot w slotWords j.val) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hTimeUp : c_up.time + bRem + coin2ParentReserve (qFuel₂ := qFuel₂) X.preStepBudget (10 + X.cRes) X.postStepBudget (25 + X.cCD + X.cFin) (false, f₁, f₂, snap) ≤ X.T_linked)
    (hResume : Coin2Resume (qFuel₁ := qFuel₁) (qFuel₂ := qFuel₂) X ansG_in InvPre InvPost o gq bRem c_up K_after) :
    CoupQB clsPredOne (TopRelNoQ w r_A X.T_linked) cap0_u cap1_u
      (SimExec S₀ bS₀ w X.p X.T_linked c_up)
      (coin2StepG CE R ws ansG_in w gq (false, f₁, f₂, snap) K_after) := by
  have hj8 := j.isLt; have hSF := G_geom.hSlot_fit
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := G_geom.hw_lo; bound_solve
  rcases hPInv with ⟨hFitsSn, hMdI, hSF1Up, hSF2Up, hRgUp, hBmUp⟩
  dsimp only [coin2ParentReserve] at hMdI hSF1Up hSF2Up hRgUp hBmUp hTimeUp
  simp only [↓reduceIte] at hMdI hTimeUp
  rcases hMdI with ⟨hf1Le, hf2Eq, hInvSn, hMd0Up⟩; rw [hf2Eq] at hSF2Up ⊢
  let c_he0 := RAMCfg.mk (X.L.handleEntryPC + 1) c_up.data (c_up.time + 1) c_up.queries c_up.touched
  have hsM0 : ramExec (spec := S₀) w X.p X.T_linked c_up = ramExec (spec := S₀) w X.p X.T_linked c_he0 := by
    simpa [c_he0, hpcUp] using exec_branch_eq_false (spec := S₀) c_up (by rw [hpcUp]; exact X.hPHEHdr 0 (by simp))
      (by rw [hMd0Up, hGUp.hOne]; decide) (by omega)
  cases f₁ with
  | zero =>
      let c_pz := RAMCfg.mk (X.L.childHaltPC + 9) c_up.data (c_up.time + 2) c_up.queries c_up.touched
      let c_lcd := RAMCfg.mk (X.L.childHaltPC + 10) (c_pz.data.set (sBit j) 0) (c_pz.time + 1) c_pz.queries c_pz.touched
      have hsZ : ramExec (spec := S₀) w X.p X.T_linked c_he0 = ramExec (spec := S₀) w X.p X.T_linked c_pz :=
        exec_branch_eq_true c_he0 (X.hPHEHdr 1 (by simp)) (by change c_up.data.regs (sFuel1 j) = c_up.data.regs regZero; rw [hSF1Up, hGUp.hZero]) (by dsimp [c_he0]; omega)
      have hsB0 : ramExec (spec := S₀) w X.p X.T_linked c_pz = ramExec (spec := S₀) w X.p X.T_linked c_lcd :=
        exec_const c_pz (by dsimp only [c_pz]; exact X.hPCHTail 4 (by simp)) (Nat.two_pow_pos w) (by dsimp [c_pz]; omega)
      dsimp only [coin2StepG]; rw [hsM0, hsZ, hsB0]
      exact X.runCDAndFin S o false c_lcd
        hFitsSn hInvSn (globalStateInv_of_single_fR hGUp rfl rfl (Finset.Subset.refl _)) rfl
        ((set_regs_ne c_up.data (by linker_ne)).trans hC0Up) (set_regs_self c_up.data (sBit j) 0)
        (fun idx => (set_regs_ne c_up.data (by linker_ne)).trans (hRgUp idx)) hBmUp (by dsimp [c_lcd, c_pz]; omega)
  | succ fuel₁' =>
      have hSM : (fuel₁' + 1) * X.preStepBudget = fuel₁' * X.preStepBudget + X.preStepBudget := by nat_ring
      rw [hSM] at hTimeUp
      obtain ⟨hPrH, hPrC, hPrQ⟩ := S.hPre o fuel₁' snap hInvSn gq hGQLen hGQPred
      rw [S.hGameEnc gq] at hPrH hPrC hPrQ
      have hTStepLe := stepFuel_le_tStep w R.tPre R.tPreK ws.game gq
      dsimp only [coin2StepG]; rw [hsM0]; intro hB0 _; rw [S.hGameEnc gq] at hB0 ⊢
      refine (coin_decFuel_loadGQ_and_phase (postRes := bRem + (11 * nAns_in + 25 + (fuel₁' * X.preStepBudget + (10 + X.cRes) + qFuel₂ * X.postStepBudget + (25 + X.cCD + X.cFin)))) CE S.hLawPrim j hr₀ ⟨16 + 12 * j.val, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)
        R.handlePreP Q_pre G_geom X.hMode (by rw [X.hRetLen]; omega) X.hRet1 X.H_hub
        (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.L.cBase + 1 < 2 ^ 64) hPow64) S.hSitesPre (le_trans hTStepLe S.hTPreBank)
        (lt_of_le_of_lt (by bound_solve) S.hwTPre)
        (fun k hk => by simpa [sFuel1, Nat.add_assoc, Nat.add_comm 1 k] using X.hPHEHdr (k + 1) (by simp only [List.length_cons, List.length_nil] at hk ⊢; omega))
        (by simpa [Nat.add_assoc] using X.hPHELoad) (by simpa [Nat.add_assoc] using X.hPUPre) X.hPCall1 (TopRelNoQ w r_A X.T_linked)
        c_he0 (by have := S.hQFuel1Fit; unfold Fits at *; omega) hFitsSn hPrH hPrC hPrQ
        ⟨hGUp.hZero, hGUp.hOne, hGUp.hW, hGUp.hMemFits, hGUp.hTouched, hGUp.hCapsFit⟩ rfl hSF1Up hC0Up hC1Up hOPUp hOLUp hUnpUp
        (by have := S.hFitIn; unfold Fits at *; omega) (le_trans (wordsFor_mono w hGQLen) S.hSlotIn) hRgUp hBmUp
        (by have hCP := X.hCP_pre gq; have := X.hPreSB_eq; dsimp [c_he0]; omega)
        (fun (outBits, snap') => match outBits with
          | true :: _ => SimAns S₀ bS₀ (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.resumeP R.tRes snap' [])) >>=
              fun (respBits, snap₁) => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                K_after ⟨ws.game.decR gq respBits, hSh⟩ (true, fuel₁', qFuel₂, snap₁) else pure false
          | false :: respBits => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
              K_after ⟨ws.game.decR gq respBits, hSh⟩ (false, fuel₁', qFuel₂, snap') else pure false
          | [] => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq []) then
              K_after ⟨ws.game.decR gq [], hSh⟩ (false, fuel₁', qFuel₂, snap') else pure false)
        fun outBits snap' cap0_p c_pex hFits' hPostPre hGPex hRPex hMPex hF1Pex0 hF2Pex0 hMdPex0 hC0Pex hC1Pex hQLePex hpcPex
            ⟨hALPex, _⟩ hAPLoPex hAPHiPex hUnpPex hRegsPex hMemPex hTimePex => ?_) hB0 (isQueryBoundP_false_cls1 _)
      have hF1Pex : c_pex.data.regs (sFuel1 j) = fuel₁' := hF1Pex0.trans (set_regs_self c_up.data (sFuel1 j) fuel₁')
      have hF2Pex : c_pex.data.regs (sFuel2 j) = qFuel₂ := hF2Pex0.trans ((set_regs_ne c_up.data (by linker_ne)).trans hSF2Up)
      have hMdPex : c_pex.data.regs (sMode j) = 0 := hMdPex0.trans ((set_regs_ne c_up.data (by linker_ne)).trans hMd0Up)
      rcases outBits with _ | ⟨hd, tailB⟩
      · obtain ⟨hNilLen, hPairNil, hInv'⟩ := hPostPre
        have hPairNil' : BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ [] := by rw [List.append_nil]; exact hPairNil
        have hSh := shortAnsAt_of_pair_encode_append hNilLen hPairNil'
        let c_r0 := RAMCfg.mk X.qRetPC c_pex.data (c_pex.time + 1) c_pex.queries c_pex.touched
        have hsNil := preExitCode_exec_nil (spec := S₀) (maxTime := X.T_linked) j X.hPPEx c_pex hpcPex hGPex hALPex (by clear * - hTimePex; omega)
        simp only [hSh, ↓reduceDIte]; rw [hsNil]; intro hB0' _
        exact hResume ⟨ws.game.decR gq [], hSh⟩ [] (false, fuel₁', qFuel₂, snap') cap0_p cap1_u (c_pex.queries - c_up.queries) c_r0
          hPairNil' hNilLen ⟨hGPex.hZero, hGPex.hOne, hGPex.hW, hGPex.hMemFits, hGPex.hTouched, hGPex.hCapsFit⟩
          ⟨hFits', ⟨by clear * - hf1Le; dsimp only; omega, rfl, hInv', hMdPex⟩, hF1Pex, hF2Pex, hRegsPex, hMemPex⟩
          hC0Pex hC1Pex rfl hALPex (by simp [c_r0, unpackWords]) hAPLoPex
          (Or.inl (by change c_pex.data.regs regAPtr + wordsFor w ([] : List Bool).length ≤ 12 * bankSz w; rw [List.length_nil, wordsFor_zero]; have := stageBank_end (w := w) j; clear * - hAPHiPex this; omega))
          hRPex hMPex (by dsimp only [c_r0, coin2ParentReserve]; simp only [↓reduceIte]; clear * - hTimePex; omega)
          (by dsimp only [c_r0, c_he0] at hQLePex ⊢; clear * - hQLePex; omega) hB0' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u))
      · cases hd
        · obtain ⟨hRespLen, hPairF, hInv'⟩ := hPostPre
          have hRespN := le_trans hRespLen (S.hAnsInLe gq hGQLen)
          have hSh := shortAnsAt_of_pair_encode_append hRespLen hPairF
          obtain ⟨cRetF, hsFalse, hGRet, hpcRet, hAPRet, hALRet, hUnpRet, hMemRet, hqRet, htRet, hFrRet⟩ :=
            preExitCode_exec_false (spec := S₀) (maxTime := X.T_linked) j tailB G_geom X.hPPEx c_pex hpcPex hGPex hALPex
              (by have := S.hFitAnsIn1; unfold Fits at this ⊢; clear * - this hRespN; omega)
              (le_trans (wordsFor_mono w hRespN) S.hSlotAnsIn) hAPHiPex hUnpPex
              (by have := wordsFor_le_self w tailB.length; clear * - hTimePex hRespN this; omega)
          have hRawGe14 : 14 * bankSz w ≤ sRawQSlot w slotWords j := by unfold sRawQSlot slotBase; omega
          simp only [hSh, ↓reduceDIte]; rw [hsFalse]; intro hB0' _
          exact hResume ⟨ws.game.decR gq tailB, hSh⟩ tailB (false, fuel₁', qFuel₂, snap') cap0_p cap1_u (cRetF.queries - c_up.queries) cRetF
            hPairF hRespLen hGRet
            ⟨hFits', ⟨by clear * - hf1Le; dsimp only; omega, rfl, hInv', (hFrRet _ (by linker_not_mem)).trans hMdPex⟩,
             (hFrRet _ (by linker_not_mem)).trans hF1Pex, (hFrRet _ (by linker_not_mem)).trans hF2Pex,
             fun idx => (hFrRet _ (by linker_not_mem)).trans (hRegsPex idx),
             fun u hu => (hMemRet _ (Or.inl (by have := stageBank_add_lt_12 (w := w) j hu; clear * - this hRawGe14; omega))).trans (hMemPex u hu)⟩
            ((hFrRet _ (by linker_not_mem)).trans hC0Pex) ((hFrRet _ (by linker_not_mem)).trans hC1Pex) hpcRet hALRet (by rwa [hAPRet])
            (by rw [hAPRet]; have : (4 + j.val) * bankSz w ≤ 14 * bankSz w := (by bound_solve); clear * - this hRawGe14; omega)
            (Or.inr ⟨by rw [hAPRet]; rfl, by
              rw [hAPRet]; have hWS := le_trans (wordsFor_mono w hRespN) S.hSlotAnsIn
              have h32 : (4 + 3 * j.val + 1) * slotWords ≤ 32 * slotWords := by bound_solve
              unfold sRawQSlot slotBase; rw [Nat.add_mul, Nat.one_mul] at h32; clear * - hWS h32 hSF; omega⟩)
            (fun rg hB => (hFrRet rg (by linker_savedB_not_mem (by omega), hB)).trans (hRPex rg hB))
            (fun addr hM => (hMemRet addr (Or.inl (by
              have hLt := isSavedMemBelow_not_highSlot (by clear * - hj8; omega) hM; unfold sRawQSlot slotBase at hLt ⊢
              have : (3 + 3 * j.val) * slotWords ≤ (4 + 3 * j.val) * slotWords := by bound_solve
              clear * - hLt this; omega))).trans (hMPex addr hM))
            (by dsimp only [coin2ParentReserve]; simp only [↓reduceIte]; have := wordsFor_le_self w tailB.length; clear * - htRet hTimePex hRespN this; omega)
            (by dsimp only [c_he0] at hQLePex; clear * - hqRet hQLePex; omega) hB0' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u))
        · obtain ⟨hResH, hResC, hResQ⟩ := hPostPre; rw [S.hIn2Enc] at hResH hResC hResQ
          obtain ⟨c_re0, hsTrue, hGRe0, hpcRe0, hMemRe0, hqRe0, htRe0, hFrRe0⟩ :=
            preExitCode_exec_true (spec := S₀) (maxTime := X.T_linked) j tailB G_geom X.hPPEx c_pex hpcPex hGPex hALPex hAPHiPex hUnpPex (by clear * - hTimePex; omega)
          let c_re1 := RAMCfg.mk (X.L.resEntryPC + 1) (c_re0.data.set (sMode j) 1) (c_re0.time + 1) c_re0.queries c_re0.touched
          have hsMd1 : ramExec (spec := S₀) w X.p X.T_linked c_re0 = ramExec (spec := S₀) w X.p X.T_linked c_re1 := by
            simpa [c_re1, hpcRe0] using exec_const (spec := S₀) c_re0 (by rw [hpcRe0]; exact X.hPRsHdr 0 (by simp))
              (by unfold Fits; have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 64) hPow64; omega) (by clear * - htRe0 hTimePex; omega)
          obtain ⟨c_ru, hsLE, hGRu, hpcRu, hMemBankRu, hMemOutRu, hqRu, htRu, hFrRu⟩ :=
            loadEmptyAtStageBankCode_exec (spec := S₀) (maxTime := X.T_linked) j G_geom X.hPLoadE snap' c_re1 rfl
              (globalStateInv_of_single_fR hGRe0 rfl rfl (Finset.Subset.refl _))
              (fun u hu => by change c_re0.data.mem _ = _; rw [hMemRe0]; exact hMemPex u hu) (by dsimp [c_re1]; clear * - htRe0 hTimePex; omega)
          have hFrStep : ∀ rg : CReg r_A, rg ≠ regBank → rg ≠ sMode j → rg ≠ regTmp1 →
              c_ru.data.regs rg = c_pex.data.regs rg := fun rg h1 h2 h3 =>
            (hFrRu rg h1).trans ((set_regs_ne c_re0.data h2).trans (hFrRe0 rg h3))
          have hC1Ru : c_ru.data.regs (capReg 1) = cap1_u := (hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans hC1Pex
          rw [hsTrue, hsMd1, hsLE]; intro hB0R _
          refine (coinPhase_exec CE S.hLawPrim j hr₀ R.resumeP Q_res G_geom X.hMode (by rw [X.hRetLen]; omega) X.hRet2 X.H_hub
            (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.L.cBase + 2 < 2 ^ 64) hPow64) S.hSitesRes S.hTResBank S.hwTRes
            X.hPURes X.hPCall2 (TopRelNoQ w r_A X.T_linked)
            (CoinStageLocalInv w slotWords j c_up fuel₁' qFuel₂ 1) coinStageLocalInv_pres
            (bRem + (qFuel₂ * X.postStepBudget + (25 + X.cCD + X.cFin)))
            (fun (respBits, snap₁) => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                K_after ⟨ws.game.decR gq respBits, hSh⟩ (true, fuel₁', qFuel₂, snap₁) else pure false)
            (fun respBits snap₁ cap0_r c_rex hFits₁ ⟨hRespLen, hPairRes, hInv₁⟩ hGRex ⟨hRRex, hMRex, hF1Rex, hF2Rex, hMdRex⟩
                hC0Rex hC1Rex0 hQLeRex0 hpcRex ⟨hALRex, _⟩ hAPLoRex hAPHiRex hUnpRex hRegsRex hMemRex hTimeRex => by
              have hSh := shortAnsAt_of_pair_encode_append hRespLen hPairRes
              simp only [hSh, ↓reduceDIte]; intro hB0'' _
              exact hResume ⟨ws.game.decR gq respBits, hSh⟩ respBits (true, fuel₁', qFuel₂, snap₁) cap0_r cap1_u (c_rex.queries - c_up.queries) c_rex
                hPairRes hRespLen hGRex ⟨hFits₁, by simp only [Bool.true_eq_false, ↓reduceIte]; exact ⟨le_rfl, hInv₁, hMdRex⟩,
                  hF1Rex, hF2Rex, hRegsRex, hMemRex⟩ hC0Rex (hC1Rex0.trans hC1Ru) hpcRex hALRex hUnpRex hAPLoRex
                (Or.inl (le_trans hAPHiRex (stageBank_end j))) hRRex hMRex
                (by dsimp only [coin2ParentReserve]; simp only [Bool.true_eq_false, ↓reduceIte]; clear * - hTimeRex; omega)
                (by dsimp only [c_re1, c_he0] at hqRu hQLePex; clear * - hQLePex hqRe0 hqRu hQLeRex0; omega)
                hB0'' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u)))
            hFits' hResH hResC hResQ hGRu
            ⟨fun rg hB => (hFrStep rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_high_fR hB _ (by dsimp [sMode]; omega) (by dsimp [sMode]; omega))
                (isSavedBelow_ne_sys hB (by decide))).trans (hRPex rg hB),
             fun addr hM => (hMemOutRu addr (isSavedMemBelow_not_stageBank j le_rfl hM)).trans (by change c_re0.data.mem addr = _; rw [hMemRe0]; exact hMPex addr hM),
             (hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans hF1Pex,
             (hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans hF2Pex,
             (hFrRu _ (by linker_ne)).trans (set_regs_self c_re0.data (sMode j) 1)⟩
            ((hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans hC0Pex) hpcRu
            (fun idx => (hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans (hRegsPex idx)) hMemBankRu
            (by rw [X.hRetLen, show X.L.cBase + 6 - 1 = X.L.cBase + 5 by omega, X.hcRes_eq]; dsimp [c_re1] at htRu; clear * - htRu htRe0 hTimePex; omega))
            hB0R (isQueryBoundP_false_cls1 _)

private theorem closeCoin2_stepStage2_at15 (S : C2Spec) (X : C2Ctx)
    (o : Ctx) (gq : G_in.Domain) (f₁ f₂ : ℕ) (snap : RAMSnapshot R.r) (cap0_u cap1_u bRem : ℕ) (c_up : CCfg r_A)
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OCompAns S₀ bS₀ Bool)
    (hGQPred : qPredIn gq) (hGQLen : (BitCodec.encode gq).length ≤ n_in) (hGUp : GlobalStateInv w c_up)
    (hPInv : coin2ParentInv (w := w) j R hr₀ qFuel₁ qFuel₂ InvPre InvPost o (true, f₁, f₂, snap) c_up)
    (hC0Up : c_up.data.regs (capReg 0) = cap0_u) (hC1Up : c_up.data.regs (capReg 1) = cap1_u)
    (hpcUp : c_up.pc = X.L.handleEntryPC) (hOPUp : c_up.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOLUp : c_up.data.regs regOutLen = (BitCodec.encode gq).length)
    (hUnpUp : unpackWords w c_up.data.mem (upGQSlot w slotWords j.val) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hTimeUp : c_up.time + bRem + coin2ParentReserve (qFuel₂ := qFuel₂) X.preStepBudget (10 + X.cRes) X.postStepBudget (25 + X.cCD + X.cFin) (true, f₁, f₂, snap) ≤ X.T_linked)
    (hResume : Coin2Resume (qFuel₁ := qFuel₁) (qFuel₂ := qFuel₂) X ansG_in InvPre InvPost o gq bRem c_up K_after) :
    CoupQB clsPredOne (TopRelNoQ w r_A X.T_linked) cap0_u cap1_u
      (SimExec S₀ bS₀ w X.p X.T_linked c_up)
      (coin2StepG CE R ws ansG_in w gq (true, f₁, f₂, snap) K_after) := by
  have hj8 := j.isLt; have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := G_geom.hw_lo; bound_solve
  rcases hPInv with ⟨hFitsSn, hMdI, hSF1Up, hSF2Up, hRgUp, hBmUp⟩
  dsimp only [coin2ParentReserve] at hMdI hSF1Up hSF2Up hRgUp hBmUp hTimeUp
  simp only [Bool.true_eq_false, ↓reduceIte] at hMdI hTimeUp
  rcases hMdI with ⟨hf2Le, hInvSn, hMd1Up⟩
  let c_pc0 := RAMCfg.mk X.L.postCheckPC c_up.data (c_up.time + 1) c_up.queries c_up.touched
  have hsM1 : ramExec (spec := S₀) w X.p X.T_linked c_up = ramExec (spec := S₀) w X.p X.T_linked c_pc0 := by
    simpa [c_pc0, hpcUp] using exec_branch_eq_true (spec := S₀) c_up (by rw [hpcUp]; exact X.hPHEHdr 0 (by simp))
      (by rw [hMd1Up, hGUp.hOne]) (by omega)
  cases f₂ with
  | zero =>
      let c_pz2 := RAMCfg.mk (X.L.childHaltPC + 7) c_up.data (c_up.time + 2) c_up.queries c_up.touched
      let c_pz3 := RAMCfg.mk (X.L.childHaltPC + 7 + 1) (c_pz2.data.set (sBit j) 0) (c_pz2.time + 1) c_pz2.queries c_pz2.touched
      let c_lf := RAMCfg.mk X.L.loadFinPC c_pz3.data (c_pz3.time + 1) c_pz3.queries c_pz3.touched
      have hsZ2 : ramExec (spec := S₀) w X.p X.T_linked c_pc0 = ramExec (spec := S₀) w X.p X.T_linked c_pz2 :=
        exec_branch_eq_true c_pc0 (X.hPPoHdr 0 (by simp)) (by change c_up.data.regs (sFuel2 j) = c_up.data.regs regZero; rw [hSF2Up, hGUp.hZero]) (by dsimp [c_pc0]; omega)
      have hsB2 : ramExec (spec := S₀) w X.p X.T_linked c_pz2 = ramExec (spec := S₀) w X.p X.T_linked c_pz3 :=
        exec_const c_pz2 (by dsimp only [c_pz2]; exact X.hPCHTail 2 (by simp)) (Nat.two_pow_pos w) (by dsimp [c_pz2]; omega)
      have hsJ2 : ramExec (spec := S₀) w X.p X.T_linked c_pz3 = ramExec (spec := S₀) w X.p X.T_linked c_lf :=
        exec_jump c_pz3 (by dsimp only [c_pz3]; exact X.hPCHTail 3 (by simp)) (by dsimp [c_pz3, c_pz2]; omega)
      dsimp only [coin2StepG]; rw [hsM1, hsZ2, hsB2, hsJ2]
      exact X.runFinHalt S o false c_lf
        hFitsSn (S.hPostFin o 0 snap hInvSn) (globalStateInv_of_single_fR hGUp rfl rfl (Finset.Subset.refl _)) rfl
        ((set_regs_ne c_up.data (by linker_ne)).trans hC0Up) (set_regs_self c_up.data (sBit j) 0)
        (fun idx => (set_regs_ne c_up.data (by linker_ne)).trans (hRgUp idx)) hBmUp (by dsimp [c_lf, c_pz3, c_pz2]; omega)
  | succ fuel₂' =>
      have hSM : (fuel₂' + 1) * X.postStepBudget = fuel₂' * X.postStepBudget + X.postStepBudget := by nat_ring
      rw [hSM] at hTimeUp
      obtain ⟨hPoH, hPoC, hPoQ⟩ := S.hPost o fuel₂' snap hInvSn gq hGQLen hGQPred
      rw [S.hGameEnc gq] at hPoH hPoC hPoQ
      have hTStep2Le := stepFuel_le_tStep w R.tPost R.tPostK ws.game gq
      dsimp only [coin2StepG]; rw [hsM1]; intro hB0 _; rw [S.hGameEnc gq] at hB0 ⊢
      exact (coin_decFuel_loadGQ_and_phase (postRes := bRem + (fuel₂' * X.postStepBudget + (25 + X.cCD + X.cFin)) + 4) CE S.hLawPrim j hr₀ ⟨16 + 12 * j.val + 1, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)
        R.handlePostP Q_post G_geom X.hMode (by rw [X.hRetLen]; omega) X.hRet3 X.H_hub
        (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.L.cBase + 3 < 2 ^ 64) hPow64) S.hSitesPost (le_trans hTStep2Le S.hTPostBank)
        (lt_of_le_of_lt (by bound_solve) S.hwTPost) X.hPPoHdr X.hPPoLoad X.hPUPost X.hPCall3 (TopRelNoQ w r_A X.T_linked)
        c_pc0 (by have := S.hQFuel2Fit; unfold Fits at *; omega) hFitsSn hPoH hPoC hPoQ
        ⟨hGUp.hZero, hGUp.hOne, hGUp.hW, hGUp.hMemFits, hGUp.hTouched, hGUp.hCapsFit⟩ rfl hSF2Up hC0Up hC1Up hOPUp hOLUp hUnpUp
        (by have := S.hFitIn; unfold Fits at *; omega) (le_trans (wordsFor_mono w hGQLen) S.hSlotIn) hRgUp hBmUp
        (by have hCP := X.hCP_post gq; have := X.hPostSB_eq; dsimp [c_pc0]; omega)
        (fun (outBits, snap') => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq outBits) then
            K_after ⟨ws.game.decR gq outBits, hSh⟩ (true, f₁, fuel₂', snap') else pure false)
        (fun outBits snap' cap0_r c_ex hFits' ⟨hOutLen, hPairEnc, hInv'⟩ hGEx hREx hMEx hF1Ex0 hF2Ex0 hMdEx0 hC0Ex hC1Ex hQLeEx
            hpcEx ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
          have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
          have hF1Ex : c_ex.data.regs (sFuel1 j) = f₁ := hF1Ex0.trans ((set_regs_ne c_up.data (by linker_ne)).trans hSF1Up)
          have hF2Ex : c_ex.data.regs (sFuel2 j) = fuel₂' := hF2Ex0.trans (set_regs_self c_up.data (sFuel2 j) fuel₂')
          have hMdEx : c_ex.data.regs (sMode j) = 1 := hMdEx0.trans ((set_regs_ne c_up.data (by linker_ne)).trans hMd1Up)
          simp only [hSh, ↓reduceDIte]; intro hB0' _
          exact hResume ⟨ws.game.decR gq outBits, hSh⟩ outBits (true, f₁, fuel₂', snap') cap0_r cap1_u (c_ex.queries - c_up.queries) c_ex
            hPairEnc hOutLen hGEx ⟨hFits', by simp only [Bool.true_eq_false, ↓reduceIte]; exact ⟨by omega, hInv', hMdEx⟩,
              hF1Ex, hF2Ex, hRegsEx, hMemEx⟩ hC0Ex hC1Ex hpcEx hALEx hUnpEx hAPLoEx
            (Or.inl (le_trans hAPHiEx (stageBank_end j))) hREx hMEx
            (by dsimp only [coin2ParentReserve]; simp only [Bool.true_eq_false, ↓reduceIte]; clear * - hTimeEx; omega)
            (by dsimp only [c_pc0] at hQLeEx; clear * - hQLeEx; omega)
            hB0' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u)))) hB0 (isQueryBoundP_false_cls1 _)

private theorem closeCoin2_halt_at15 (S : C2Spec) (X : C2Ctx)
    (o : Ctx) (b : Bool) (st : Bool × ℕ × ℕ × RAMSnapshot R.r) (cap0_d cap1_d : ℕ) (c_done : CCfg r_A)
    (hGDone : GlobalStateInv w c_done) (hPInv : coin2ParentInv (w := w) j R hr₀ qFuel₁ qFuel₂ InvPre InvPost o st c_done)
    (hC0D : c_done.data.regs (capReg 0) = cap0_d) (hpcD : c_done.pc = X.L.childHaltPC)
    (hIcoD : ∀ x ∈ Finset.Ico (c_done.data.regs regAPtr) (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < (4 + j.val) * bankSz w)
    (hDecD : decodeOrDefault false (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b)
    (hTimeD : c_done.time + coin2ParentReserve (qFuel₂ := qFuel₂) X.preStepBudget (10 + X.cRes) X.postStepBudget (25 + X.cCD + X.cFin) st ≤ X.T_linked) :
    CoupQB clsPredOne (TopRelNoQ w r_A X.T_linked) cap0_d cap1_d
      (SimExec S₀ bS₀ w X.p X.T_linked c_done) (coin2KH CE R ws w b st) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  rcases st with ⟨inStage2, f₁, f₂, snap⟩; rcases hPInv with ⟨hFitsSn, hMdI, _, _, hRgD, hBmD⟩
  dsimp only at hFitsSn hMdI hRgD hBmD hTimeD ⊢
  obtain ⟨c_ext, hsExt, hpcExt, hBitExt, hFrExt, hMemExt, _, hTcZ, hTcSub, htExt⟩ :=
    extractBoolBitCode_exec (spec := S₀) (maxTime := X.T_linked) (regBit := sBit j) hw1
      (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
      X.hPCHExt c_done hpcD hGDone.hZero hGDone.hOne (by cases inStage2 <;> dsimp [coin2ParentReserve] at hTimeD <;> omega)
  rw [hDecD] at hBitExt
  have hGExt : GlobalStateInv w c_ext := globalStateInv_of_extractBool j G_geom hGDone hFrExt hMemExt hTcZ hTcSub hIcoD
  have hC0Ext : c_ext.data.regs (capReg 0) = cap0_d := (hFrExt _ (by linker_ne)).trans hC0D
  have hRgExt : ∀ idx : Fin R.r, c_ext.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx := fun idx => (hFrExt _ (by linker_ne)).trans (hRgD idx)
  have hBmExt : ∀ u < bankSz w, c_ext.data.mem (stageBank w j + u) = snap.data.mem u := fun u hu => by rw [hMemExt]; exact hBmD u hu
  cases inStage2
  · simp only [coin2ParentReserve, ↓reduceIte] at hMdI hTimeD; rcases hMdI with ⟨_, _, hInvSn, hMd0D⟩
    let c_ch6 := RAMCfg.mk (X.L.childHaltPC + 6) c_ext.data (c_ext.time + 1) c_ext.queries c_ext.touched
    let c_lcd := RAMCfg.mk (X.L.childHaltPC + 10) c_ch6.data (c_ch6.time + 1) c_ch6.queries c_ch6.touched
    have hsBrF : ramExec (spec := S₀) w X.p X.T_linked c_ext = ramExec (spec := S₀) w X.p X.T_linked c_ch6 := by
      simpa [c_ch6, hpcExt] using exec_branch_eq_false (spec := S₀) c_ext (by rw [hpcExt]; exact X.hPCHTail 0 (by simp))
        (by rw [hFrExt (sMode j) (by linker_ne), hMd0D, hGExt.hOne]; decide) (by omega)
    have hsJmpCD : ramExec (spec := S₀) w X.p X.T_linked c_ch6 = ramExec (spec := S₀) w X.p X.T_linked c_lcd :=
      exec_jump c_ch6 (X.hPCHTail 1 (by simp)) (by dsimp [c_ch6]; omega)
    dsimp only [coin2KH]; rw [hsExt, hsBrF, hsJmpCD]
    exact X.runCDAndFin S o b c_lcd hFitsSn hInvSn ⟨hGExt.hZero, hGExt.hOne, hGExt.hW, hGExt.hMemFits, hGExt.hTouched, hGExt.hCapsFit⟩ rfl
      hC0Ext hBitExt hRgExt hBmExt (by dsimp [c_lcd, c_ch6]; omega)
  · simp only [coin2ParentReserve, Bool.true_eq_false, ↓reduceIte] at hMdI hTimeD; rcases hMdI with ⟨_, hInvSn, hMd1D⟩
    let c_lf := RAMCfg.mk X.L.loadFinPC c_ext.data (c_ext.time + 1) c_ext.queries c_ext.touched
    have hsBrT : ramExec (spec := S₀) w X.p X.T_linked c_ext = ramExec (spec := S₀) w X.p X.T_linked c_lf := by
      simpa [c_lf, hpcExt] using exec_branch_eq_true (spec := S₀) c_ext (by rw [hpcExt]; exact X.hPCHTail 0 (by simp))
        (by rw [hFrExt (sMode j) (by linker_ne), hMd1D, hGExt.hOne]) (by omega)
    dsimp only [coin2KH]; rw [hsExt, hsBrT]
    exact X.runFinHalt S o b c_lf hFitsSn (S.hPostFin o f₂ snap hInvSn)
      ⟨hGExt.hZero, hGExt.hOne, hGExt.hW, hGExt.hMemFits, hGExt.hTouched, hGExt.hCapsFit⟩
      rfl hC0Ext hBitExt hRgExt hBmExt (by dsimp [c_lf]; omega)

end Coin2StepHelpers

theorem closeCoin2_prog_at15 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec G_in.Domain] [BitPair G_in]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) →
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o, (sub o).aInLen = 0)
    (hSubTime : ∀ o, (sub o).timeBudget ≤ prol.subTime o)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hProgLenSmall : 650 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (SimAns S₀ bS₀
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 5) R.tInit Q_init
    let cPre := coinPhaseCost w (cBase + 5) R.tPre Q_pre
    let cRes := coinPhaseCost w (cBase + 5) R.tRes Q_res
    let cPost := coinPhaseCost w (cBase + 5) R.tPost Q_post
    let cCD := coinPhaseCost w (cBase + 5) R.tCD Q_cd
    let cFin := coinPhaseCost w (cBase + 5) R.tFin Q_fin
    let preStepBudget := 21 * n_in + cPre + 11 * nAns_in + 45
    let postStepBudget := 21 * n_in + cPost + 20
    let T_linked := 8 + prol.totalBudget +
      (3 + stageInStepBound w inMode + cInit +
        qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget +
        25 + cCD + cFin + 20)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * cBase) + 60000
    let p := closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
    let g : (BitVec 256 × BitVec 256) → OComp S₀ Bool :=
      fun rc => evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
    ramProgramBits p + (BitCodec.encode false).length ≤ D_linked ∧
    (∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (g rc)
        (prol.comp rc >>= fun o =>
          ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc)
            qFuel₁ qFuel₂)) := by
  intro cBase cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked D_linked p₀ g₀
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := G_geom.hw_lo; bound_solve
  obtain ⟨L, hL⟩ : ∃ L : Coin2Layout, L = ⟨cBase, prol.codeLen, skel.codeLen, stageInCodeLen w inMode,
      stageUnitLen r_A j hr₀ R.initP, stageUnitLen r_A j hr₀ R.handlePreP, stageUnitLen r_A j hr₀ R.resumeP,
      stageUnitLen r_A j hr₀ R.handlePostP, stageUnitLen r_A j hr₀ R.chDoneP, stageUnitLen r_A j hr₀ R.finishP⟩ := ⟨_, rfl⟩
  have hLF : L.cBase = cBase ∧ L.prolLen = prol.codeLen ∧ L.skelLen = skel.codeLen ∧ L.stgInLen = stageInCodeLen w inMode ∧
      L.uInit = stageUnitLen r_A j hr₀ R.initP ∧ L.uPre = stageUnitLen r_A j hr₀ R.handlePreP ∧
      L.uRes = stageUnitLen r_A j hr₀ R.resumeP ∧ L.uPost = stageUnitLen r_A j hr₀ R.handlePostP ∧
      L.uCD = stageUnitLen r_A j hr₀ R.chDoneP ∧ L.uFin = stageUnitLen r_A j hr₀ R.finishP := by
    subst hL; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hcB, hpL, hsL, hsiL, huInit, huPre, huRes, huPost, huCD, huFin⟩ := hLF
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets L.subBasePC ++ prol.mkRetTargets L.prolPC ++
    [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.preUnitPC R.handlePreP, relocCallDispPC L.resUnitPC R.resumeP,
      relocCallDispPC L.postUnitPC R.handlePostP, relocCallDispPC L.cdUnitPC R.chDoneP, relocCallDispPC L.finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨p, hpDef⟩ : ∃ p, p = closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
      L.cBase L.prolPC L.entryPC L.initUnitPC L.subBasePC L.handleEntryPC L.preUnitPC L.preExitPC
      L.resEntryPC L.resUnitPC L.postCheckPC L.postUnitPC L.childHaltPC L.postZeroPC L.preZeroPC
      L.loadCDPC L.cdUnitPC L.loadFinPC L.finUnitPC L.initCallPC L.preCallPC L.resCallPC L.postCallPC
      L.cdCallPC L.finCallPC L.topHDonePC L.abortPC retTargets := ⟨_, rfl⟩
  have hSyn0 := closeCoin2Layout_queryBound CE j R hr₀ inMode qFuel₁ qFuel₂ hw1 prol skel q_prim T_linked L retTargets hretTargets
  have hDesc0 := closeCoin2Layout_instrBits prol skel S q_prim hCallersFit hProgLenSmall L hL retTargets hretTargets
  let g : (BitVec 256 × BitVec 256) → OComp S₀ Bool := fun rc => evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc
  have hSynOne : ∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim := fun rc => by dsimp only [g]; rw [hpDef]; exact hSyn0 rc
  have hDescLe : ramProgramBits p + (BitCodec.encode false).length ≤ D_linked := by rw [hpDef]; exact hDesc0
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have hRetLen : retTargets.length = L.cBase + 6 := by rw [hretTargets]; simp [skel.hRetLen, prol.hRetLen, hcB, cBase]; omega
  have hProgR := progAt_of_eq_zero (hpDef.trans (coin2_reassoc_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  obtain ⟨hPBoot, hR1⟩ := progAt_split_off 6 hProgR (by simp only [constBootHeader_length])
  obtain ⟨hPPre, hR2⟩ := progAt_split_off 8 hR1 (by simp only [bootPreBody_length])
  obtain ⟨hPDisp, hR3⟩ := progAt_split_off 14 hR2 (by simp only [queryDispatchCode_length, hDispLen])
  obtain ⟨hPTail, hR4⟩ := progAt_split_off L.prolPC hR3 (by simp only [primHubTailCode_length, hRetLen]; rfl)
  obtain ⟨hPProl, hR5⟩ := progAt_split_off L.entryPC hR4 (by simp only [prol.hCodeLen, ← hpL]; rfl)
  obtain ⟨hPFuelC, hR6⟩ := progAt_split_off (L.entryPC + 3) hR5 rfl
  obtain ⟨hPStgIn, hR7⟩ := progAt_split_off L.initUnitPC hR6 (by simp only [stageInCode_length, ← hsiL]; rfl)
  obtain ⟨hPUInit, hR8⟩ := progAt_split_off L.subBasePC hR7 (by simp only [relocCallUnit_stage_length, ← huInit]; rfl)
  obtain ⟨hPSkel, hR9⟩ := progAt_split_off L.handleEntryPC hR8 (by simp only [skel.hCodeLen, ← hsL]; rfl)
  obtain ⟨hPHEHdr, hR10⟩ := progAt_split_off (L.handleEntryPC + 3) hR9 rfl
  obtain ⟨hPHELoad, hR11⟩ := progAt_split_off L.preUnitPC hR10 (by simp only [loadGQAtStageBankCode_length]; rfl)
  obtain ⟨hPUPre, hR12⟩ := progAt_split_off L.preExitPC hR11 (by simp only [relocCallUnit_stage_length, ← huPre]; rfl)
  obtain ⟨hPPEx, hR13⟩ := progAt_split_off L.resEntryPC hR12 (by simp only [preExitCode_length]; rfl)
  obtain ⟨hPRsHdr, hR14⟩ := progAt_split_off (L.resEntryPC + 1) hR13 rfl
  obtain ⟨hPLoadE, hR15⟩ := progAt_split_off L.resUnitPC hR14 (by simp only [loadEmptyAtStageBankCode_length]; rfl)
  obtain ⟨hPURes, hR16⟩ := progAt_split_off L.postCheckPC hR15 (by simp only [relocCallUnit_stage_length, ← huRes]; rfl)
  obtain ⟨hPPoHdr, hR17⟩ := progAt_split_off (L.postCheckPC + 2) hR16 rfl
  obtain ⟨hPPoLoad, hR18⟩ := progAt_split_off L.postUnitPC hR17 (by simp only [loadGQAtStageBankCode_length]; rfl)
  obtain ⟨hPUPost, hR19⟩ := progAt_split_off L.childHaltPC hR18 (by simp only [relocCallUnit_stage_length, ← huPost]; rfl)
  obtain ⟨hPCHExt, hR20⟩ := progAt_split_off (L.childHaltPC + 5) hR19 (by simp only [extractBoolBitCode_length])
  obtain ⟨hPCHTail, hR21⟩ := progAt_split_off L.loadCDPC hR20 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hPLBCD, hR22⟩ := progAt_split_off L.cdUnitPC hR21 (by simp only [loadBoolForStageCode_length]; rfl)
  obtain ⟨hPUCD, hR23⟩ := progAt_split_off L.loadFinPC hR22 (by simp only [relocCallUnit_stage_length, ← huCD]; rfl)
  obtain ⟨hPLBFin, hR24⟩ := progAt_split_off L.finUnitPC hR23 (by simp only [loadBoolForStageCode_length]; rfl)
  obtain ⟨hPUFin, hR25⟩ := progAt_split_off L.initCallPC hR24 (by simp only [relocCallUnit_stage_length, ← huFin]; rfl)
  obtain ⟨hPCall0, hR26⟩ := progAt_split_off L.preCallPC hR25 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall1, hR27⟩ := progAt_split_off L.resCallPC hR26 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall2, hR28⟩ := progAt_split_off L.postCallPC hR27 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall3, hR29⟩ := progAt_split_off L.cdCallPC hR28 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall4, hR30⟩ := progAt_split_off L.finCallPC hR29 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall5, hR31⟩ := progAt_split_off L.topHDonePC hR30 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPHalt, _⟩ := progAt_split_off L.abortPC hR31 (by simp only [canonBoolHaltCode_length]; rfl)
  have hMode : ModeSpec .one S₀ w clsPredOne := modeSpec_one S₀ hw1
  have H_hub := mkTopHubCtx (T_linked := T_linked) G_geom (by decide) hPDisp hPTail
    (by rw [hRetLen, hcB]; dsimp only [cBase]; exact lt_of_lt_of_le hCallersFit hPow64)
  have hL12Len : (skel.mkRetTargets L.subBasePC ++ prol.mkRetTargets L.prolPC).length = L.cBase := by
    simp [skel.hRetLen, prol.hRetLen, hcB, cBase]
  have hRet0 : retTargets[L.cBase + 0]'(by rw [hRetLen]; omega) = relocCallDispPC L.initUnitPC R.initP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet1 : retTargets[L.cBase + 1]'(by rw [hRetLen]; omega) = relocCallDispPC L.preUnitPC R.handlePreP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet2 : retTargets[L.cBase + 2]'(by rw [hRetLen]; omega) = relocCallDispPC L.resUnitPC R.resumeP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet3 : retTargets[L.cBase + 3]'(by rw [hRetLen]; omega) = relocCallDispPC L.postUnitPC R.handlePostP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet4 : retTargets[L.cBase + 4]'(by rw [hRetLen]; omega) = relocCallDispPC L.cdUnitPC R.chDoneP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet5 : retTargets[L.cBase + 5]'(by rw [hRetLen]; omega) = relocCallDispPC L.finUnitPC R.finishP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  let f : (BitVec 256 × BitVec 256) → OComp S₀ Bool :=
    fun rc => prol.comp rc >>= fun o => ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂
  have hCB6 : L.cBase + 6 - 1 = L.cBase + 5 := by omega
  have hTL_eq : T_linked = 8 + prol.totalBudget + (3 + stageInStepBound w inMode + cInit + qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget + 25 + cCD + cFin + 20) := rfl
  have hPreSB_eq : preStepBudget = 21 * n_in + cPre + 11 * nAns_in + 45 := rfl
  have hPostSB_eq : postStepBudget = 21 * n_in + cPost + 20 := rfl
  have hcInit_eq : coinPhaseCost w (L.cBase + 5) R.tInit Q_init = cInit := by rw [hcB]
  have hcRes_eq : coinPhaseCost w (L.cBase + 5) R.tRes Q_res = cRes := by rw [hcB]
  have hcCD_eq : coinPhaseCost w (L.cBase + 5) R.tCD Q_cd = cCD := by rw [hcB]
  have hcFin_eq : coinPhaseCost w (L.cBase + 5) R.tFin Q_fin = cFin := by rw [hcB]
  have hCP_pre : ∀ gq, coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tPre R.tPreK ws.game gq) Q_pre ≤ cPre := fun gq => by
    have := stepFuel_le_tStep w R.tPre R.tPreK ws.game gq; rw [hRetLen, hCB6, hcB]
    dsimp [cPre, coinPhaseCost]; omega
  have hCP_post : ∀ gq, coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tPost R.tPostK ws.game gq) Q_post ≤ cPost := fun gq => by
    have := stepFuel_le_tStep w R.tPost R.tPostK ws.game gq; rw [hRetLen, hCB6, hcB]
    dsimp [cPost, coinPhaseCost]; omega
  have hMain : ∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀ (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (g rc) (f rc) := by
    clear_value cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked; clear D_linked hDescLe hDesc0
    intro rc
    let postRes := 3 + stageInStepBound w inMode + cInit + qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget + 25 + cCD + cFin + 20
    refine closeCoin_boot_prol_at15 (postRes := postRes)
      (postRets := [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.preUnitPC R.handlePreP,
        relocCallDispPC L.resUnitPC R.resumeP, relocCallDispPC L.postUnitPC R.handlePostP,
        relocCallDispPC L.cdUnitPC R.chDoneP, relocCallDispPC L.finUnitPC R.finishP ])
      j G_geom hNE hMode prol skel (hretTargets ▸ H_hub)
      hProlCaller hCallersFit hPBoot hPPre hPProl hFitQPrim (by rw [hTL_eq]) rc
      (fun o => ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂)
      (hSynOne rc) (hQBPrim rc)
      fun o cap0' c_ent hGEnt hInitB hpcEnt hC0Ent hC1Ent hSlot28 hTimeEnt => ?_
    obtain ⟨hNumEq, hRetEq, _, hEntEq, hQREq, hMkEq⟩ := hSkelMatch o; have hSubTB := hSubTime o
    let X : Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) (CE := CE) (j := j) (R := R) (hr₀ := hr₀) (ws := ws) (Q_pre := Q_pre) (Q_res := Q_res) (Q_post := Q_post) (Q_cd := Q_cd) (Q_fin := Q_fin) n_in nAns_in :=
      { L := L, T_linked := T_linked, qRetPC := L.subBasePC + (sub o).qRetOff,
        retTargets := retTargets, p := p, hMode := hMode, H_hub := H_hub, hRetLen := hRetLen, hCallersFit := hcB.symm ▸ hCallersFit,
        hRet1 := hRet1, hRet2 := hRet2, hRet3 := hRet3, hRet4 := hRet4, hRet5 := hRet5,
        hPHEHdr := hPHEHdr, hPHELoad := hPHELoad,
        hPUPre := hPUPre, hPPEx := hQREq ▸ hPPEx, hPRsHdr := hPRsHdr, hPLoadE := hPLoadE, hPURes := hQREq ▸ hPURes,
        hPPoHdr := hPPoHdr, hPPoLoad := hPPoLoad, hPUPost := hQREq ▸ hPUPost, hPCHExt := hPCHExt, hPCHTail := hPCHTail,
        hPLBCD := hPLBCD, hPUCD := hPUCD, hPLBFin := hPLBFin, hPUFin := hPUFin, hPCall1 := hPCall1,
        hPCall2 := hPCall2, hPCall3 := hPCall3, hPCall4 := hPCall4, hPCall5 := hPCall5, hPHalt := hPHalt,
        cPre := cPre, cRes := cRes, cPost := cPost, cCD := cCD, cFin := cFin,
        preStepBudget := preStepBudget, postStepBudget := postStepBudget, hPreSB_eq := hPreSB_eq, hPostSB_eq := hPostSB_eq,
        hcRes_eq := hcRes_eq, hcCD_eq := hcCD_eq, hcFin_eq := hcFin_eq, hCP_pre := hCP_pre, hCP_post := hCP_post }
    let bE3 : CProg r_A := [ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0 ]
    have hsE := ramExec_straight (spec := S₀) (w := w) (maxTime := T_linked) (is := bE3) hPFuelC hpcEnt
      ⟨S.hQFuel1Fit, S.hQFuel2Fit, Nat.two_pow_pos w, trivial⟩ (by dsimp [bE3, postRes] at hTimeEnt ⊢; omega)
    let c_e3 : CCfg r_A := ⟨L.entryPC + 3, straightData bE3 c_ent.data, c_ent.time + 3, c_ent.queries, c_ent.touched⟩
    have hsE' : ramExec (spec := S₀) w p T_linked c_ent = ramExec (spec := S₀) w p T_linked c_e3 := by simpa [c_e3, bE3, straightTouched] using hsE
    have hFrE3 : ∀ rg : CReg r_A, rg ∉ ([sFuel1 j, sFuel2 j, sMode j] : List _) → c_e3.data.regs rg = c_ent.data.regs rg :=
      fun rg hrg => straightData_regs_of_not_mem bE3 c_ent.data rg hrg
    have hMemE3 : c_e3.data.mem = c_ent.data.mem := straightData_mem_of_no_store bE3 c_ent.data rfl
    obtain ⟨hIH, hIC, hIQ⟩ := S.hInit o rc
    rw [hsE']; unfold ambCoinEval2; rw [simulateQ_bind]
    refine coin_stageIn_and_init_exec (postRes := (sub o).timeBudget + (qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget + (25 + cCD + cFin)))
      CE S.hLawPrim j hr₀ inMode R.initP Q_init G_geom hMode (by rw [hRetLen]; omega)
      hRet0 H_hub (lt_of_lt_of_le (by omega : L.cBase + 0 < 2 ^ 64) hPow64)
      S.hSitesInit S.hTInitBank S.hwTInit S.hInFits hPStgIn (hEntEq ▸ hPUInit) hPCall0 (by rw [← hsiL]; rfl) (S.hInitP0Pres o)
      (ws.cIn₁.encode (toIn o rc)) c_ent c_e3 hInitB
      (globalStateInv_of_mem_eq hGEnt hFrE3 (by linker_not_mem) (by linker_not_mem) (by linker_not_mem) (fun _ => by linker_not_mem) hMemE3 (Finset.Subset.refl _))
      rfl hMemE3 (fun rg hB => hFrE3 rg (by linker_savedB_not_mem (by have := j.isLt; omega), hB))
      (S.hInSpec o rc c_ent (initBelow_pred hInitB) hSlot28)
      ((hFrE3 _ (by linker_not_mem)).trans hC0Ent) ((hFrE3 _ (by linker_not_mem)).trans hC1Ent)
      (fun idx => (hFrE3 _ (by linker_not_mem)).trans
        (hInitB.2.2 (embStage j hr₀ idx) (by dsimp [embStage]; omega) (by have := idx.isLt; dsimp [embStage]; omega)))
      hIH hIC hIQ
      (by rw [hRetLen, hCB6, hcInit_eq]; dsimp [c_e3, postRes] at hTimeEnt ⊢; omega)
      (TopRelNoQ w r_A T_linked)
      (fun x => SimAns S₀ bS₀
        (ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD
          ws.game ws.cCh ws.cAOut ((sub o).comp (ws.cAIn.decodeOut x.1)) qFuel₁ x.2 >>=
          ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
      fun aBits snap₀ cap0_0 c_sub hFits₀ hInv₀ hGSub hInitBelowSub hF1 hF2 hMd hC0Sub hC1Sub hpcSub hRegsSub hMemSub hTimeSub => ?_
    have hQF1Sub : c_sub.data.regs (sFuel1 j) = qFuel₁ := hF1.trans (by dsimp only [c_e3, bE3, straightData]; linker_upd)
    have hQF2Sub : c_sub.data.regs (sFuel2 j) = qFuel₂ := hF2.trans (by dsimp only [c_e3, bE3, straightData]; linker_upd)
    have hMdSub : c_sub.data.regs (sMode j) = 0 := hMd.trans (by dsimp only [c_e3, bE3, straightData]; linker_upd)
    rw [Subsingleton.elim (ws.cAIn.decodeOut aBits) (),
      ← foldSub_coin2_eq S o ((sub o).comp ()) ((sub o).hShort ()) qFuel₁ snap₀ hInv₀, ← CE.hSimAmbEq]
    have H_sub : HubCtx hrChain w T_linked L.abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
        ((sub o).mkRetTargets L.subBasePC ++ (prol.mkRetTargets L.prolPC ++
          [ relocCallDispPC L.initUnitPC R.initP, relocCallDispPC L.preUnitPC R.handlePreP, relocCallDispPC L.resUnitPC R.resumeP,
            relocCallDispPC L.postUnitPC R.handlePostP, relocCallDispPC L.cdUnitPC R.chDoneP, relocCallDispPC L.finUnitPC R.finishP ])) L.abortPC p := by
      rw [hRetEq, ← List.append_assoc]; exact hretTargets ▸ H_hub
    refine (sub o).exec hMode H_sub
      (by rw [hNumEq, List.length_append, prol.hRetLen]; simp only [List.length_cons, List.length_nil]; exact lt_of_lt_of_le hCallersFit hPow64)
      (hMkEq.symm ▸ hPSkel) (TopRelNoQ w r_A T_linked)
      (coin2ParentReserve (qFuel₂ := qFuel₂) preStepBudget (10 + cRes) postStepBudget (25 + cCD + cFin))
      (coin2ParentInv j R hr₀ qFuel₁ qFuel₂ InvPre InvPost o) (coin2ParentInv_pres InvPre InvPost o)
      (coin2StepG CE R ws ansG_in w) (coin2KH CE R ws w)
      (fun gq st cap0_u cap1_u bRem _ c_up K_after hGQPred hGQLen hGUp hPInv hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp _ hResume => by
        rcases st with ⟨_ | _, f₁, f₂, snap⟩
        · exact closeCoin2_stepStage1_at15 S X o gq f₁ f₂ snap cap0_u cap1_u bRem c_up K_after
            hGQPred hGQLen hGUp hPInv hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp hResume
        · exact closeCoin2_stepStage2_at15 S X o gq f₁ f₂ snap cap0_u cap1_u bRem c_up K_after
            hGQPred hGQLen hGUp hPInv hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp hResume)
      (fun b st cap0_d cap1_d _ c_done hGDone hPInv hC0D _ hpcD _ hIcoD hDecD hTimeD _ =>
        closeCoin2_halt_at15 S X o b st cap0_d cap1_d c_done hGDone hPInv hC0D hpcD hIcoD hDecD hTimeD)
      () (false, qFuel₁, qFuel₂, snap₀) cap0_0 0 c_sub hGSub hInitBelowSub
      ⟨hFits₀, ⟨le_rfl, rfl, hInv₀, hMdSub⟩, hQF1Sub, hQF2Sub, hRegsSub, hMemSub⟩
      hC0Sub hC1Sub hpcSub (by rw [hSubAIn0 o]; rfl) (by dsimp [X, coin2ParentReserve] at hTimeSub ⊢; omega)
  have hpEq0 : p₀ = p := by rw [hpDef, hretTargets, hL]; rfl
  have hgEq0 : g₀ = g := by funext rc; dsimp only [g₀, g]; rw [hpEq0]
  rw [hpEq0, hgEq0]; exact ⟨hSynOne, hDescLe, hMain⟩

theorem closeCoin2 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec S₀.Domain] [BitPair S₀]
    [BitCodec G_in.Domain] [BitPair G_in]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) →
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o, (sub o).aInLen = 0)
    (hSubTime : ∀ o, (sub o).timeBudget ≤ prol.subTime o)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hProgLenSmall : 650 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (SimAns S₀ bS₀
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 5) R.tInit Q_init
    let cPre := coinPhaseCost w (cBase + 5) R.tPre Q_pre
    let cRes := coinPhaseCost w (cBase + 5) R.tRes Q_res
    let cPost := coinPhaseCost w (cBase + 5) R.tPost Q_post
    let cCD := coinPhaseCost w (cBase + 5) R.tCD Q_cd
    let cFin := coinPhaseCost w (cBase + 5) R.tFin Q_fin
    let preStepBudget := 21 * n_in + cPre + 11 * nAns_in + 45
    let postStepBudget := 21 * n_in + cPost + 20
    let T_linked := 8 + prol.totalBudget +
      (3 + stageInStepBound w inMode + cInit +
        qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget +
        25 + cCD + cFin + 20)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * cBase) + 60000
    ∃ g : (BitVec 256 × BitVec 256) → OComp S₀ Bool,
      (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀ T_linked q_prim D_linked g ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g rc)
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc)
              qFuel₁ qFuel₂) := by
  intro cBase cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked D_linked
  obtain ⟨hSynOne, hDesc, hMain⟩ :=
    closeCoin2_prog_at15 CE j G_geom hNE prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S q_prim
      hFitQPrim hCallersFit hProgLenSmall hQBPrim
  refine ⟨_, hSynOne,
    ⟨15 * bankSz w, linkRegs rChain r_A,
      closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim,
      false, hDesc, fun rc _ =>
        ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) (hMain rc).1, rfl⟩⟩,
    fun rc _ => (hMain rc).2⟩

end CoinDistinguisherCloser

/-! ## §5. Fuel / Budget Monotonicity, `ShortAnsNonemptyAt` Combinators, & Session Regime A/B Witnesses -/

/-- Weaken the `initP0` entry precondition of an `AdvSubWhere` (`initP' → initP`), keeping all code,
caller, and budget fields definitionally identical (`SubMatchesSkel` preserved!). -/
@[expose] def advSubWeakenInit {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitPair Prim]
    [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec G.Domain] [BitPair G]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG : G.Domain → ℕ} {n : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords depth : ℕ}
    {initP initP' : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hImp : ∀ {m r}, initP' m r → initP m r)
    (sub : AdvSubWhere (G := G) AE ansG n qPred aIn r_A w slotWords initP depth) :
    AdvSubWhere (G := G) AE ansG n qPred aIn r_A w slotWords initP' depth :=
  { sub with
    exec := fun hMode H hCF hP Rel pRes pInv hPP sG Kh hSG hEx a st c0 c1 c hG hInitB =>
      sub.exec hMode H hCF hP Rel pRes pInv hPP sG Kh hSG hEx a st c0 c1 c hG
        ⟨hImp hInitB.1, hInitB.2⟩ }

private theorem ramRunWithin_restrictAnsAt_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitPair W]
    {r w T T' Q S : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} (hT : T ≤ T') :
    ∀ {fuel f₁ f₂ : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansB memOK post fuel c → fuel ≤ f₁ → fuel ≤ f₂ →
      SimAns W ansB (ramRunWithin (spec := W) w RAMMacros.none p T' f₂ c) =
      SimAns W ansB (ramRunWithin (spec := W) w RAMMacros.none p T f₁ c)
  | 0, _, _, _, hH, _, _ => False.elim hH
  | _ + 1, 0, _, _, _, h1, _ => by omega
  | _ + 1, _, 0, _, _, _, h2 => by omega
  | fuel + 1, f₁' + 1, f₂' + 1, c, hH, h1, h2 => by
      dsimp only [ramRunWithin]
      rw [simulateQ_bind, simulateQ_bind, restrictAnsAt_ramStepWithin_eq_of_halts_le hH hT]
      refine bind_congr_of_mem_support _ fun st hst => ?_
      have hBranch := hH.2.2.2.2.2 st hst
      cases st with
      | fault => exact False.elim hBranch
      | halt _ _ => rfl
      | next c' => exact ramRunWithin_restrictAnsAt_eq_of_halts_le hT hBranch (by omega) (by omega)

private theorem ramRunPhase_restrictAnsAt_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitPair W]
    {r w T T' Q S : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansB memOK post snap bs) (hT : T ≤ T') :
    SimAns W ansB (ramRunPhase (spec := W) w RAMMacros.none p T' snap bs) =
    SimAns W ansB (ramRunPhase (spec := W) w RAMMacros.none p T snap bs) := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH; unfold ramRunPhase; rw [hLoad]
  exact ramRunWithin_restrictAnsAt_eq_of_halts_le hT hRun le_rfl hT

/-- **Fuel monotonicity of `evalRAMPhase` on halting runs:** when `p` halts within
`T` steps under `ansB` and `T ≤ T'`, `evalRAMPhase` at `T'` agrees **identically** with `evalRAMPhase`
at `T` under `simulateQ (restrictAnsAt ansB)`. -/
theorem evalRAMPhase_restrictAnsAt_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitPair W]
    {r w T T' Q S : ℕ} {p : RAMProgram r}
    {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansB memOK post snap bs)
    (hT : T ≤ T') :
    SimAns W ansB
      (evalRAMPhase (spec := W) w RAMMacros.none p T' snap bs) =
    SimAns W ansB
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) := by
  unfold evalRAMPhase
  rw [simulateQ_bind, simulateQ_bind, ramRunPhase_restrictAnsAt_eq_of_halts_le hH hT]

/-- Budget monotonicity of `TargetRAMWithin` in `(T, Q, D)` (no `ShortAnsNonemptyAt` needed!). -/
theorem targetRAMWithin_mono {ι : Type} {W : OracleSpec ι} {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec W.Domain] [BitPair W]
    {w n_in T T' Q Q' D D' : ℕ} {ansB : W.Domain → ℕ}
    {f : In → OComp W Out}
    (hTgt : TargetRAMWithin W w n_in ansB T Q D f)
    (hT : T ≤ T') (hQ : Q ≤ Q') (hD : D ≤ D') :
    TargetRAMWithin W w n_in ansB T' Q' D' f := by
  obtain ⟨Sp, r, p, dOut, hBits, hInputs⟩ := hTgt
  refine ⟨Sp, r, p, dOut, le_trans hBits hD, fun x hx => ?_⟩
  obtain ⟨hH, hEq⟩ := hInputs x hx
  refine ⟨ramPhaseHaltsStepAt_mono hH hT hQ le_rfl (fun _ h => h) (fun _ _ h => h), ?_⟩
  unfold eqOnAnsAt evalOracleRAM at hEq ⊢
  rw [simulateQ_bind, ramRunPhase_restrictAnsAt_eq_of_halts_le hH hT, ← simulateQ_bind]
  exact hEq

private theorem probComp_support_nonempty {α : Type} (m : ProbComp α) :
    (support m).Nonempty := by
  induction m using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind u mx ih =>
      obtain ⟨a, ha⟩ := ih ⟨0, Nat.zero_lt_succ u⟩
      exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨⟨0, Nat.zero_lt_succ u⟩, by simp, ha⟩⟩

/-- Any oracle with a `ProbComp` implementation whose supported answers satisfy `ShortAnsAt W ansB`
satisfies `ShortAnsNonemptyAt`. -/
theorem shortAnsNonemptyAt_of_answersFitAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitPair W]
    {ansB : W.Domain → ℕ} (impl : QueryImpl W ProbComp)
    (hFit : ∀ q (a : W.Range q), a ∈ support (impl q) → ShortAnsAt W ansB q a) :
    ShortAnsNonemptyAt W ansB := by
  intro q
  obtain ⟨a, ha⟩ := probComp_support_nonempty (impl q)
  exact ⟨a, hFit q a ha⟩

/-- `ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ)` holds for any `Pt` with
`(BitCodec.encode p).length ≤ 512` (and any `SessPrimBundle ℓ Pt`). -/
theorem shortAnsNonemptyAt_sessPrim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) :=
  shortAnsNonemptyAt_of_answersFitAt
    (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)
    (sessPrimImpl_shortAnsAt ℓ Pt hPt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)

/-- `ShortAnsNonemptyAt` lifts across `W₁ + W₂` under `ansBudgetSum b₁ b₂`. -/
theorem shortAnsNonemptyAt_sum {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitPair W₁]
    [BitCodec W₂.Domain] [BitPair W₂]
    {b₁ : W₁.Domain → ℕ} {b₂ : W₂.Domain → ℕ}
    (h₁ : ShortAnsNonemptyAt W₁ b₁) (h₂ : ShortAnsNonemptyAt W₂ b₂) :
    ShortAnsNonemptyAt (W₁ + W₂) (ansBudgetSum b₁ b₂)
  | .inl q₁ =>
      let ⟨a₁, ha₁⟩ := h₁ q₁
      ⟨a₁, (shortAnsAt_sum_inl_iff b₁ b₂ q₁ a₁).2 ha₁⟩
  | .inr q₂ =>
      let ⟨a₂, ha₂⟩ := h₂ q₂
      ⟨a₂, (shortAnsAt_sum_inr_iff b₁ b₂ q₂ a₂).2 ha₂⟩

/-- Predicate + budget monotonicity for `IsQueryBoundP` (`P₂ → P₁` and `n₁ ≤ n₂`). -/
theorem isQueryBoundP_mono_pred {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {P₁ P₂ : ι → Prop} [DecidablePred P₁] [DecidablePred P₂]
    {n₁ n₂ : ℕ}
    (h : IsQueryBoundP X P₁ n₁) (hP : ∀ i, P₂ i → P₁ i) (hn : n₁ ≤ n₂) :
    IsQueryBoundP X P₂ n₂ := by
  induction X using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨?_, fun u => ih u (h.2 u) ?_⟩
      · rcases h.1 with hnp | hpos
        · exact Or.inl (fun hp2 => hnp (hP i hp2))
        · exact Or.inr (by omega)
      · by_cases hp2 : P₂ i
        · have hp1 : P₁ i := hP i hp2
          simp only [hp2, hp1, ↓reduceIte]; omega
        · cond_solve!

/-- `ShortAnsNonemptyAt (WireGA ℓ) (wireAnsBudget ℓ)` witnessed directly by `none` (`1` bit). -/
theorem shortAnsNonemptyAt_wireGA (ℓ : ℕ) :
    ShortAnsNonemptyAt (WireGA ℓ) (wireAnsBudget ℓ)
  | .inl q =>
      ⟨(none : Option (List (BitVec 8) × BitVec 64)), by
        change (false :: (BitCodec.encode q ++ [false])).length ≤
          (false :: BitCodec.encode q).length +
            ((false :: BitCodec.encode q).length + 9 * ℓ + 2 ^ 18)
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega⟩
  | .inr q =>
      ⟨(none : Option _), by
        change (true :: (BitCodec.encode q ++ [false])).length ≤
          (true :: BitCodec.encode q).length +
            ((true :: BitCodec.encode q).length + 9 * ℓ + 2 ^ 18)
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega⟩

/-- Sigma-append decomposition for any single-oracle spec `Q →ₒ R`. -/
theorem sigma_singleOracle_append {Q R : Type} [BitCodec Q] [BitCodec R]
    (q : (Q →ₒ R).Domain) (a : (Q →ₒ R).Range q) :
    ∃ ansBits : List Bool,
      BitCodec.encode (⟨q, a⟩ : Σ q', (Q →ₒ R).Range q') = BitCodec.encode q ++ ansBits :=
  ⟨BitCodec.encode a, rfl⟩

/-- Sigma-append decomposition lifts across `W₁ + W₂`. -/
theorem sigma_sum_append {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitPair W₁]
    [BitCodec W₂.Domain] [BitPair W₂]
    (h₁ : ∀ (q : W₁.Domain) (a : W₁.Range q),
      ∃ bs, BitCodec.encode (⟨q, a⟩ : Σ q', W₁.Range q') = BitCodec.encode q ++ bs)
    (h₂ : ∀ (q : W₂.Domain) (a : W₂.Range q),
      ∃ bs, BitCodec.encode (⟨q, a⟩ : Σ q', W₂.Range q') = BitCodec.encode q ++ bs) :
    ∀ (wq : (W₁ + W₂).Domain) (a : (W₁ + W₂).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (W₁ + W₂).Range q') = BitCodec.encode wq ++ bs
  | .inl q₁, a₁ => by
      obtain ⟨bs, hbs⟩ := h₁ q₁ a₁
      refine ⟨bs, ?_⟩
      change false :: BitCodec.encode (⟨q₁, a₁⟩ : Σ q', W₁.Range q') =
        (false :: BitCodec.encode q₁) ++ bs
      rw [hbs]; rfl
  | .inr q₂, a₂ => by
      obtain ⟨bs, hbs⟩ := h₂ q₂ a₂
      refine ⟨bs, ?_⟩
      change true :: BitCodec.encode (⟨q₂, a₂⟩ : Σ q', W₂.Range q') =
        (true :: BitCodec.encode q₂) ++ bs
      rw [hbs]; rfl

/-- `LawfulBitCodec X25519Pt` (via `lawful_bitCodecPt` + `x25519DecT (x25519EncT p) = some p`). -/
theorem lawful_x25519Pt : LawfulBitCodec X25519Pt :=
  lawful_bitCodecPt x25519EncT x25519DecT lawful_publicKey
    (fun ⟨pk, h⟩ => by simp [x25519DecT, x25519EncT, h])

/-! ### Concrete Session Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section SessionWitnesses

/-- Session Regime A geometry (`w = 64`, `slotWords = 2 ^ 30`, `32 * 2 ^ 30 = 2 ^ 35 ≤ 2 ^ 60 = bankSz 64`,
giving `64 * 2 ^ 30 = 2 ^ 36` bits per slot `≫ n + sessionIOBound 1024 64 (2 ^ 20)`). -/
theorem bankGeom_session_regimeA : BankGeom 64 (2 ^ 30) where
  hw_lo := le_refl 64
  hw_hi := by decide
  hSlot_lo := by norm_num
  hSlot_fit := by unfold bankSz; norm_num

end SessionWitnesses

end Computational.Proofs.WordRAM.Link.BankedChainLinkers
