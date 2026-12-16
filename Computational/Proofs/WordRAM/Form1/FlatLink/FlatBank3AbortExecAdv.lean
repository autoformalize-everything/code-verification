/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 -- proof-setup: allow-public-import FB3AParams, FB3AGeom, SafeFrom, SixCaps, fb3aHonestW, fb3aObsInitComp, fb3aObsLiftImpl, fb3aObsFinComp, KindChainWithin, KindObsChain appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt, KindNoHkdfChain, NoMPrimHkdfFree appear in public signatures
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import ProofLib.Solvers

/-!
# Bank-0 Adversary Loop & Whole-Program Flat 2-Stage Simulation (`FlatBank3AbortExecAdv`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. `fb3aStepGlueA`, `advQRetSeg_abort_gt`, `compileQueryStub_detNonQuery`,
   `compileHaltStub_detNonQuery`, and `FB3AStage1Spec` (matching `CompiledCliHop1ForNative`).
2. `FB3AAdvRel`, `FB3AAdvStepOutcome`, and single-step classification `fb3aAdv_step` for Bank-0
   `compileAdvUnit`.
3. `fb3aAdvLoop_safe` (with per-kind `(rem : Fin K → ℕ)` split-aware time accounting and Catch-C
   early-abort safety) and `fb3aAdvLoop_deq` (with `Inv_honest` threading via `supportHonest`).
4. Whole-program `fb3aProg_safe` and `fb3aProg_obs_deq` composing `bootSeg → r2InitSeg →
   r1InitSeg → advSeg → advHaltSeg → r1FinSeg → r1HaltSeg → r2FinSeg → finalHaltSeg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep
  ShortAnsAt TransducerWireSpec ansBudgetSum decodeOrDefault evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramRunPhase
  ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append binTreeAux
  liftPred ramExec ramExec_det_halt ramExec_step ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt clsPredTwoSum
  fA fA_injective fR fR_injective fR_ne_fA linkRegs packBits_length packBits_mem_lt packBits_nil
  ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin regALen regAOut regAPtr regBank
  regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_congr unpackWords_length wordsFor_mono wordsFor_zero writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (np_ramRunHaltsAt_iff
  np_ramRunHaltsAt_of_phaseSupport restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel
  advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux compileAdvBodyAux
  compileAdvBodyAux_getElem compileAdvBodyAux_length compileAdvUnit compileHaltStub
  compileHaltStubs compileHaltStubs_length compileHaltStubs_progAt compileQueryStub
  compileQueryStubsAux compileQueryStubsAux_length compileQueryStubsAux_progAt
  le_two_pow_advDispFuel mapCond)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2
  relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage rChain regAdvSaveOut
  regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (KindNoHkdfChain KindNoHkdfLoop
  NoMPrimHkdfFree bhAnsBudgetTight deqOnAnsAt noMPrimHkdfFree_map_iff noMPrimHkdfFree_pure
  noMPrimHkdfFree_query_bind_iff ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (KindChainWithin KindLoopWithin
  KindObsChain KindObsLoop ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams
  fb3aAdvQSlot fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot fb3aSlot fbBhTot fbCapOn fbCapR1Mp fbCapR2Mp
  fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen relocR2DispPC relocR2Off
  relocR2Off_zero relocR2Unit)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_bin
  dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_const dnq_copy
  dnq_jump dnq_load dnq_store isDetRAMInstr relocDetCode relocDetCode_length_none relocDetStep_dnq
  straightCfgRun straightCfgRun_dnq_jump straightCfgStep straightRunOK straightRunOK_time
  straightStepOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (FB3ASysInv
  SafeFrom SafeFromP SixCaps abortSeg_safe_and_exec abortSeg_safe_and_exec_gen advHaltSeg_det
  advQRetSeg_det advQSeg_det binTreeAux_detNonQuery bootSeg_det decodeExecBool
  evalOracleRAM_eq_map_ramExec ramLoad_unit_empty ramRunHaltsAt_memOK ramRunHaltsAt_pc_lt
  ramRunHaltsAt_query_ans runRestrictedSixCaps runRestrictedSixCaps_map
  simulateQ_ramExec_rand')
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsState FB3AR2Rel
  IsR2PreservedReg advQuerySitesAux_length_le fb3aDeqS_bind_of_mem_support
  fb3aNone_not_mem_support_ramExec_of_halts fb3aObsFinComp fb3aObsHandleImpl fb3aObsInitComp
  fb3aR2Fin_roundtrip_obs fb3aR2Fin_roundtrip_safeP fb3aR2Phase_deq fb3aR2Phase_safeP
  fb3aRamCanonQueriesWhere_mono_ans fb3aRamMPrimCountAt_mono_ans
  fb3aRamMPrimWordsAt_mono_ans fb3aRamRunHaltsAt_mono_ans_mem fb3aRunPhaseCapMP fb3aSimMPrimShort
  fb3aSimulateQ_evalRAMPhase_eq_ramExec fb3aSimulateQ_restrictAnsAt_runPhaseCapMP
  fb3aSimulateQ_simMPrimShort fb3aSupport_runPhaseCapMP_subset fb3aSupport_runRestrictedSixCaps_fst)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (FB3AR1CallUnit FB3AR1Env
  FB3AR1Exit FB3AR1Rel FB3AR1RunSt IsR1PreservedReg fb3aHonestW fb3aObsLiftImpl
  fb3aObsLift_none_deq fb3aR1Phase_deq fb3aR1Phase_safe fb3aRamExec_query_raw fb3aRamExec_rand_raw
  fb3aStage1QBufOK fb3aStepGlueBh fb3aStepGlueR1Mp)

local notation:max "CReg " rA:arg => Fin (linkRegs rChain rA)
local notation:max "CCfg " rA:arg => RAMCfg (linkRegs rChain rA)
local notation:max "WBH " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + BhGA S ℓ
local notation:max "WKI " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "OComp " sp:arg => OracleComp (unifSpec + sp)
local notation:max "SimAns " sp:arg b:arg => simulateQ (restrictAnsAt (spec := sp) b)
local notation:max "AnsBH " ℓ:arg Pt:arg S:arg =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
local notation:max "AnsKI " ℓ:arg Pt:arg S:arg =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)
local notation:max "OCAnsKI " S:arg =>
  OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
local notation:max "DEqKI " S:arg =>
  DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
local notation:max "BitPair " S:arg => BitCodec (Sigma (OracleSpec.Range S))

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff

/-! ## §1. Stub Execution, Catch-C Early-Abort, & Arithmetic Helpers -/

local macro "fb3aAdv_reg_val" : tactic =>
  `(tactic| (
    simp only [FB3AParams.regs, linkRegs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, true_or, or_true,
      regZero, regOne, regW, regBank, regBankSz, regStage,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sFuel1, sSaveOut, sSaveRet, sSavePh, sSaveQLen,
      sBank, sBit, fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, embStage, fb3aJ0, fb3aJ1, rChain, fR, fA, sysReg,
      Fin.val_mk, Fin.val_zero, Fin.val_one]
    try omega))

private theorem adv_ne_of_val {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem adv_not_mem_of_val {n : ℕ} {a : Fin n} {xs : List (Fin n)}
    (h : a.val ∉ xs.map Fin.val) : a ∉ xs :=
  fun hm => h (List.mem_map.mpr ⟨a, hm, rfl⟩)

private theorem adv_upd_ne {n : ℕ} {f : Fin n → ℕ} {a b : Fin n} {v : ℕ} (h : b.val ≠ a.val) :
    Function.update f a v b = f b :=
  Function.update_of_ne (adv_ne_of_val h) v f

local macro "adv_upd" : tactic =>
  `(tactic| (repeat (first
    | rw [Function.update_self]
    | (rw [adv_upd_ne]; first | focus (fb3aAdv_reg_val; done) | (swap; focus (fb3aAdv_reg_val; done))))))

local macro "adv_ne" : tactic => `(tactic| exact adv_ne_of_val (by fb3aAdv_reg_val))
local macro "adv_nmem" : tactic => `(tactic| exact adv_not_mem_of_val (by fb3aAdv_reg_val))

/-- Next adversary configuration after receiving query answer `bits` in `query ptr len outR outLen`. -/
private abbrev advQueryNext {r_A : ℕ} (w : ℕ) (c_A : RAMCfg r_A)
    (ptr len outR outLen : Fin r_A) (bits : List Bool) : RAMCfg r_A :=
  let ws := packBits w bits
  let nw := wordsFor w (c_A.data.regs len)
  { pc := c_A.pc + 1
    data := ⟨Function.update c_A.data.regs outLen bits.length,
      writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
    time := c_A.time + 1 + nw + ws.length
    queries := c_A.queries + 1
    touched := c_A.touched ∪
      Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪
      Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }

section AdvHelpers

/-- Per-adversary-query glue budget (body jump + 5-step stub + `advQSeg` + `R₁` exit cushion +
`advQRetSeg` + `binTreeAux` return dispatch). -/
@[expose] def fb3aStepGlueA (n0 nAns0 w : ℕ) : ℕ :=
  42 * n0 + 21 * (n0 + nAns0) + 2 * w + 50

/-- Fast 1-step abort at `advQPC` when `sFuel1 fb3aJ0 = 0` (needs only `c.time + 1 ≤ maxTime`). -/
theorem advQSeg_abort_zero (P : FB3AParams) {maxTime : ℕ}
    (c : RAMCfg P.regs) (hpc : c.pc = P.advQPC) (hSys : FB3ASysInv P c.data)
    (hZero : c.data.regs (sFuel1 fb3aJ0) = 0) (hTime : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
      c_ab.pc = P.abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧
      c_ab.time = c.time + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hAdvQP, _⟩ := P.prog_segments
  unfold FB3AParams.advQSeg at hAdvQP
  have hp0 : P.prog[P.advQPC]? = some (.branch (.eq (sFuel1 fb3aJ0) regZero) P.abortPC) := by
    simpa using hAdvQP 0 (by simp)
  exact ⟨⟨P.abortPC, c.data, c.time + 1, c.queries, c.touched⟩,
    dnq_branch_eq_true c (by rw [hpc]; exact hp0) (by rw [hZero, hSys.1]) hTime,
    rfl, rfl, rfl, rfl⟩

/-- Fast 2-step abort at `advQRetPC` when `min P.nAns0 (2 ^ P.w - 1) < regALen`
(needs no `hDstBank`, `hFitTot`, or `21 * (qLen + outLen)` time budget). -/
private theorem advQRetSeg_abort_gt (P : FB3AParams) {maxTime : ℕ}
    (c : RAMCfg P.regs) (hpc : c.pc = P.advQRetPC) (hSys : FB3ASysInv P c.data)
    (hGt : min P.nAns0 (2 ^ P.w - 1) < c.data.regs regALen) (hTime : c.time + 2 ≤ maxTime) :
    ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
      c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧ c_ab.touched = c.touched ∧
      c_ab.time = c.time + 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hRetP, _⟩ := P.prog_segments
  unfold FB3AParams.advQRetSeg at hRetP
  obtain ⟨hHdrP, _⟩ := ProgAt.split_append (ProgAt.split_append hRetP).1
  have hFitMin : Fits P.w (min P.nAns0 (2 ^ P.w - 1)) := by
    unfold Fits; have := Nat.two_pow_pos P.w; omega
  let s1 : RAMCfg P.regs :=
    ⟨P.advQRetPC + 1, c.data.set regTmp1 (min P.nAns0 (2 ^ P.w - 1)),
     c.time + 1, c.queries, c.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by
    simpa [s1, hpc] using dnq_const c (by rw [hpc]; simpa using hHdrP 0 (by simp)) hFitMin (by omega)
  have hSys1 : FB3ASysInv P s1.data := hSys.set_of_not_sys regTmp1 _
    (by adv_ne) (by adv_ne) (by adv_ne) (by adv_ne) (by adv_ne) (by adv_ne)
  have hAL1 : s1.data.regs regALen = c.data.regs regALen := by dsimp [s1, RAMData.set]; adv_upd
  exact ⟨⟨P.abortPC, s1.data, s1.time + 1, s1.queries, s1.touched⟩,
    d0.trans (dnq_branch_lt_true s1 (by simpa using hHdrP 1 (by simp))
      (by rw [hAL1]; simpa [s1, RAMData.set] using hGt) (by dsimp [s1]; omega)),
    rfl, hSys1, rfl, rfl⟩

/-- Generalized 5-step execution of `compileQueryStub` for Bank-0 adversary `A`. -/
private theorem compileQueryStub_detNonQuery_gen {w r_A advQPC maxTime off k pc : ℕ}
    {prog : RAMProgram (linkRegs rChain r_A)} {ptr len outR outLen : Fin r_A}
    (hProg : ProgAt prog off (compileQueryStub (fA (r_R := rChain))
      regAPtr regALen regAOut regRetIdx advQPC k (pc, ptr, len, outR, outLen)))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = off) (hFitK : Fits w k)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A), DetNonQuery w prog maxTime c c' ∧ c'.pc = advQPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time = c.time + 5 ∧
      c'.data.regs regAPtr = c.data.regs (fA ptr) ∧ c'.data.regs regALen = c.data.regs (fA len) ∧
      c'.data.regs regAOut = c.data.regs (fA outR) ∧ c'.data.regs regRetIdx = k ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regAPtr → rg ≠ regALen → rg ≠ regAOut → rg ≠ regRetIdx →
        c'.data.regs rg = c.data.regs rg := by
  let pre : RAMProgram (linkRegs rChain r_A) :=
    [.copy regAPtr (fA ptr), .copy regALen (fA len), .copy regAOut (fA outR), .const regRetIdx k]
  have hOK : straightRunOK w pre c := ⟨trivial, trivial, trivial, hFitK, trivial⟩
  have d := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) pre c
    (by simpa [pre, compileQueryStub] using hProg) hpc (by dsimp [pre]; omega) hOK
  refine ⟨_, d, rfl, rfl, rfl, rfl, by dsimp only; rw [straightRunOK_time pre c hOK]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [pre, straightCfgRun, straightCfgStep, RAMData.set]
  · adv_upd
  · adv_upd
  · adv_upd
  · simp
  · intro rg h1 h2 h3 h4
    simp [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]

/-- Generalized 3-step execution of `compileHaltStub` for Bank-0 adversary `A`. -/
private theorem compileHaltStub_detNonQuery_gen {w r_A advHaltPC maxTime off pc : ℕ}
    {prog : RAMProgram (linkRegs rChain r_A)} {ptr len : Fin r_A}
    (hProg : ProgAt prog off (compileHaltStub (fA (r_R := rChain))
      regAPtr regALen advHaltPC (pc, ptr, len)))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = off) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A), DetNonQuery w prog maxTime c c' ∧ c'.pc = advHaltPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time = c.time + 3 ∧
      c'.data.regs regAPtr = c.data.regs (fA ptr) ∧ c'.data.regs regALen = c.data.regs (fA len) ∧
      ∀ rg : Fin (linkRegs rChain r_A), rg ≠ regAPtr → rg ≠ regALen →
        c'.data.regs rg = c.data.regs rg := by
  let pre : RAMProgram (linkRegs rChain r_A) := [.copy regAPtr (fA ptr), .copy regALen (fA len)]
  have hOK : straightRunOK w pre c := ⟨trivial, trivial, trivial⟩
  have d := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) pre c
    (by simpa [pre, compileHaltStub] using hProg) hpc (by dsimp [pre]; omega) hOK
  refine ⟨_, d, rfl, rfl, rfl, rfl, by dsimp only; rw [straightRunOK_time pre c hOK]; rfl, ?_, ?_, ?_⟩
  all_goals dsimp only [pre, straightCfgRun, straightCfgStep, RAMData.set]
  · adv_upd
  · adv_upd
  · intro rg h1 h2; simp [Function.update_of_ne h2, Function.update_of_ne h1]

/-- Decrementing one kind counter `rem k₀` by `1` reduces the weighted sum `∑ k, rem k * stepMax k`
by exactly `stepMax k₀`. -/
theorem fb3aSumUpdate_add {K : ℕ} (rem stepMax : Fin K → ℕ) (k₀ : Fin K) (hPos : 0 < rem k₀) :
    (∑ k : Fin K, Function.update rem k₀ (rem k₀ - 1) k * stepMax k) + stepMax k₀ =
      ∑ k : Fin K, rem k * stepMax k := by
  rw [← Finset.add_sum_erase _ (fun k => Function.update rem k₀ (rem k₀ - 1) k * stepMax k)
        (Finset.mem_univ k₀),
      ← Finset.add_sum_erase _ (fun k => rem k * stepMax k) (Finset.mem_univ k₀)]
  have hRest : ∑ k ∈ Finset.univ.erase k₀, Function.update rem k₀ (rem k₀ - 1) k * stepMax k =
      ∑ k ∈ Finset.univ.erase k₀, rem k * stepMax k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hRest, Function.update_self]
  have hMul : (rem k₀ - 1) * stepMax k₀ + stepMax k₀ = rem k₀ * stepMax k₀ := by
    cases h : rem k₀ with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  omega

/-- Transport `some (out, c') ∈ supportHonest H (ramExec ...)` to
`(out, ⟨c'.data, c'.touched⟩) ∈ supportHonest H (evalRAMPhase ...)` given `ramLoad = some c₀`. -/
theorem fb3aMem_supportHonest_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {H : (q : spec.Domain) → spec.Range q → Prop}
    {r w t : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ c' : RAMCfg r}
    {out : List Bool}
    (hLoad : ramLoad w snap bs = some c₀)
    (hMem : some (out, c') ∈ supportHonest H (ramExec (spec := spec) w p t c₀)) :
    (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot r)) ∈
      supportHonest H (evalRAMPhase (spec := spec) w RAMMacros.none p t snap bs) := by
  have hc0t : c₀.time = 0 := by
    simp only [ramLoad] at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalRAMPhase ramRunPhase
  rw [hLoad]
  dsimp only
  rw [ramRunWithin_eq_ramExec w p t t c₀ (by omega)]
  simp only [supportHonest, simulateQ_bind]
  supp_norm
  exact ⟨some (out, c'), hMem, by simp only [simulateQ_pure]; supp_solve⟩

/-- `ramLoad` on `BitCodec.encode () = []` always succeeds when `1 < 2 ^ w`, producing all-zero
registers and memory with `pc = 0`, `time = 0`, `queries = 0`, `touched = {0}`. -/
theorem fb3aRamLoad_unit_empty {r w : ℕ} (hw : 2 ≤ w) :
    ∃ c₀ : RAMCfg r, ramLoad w (RAMSnapshot.empty r) (BitCodec.encode ()) = some c₀ ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.touched = {0} ∧
      (∀ i : Fin r, c₀.data.regs i = 0) ∧ (∀ a : ℕ, c₀.data.mem a = 0) :=
  ramLoad_unit_empty hw

/-- `evalRAMPhase` with `ramLoad = some c₀` unfolds directly to `ramExec >>= ...`. -/
theorem fb3aEvalRAMPhase_eq_bind_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w t : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := spec) w RAMMacros.none p t snap bs =
      ramExec (spec := spec) w p t c₀ >>= fun o =>
        match o with
        | none => pure ([], RAMSnapshot.empty r)
        | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩) := by
  have hc0t : c₀.time = 0 := by
    simp only [ramLoad] at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalRAMPhase ramRunPhase
  rw [hLoad]; dsimp only; rw [ramRunWithin_eq_ramExec w p t t c₀ (by omega)]
  exact bind_congr fun o => by cases o <;> rfl

/-- Canonical boolean decoder for `Option (List Bool × RAMCfg r)` avoiding fresh `match` auxiliaries. -/
@[expose] def fb3aDecOptBool {r : ℕ} (dOut : Bool) : Option (List Bool × RAMCfg r) → Bool
  | none => dOut
  | some (out, _) => decodeOrDefault dOut out

/-- `evalOracleRAM` with `ramLoad = some c₀` unfolds directly to `fb3aDecOptBool dOut <$> ramExec`. -/
theorem fb3aEvalOracleRAM_eq_map_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w t : ℕ} {p : RAMProgram r} {dOut : Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode ()) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p dOut t () =
      fb3aDecOptBool dOut <$> ramExec (spec := spec) w p t c₀ := by
  rw [evalOracleRAM_eq_map_ramExec hLoad]
  congr 1

/-- `runRAMHandleLoop` at `pure` simplifies cleanly. -/
theorem fb3aRunRAMHandleLoop_pure {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r w : ℕ} {M : RAMMacros} {handleP : RAMProgram r} {tStep : G.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G} {cAOut : _root_.MainSecurity.WireCodec aOut}
    (b : aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (pure b) fuel snap =
      pure (b, snap) := rfl

/-- `runRAMHandleLoop` at `query (.inl u) >>= mx` commutes the uniform coin query outside. -/
theorem fb3aRunRAMHandleLoop_query_inl {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r w : ℕ} {M : RAMMacros} {handleP : RAMProgram r} {tStep : G.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G} {cAOut : _root_.MainSecurity.WireCodec aOut}
    (u : ℕ) (mx : Fin (u + 1) → OracleComp (unifSpec + G) aOut)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>= mx)
        fuel snap =
      (OracleSpec.query (spec := unifSpec + W_chal) (.inl u) : OracleComp (unifSpec + W_chal) _) >>=
        fun v => runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (mx v) fuel snap := by
  rfl

/-- `runRAMHandleLoop` at `query (.inr gq) >>= mx` with `fuel + 1` steps through `evalRAMPhase`. -/
theorem fb3aRunRAMHandleLoop_query_inr_succ {ιG ιW : Type} {G : OracleSpec ιG}
    {W_chal : OracleSpec ιW} {aOut : Type} [BitCodec W_chal.Domain]
    [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r w : ℕ} {M : RAMMacros} {handleP : RAMProgram r} {tStep : G.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G} {cAOut : _root_.MainSecurity.WireCodec aOut}
    (gq : G.Domain) (mx : G.Range gq → OracleComp (unifSpec + G) aOut)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        ((OracleSpec.query (spec := unifSpec + G) (.inr gq) : OracleComp (unifSpec + G) _) >>= mx)
        (fuel + 1) snap =
      evalRAMPhase (spec := W_chal) w M handleP (tStep gq) snap (game.encQ gq) >>= fun p =>
        runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
          (mx (game.decR gq p.1)) fuel p.2 := by
  rfl

end AdvHelpers

/-! ## §2. Stage-1 Spec Bundle, `FB3AAdvRel`, & Bank-0 Single-Step Simulation -/

section AdvStepSim

/-- Stage-1 transducer specification bundle matching `CompiledCliHop1ForNative` directly
(per-kind remaining counts `(rem : Fin K → ℕ)`, split-aware `stepMax`, `Inv_loop` on
`supportAnsAt`, and `Inv_honest` on `supportHonest (fb3aHonestW w S ℓ Pt)`). -/
structure FB3AStage1Spec {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitPair G_in]
    (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w n0 : ℕ) (ans0 : G_in.Domain → ℕ) (nIO qTot S_R1 : ℕ)
    (ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool)
    (R₁ : OracleRAMTransducer) where
  K : ℕ
  kindOf : G_in.Domain → Fin K
  counts : Fin K → ℕ
  stepMax : Fin K → ℕ
  qInit : ℕ
  qKind : Fin K → ℕ
  qFin : ℕ
  Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R₁.r → Prop
  Inv_honest : ℕ → (Fin K → ℕ) → RAMSnapshot R₁.r → Prop
  hEncQ : ∀ gq : G_in.Domain, ws₁.game.encQ gq = BitCodec.encode gq
  hInEnc : ws₁.cIn.encode () = []
  hAOutEnc : ∀ b : Bool, ws₁.cAOut.encode b = BitCodec.encode b
  hOutDec : ∀ bs, ws₁.cOut.decodeOut bs = decodeOrDefault false bs
  hStepLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n0 →
    stepFuel w R₁.tStep R₁.tStepK ws₁.game gq ≤ stepMax (kindOf gq)
  hInitHalts : ∀ o ∈ supportAnsAt (spec := WBH ℓ Pt S) (AnsBH ℓ Pt S)
      (ramRunPhase (spec := WBH ℓ Pt S) w RAMMacros.none R₁.initP R₁.tInit
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ())),
    ∃ out c, o = some (out, c) ∧ c.time ≤ R₁.tInit ∧ c.queries ≤ qInit ∧
      (∀ a ∈ c.touched, a < S_R1) ∧ Inv_loop qTot counts ⟨c.data, c.touched⟩
  hInitCanon : RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) w
    (fb3aStage1QBufOK (Pt := Pt) S ℓ nIO) R₁.initP R₁.tInit
    (AnsBH ℓ Pt S)
    (RAMSnapshot.empty R₁.r) (BitCodec.encode ())
  hHandle : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (gq : G_in.Domain),
    Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n0 →
    (∀ o ∈ supportAnsAt (spec := WBH ℓ Pt S) (AnsBH ℓ Pt S)
        (ramRunPhase (spec := WBH ℓ Pt S) w RAMMacros.none R₁.handleP
          (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (BitCodec.encode gq)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel w R₁.tStep R₁.tStepK ws₁.game gq ∧
        c.queries ≤ qKind (kindOf gq) ∧
        (∀ a ∈ c.touched, a < S_R1) ∧
        BitCodec.encode gq ++ out =
          BitCodec.encode (⟨gq, ws₁.game.decR gq out⟩ : Σ q', G_in.Range q') ∧
        out.length ≤ ans0 gq ∧
        Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1))
          ⟨c.data, c.touched⟩) ∧
    RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) w (fb3aStage1QBufOK (Pt := Pt) S ℓ nIO)
      R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq)
      (AnsBH ℓ Pt S) snap (BitCodec.encode gq)
  hFin : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
    Inv_loop qRem rem snap →
    (∀ o ∈ supportAnsAt (spec := WBH ℓ Pt S) (AnsBH ℓ Pt S)
        (ramRunPhase (spec := WBH ℓ Pt S) w RAMMacros.none R₁.finishP R₁.tFin
          snap (BitCodec.encode bOut)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ R₁.tFin ∧ c.queries ≤ qFin ∧
        (∀ a ∈ c.touched, a < S_R1) ∧ ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail)) ∧
    RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) w (fb3aStage1QBufOK (Pt := Pt) S ℓ nIO)
      R₁.finishP R₁.tFin (AnsBH ℓ Pt S)
      snap (BitCodec.encode bOut)
  hInitHonest : ∀ p₀ ∈ supportHonest (fb3aHonestW w S ℓ Pt)
      (evalRAMPhase (spec := WBH ℓ Pt S) w RAMMacros.none R₁.initP R₁.tInit
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ())),
    Inv_honest qTot counts p₀.2
  hHandleHonest : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (gq : G_in.Domain),
    Inv_honest (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n0 →
    ∀ p ∈ supportHonest (fb3aHonestW w S ℓ Pt)
        (evalRAMPhase (spec := WBH ℓ Pt S) w RAMMacros.none R₁.handleP
          (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (BitCodec.encode gq)),
      BitCodec.encode gq ++ p.1 =
        BitCodec.encode (⟨gq, ws₁.game.decR gq p.1⟩ : Σ q', G_in.Range q') ∧
      p.1.length ≤ ans0 gq ∧
      Inv_honest qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2

/-- Bank-0 adversary simulation invariant linking `(snap1, snap2, caps, fuel_bh, c0, c1, qFuel1, c_A)`
with the flat 3-bank host state `c_L`. -/
@[expose] def FB3AAdvRel (P : FB3AParams) (c_R1_mp : ℕ) (snap1 : RAMSnapshot P.R₁.r)
    (snap2 : RAMSnapshot P.R₂.r) (caps : SixCaps) (fuel_bh c0 c1 qFuel1 : ℕ)
    (c_A : RAMCfg P.r_A) (c_L : RAMCfg P.regs) : Prop :=
  FB3ASysInv P c_L.data ∧
  RAMDataFits P.w c_L.data ∧
  c_L.data.regs fbCapR1Mp = c_R1_mp ∧
  c_L.data.regs fbCapR2Mp = caps.1 ∧
  c_L.data.regs fbCapRo = caps.2.1 ∧
  c_L.data.regs fbCapSend = caps.2.2.1 ∧
  c_L.data.regs fbCapRecv = caps.2.2.2.1 ∧
  c_L.data.regs fbCapOn = caps.2.2.2.2.1 ∧
  c_L.data.regs fbCapTot = caps.2.2.2.2.2 ∧
  c_L.data.regs fbBhTot = fuel_bh ∧
  c_L.data.regs fbKindCnt0 = c0 ∧
  c_L.data.regs fbKindCnt1 = c1 ∧
  c_L.data.regs (sFuel1 fb3aJ0) = qFuel1 ∧
  (∀ i : Fin P.R₂.r, c_L.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (2 * bankSz P.w + u) = snap2.data.mem u) ∧
  (∀ i : Fin P.R₁.r, c_L.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = snap1.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (bankSz P.w + u) = snap1.data.mem u) ∧
  (∀ j : Fin P.r_A, c_L.data.regs (fA j) = c_A.data.regs j) ∧
  (∀ addr < bankSz P.w, c_L.data.mem addr = c_A.data.mem addr)

private abbrev FB3AAdvRel.fuel1 {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

private abbrev FB3AAdvRel.memR2 {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private abbrev FB3AAdvRel.memR1 {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private abbrev FB3AAdvRel.regA {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private abbrev FB3AAdvRel.memA {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem FB3AAdvRel.of_low_regs {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A c_A' : RAMCfg P.r_A} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L)
    (hK : ∀ rg : Fin P.regs, rg.val < 2198 → rg.val ∉ ([10, 11, 12, 13, 16] : List ℕ) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFits' : RAMDataFits P.w c_L'.data)
    (hMemOut : ∀ addr, bankSz P.w ≤ addr → c_L'.data.mem addr = c_L.data.mem addr)
    (hRegA : ∀ j : Fin P.r_A, c_L'.data.regs (fA j) = c_A'.data.regs j)
    (hMem0 : ∀ addr < bankSz P.w, c_L'.data.mem addr = c_A'.data.mem addr) :
    FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A' c_L' := by
  rcases hRel with ⟨hSys, _, hR1Mp, hR2Mp, hRo, hSd, hRc, hOn, hTot, hBh, hC0, hC1, hFuel,
    hEmb2, hMem2, hEmb1, hMem1, _, _⟩
  exact ⟨hSys.of_eq
      (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val))
      (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val))
      (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)),
    hFits',
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hR1Mp,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hR2Mp,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hRo,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hSd,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hRc,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hOn,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hTot,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hBh,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hC0,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hC1,
    (hK _ (by fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans hFuel,
    fun i => (hK _ (by have := i.isLt; have := P.hr₂; fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans (hEmb2 i),
    fun u hu => (hMemOut _ (by omega)).trans (hMem2 u hu),
    fun i => (hK _ (by have := i.isLt; have := P.hr₁; fb3aAdv_reg_val) (by fb3aAdv_reg_val)).trans (hEmb1 i),
    fun u hu => (hMemOut _ (by omega)).trans (hMem1 u hu),
    hRegA, hMem0⟩

private theorem FB3AAdvRel.toR1_of_keep {P : FB3AParams} {c_R1_mp : ℕ}
    {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 qFuel1 : ℕ} {c_A : RAMCfg P.r_A} {c_R1 : RAMCfg P.R₁.r}
    {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L)
    (hSys' : FB3ASysInv P c_L'.data) (hFits' : RAMDataFits P.w c_L'.data)
    (hKeep : ∀ rg : Fin P.regs, 62 ≤ rg.val → c_L'.data.regs rg = c_L.data.regs rg)
    (hMem2' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hc1r : c_R1.data.regs = snap1.data.regs)
    (hMem1' : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = c_R1.data.mem u) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L' := by
  rcases hRel with ⟨_, _, hR1Mp, hR2Mp, hRo, hSd, hRc, hOn, hTot, hBh, hC0, hC1, _,
    hEmb2, _, hEmb1, _, _, _⟩
  exact ⟨hSys', hFits',
    (hKeep _ (by fb3aAdv_reg_val)).trans hR1Mp, (hKeep _ (by fb3aAdv_reg_val)).trans hR2Mp,
    (hKeep _ (by fb3aAdv_reg_val)).trans hRo, (hKeep _ (by fb3aAdv_reg_val)).trans hSd,
    (hKeep _ (by fb3aAdv_reg_val)).trans hRc, (hKeep _ (by fb3aAdv_reg_val)).trans hOn,
    (hKeep _ (by fb3aAdv_reg_val)).trans hTot, (hKeep _ (by fb3aAdv_reg_val)).trans hBh,
    (hKeep _ (by fb3aAdv_reg_val)).trans hC0, (hKeep _ (by fb3aAdv_reg_val)).trans hC1,
    fun i => (hKeep _ (by fb3aAdv_reg_val)).trans (hEmb2 i), hMem2',
    fun i => (hKeep _ (by fb3aAdv_reg_val)).trans ((hEmb1 i).trans (congrFun hc1r i).symm),
    hMem1'⟩

private theorem FB3AAdvRel.of_r1 {P : FB3AParams} {c_R1_mp : ℕ}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (hFuel : c_L.data.regs (sFuel1 fb3aJ0) = qFuel1)
    (hRegA : ∀ j : Fin P.r_A, c_L.data.regs (fA j) = c_A.data.regs j)
    (hMem0 : ∀ addr < bankSz P.w, c_L.data.mem addr = c_A.data.mem addr) :
    FB3AAdvRel P c_R1_mp ⟨c_R1.data, c_R1.touched⟩ snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L := by
  rcases hRel with ⟨hSys, hFits, hR1Mp, hR2Mp, hRo, hSd, hRc, hOn, hTot, hBh, hC0, hC1,
    hEmb2, hMem2, hEmb1, hMem1⟩
  exact ⟨hSys, hFits, hR1Mp, hR2Mp, hRo, hSd, hRc, hOn, hTot, hBh, hC0, hC1, hFuel,
    hEmb2, hMem2, hEmb1, hMem1, hRegA, hMem0⟩

private theorem FB3AAdvRel.set_fA {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (hRel : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L)
    (d : Fin P.r_A) {v : ℕ} (hv : Fits P.w v)
    (c_A' : RAMCfg P.r_A) (c_L' : RAMCfg P.regs)
    (hdA : c_A'.data = c_A.data.set d v) (hdL : c_L'.data = c_L.data.set (fA d) v) :
    FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A' c_L' :=
  hRel.of_low_regs
    (fun rg hLo _ => by rw [hdL]; dsimp only [RAMData.set]; rw [Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val))])
    ⟨fun rg => by
      rw [hdL]; dsimp only [RAMData.set]; by_cases hEq : rg = fA d
      · subst hEq; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne hEq]; exact hRel.2.1.1 rg,
     by rw [hdL]; exact hRel.2.1.2⟩
    (fun _ _ => by rw [hdL]; rfl)
    (fun j => by
      rw [hdA, hdL]; dsimp only [RAMData.set]; by_cases hEq : j = d
      · subst hEq; simp
      · rw [Function.update_of_ne (fun h => hEq (fA_injective h)), Function.update_of_ne hEq]
        exact hRel.regA j)
    (fun addr haddr => by rw [hdA, hdL]; exact hRel.memA addr haddr)

/-- Parametric Bank-0 (`compileAdvUnit`) execution context shared by 2-stage (`FB3AParams`,
`advMemLim = bankSz w`) and 1-stage (`FlatModel1Params`, `advMemLim = 2 * bankSz w`) linkers. -/
structure Bank3AdvCtx where
  w : ℕ
  r_A : ℕ
  n0 : ℕ
  advMemLim : ℕ
  p_A : RAMProgram r_A
  prog : RAMProgram (linkRegs rChain r_A)
  advBasePC : ℕ
  advQPC : ℕ
  advHaltPC : ℕ
  advDispPC : ℕ
  abortPC : ℕ
  hw_lo : 64 ≤ w
  hMemLim_le : advMemLim ≤ 2 ^ w
  hAdvP : ProgAt prog advBasePC (compileAdvUnit (fA (r_R := rChain)) regAPtr regALen regAOut
    regRetIdx regTmp1 regSrcB advBasePC advQPC advHaltPC abortPC p_A)
  hDispEq : advDispPC = advDispBasePC advBasePC p_A
  hLenA : p_A.length < 2 ^ w

/-- Parametric single-step outcome for Bank-0 adversary `compileAdvUnit` (frame-polymorphic over
all non-`fA` registers outside `{10, 11, 12, 13, 16}` and all memory `≥ C.advMemLim`). -/
inductive Bank3AdvStepOutcome {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Bank3AdvCtx) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (ans0 : G_in.Domain → ℕ) (T_A Q_A S_A maxTime_L fuel : ℕ)
    (c_A : RAMCfg C.r_A) (c_L : CCfg C.r_A) : Prop where
  | detStep (c_A' : RAMCfg C.r_A) (c_L' : CCfg C.r_A)
      (hExecA : ramExec (spec := G_in) C.w C.p_A T_A c_A =
        ramExec (spec := G_in) C.w C.p_A T_A c_A')
      (hDNQ : DetNonQuery C.w C.prog maxTime_L c_L c_L')
      (hHalts' : ramRunHaltsAt G_in C.w C.p_A T_A Q_A S_A ans0
        (fun s => ∀ a ∈ s, a < C.advMemLim)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A')
      (hCanon' : ramCanonQueriesWhere G_in C.w
        (fun rawLen bs => rawLen ≤ C.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        C.p_A T_A ans0 fuel c_A')
      (hFitsA' : RAMDataFits C.w c_A'.data)
      (hFitsL' : RAMDataFits C.w c_L'.data)
      (hLowRegs : ∀ rg : CReg C.r_A, rg.val < 2198 → c_L'.data.regs rg = c_L.data.regs rg)
      (hRegsA' : ∀ j : Fin C.r_A, c_L'.data.regs (fA j) = c_A'.data.regs j)
      (hMemIn' : ∀ addr < C.advMemLim, c_L'.data.mem addr = c_A'.data.mem addr)
      (hMemOut' : ∀ addr, C.advMemLim ≤ addr → c_L'.data.mem addr = c_L.data.mem addr)
      (hpc' : c_L'.pc = C.advBasePC + c_A'.pc)
      (hTime' : c_L'.time = c_L.time + 1)
      (hTimeA : c_A'.time = c_A.time + 1 ∧ c_A'.time ≤ T_A)
      (hTouched : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 C.advMemLim)
  | randStep (d s : Fin C.r_A) (nextA : Fin (c_A.data.regs s + 1) → RAMCfg C.r_A)
      (nextL : Fin (c_A.data.regs s + 1) → CCfg C.r_A)
      (hpL : C.prog[c_L.pc]? = some (.rand (fA d) (fA s)))
      (hRegS : c_L.data.regs (fA s) = c_A.data.regs s)
      (hFitS : Fits C.w (c_A.data.regs s))
      (hTimeL : c_L.time + 1 ≤ maxTime_L)
      (hNextADef : ∀ v, nextA v = ⟨c_A.pc + 1, c_A.data.set d v.val,
        c_A.time + 1, c_A.queries, c_A.touched⟩)
      (hNextLDef : ∀ v, nextL v = ⟨c_L.pc + 1, c_L.data.set (fA d) v.val,
        c_L.time + 1, c_L.queries, c_L.touched⟩)
      (hExecA : ramExec (spec := G_in) C.w C.p_A T_A c_A =
        (OracleSpec.query (spec := unifSpec + G_in) (.inl (c_A.data.regs s)) :
          OComp G_in (Fin (c_A.data.regs s + 1))) >>= fun v =>
          ramExec (spec := G_in) C.w C.p_A T_A (nextA v))
      (hSimL : SimAns (WKI ℓ Pt S) ansB
          (ramExec (spec := WKI ℓ Pt S) C.w C.prog maxTime_L c_L) =
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S) ansB)
            (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S) ansB)
            (Fin (c_A.data.regs s + 1))) >>= fun v =>
          SimAns (WKI ℓ Pt S) ansB
            (ramExec (spec := WKI ℓ Pt S) C.w C.prog maxTime_L (nextL v)))
      (hBr : ∀ v, Fits C.w v.val ∧ ramRunHaltsAt G_in C.w C.p_A T_A Q_A S_A ans0
          (fun s => ∀ a ∈ s, a < C.advMemLim)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel (nextA v) ∧
        ramCanonQueriesWhere G_in C.w
          (fun rawLen bs => rawLen ≤ C.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
          C.p_A T_A ans0 fuel (nextA v) ∧
        RAMDataFits C.w (nextA v).data ∧
        (nextL v).pc = C.advBasePC + (nextA v).pc ∧
        (nextL v).time = c_L.time + 1 ∧
        ((nextA v).time = c_A.time + 1 ∧ (nextA v).time ≤ T_A) ∧
        (nextL v).touched ⊆ c_L.touched)
  | haltExit (out_A : List Bool) (y : Bool) (c_A_end : RAMCfg C.r_A) (c_h : CCfg C.r_A)
      (hExecA : ramExec (spec := G_in) C.w C.p_A T_A c_A = pure (some (out_A, c_A_end)))
      (hDecY : ∀ dOut : Bool, decodeOrDefault dOut out_A = y)
      (hDNQ : DetNonQuery C.w C.prog maxTime_L c_L c_h)
      (hpcH : c_h.pc = C.advHaltPC)
      (hFitsH : RAMDataFits C.w c_h.data)
      (hMemH : c_h.data.mem = c_L.data.mem)
      (hAEndData : c_A_end.data = c_A.data)
      (hFrH : ∀ rg : CReg C.r_A, rg ≠ regAPtr → rg ≠ regALen →
        c_h.data.regs rg = c_L.data.regs rg)
      (hOutEq : unpackWords C.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = out_A)
      (hAPtrLt : c_h.data.regs regAPtr < C.advMemLim)
      (hTimeH : c_h.time = c_L.time + 4)
      (hTouched : c_h.touched = c_L.touched)
  | queryExit (gq : G_in.Domain) (ptr len outR outLen : Fin C.r_A)
      (k : ℕ) (hk : k < (advQuerySitesAux 0 C.p_A).length)
      (c_q : CCfg C.r_A)
      (hpA : C.p_A[c_A.pc]? = some (.query ptr len outR outLen))
      (hpreA : c_A.time + (1 + wordsFor C.w (c_A.data.regs len)) ≤ T_A)
      (hFitsInA : Fits C.w (c_A.data.regs ptr + wordsFor C.w (c_A.data.regs len)))
      (hDecA : BitCodec.decode (α := G_in.Domain)
        (unpackWords C.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, []))
      (hGqLen : (BitCodec.encode gq).length ≤ C.n0)
      (hDNQ : DetNonQuery C.w C.prog maxTime_L c_L c_q)
      (hpcQ : c_q.pc = C.advQPC)
      (hFitsQ : RAMDataFits C.w c_q.data)
      (hMemQ : c_q.data.mem = c_L.data.mem)
      (hFrQ : ∀ rg : CReg C.r_A, rg ≠ regAPtr → rg ≠ regALen → rg ≠ regAOut → rg ≠ regRetIdx →
        c_q.data.regs rg = c_L.data.regs rg)
      (hUnpQ : unpackWords C.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        BitCodec.encode gq)
      (hLenQ : c_q.data.regs regALen = (BitCodec.encode gq).length)
      (hSrcBank : c_q.data.regs regAPtr + wordsFor C.w (c_q.data.regs regALen) ≤ C.advMemLim)
      (hAOutQ : c_q.data.regs regAOut = c_A.data.regs outR)
      (hRetQ : c_q.data.regs regRetIdx = k)
      (hTimeQ : c_q.time = c_L.time + 6)
      (hTouchedQ : c_q.touched = c_L.touched)
      (hRetAns : ∀ (ans : G_in.Range gq) (out_R : List Bool),
        BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q') =
          BitCodec.encode gq ++ out_R →
        out_R.length ≤ ans0 gq →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')
        let ws := packBits C.w bits
        let nw := wordsFor C.w (c_A.data.regs len)
        let c_A_next : RAMCfg C.r_A :=
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen bits.length,
              writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
            time := c_A.time + 1 + nw + ws.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
        Fits C.w bits.length ∧
        Fits C.w (c_A.data.regs outR + ws.length) ∧
        (c_A.time < c_A_next.time ∧ c_A_next.time ≤ T_A) ∧
        c_A.data.regs outR + wordsFor C.w ((BitCodec.encode gq).length + out_R.length) ≤ C.advMemLim ∧
        ramRunHaltsAt G_in C.w C.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < C.advMemLim)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A_next ∧
        ramCanonQueriesWhere G_in C.w
          (fun rawLen bs => rawLen ≤ C.n0 ∧ ∃ gq' : G_in.Domain, bs = BitCodec.encode gq')
          C.p_A T_A ans0 fuel c_A_next ∧
        RAMDataFits C.w c_A_next.data ∧
        ∀ (c_disp : CCfg C.r_A), c_disp.pc = C.advDispPC → RAMDataFits C.w c_disp.data →
          c_disp.data.regs regRetIdx = k →
          c_disp.data.regs regSrcB = bits.length →
          (∀ j : Fin C.r_A, c_disp.data.regs (fA j) = c_A.data.regs j) →
          c_disp.time + (2 * C.w + 2) ≤ maxTime_L →
          ∃ c_n : CCfg C.r_A, DetNonQuery C.w C.prog maxTime_L c_disp c_n ∧
            c_n.pc = C.advBasePC + c_A_next.pc ∧
            RAMDataFits C.w c_n.data ∧
            c_n.data.mem = c_disp.data.mem ∧
            (∀ rg : CReg C.r_A, rg.val < 2198 → rg.val ≠ 16 →
              c_n.data.regs rg = c_disp.data.regs rg) ∧
            (∀ j : Fin C.r_A, c_n.data.regs (fA j) = c_A_next.data.regs j) ∧
            c_n.touched = c_disp.touched ∧
            c_n.time ≤ c_disp.time + (2 * C.w + 2))

private theorem bank3Adv_step_query {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Bank3AdvCtx) (ansB : (WKI ℓ Pt S).Domain → ℕ) (ans0 : G_in.Domain → ℕ)
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    {T_A Q_A S_A maxTime_L fuel : ℕ}
    {c_A : RAMCfg C.r_A} {c_L : CCfg C.r_A}
    (hHalts : ramRunHaltsAt G_in C.w C.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < C.advMemLim)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuel + 1) c_A)
    (hCanon : ramCanonQueriesWhere G_in C.w
      (fun rawLen bs => rawLen ≤ C.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      C.p_A T_A ans0 (fuel + 1) c_A)
    (hFitsA : RAMDataFits C.w c_A.data) (hFitsL : RAMDataFits C.w c_L.data)
    (hRegsA : ∀ j : Fin C.r_A, c_L.data.regs (fA j) = c_A.data.regs j)
    (hMemIn : ∀ addr < C.advMemLim, c_L.data.mem addr = c_A.data.mem addr)
    (hTime : c_L.time + 10 ≤ maxTime_L)
    (hQStubsP : ProgAt C.prog (C.advBasePC + C.p_A.length + 1)
      (compileQueryStubsAux (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx C.advQPC 0
        (advQuerySitesAux 0 C.p_A)))
    (hDispP : ProgAt C.prog C.advDispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 C.p_A).length) 0
        C.advDispPC (advDispLeaves (fA (r_R := rChain)) C.advBasePC (advQuerySitesAux 0 C.p_A))))
    {ptr len outR outLen : Fin C.r_A} (hpc_lt : c_A.pc < C.p_A.length)
    (hI : C.p_A[c_A.pc]'hpc_lt = .query ptr len outR outLen)
    {k : ℕ} (hk : k < (advQuerySitesAux 0 C.p_A).length)
    (hBodyAt : C.prog[c_L.pc]? = some (.jump ((C.advBasePC + C.p_A.length + 1) + 5 * k)))
    (hSiteQ : (advQuerySitesAux 0 C.p_A)[k]'hk = (0 + c_A.pc, ptr, len, outR, outLen)) :
    Bank3AdvStepOutcome (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt)
      C ansB ans0 T_A Q_A S_A maxTime_L fuel c_A c_L := by
  let qSites := advQuerySitesAux 0 C.p_A
  let qStubsBase := C.advBasePC + C.p_A.length + 1
  have hwLo := C.hw_lo; have hNoFault := hHalts.2.2.2.2.2 .fault
  have hp_A : C.p_A[c_A.pc]? = some (.query ptr len outR outLen) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
  have hpre_A : c_A.time + (1 + wordsFor C.w (c_A.data.regs len)) ≤ T_A := by
    by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_A, ramInstrPreCost, hN, supportAnsAt])
  have hFitsIn_A : Fits C.w (c_A.data.regs ptr + wordsFor C.w (c_A.data.regs len)) := by
    by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_A, ramInstrPreCost, hpre_A, hN, supportAnsAt])
  have hQPre := hHalts.2.2.2.2.1; unfold ramQueryPreOK at hQPre; simp only [hp_A] at hQPre
  have hRangeIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor C.w (c_A.data.regs len)), x < C.advMemLim :=
    fun x hx => hQPre.2.2 x (Finset.mem_union_right _ hx)
  cases hDec_A : BitCodec.decode (α := G_in.Domain) (unpackWords C.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with
  | none => exfalso; exact hNoFault (by simp [ramStepWithin, ramStep, hp_A, ramInstrPreCost, hpre_A, hFitsIn_A, hDec_A, supportAnsAt])
  | some p =>
  rcases p with ⟨gq, rem⟩
  have hCanonHere := hCanon.1; simp only [hp_A] at hCanonHere; obtain ⟨hRawLe, gq', hBsEq⟩ := hCanonHere (by omega)
  have hGqEq : gq = gq' ∧ rem = [] := by
    rw [hBsEq, (hDecEncG gq').2] at hDec_A; simp only [Option.some.injEq, Prod.mk.injEq] at hDec_A
    exact ⟨hDec_A.1.symm, hDec_A.2.symm⟩
  rcases hGqEq with ⟨rfl, rfl⟩
  have hLenA_eq : c_A.data.regs len = (BitCodec.encode gq).length := by
    have h := unpackWords_length (w := C.w) (by omega) c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [hBsEq] at h; exact h.symm
  have hGqLen : (BitCodec.encode gq).length ≤ C.n0 := by rw [← hLenA_eq]; exact hRawLe
  have hNwPos : 1 ≤ wordsFor C.w (c_A.data.regs len) := by
    have h1 := (hDecEncG gq).1; rw [hLenA_eq]
    simp only [wordsFor, show ¬ C.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
  have hSrcBankA : c_A.data.regs ptr + wordsFor C.w (c_A.data.regs len) ≤ C.advMemLim := by
    have := hRangeIn (c_A.data.regs ptr + wordsFor C.w (c_A.data.regs len) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
  have hSitesLen : qSites.length ≤ C.p_A.length := advQuerySitesAux_length_le 0 C.p_A
  have hFitK : Fits C.w k := by unfold Fits; dsimp only [qSites] at hSitesLen; have := C.hLenA; omega
  let c_st : CCfg C.r_A := ⟨qStubsBase + 5 * k, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
  have dJmp : DetNonQuery C.w C.prog maxTime_L c_L c_st := dnq_jump c_L hBodyAt (by omega)
  have hQStubP := compileQueryStubsAux_progAt (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx C.advQPC qStubsBase 0 qSites hQStubsP k hk
  rw [hSiteQ, Nat.zero_add] at hQStubP
  obtain ⟨c_q, dStub, hpcQ, hmemQ, _, htcQ, htQ, hAPQ, hALQ, hAOQ, hRetQ, hFrQ⟩ :=
    compileQueryStub_detNonQuery_gen (maxTime := maxTime_L) hQStubP c_st rfl hFitK (by dsimp [c_st]; omega)
  rw [hRegsA ptr] at hAPQ; rw [hRegsA len] at hALQ; rw [hRegsA outR] at hAOQ
  have hUnpQ : unpackWords C.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = BitCodec.encode gq := by
    rw [hmemQ, hAPQ, hALQ]
    exact (unpackWords_congr C.w (c_A.data.regs ptr) (c_A.data.regs len) fun j hj =>
      hMemIn (c_A.data.regs ptr + j) (hRangeIn _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))).trans hBsEq
  refine .queryExit gq ptr len outR outLen k hk c_q hp_A hpre_A hFitsIn_A hDec_A hGqLen
    (dJmp.trans dStub) hpcQ ((dJmp.trans dStub).preserves_ramDataFits hFitsL) hmemQ hFrQ
    hUnpQ (hALQ.trans hLenA_eq) (by rw [hAPQ, hALQ]; exact hSrcBankA)
    hAOQ hRetQ (by dsimp [c_st] at htQ; omega) htcQ fun ans out_R hEnc hOutLe => ?_
  have hShortAns : ShortAnsAt G_in ans0 gq ans := by
    change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤ (BitCodec.encode gq).length + ans0 gq; rw [hEnc]; simp; omega
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')
  let ws := packBits C.w bits; let nw := wordsFor C.w (c_A.data.regs len)
  let c_A_next : RAMCfg C.r_A :=
    { pc := c_A.pc + 1, data := ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
      time := c_A.time + 1 + nw + ws.length, queries := c_A.queries + 1
      touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
  obtain ⟨hF1, hF2, hTA, hMemNext, hHNext, hFitsNext⟩ :=
    ramRunHaltsAt_query_ans hp_A hpre_A hFitsIn_A hDec_A hHalts hFitsA hShortAns
  have hWsLen : ws.length = wordsFor C.w ((BitCodec.encode gq).length + out_R.length) := by
    dsimp [ws, bits]; rw [packBits_length (by omega), hEnc, List.length_append]
  have hWsPos : 1 ≤ ws.length := by
    have h1 := (hDecEncG gq).1; rw [hWsLen]
    simp only [wordsFor, show ¬ C.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
  have hMemOutA : ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < C.advMemLim :=
    fun x hx => ramRunHaltsAt_memOK hHNext x (Finset.mem_union_right _ hx)
  have hDstBankA : c_A.data.regs outR + wordsFor C.w ((BitCodec.encode gq).length + out_R.length) ≤ C.advMemLim := by
    rw [← hWsLen]; have := hMemOutA (c_A.data.regs outR + ws.length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
  refine ⟨hF1, hF2, ⟨by dsimp [c_A_next]; omega, hTA⟩, hDstBankA, hHNext, hCanon.2 (.next c_A_next) hMemNext, hFitsNext, ?_⟩
  intro c_disp hpcD hFitsD hRetD hSrcBD hAdvRegD htD
  have hFuelW : advDispFuel qSites.length ≤ C.w := advDispFuel_le_of_lt_pow (by omega) (lt_of_le_of_lt hSitesLen C.hLenA)
  let leaves := advDispLeaves (fA (r_R := rChain)) C.advBasePC qSites
  have hLeavesLen : leaves.length = qSites.length := by simp [leaves, advDispLeaves]
  have hkLeaves : k < leaves.length := hLeavesLen ▸ hk
  have hLeafEq : leaves[k]'hkLeaves = (fA outLen, C.advBasePC + (c_A.pc + 1)) := by
    simp only [leaves, advDispLeaves, List.getElem_map, qSites, hSiteQ, Nat.zero_add, Nat.add_assoc]
  obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
    binTreeAux_detNonQuery (w := C.w) (maxTime := maxTime_L) regRetIdx regTmp1 regSrcB ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
      (advDispFuel qSites.length) 0 C.advDispPC leaves k hkLeaves (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _)
      (by unfold Fits; rw [Nat.zero_add, hLeavesLen]; have := C.hLenA; omega) hDispP c_disp hpcD (by rw [hRetD]; omega) (by omega)
  rw [hLeafEq] at hpcN hOutN hFrN
  have hOutN' : c_n.data.regs (fA outLen) = bits.length := by
    have hNeT1 : (fA (r_R := rChain) outLen : CReg C.r_A) ≠ regTmp1 := adv_ne_of_val (by fb3aAdv_reg_val)
    simpa only [hNeT1, ↓reduceIte, hSrcBD] using hOutN
  exact ⟨c_n, dBin, hpcN, dBin.preserves_ramDataFits hFitsD, hmemN,
    fun rg hLo h16 => hFrN rg (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val)),
    fun j => by
      dsimp only [c_A_next]; by_cases hEq : j = outLen; subst hEq; rw [Function.update_self]; exact hOutN'
      rw [Function.update_of_ne hEq]; exact (hFrN _ (fun h => hEq (fA_injective h)) (adv_ne_of_val (by fb3aAdv_reg_val))).trans (hAdvRegD j),
    htcN, by omega⟩

/-- Parametric single-step Bank-0 `compileAdvUnit` simulation lemma shared by `FB3AParams` and
`FlatModel1Params`. -/
theorem bank3Adv_step {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Bank3AdvCtx) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (ans0 : G_in.Domain → ℕ)
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    {T_A Q_A S_A maxTime_L fuel : ℕ}
    {c_A : RAMCfg C.r_A} {c_L : CCfg C.r_A}
    (hHalts : ramRunHaltsAt G_in C.w C.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < C.advMemLim)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuel + 1) c_A)
    (hCanon : ramCanonQueriesWhere G_in C.w
      (fun rawLen bs => rawLen ≤ C.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      C.p_A T_A ans0 (fuel + 1) c_A)
    (hFitsA : RAMDataFits C.w c_A.data)
    (hFitsL : RAMDataFits C.w c_L.data)
    (hRegsA : ∀ j : Fin C.r_A, c_L.data.regs (fA j) = c_A.data.regs j)
    (hMemIn : ∀ addr < C.advMemLim, c_L.data.mem addr = c_A.data.mem addr)
    (hpcL : c_L.pc = C.advBasePC + c_A.pc)
    (hTime : c_L.time + 10 ≤ maxTime_L) :
    Bank3AdvStepOutcome (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt)
      C ansB ans0 T_A Q_A S_A maxTime_L fuel c_A c_L := by
  let W₂ := WKI ℓ Pt S
  have hwLo := C.hw_lo
  have hNoFault := hHalts.2.2.2.2.2 .fault
  have hAdvP := C.hAdvP
  unfold compileAdvUnit at hAdvP
  obtain ⟨hP1, hDispP0⟩ := ProgAt.split_append hAdvP
  obtain ⟨hP2, hHStubsP0⟩ := ProgAt.split_append hP1
  obtain ⟨hBodyP, hQStubsP0⟩ := ProgAt.split_append hP2
  let qSites := advQuerySitesAux 0 C.p_A
  let hSites := advHaltSitesAux 0 C.p_A
  let qStubsBase := C.advBasePC + C.p_A.length + 1
  let hStubsBase := qStubsBase + 5 * qSites.length
  have hQStubsP : ProgAt C.prog qStubsBase
      (compileQueryStubsAux (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx C.advQPC 0 qSites) := by
    simpa [qStubsBase, compileAdvBodyAux_length, Nat.add_assoc] using hQStubsP0
  have hHStubsP : ProgAt C.prog hStubsBase
      (compileHaltStubs (fA (r_R := rChain)) regAPtr regALen C.advHaltPC hSites) := by
    simpa [hStubsBase, qStubsBase, compileAdvBodyAux_length, compileQueryStubsAux_length,
      Nat.add_assoc] using hHStubsP0
  have hDispP : ProgAt C.prog C.advDispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel qSites.length) 0 C.advDispPC
        (advDispLeaves (fA (r_R := rChain)) C.advBasePC qSites)) := by
    simpa [C.hDispEq, advDispBasePC, hStubsBase, qStubsBase, compileAdvBodyAux_length,
      compileQueryStubsAux_length, compileHaltStubs_length, Nat.add_assoc] using hDispP0
  have hpc_lt : c_A.pc < C.p_A.length := ramRunHaltsAt_pc_lt hHalts
  have hBodyInstr := compileAdvBodyAux_getElem (fA (r_R := rChain)) C.advBasePC qStubsBase
    hStubsBase C.abortPC C.p_A.length 0 0 0 C.p_A c_A.pc hpc_lt
  have hBodyAt : C.prog[c_L.pc]? = some
      ((compileAdvBodyAux (fA (r_R := rChain)) C.advBasePC qStubsBase hStubsBase C.abortPC
        C.p_A.length 0 0 C.p_A)[c_A.pc]'(by simp; omega)) := by
    rw [hpcL]; exact hBodyP c_A.pc (by simp; omega)
  have hStepTime1 : c_A.time + 1 ≤ T_A := by
    by_contra hN
    have hp : C.p_A[c_A.pc]? = some C.p_A[c_A.pc] := List.getElem?_eq_getElem hpc_lt
    have hGe1 : 1 ≤ ramInstrPreCost C.w RAMMacros.none C.p_A[c_A.pc] c_A.data.regs := by
      cases C.p_A[c_A.pc] <;> (simp [ramInstrPreCost]; try omega)
    exact hNoFault (by
      simp [ramStepWithin, hp,
        show ¬ c_A.time + ramInstrPreCost C.w RAMMacros.none C.p_A[c_A.pc] c_A.data.regs ≤ T_A by omega,
        supportAnsAt])
  have hDetMem : ∀ c_A' : RAMCfg C.r_A,
      ramStepWithin (spec := G_in) C.w RAMMacros.none T_A C.p_A c_A = pure (.next c_A') →
      ramExec (spec := G_in) C.w C.p_A T_A c_A = ramExec (spec := G_in) C.w C.p_A T_A c_A' ∧
      ramRunHaltsAt G_in C.w C.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < C.advMemLim)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A' ∧
      ramCanonQueriesWhere G_in C.w
        (fun rawLen bs => rawLen ≤ C.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        C.p_A T_A ans0 fuel c_A' ∧
      RAMDataFits C.w c_A'.data := fun c_A' hSt => by
    have hMem : RAMStep.next c_A' ∈ supportAnsAt (spec := G_in) ans0
        (ramStepWithin (spec := G_in) C.w RAMMacros.none T_A C.p_A c_A) := by
      rw [hSt]; simp [supportAnsAt]
    exact ⟨by rw [ramExec_step C.w C.p_A T_A c_A (by omega), hSt, pure_bind],
      hHalts.2.2.2.2.2 (.next c_A') hMem, hCanon.2 (.next c_A') hMem,
      (ramDataFits_ramStepWithin hFitsA (supportAnsAt_subset_support _ _ hMem)).1 c_A' rfl⟩
  by_cases hDet : isDetRAMInstr (C.p_A[c_A.pc]'hpc_lt) = true
  · have hCode : ProgAt C.prog c_L.pc (relocDetCode (fA (r_R := rChain)) none C.p_A.length C.advBasePC
        C.abortPC id (C.p_A[c_A.pc]'hpc_lt)) := by
      cases hI : C.p_A[c_A.pc]'hpc_lt with
      | branch cnd _ =>
          rw [hI] at hBodyInstr
          cases cnd <;> (intro i hi; simp [relocDetCode] at hi; subst hi; simpa [relocDetCode, mapCond, hBodyAt] using hBodyInstr)
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
          rw [hI] at hBodyInstr
          intro i hi; simp [relocDetCode] at hi; subst hi; simpa [relocDetCode, hBodyAt] using hBodyInstr
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
    have hLen1 := relocDetCode_length_none (fA (r_R := rChain)) C.p_A.length C.advBasePC C.abortPC id _ hDet
    obtain ⟨c_A', c_L', hSW, _, dL, hpc', htL', htA', htALe, _, hRegs', hFr', hMem', hMemOut', hTc'⟩ :=
      relocDetStep_dnq (G := G_in) (w := C.w) (maxTime_L := maxTime_L) (bankBase := 0) (bankSize := C.advMemLim)
        (fA (r_R := rChain)) fA_injective none id (List.getElem?_eq_getElem hpc_lt) hDet hCode hpcL
        (by rw [hLen1]; rfl) hRegsA (fun u hu => by simpa using hMemIn u hu)
        (by simp) (by simp) (fun _ => rfl) (by have := C.hMemLim_le; omega) (by rw [hLen1]; omega)
        (fun h => hNoFault (by rw [h]; simp [supportAnsAt]))
        (fun c' hSt => ramRunHaltsAt_memOK (hDetMem c' hSt).2.1)
        (fun c' hSt => ramRunHaltsAt_pc_lt (hDetMem c' hSt).2.1)
    obtain ⟨hEx, hH', hC', hF'⟩ := hDetMem c_A' hSW
    exact .detStep c_A' c_L' hEx dL hH' hC' hF' (dL.preserves_ramDataFits hFitsL)
      (fun rg hLo => hFr' rg (fun j => adv_ne_of_val (by fb3aAdv_reg_val)) (by simp))
      hRegs' (fun a ha => by simpa using hMem' a ha)
      (fun a ha => hMemOut' a (Or.inr (by omega)))
      hpc' (by rw [htL', hLen1]) ⟨htA', htALe⟩ (by simpa using hTc')
  cases hI : C.p_A[c_A.pc] with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
      simp [hI, isDetRAMInstr] at hDet
  | rand d s =>
      rw [hI] at hBodyInstr; rw [hBodyInstr] at hBodyAt
      have hp_A : C.p_A[c_A.pc]? = some (.rand d s) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hFitS : Fits C.w (c_A.data.regs s) := hFitsA.1 s
      let nextA : Fin (c_A.data.regs s + 1) → RAMCfg C.r_A := fun v => ⟨c_A.pc + 1, c_A.data.set d v.val, c_A.time + 1, c_A.queries, c_A.touched⟩
      let nextL : Fin (c_A.data.regs s + 1) → CCfg C.r_A := fun v => ⟨c_L.pc + 1, c_L.data.set (fA d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
      refine .randStep d s nextA nextL hBodyAt (hRegsA s) hFitS (by omega) (fun _ => rfl) (fun _ => rfl)
        (fb3aRamExec_rand_raw (spec := G_in) C.w T_A c_A hp_A hStepTime1 hFitS)
        (simulateQ_ramExec_rand' (spec := W₂) (ansB := ansB) C.w maxTime_L c_L hBodyAt (hRegsA s) (by omega) hFitS) fun v => ?_
      have hvFit : Fits C.w v.val := by unfold Fits at hFitS ⊢; omega
      have hMemV : RAMStep.next (nextA v) ∈ supportAnsAt (spec := G_in) ans0 (ramStepWithin (spec := G_in) C.w RAMMacros.none T_A C.p_A c_A) := by
        unfold ramStepWithin ramStep; simp only [hp_A, ramInstrPreCost, hStepTime1, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], by simp [hvFit, nextA, show c_A.time < T_A by omega]⟩
      exact ⟨hvFit, hHalts.2.2.2.2.2 (.next (nextA v)) hMemV, hCanon.2 (.next (nextA v)) hMemV,
        (ramDataFits_ramStepWithin hFitsA (supportAnsAt_subset_support _ _ hMemV)).1 (nextA v) rfl,
        by dsimp [nextL, nextA]; omega, rfl, ⟨rfl, by dsimp [nextA]; omega⟩, fun _ hx => hx⟩
  | «macro» id ptr len outR outLen =>
      exfalso; have hp_A : C.p_A[c_A.pc]? = some (.«macro» id ptr len outR outLen) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      exact hNoFault (by simp [ramStepWithin, ramStep, hp_A, RAMMacros.none, supportAnsAt])
  | halt ptr len =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      obtain ⟨m, hm, hOutJmp, hSiteH⟩ := hBodyInstr
      rw [hOutJmp, Nat.zero_add] at hBodyAt
      have hp_A : C.p_A[c_A.pc]? = some (.halt ptr len) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hpre_A : c_A.time + (1 + wordsFor C.w (c_A.data.regs len)) ≤ T_A := by by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_A, ramInstrPreCost, hN, supportAnsAt])
      have hFitsIn_A : Fits C.w (c_A.data.regs ptr + wordsFor C.w (c_A.data.regs len)) := by by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_A, ramInstrPreCost, hpre_A, hN, supportAnsAt])
      let nw := wordsFor C.w (c_A.data.regs len); let out_A := unpackWords C.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
      let c_A_end : RAMCfg C.r_A := { c_A with time := c_A.time + 1 + nw, touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) }
      have hStepH : ramStepWithin (spec := G_in) C.w RAMMacros.none T_A C.p_A c_A = pure (.halt out_A c_A_end) := by
        simp [ramStepWithin, ramStep, hp_A, ramInstrPreCost, hpre_A, hFitsIn_A, nw, out_A, c_A_end, Nat.add_assoc]
      obtain ⟨_, _, _, hMemEnd, y, tail, hDecOut⟩ := hHalts.2.2.2.2.2 (.halt out_A c_A_end) (by rw [hStepH]; simp [supportAnsAt])
      have hRangeIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw), x < C.advMemLim := fun x hx => hMemEnd x (Finset.mem_union_right _ hx)
      have hLenPos : 0 < c_A.data.regs len := by
        by_contra h0; have hNil : out_A = [] := by simp [out_A, show c_A.data.regs len = 0 by omega, unpackWords]
        rw [hNil] at hDecOut; simp [BitCodec.decode] at hDecOut
      have hNwPos : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ C.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
      have hPtrLt : c_A.data.regs ptr < C.advMemLim := hRangeIn (c_A.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      let c_st : CCfg C.r_A := ⟨hStubsBase + 3 * m, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dJmp : DetNonQuery C.w C.prog maxTime_L c_L c_st := dnq_jump c_L hBodyAt (by omega)
      have hHStubP := compileHaltStubs_progAt (fA (r_R := rChain)) regAPtr regALen C.advHaltPC hStubsBase hSites hHStubsP m hm
      rw [hSiteH] at hHStubP
      obtain ⟨c_h, dStub, hpcH, hmemH, _, htcH, htH, hAPH, hALH, hFrH⟩ := compileHaltStub_detNonQuery_gen (maxTime := maxTime_L) hHStubP c_st rfl (by dsimp [c_st]; omega)
      rw [hRegsA ptr] at hAPH; rw [hRegsA len] at hALH
      exact .haltExit out_A y c_A_end c_h (by rw [ramExec_step C.w C.p_A T_A c_A (by omega), hStepH, pure_bind])
        (fun dOut => by unfold decodeOrDefault; rw [hDecOut]) (dJmp.trans dStub) hpcH
        ((dJmp.trans dStub).preserves_ramDataFits hFitsL) hmemH rfl hFrH
        (by rw [hmemH, hAPH, hALH]; exact unpackWords_congr C.w (c_A.data.regs ptr) (c_A.data.regs len) fun j hj => hMemIn (c_A.data.regs ptr + j) (hRangeIn _ (Finset.mem_Ico.2 ⟨by omega, by dsimp [nw]; omega⟩)))
        (by rw [hAPH]; exact hPtrLt) (by dsimp [c_st] at htH; omega) htcH
  | query ptr len outR outLen =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      obtain ⟨k, hk, hOutJmp, hSiteQ⟩ := hBodyInstr
      rw [hOutJmp, Nat.zero_add] at hBodyAt
      exact bank3Adv_step_query C ansB ans0 hDecEncG hHalts hCanon hFitsA hFitsL hRegsA hMemIn
        hTime hQStubsP hDispP hpc_lt hI hk hBodyAt hSiteQ

/-- Single-step classification outcome for Bank-0 adversary `A` (`compileAdvUnit`). -/
inductive FB3AAdvStepOutcome {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (ansK : KeyIndQuery S → ℕ) (ans0 : G_in.Domain → ℕ)
    (T_A Q_A S_A maxTime_L : ℕ)
    (fuel c_R1_mp : ℕ) (snap1 : RAMSnapshot P.R₁.r) (snap2 : RAMSnapshot P.R₂.r)
    (caps : SixCaps) (fuel_bh c0 c1 qFuel1 : ℕ)
    (c_A : RAMCfg P.r_A) (c_L : RAMCfg P.regs) : Prop where
  | detStep (c_A' : RAMCfg P.r_A) (c_L' : RAMCfg P.regs)
      (hExecA : ramExec (spec := G_in) P.w P.p_A T_A c_A =
        ramExec (spec := G_in) P.w P.p_A T_A c_A')
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_L')
      (hHalts' : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A')
      (hCanon' : ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A ans0 fuel c_A')
      (hFitsA' : RAMDataFits P.w c_A'.data)
      (hRel' : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A' c_L')
      (hpc' : c_L'.pc = P.advBasePC + c_A'.pc)
      (hTime' : c_L'.time = c_L.time + 1)
      (hTimeA : c_A'.time = c_A.time + 1 ∧ c_A'.time ≤ T_A)
      (hTouched : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w))
  | randStep (d s : Fin P.r_A) (nextA : Fin (c_A.data.regs s + 1) → RAMCfg P.r_A)
      (nextL : Fin (c_A.data.regs s + 1) → RAMCfg P.regs)
      (hpL : P.prog[c_L.pc]? = some (.rand (fA d) (fA s)))
      (hRegS : c_L.data.regs (fA s) = c_A.data.regs s)
      (hFitS : Fits P.w (c_A.data.regs s))
      (hTimeL : c_L.time + 1 ≤ maxTime_L)
      (hNextLDef : ∀ v, nextL v = ⟨c_L.pc + 1, c_L.data.set (fA d) v.val,
        c_L.time + 1, c_L.queries, c_L.touched⟩)
      (hExecA : ramExec (spec := G_in) P.w P.p_A T_A c_A =
        (OracleSpec.query (spec := unifSpec + G_in) (.inl (c_A.data.regs s)) :
          OComp G_in (Fin (c_A.data.regs s + 1))) >>= fun v =>
          ramExec (spec := G_in) P.w P.p_A T_A (nextA v))
      (hSimL : simulateQ (restrictAnsAt (spec := WKI ℓ Pt S)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK))
          (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_L) =
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) (Fin (c_A.data.regs s + 1))) >>=
          fun v =>
          simulateQ (restrictAnsAt (spec := WKI ℓ Pt S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK))
            (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L (nextL v)))
      (hBr : ∀ v, ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
          (fun s => ∀ a ∈ s, a < bankSz P.w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel (nextA v) ∧
        ramCanonQueriesWhere G_in P.w
          (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
          P.p_A T_A ans0 fuel (nextA v) ∧
        RAMDataFits P.w (nextA v).data ∧
        FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 (nextA v) (nextL v) ∧
        (nextL v).pc = P.advBasePC + (nextA v).pc ∧
        (nextL v).time = c_L.time + 1 ∧
        ((nextA v).time = c_A.time + 1 ∧ (nextA v).time ≤ T_A) ∧
        (nextL v).touched ⊆ c_L.touched)
  | haltExit (out_A : List Bool) (y : Bool) (c_A_end : RAMCfg P.r_A) (c_h : RAMCfg P.regs)
      (hExecA : ramExec (spec := G_in) P.w P.p_A T_A c_A = pure (some (out_A, c_A_end)))
      (hDecY : ∀ dOut : Bool, decodeOrDefault dOut out_A = y)
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_h)
      (hpcH : c_h.pc = P.advHaltPC)
      (hRelH : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A_end c_h)
      (hOutEq : unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = out_A)
      (hAPtrLt : c_h.data.regs regAPtr < bankSz P.w)
      (hTimeH : c_h.time = c_L.time + 4)
      (hTouched : c_h.touched = c_L.touched)
  | queryExit (gq : G_in.Domain) (rem : List Bool) (ptr len outR outLen : Fin P.r_A)
      (k : ℕ) (hk : k < (advQuerySitesAux 0 P.p_A).length)
      (c_q : RAMCfg P.regs)
      (hpA : P.p_A[c_A.pc]? = some (.query ptr len outR outLen))
      (hpreA : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A)
      (hFitsInA : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)))
      (hDecA : BitCodec.decode (α := G_in.Domain)
        (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem))
      (hGqLen : (BitCodec.encode gq).length ≤ P.n0)
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_q)
      (hpcQ : c_q.pc = P.advQPC)
      (hRelQ : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_q)
      (hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        BitCodec.encode gq)
      (hLenQ : c_q.data.regs regALen = (BitCodec.encode gq).length)
      (hSrcBank : c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen) ≤ bankSz P.w)
      (hAOutQ : c_q.data.regs regAOut = c_A.data.regs outR)
      (hRetQ : c_q.data.regs regRetIdx = k)
      (hTimeQ : c_q.time = c_L.time + 6)
      (hTouchedQ : c_q.touched = c_L.touched)
      (hRetAns : ∀ (ans : G_in.Range gq) (out_R1 : List Bool),
        BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q') =
          BitCodec.encode gq ++ out_R1 →
        out_R1.length ≤ ans0 gq →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')
        let ws := packBits P.w bits
        let nw := wordsFor P.w (c_A.data.regs len)
        let c_A_next : RAMCfg P.r_A :=
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen bits.length,
              writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
            time := c_A.time + 1 + nw + ws.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
        Fits P.w bits.length ∧
        Fits P.w (c_A.data.regs outR + ws.length) ∧
        (c_A.time < c_A_next.time ∧ c_A_next.time ≤ T_A) ∧
        c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + out_R1.length) ≤ bankSz P.w ∧
        ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < bankSz P.w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A_next ∧
        ramCanonQueriesWhere G_in P.w
          (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq' : G_in.Domain, bs = BitCodec.encode gq')
          P.p_A T_A ans0 fuel c_A_next ∧
        RAMDataFits P.w c_A_next.data ∧
        ∀ (c_mp' : ℕ) (snap1' : RAMSnapshot P.R₁.r) (snap2' : RAMSnapshot P.R₂.r)
          (caps' : SixCaps) (fuel_bh' c0' c1' qFuel1' : ℕ) (c_disp : RAMCfg P.regs),
          c_disp.pc = P.advDispPC →
          FB3ASysInv P c_disp.data →
          RAMDataFits P.w c_disp.data →
          c_disp.data.regs regRetIdx = k →
          c_disp.data.regs regSrcB = bits.length →
          c_disp.data.regs fbCapR1Mp = c_mp' →
          (c_disp.data.regs fbCapR2Mp = caps'.1 ∧ c_disp.data.regs fbCapRo = caps'.2.1 ∧
            c_disp.data.regs fbCapSend = caps'.2.2.1 ∧ c_disp.data.regs fbCapRecv = caps'.2.2.2.1 ∧
            c_disp.data.regs fbCapOn = caps'.2.2.2.2.1 ∧ c_disp.data.regs fbCapTot = caps'.2.2.2.2.2) →
          (c_disp.data.regs fbBhTot = fuel_bh' ∧ c_disp.data.regs fbKindCnt0 = c0' ∧
            c_disp.data.regs fbKindCnt1 = c1') →
          c_disp.data.regs (sFuel1 fb3aJ0) = qFuel1' →
          (∀ i : Fin P.R₂.r, c_disp.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2'.data.regs i) →
          (∀ u < bankSz P.w, c_disp.data.mem (2 * bankSz P.w + u) = snap2'.data.mem u) →
          (∀ i : Fin P.R₁.r, c_disp.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = snap1'.data.regs i) →
          (∀ u < bankSz P.w, c_disp.data.mem (bankSz P.w + u) = snap1'.data.mem u) →
          (∀ j : Fin P.r_A, c_disp.data.regs (fA j) = c_A.data.regs j) →
          (∀ addr < bankSz P.w, c_disp.data.mem addr =
            writeWords c_A.data.mem (c_A.data.regs outR) ws addr) →
          c_disp.time + (2 * P.w + 2) ≤ maxTime_L →
          ∃ c_n : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime_L c_disp c_n ∧
            c_n.pc = P.advBasePC + c_A_next.pc ∧
            FB3AAdvRel P c_mp' snap1' snap2' caps' fuel_bh' c0' c1' qFuel1' c_A_next c_n ∧
            c_n.touched = c_disp.touched ∧
            c_n.time ≤ c_disp.time + (2 * P.w + 2))

/-- Single-step Bank-0 `compileAdvUnit` simulation lemma (thin wrapper over `bank3Adv_step`)! -/
theorem fb3aAdv_step {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (ans0 : G_in.Domain → ℕ)
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    (hLenA : P.p_A.length < 2 ^ P.w)
    {T_A Q_A S_A maxTime_L : ℕ}
    {fuel c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuel + 1) c_A)
    (hCanon : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A ans0 (fuel + 1) c_A)
    (hFitsA : RAMDataFits P.w c_A.data)
    (hRel : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L)
    (hpcL : c_L.pc = P.advBasePC + c_A.pc)
    (hTime : c_L.time + 10 ≤ maxTime_L) :
    FB3AAdvStepOutcome (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt)
      P ansK ans0 T_A Q_A S_A maxTime_L fuel c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L := by
  let C : Bank3AdvCtx :=
    { w := P.w, r_A := P.r_A, n0 := P.n0, advMemLim := bankSz P.w, p_A := P.p_A, prog := P.prog
      advBasePC := P.advBasePC, advQPC := P.advQPC, advHaltPC := P.advHaltPC
      advDispPC := P.advDispPC, abortPC := P.abortPC, hw_lo := G.hw_lo
      hMemLim_le := by have := G.pow_eq; omega
      hAdvP := P.prog_segments.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hDispEq := rfl, hLenA := hLenA }
  cases bank3Adv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) C
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK) ans0 hDecEncG (maxTime_L := maxTime_L)
      hHalts hCanon hFitsA hRel.2.1 hRel.regA hRel.memA hpcL hTime with
  | detStep c_A' c_L' hEx dL hH' hC' hFA' hFL' hLow hRegA' hMemIn' hMemOut' hpc' ht' htA hTc' =>
      exact .detStep c_A' c_L' hEx dL hH' hC' hFA'
        (hRel.of_low_regs (fun rg hLo _ => hLow rg hLo) hFL' hMemOut' hRegA' hMemIn')
        hpc' ht' htA hTc'
  | randStep d s nextA nextL hpL hRegS hFitS hTimeL hNADef hNLDef hEx hSimL hBr =>
      refine .randStep d s nextA nextL hpL hRegS hFitS hTimeL hNLDef hEx hSimL fun v => ?_
      obtain ⟨hvFit, hH', hC', hFA', hpc', ht', htA, hTc'⟩ := hBr v
      exact ⟨hH', hC', hFA', hRel.set_fA d hvFit (nextA v) (nextL v) (by rw [hNADef]) (by rw [hNLDef]),
        hpc', ht', htA, hTc'⟩
  | haltExit out_A y c_A_end c_h hEx hDecY dH hpcH hFH hMemH hAEnd hFrH hOutEq hAPtrLt htH hTcH =>
      exact .haltExit out_A y c_A_end c_h hEx hDecY dH hpcH (hRel.of_low_regs (fun rg _ hN => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
            exact hFrH rg (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val)))
          hFH (fun _ _ => by rw [hMemH])
          (fun j => (hFrH _ (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val))).trans
            ((hRel.regA j).trans (by rw [hAEnd])))
          (fun a ha => by rw [hMemH, hAEnd]; exact hRel.memA a ha))
        hOutEq hAPtrLt htH hTcH
  | queryExit gq ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dQ hpcQ hFQ hMemQ hFrQ
      hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ hTcQ hRetAns =>
      have hFrQ' : ∀ rg : Fin P.regs, rg.val ∉ ([10, 11, 12, 13] : List ℕ) → c_q.data.regs rg = c_L.data.regs rg :=
        fun rg hN => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
          exact hFrQ rg (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val))
            (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val))
      refine .queryExit gq [] ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dQ hpcQ
        (hRel.of_low_regs (fun rg _ hN => hFrQ' rg (by simp at hN ⊢; omega)) hFQ (fun _ _ => by rw [hMemQ])
          (fun j => (hFrQ' _ (by fb3aAdv_reg_val)).trans (hRel.regA j))
          (fun a ha => by rw [hMemQ]; exact hRel.memA a ha))
        hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ hTcQ fun ans out_R1 hEnc hOutLe => ?_
      obtain ⟨hF1, hF2, htAN, hDstB, hHN, hCN, hFAN, hDisp⟩ := hRetAns ans out_R1 hEnc hOutLe
      refine ⟨hF1, hF2, htAN, hDstB, hHN, hCN, hFAN,
        fun c_mp' snap1' snap2' caps' fuel_bh' c0' c1' qFuel1' c_disp hpcD hSysD hFitsD hRetD hSrcBD
            hCap1D hCapsD hBhD hFuelD hEmb2D hMem2D hEmb1D hMem1D hAdvRegD hAdvMemD htD => ?_⟩
      obtain ⟨c_n, dBin, hpcN, hFN, hMemN, hK, hRegN, hTcN, htN⟩ :=
        hDisp c_disp hpcD hFitsD hRetD hSrcBD hAdvRegD htD
      have hRelD : FB3AAdvRel P c_mp' snap1' snap2' caps' fuel_bh' c0' c1' qFuel1'
          { c_A with data := ⟨c_A.data.regs, c_disp.data.mem⟩ } c_disp :=
        ⟨hSysD, hFitsD, hCap1D, hCapsD.1, hCapsD.2.1, hCapsD.2.2.1, hCapsD.2.2.2.1, hCapsD.2.2.2.2.1,
         hCapsD.2.2.2.2.2, hBhD.1, hBhD.2.1, hBhD.2.2, hFuelD, hEmb2D, hMem2D, hEmb1D, hMem1D,
         hAdvRegD, fun _ _ => rfl⟩
      exact ⟨c_n, dBin, hpcN,
        hRelD.of_low_regs (fun rg hLo hN => hK rg hLo (by simp at hN; omega))
          hFN (fun _ _ => by rw [hMemN]) hRegN (fun a ha => by rw [hMemN]; exact hAdvMemD a ha),
        hTcN, htN⟩

end AdvStepSim

/-! ## §3. Bank-0 Loop (`fb3aAdvLoop_safe`/`_deq`) & Whole-Program Theorems (`fb3aProg_safe`/`_obs_deq`) -/

section AdvLoopAndProg

private theorem fb3aIsQueryBoundP_unif_step {ι : Type} {S : OracleSpec ι} {α : Type}
    {u n : ℕ} {f : Fin (u + 1) → OracleComp (unifSpec + S) α} {p : S.Domain → Bool}
    (h : IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + S) (.inl u)) :
        OracleComp (unifSpec + S) _) >>= f)
      (fun t => liftPred p t = true) n) (v : Fin (u + 1)) :
    IsQueryBoundP (f v) (fun t => liftPred p t = true) n := by
  have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 v
  have hF0 : liftPred p (Sum.inl u : (unifSpec + S).Domain) = false := rfl
  rw [hF0] at hqb; simpa using hqb

private theorem fb3aIsQueryBoundP_query_pos {ι : Type} {G_in : OracleSpec ι} {α : Type}
    [BitCodec G_in.Domain] [BitPair G_in]
    {ansB : G_in.Domain → ℕ} {gq : G_in.Domain} {n : ℕ}
    {f : { a : G_in.Range gq // ShortAnsAt G_in ansB gq a } →
      OracleComp (unifSpec + MainSecurity.specAnsAt G_in ansB) α}
    {p : G_in.Domain → Bool} (hp : p gq = true)
    (h : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in ansB) (.inr gq)) :
        OracleComp _ _) >>= f)
      (fun t => liftPred p t = true) n) : 0 < n := by
  have hT : liftPred p (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ansB).Domain) = true := by
    simp [liftPred, hp]
  rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).1 with hF | hPos
  · exact False.elim (hF hT)
  · exact hPos

private theorem fb3aIsQueryBoundP_query_step {ι : Type} {G_in : OracleSpec ι} {α : Type}
    [BitCodec G_in.Domain] [BitPair G_in]
    {ansB : G_in.Domain → ℕ} {gq : G_in.Domain} {n : ℕ}
    {f : { a : G_in.Range gq // ShortAnsAt G_in ansB gq a } →
      OracleComp (unifSpec + MainSecurity.specAnsAt G_in ansB) α}
    {p : G_in.Domain → Bool}
    (h : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in ansB) (.inr gq)) :
        OracleComp _ _) >>= f)
      (fun t => liftPred p t = true) n)
    (ans : { a : G_in.Range gq // ShortAnsAt G_in ansB gq a }) :
    IsQueryBoundP (f ans) (fun t => liftPred p t = true) (if p gq then n - 1 else n) := by
  have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 ans
  by_cases hp : p gq = true
  · have hT : liftPred p (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ansB).Domain) = true := by
      simp [liftPred, hp]
    rw [hT] at hqb; simpa [hp] using hqb
  · have hF : liftPred p (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ansB).Domain) = false := by
      simp [liftPred, hp]
    rw [hF] at hqb; simpa [hp] using hqb

private theorem fb3aAdv_query_qb_next {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {ans0 : G_in.Domain → ℕ}
    {c_A : RAMCfg r_A} {gq : G_in.Domain} {rem0 : List Bool}
    {ptr len outR outLen : Fin r_A}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hpreA : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A)
    (hFitsInA : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDecA : BitCodec.decode (α := G_in.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem0))
    {ans : G_in.Range gq} {out_R1 : List Bool}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ out_R1)
    (hOutLe : out_R1.length ≤ ans0 gq)
    (hCondA : Fits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧
      Fits w (c_A.data.regs outR +
        (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧
      (advQueryNext w c_A ptr len outR outLen
        (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).time ≤ T_A)
    {p : G_in.Domain → Bool} {n : ℕ}
    (hBnd : IsQueryBoundP (SimAns G_in ans0
      (ramExec (spec := G_in) w p_A T_A c_A)) (fun t => liftPred p t = true) n) :
    IsQueryBoundP (SimAns G_in ans0
      (ramExec (spec := G_in) w p_A T_A (advQueryNext w c_A ptr len outR outLen
        (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')))))
      (fun t => liftPred p t = true) (if p gq then n - 1 else n) := by
  have hShort : ShortAnsAt G_in ans0 gq ans := by
    change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤
      (BitCodec.encode gq).length + ans0 gq
    rw [hEnc]; simp; omega
  have hRawA := fb3aRamExec_query_raw (spec := G_in) w T_A c_A hpA hpreA hFitsInA hDecA
  rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hBnd
  simp only [restrictAnsAt, bind_map_left] at hBnd
  have hqb := fb3aIsQueryBoundP_query_step hBnd ⟨ans, hShort⟩
  dsimp only [advQueryNext] at hCondA ⊢
  simpa only [hCondA, and_self, ↓reduceIte] using hqb

/-- Stage-1 handle-loop + finish-phase evaluation tail shared across `fb3aAdvLoop_deq` and
`fb3aProg_obs_deq`. -/
private abbrev fb3aStage1Tail {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool)
    (advComp : OComp G_in Bool) (qFuel : ℕ) (snap1 : RAMSnapshot P.R₁.r) :
    OracleComp (unifSpec + (WBH ℓ Pt S)) Bool :=
  runRAMHandleLoop (W_chal := WBH ℓ Pt S) P.w RAMMacros.none P.R₁.handleP
    (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut advComp qFuel snap1 >>=
    fun p => evalRAMPhase (spec := WBH ℓ Pt S) P.w RAMMacros.none P.R₁.finishP
      P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q => pure (ws₁.cOut.decodeOut q.1)

/-- Observational interpreter evaluating a Stage-1 computation `comp` against `FB3AObsState`. -/
private abbrev fb3aObsEval {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt)
    (comp : OracleComp (unifSpec + (WBH ℓ Pt S)) Bool) (st : FB3AObsState P) :
    OCAnsKI S Bool :=
  simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
    (((simulateQ (fb3aObsLiftImpl P MP)
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) comp)).run st) >>= fb3aObsFinComp P S MP)

private theorem fb3aObsEval_bind {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {α : Type} (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt)
    (mx : OracleComp (unifSpec + (WBH ℓ Pt S)) α)
    (k : α → OracleComp (unifSpec + (WBH ℓ Pt S)) Bool) (st : FB3AObsState P) :
    fb3aObsEval P MP (mx >>= k) st =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        ((simulateQ (fb3aObsLiftImpl P MP)
          (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) mx)).run st) >>=
        fun p => fb3aObsEval P MP (k p.1) p.2 := by
  simp only [fb3aObsEval, simulateQ_bind, StateT.run_bind, bind_assoc]

private theorem fb3aObsEval_none {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt)
    (comp : OracleComp (unifSpec + (WBH ℓ Pt S)) Bool) :
    DEqKI S (pure false) (fb3aObsEval P MP comp none) := by
  dsimp only [fb3aObsEval]
  rw [simulateQ_bind]
  exact fb3aObsLift_none_deq P MP _ fun _ => by simp [fb3aObsFinComp]; exact DEqS.refl _

private theorem fb3aObsEval_unif {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + (WBH ℓ Pt S)) Bool)
    (st : FB3AObsState P) :
    fb3aObsEval P MP ((liftM (OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S)) (.inl u)) :
          OracleComp _ _) >>= k) st =
      (liftM (OracleSpec.query
          (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) (.inl u)) :
        OracleComp _ (unifSpec.Range u)) >>= fun v => fb3aObsEval P MP (k v) st := by
  rw [fb3aObsEval_bind]
  change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      ((fun v => (v, st)) <$>
        (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) :
          OracleComp (unifSpec + keyIndSpec S) _)) >>= _ = _
  simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]; rfl

private theorem fb3aStepGlueA_mul_succ (n0 nAns0 w q : ℕ) :
    fb3aStepGlueA n0 nAns0 w * (q + 1) =
      fb3aStepGlueA n0 nAns0 w * q + (42 * n0 + 21 * (n0 + nAns0) + 2 * w + 50) := by
  unfold fb3aStepGlueA; nat_ring

private theorem fb3aAdv_kindNext {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {K r_A w T_A : ℕ} {p_A : RAMProgram r_A} {ans0 : G_in.Domain → ℕ}
    {kindOf : G_in.Domain → Fin K} {rem : Fin K → ℕ}
    {c_A : RAMCfg r_A} {gq : G_in.Domain} {rem0 : List Bool} {ptr len outR outLen : Fin r_A}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hpreA : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A)
    (hFitsInA : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDecA : BitCodec.decode (α := G_in.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem0))
    {ans : G_in.Range gq} {out_R1 : List Bool}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ out_R1)
    (hOutLe : out_R1.length ≤ ans0 gq)
    (hCondA : Fits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧
      Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧
      (advQueryNext w c_A ptr len outR outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).time ≤ T_A)
    (hKindBnd : ∀ k : Fin K, IsQueryBoundP (SimAns G_in ans0
      (ramExec (spec := G_in) w p_A T_A c_A))
      (fun t => liftPred (fun q' => decide (kindOf q' = k)) t = true) (rem k)) :
    ∀ k' : Fin K, IsQueryBoundP (SimAns G_in ans0 (ramExec (spec := G_in) w p_A T_A
        (advQueryNext w c_A ptr len outR outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')))))
      (fun t => liftPred (fun q' => decide (kindOf q' = k')) t = true)
      (Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k') := fun k' => by
  have hqb := fb3aAdv_query_qb_next hpA hpreA hFitsInA hDecA hEnc hOutLe hCondA (hKindBnd k')
  by_cases hEqK : k' = kindOf gq
  · subst hEqK; simpa using hqb
  · rw [Function.update_of_ne hEqK]; simpa [Ne.symm hEqK] using hqb

/-- Bundled static side conditions for Bank-0 adversary loop & whole-program flat 2-stage
simulation (`fb3aProg_safe`, `fb3aProg_obs_deq`). -/
structure FB3AProgEnv {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ans0 : G_in.Domain → ℕ)
    (ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁) : Prop where
  hAns0Le : ∀ gq, ans0 gq ≤ P.nAns0
  hSR1Le : S_R1 ≤ bankSz P.w
  hSR2Le : S_R2 ≤ bankSz P.w
  hNE_W1 : ShortAnsNonemptyAt (WBH ℓ Pt S) (AnsBH ℓ Pt S)
  hDecEncG : ∀ gq : G_in.Domain,
    1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, [])
  hLenA : P.p_A.length < 2 ^ P.w
  hLen40_R1 : P.R₁.initP.length < 2 ^ 40 ∧ P.R₁.handleP.length < 2 ^ 40 ∧
    P.R₁.finishP.length < 2 ^ 40
  hLen40_R2 : P.R₂.initP.length < 2 ^ 40 ∧ P.R₂.handleP.length < 2 ^ 40 ∧
    P.R₂.finishP.length < 2 ^ 40
  hnKiFit : P.n_ki + 1 < 2 ^ P.w
  hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w
  hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w
  hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1
  hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords
  hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords
  hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
    P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
    P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
    P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w

section AdvLoopCommon

variable {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
  [BitCodec G_in.Domain] [BitPair G_in]
  {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {P : FB3AParams} {G : FB3AGeom P.w P.slotWords}
  {ans0 : G_in.Domain → ℕ}
  {ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool}
  {S_R1 S_R2 : ℕ}
  {S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁}

private abbrev fb3aAdvRelSt (st : FB3AR1RunSt P)
    (snap1 : RAMSnapshot P.R₁.r) (qFuel1 : ℕ) (c_A : RAMCfg P.r_A) (c_L : RAMCfg P.regs) : Prop :=
  FB3AAdvRel P st.cMp snap1 st.snap2 st.caps st.fuelBh st.c0 st.c1 qFuel1 c_A c_L

private theorem FB3AProgEnv.r1Env (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1) :
    FB3AR1Env S ℓ Pt P G S_R2 :=
  ⟨E.hSR2Le, E.hLen40_R2.2.1, E.hnKiFit, E.hLenFit, E.hTightAns, E.hSlot1⟩

private abbrev FB3AProgEnv.uInit (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1) : FB3AR1CallUnit P :=
  ⟨P.R₁.initP, 0, P.r1InitPC, P.advBasePC, by decide, rfl, E.hLen40_R1.1,
   P.prog_segments.2.2.2.2.2.2.2.1⟩

private abbrev FB3AProgEnv.uHandle (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1) : FB3AR1CallUnit P :=
  ⟨P.R₁.handleP, 1, P.r1HandlePC, P.advQRetPC, by decide, rfl, E.hLen40_R1.2.1,
   P.prog_segments.2.2.2.2.2.2.2.2.1⟩

private abbrev FB3AProgEnv.uFin (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1) : FB3AR1CallUnit P :=
  ⟨P.R₁.finishP, 2, P.r1FinPC, P.r1HaltPC, by decide, rfl, E.hLen40_R1.2.2,
   P.prog_segments.2.2.2.2.2.2.2.2.2.1⟩

private theorem fb3aAdvLoop_halt_prep (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    {maxTime_L qFuel1 : ℕ} {st : FB3AR1RunSt P} {rem : Fin S1.K → ℕ}
    {snap1 : RAMSnapshot P.R₁.r} {c_A_end : RAMCfg P.r_A} {c_L c_h : RAMCfg P.regs}
    {out_A : List Bool} {y : Bool}
    (hInv1 : S1.Inv_loop qFuel1 rem snap1) (hDecY : ∀ dOut : Bool, decodeOrDefault dOut out_A = y)
    (hpcH : c_h.pc = P.advHaltPC) (hRelH : fb3aAdvRelSt st snap1 qFuel1 c_A_end c_h)
    (hOutEq : unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = out_A)
    (hAPtrLt : c_h.data.regs regAPtr < bankSz P.w)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w) (htcH : c_h.touched = c_L.touched)
    (hTimeH : c_h.time + 10 ≤ maxTime_L) :
    let W₁ := WBH ℓ Pt S
    let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
    ∃ (c1_fin0 : RAMCfg P.R₁.r) (c_f0 : RAMCfg P.regs),
      ramLoad P.w snap1 (BitCodec.encode y) = some c1_fin0 ∧
      DetNonQuery P.w P.prog maxTime_L c_h c_f0 ∧
      c_f0.pc = P.r1FinPC + callOff2 P.R₁.finishP c1_fin0.pc ∧ c1_fin0.time = 0 ∧
      c_f0.time ≤ c_h.time + 10 ∧
      ramRunHaltsAt W₁ P.w P.R₁.finishP P.R₁.tFin S1.qFin (bankSz P.w) ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out σ => (∀ a ∈ σ.touched, a < S_R1) ∧
          ∃ b tail, BitCodec.decode (α := Bool) out = some (b, tail))
        P.R₁.tFin c1_fin0 ∧
      ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        P.R₁.finishP P.R₁.tFin ansW1 P.R₁.tFin c1_fin0 ∧
      st.rel c1_fin0 c_f0 ∧ (∀ a ∈ c_f0.touched, a < 4 * bankSz P.w) := by
  have hBkGe := G.bank_ge_32
  obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1pc, hc1t, _, hc1r, hMem1F0, hMemOutF0, _,
      hFrF0, _, hTcF0, htF0⟩ :=
    advHaltSeg_det P G (maxTime := maxTime_L) snap1 c_h hpcH hRelH.1 hRelH.memR1 hTimeH
  rw [hOutEq, hDecY false] at hLoadF0
  obtain ⟨hFinSup, hFinCan⟩ := S1.hFin qFuel1 rem snap1 y hInv1
  have hKeep : ∀ rg : Fin P.regs, rg.val ∉ ([3, 16, 45] : List ℕ) →
      c_f0.data.regs rg = c_h.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
    exact hFrF0 rg (by adv_ne) (by adv_ne) (by adv_ne)
  have hSysF0 : FB3ASysInv P c_f0.data := hRelH.1.of_eq
    (hKeep _ (by fb3aAdv_reg_val)) (hKeep _ (by fb3aAdv_reg_val)) (hKeep _ (by fb3aAdv_reg_val))
    (hKeep _ (by fb3aAdv_reg_val)) (hKeep _ (by fb3aAdv_reg_val)) (hKeep _ (by fb3aAdv_reg_val))
  exact ⟨c1_fin0, c_f0, hLoadF0, dAdvH, by rw [hpcF0, hc1pc, callOff2_zero, Nat.add_zero], hc1t, htF0,
    np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport E.hNE_W1 hLoadF0
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) E.hSR1Le) fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, htc, hdec⟩ := hFinSup o ho; exact ⟨out, c, rfl, ht, hq, htc, hdec⟩),
    hFinCan c1_fin0 hLoadF0,
    hRelH.toR1_of_keep hSysF0 (dAdvH.preserves_ramDataFits hRelH.2.1)
      (fun rg hGe => hKeep rg (by fb3aAdv_reg_val))
      (fun u hu => by rw [hMemOutF0 _ (Or.inr (by omega))]; exact hRelH.memR2 u hu) hc1r hMem1F0,
    fun a ha => by
      have ha1 := hTcF0 ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with (rfl | haH) | (rfl | rfl)
      · omega
      · exact hTcL a (htcH ▸ haH)
      · omega
      · omega⟩

private theorem fb3aAdvLoop_query_entry_prep (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    {T_A maxTime_L qFuel' : ℕ} {st : FB3AR1RunSt P} {rem : Fin S1.K → ℕ}
    {snap1 : RAMSnapshot P.R₁.r} {c_A : RAMCfg P.r_A} {c_L c_q : RAMCfg P.regs}
    {gq : G_in.Domain} {rem0 : List Bool} {ptr len outR outLen : Fin P.r_A} {k : ℕ}
    (hpA : P.p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hpreA : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A)
    (hFitsInA : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)))
    (hDecA : BitCodec.decode (α := G_in.Domain)
      (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem0))
    (hKindBnd : ∀ k : Fin S1.K, IsQueryBoundP (SimAns G_in ans0
      (ramExec (spec := G_in) P.w P.p_A T_A c_A))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k))
    (hInv1 : S1.Inv_loop (qFuel' + 1) rem snap1) (hGqLen : (BitCodec.encode gq).length ≤ P.n0)
    (hpcQ : c_q.pc = P.advQPC) (hRelQ : fb3aAdvRelSt st snap1 (qFuel' + 1) c_A c_q)
    (hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = BitCodec.encode gq)
    (hLenQ : c_q.data.regs regALen = (BitCodec.encode gq).length)
    (hSrcBank : c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen) ≤ bankSz P.w)
    (hAOutQ : c_q.data.regs regAOut = c_A.data.regs outR) (hRetQ : c_q.data.regs regRetIdx = k)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w) (htcQ : c_q.touched = c_L.touched)
    (hTimeQ : c_q.time + 42 * P.n0 + 27 ≤ maxTime_L) :
    let W₁ := WBH ℓ Pt S
    let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
    let rem' := Function.update rem (S1.kindOf gq) (rem (S1.kindOf gq) - 1)
    let tH_R1 := stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq
    ∃ (c1_load : RAMCfg P.R₁.r) (c_h0 : RAMCfg P.regs),
      ramLoad P.w snap1 (BitCodec.encode gq) = some c1_load ∧
      DetNonQuery P.w P.prog maxTime_L c_q c_h0 ∧
      c_h0.pc = P.r1HandlePC + callOff2 P.R₁.handleP c1_load.pc ∧ c1_load.time = 0 ∧
      c_h0.time ≤ c_q.time + 42 * (BitCodec.encode gq).length + 16 ∧
      c_h0.data.regs (sFuel1 fb3aJ0) = qFuel' ∧
      c_h0.data.regs regAdvSaveOut = c_A.data.regs outR ∧ c_h0.data.regs regAdvSaveRet = k ∧
      c_h0.data.regs regAdvSaveQLen = (BitCodec.encode gq).length ∧
      unpackWords P.w c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords) (BitCodec.encode gq).length = BitCodec.encode gq ∧
      (∀ addr < bankSz P.w, c_h0.data.mem addr = c_q.data.mem addr) ∧
      (∀ rg : Fin P.regs,
        rg ∉ ([sFuel1 fb3aJ0, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen,
          regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_h0.data.regs rg = c_q.data.regs rg) ∧
      0 < rem (S1.kindOf gq) ∧
      (∑ k : Fin S1.K, rem' k * S1.stepMax k) + S1.stepMax (S1.kindOf gq) =
        ∑ k : Fin S1.K, rem k * S1.stepMax k ∧
      tH_R1 ≤ S1.stepMax (S1.kindOf gq) ∧
      ramRunHaltsAt W₁ P.w P.R₁.handleP tH_R1 (S1.qKind (S1.kindOf gq)) (bankSz P.w) ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out σ => (∀ a ∈ σ.touched, a < S_R1) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws₁.game.decR gq out⟩ : Σ q', G_in.Range q') ∧
          out.length ≤ ans0 gq ∧ S1.Inv_loop qFuel' rem' σ)
        tH_R1 c1_load ∧
      ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        P.R₁.handleP tH_R1 ansW1 tH_R1 c1_load ∧
      st.rel c1_load c_h0 ∧ (∀ a ∈ c_h0.touched, a < 4 * bankSz P.w) := by
  have hSlotGq : wordsFor P.w (c_q.data.regs regALen) + 1 ≤ P.slotWords := by
    rw [hLenQ]; have := wordsFor_mono P.w hGqLen; have := E.hSlot0; bound_solve
  have hAdvQ := advQSeg_det P G (maxTime := maxTime_L) snap1 c_q hpcQ hRelQ.1 hRelQ.2.1 hSrcBank
    hSlotGq hRelQ.memR1 (by rw [hLenQ]; omega)
  rw [hRelQ.fuel1] at hAdvQ; simp only [Nat.succ_ne_zero, ↓reduceIte] at hAdvQ
  obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1pc, hc1t, _, hc1r, hSysH0, hFitsH0, hFuelH0,
    hSOH0, hSRH0, hSQLH0, hSlot0H0, hMem1H0, hMemLoH0, hMem2H0, hFrH0, _, hTcH0, htH0⟩ := hAdvQ
  rw [hUnpQ] at hLoad1 hSlot0H0; rw [hLenQ] at hSQLH0 htH0 hSlot0H0
  rw [hAOutQ] at hSOH0; rw [hRetQ] at hSRH0
  have hKindPos : 0 < rem (S1.kindOf gq) := by
    have hk0 := hKindBnd (S1.kindOf gq)
    rw [fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA,
      simulateQ_bind, simulateQ_spec_query] at hk0
    simp only [restrictAnsAt, bind_map_left] at hk0
    exact fb3aIsQueryBoundP_query_pos (by simp) hk0
  obtain ⟨hHdlSup, hHdlCan⟩ := S1.hHandle qFuel' rem snap1 gq hInv1 hKindPos hGqLen
  exact ⟨c1_load, c_h0, hLoad1, dAdvQ, by rw [hpcH0, hc1pc, callOff2_zero, Nat.add_zero], hc1t,
    by omega, by simpa using hFuelH0, hSOH0, hSRH0, hSQLH0, hSlot0H0, hMemLoH0, hFrH0, hKindPos,
    fb3aSumUpdate_add rem S1.stepMax (S1.kindOf gq) hKindPos, S1.hStepLe gq hGqLen,
    np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport E.hNE_W1 hLoad1
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) E.hSR1Le) fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, htc, henc, houtle, hinv⟩ := hHdlSup o ho
        exact ⟨out, c, rfl, ht, hq, htc, henc, houtle, hinv⟩),
    hHdlCan c1_load hLoad1,
    hRelQ.toR1_of_keep hSysH0 hFitsH0 (fun rg hGe => hFrH0 rg (by adv_nmem))
      (fun u hu => (hMem2H0 u hu).trans (hRelQ.memR2 u hu)) hc1r hMem1H0,
    fun a ha => (hTcH0 a ha).elim (fun h => hTcL a (htcQ ▸ h)) id⟩

private theorem fb3aAdvLoop_qret_prep (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    {maxTime_R1 maxTime_L qFuel' k : ℕ} {st st_ex : FB3AR1RunSt P}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {snap1 : RAMSnapshot P.R₁.r} {c_A : RAMCfg P.r_A} {c1_load c_R1_end : RAMCfg P.R₁.r}
    {c_q c_h0 c_ex : RAMCfg P.regs}
    {gq : G_in.Domain} {ans : G_in.Range gq} {out_R1 : List Bool} {ptr len outR outLen : Fin P.r_A}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q') = BitCodec.encode gq ++ out_R1)
    (hGqLen : (BitCodec.encode gq).length ≤ P.n0) (hOutLe : out_R1.length ≤ P.nAns0)
    (hNotGt : ¬ min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen)
    (hRelQ : fb3aAdvRelSt st snap1 (qFuel' + 1) c_A c_q)
    (hFuelH0 : c_h0.data.regs (sFuel1 fb3aJ0) = qFuel')
    (hSOH0 : c_h0.data.regs regAdvSaveOut = c_A.data.regs outR)
    (hSRH0 : c_h0.data.regs regAdvSaveRet = k)
    (hSQLH0 : c_h0.data.regs regAdvSaveQLen = (BitCodec.encode gq).length)
    (hSlot0H0 : unpackWords P.w c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hMemLoH0 : ∀ addr < bankSz P.w, c_h0.data.mem addr = c_q.data.mem addr)
    (hFrH0 : ∀ rg : Fin P.regs,
      rg ∉ ([sFuel1 fb3aJ0, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen,
        regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_h0.data.regs rg = c_q.data.regs rg)
    (hEx : FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 P.advQRetPC post_R1 st c1_load c_h0 out_R1 c_R1_end c_ex st_ex)
    (hDstBankA : c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + out_R1.length) ≤ bankSz P.w)
    (hTimeEx : c_ex.time + (21 * ((BitCodec.encode gq).length + out_R1.length) + 18) + (2 * P.w + 2) ≤ maxTime_L)
    (hDispFn : ∀ (c_mp' : ℕ) (snap1' : RAMSnapshot P.R₁.r) (snap2' : RAMSnapshot P.R₂.r)
        (caps' : SixCaps) (fuel_bh' c0' c1' qFuel1' : ℕ) (c_disp : RAMCfg P.regs),
      c_disp.pc = P.advDispPC → FB3ASysInv P c_disp.data → RAMDataFits P.w c_disp.data →
      c_disp.data.regs regRetIdx = k →
      c_disp.data.regs regSrcB = (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')).length →
      c_disp.data.regs fbCapR1Mp = c_mp' →
      (c_disp.data.regs fbCapR2Mp = caps'.1 ∧ c_disp.data.regs fbCapRo = caps'.2.1 ∧
        c_disp.data.regs fbCapSend = caps'.2.2.1 ∧ c_disp.data.regs fbCapRecv = caps'.2.2.2.1 ∧
        c_disp.data.regs fbCapOn = caps'.2.2.2.2.1 ∧ c_disp.data.regs fbCapTot = caps'.2.2.2.2.2) →
      (c_disp.data.regs fbBhTot = fuel_bh' ∧ c_disp.data.regs fbKindCnt0 = c0' ∧
        c_disp.data.regs fbKindCnt1 = c1') →
      c_disp.data.regs (sFuel1 fb3aJ0) = qFuel1' →
      (∀ i : Fin P.R₂.r, c_disp.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2'.data.regs i) →
      (∀ u < bankSz P.w, c_disp.data.mem (2 * bankSz P.w + u) = snap2'.data.mem u) →
      (∀ i : Fin P.R₁.r, c_disp.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = snap1'.data.regs i) →
      (∀ u < bankSz P.w, c_disp.data.mem (bankSz P.w + u) = snap1'.data.mem u) →
      (∀ j : Fin P.r_A, c_disp.data.regs (fA j) = c_A.data.regs j) →
      (∀ addr < bankSz P.w, c_disp.data.mem addr = writeWords c_A.data.mem (c_A.data.regs outR)
          (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))) addr) →
      c_disp.time + (2 * P.w + 2) ≤ maxTime_L →
      ∃ c_n : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime_L c_disp c_n ∧ c_n.pc = P.advBasePC + (c_A.pc + 1) ∧
        FB3AAdvRel P c_mp' snap1' snap2' caps' fuel_bh' c0' c1' qFuel1'
          (advQueryNext P.w c_A ptr len outR outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))) c_n ∧
        c_n.touched = c_disp.touched ∧ c_n.time ≤ c_disp.time + (2 * P.w + 2)) :
    ∃ c_n : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime_L c_ex c_n ∧ c_n.pc = P.advBasePC + (c_A.pc + 1) ∧
      fb3aAdvRelSt st_ex ⟨c_R1_end.data, c_R1_end.touched⟩ qFuel'
        (advQueryNext P.w c_A ptr len outR outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))) c_n ∧
      (∀ a ∈ c_n.touched, a < 4 * bankSz P.w) ∧
      c_n.time ≤ c_ex.time + (21 * ((BitCodec.encode gq).length + out_R1.length) + 18) + (2 * P.w + 2) := by
  have hwLo := G.hw_lo; have hLen0Fit := E.hLen0Fit; have hSlot0 := E.hSlot0
  have hOLeq : c_ex.data.regs regALen = out_R1.length := by
    have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)
    rw [hEx.hOutEq] at h; exact h.symm
  have hSOEx : c_ex.data.regs regAdvSaveOut = c_A.data.regs outR := (hEx.hPres _ (Or.inl rfl)).trans hSOH0
  have hSREx : c_ex.data.regs regAdvSaveRet = k := (hEx.hPres _ (Or.inr (Or.inl rfl))).trans hSRH0
  have hSQLEx : c_ex.data.regs regAdvSaveQLen = (BitCodec.encode gq).length := (hEx.hPres _ (Or.inr (Or.inr (Or.inl rfl)))).trans hSQLH0
  have hFuelEx : c_ex.data.regs (sFuel1 fb3aJ0) = qFuel' := (hEx.hPres _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hFuelH0
  have hSlot0Ex' : unpackWords P.w c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords) (c_ex.data.regs regAdvSaveQLen) = BitCodec.encode gq := by
    rw [hSQLEx]
    exact (unpackWords_congr P.w (fb3aAdvQSlot P.w P.slotWords) (BitCodec.encode gq).length
      fun j hj => hEx.hSlot0 j (by have := wordsFor_mono P.w hGqLen; omega)).trans hSlot0H0
  rcases hEx.hRel with ⟨hSysEx, hFitsEx, hMpEx, hR2MpEx, hRoEx, hSdEx, hRcEx, hOnEx, hTotEx,
    hBhEx, hC0Ex, hC1Ex, hEmb2Ex, hMem2Ex, hEmb1Ex, hMem1Ex⟩
  have hRet := advQRetSeg_det P G (maxTime := maxTime_L) c_ex (BitCodec.encode gq) hEx.hpc hSysEx
    hFitsEx hSlot0Ex' hEx.hOutB (by rw [hSOEx, hSQLEx, hOLeq]; exact hDstBankA)
    (by rw [hSQLEx]; have := wordsFor_mono P.w hGqLen; omega)
    (by rw [hSQLEx, hOLeq]; unfold Fits; omega) (by rw [hSQLEx, hOLeq]; omega)
  simp only [hNotGt, ↓reduceIte] at hRet
  obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hSrcBDisp, hMemDisp, hFrDisp, _,
    hTcDisp, htDisp⟩ := hRet
  rw [hEx.hOutEq] at hSrcBDisp hMemDisp; rw [hSOEx] at hMemDisp; rw [hSREx] at hRetDisp
  rw [hSQLEx, hOLeq] at htDisp
  have hKeepD : ∀ rg : Fin P.regs, rg.val ≥ 22 → c_disp.data.regs rg = c_ex.data.regs rg :=
    fun rg hGe => hFrDisp rg (by adv_nmem)
  have hWriteOut : ∀ addr, bankSz P.w ≤ addr →
      writeWords c_ex.data.mem (c_A.data.regs outR) (packBits P.w (BitCodec.encode gq ++ out_R1)) addr = c_ex.data.mem addr :=
    fun addr hge => writeWords_out _ _ _ _ (Or.inr (by rw [packBits_length (by omega), List.length_append]; omega))
  obtain ⟨c_n, dBin, hpcN, hRelN, htcN, htN⟩ :=
    hDispFn st_ex.cMp ⟨c_R1_end.data, c_R1_end.touched⟩ st_ex.snap2 st_ex.caps st_ex.fuelBh st_ex.c0 st_ex.c1 qFuel' c_disp
      hpcDisp hSysDisp hFitsDisp hRetDisp (hSrcBDisp.trans (by rw [hEnc]))
      ((hKeepD _ (by fb3aAdv_reg_val)).trans hMpEx)
      ⟨(hKeepD _ (by fb3aAdv_reg_val)).trans hR2MpEx, (hKeepD _ (by fb3aAdv_reg_val)).trans hRoEx,
       (hKeepD _ (by fb3aAdv_reg_val)).trans hSdEx, (hKeepD _ (by fb3aAdv_reg_val)).trans hRcEx,
       (hKeepD _ (by fb3aAdv_reg_val)).trans hOnEx, (hKeepD _ (by fb3aAdv_reg_val)).trans hTotEx⟩
      ⟨(hKeepD _ (by fb3aAdv_reg_val)).trans hBhEx, (hKeepD _ (by fb3aAdv_reg_val)).trans hC0Ex,
       (hKeepD _ (by fb3aAdv_reg_val)).trans hC1Ex⟩
      ((hKeepD _ (by fb3aAdv_reg_val)).trans hFuelEx)
      (fun i => (hKeepD _ (by fb3aAdv_reg_val)).trans (hEmb2Ex i))
      (fun u hu => by rw [hMemDisp, hWriteOut _ (by omega)]; exact hMem2Ex u hu)
      (fun i => (hKeepD _ (by fb3aAdv_reg_val)).trans (hEmb1Ex i))
      (fun u hu => by rw [hMemDisp, hWriteOut _ (by omega)]; exact hMem1Ex u hu)
      (fun j => (hKeepD _ (by fb3aAdv_reg_val)).trans
        ((hEx.hPres _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))).trans
          ((hFrH0 _ (by adv_nmem)).trans (hRelQ.regA j))))
      (fun addr haddr => by
        rw [hMemDisp, hEnc]; unfold writeWords; split_ifs with hIn
        · rfl
        · exact (hEx.hMemLo addr haddr).trans ((hMemLoH0 addr haddr).trans (hRelQ.memA addr haddr)))
      (by omega)
  exact ⟨c_n, dRet.trans dBin, hpcN, hRelN, fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hEx.hTc a) id, by omega⟩

private theorem fb3aProg_boot_prep (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ => 2 ^ 20) q)
    {T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀)
    (hTimeB : 19 ≤ maxTime_L) :
    let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
    ∃ (c_boot : RAMCfg P.regs) (tI cI wI : ℕ) (c_R2_0 : RAMCfg P.R₂.r),
      DetNonQuery P.w P.prog maxTime_L c₀ c_boot ∧
      c_boot.pc = P.r2InitPC + relocR2Off P.R₂.initP c_R2_0.pc ∧ c_boot.time = 19 ∧
      (∀ a ∈ c_boot.touched, a < 4 * bankSz P.w) ∧ (∀ a, c_boot.data.mem a = 0) ∧
      c_boot.data.regs (sFuel1 fb3aJ0) = P.qFuel1 ∧ c_boot.data.regs fbCapR1Mp = P.c_R1_cap ∧
      c_boot.data.regs fbBhTot = P.qTot_bh_cap ∧ c_boot.data.regs fbKindCnt0 = P.cnt0_cap ∧
      c_boot.data.regs fbKindCnt1 = P.cnt1_cap ∧
      (∀ i : Fin P.R₁.r, c_boot.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = 0) ∧
      (∀ j : Fin P.r_A, c_boot.data.regs (fA j) = 0) ∧
      tI ≤ P.R₂.tInit ∧ tI ≤ T_R2_tot ∧ cI ≤ P.c_R2_cap ∧ wI ≤ W_R2_tot ∧
      ramLoad P.w (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ()) = some c_R2_0 ∧
      c_R2_0.time = 0 ∧ RAMDataFits P.w c_R2_0.data ∧ FB3AR2Rel P caps₀ c_R2_0 c_boot ∧
      ramRunHaltsAt (WKI ℓ Pt S) P.w P.R₂.initP tI tI S_R2 ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun _ snap' => KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ P.qTot_bh_cap P.cnt0_cap
          P.cnt1_cap (T_R2_tot - tI) (P.c_R2_cap - cI) (W_R2_tot - wI) snap') tI c_R2_0 ∧
      ramCanonQueriesWhere (WKI ℓ Pt S) P.w (fun _ qbs => match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        P.R₂.initP tI ansB tI c_R2_0 ∧
      ramMPrimCountAt (WKI ℓ Pt S) P.w P.R₂.initP tI ansB tI cI c_R2_0 ∧
      ramMPrimWordsAt (WKI ℓ Pt S) P.w P.R₂.initP tI ansB tI wI c_R2_0 := by
  intro caps₀
  have hwLo := G.hw_lo; have hBkGe := G.bank_ge_32
  obtain ⟨c_boot, dBoot, hpcB, htB, _, htcB, hmemB, hSysB, hFitsB, hBankB, hFuelB, hCap1B, hCap2B,
    hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB, hBhTotB, hCnt0B, hCnt1B, hEmb2B, hEmb1B,
    hAdvRegB⟩ := bootSeg_det P G (maxTime := maxTime_L) c₀ hLoad₀ hTimeB
  rcases E.hCapsFit with ⟨hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10⟩
  have hMinEq : ∀ x, x < 2 ^ P.w → min x (2 ^ P.w - 1) = x := fun x hx => by omega
  rw [hMinEq _ hF0] at hFuelB; rw [hMinEq _ hF1] at hCap1B; rw [hMinEq _ hF2] at hCap2B
  rw [hMinEq _ hF3] at hCapRoB; rw [hMinEq _ hF4] at hCapSdB; rw [hMinEq _ hF5] at hCapRcB
  rw [hMinEq _ hF6] at hCapOnB; rw [hMinEq _ hF7] at hCapTotB; rw [hMinEq _ hF8] at hBhTotB
  rw [hMinEq _ hF9] at hCnt0B; rw [hMinEq _ hF10] at hCnt1B
  obtain ⟨tI, cI, wI, htIDecl, htILe, hcILe, hwILe, ⟨c_R2_0, hLoad20, hHI2⟩, hCan2, hCnt2, hWds2⟩ := hKindChain
  obtain ⟨c_R2_0', hLoad20', hc20pc, hc20t, _, _, hc20r, hc20m⟩ := fb3aRamLoad_unit_empty (r := P.R₂.r) (w := P.w) (by omega)
  have hEq20 : c_R2_0' = c_R2_0 := Option.some.inj (hLoad20'.symm.trans hLoad20); subst hEq20
  exact ⟨c_boot, tI, cI, wI, c_R2_0', dBoot, by rw [hpcB, hc20pc, relocR2Off_zero, Nat.add_zero], htB,
    fun a ha => by rw [htcB] at ha; simp at ha; subst ha; omega, fun a => congrFun hmemB a,
    hFuelB, hCap1B, hBhTotB, hCnt0B, hCnt1B, hEmb1B, hAdvRegB, htIDecl, htILe, hcILe, hwILe,
    hLoad20, hc20t, ramDataFits_ramLoad (ramDataFits_empty P.w P.R₂.r) hLoad20,
    ⟨hSysB, hFitsB, hBankB, hCap2B, hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB,
     fun i => (hEmb2B i).trans (hc20r i).symm, fun u _ => by rw [hmemB, hc20m]⟩,
    fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ (hs : ∀ a ∈ _, a < S_R2) a ha => lt_of_lt_of_le (hs a ha) E.hSR2Le) hHI2,
    fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCan2 c_R2_0' hLoad20),
    fb3aRamMPrimCountAt_mono_ans hAnsLe (hCnt2 c_R2_0' hLoad20),
    fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWds2 c_R2_0' hLoad20)⟩

private theorem fb3aProg_r1Init_prep (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    {c_R2_end : RAMCfg P.R₂.r} {c_boot c_r1_0 : RAMCfg P.regs} {caps₁ : SixCaps}
    {T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (hmemB : ∀ a, c_boot.data.mem a = 0) (hCap1B : c_boot.data.regs fbCapR1Mp = P.c_R1_cap)
    (hBhTotB : c_boot.data.regs fbBhTot = P.qTot_bh_cap)
    (hCnt0B : c_boot.data.regs fbKindCnt0 = P.cnt0_cap)
    (hCnt1B : c_boot.data.regs fbKindCnt1 = P.cnt1_cap)
    (hEmb1B : ∀ i : Fin P.R₁.r, c_boot.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = 0)
    (hpcR10 : c_r1_0.pc = P.r1InitPC) (hRel2_0 : FB3AR2Rel P caps₁ c_R2_end c_r1_0)
    (hMemOutR10 : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
      c_r1_0.data.mem addr = c_boot.data.mem addr)
    (hPresR10 : ∀ rg, IsR2PreservedReg P rg → c_r1_0.data.regs rg = c_boot.data.regs rg) :
    let W₁ := WBH ℓ Pt S
    let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
    let st₁ : FB3AR1RunSt P :=
      ⟨P.c_R1_cap, ⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap,
       T_R2_rem, c_R2_rem, W_R2_rem⟩
    ∃ c_R1_0 : RAMCfg P.R₁.r,
      ramLoad P.w (RAMSnapshot.empty P.R₁.r) (BitCodec.encode ()) = some c_R1_0 ∧
      c_r1_0.pc = P.r1InitPC + callOff2 P.R₁.initP c_R1_0.pc ∧ c_R1_0.time = 0 ∧
      RAMDataFits P.w c_R1_0.data ∧
      ramRunHaltsAt W₁ P.w P.R₁.initP P.R₁.tInit S1.qInit (bankSz P.w) ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun _ σ => (∀ a ∈ σ.touched, a < S_R1) ∧ S1.Inv_loop P.qFuel1 S1.counts σ)
        P.R₁.tInit c_R1_0 ∧
      st₁.rel c_R1_0 c_r1_0 := by
  have hwLo := G.hw_lo
  obtain ⟨c_R1_0, hLoad10, hc10pc, hc10t, _, _, hc10r, hc10m⟩ := fb3aRamLoad_unit_empty (r := P.R₁.r) (w := P.w) (by omega)
  rcases hRel2_0 with ⟨hSys, hFits, _, hR2Mp, hRo, hSd, hRc, hOn, hTot, hEmb2, hMem2⟩
  exact ⟨c_R1_0, hLoad10, by rw [hpcR10, hc10pc, callOff2_zero, Nat.add_zero], hc10t,
    ramDataFits_ramLoad (ramDataFits_empty P.w P.R₁.r) hLoad10,
    np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport E.hNE_W1 hLoad10
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) E.hSR1Le) fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, htc, hinv⟩ := S1.hInitHalts o ho; exact ⟨out, c, rfl, ht, hq, htc, hinv⟩),
    ⟨hSys, hFits, (hPresR10 fbCapR1Mp (by simp [IsR2PreservedReg])).trans hCap1B,
     hR2Mp, hRo, hSd, hRc, hOn, hTot,
     (hPresR10 fbBhTot (by simp [IsR2PreservedReg])).trans hBhTotB,
     (hPresR10 fbKindCnt0 (by simp [IsR2PreservedReg])).trans hCnt0B,
     (hPresR10 fbKindCnt1 (by simp [IsR2PreservedReg])).trans hCnt1B,
     hEmb2, hMem2,
     fun i => (hPresR10 _ (by unfold IsR2PreservedReg; repeat (first | (left; exact ⟨i, rfl⟩) | right))).trans
       ((hEmb1B i).trans (hc10r i).symm),
     fun u hu => by rw [hMemOutR10 _ (Or.inl (by omega)), hmemB, hc10m]⟩⟩

include G in
private theorem fb3aProg_adv_prep {st_ex : FB3AR1RunSt P}
    {c_A0 : RAMCfg P.r_A} {c_R1_end : RAMCfg P.R₁.r} {c_boot c_r1_0 c_adv0 : RAMCfg P.regs}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hmemB : ∀ a, c_boot.data.mem a = 0) (hFuelB : c_boot.data.regs (sFuel1 fb3aJ0) = P.qFuel1)
    (hAdvRegB : ∀ j : Fin P.r_A, c_boot.data.regs (fA j) = 0)
    (hMemOutR10 : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
      c_r1_0.data.mem addr = c_boot.data.mem addr)
    (hPresR10 : ∀ rg, IsR2PreservedReg P rg → c_r1_0.data.regs rg = c_boot.data.regs rg)
    (hpcAdv0 : c_adv0.pc = P.advBasePC) (hRel1_1 : st_ex.rel c_R1_end c_adv0)
    (hMemLoAdv0 : ∀ addr < bankSz P.w, c_adv0.data.mem addr = c_r1_0.data.mem addr)
    (hPresAdv0 : ∀ rg, IsR1PreservedReg P rg → c_adv0.data.regs rg = c_r1_0.data.regs rg) :
    c_adv0.pc = P.advBasePC + c_A0.pc ∧ c_A0.time = 0 ∧ RAMDataFits P.w c_A0.data ∧
    fb3aAdvRelSt st_ex ⟨c_R1_end.data, c_R1_end.touched⟩ P.qFuel1 c_A0 c_adv0 := by
  have hwLo := G.hw_lo
  obtain ⟨c_A0', hLoadA0', hcA0pc, hcA0t, _, _, hcA0r, hcA0m⟩ := fb3aRamLoad_unit_empty (r := P.r_A) (w := P.w) (by omega)
  have hEqA0 : c_A0' = c_A0 := Option.some.inj (hLoadA0'.symm.trans hLoadA0); subst hEqA0
  exact ⟨by rw [hpcAdv0, hcA0pc, Nat.add_zero], hcA0t,
    ramDataFits_ramLoad (ramDataFits_empty P.w P.r_A) hLoadA0,
    FB3AAdvRel.of_r1 hRel1_1
      ((hPresAdv0 _ (by simp [IsR1PreservedReg])).trans ((hPresR10 _ (by simp [IsR2PreservedReg])).trans hFuelB))
      (fun j => (hPresAdv0 _ (by simp [IsR1PreservedReg])).trans
        ((hPresR10 _ (by simp [IsR2PreservedReg])).trans ((hAdvRegB j).trans (hcA0r j).symm)))
      (fun addr haddr => by rw [hMemLoAdv0 addr haddr, hMemOutR10 addr (Or.inl (by omega)), hmemB, hcA0m])⟩

end AdvLoopCommon

/-- Any terminating Bank-1 `R₁` execution whose canonical query buffers forbid `false :: _`
emits `0` `MPrimGA` (`clsPredTwoSum 0`) queries along all `restrictAnsAt` paths. -/
private theorem fb3aIsQueryBoundP_zero_mp_of_onlyBh {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r w maxTime Q S_mem : ℕ} {p : RAMProgram r}
    {ansW : (WBH ℓ Pt S).Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt (WBH ℓ Pt S) w p maxTime Q S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere (WBH ℓ Pt S) w
        (fun _ bs => match bs with | false :: _ => False | _ => True) p maxTime ansW fuel c →
      RAMDataFits w c.data →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := WBH ℓ Pt S) ansW)
          (ramExec (spec := WBH ℓ Pt S) w p maxTime c))
        (fun t => liftPred (clsPredTwoSum 0) t = true) 0
  | 0, _, hH, _, _ => False.elim hH
  | fuel + 1, c, hH, hCan, hFits => by
      let W₁ := WBH ℓ Pt S
      have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := W₁) ansW
          (ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c) := hH.2.2.2.2.2 .fault
      cases hp : p[c.pc]? with
      | none => exact False.elim (hNoFault (by simp [ramStepWithin, hp, supportAnsAt]))
      | some instr =>
          have hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime := by
            by_contra hN; exact hNoFault (by simp [ramStepWithin, hp, hN, supportAnsAt])
          have hT1 : c.time + 1 ≤ maxTime := by cases instr <;> (simp [ramInstrPreCost] at hPre; omega)
          have hlt : c.time < maxTime := by omega
          have hStepDet : ∀ c' : RAMCfg r,
              ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c = pure (.next c') →
              IsQueryBoundP (simulateQ (restrictAnsAt (spec := W₁) ansW) (ramExec (spec := W₁) w p maxTime c))
                (fun t => liftPred (clsPredTwoSum 0) t = true) 0 := fun c' hSt => by
            have hMem : RAMStep.next c' ∈ supportAnsAt (spec := W₁) ansW (ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c) := by
              rw [hSt]; simp [supportAnsAt]
            rw [ramExec_step w p maxTime c hlt, hSt, pure_bind]
            exact fb3aIsQueryBoundP_zero_mp_of_onlyBh (hH.2.2.2.2.2 (.next c') hMem) (hCan.2 (.next c') hMem)
              ((ramDataFits_ramStepWithin hFits (supportAnsAt_subset_support ansW _ hMem)).1 c' rfl)
          cases instr with
          | const d v =>
              have hFv : Fits w v := by by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp, hPre, hN, supportAnsAt])
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hFv, hlt]; rfl)
          | bin op d i j =>
              have hFv : Fits w (op.eval (c.data.regs i) (c.data.regs j)) := by
                by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp, hPre, hN, supportAnsAt])
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hFv, hlt]; rfl)
          | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hlt]; rfl)
          | «macro» _ _ _ _ _ =>
              exact False.elim (hNoFault (by simp [ramStepWithin, ramStep, RAMMacros.none, hp, supportAnsAt]))
          | halt ptr len =>
              have hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
                by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp, hPre, hN, supportAnsAt])
              have hPreH : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime := by simp [ramInstrPreCost] at hPre; omega
              rw [ramExec_step w p maxTime c hlt]; simp [ramStepWithin, ramStep, hp, hPre, hFitsIn, hPreH]
          | rand d s =>
              rw [fb3aRamExec_rand_raw (spec := W₁) w maxTime c hp hT1 (hFits.1 s), simulateQ_bind, simulateQ_spec_query]
              simp only [restrictAnsAt]
              refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
              simp only [liftPred, Bool.false_eq_true, ↓reduceIte]
              have hFv : Fits w v.val := by unfold Fits; have := v.isLt; have := hFits.1 s; unfold Fits at this; omega
              have hMem : RAMStep.next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ ∈
                  supportAnsAt (spec := W₁) ansW (ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c) := by
                unfold ramStepWithin ramStep
                simp only [hp, ramInstrPreCost, hT1, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                exact ⟨v, by simp [restrictAnsAt], by simp [hFv, hT1]⟩
              exact fb3aIsQueryBoundP_zero_mp_of_onlyBh (hH.2.2.2.2.2 (.next _) hMem) (hCan.2 (.next _) hMem)
                ((ramDataFits_ramStepWithin hFits (supportAnsAt_subset_support ansW _ hMem)).1 _ rfl)
          | query ptr len outR outLen =>
              have hPreQ : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime := by simpa [ramInstrPreCost] using hPre
              have hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
                by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp, ramInstrPreCost, hPreQ, hN, supportAnsAt])
              cases hDec : BitCodec.decode (α := W₁.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none => exact False.elim (hNoFault (by simp [ramStepWithin, ramStep, hp, ramInstrPreCost, hPreQ, hFitsIn, hDec, supportAnsAt]))
              | some qrem =>
                  rcases qrem with ⟨mp | gq, rem⟩
                  · exfalso; have hNF := hCan.1; simp only [hp] at hNF; have hNF' := hNF (by omega)
                    cases hbs : unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len) with
                    | nil => rw [hbs] at hDec; simp [BitCodec.decode] at hDec
                    | cons b tl =>
                        cases b with
                        | false => rw [hbs] at hNF'; exact hNF'
                        | true =>
                            rw [hbs] at hDec
                            change (BitCodec.decode (α := (BhGA S ℓ).Domain) tl).map (fun (x, r) => (Sum.inr x, r)) = some (.inl mp, rem) at hDec
                            cases hd0 : BitCodec.decode (α := (BhGA S ℓ).Domain) tl <;> simp [hd0] at hDec
                  · rw [fb3aRamExec_query_raw (spec := W₁) w maxTime c hp hPreQ hFitsIn hDec, simulateQ_bind, simulateQ_spec_query]
                    simp only [restrictAnsAt, bind_map_left]
                    refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [liftPred, clsPredTwoSum]), fun ans => ?_⟩
                    simp only [liftPred, clsPredTwoSum, Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨hF1, hF2, hTA, hMem, hH', hFits'⟩ := ramRunHaltsAt_query_ans hp hPreQ hFitsIn hDec hH hFits ans.2
                    simp only [hF1, hF2, hTA, and_self, ↓reduceIte]
                    exact fb3aIsQueryBoundP_zero_mp_of_onlyBh hH' (hCan.2 (.next _) hMem) hFits'

section AdvLoopDrivers

variable {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
  [BitCodec G_in.Domain] [BitPair G_in]
  {S : Setup} {ℓ : ℕ} {Pt : Type}

/-- Parametric Bank-0 adversary loop `SafeFromP` (`noHkdf : Bool`) lifting with per-kind
split-aware time accounting and Catch-C early-abort safety (`sFuel1 = 0` or `out_R1.length > nAns0`
→ `abortPC`). -/
private theorem fb3aAdvLoop_safe [BitCodec Pt] {P : FB3AParams} {G : FB3AGeom P.w P.slotWords}
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    {ans0 : G_in.Domain → ℕ}
    {ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool}
    {S_R1 S_R2 : ℕ}
    {S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁}
    (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    {noHkdf : Bool}
    (hOnlyBhHandle : noHkdf = true →
      ∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (gq : G_in.Domain),
        S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) → (BitCodec.encode gq).length ≤ P.n0 →
        RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) P.w
          (fun _ bs => match bs with | false :: _ => False | _ => True)
          P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq)
          (AnsBH ℓ Pt S) snap (BitCodec.encode gq))
    (hOnlyBhFin : noHkdf = true →
      ∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (bOut : Bool),
        S1.Inv_loop qRem rem snap →
        RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) P.w
          (fun _ bs => match bs with | false :: _ => False | _ => True)
          P.R₁.finishP P.R₁.tFin
          (AnsBH ℓ Pt S) snap (BitCodec.encode bOut))
    {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A qFuel1 : ℕ} {st : FB3AR1RunSt P} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A ans0 fuel_A c_A →
      (∀ k : Fin S1.K, IsQueryBoundP
        (SimAns G_in ans0 (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      RAMDataFits P.w c_A.data → RAMDataFits P.w snap1.data → RAMDataFits P.w st.snap2.data →
      S1.Inv_loop qFuel1 rem snap1 → st.loopW S ℓ Pt S_R2 →
      (noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st.fuelBh st.c0 st.c1 st.snap2) →
      fb3aAdvRelSt st snap1 qFuel1 c_A c_L →
      c_L.pc = P.advBasePC + c_A.pc → (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        st.timeRem P + 22 * P.nIO + 240 ≤ maxTime_L →
      SafeFromP P.w P.n_ki P.prog ansB maxTime_L (4096 * st.cMp + st.wR2) c_L noHkdf
  | 0, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel_A + 1, qFuel1, st, rem, snap1, c_A, c_L,
      hHalts, hCanon, hKindBnd, hFitsA, hFitsS1, hFitsS2, hInv1, hLoop2,
      hNoLoop2, hRel, hpcL, hTcL, hTime => by
      have hTcSub : ∀ {t : Finset ℕ}, t ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w) →
          ∀ a ∈ t, a < 4 * bankSz P.w :=
        fun ht a ha => (Finset.mem_union.1 (ht ha)).elim (hTcL a) (fun h1 => by rw [Finset.mem_Ico] at h1; omega)
      cases fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G (keyIndAnsBudget S)
          ans0 E.hDecEncG E.hLenA (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel hpcL (by omega) with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          exact SafeFromP.of_detNonQuery dNQ (fb3aAdvLoop_safe ansB hAnsLe E hOnlyBhHandle hOnlyBhFin
            hH' hC' (fun k => by rw [← hExecA]; exact hKindBnd k)
            hF' hFitsS1 hFitsS2 hInv1 hLoop2 hNoLoop2 hRel' hpc' (hTcSub hTc') (by omega))
      | randStep d s nextA nextL hpL hRegS hFitS hTimeL hNextLDef hExecA _ hBr =>
          refine SafeFromP.of_rand hpL hTimeL (by rw [hRegS]; exact hFitS) fun v => ?_
          let v' : Fin (c_A.data.regs s + 1) := ⟨v.val, by rw [← hRegS]; exact v.isLt⟩
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v'
          have hKindV : ∀ k : Fin S1.K, IsQueryBoundP (SimAns G_in ans0
              (ramExec (spec := G_in) P.w P.p_A T_A (nextA v')))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := fun k => by
            have hk0 := hKindBnd k; rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            simp only [restrictAnsAt] at hk0; exact fb3aIsQueryBoundP_unif_step hk0 v'
          rw [← hNextLDef v']
          exact fb3aAdvLoop_safe ansB hAnsLe E hOnlyBhHandle hOnlyBhFin hH' hC' hKindV
            hF' hFitsS1 hFitsS2 hInv1 hLoop2 hNoLoop2 hRel' hpc' (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h _ hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1t, htF0, hFinH, hFinCan, hRelF0, hTcF0'⟩ :=
            fb3aAdvLoop_halt_prep E (maxTime_L := maxTime_L) hInv1 hDecY hpcH hRelH hOutEq hAPtrLt hTcL htcH (by omega)
          refine SafeFromP.of_detNonQuery (dToH.trans dAdvH) ?_
          rw [show 4096 * st.cMp + st.wR2 = 0 + 4096 * st.cMp + st.wR2 by omega]
          exact fb3aR1Phase_safe E.r1Env ansB hAnsLe E.uFin hFinH hFinCan
            (fun hNH => fb3aIsQueryBoundP_zero_mp_of_onlyBh hFinH
              (hOnlyBhFin hNH qFuel1 rem snap1 y hInv1 c1_fin0 hLoadF0) (ramDataFits_ramLoad hFitsS1 hLoadF0))
            (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hNoLoop2 hRelF0 hpcF0 hTcF0' (by rw [hc1t]; omega)
            fun _ _ c_ex st_ex hEx hNoLoopEx => by
              have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) hEx.hLe
              have hRemEx : 2 * st_ex.tR2 + 12 * st_ex.cR2 + 140 * st_ex.caps.2.2.2.2.2 ≤ st_ex.timeRem P := by
                unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2; omega
              have := hEx.hOutB; have := hEx.hTimeR1.2; have := hEx.hTimeEx
              rcases hEx.hRel with ⟨hSysE, hFitsE, _, hR2MpE, hRoE, hSdE, hRcE, hOnE, hTotE, _, _, _, hEmb2E, hMem2E, _, _⟩
              exact fb3aR2Fin_roundtrip_safeP P G ansB hAnsLe S_R2 E.hSR2Le E.hLen40_R2.2.2 E.hnKiFit
                (W_other := 0 + 4096 * st_ex.cMp) c_ex hEx.hpc hSysE hFitsE hEx.hFitsS2
                ⟨hR2MpE, hRoE, hSdE, hRcE, hOnE, hTotE⟩ hEmb2E hMem2E (by omega) hEx.hTc hEx.hLoop hNoLoopEx
                (by rw [hc1t] at *; omega)
      | queryExit gq rem0 ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ
          hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          refine SafeFromP.of_detNonQuery dToQ ?_
          cases qFuel1 with
          | zero =>
              obtain ⟨c_ab, dAb, hpcAb, hDataAb, hTcAb, htAb⟩ :=
                advQSeg_abort_zero P (maxTime := maxTime_L) c_q hpcQ hRelQ.1 hRelQ.fuel1 (by omega)
              exact SafeFromP.of_detNonQuery dAb
                (abortSeg_safe_and_exec_gen (n_ki := P.n_ki) (noHkdf := noHkdf)
                  G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo P.prog_segments.2.1 ansB c_ab hpcAb
                  (hDataAb ▸ hRelQ.1.1) (hDataAb ▸ hRelQ.1.2.1)
                  (fun a ha => hTcL a (htcQ ▸ hTcAb ▸ ha)) (by omega)).1
          | succ qFuel' =>
              have hGlueASplit := fb3aStepGlueA_mul_succ P.n0 P.nAns0 P.w qFuel'
              obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1t, htH0, hFuelH0, hSOH0, hSRH0,
                hSQLH0, hSlot0H0, hMemLoH0, hFrH0, hKindPos, hSumDec, hStepMaxLe, hHdlH, hHdlCan,
                hRelH0, hTcH0'⟩ :=
                fb3aAdvLoop_query_entry_prep E (maxTime_L := maxTime_L)
                  hpA hpreA hFitsInA hDecA hKindBnd hInv1 hGqLen hpcQ hRelQ hUnpQ hLenQ hSrcBank
                  hAOutQ hRetQ hTcL htcQ (by omega)
              refine SafeFromP.of_detNonQuery dAdvQ ?_
              rw [show 4096 * st.cMp + st.wR2 = 0 + 4096 * st.cMp + st.wR2 by omega]
              exact fb3aR1Phase_safe E.r1Env ansB hAnsLe E.uHandle hHdlH hHdlCan
                (fun hNH => fb3aIsQueryBoundP_zero_mp_of_onlyBh hHdlH
                  (hOnlyBhHandle hNH qFuel' rem snap1 gq hInv1 hKindPos hGqLen c1_load hLoad1)
                  (ramDataFits_ramLoad hFitsS1 hLoad1))
                (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hNoLoop2 hRelH0 hpcH0 hTcH0' (by rw [hc1t]; omega)
                fun out_R1 c_R1_end c_ex st_ex hEx hNoLoopEx => by
                  have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) hEx.hLe
                  have := hEx.hTimeR1.2; have := hEx.hTimeEx
                  by_cases hGt : min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen
                  · obtain ⟨c_ab, dAb, hpcAb, hSysAb, hTcAb, htAb⟩ :=
                      advQRetSeg_abort_gt P (maxTime := maxTime_L) c_ex hEx.hpc hEx.hRel.1 hGt (by rw [hc1t] at *; omega)
                    exact SafeFromP.of_detNonQuery dAb
                      (abortSeg_safe_and_exec_gen (n_ki := P.n_ki) (noHkdf := noHkdf)
                        G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo P.prog_segments.2.1 ansB c_ab hpcAb
                        hSysAb.1 hSysAb.2.1 (hTcAb ▸ hEx.hTc) (by rw [hc1t] at *; omega)).1
                  · have hOutLeAns : out_R1.length ≤ ans0 gq := hEx.hPost.2.2.1
                    have hOutLe : out_R1.length ≤ P.nAns0 := hOutLeAns.trans (E.hAns0Le gq)
                    let ans := ws₁.game.decR gq out_R1
                    have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ out_R1 := hEx.hPost.2.1.symm
                    obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ := hRetAns ans out_R1 hEnc hOutLeAns
                    obtain ⟨c_n, dPost, hpcN, hRelN, hTcN, htN⟩ :=
                      fb3aAdvLoop_qret_prep E (maxTime_L := maxTime_L) (ptr := ptr) (len := len) (outLen := outLen)
                        hEnc hGqLen hOutLe hGt hRelQ hFuelH0 hSOH0 hSRH0 hSQLH0
                        hSlot0H0 hMemLoH0 hFrH0 hEx hDstBankA (by rw [hc1t] at *; omega) hDispFn
                    refine SafeFromP.of_detNonQuery dPost ?_
                    rw [show 0 + 4096 * st_ex.cMp + st_ex.wR2 = 4096 * st_ex.cMp + st_ex.wR2 by omega]
                    exact fb3aAdvLoop_safe ansB hAnsLe E hOnlyBhHandle hOnlyBhFin
                      hHA' hCA' (fb3aAdv_kindNext hpA hpreA hFitsInA hDecA hEnc hOutLeAns ⟨hF1A, hF2A, htANext.2⟩ hKindBnd)
                      hFA' hEx.hFitsR1 hEx.hFitsS2 hEx.hPost.2.2.2 hEx.hLoop hNoLoopEx hRelN hpcN hTcN
                      (by dsimp only at htANext ⊢; rw [hc1t] at *; omega)

/-- Bank-0 adversary loop `DEqS` simulation threading `Inv_honest` (via `fb3aR1Phase_deq`'s
`supportHonest` witness) so neither `sFuel1 = 0`, `fbCapR1Mp = 0`, nor `out_R1.length > nAns0`
ever fires! -/
private theorem fb3aAdvLoop_deq
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ans0 : G_in.Domain → ℕ}
    {ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool}
    {S_R1 S_R2 : ℕ}
    {S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁}
    (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    (dOut_A : Bool) {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A qFuel1 : ℕ} {st : FB3AR1RunSt P} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A ans0 fuel_A c_A →
      IsQueryBoundP (SimAns G_in ans0 (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun _ => true) t = true) qFuel1 →
      (∀ k : Fin S1.K, IsQueryBoundP (SimAns G_in ans0 (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
        (fb3aStage1Tail P ws₁ (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A) qFuel1 snap1))
        (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp →
      RAMDataFits P.w c_A.data → RAMDataFits P.w snap1.data → RAMDataFits P.w st.snap2.data →
      S1.Inv_loop qFuel1 rem snap1 → S1.Inv_honest qFuel1 rem snap1 →
      st.loopW S ℓ Pt S_R2 → KindObsLoop S ℓ MP P.w P.nIO P.R₂ st.fuelBh st.c0 st.c1 st.snap2 →
      fb3aAdvRelSt st snap1 qFuel1 c_A c_L →
      c_L.pc = P.advBasePC + c_A.pc → (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        st.timeRem P + 22 * P.nIO + 240 ≤ maxTime_L →
      DEqKI S (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
          (decodeExecBool <$> simulateQ (restrictAnsAt (spec := WKI ℓ Pt S) (AnsKI ℓ Pt S))
            (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_L)))
        (fb3aObsEval P MP
          (fb3aStage1Tail P ws₁ (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A) qFuel1 snap1)
          st.obs)
  | 0, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel_A + 1, qFuel1, st, rem, snap1, c_A, c_L,
      hHalts, hCanon, hTotBnd, hKindBnd, hMpBnd, hFitsA, hFitsS1, hFitsS2,
      hInv1, hHon1, hLoop2, hObs2, hRel, hpcL, hTcL, hTime => by
      let W₁ := WBH ℓ Pt S; let ansK := keyIndAnsBudget S
      let decA : Option (List Bool × RAMCfg P.r_A) → Bool := fb3aDecOptBool dOut_A
      have hTcSub : ∀ {t : Finset ℕ}, t ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w) →
          ∀ a ∈ t, a < 4 * bankSz P.w :=
        fun ht a ha => (Finset.mem_union.1 (ht ha)).elim (hTcL a) (fun h1 => by rw [Finset.mem_Ico] at h1; omega)
      cases fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK ans0 E.hDecEncG E.hLenA
          (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel hpcL (by omega) with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          rw [dNQ.ramExec_eq, hExecA]; rw [hExecA] at hTotBnd hMpBnd
          exact fb3aAdvLoop_deq hPt MP hP hSpqr E dOut_A
            hH' hC' hTotBnd (fun k => by rw [← hExecA]; exact hKindBnd k) hMpBnd hF' hFitsS1 hFitsS2
            hInv1 hHon1 hLoop2 hObs2 hRel' hpc' (hTcSub hTc') (by omega)
      | randStep d s nextA nextL _ _ _ _ _ hExecA hSimL hBr =>
          rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query, hExecA]
          dsimp only [fb3aStage1Tail]; rw [map_bind, fb3aRunRAMHandleLoop_query_inl, bind_assoc]
          have hTotV : ∀ v, IsQueryBoundP (SimAns G_in ans0 (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun _ => true) t = true) qFuel1 := fun v => by
            have ht0 := hTotBnd; rw [hExecA, simulateQ_bind, simulateQ_spec_query] at ht0
            simp only [restrictAnsAt] at ht0; exact fb3aIsQueryBoundP_unif_step ht0 v
          have hKindV : ∀ v (k : Fin S1.K), IsQueryBoundP (SimAns G_in ans0 (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := fun v k => by
            have hk0 := hKindBnd k; rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            simp only [restrictAnsAt] at hk0; exact fb3aIsQueryBoundP_unif_step hk0 v
          have hMpV : ∀ v, IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
              (fb3aStage1Tail P ws₁ (decA <$> ramExec (spec := G_in) P.w P.p_A T_A (nextA v)) qFuel1 snap1))
              (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp := fun v => by
            have hm0 := hMpBnd; dsimp only [fb3aStage1Tail] at hm0
            rw [hExecA, map_bind, fb3aRunRAMHandleLoop_query_inl, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hm0
            simp only [restrictHonest] at hm0; exact fb3aIsQueryBoundP_unif_step hm0 v
          have hSimUnif : fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S) (.inl (c_A.data.regs s)) =
              (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl (c_A.data.regs s))) :
                OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (unifSpec.Range (c_A.data.regs s))) := by
            have h := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr (W := keyIndSpec S) ansK
              (liftM (OracleSpec.query (spec := unifSpec + (WKI ℓ Pt S)) (.inl (c_A.data.regs s))))
            simpa [ansK, restrictAnsAt, simMPrimAdv] using h.symm
          rw [hSimUnif, fb3aObsEval_unif]
          refine DEqS.bind (DEqS.refl _) fun v => ?_
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v
          exact fb3aAdvLoop_deq hPt MP hP hSpqr E dOut_A
            hH' hC' (hTotV v) (hKindV v) (hMpV v) hF' hFitsS1 hFitsS2 hInv1 hHon1 hLoop2 hObs2
            hRel' hpc' (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h hExecA hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1t, htF0, hFinH, hFinCan, hRelF0, hTcF0'⟩ :=
            fb3aAdvLoop_halt_prep E (maxTime_L := maxTime_L) hInv1 hDecY hpcH hRelH hOutEq hAPtrLt hTcL htcH (by omega)
          rw [(dToH.trans dAdvH).ramExec_eq]
          dsimp only [fb3aStage1Tail] at hMpBnd ⊢; rw [hExecA, map_pure] at hMpBnd ⊢
          dsimp only [fb3aDecOptBool] at hMpBnd ⊢
          rw [hDecY dOut_A, fb3aRunRAMHandleLoop_pure, pure_bind] at hMpBnd ⊢; dsimp only at hMpBnd ⊢
          let K_rest_fin : Option (List Bool × RAMCfg P.R₁.r) → OComp W₁ Bool := fun o =>
            (match o with | none => pure ([], RAMSnapshot.empty P.R₁.r) | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩)) >>=
              fun q => pure (ws₁.cOut.decodeOut q.1)
          have hUnfoldFin : (evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin snap1 (ws₁.cAOut.encode y) >>=
              fun q => pure (ws₁.cOut.decodeOut q.1)) = (ramExec (spec := W₁) P.w P.R₁.finishP P.R₁.tFin c1_fin0 >>= K_rest_fin) := by
            rw [S1.hAOutEnc, fb3aEvalRAMPhase_eq_bind_ramExec hLoadF0, bind_assoc]
            exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by cases o <;> simp [K_rest_fin]
          rw [hUnfoldFin] at hMpBnd ⊢; rw [fb3aObsEval_bind]
          exact fb3aR1Phase_deq E.r1Env hPt MP hP hSpqr E.uFin (K_rest := K_rest_fin)
            (K_exit := fun p => fb3aObsEval P MP (K_rest_fin p.1) p.2)
            (fun o => by dsimp only [fb3aObsEval, K_rest_fin]; cases o <;> (simp [fb3aObsFinComp]; exact DEqS.refl _))
            hFinH hFinCan hMpBnd (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hObs2 hRelF0
            hpcF0 hTcF0' (by rw [hc1t]; omega)
            fun out_R1 _ c_ex st_ex hEx _ _ _ => by
              have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) hEx.hLe
              have hRemEx : 2 * st_ex.tR2 + 12 * st_ex.cR2 + 140 * st_ex.caps.2.2.2.2.2 ≤ st_ex.timeRem P := by
                unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2; omega
              have := hEx.hOutB; have := hEx.hTimeR1.2; have := hEx.hTimeEx
              dsimp only [fb3aObsEval, K_rest_fin]; simp only [pure_bind, simulateQ_pure, StateT.run_pure, S1.hOutDec]
              rcases hEx.hRel with ⟨hSysE, hFitsE, _, hR2MpE, hRoE, hSdE, hRcE, hOnE, hTotE, _, _, _, hEmb2E, hMem2E, _, _⟩
              exact fb3aR2Fin_roundtrip_obs P G hPt MP hP hSpqr S_R2 E.hSR2Le E.hLen40_R2.2.2 E.hnKiFit c_ex
                (decodeOrDefault false out_R1) hEx.hpc hSysE hFitsE hEx.hFitsS2
                ⟨hR2MpE, hRoE, hSdE, hRcE, hOnE, hTotE⟩ hEmb2E hMem2E (by omega) (by rw [hEx.hOutEq]) hEx.hTc hEx.hLoop
                (by rw [hc1t] at *; omega)
      | queryExit gq rem0 ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ
          hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          have hRawA := fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA
          have hFuelPos : 0 < qFuel1 := by
            have ht0 := hTotBnd; rw [hRawA, simulateQ_bind, simulateQ_spec_query] at ht0
            simp only [restrictAnsAt, bind_map_left] at ht0; exact fb3aIsQueryBoundP_query_pos rfl ht0
          obtain ⟨qFuel', rfl⟩ : ∃ q', qFuel1 = q' + 1 := ⟨qFuel1 - 1, by omega⟩
          have hGlueASplit := fb3aStepGlueA_mul_succ P.n0 P.nAns0 P.w qFuel'
          obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1t, htH0, hFuelH0, hSOH0, hSRH0, hSQLH0,
            hSlot0H0, hMemLoH0, hFrH0, hKindPos, hSumDec, hStepMaxLe, hHdlH, hHdlCan, hRelH0, hTcH0'⟩ :=
            fb3aAdvLoop_query_entry_prep E (maxTime_L := maxTime_L)
              hpA hpreA hFitsInA hDecA hKindBnd hInv1 hGqLen hpcQ hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ hTcL htcQ (by omega)
          let tH_R1 := stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq
          rw [(dToQ.trans dAdvQ).ramExec_eq]
          let contA : G_in.Range gq → OComp G_in Bool := fun a => decA <$>
            (let bits := BitCodec.encode (⟨gq, a⟩ : Σ q' : G_in.Domain, G_in.Range q')
             let ws := packBits P.w bits; let cN := advQueryNext P.w c_A ptr len outR outLen bits
             if Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ cN.time ≤ T_A then
               ramExec (spec := G_in) P.w P.p_A T_A cN
             else pure none)
          let K_rest_q : Option (List Bool × RAMCfg P.R₁.r) → OComp W₁ Bool := fun o =>
            let (outBits, snap1') := match o with
              | none => ([], RAMSnapshot.empty P.R₁.r)
              | some (out, c') => (out, ⟨c'.data, c'.touched⟩)
            fb3aStage1Tail P ws₁ (contA (ws₁.game.decR gq outBits)) qFuel' snap1'
          have hUnfold : fb3aStage1Tail P ws₁ (decA <$> ramExec (spec := G_in) P.w P.p_A T_A c_A) (qFuel' + 1) snap1 =
              (ramExec (spec := W₁) P.w P.R₁.handleP tH_R1 c1_load >>= K_rest_q) := by
            dsimp only [fb3aStage1Tail]
            rw [hRawA, map_bind, fb3aRunRAMHandleLoop_query_inr_succ, S1.hEncQ,
              fb3aEvalRAMPhase_eq_bind_ramExec hLoad1, bind_assoc, bind_assoc]
            exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
              cases o <;> simp [K_rest_q, contA, fb3aStage1Tail, advQueryNext]
          rw [hUnfold] at hMpBnd ⊢; rw [fb3aObsEval_bind]
          exact fb3aR1Phase_deq E.r1Env hPt MP hP hSpqr E.uHandle (K_rest := K_rest_q)
            (K_exit := fun p => fb3aObsEval P MP (K_rest_q p.1) p.2)
            (fun o => fb3aObsEval_none P MP (K_rest_q o))
            hHdlH hHdlCan hMpBnd (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hObs2 hRelH0
            hpcH0 hTcH0' (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex st_ex hEx hHonR1 hMpRest hObsEx => by
              have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) hEx.hLe
              have := hEx.hTimeR1.2; have := hEx.hTimeEx
              obtain ⟨hEncHon, hOutLe, hHonNext⟩ := S1.hHandleHonest qFuel' rem snap1 gq hHon1 hKindPos hGqLen _
                (fb3aMem_supportHonest_evalRAMPhase hLoad1 hHonR1)
              dsimp only at hOutLe
              have hOLeq : c_ex.data.regs regALen = out_R1.length := by
                have h := unpackWords_length (w := P.w) (by have := G.hw_lo; omega) c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)
                rw [hEx.hOutEq] at h; exact h.symm
              have hNotGt : ¬ (min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen) := by
                have := Nat.two_pow_pos P.w; have := E.hAns0Le gq; have := E.hLen0Fit
                rw [Nat.min_eq_left (by omega)]; omega
              let ans := ws₁.game.decR gq out_R1
              have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ out_R1 := hEncHon.symm
              obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ := hRetAns ans out_R1 hEnc hOutLe
              obtain ⟨c_n, dPost, hpcN, hRelN, hTcN, htN⟩ :=
                fb3aAdvLoop_qret_prep E (maxTime_L := maxTime_L) (ptr := ptr) (len := len) (outLen := outLen)
                  hEnc hGqLen (hOutLe.trans (E.hAns0Le gq)) hNotGt hRelQ hFuelH0 hSOH0 hSRH0 hSQLH0
                  hSlot0H0 hMemLoH0 hFrH0 hEx hDstBankA (by rw [hc1t] at *; omega) hDispFn
              rw [dPost.ramExec_eq]
              have hCondA : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧
                  Fits P.w (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧
                  (advQueryNext P.w c_A ptr len outR outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).time ≤ T_A :=
                ⟨hF1A, hF2A, htANext.2⟩
              have hContAEq : contA ans = decA <$> ramExec (spec := G_in) P.w P.p_A T_A
                  (advQueryNext P.w c_A ptr len outR outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))) := by
                dsimp only [contA]; simp only [hCondA, and_self, ↓reduceIte]
              dsimp only [K_rest_q] at hMpRest ⊢; rw [hContAEq] at hMpRest ⊢
              exact fb3aAdvLoop_deq hPt MP hP hSpqr E dOut_A hHA' hCA'
                (by simpa using fb3aAdv_query_qb_next hpA hpreA hFitsInA hDecA hEnc hOutLe hCondA hTotBnd)
                (fb3aAdv_kindNext hpA hpreA hFitsInA hDecA hEnc hOutLe hCondA hKindBnd)
                hMpRest hFA' hEx.hFitsR1 hEx.hFitsS2 hEx.hPost.2.2.2 hHonNext hEx.hLoop hObsEx hRelN hpcN hTcN
                (by dsimp only [advQueryNext] at htANext ⊢; rw [hc1t] at *; omega)

end AdvLoopDrivers

/-- Whole-program `SafeFrom` certificate for `P.prog` starting from `ramLoad ... () = some c₀`
(`bootSeg → r2InitSeg → r1InitSeg → advSeg → advHaltSeg → r1FinSeg → r1HaltSeg → r2FinSeg →
finalHaltSeg`). -/
theorem fb3aProg_safe {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords}
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    {ans0 : G_in.Domain → ℕ} {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool}
    {S_R1 S_R2 : ℕ}
    {S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁}
    (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    {noHkdf : Bool}
    (hOnlyBhInit : noHkdf = true → RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) P.w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        P.R₁.initP P.R₁.tInit (AnsBH ℓ Pt S)
        (RAMSnapshot.empty P.R₁.r) (BitCodec.encode ()))
    (hOnlyBhHandle : noHkdf = true →
      ∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (gq : G_in.Domain),
        S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) → (BitCodec.encode gq).length ≤ P.n0 →
        RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) P.w
          (fun _ bs => match bs with | false :: _ => False | _ => True)
          P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq)
          (AnsBH ℓ Pt S) snap (BitCodec.encode gq))
    (hOnlyBhFin : noHkdf = true →
      ∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (bOut : Bool),
        S1.Inv_loop qRem rem snap →
        RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) P.w
          (fun _ bs => match bs with | false :: _ => False | _ => True)
          P.R₁.finishP P.R₁.tFin
          (AnsBH ℓ Pt S) snap (BitCodec.encode bOut))
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hNoChain : noHkdf = true →
      KindNoHkdfChain S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap ansB P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A ans0 T_A c_A0)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP (SimAns G_in ans0
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueR1Mp * P.c_R1_cap + fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀) :
    SafeFromP P.w P.n_ki P.prog ansB maxTime_L (4096 * P.c_R1_cap + W_R2_tot) c₀ noHkdf := by
  obtain ⟨c_boot, tI, cI, wI, c_R2_0, dBoot, hpcB, htB, htcB, hmemB, hFuelB, hCap1B, hBhTotB,
    hCnt0B, hCnt1B, hEmb1B, hAdvRegB, htIDecl, htILe, hcILe, hwILe, hLoad20, hc20t, hF20, hRel20,
    hHI2, hCan2, hCnt2, hWds2⟩ :=
    fb3aProg_boot_prep E ansB hAnsLe (maxTime_L := maxTime_L) hKindChain hLoad₀ (by omega)
  have hNoInitExec : noHkdf = true → NoMPrimHkdfFree (SimAns (WKI ℓ Pt S) ansB
        (ramExec (spec := WKI ℓ Pt S) P.w P.R₂.initP tI c_R2_0)) := fun hNH => by
    have h1 := (hNoChain hNH).1
    rwa [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2, noMPrimHkdfFree_map_iff] at h1
  obtain ⟨_, _, _, _, hR2InitP, _⟩ := P.prog_segments
  refine SafeFromP.of_detNonQuery dBoot ?_
  rw [show 4096 * P.c_R1_cap + W_R2_tot = (4096 * P.c_R1_cap + (W_R2_tot - wI)) + wI by omega]
  exact fb3aR2Phase_safeP P G (phIdx := 0) (by decide) rfl E.hLen40_R2.1 E.hnKiFit hR2InitP
    hHI2 hCan2 hCnt2 hWds2 hNoInitExec hF20 hRel20 hpcB htcB (by dsimp only; rw [hc20t, htB]; omega)
    fun out_R2 c_R2_end c_r1_0 caps₁ _ _ hMem20 hpcR10 hLoop2_0 hFS2_0 hRel2_0 _ _ _ _ hCap1Le
        htR10 hTcR10 hMemOutR10 hPresR10 => by
      have hNoLoop2_0 : noHkdf = true →
          KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ P.qTot_bh_cap P.cnt0_cap P.cnt1_cap ⟨c_R2_end.data, c_R2_end.touched⟩ := fun hNH => by
        have hMemEval20 : (out_R2, (⟨c_R2_end.data, c_R2_end.touched⟩ : RAMSnapshot P.R₂.r)) ∈
            support (SimAns (WKI ℓ Pt S) ansB
              (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.initP
                P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ()))) := by
          rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2, support_map, Set.mem_image]
          exact ⟨some (out_R2, c_R2_end), hMem20, rfl⟩
        exact (hNoChain hNH).2 (out_R2, ⟨c_R2_end.data, c_R2_end.touched⟩) hMemEval20
      let st₁ : FB3AR1RunSt P :=
        ⟨P.c_R1_cap, ⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap,
         T_R2_tot - tI, P.c_R2_cap - cI, W_R2_tot - wI⟩
      have hSt1Rem : st₁.timeRem P = fb3aStepGlueR1Mp * P.c_R1_cap +
          fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
          2 * (T_R2_tot - tI) + 12 * (P.c_R2_cap - cI) + 140 * caps₁.2.2.2.2.2 := by
        unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2; dsimp only [st₁]; omega
      obtain ⟨c_R1_0, hLoad10, hpcR10', hc10t, hF10, hR1InitH, hRel10⟩ :=
        fb3aProg_r1Init_prep E (T_R2_rem := T_R2_tot - tI) (c_R2_rem := P.c_R2_cap - cI)
          (W_R2_rem := W_R2_tot - wI) hmemB hCap1B hBhTotB hCnt0B hCnt1B hEmb1B hpcR10 hRel2_0 hMemOutR10 hPresR10
      refine SafeFromP.mono_words (W₁ := 0 + 4096 * st₁.cMp + st₁.wR2) ?_ (by dsimp [st₁]; omega)
      exact fb3aR1Phase_safe E.r1Env ansB hAnsLe E.uInit (st := st₁) hR1InitH (S1.hInitCanon c_R1_0 hLoad10)
        (fun hNH => fb3aIsQueryBoundP_zero_mp_of_onlyBh hR1InitH (hOnlyBhInit hNH c_R1_0 hLoad10) hF10)
        hF10 hFS2_0 hLoop2_0 hNoLoop2_0 hRel10 hpcR10' hTcR10
        (by dsimp only at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
        fun _ c_R1_end c_adv0 st_ex hEx hNoLoop2_1 => by
          have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) hEx.hLe
          have := hEx.hTimeR1.2; have := hEx.hTimeEx
          obtain ⟨hpcAdv0', hcA0t, hFA0, hRelAdv0⟩ :=
            fb3aProg_adv_prep (G := G) hLoadA0 hmemB hFuelB hAdvRegB hMemOutR10 hPresR10
              hEx.hpc hEx.hRel hEx.hMemLo hEx.hPres
          rw [show 0 + 4096 * st_ex.cMp + st_ex.wR2 = 4096 * st_ex.cMp + st_ex.wR2 by omega]
          exact fb3aAdvLoop_safe ansB hAnsLe E hOnlyBhHandle hOnlyBhFin
            hHaltsA0 hCanonA0 hKindBnd0 hFA0 hEx.hFitsR1 hEx.hFitsS2 hEx.hPost.2 hEx.hLoop hNoLoop2_1
            hRelAdv0 hpcAdv0' hEx.hTc
            (by dsimp only at htR10 hCap1Le; rw [hc10t] at *; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)

/-- Whole-program observational `deqOnAnsAt` theorem for `P.prog`, equating
`simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (evalOracleRAM P.w RAMMacros.none P.prog false maxTime_L ())`
with `fb3aObsInitComp >>= StateT(fb3aObsLiftImpl) (simMPrimAdv (R₁.evalKernel A_ram)) >>= fb3aObsFinComp`! -/
theorem fb3aProg_obs_deq {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ans0 : G_in.Domain → ℕ} {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool}
    {S_R1 S_R2 : ℕ}
    {S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁}
    (E : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1)
    (dOut_A : Bool)
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hObsChain : KindObsChain S ℓ MP P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A ans0 T_A c_A0)
    (hTotBnd0 : IsQueryBoundP (SimAns G_in ans0 (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun _ => true) t = true) P.qFuel1)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP (SimAns G_in ans0
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hMpKernel : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
        (P.R₁.evalKernel P.w RAMMacros.none ws₁
          (fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) () P.qFuel1))
      (fun t => liftPred (clsPredTwoSum 0) t = true) P.c_R1_cap)
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueR1Mp * P.c_R1_cap + fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L) :
    let A_ram : Unit → OComp G_in Bool :=
      fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()
    let B₁ : OComp (BhGA S ℓ) Bool :=
      simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1)
    deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalOracleRAM P.w RAMMacros.none P.prog false maxTime_L ()))
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B₁).run st₀) >>= fb3aObsFinComp P S MP) := by
  intro A_ram B₁
  let W₁ := WBH ℓ Pt S; let ansK := keyIndAnsBudget S
  let ansB : (WKI ℓ Pt S).Domain → ℕ :=
    ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let caps₀ : SixCaps :=
    (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hwLo := G.hw_lo
  obtain ⟨c₀, hLoad₀, _, _, _, _, _, _⟩ := fb3aRamLoad_unit_empty (r := P.regs) (w := P.w) (by omega)
  obtain ⟨c_boot, tI, cI, wI, c_R2_0, dBoot, hpcB, htB, htcB, hmemB, hFuelB, hCap1B, hBhTotB,
    hCnt0B, hCnt1B, hEmb1B, hAdvRegB, htIDecl, htILe, hcILe, hwILe, hLoad20, hc20t, hF20, hRel20,
    hHI2_ansB, hCan2, hCnt2, hWds2⟩ :=
    fb3aProg_boot_prep E ansB
      (fun q => by rcases q with _ | kq; exact le_rfl; dsimp [ansB, ansBudgetSum]; unfold ansK keyIndAnsBudget; omega)
      (maxTime_L := maxTime_L) hKindChain hLoad₀ (by omega)
  unfold deqOnAnsAt
  rw [fb3aEvalOracleRAM_eq_map_ramExec hLoad₀, fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK, dBoot.ramExec_eq]
  obtain ⟨_, _, _, _, hR2InitP, _⟩ := P.prog_segments
  unfold fb3aObsInitComp
  rw [simulateQ_bind, simulateQ_bind,
    fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀,
    fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB, runRestrictedSixCaps_map]
  conv_rhs => rw [simulateQ_map, bind_map_left]
  let F_init : List Bool → RAMSnapshot P.R₂.r → SixCaps →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
    fun _ snap2 caps₁ => fb3aObsEval P MP
      (P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1)
      (some (snap2, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))
  have hPhase2Deq := fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 0) (by decide) rfl
    E.hLen40_R2.1 E.hnKiFit hR2InitP (maxTime_L := maxTime_L) (F_cont := F_init) hHI2_ansB hCan2 hCnt2
    hWds2 hF20 hRel20 hpcB htcB (by dsimp only; rw [hc20t, htB]; omega)
    fun out_R2 c_R2_end c_r1_0 caps₁ hMemS hpcR10 hLoop2_0 hFS2_0 hRel2_0 _ _ hCap1Le htR10 hTcR10
        hMemOutR10 hPresR10 => by
      have hMemCap : some ((out_R2, (⟨c_R2_end.data, c_R2_end.touched⟩ : RAMSnapshot P.R₂.r)), caps₁) ∈
          support (SimAns (keyIndSpec S) ansK (fb3aRunPhaseCapMP P.n_ki MP
              (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.initP
                P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ())) caps₀)) := by
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀,
          fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB, runRestrictedSixCaps_map,
          simulateQ_map, support_map, Set.mem_image]
        exact ⟨some (some (out_R2, c_R2_end), caps₁), hMemS, rfl⟩
      have hObs2_0 : KindObsLoop S ℓ MP P.w P.nIO P.R₂ P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
          ⟨c_R2_end.data, c_R2_end.touched⟩ :=
        hObsChain _ (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
      let st₁ : FB3AR1RunSt P :=
        ⟨P.c_R1_cap, ⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap,
         T_R2_tot - tI, P.c_R2_cap - cI, W_R2_tot - wI⟩
      have hSt1Rem : st₁.timeRem P = fb3aStepGlueR1Mp * P.c_R1_cap +
          fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
          2 * (T_R2_tot - tI) + 12 * (P.c_R2_cap - cI) + 140 * caps₁.2.2.2.2.2 := by
        unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2; dsimp only [st₁]; omega
      obtain ⟨c_R1_0, hLoad10, hpcR10', hc10t, hF10, hR1InitH, hRel10⟩ :=
        fb3aProg_r1Init_prep E (T_R2_rem := T_R2_tot - tI) (c_R2_rem := P.c_R2_cap - cI)
          (W_R2_rem := W_R2_tot - wI) hmemB hCap1B hBhTotB hCnt0B hCnt1B hEmb1B hpcR10 hRel2_0 hMemOutR10 hPresR10
      let K_rest_init : Option (List Bool × RAMCfg P.R₁.r) → OComp W₁ Bool :=
        fun o => fb3aStage1Tail P ws₁ (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A0) P.qFuel1
          (match o with | none => RAMSnapshot.empty P.R₁.r | some (_, c') => ⟨c'.data, c'.touched⟩)
      have hKernEq : P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1 =
          (ramExec (spec := W₁) P.w P.R₁.initP P.R₁.tInit c_R1_0 >>= K_rest_init) := by
        unfold OracleRAMTransducer.evalKernel
        rw [S1.hInEnc, show ([] : List Bool) = BitCodec.encode () from rfl,
          fb3aEvalRAMPhase_eq_bind_ramExec hLoad10, bind_assoc]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
          cases o <;> (dsimp only [K_rest_init, fb3aStage1Tail, A_ram]
                       rw [pure_bind, fb3aEvalOracleRAM_eq_map_ramExec hLoadA0])
      dsimp only [F_init]; rw [hKernEq, fb3aObsEval_bind]
      exact fb3aR1Phase_deq E.r1Env hPt MP hP hSpqr E.uInit (st := st₁) (K_rest := K_rest_init)
        (K_exit := fun p => fb3aObsEval P MP (K_rest_init p.1) p.2)
        (fun o => fb3aObsEval_none P MP (K_rest_init o))
        hR1InitH (S1.hInitCanon c_R1_0 hLoad10) (by rw [← hKernEq]; exact hMpKernel) hF10 hFS2_0
        hLoop2_0 hObs2_0 hRel10 hpcR10' hTcR10
        (by dsimp only at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
        fun _ c_R1_end c_adv0 st_ex hEx hHon1_0 hMpRest hObs2_1 => by
          have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) hEx.hLe
          have := hEx.hTimeR1.2; have := hEx.hTimeEx
          obtain ⟨hpcAdv0', hcA0t, hFA0, hRelAdv0⟩ :=
            fb3aProg_adv_prep (G := G) hLoadA0 hmemB hFuelB hAdvRegB hMemOutR10 hPresR10
              hEx.hpc hEx.hRel hEx.hMemLo hEx.hPres
          exact fb3aAdvLoop_deq hPt MP hP hSpqr E dOut_A
            hHaltsA0 hCanonA0 hTotBnd0 hKindBnd0 hMpRest hFA0 hEx.hFitsR1 hEx.hFitsS2 hEx.hPost.2
            (S1.hInitHonest _ (fb3aMem_supportHonest_evalRAMPhase hLoad10 hHon1_0)) hEx.hLoop
            hObs2_1 hRelAdv0 hpcAdv0' hEx.hTc
            (by dsimp only at htR10 hCap1Le; rw [hc10t] at *; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)
  have hDecExecEq : fb3aDecOptBool (r := P.regs) false = decodeExecBool :=
    funext fun o => by cases o <;> rfl
  conv_lhs => rw [hDecExecEq, simulateQ_map]
  conv_rhs => rw [bind_assoc]
  exact hPhase2Deq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
    cases o with
    | none =>
        simp only [Option.map_none, simulateQ_pure, pure_bind]
        exact fb3aObsEval_none P MP (P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1)
    | some p =>
        rcases p with ⟨o_ex, caps₁⟩
        cases o_ex with
        | none =>
            exfalso
            exact fb3aNone_not_mem_support_ramExec_of_halts hHI2_ansB
              (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ caps₀
                (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ ho))
        | some oc =>
            rcases oc with ⟨out_R, c_R_end⟩
            dsimp only [Option.map, F_init, fb3aObsEval, B₁]
            simp only [simulateQ_pure, pure_bind]; exact DEqS.refl _)

end AdvLoopAndProg

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv
