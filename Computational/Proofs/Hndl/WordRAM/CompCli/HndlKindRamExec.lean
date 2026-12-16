/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import HndlKindLoopWithin, HndlKindChainWithin, HndlKindObsLoop, HndlKindObsChain, hndlKeyIndAnsBudget, hndlKeyIndAnsChal appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlBhAnsBudget appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv -- proof-setup: allow-public-import FB3AParams, FB3AGeom, SafeFrom, fb3aObsInitComp, fb3aObsLiftImpl, fb3aObsFinComp, fb3aStepGlueBh, fb3aStepGlueA appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt appear in public signatures
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# HNDL Flat 3-Bank Whole-Program Execution & Observational Simulation (`HndlKindRamExec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Adapts `FlatBank3AbortExec{R2,R1,Adv}` to HNDL answer budgets (`hndlKeyIndAnsBudget`,
`hndlKeyIndAnsChal`, `hndlBhAnsBudget`), `HndlKindLoopWithin`/`HndlKindChainWithin`/
`HndlKindObsLoop`/`HndlKindObsChain`, and the `MPrimGA`-free Stage-1 transducer
`hndlHop1Transducer`:

1. **§1 (`hndlRamMPrimCountAt_to_modelAdvKLink`, `hndlKindLoopWithin_finish_spec`):**
   Parametric `fb3aObsLiftImpl` clamping/absorbing lemmas and HNDL finish-spec extraction.
2. **§2 (`hndlR2Fin_roundtrip_{safe,obs}`):**
   Shared `r1HaltSeg → r2FinSeg → finalHaltSeg` prep and safe/observational exit bridges.
3. **§3 (`hndlStage1OnlyBhQBufOK`, `hndlR1Phase_{safe,deq}`):**
   Unified `BhGA`-only Bank-1 `relocCallUnit2` phase recursion (`hndlR1Phase_rec`) using
   `relocDetStep_dnq`, `ramRunHaltsAt_query_ans`, and `FB3AR1RunSt`.
4. **§4 (`HndlFB3AStage1Spec`, `HndlProgEnv`, `hndlProg_{safe,obs_deq}`):**
   Shared Bank-0 prep lemmas, adversary loop, and whole-program `SafeFrom` + `deqOnAnsAt`
   theorems reusing `fb3aAdv_step`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRamExec

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMData RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  TransducerWireSpec ansBudgetSum decodeOrDefault evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramStep
  ramStepWithin restrictAnsAt runRAMHandleLoop stepFuel supportAnsAt unpackWords
  wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.RAM (bhGame)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append binTreeAux
  liftPred ramExec ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits fA fR fR_injective
  linkRegs packBits_length ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin
  regALen regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr regPaused
  regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  supportAnsAt_subset_support sysReg sysReg_ne unpackWords_bank_eq unpackWords_congr
  unpackWords_length wordsFor_mono wordsFor_zero writeWords_bank_eq writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel
  advDispFuel_le_of_lt_pow advHaltSitesAux advQuerySitesAux le_two_pow_advDispFuel mapCond)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStubsAux
  compileCallHStubsAux_length compileCallHStubsAux_progAt compileCallQStubsAux
  compileCallQStubsAux_length compileCallQStubsAux_progAt regHubCaller)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callDispLeaves2 callInstrLen2 callOff2
  callOff2_succ callOff2_zero compileCallBodyAux2_length compileCallBodyAux2_progAt
  compileCallInstr2 relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage embStage_injective
  hrChain rChain regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh
  sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams
  fb3aAdvQSlot fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot fb3aSlot fbBhTot fbCapOn fbCapR1Mp
  fbCapR2Mp fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen
  relocR2Off relocR2Off_zero)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_jump
  isDetRAMInstr relocDetCode relocDetCode_length_le relocDetStep_dnq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (FB3ASysInv SafeFrom
  SixCaps abortSeg_safe_and_exec advHaltSeg_det advQRetSeg_det advQSeg_det bhDfltWF
  binTreeAux_detNonQuery bootSeg_det decodeExecBool finalHaltSeg_safe_and_exec
  r1GameQSeg_det r1GameRetSeg_det r1HaltSeg_det ramRunHaltsAt_memOK ramRunHaltsAt_pc_lt
  ramRunHaltsAt_query_ans runRestrictedSixCaps runRestrictedSixCaps_map
  simulateQ_ramExec_rand' stagePhaseRouter_det stepBhCounts stepBhCounts_some_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsState
  FB3AR2Rel IsR2PreservedReg advQuerySitesAux_length_le fb3aDecode_inr_bhGA
  fb3aDeqS_bind_of_mem_support fb3aDeqS_coin_const fb3aNone_not_mem_support_ramExec_of_halts
  fb3aObsFinComp fb3aObsHandleImpl fb3aObsInitComp fb3aR2Phase_deq fb3aR2Phase_safe
  fb3aRamCanonQueriesWhere_mono_ans fb3aRamMPrimCountAt_mono_ans
  fb3aRamMPrimWordsAt_mono_ans fb3aRamRunHaltsAt_mono_ans_mem fb3aRunPhaseCapMP
  fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec fb3aSimMPrimShort
  fb3aSimulateQ_evalRAMPhase_eq_ramExec fb3aSimulateQ_restrictAnsAt_runPhaseCapMP
  fb3aSimulateQ_simMPrimShort fb3aSupport_runPhaseCapMP_subset
  fb3aSupport_runRestrictedSixCaps_fst)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (FB3AR1CallUnit
  FB3AR1Rel FB3AR1RunSt IsR1PreservedReg compileCallHStub_detNonQuery
  compileCallQStub_detNonQuery fb3aObsLiftImpl fb3aRamExec_query_raw fb3aRamExec_rand_raw
  fb3aStepGlueBh r1GameRetSeg_abort_zero)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv (FB3AAdvRel
  advQSeg_abort_zero fb3aAdv_step fb3aDecOptBool fb3aEvalOracleRAM_eq_map_ramExec
  fb3aEvalRAMPhase_eq_bind_ramExec fb3aRamLoad_unit_empty fb3aRunRAMHandleLoop_pure
  fb3aRunRAMHandleLoop_query_inl fb3aRunRAMHandleLoop_query_inr_succ fb3aStepGlueA
  fb3aSumUpdate_add)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (HndlKindChainWithin
  HndlKindLoopWithin HndlKindObsChain HndlKindObsLoop
  hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal hndlKeyIndAnsChal)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget
  hndlKeyIndAnsBudget)

/-! ## §0. Register, Frame, and State-Relation Helpers -/

local macro "hndl_reg_val" : tactic =>
  `(tactic| (
    simp only [FB3AParams.regs, sysReg, fR, fA, regZero, regOne, regW, regBank, regBankSz,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
      regCur, regSrcB, regStage, regPaused, regHubCaller, regAdvSaveOut, regAdvSaveRet,
      regAdvSaveQLen, sBank, sFuel1, sSaveOut, sSaveRet, sSaveQLen, sSavePh, sBit,
      fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, fb3aJ0, fb3aJ1, embStage, rChain, hrChain, linkRegs,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, true_or,
      or_true, Fin.val_mk, Fin.val_zero, Fin.val_one]
    try omega))

private theorem h_ne_of_val {r : ℕ} {a b : Fin r} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem h_not_mem_of_val {r : ℕ} {a : Fin r} {l : List (Fin r)}
    (h : a.val ∉ l.map Fin.val) : a ∉ l :=
  fun hm => h (List.mem_map.mpr ⟨a, hm, rfl⟩)

local macro "h_ne" : tactic => `(tactic| exact h_ne_of_val (by hndl_reg_val))
local macro "h_nmem" : tactic => `(tactic| exact h_not_mem_of_val (by hndl_reg_val))

local macro "h_r2_pres" : tactic =>
  `(tactic| (
    unfold IsR2PreservedReg
    repeat (first | exact Or.inl rfl | exact Or.inl ⟨_, rfl⟩ | exact ⟨_, rfl⟩ | apply Or.inr)))

private theorem h_wordsFor_pos {w n : ℕ} (hw : 0 < w) (hn : n ≠ 0) : 1 ≤ wordsFor w n := by
  simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
  exact Nat.div_pos (by omega) hw

private theorem h_sysInv_of_keep {P : FB3AParams} {d₁ d₂ : RAMData P.regs}
    (h : FB3ASysInv P d₁)
    (hKeep : ∀ rg : Fin P.regs,
      rg.val ∈ ([0, 1, 2, 4, 46, 62] : List ℕ) → d₂.regs rg = d₁.regs rg) :
    FB3ASysInv P d₂ :=
  h.of_eq (hKeep _ (by hndl_reg_val)) (hKeep _ (by hndl_reg_val))
    (hKeep _ (by hndl_reg_val)) (hKeep _ (by hndl_reg_val))
    (hKeep _ (by hndl_reg_val)) (hKeep _ (by hndl_reg_val))

private theorem h_sysInv_of_not_mem {P : FB3AParams} {d₁ d₂ : RAMData P.regs}
    (h : FB3ASysInv P d₁) {W : List (Fin P.regs)}
    (hDisj : ∀ r ∈ W, r.val ∉ ([0, 1, 2, 4, 46, 62] : List ℕ))
    (hFr : ∀ rg : Fin P.regs, rg ∉ W → d₂.regs rg = d₁.regs rg) :
    FB3ASysInv P d₂ :=
  h_sysInv_of_keep h fun rg hrg => hFr rg fun hm => hDisj rg hm hrg

private theorem h_r1Pres_ne_of_val (P : FB3AParams) {rg x : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (hx : x.val ∉ ([25, 26, 27, 38] : List ℕ) ∧ x.val < 2198) :
    rg ≠ x := by
  apply h_ne_of_val
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rcases hP with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ <;> hndl_reg_val

private theorem h_r1Pres_ne_embR1 (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (d : Fin P.R₁.r) :
    rg ≠ fR (embStage fb3aJ0 P.hr₁ d) :=
  h_r1Pres_ne_of_val P hP ⟨by have := d.isLt; have := P.hr₁; hndl_reg_val,
    by have := d.isLt; have := P.hr₁; hndl_reg_val⟩

private theorem h_embR1_ne_of_val (P : FB3AParams) {x : Fin P.regs} (hx : x.val < 150)
    (d : Fin P.R₁.r) : x ≠ fR (embStage fb3aJ0 P.hr₁ d) := by h_ne

private abbrev hQueryNext {r : ℕ} (w : ℕ) (c : RAMCfg r) (ptr len outR outLen : Fin r)
    (bits : List Bool) : RAMCfg r :=
  let ws := packBits w bits
  let nw := wordsFor w (c.data.regs len)
  { pc := c.pc + 1
    data := ⟨Function.update c.data.regs outLen bits.length,
      writeWords c.data.mem (c.data.regs outR) ws⟩
    time := c.time + 1 + nw + ws.length
    queries := c.queries + 1
    touched := c.touched ∪
      Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
      Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }

private def HndlR1Frame (P : FB3AParams) (c_L c_n : RAMCfg P.regs) : Prop :=
  c_n.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) ∧
  (∀ addr < bankSz P.w, c_n.data.mem addr = c_L.data.mem addr) ∧
  (∀ u < P.slotWords, c_n.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
    c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
  (∀ rg, IsR1PreservedReg P rg → c_n.data.regs rg = c_L.data.regs rg)

private abbrev r1CapMp {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.1
private abbrev r1Emb2 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev r1Mem2 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev r1Emb1 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev r1Mem1 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem r1Rel_of_low {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 c_R1' : RAMCfg P.R₁.r} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (hKeep : ∀ rg : Fin P.regs,
      (rg.val ∈ ([0, 1, 2, 4, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ) ∨
        406 ≤ rg.val) → c_L'.data.regs rg = c_L.data.regs rg)
    (hFits' : RAMDataFits P.w c_L'.data)
    (hMem2' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hEmb1' : ∀ i : Fin P.R₁.r, c_L'.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = c_R1'.data.regs i)
    (hMem1' : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = c_R1'.data.mem u) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' :=
  ⟨h_sysInv_of_keep hRel.1 fun rg hrg =>
      hKeep rg (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg ⊢; omega)),
    hFits',
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by hndl_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i => (hKeep _ (Or.inr (by hndl_reg_val))).trans (r1Emb2 hRel i),
    hMem2', hEmb1', hMem1'⟩

private theorem r1Rel_of_frame {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 c_R1' : RAMCfg P.R₁.r} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) (W : List (Fin P.regs))
    (hFr : ∀ rg : Fin P.regs, rg ∉ W → c_L'.data.regs rg = c_L.data.regs rg)
    (hDisj : ∀ r ∈ W,
      r.val ∉ ([0, 1, 2, 4, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ) ∧
      r.val < 150)
    (hFits' : RAMDataFits P.w c_L'.data)
    (hR1' : ∀ i : Fin P.R₁.r, c_R1'.data.regs i = c_R1.data.regs i)
    (hMem2' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hMem1' : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = c_R1'.data.mem u) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' :=
  r1Rel_of_low hRel
    (fun rg hrg => hFr rg fun hm => by
      have ⟨h1, h2⟩ := hDisj rg hm; rcases hrg with h | h; exact h1 h; omega)
    hFits' hMem2'
    (fun i => (hFr _ fun hm => by
      have h1 := (hDisj _ hm).2
      have h2 : 150 ≤ (fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ i)).val := by hndl_reg_val
      omega).trans ((r1Emb1 hRel i).trans (hR1' i).symm))
    hMem1'

private abbrev advFuel1 {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev advMem2 {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev advMem1 {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev advRegA {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev advMemA {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (h : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem advRel_toR1_of_keep {P : FB3AParams} {c_R1_mp : ℕ}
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
    (hKeep _ (by hndl_reg_val)).trans hR1Mp, (hKeep _ (by hndl_reg_val)).trans hR2Mp,
    (hKeep _ (by hndl_reg_val)).trans hRo, (hKeep _ (by hndl_reg_val)).trans hSd,
    (hKeep _ (by hndl_reg_val)).trans hRc, (hKeep _ (by hndl_reg_val)).trans hOn,
    (hKeep _ (by hndl_reg_val)).trans hTot, (hKeep _ (by hndl_reg_val)).trans hBh,
    (hKeep _ (by hndl_reg_val)).trans hC0, (hKeep _ (by hndl_reg_val)).trans hC1,
    fun i => (hKeep _ (by hndl_reg_val)).trans (hEmb2 i), hMem2',
    fun i => (hKeep _ (by hndl_reg_val)).trans ((hEmb1 i).trans (congrFun hc1r i).symm),
    hMem1'⟩

private theorem advRel_of_r1 {P : FB3AParams} {c_R1_mp : ℕ}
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

private theorem h_tc_sub_bank1 {P : FB3AParams} {c_L : RAMCfg P.regs}
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    {t : Finset ℕ} (ht : t ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w)) :
    ∀ a ∈ t, a < 4 * bankSz P.w := fun a ha => by
  rcases Finset.mem_union.1 (ht ha) with h0 | h1
  · exact hTcL a h0
  · rw [Finset.mem_Ico] at h1; omega

private theorem h_tc_sub_bank0 {P : FB3AParams} {c_L : RAMCfg P.regs}
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    {t : Finset ℕ} (ht : t ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w)) :
    ∀ a ∈ t, a < 4 * bankSz P.w := fun a ha => by
  rcases Finset.mem_union.1 (ht ha) with h0 | h1
  · exact hTcL a h0
  · rw [Finset.mem_Ico] at h1; omega

private theorem h_out_bank_bounds {w outVal : ℕ} {bits : List Bool}
    (hw : 0 < w) (hbPos : 1 ≤ bits.length)
    (hMemOutR : ∀ x ∈ Finset.Ico outVal (outVal + (packBits w bits).length), x < bankSz w) :
    outVal < bankSz w ∧ outVal + (packBits w bits).length ≤ bankSz w := by
  have hWsPos : 1 ≤ (packBits w bits).length := by
    rw [packBits_length hw]; exact h_wordsFor_pos hw (by omega)
  exact ⟨hMemOutR outVal (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), by
    have := hMemOutR (outVal + (packBits w bits).length - 1)
      (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    omega⟩

/-! ## §1. Parametric Observational Lifting & `HndlKindLoopWithin` Helpers -/

section ObsHelpers

private def hndlObsLiftImplClamped {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ) :
    QueryImpl (unifSpec + BhGA S ℓ)
      (StateT (FB3AObsState P)
        (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK))) :=
  (QueryImpl.ofLift unifSpec
      (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK))).liftTarget
      (StateT (FB3AObsState P)
        (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK))) +
    fun gq => StateT.mk fun st =>
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        ((fb3aObsHandleImpl P S MP gq).run st)

private theorem hndlObsLift_restrict_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ) {α : Type}
    (Y : OracleComp (unifSpec + BhGA S ℓ) α) (st : FB3AObsState P) :
    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      ((simulateQ (fb3aObsLiftImpl P MP) Y).run st) =
    (simulateQ (hndlObsLiftImplClamped P MP ansK) Y).run st := by
  induction Y using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q mx ih =>
      rcases q with u | gq
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (((fun v => (v, st)) <$>
              (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
                OracleComp (unifSpec + keyIndSpec S) _)) >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          ((fun v => (v, st)) <$>
            (OracleSpec.query
              (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl u) :
              OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _)) >>=
            fun p => (simulateQ (hndlObsLiftImplClamped P MP ansK) (mx p.1)).run p.2
        simp only [bind_map_left, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact congrArg _ (funext fun v => ih v st)
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            ((fb3aObsHandleImpl P S MP gq).run st >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            ((fb3aObsHandleImpl P S MP gq).run st) >>= fun p =>
            (simulateQ (hndlObsLiftImplClamped P MP ansK) (mx p.1)).run p.2
        rw [simulateQ_bind]
        exact congrArg _ (funext fun p => ih p.1 p.2)

private theorem hndlObsLift_none_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ) {α : Type}
    (Y : OracleComp (unifSpec + BhGA S ℓ) α)
    {K_abs : α × FB3AObsState P →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool}
    (hAbsK : ∀ a, DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
      (pure false) (K_abs (a, none))) :
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
      (pure false)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        ((simulateQ (fb3aObsLiftImpl P MP) Y).run none) >>= K_abs) := by
  rw [hndlObsLift_restrict_eq]
  induction Y using OracleComp.inductionOn with
  | pure a => simpa using hAbsK a
  | query_bind q mx ih =>
      rcases q with u | gq
      · change DEqS _ (pure false)
            (((fun v => (v, (none : FB3AObsState P))) <$>
              (liftM (OracleSpec.query
                (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                (.inl u)) : OracleComp _ _)) >>= fun p =>
              (simulateQ (hndlObsLiftImplClamped P MP ansK) (mx p.1)).run p.2 >>= K_abs)
        rw [bind_map_left]
        exact (fb3aDeqS_coin_const _ u false).symm.trans (DEqS.bind (DEqS.refl _) fun v => ih v)
      · change DEqS _ (pure false)
            (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((fb3aObsHandleImpl P S MP gq).run none) >>= fun p =>
              (simulateQ (hndlObsLiftImplClamped P MP ansK) (mx p.1)).run p.2 >>= K_abs)
        simp only [fb3aObsHandleImpl, StateT.run_mk, simulateQ_pure, pure_bind]
        exact ih (bhDfltWF S ℓ gq)

/-- Convert `HaltedCompNativeChain.ramMPrimCountAt` to definitionally identical
`ModelAdvKLink.ramMPrimCountAt`. -/
theorem hndlRamMPrimCountAt_to_modelAdvKLink {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.ramMPrimCountAt
        spec w p maxTime ansB fuel c_rem c →
      Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat.ramMPrimCountAt
        spec w p maxTime ansB fuel c_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, c_rem, c, h => fun st hst => by
      have h2 := h st hst
      cases st with
      | next c' =>
          cases hp : p[c.pc]? with
          | none => simp only [hp] at h2 ⊢; exact hndlRamMPrimCountAt_to_modelAdvKLink h2
          | some ins =>
              cases ins with
              | query ptr len o1 o2 =>
                  simp only [hp] at h2 ⊢
                  split_ifs at h2 ⊢
                  · exact ⟨h2.1, hndlRamMPrimCountAt_to_modelAdvKLink h2.2⟩
                  · exact hndlRamMPrimCountAt_to_modelAdvKLink h2
              | _ => simp only [hp] at h2 ⊢; exact hndlRamMPrimCountAt_to_modelAdvKLink h2
      | _ => trivial

/-- Extracting the `finishP` certificate from `HndlKindLoopWithin` for any fuel. -/
theorem hndlKindLoopWithin_finish_spec {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {b bK : QueryBudget} {qStart w nIO S_R fuel c0 c1 T_rem c_rem W_rem : ℕ}
    {R : OracleRAMTransducer} {snap : RAMSnapshot R.r}
    (h : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart w nIO S_R R fuel c0 c1 T_rem c_rem W_rem
      snap)
    (b_out : Bool) :
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK)
    ∃ tF cF wF : ℕ,
      tF ≤ R.tFin ∧ tF ≤ T_rem ∧ cF ≤ c_rem ∧ wF ≤ W_rem ∧
      RAMPhaseHaltsStepAt W_chal w R.finishP tF tF S_R ansChal
        (fun touched => ∀ a ∈ touched, a < S_R) (fun _ _ => True)
        snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W_chal w
        (fun _ qbs =>
          match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        R.finishP tF ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R.finishP tF cF ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R.finishP tF wF ansChal snap (BitCodec.encode b_out) := by
  have hRaw := match fuel, h with
    | 0, h => h b_out
    | _ + 1, h => h.1 b_out
  obtain ⟨tF, cF, wF, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hRaw
  exact ⟨tF, cF, wF, h1, h2, h3, h4, h5, h6,
    fun c0 hL => hndlRamMPrimCountAt_to_modelAdvKLink (h7 c0 hL), h8⟩

end ObsHelpers

/-! ## §2. Bank-2 `r1HaltSeg → r2FinSeg → finalHaltSeg` Exit Bridges -/

section R2FinBridge

private theorem hndlR2Fin_entry_prep {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (b bK : QueryBudget) (qStart : ℕ)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    {maxTime_L : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : RAMCfg P.regs) (b_out : Bool)
    (hpcH : c_h.pc = P.r1HaltPC) (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data) (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : c_h.data.regs fbCapR2Mp = caps.1 ∧ c_h.data.regs fbCapRo = caps.2.1 ∧
      c_h.data.regs fbCapSend = caps.2.2.1 ∧ c_h.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_h.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_h.data.regs fbCapTot = caps.2.2.2.2.2)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hOutDec : decodeOrDefault false
      (unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    ∃ (tF cF wF : ℕ) (c_R0 : RAMCfg P.R₂.r) (c_fin0 : RAMCfg P.regs),
      tF ≤ P.R₂.tFin ∧ tF ≤ T_R2_rem ∧ cF ≤ c_R2_rem ∧ wF ≤ W_R2_rem ∧
      ramLoad P.w snap2 (BitCodec.encode b_out) = some c_R0 ∧
      DetNonQuery P.w P.prog maxTime_L c_h c_fin0 ∧
      c_fin0.pc = P.r2FinPC + relocR2Off P.R₂.finishP c_R0.pc ∧ c_R0.time = 0 ∧
      c_fin0.time + 2 * (tF - c_R0.time) + 12 * cF + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L ∧
      c_fin0.time + 2 * tF + 12 * cF + 140 * caps.2.2.2.2.2 + 12 ≤ maxTime_L ∧
      (∀ a ∈ c_fin0.touched, a < 4 * bankSz P.w) ∧ RAMDataFits P.w c_R0.data ∧
      FB3AR2Rel P caps c_R0 c_fin0 ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF tF S_R2 ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w) (fun _ _ => True) tF c_R0 ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun _ qbs => match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        P.R₂.finishP tF ansB tF c_R0 ∧
      Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat.ramMPrimCountAt
        (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF ansB tF cF c_R0 ∧
      Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.ramMPrimWordsAt
        (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF ansB tF wF c_R0 := by
  intro ansB
  have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (mp | kq); exact le_rfl; exact hAnsKLe kq
  obtain ⟨c_R0, c_fin0, hLoad0, dR1H, hpcF0, hc0pc, hc0t, _, hc0r, hMemF0, _, _, hBankF0,
    hFrF0, _, hTcF0, htF0⟩ :=
    r1HaltSeg_det P G (maxTime := maxTime_L) snap2 c_h hpcH hSysH hMemSnapH (by omega)
  rw [hOutDec] at hLoad0
  obtain ⟨tF, cF, wF, htFDecl, htFLe, hcFLe, hwFLe, ⟨c_R0', hLoadF, hHF⟩, hCanF, hCntF, hWdsF⟩ :=
    hndlKindLoopWithin_finish_spec hLoop b_out
  have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadF.symm.trans hLoad0); subst c_R0'
  have hKeepF : ∀ rg : Fin P.regs,
      rg.val ∉ ([3, 16, 57] : List ℕ) → c_fin0.data.regs rg = c_h.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact hFrF0 rg (by h_ne) (by h_ne) (by h_ne)
  have hRelF0 : FB3AR2Rel P caps c_R0 c_fin0 :=
    ⟨h_sysInv_of_keep hSysH fun rg hrg => hKeepF rg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg ⊢; omega),
     dR1H.preserves_ramDataFits hFitsH, hBankF0,
     (hKeepF _ (by hndl_reg_val)).trans hCapsH.1,
     (hKeepF _ (by hndl_reg_val)).trans hCapsH.2.1,
     (hKeepF _ (by hndl_reg_val)).trans hCapsH.2.2.1,
     (hKeepF _ (by hndl_reg_val)).trans hCapsH.2.2.2.1,
     (hKeepF _ (by hndl_reg_val)).trans hCapsH.2.2.2.2.1,
     (hKeepF _ (by hndl_reg_val)).trans hCapsH.2.2.2.2.2,
     fun i => (hKeepF _ (by hndl_reg_val)).trans ((hEmbR2H i).trans (congrFun hc0r i).symm),
     hMemF0⟩
  have hTcF0' : ∀ a ∈ c_fin0.touched, a < 4 * bankSz P.w := fun a ha => by
    have ha1 := hTcF0 ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with (rfl | haH) | (rfl | rfl) <;> [exact hAPtrLt; exact hTcH a haH; omega; omega]
  exact ⟨tF, cF, wF, c_R0, c_fin0, htFDecl, htFLe, hcFLe, hwFLe, hLoadF, dR1H,
    by rw [hpcF0, hc0pc, relocR2Off_zero, Nat.add_zero], hc0t, by rw [hc0t]; omega, by omega,
    hTcF0', ramDataFits_ramLoad hFitsSnap hLoad0, hRelF0,
    fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
      (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHF,
    fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanF c_R0 hLoadF),
    fb3aRamMPrimCountAt_mono_ans hAnsLe (hCntF c_R0 hLoadF),
    fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsF c_R0 hLoadF)⟩

private theorem hndlR2Fin_roundtrip_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (b bK : QueryBudget) (qStart : ℕ)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.finishP.length < 2 ^ 40) (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {maxTime_L W_other : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ} (c_h : RAMCfg P.regs)
    (hpcH : c_h.pc = P.r1HaltPC) (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data) (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : c_h.data.regs fbCapR2Mp = caps.1 ∧ c_h.data.regs fbCapRo = caps.2.1 ∧
      c_h.data.regs fbCapSend = caps.2.2.1 ∧ c_h.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_h.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_h.data.regs fbCapTot = caps.2.2.2.2.2)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
      maxTime_L (W_other + W_R2_rem) c_h := by
  let ansB := ansBudgetSum (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansK
  obtain ⟨tF, cF, wF, c_R0, c_fin0, _, _, _, hwFLe, _, dR1H, hpcF0, hc0t, hT1, hT2, hTcF0,
    hFR0, hRelF0, hHF, hCanF, hCntF, hWdsF⟩ :=
    hndlR2Fin_entry_prep P G b bK qStart ansK hAnsKLe S_R2 hSR2Le c_h _ hpcH hSysH hFitsH
      hFitsSnap hCapsH hEmbR2H hMemSnapH hAPtrLt rfl hTcH hLoop hTimeH
  refine SafeFrom.of_detNonQuery dR1H (SafeFrom.mono_words ?_ (by omega : W_other + wF ≤ _))
  exact fb3aR2Phase_safe P G (phIdx := 2) (by decide) rfl hLen40 hnKiFit
    P.prog_segments.2.2.2.2.2.2.1 hHF hCanF hCntF hWdsF hFR0 hRelF0 hpcF0 hTcF0 hT1
    fun out_R _ c_ex _ _ _ hpcEx _ _ hREx hOEq hOB _ _ _ htEx hTcEx _ _ =>
      (finalHaltSeg_safe_and_exec P G ansB c_ex out_R hpcEx hREx.1.1 hREx.1.2.1 hOEq
        (by omega) hTcEx (by rw [hc0t] at htEx; omega)).1

private theorem hndlR2Fin_roundtrip_obs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (b bK : QueryBudget) (qStart : ℕ)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.finishP.length < 2 ^ 40) (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {maxTime_L : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ} (c_h : RAMCfg P.regs) (b_out : Bool)
    (hpcH : c_h.pc = P.r1HaltPC) (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data) (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : c_h.data.regs fbCapR2Mp = caps.1 ∧ c_h.data.regs fbCapRo = caps.2.1 ∧
      c_h.data.regs fbCapSend = caps.2.2.1 ∧ c_h.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_h.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_h.data.regs fbCapTot = caps.2.2.2.2.2)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hOutDec : decodeOrDefault false
      (unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansK := hndlKeyIndAnsBudget S bK
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
      (simulateQ simS
        (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_h)))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (fb3aObsFinComp P S MP (b_out, some (snap2, caps, fuel_bh, c0, c1)))) := by
  intro ansK ansB simS
  obtain ⟨tF, cF, wF, c_R0, c_fin0, htFDecl, _, _, _, hLoadF, dR1H, hpcF0, hc0t, hT1, hT2,
    hTcF0, hFR0, hRelF0, hHF, hCanF, hCntF, hWdsF⟩ :=
    hndlR2Fin_entry_prep P G b bK qStart ansK (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK)
      S_R2 hSR2Le c_h b_out hpcH hSysH hFitsH hFitsSnap hCapsH hEmbR2H hMemSnapH hAPtrLt
      hOutDec hTcH hLoop hTimeH
  rw [dR1H.ramExec_eq]
  have hObsEq :
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (fb3aObsFinComp P S MP (b_out, some (snap2, caps, fuel_bh, c0, c1))) =
      (simulateQ simS (runRestrictedSixCaps P.n_ki
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF c_R0)) caps) >>=
        fun o => match o with
          | none => pure false
          | some (some (out_R, _), _) => pure (decodeOrDefault false out_R)
          | some (none, _) => pure false) := by
    unfold fb3aObsFinComp
    rw [simulateQ_bind]
    have hRew := fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec P.n_ki hPt MP hP hSpqr ansK
      hLoadF htFDecl hHF caps (G := fun p => pure (decodeOrDefault false p.1.1))
    refine Eq.trans ?_ (hRew.trans ?_)
    · exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
        rcases o with _ | ⟨⟨_, _⟩, _⟩ <;> simp
    · exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
        rcases o with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
  rw [hObsEq]
  exact fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 2) (by decide) rfl hLen40 hnKiFit
    P.prog_segments.2.2.2.2.2.2.1 (maxTime_L := maxTime_L)
    (F_cont := fun out_R _ _ => pure (decodeOrDefault false out_R))
    hHF hCanF hCntF hWdsF hFR0 hRelF0 hpcF0 hTcF0 hT1
    fun out_R _ c_ex _ _ hpcEx _ _ hREx hOEq hOB _ htEx hTcEx _ _ => by
      obtain ⟨_, _, _, hExFin, hDecFin⟩ :=
        finalHaltSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0) P G ansB c_ex out_R
          hpcEx hREx.1.1 hREx.1.2.1 hOEq (by omega) hTcEx (by rw [hc0t] at htEx; omega)
      rw [hExFin]; simp only [simulateQ_pure, map_pure, decodeExecBool, hDecFin]; exact DEqS.refl _

end R2FinBridge

/-! ## §3. Unified `BhGA`-Only Bank-1 `relocCallUnit2` Phase Engine -/

section R1PhaseSim

/-- `BhGA`-only Stage-1 query-buffer predicate (matching `hop1OnlyBhQBufOK` and
`hop1NoCorrKindMatchQBufOK`): `R₁` emits zero `MPrimGA` queries. -/
@[expose] def hndlStage1OnlyBhQBufOK (S : Setup) (ℓ nIO rawLen : ℕ) (bs : List Bool) : Prop :=
  rawLen ≤ nIO + 1 ∧ ∃ bq : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode bq

private structure HndlR1Env (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b bK : QueryBudget) (qStart : ℕ)
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) (S_R2 : ℕ) : Prop where
  hSR2Le : S_R2 ≤ bankSz P.w
  hLen40_R2 : P.R₂.handleP.length < 2 ^ 40
  hnKiFit : P.n_ki + 1 < 2 ^ P.w
  hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w
  hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1
  hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords

private abbrev hndlLoopW {P : FB3AParams} (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b bK : QueryBudget) (qStart S_R2 : ℕ) (st : FB3AR1RunSt P) : Prop :=
  HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂
    st.fuelBh st.c0 st.c1 st.tR2 st.cR2 st.wR2 st.snap2

private abbrev hndlObsLoopW {P : FB3AParams} (S : Setup) {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (b bK : QueryBudget) (qStart : ℕ) (st : FB3AR1RunSt P) : Prop :=
  HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ st.fuelBh st.c0 st.c1 st.snap2

private theorem hndl_stepBh_le {P : FB3AParams} {st : FB3AR1RunSt P}
    {snap2' : RAMSnapshot P.R₂.r} {caps' : SixCaps} {fuel' c0' c1' tH cH wH : ℕ}
    (hFuel : st.fuelBh = fuel' + 1) (hCap : caps'.2.2.2.2.2 ≤ st.caps.2.2.2.2.2) :
    (st.stepBh snap2' caps' fuel' c0' c1' tH cH wH).le st := by
  dsimp only [FB3AR1RunSt.stepBh, FB3AR1RunSt.le]
  exact ⟨le_rfl, by omega, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, hCap⟩

private theorem hndl_timeDelta_stepBh {P : FB3AParams} {st : FB3AR1RunSt P}
    {snap2' : RAMSnapshot P.R₂.r} {caps' : SixCaps} {fuel' c0' c1' tH cH wH : ℕ}
    (hFuel : st.fuelBh = fuel' + 1) (ht : tH ≤ st.tR2) (hc : cH ≤ st.cR2) :
    st.timeDelta P (st.stepBh snap2' caps' fuel' c0' c1' tH cH wH) =
      fb3aStepGlueBh P.nIO P.nAns1 + 2 * tH + 12 * cH +
      140 * (st.caps.2.2.2.2.2 - caps'.2.2.2.2.2) := by
  simp only [FB3AR1RunSt.timeDelta, FB3AR1RunSt.stepBh, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  have hf : st.fuelBh - fuel' = 1 := by omega
  have ht' : st.tR2 - (st.tR2 - tH) = tH := by omega
  have hc' : st.cR2 - (st.cR2 - cH) = cH := by omega
  rw [hf, Nat.mul_one, ht', hc']

private theorem hndl_timeRemR2_eq {P : FB3AParams} {st' st : FB3AR1RunSt P}
    (hLe : st'.le st) (hCMp : st'.cMp = st.cMp) :
    st.timeRemR2 P = st'.timeRemR2 P + st.timeDelta P st' := by
  have h := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) hLe
  unfold FB3AR1RunSt.timeRem at h; rw [hCMp] at h; omega

private structure HndlR1Exit (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b bK : QueryBudget) (qStart : ℕ)
    (P : FB3AParams) (S_R2 maxTime_R1 exitPC : ℕ)
    (post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop)
    (st : FB3AR1RunSt P) (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs)
    (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs)
    (st_ex : FB3AR1RunSt P) : Prop where
  hpc : c_ex.pc = exitPC
  hPost : post_R1 out_R1 ⟨c_R1_end.data, c_R1_end.touched⟩
  hFitsR1 : RAMDataFits P.w c_R1_end.data
  hFitsS2 : RAMDataFits P.w st_ex.snap2.data
  hLoop : hndlLoopW S ℓ Pt b bK qStart S_R2 st_ex
  hRel : st_ex.rel c_R1_end c_ex
  hOutEq : unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R1
  hOutB : bankSz P.w ≤ c_ex.data.regs regAPtr ∧
    c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w
  hTimeR1 : c_R1.time ≤ c_R1_end.time ∧ c_R1_end.time ≤ maxTime_R1
  hLe : st_ex.le st
  hCMp : st_ex.cMp = st.cMp
  hTimeEx : c_ex.time ≤ c_L.time + 2 * (c_R1_end.time - c_R1.time) + st.timeDelta P st_ex + 6
  hTc : ∀ a ∈ c_ex.touched, a < 4 * bankSz P.w
  hMemLo : ∀ addr < bankSz P.w, c_ex.data.mem addr = c_L.data.mem addr
  hSlot0 : ∀ u < P.slotWords,
    c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
    c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)
  hPres : ∀ rg, IsR1PreservedReg P rg → c_ex.data.regs rg = c_L.data.regs rg

private theorem HndlR1Exit.lift {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {b bK : QueryBudget} {qStart : ℕ}
    {P : FB3AParams} {S_R2 maxTime_R1 exitPC : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {st st' st_ex : FB3AR1RunSt P} {c_R1 c_R1' c_R1_end : RAMCfg P.R₁.r}
    {c_L c_L' c_ex : RAMCfg P.regs} {out_R1 : List Bool}
    (hEx : HndlR1Exit S ℓ Pt b bK qStart P S_R2 maxTime_R1 exitPC post_R1
      st' c_R1' c_L' out_R1 c_R1_end c_ex st_ex)
    (hTR : c_R1.time ≤ c_R1'.time) (hLe' : st'.le st) (hCMp' : st'.cMp = st.cMp)
    (hTL : c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) + st.timeDelta P st')
    (hML : ∀ a < bankSz P.w, c_L'.data.mem a = c_L.data.mem a)
    (hMS : ∀ u < P.slotWords, c_L'.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
      c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
    (hPr : ∀ rg, IsR1PreservedReg P rg → c_L'.data.regs rg = c_L.data.regs rg) :
    HndlR1Exit S ℓ Pt b bK qStart P S_R2 maxTime_R1 exitPC post_R1
      st c_R1 c_L out_R1 c_R1_end c_ex st_ex :=
  ⟨hEx.hpc, hEx.hPost, hEx.hFitsR1, hEx.hFitsS2, hEx.hLoop, hEx.hRel, hEx.hOutEq, hEx.hOutB,
   ⟨Nat.le_trans hTR hEx.hTimeR1.1, hEx.hTimeR1.2⟩,
   FB3AR1RunSt.le_trans hEx.hLe hLe', hEx.hCMp.trans hCMp',
   by have hD := FB3AR1RunSt.timeDelta_trans (P := P) hEx.hLe hLe'
      have := hEx.hTimeR1.1; have := hEx.hTimeEx; omega,
   hEx.hTc, fun a ha => (hEx.hMemLo a ha).trans (hML a ha),
   fun u hu => (hEx.hSlot0 u hu).trans (hMS u hu),
   fun rg hP => (hEx.hPres rg hP).trans (hPr rg hP)⟩

private theorem hndl_r1_binTree_disp (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (p_R1 : RAMProgram P.R₁.r) (basePC maxTime_L k pc_R1 : ℕ) (ptr len outR outLen : Fin P.R₁.r)
    (hLen40 : p_R1.length < 2 ^ 40) (hk : k < (advQuerySitesAux 0 p_R1).length)
    (hSite : (advQuerySitesAux 0 p_R1)[k]'hk = (pc_R1, ptr, len, outR, outLen))
    (hDispP : ProgAt P.prog (relocCallDispPC2 basePC p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p_R1).length) 0
        (relocCallDispPC2 basePC p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1
          (advQuerySitesAux 0 p_R1))))
    (c_in : RAMCfg P.regs) (hpc : c_in.pc = relocCallDispPC2 basePC p_R1)
    (hRet : c_in.data.regs regRetIdx = k) (hTime : c_in.time + 82 ≤ maxTime_L) :
    ∃ c_n : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime_L c_in c_n ∧
      c_n.pc = basePC + callOff2 p_R1 (pc_R1 + 1) ∧
      c_n.data.mem = c_in.data.mem ∧ c_n.touched = c_in.touched ∧ c_n.time ≤ c_in.time + 82 ∧
      c_n.data.regs (fR (embStage fb3aJ0 P.hr₁ outLen)) = c_in.data.regs regOutLen ∧
      ∀ rg : Fin P.regs, rg ≠ fR (embStage fb3aJ0 P.hr₁ outLen) → rg ≠ regTmp1 →
        c_n.data.regs rg = c_in.data.regs rg := by
  have hwLo := G.hw_lo
  have hSitesLen : (advQuerySitesAux 0 p_R1).length ≤ p_R1.length := advQuerySitesAux_length_le 0 p_R1
  have hPow40 : 2 ^ 40 < 2 ^ P.w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hFuel40 : advDispFuel (advQuerySitesAux 0 p_R1).length ≤ 40 :=
    advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt hSitesLen hLen40)
  let leaves := callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1
    (advQuerySitesAux 0 p_R1)
  have hLeavesLen : leaves.length = (advQuerySitesAux 0 p_R1).length := by
    simp [leaves, callDispLeaves2]
  have hkLeaves : k < leaves.length := hLeavesLen ▸ hk
  have hLeafEq : leaves[k]'hkLeaves =
      (fR (embStage fb3aJ0 P.hr₁ outLen), basePC + callOff2 p_R1 (pc_R1 + 1)) := by
    simp only [leaves, callDispLeaves2, List.getElem_map, hSite]
  obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
    binTreeAux_detNonQuery (w := P.w) (maxTime := maxTime_L) regRetIdx regTmp1 regOutLen
      ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
      (advDispFuel (advQuerySitesAux 0 p_R1).length) 0 (relocCallDispPC2 basePC p_R1) leaves
      k hkLeaves (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _)
      (by unfold Fits; rw [Nat.zero_add, hLeavesLen]; omega) hDispP c_in hpc
      (by rw [hRet]; omega) (by omega)
  rw [hLeafEq] at hpcN hOutN hFrN
  have hNeT1 : fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ outLen) ≠ regTmp1 :=
    (h_embR1_ne_of_val P (x := regTmp1) (by hndl_reg_val) outLen).symm
  exact ⟨c_n, dBin, hpcN, hmemN, htcN, by omega, by simpa only [hNeT1, ↓reduceIte] using hOutN, hFrN⟩

private theorem hndl_r1_gameRet_return {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {b bK : QueryBudget} {qStart : ℕ}
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 maxTime_L : ℕ}
    (env : HndlR1Env S ℓ Pt b bK qStart P G S_R2) (U : FB3AR1CallUnit P)
    {st : FB3AR1RunSt P} {fuel' c0' c1' tH cH wH k : ℕ} {caps_ex : SixCaps}
    {ptr len outR outLen : Fin P.R₁.r}
    {c_R1 : RAMCfg P.R₁.r} {c_R_end : RAMCfg P.R₂.r} {c_L c_g c_h0 c_ex : RAMCfg P.regs}
    (gq : (BhGA S ℓ).Domain) (ans : (BhGA S ℓ).Range gq) (out_R : List Bool)
    (hk : k < (advQuerySitesAux 0 U.p_R1).length)
    (hSite : (advQuerySitesAux 0 U.p_R1)[k]'hk = (c_R1.pc, ptr, len, outR, outLen))
    (hDispP : ProgAt P.prog (relocCallDispPC2 U.basePC U.p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 U.p_R1).length) 0
        (relocCallDispPC2 U.basePC U.p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) U.basePC U.p_R1
          (advQuerySitesAux 0 U.p_R1))))
    (hGqLen : (BitCodec.encode gq).length ≤ P.nIO)
    (hOutNe : out_R ≠ []) (hOutLenLe : out_R.length ≤ P.nAns1)
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
      BitCodec.encode gq ++ out_R)
    (hRelG : st.rel c_R1 c_g) (hFrG : HndlR1Frame P c_L c_g)
    (hRetG : c_g.data.regs regRetIdx = k) (hPhG : c_g.data.regs (sSavePh fb3aJ0) = U.phIdx)
    (hAOEq : c_g.data.regs regAOut = bankSz P.w + c_R1.data.regs outR)
    (hOutRLt : c_R1.data.regs outR < bankSz P.w)
    (hMemOutR : ∀ x ∈ Finset.Ico (c_R1.data.regs outR)
      (c_R1.data.regs outR + (packBits P.w (true :: (BitCodec.encode gq ++ out_R))).length),
      x < bankSz P.w)
    (hDstB : bankSz P.w ≤ c_g.data.regs regAOut ∧
      c_g.data.regs regAOut + wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) ≤
        2 * bankSz P.w)
    (hSO : c_h0.data.regs (sSaveOut fb3aJ0) = c_g.data.regs regAOut)
    (hSR : c_h0.data.regs (sSaveRet fb3aJ0) = c_g.data.regs regRetIdx)
    (hSQL : c_h0.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length)
    (hF' : c_h0.data.regs fbBhTot = fuel') (hC0' : c_h0.data.regs fbKindCnt0 = c0')
    (hC1' : c_h0.data.regs fbKindCnt1 = c1')
    (hSlot1 : unpackWords P.w c_h0.data.mem (fb3aR1QSlot P.w P.slotWords)
      (BitCodec.encode gq).length = BitCodec.encode gq)
    (hMemLoH0 : ∀ addr < 2 * bankSz P.w, c_h0.data.mem addr = c_g.data.mem addr)
    (hMemAdvH0 : ∀ u < P.slotWords,
      c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
      c_g.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
    (hFrH0 : ∀ rg : Fin P.regs,
      rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, fbBhTot, fbKindCnt0, fbKindCnt1,
        regOutPtr, regOutLen, regStage, regPaused, regSrcB, regBank, regCur, regTmp1, regTmp2,
        regTmp3] : List _) → c_h0.data.regs rg = c_g.data.regs rg)
    (hpcEx : c_ex.pc = P.r1GameRetPC) (hRelEx : FB3AR2Rel P caps_ex c_R_end c_ex)
    (hOutEq : unpackWords P.w c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen) =
      out_R)
    (hOutB : 2 * bankSz P.w ≤ c_ex.data.regs regOutPtr ∧
      c_ex.data.regs regOutPtr + wordsFor P.w (c_ex.data.regs regOutLen) ≤ 3 * bankSz P.w)
    (hTcEx : ∀ a ∈ c_ex.touched, a < 4 * bankSz P.w)
    (hMemOutEx : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
      c_ex.data.mem addr = c_h0.data.mem addr)
    (hPresEx : ∀ rg, IsR2PreservedReg P rg → c_ex.data.regs rg = c_h0.data.regs rg)
    (htEx : c_ex.time + (22 * ((BitCodec.encode gq).length + out_R.length) + 39) + 82 ≤ maxTime_L) :
    let bits := BitCodec.encode (⟨.inr gq, ans⟩ :
      Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain, (MPrimGA ℓ Pt + BhGA S ℓ).Range q')
    let c_R1' := hQueryNext P.w c_R1 ptr len outR outLen bits
    let st' := st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH
    ∃ c_n : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime_L c_ex c_n ∧
      c_n.pc = U.basePC + callOff2 U.p_R1 c_R1'.pc ∧ st'.rel c_R1' c_n ∧
      (∀ a ∈ c_n.touched, a < 4 * bankSz P.w) ∧
      c_n.time ≤ c_ex.time + 22 * ((BitCodec.encode gq).length + out_R.length) + 121 ∧
      (∀ addr < bankSz P.w, c_n.data.mem addr = c_L.data.mem addr) ∧
      (∀ u < P.slotWords, c_n.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
        c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
      (∀ rg, IsR1PreservedReg P rg → c_n.data.regs rg = c_L.data.regs rg) := by
  have hBkGe := G.bank_ge_32; have hPow := G.pow_eq; have hwLo := G.hw_lo
  have hSlot := env.hSlot; have hLenFit := env.hLenFit
  have hOLeq : c_ex.data.regs regOutLen = out_R.length := by
    have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem
      (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
    rw [hOutEq] at h; exact h.symm
  have hPhEx : c_ex.data.regs (sSavePh fb3aJ0) = U.phIdx :=
    (hPresEx _ (by h_r2_pres)).trans ((hFrH0 _ (by h_nmem)).trans hPhG)
  have hSOEx : c_ex.data.regs (sSaveOut fb3aJ0) = c_g.data.regs regAOut :=
    (hPresEx _ (by h_r2_pres)).trans hSO
  have hSREx : c_ex.data.regs (sSaveRet fb3aJ0) = c_g.data.regs regRetIdx :=
    (hPresEx _ (by h_r2_pres)).trans hSR
  have hSQLEx : c_ex.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length :=
    (hPresEx _ (by h_r2_pres)).trans hSQL
  have hSlot1Ex : unpackWords P.w c_ex.data.mem (fb3aR1QSlot P.w P.slotWords)
      (c_ex.data.regs (sSaveQLen fb3aJ0)) = BitCodec.encode gq := by
    rw [hSQLEx]
    exact (unpackWords_congr P.w (fb3aR1QSlot P.w P.slotWords) _ fun j _ =>
      hMemOutEx _ (Or.inr (by unfold fb3aR1QSlot fb3aSlot; omega))).trans hSlot1
  have hRet := r1GameRetSeg_det P G (maxTime := maxTime_L) c_ex (BitCodec.encode gq) U.phIdx U.hPh
    hpcEx hRelEx.1 hRelEx.2.1 hPhEx hSlot1Ex hOutB (by rw [hSOEx, hSQLEx, hOLeq]; exact hDstB)
    (by rw [hSQLEx]
        have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega)
        omega)
    (by rw [hSQLEx, hOLeq]
        have := wordsFor_mono P.w
          (show (BitCodec.encode gq).length + out_R.length ≤ P.nIO + P.nAns1 by omega)
        omega)
    (by rw [hSQLEx, hOLeq]; unfold Fits; omega) (by rw [hSQLEx, hOLeq]; omega)
  have hNotAbort :
      ¬ (c_ex.data.regs regOutLen = 0 ∨ min P.nAns1 (2 ^ P.w - 1) < c_ex.data.regs regOutLen) := by
    rw [hOLeq]; rintro (h0 | hGt); exact hOutNe (List.eq_nil_of_length_eq_zero h0); omega
  simp only [hNotAbort, ↓reduceIte] at hRet
  obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hOLDisp, hMemDisp, hFrDisp, _,
    hTcDisp, htDisp⟩ := hRet
  rw [hOutEq] at hOLDisp hMemDisp; rw [hSQLEx, hOLeq] at htDisp
  obtain ⟨c_n, dBin, hpcN, hmemN, htcN, htN, hOutN, hFrN⟩ :=
    hndl_r1_binTree_disp P G U.p_R1 U.basePC maxTime_L k c_R1.pc ptr len outR outLen U.hLen40
      hk hSite hDispP c_disp (hpcDisp.trans U.hDispTgt) (hRetDisp.trans (hSREx.trans hRetG))
      (by omega)
  have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ :
      Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain, (MPrimGA ℓ Pt + BhGA S ℓ).Range q') =
      true :: (BitCodec.encode gq ++ out_R) := by
    change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _; rw [hEnc]
  have hKeepD : ∀ rg : Fin P.regs, (rg.val ≠ 16 ∧ (rg.val < 150 ∨ 406 ≤ rg.val)) →
      c_n.data.regs rg = c_disp.data.regs rg :=
    fun rg _ => hFrN rg
      (h_ne_of_val (by have := outLen.isLt; have := P.hr₁; hndl_reg_val)) (by h_ne)
  have hDispPresH0 : ∀ rg : Fin P.regs, IsR2PreservedReg P rg → rg.val ≥ 23 →
      c_disp.data.regs rg = c_h0.data.regs rg :=
    fun rg hP2 _ => (hFrDisp rg (by h_nmem)).trans (hPresEx rg hP2)
  have hPackLen : (packBits P.w (true :: (BitCodec.encode gq ++ out_R))).length =
      wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
    rw [packBits_length (by omega)]; simp [Nat.add_comm]
  have hWriteOut : ∀ addr, (addr < bankSz P.w ∨ 2 * bankSz P.w ≤ addr) →
      writeWords c_ex.data.mem (c_ex.data.regs (sSaveOut fb3aJ0))
        (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) addr = c_ex.data.mem addr :=
    fun addr hOut => by
      rw [hSOEx]
      exact writeWords_out _ _ _ _ (by rw [hPackLen]; rcases hOut with h | h <;> omega)
  have hRelN : (st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH).rel
      (hQueryNext P.w c_R1 ptr len outR outLen (BitCodec.encode (⟨.inr gq, ans⟩ :
        Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain, (MPrimGA ℓ Pt + BhGA S ℓ).Range q'))) c_n :=
    ⟨h_sysInv_of_keep hSysDisp fun rg hrg =>
        hKeepD rg ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; omega,
          Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; omega)⟩,
      dBin.preserves_ramDataFits hFitsDisp,
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hDispPresH0 _ (by h_r2_pres) (by hndl_reg_val)).trans
          ((hFrH0 _ (by h_nmem)).trans (r1CapMp hRelG))),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hFrDisp _ (by h_nmem)).trans hRelEx.2.2.2.1),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hFrDisp _ (by h_nmem)).trans hRelEx.2.2.2.2.1),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hFrDisp _ (by h_nmem)).trans hRelEx.2.2.2.2.2.1),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hFrDisp _ (by h_nmem)).trans hRelEx.2.2.2.2.2.2.1),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hFrDisp _ (by h_nmem)).trans hRelEx.2.2.2.2.2.2.2.1),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hFrDisp _ (by h_nmem)).trans hRelEx.2.2.2.2.2.2.2.2.1),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hDispPresH0 _ (by h_r2_pres) (by hndl_reg_val)).trans hF'),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hDispPresH0 _ (by h_r2_pres) (by hndl_reg_val)).trans hC0'),
      (hKeepD _ ⟨by hndl_reg_val, Or.inl (by hndl_reg_val)⟩).trans
        ((hDispPresH0 _ (by h_r2_pres) (by hndl_reg_val)).trans hC1'),
      fun i => (hKeepD _ ⟨by hndl_reg_val, Or.inr (by hndl_reg_val)⟩).trans
        ((hFrDisp _ (by h_nmem)).trans (hRelEx.2.2.2.2.2.2.2.2.2.1 i)),
      fun u hu => by
        rw [hmemN, hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)),
          hWriteOut _ (Or.inr (by omega))]
        exact hRelEx.2.2.2.2.2.2.2.2.2.2 u hu,
      fun i => by
        dsimp only [hQueryNext]; by_cases hEq : i = outLen
        · subst hEq; rw [Function.update_self, hOutN, hOLDisp, hBitsEq]
        · rw [Function.update_of_ne hEq]
          exact (hFrN _ (fun h => hEq (embStage_injective fb3aJ0 P.hr₁ (fR_injective h)))
            (h_embR1_ne_of_val P (x := regTmp1) (by hndl_reg_val) i).symm).trans
            ((hDispPresH0 _ (by h_r2_pres) (by hndl_reg_val)).trans
              ((hFrH0 _ (by h_nmem)).trans (r1Emb1 hRelG i))),
      fun u hu => by
        dsimp only [hQueryNext]
        rw [hmemN, hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)), hSOEx, hBitsEq]
        have hMemG1 :
            writeWords c_ex.data.mem (c_g.data.regs regAOut)
              (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) (bankSz P.w + u) =
            writeWords c_g.data.mem (c_R1.data.regs outR + bankSz P.w)
              (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) (bankSz P.w + u) := by
          rw [hAOEq, show bankSz P.w + c_R1.data.regs outR = c_R1.data.regs outR + bankSz P.w by omega]
          unfold writeWords; split_ifs with hIn
          · rfl
          · exact (hMemOutEx _ (Or.inl (by omega))).trans (hMemLoH0 _ (by omega))
        rw [hMemG1]
        simpa [hOutRLt] using (writeWords_bank_eq (outR := c_R1.data.regs outR)
          (r1Mem1 hRelG) hMemOutR).1 u hu⟩
  exact ⟨c_n, dRet.trans dBin, hpcN, hRelN, fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hTcEx a) id,
    by omega,
    fun addr haddr => by
      rw [hmemN, hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)),
        hWriteOut _ (Or.inl haddr), hMemOutEx _ (Or.inl (by omega)), hMemLoH0 _ (by omega),
        hFrG.2.1 addr haddr],
    fun u hu => by
      rw [hmemN, hMemDisp _ (Or.inl (by unfold fb3aAdvQSlot fb3aR1AnsSlot fb3aSlot; omega)),
        hWriteOut _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega)),
        hMemOutEx _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega)), hMemAdvH0 u hu,
        hFrG.2.2.1 u hu],
    fun rg hP => (hFrN rg (h_r1Pres_ne_embR1 P hP outLen)
      (h_r1Pres_ne_of_val P hP ⟨by hndl_reg_val, by hndl_reg_val⟩)).trans
      ((show c_disp.data.regs rg = c_g.data.regs rg by
          rcases hP with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ <;>
            exact (hDispPresH0 _ (by h_r2_pres) (by hndl_reg_val)).trans (hFrH0 _ (by h_nmem))).trans
        (hFrG.2.2.2 rg hP))⟩

private structure HndlR1RecHooks {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (b bK : QueryBudget) (qStart : ℕ) (P : FB3AParams) (S_R2 : ℕ)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (U : FB3AR1CallUnit P) (maxTime_R1 maxTime_L : ℕ)
    (post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop) where
  Goal : FB3AR1RunSt P → RAMCfg P.R₁.r → RAMCfg P.regs → Prop
  onDet : ∀ {st : FB3AR1RunSt P} {c_R1 c_R1' : RAMCfg P.R₁.r} {c_L c_L' : RAMCfg P.regs},
    ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 c_R1 =
      ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 c_R1' →
    DetNonQuery P.w P.prog maxTime_L c_L c_L' →
    c_R1.time ≤ c_R1'.time → c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) →
    HndlR1Frame P c_L c_L' → Goal st c_R1' c_L' → Goal st c_R1 c_L
  onRand : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs} (d s : Fin P.R₁.r)
    (nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r)
    (nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs),
    P.prog[c_L.pc]? = some (.rand (fR (embStage fb3aJ0 P.hr₁ d)) (fR (embStage fb3aJ0 P.hr₁ s))) →
    c_L.data.regs (fR (embStage fb3aJ0 P.hr₁ s)) = c_R1.data.regs s →
    Fits P.w (c_R1.data.regs s) → c_L.time + 1 ≤ maxTime_L →
    (∀ v, nextL v = ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) v.val,
      c_L.time + 1, c_L.queries, c_L.touched⟩) →
    ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 c_R1 =
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ))
          (.inl (c_R1.data.regs s))) : OracleComp _ _) >>= fun v =>
        ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 (nextR1 v)) →
    simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
      (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L) =
      ((liftM (OracleSpec.query
          (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inl (c_R1.data.regs s))) : OracleComp _ _) >>= fun v =>
        simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L (nextL v))) →
    (∀ v, c_R1.time ≤ (nextR1 v).time ∧
      (nextL v).time ≤ c_L.time + 2 * ((nextR1 v).time - c_R1.time) ∧
      HndlR1Frame P c_L (nextL v) ∧ Goal st (nextR1 v) (nextL v)) →
    Goal st c_R1 c_L
  onHalt : ∀ {st : FB3AR1RunSt P} {c_R1 c_R1_end : RAMCfg P.R₁.r} {c_L c_ex : RAMCfg P.regs}
    {out_R1 : List Bool},
    ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 c_R1 =
      pure (some (out_R1, c_R1_end)) →
    DetNonQuery P.w P.prog maxTime_L c_L c_ex →
    HndlR1Exit S ℓ Pt b bK qStart P S_R2 maxTime_R1 U.exitPC post_R1
      st c_R1 c_L out_R1 c_R1_end c_ex st →
    Goal st c_R1 c_L
  onGameQNone : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_ab : RAMCfg P.regs}
    (gq : (BhGA S ℓ).Domain) (rem : List Bool) (ptr len outR outLen : Fin P.R₁.r),
    U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen) →
    c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 →
    Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) →
    BitCodec.decode (α := (MPrimGA ℓ Pt + BhGA S ℓ).Domain)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) =
      some (.inr gq, rem) →
    (BitCodec.encode gq).length ≤ P.nIO →
    stepBhCounts st.fuelBh st.c0 st.c1 gq = none →
    DetNonQuery P.w P.prog maxTime_L c_L c_ab → c_ab.pc = P.abortPC → FB3ASysInv P c_ab.data →
    (∀ a ∈ c_ab.touched, a < 4 * bankSz P.w) → c_ab.time + 15 ≤ maxTime_L → Goal st c_R1 c_L
  onGameQSome : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_h0 : RAMCfg P.regs}
    {c_R0 : RAMCfg P.R₂.r}
    (gq : (BhGA S ℓ).Domain) (rem : List Bool) (ptr len outR outLen : Fin P.R₁.r)
    (fuel' c0' c1' tH cH wH : ℕ),
    U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen) →
    c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 →
    Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) →
    BitCodec.decode (α := (MPrimGA ℓ Pt + BhGA S ℓ).Domain)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) =
      some (.inr gq, rem) →
    (BitCodec.encode gq).length ≤ P.nIO →
    st.fuelBh = fuel' + 1 → (if bhQueryKind gq = 1 then 1 ≤ st.c1 else 1 ≤ st.c0) →
    c0' = (if bhQueryKind gq = 1 then st.c0 else st.c0 - 1) →
    c1' = (if bhQueryKind gq = 1 then st.c1 - 1 else st.c1) →
    stepBhCounts st.fuelBh st.c0 st.c1 gq = some (fuel', c0', c1') →
    tH ≤ stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq →
    tH ≤ st.tR2 → cH ≤ st.cR2 → wH ≤ st.wR2 →
    ramLoad P.w st.snap2 (BitCodec.encode gq) = some c_R0 →
    DetNonQuery P.w P.prog maxTime_L c_L c_h0 →
    c_h0.pc = P.r2HandlePC + relocR2Off P.R₂.handleP c_R0.pc → c_R0.time = 0 →
    c_h0.time + 2 * (tH - c_R0.time) + 12 * cH + 140 * st.caps.2.2.2.2.2 + 52 ≤ maxTime_L →
    c_h0.time ≤ c_L.time + 22 * P.nIO + 57 →
    (∀ a ∈ c_h0.touched, a < 4 * bankSz P.w) →
    RAMDataFits P.w c_R0.data → FB3AR2Rel P st.caps c_R0 c_h0 →
    ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.handleP tH tH S_R2 ansB
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out_R snap' => out_R ≠ [] →
        (∃ ans, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
          BitCodec.encode gq ++ out_R) ∧
        out_R.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
        BhAnsWordWFSat P.w S ℓ gq ((bhGame S ℓ).decR gq out_R) ∧
        HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel'
          (if bhQueryKind gq = 1 then st.c0 else st.c0 - 1)
          (if bhQueryKind gq = 1 then st.c1 - 1 else st.c1)
          (st.tR2 - tH) (st.cR2 - cH) (st.wR2 - wH) snap') tH c_R0 →
    ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
      (fun _ qbs => match qbs with
        | false :: _ => True
        | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
      P.R₂.handleP tH ansB tH c_R0 →
    Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat.ramMPrimCountAt
      (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.handleP tH ansB tH cH c_R0 →
    Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.ramMPrimWordsAt
      (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.handleP tH ansB tH wH c_R0 →
    (∀ (ans : (BhGA S ℓ).Range gq) (out_R : List Bool)
       (c_R_end : RAMCfg P.R₂.r) (c_ex : RAMCfg P.regs) (caps_ex : SixCaps),
      let bits := BitCodec.encode (⟨.inr gq, ans⟩ :
        Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain, (MPrimGA ℓ Pt + BhGA S ℓ).Range q')
      let c_R1' := hQueryNext P.w c_R1 ptr len outR outLen bits
      let st' := st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH
      out_R ≠ [] →
      BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq ++ out_R →
      out_R.length ≤ hndlBhAnsBudget S ℓ b qStart gq →
      hndlLoopW S ℓ Pt b bK qStart S_R2 st' → RAMDataFits P.w c_R_end.data →
      c_ex.pc = P.r1GameRetPC → FB3AR2Rel P caps_ex c_R_end c_ex →
      unpackWords P.w c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen) = out_R →
      (2 * bankSz P.w ≤ c_ex.data.regs regOutPtr ∧
        c_ex.data.regs regOutPtr + wordsFor P.w (c_ex.data.regs regOutLen) ≤ 3 * bankSz P.w) →
      caps_ex.2.2.2.2.2 ≤ st.caps.2.2.2.2.2 →
      c_ex.time + 140 * caps_ex.2.2.2.2.2 ≤
        c_h0.time + 2 * tH + 12 * cH + 140 * st.caps.2.2.2.2.2 + 3 →
      (∀ a ∈ c_ex.touched, a < 4 * bankSz P.w) →
      (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
        c_ex.data.mem addr = c_h0.data.mem addr) →
      (∀ rg, IsR2PreservedReg P rg → c_ex.data.regs rg = c_h0.data.regs rg) →
      ∃ c_n : RAMCfg P.regs,
        Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + (packBits P.w bits).length) ∧
        (c_R1.time < c_R1'.time ∧ c_R1'.time ≤ maxTime_R1) ∧
        DetNonQuery P.w P.prog maxTime_L c_ex c_n ∧
        c_n.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) + st.timeDelta P st' ∧
        (∀ a < bankSz P.w, c_n.data.mem a = c_L.data.mem a) ∧
        (∀ u < P.slotWords, c_n.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
          c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
        (∀ rg, IsR1PreservedReg P rg → c_n.data.regs rg = c_L.data.regs rg) ∧
        Goal st' c_R1' c_n) →
    Goal st c_R1 c_L

private theorem hndlR1Phase_rec {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {b bK : QueryBudget} {qStart : ℕ}
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : HndlR1Env S ℓ Pt b bK qStart P G S_R2)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    (U : FB3AR1CallUnit P) {maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    (H : HndlR1RecHooks (S := S) (ℓ := ℓ) (Pt := Pt) b bK qStart P S_R2
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK) U maxTime_R1 maxTime_L post_R1) :
    ∀ {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 Q_R1 S_R1
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
        U.p_R1 maxTime_R1
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart)) fuel c_R1 →
      RAMDataFits P.w c_R1.data → RAMDataFits P.w st.snap2.data →
      hndlLoopW S ℓ Pt b bK qStart S_R2 st → st.rel c_R1 c_L →
      c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRemR2 P + 22 * P.nIO + 120 ≤ maxTime_L →
      H.Goal st c_R1 c_L
  | 0, _, _, _, hHalts, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel + 1, st, c_R1, c_L, hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hRel, hpcL, hTcL, hTime => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
      let W₂ := MPrimGA ℓ Pt + keyIndSpec S
      let ansW1 : W₁.Domain → ℕ :=
        ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart)
      let ansB : W₂.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
      have hAnsLe : ∀ q : W₂.Domain,
          ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
        rintro (_ | kq); exact le_rfl; exact hAnsKLe kq
      have hwLo := G.hw_lo; have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
      have hNoFault := hHalts.2.2.2.2.2 .fault
      have hProg := U.hProg; unfold relocCallUnit2 at hProg
      obtain ⟨hP1, hDispP0⟩ := ProgAt.split_append hProg
      obtain ⟨hP2, hHStubsP0⟩ := ProgAt.split_append hP1
      obtain ⟨hBodyP, hQStubsP0⟩ := ProgAt.split_append hP2
      let qSites := advQuerySitesAux 0 U.p_R1; let hSites := advHaltSitesAux 0 U.p_R1
      let qStubsBase := U.basePC + (U.p_R1.map callInstrLen2).sum + 1
      let hStubsBase := qStubsBase + 11 * qSites.length
      have hQStubsP : ProgAt P.prog qStubsBase
          (compileCallQStubsAux (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w)
            (P.r1QPC + 6 * U.phIdx) qStubsBase 0 qSites) := by
        simpa [qStubsBase, compileCallBodyAux2_length, Nat.add_assoc] using hQStubsP0
      have hHStubsP : ProgAt P.prog hStubsBase
          (compileCallHStubsAux (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (bankSz P.w) U.exitPC
            hStubsBase hSites) := by
        simpa [hStubsBase, qStubsBase, compileCallBodyAux2_length, compileCallQStubsAux_length,
          Nat.add_assoc] using hHStubsP0
      have hDispP : ProgAt P.prog (relocCallDispPC2 U.basePC U.p_R1)
          (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0
            (relocCallDispPC2 U.basePC U.p_R1)
            (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) U.basePC U.p_R1 qSites)) := by
        simpa [relocCallDispPC2, hStubsBase, qStubsBase, compileCallBodyAux2_length,
          compileCallQStubsAux_length, compileCallHStubsAux_length, Nat.add_assoc] using hDispP0
      have hpc_lt : c_R1.pc < U.p_R1.length := ramRunHaltsAt_pc_lt hHalts
      have hBodyInstr := compileCallBodyAux2_progAt (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        U.basePC qStubsBase hStubsBase P.abortPC U.p_R1 U.basePC 0 0 0 U.p_R1 hBodyP c_R1.pc hpc_lt
      dsimp only at hBodyInstr
      change match U.p_R1[c_R1.pc]'hpc_lt with | _ => _ at hBodyInstr
      have hOffEq : U.basePC + ((U.p_R1.take c_R1.pc).map callInstrLen2).sum = c_L.pc := hpcL.symm
      have hStepTime1 : c_R1.time + 1 ≤ maxTime_R1 := by
        by_contra hGt
        have hPre : ¬ (c_R1.time + ramInstrPreCost P.w RAMMacros.none (U.p_R1[c_R1.pc]'hpc_lt)
            c_R1.data.regs ≤ maxTime_R1) := by
          cases U.p_R1[c_R1.pc]'hpc_lt <;> simp [ramInstrPreCost] <;> omega
        exact hNoFault (by simp [ramStepWithin, List.getElem?_eq_getElem hpc_lt, hPre, supportAnsAt])
      have hStepDet : ∀ c_R1' : RAMCfg P.R₁.r,
          ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 U.p_R1 c_R1 = pure (.next c_R1') →
          ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1 =
            ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1' ∧
          ramRunHaltsAt W₁ P.w U.p_R1 maxTime_R1 Q_R1 S_R1 ansW1
            (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1' ∧
          ramCanonQueriesWhere W₁ P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO) U.p_R1 maxTime_R1 ansW1
            fuel c_R1' ∧
          RAMDataFits P.w c_R1'.data := fun c_R1' hSt => by
        have hMem : RAMStep.next c_R1' ∈ supportAnsAt (spec := W₁) ansW1
            (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 U.p_R1 c_R1) := by
          rw [hSt]; simp [supportAnsAt]
        exact ⟨by rw [ramExec_step P.w U.p_R1 maxTime_R1 c_R1 (by omega), hSt, pure_bind],
          hHalts.2.2.2.2.2 (.next c_R1') hMem, hCanon.2 (.next c_R1') hMem,
          (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMem)).1 c_R1' rfl⟩
      by_cases hDet : isDetRAMInstr (U.p_R1[c_R1.pc]'hpc_lt) = true
      · let regOf : Fin P.R₁.r → Fin P.regs := fun i => fR (embStage fb3aJ0 P.hr₁ i)
        have hCode : ProgAt P.prog c_L.pc (relocDetCode regOf (some (regTmp1, sBank fb3aJ0))
            U.p_R1.length U.basePC P.abortPC (callOff2 U.p_R1) (U.p_R1[c_R1.pc]'hpc_lt)) := by
          rw [← hOffEq]; cases hI : U.p_R1[c_R1.pc]'hpc_lt with
          | branch cnd _ =>
              rw [hI] at hBodyInstr
              cases cnd <;> simpa [relocDetCode, compileCallInstr2, mapCond, regOf] using hBodyInstr
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
              rw [hI] at hBodyInstr; simpa [relocDetCode, compileCallInstr2, regOf] using hBodyInstr
          | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              simp [hI, isDetRAMInstr] at hDet
        have hOffSucc : callOff2 U.p_R1 (c_R1.pc + 1) = callOff2 U.p_R1 c_R1.pc +
            (relocDetCode regOf (some (regTmp1, sBank fb3aJ0)) U.p_R1.length U.basePC
              P.abortPC (callOff2 U.p_R1) (U.p_R1[c_R1.pc]'hpc_lt)).length := by
          rw [callOff2_succ U.p_R1 hpc_lt]; cases hI : U.p_R1[c_R1.pc]'hpc_lt with
          | branch cnd _ => cases cnd <;> rfl
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rfl
          | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              simp [hI, isDetRAMInstr] at hDet
        have hLenLe := relocDetCode_length_le regOf (some (regTmp1, sBank fb3aJ0)) U.p_R1.length
          U.basePC P.abortPC (callOff2 U.p_R1) _ hDet
        simp only [Option.isSome_some, ↓reduceIte] at hLenLe
        obtain ⟨c_R1', c_L', hSW, _, dL, hpc', htL', htR', htRLe, _, hRegs', hFr', hMem',
          hMemOut', hTc'⟩ :=
          relocDetStep_dnq (G := W₁) (w := P.w) (maxTime_L := maxTime_L) (bankBase := bankSz P.w)
            (bankSize := bankSz P.w) regOf
            (fun _ _ h => embStage_injective fb3aJ0 P.hr₁ (fR_injective h))
            (some (regTmp1, sBank fb3aJ0)) (callOff2 U.p_R1) (List.getElem?_eq_getElem hpc_lt)
            hDet hCode hpcL hOffSucc (r1Emb1 hRel) (r1Mem1 hRel)
            (fun _ h => by cases h; exact hRel.1.2.2.2.2.1)
            (fun _ i h => by
              cases h; exact (h_embR1_ne_of_val P (x := regTmp1) (by hndl_reg_val) i).symm)
            (by simp) (by omega) (by omega) (fun h => hNoFault (by rw [h]; simp [supportAnsAt]))
            (fun c' hSt => ramRunHaltsAt_memOK (hStepDet c' hSt).2.1)
            (fun c' hSt => ramRunHaltsAt_pc_lt (hStepDet c' hSt).2.1)
        obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' hSW
        have hRel' : st.rel c_R1' c_L' := r1Rel_of_low hRel
          (fun rg hrg => by
            have hRg : (rg.val < 150 ∨ 406 ≤ rg.val) ∧ rg.val ≠ 16 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; omega
            exact hFr' rg
              (fun i => h_ne_of_val (by have := i.isLt; have := P.hr₁; dsimp only [regOf]; hndl_reg_val))
              (fun _ h => by cases h; h_ne))
          (dL.preserves_ramDataFits hRel.2.1)
          (fun u hu => (hMemOut' _ (Or.inr (by omega))).trans (r1Mem2 hRel u hu)) hRegs' hMem'
        have hFrAll : HndlR1Frame P c_L c_L' :=
          ⟨by simpa [show bankSz P.w + bankSz P.w = 2 * bankSz P.w by omega] using hTc',
           fun a ha => hMemOut' a (Or.inl ha),
           fun u hu => hMemOut' _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega)),
           fun rg hP => hFr' rg (fun i => h_r1Pres_ne_embR1 P hP i)
             (fun _ h => by
               cases h; exact h_r1Pres_ne_of_val P hP ⟨by hndl_reg_val, by hndl_reg_val⟩)⟩
        exact H.onDet hEx dL (by omega) (by omega) hFrAll
          (hndlR1Phase_rec env ansK hAnsKLe U H hH' hC' hF' hFitsSnap hLoop hRel' hpc'
            (h_tc_sub_bank1 hTcL hFrAll.1) (by omega))
      cases hI : U.p_R1[c_R1.pc]'hpc_lt with
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
          simp [hI, isDetRAMInstr] at hDet
      | rand d s =>
          rw [hI] at hBodyInstr; dsimp only at hBodyInstr
          have hp_R : U.p_R1[c_R1.pc]? = some (.rand d s) := by
            rw [List.getElem?_eq_getElem hpc_lt, hI]
          have hp_L : P.prog[c_L.pc]? =
              some (.rand (fR (embStage fb3aJ0 P.hr₁ d)) (fR (embStage fb3aJ0 P.hr₁ s))) := by
            rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
          have hFitS : Fits P.w (c_R1.data.regs s) := hFitsR.1 s
          let nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r := fun v =>
            ⟨c_R1.pc + 1, c_R1.data.set d v.val, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
          let nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs := fun v =>
            ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) v.val,
              c_L.time + 1, c_L.queries, c_L.touched⟩
          refine H.onRand d s nextR1 nextL hp_L (r1Emb1 hRel s) hFitS (by omega) (fun _ => rfl)
            (fb3aRamExec_rand_raw (spec := W₁) P.w maxTime_R1 c_R1 hp_R hStepTime1 hFitS)
            (simulateQ_ramExec_rand' (spec := W₂) (ansB := ansB) P.w maxTime_L c_L hp_L
              (r1Emb1 hRel s) (by omega) hFitS) fun v => ?_
          have hvFit : Fits P.w v.val := by unfold Fits at hFitS ⊢; omega
          have hMemV : RAMStep.next (nextR1 v) ∈ supportAnsAt (spec := W₁) ansW1
              (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 U.p_R1 c_R1) := by
            unfold ramStepWithin ramStep
            simp only [hp_R, ramInstrPreCost, hStepTime1, ↓reduceIte, bind_assoc, supportAnsAt,
              simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, by simp [restrictAnsAt],
              by simp [hvFit, nextR1, show c_R1.time < maxTime_R1 by omega]⟩
          have hFrV : HndlR1Frame P c_L (nextL v) :=
            ⟨Finset.subset_union_left, fun _ _ => rfl, fun _ _ => rfl,
             fun rg hP => by
               simp [nextL, RAMData.set, Function.update_of_ne (h_r1Pres_ne_embR1 P hP d)]⟩
          exact ⟨by dsimp [nextR1]; omega, by dsimp [nextL, nextR1]; omega, hFrV,
            hndlR1Phase_rec env ansK hAnsKLe U H (hHalts.2.2.2.2.2 (.next (nextR1 v)) hMemV)
              (hCanon.2 (.next (nextR1 v)) hMemV)
              ((ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMemV)).1
                (nextR1 v) rfl)
              hFitsSnap hLoop (hRel.set_embR1 d hvFit (nextR1 v) (nextL v) rfl rfl)
              (by dsimp [nextL, nextR1]
                  rw [hpcL, callOff2_succ U.p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
              (h_tc_sub_bank1 hTcL hFrV.1) (by dsimp [nextL, nextR1]; omega)⟩
      | «macro» id ptr len outR outLen =>
          exfalso
          have hp_R : U.p_R1[c_R1.pc]? = some (.«macro» id ptr len outR outLen) := by
            rw [List.getElem?_eq_getElem hpc_lt, hI]
          exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, RAMMacros.none, supportAnsAt])
      | halt ptr len =>
          rw [hI] at hBodyInstr; dsimp only at hBodyInstr; obtain ⟨m, hm, hJmpH, hSiteH⟩ := hBodyInstr
          have hp_R : U.p_R1[c_R1.pc]? = some (.halt ptr len) := by
            rw [List.getElem?_eq_getElem hpc_lt, hI]
          have hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 := by
            by_contra hN
            exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hN, supportAnsAt])
          have hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) := by
            by_contra hN
            exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hN, supportAnsAt])
          let nw := wordsFor P.w (c_R1.data.regs len)
          let out_R1 := unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)
          let c_R1_end : RAMCfg P.R₁.r :=
            { c_R1 with
              time := c_R1.time + 1 + nw
              touched := c_R1.touched ∪ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw) }
          have hStepH : ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 U.p_R1 c_R1 =
              pure (.halt out_R1 c_R1_end) := by
            simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R,
              nw, out_R1, c_R1_end, Nat.add_assoc]
          obtain ⟨_, _, _, hMemEnd, hPostEnd⟩ :=
            hHalts.2.2.2.2.2 (.halt out_R1 c_R1_end) (by rw [hStepH]; simp [supportAnsAt])
          have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw),
              x < bankSz P.w := fun x hx => hMemEnd x (Finset.mem_union_right _ hx)
          have hPtrLt : c_R1.data.regs len ≠ 0 → c_R1.data.regs ptr < bankSz P.w := fun hne => by
            have hpos := h_wordsFor_pos (w := P.w) (by omega) hne
            exact hRangeIn (c_R1.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by dsimp [nw]; omega⟩)
          let c_st : RAMCfg P.regs :=
            ⟨hStubsBase + 5 * m, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
          have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st :=
            dnq_jump c_L (by rw [← hOffEq]; simpa using hJmpH 0 (by simp)) (by omega)
          have hHStubP := compileCallHStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w)
            U.exitPC hStubsBase hSites hHStubsP m hm
          rw [hSiteH] at hHStubP
          obtain ⟨c_ex, dStub, hpcEx, hmemEx, _, htcEx, htEx, hAPEx, hALEx, hFrEx⟩ :=
            compileCallHStub_detNonQuery P G (maxTime := maxTime_L) hHStubP c_st rfl hRel.1.1
              (fun hne => by rw [r1Emb1 hRel ptr]; rw [r1Emb1 hRel len] at hne; exact hPtrLt hne)
              (by dsimp [c_st]; omega)
          rw [r1Emb1 hRel len, r1Emb1 hRel ptr] at hAPEx; rw [r1Emb1 hRel len] at hALEx
          have hRelEnd : st.rel c_R1_end c_ex :=
            r1Rel_of_frame hRel [regAPtr, regALen]
              (fun rg h => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
                exact hFrEx rg h.1 h.2)
              (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl <;> constructor <;> hndl_reg_val)
              ((dJmp.trans dStub).preserves_ramDataFits hRel.2.1) (fun _ => rfl)
              (fun u hu => by rw [hmemEx]; exact r1Mem2 hRel u hu)
              (fun u hu => by rw [hmemEx]; exact r1Mem1 hRel u hu)
          have hOutB : bankSz P.w ≤ c_ex.data.regs regAPtr ∧
              c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w := by
            rw [hAPEx, hALEx]; by_cases hl0 : c_R1.data.regs len = 0
            · simp [hl0, wordsFor_zero]; omega
            · simp only [hl0, ↓reduceIte]
              have hpos := h_wordsFor_pos (w := P.w) (by omega) hl0
              have hEnd := hRangeIn (c_R1.data.regs ptr + nw - 1)
                (Finset.mem_Ico.2 ⟨by dsimp [nw]; omega, by dsimp [nw]; omega⟩)
              dsimp [nw] at hEnd; omega
          exact H.onHalt
            (by rw [ramExec_step P.w U.p_R1 maxTime_R1 c_R1 (by omega), hStepH, pure_bind])
            (dJmp.trans dStub)
            ⟨hpcEx, hPostEnd, hFitsR, hFitsSnap, hLoop, hRelEnd,
             by rw [hmemEx, hAPEx, hALEx, Nat.add_comm (bankSz P.w)]
                exact unpackWords_bank_eq (r1Mem1 hRel) hRangeIn,
             hOutB, ⟨by dsimp [c_R1_end]; omega, by dsimp [c_R1_end]; omega⟩, st.le_refl, rfl,
             by rw [st.timeDelta_self]; dsimp [c_st, c_R1_end] at htEx ⊢; omega,
             fun a ha => hTcL a (htcEx ▸ ha), fun _ _ => by rw [hmemEx], fun _ _ => by rw [hmemEx],
             fun rg hP => hFrEx rg
               (h_r1Pres_ne_of_val P hP ⟨by hndl_reg_val, by hndl_reg_val⟩)
               (h_r1Pres_ne_of_val P hP ⟨by hndl_reg_val, by hndl_reg_val⟩)⟩
      | query ptr len outR outLen =>
          rw [hI] at hBodyInstr; dsimp only at hBodyInstr; obtain ⟨k, hk, hJmpQ, hSiteQ⟩ := hBodyInstr
          have hp_R : U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen) := by
            rw [List.getElem?_eq_getElem hpc_lt, hI]
          have hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 := by
            by_contra hN
            exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hN, supportAnsAt])
          have hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) := by
            by_contra hN
            exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hN, supportAnsAt])
          have hQPre := hHalts.2.2.2.2.1; unfold ramQueryPreOK at hQPre; simp only [hp_R] at hQPre
          have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr)
              (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)), x < bankSz P.w :=
            fun x hx => hQPre.2.2 x (Finset.mem_union_right _ hx)
          cases hDec_R : BitCodec.decode (α := W₁.Domain)
              (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) with
          | none =>
              exfalso
              exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R,
                hFitsIn_R, hDec_R, supportAnsAt])
          | some p =>
          rcases p with ⟨q, rem⟩
          have hCanonHere := hCanon.1; simp only [hp_R] at hCanonHere
          obtain ⟨hRawLe, gq, hGqEq⟩ := hCanonHere (by omega)
          have hqEq : q = .inr gq := by
            rw [hGqEq, fb3aDecode_inr_bhGA gq] at hDec_R
            simp only [Option.some.injEq, Prod.mk.injEq] at hDec_R; exact hDec_R.1.symm
          subst hqEq
          have hGqLen : (BitCodec.encode gq).length ≤ P.nIO := by
            have hL := unpackWords_length (w := P.w) (by omega) c_R1.data.mem
              (c_R1.data.regs ptr) (c_R1.data.regs len)
            rw [hGqEq] at hL; simp at hL; omega
          have hPtrLt : c_R1.data.regs len ≠ 0 → c_R1.data.regs ptr < bankSz P.w := fun hne => by
            have hpos := h_wordsFor_pos (w := P.w) (by omega) hne
            exact hRangeIn (c_R1.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          have hSitesLen : qSites.length ≤ U.p_R1.length := advQuerySitesAux_length_le 0 U.p_R1
          have hPow40 : 2 ^ 40 < 2 ^ P.w := Nat.pow_lt_pow_right (by decide) (by omega)
          have hFitK : Fits P.w k := by
            unfold Fits; dsimp only [qSites] at hSitesLen; have := U.hLen40; omega
          let c_st : RAMCfg P.regs :=
            ⟨qStubsBase + 11 * k, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
          have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st :=
            dnq_jump c_L (by rw [← hOffEq]; simpa using hJmpQ 0 (by simp)) (by omega)
          have hQStubP := compileCallQStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w)
            (bankSz P.w) (P.r1QPC + 6 * U.phIdx) qStubsBase 0 qSites hQStubsP k hk
          rw [hSiteQ, Nat.zero_add] at hQStubP
          obtain ⟨c_rt, dStub, hpcRt, hmemRt, _, htcRt, htRt, hAPRt, hALRt, hAORt, hRetRt, hFrRt⟩ :=
            compileCallQStub_detNonQuery P G (maxTime := maxTime_L) hQStubP c_st rfl hRel.1.1
              (fun hne => by rw [r1Emb1 hRel ptr]; rw [r1Emb1 hRel len] at hne; exact hPtrLt hne)
              hFitK (by dsimp [c_st]; omega)
          rw [r1Emb1 hRel len, r1Emb1 hRel ptr] at hAPRt
          rw [r1Emb1 hRel len] at hALRt; rw [r1Emb1 hRel outR] at hAORt
          have hSysRt : FB3ASysInv P c_rt.data := h_sysInv_of_not_mem hRel.1 (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> hndl_reg_val) hFrRt
          have hUnpRt : unpackWords P.w c_rt.data.mem (c_rt.data.regs regAPtr)
              (c_rt.data.regs regALen) = true :: BitCodec.encode gq := by
            rw [hmemRt, hAPRt, hALRt, Nat.add_comm (bankSz P.w)]
            exact (unpackWords_bank_eq (r1Mem1 hRel) hRangeIn).trans hGqEq
          have hAPInBank : bankSz P.w ≤ c_rt.data.regs regAPtr ∧
              c_rt.data.regs regAPtr < 2 * bankSz P.w := by
            rw [hAPRt]; split_ifs with hl0; omega; have := hPtrLt hl0; omega
          have hSrcBankRt : bankSz P.w ≤ c_rt.data.regs regAPtr ∧
              c_rt.data.regs regAPtr + wordsFor P.w (c_rt.data.regs regALen) ≤ 2 * bankSz P.w := by
            rw [hAPRt, hALRt]; split_ifs with hl0
            · simp [hl0, wordsFor_zero]; omega
            · have hpos := h_wordsFor_pos (w := P.w) (by omega) hl0
              have hEnd := hRangeIn (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len) - 1)
                (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
          obtain ⟨c_r2, dRouter, hpcR2, hmemR2, _, htcR2, htR2, hPhR2, _, hFrR2⟩ :=
            stagePhaseRouter_det P G (maxTime := maxTime_L) U.phIdx U.hPh c_rt hpcRt hSysRt
              hUnpRt (by dsimp [c_st] at htRt; omega)
          simp only [↓reduceIte] at hpcR2
          have dToR2 := dJmp.trans (dStub.trans dRouter)
          have hR2OfL : ∀ rg : Fin P.regs,
              rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0,
                regHubCaller hrChain] : List _) →
              c_r2.data.regs rg = c_L.data.regs rg := fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            exact (hFrR2 rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2 hrg.2.2.2.1).trans
              (hFrRt rg (by simp [hrg]))
          have hFitsR2 : RAMDataFits P.w c_r2.data := dToR2.preserves_ramDataFits hRel.2.1
          have hAPR2 : c_r2.data.regs regAPtr = c_rt.data.regs regAPtr :=
            hFrR2 _ (by h_ne) (by h_ne) (by h_ne)
          have hALR2 : c_r2.data.regs regALen = c_R1.data.regs len :=
            (hFrR2 _ (by h_ne) (by h_ne) (by h_ne)).trans hALRt
          have hAOR2 : c_r2.data.regs regAOut = c_rt.data.regs regAOut :=
            hFrR2 _ (by h_ne) (by h_ne) (by h_ne)
          have hRetR2 : c_r2.data.regs regRetIdx = k :=
            (hFrR2 _ (by h_ne) (by h_ne) (by h_ne)).trans hRetRt
          have hUnpR2 : unpackWords P.w c_r2.data.mem (c_r2.data.regs regAPtr)
              (c_r2.data.regs regALen) = true :: BitCodec.encode gq := by
            rw [hmemR2, hAPR2, hALR2, ← hALRt, hUnpRt]
          have hTcR2Sub : c_r2.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) :=
            fun x hx => by
              rw [htcR2, htcRt] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0
              · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hAPInBank.1, hAPInBank.2⟩)
              · exact Finset.mem_union_left _ hx0
          have hRelG : st.rel c_R1 c_r2 :=
            r1Rel_of_frame hRel
              [regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0, regHubCaller hrChain]
              hR2OfL (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  constructor <;> hndl_reg_val)
              hFitsR2 (fun _ => rfl)
              (fun u hu => by rw [hmemR2, hmemRt]; exact r1Mem2 hRel u hu)
              (fun u hu => by rw [hmemR2, hmemRt]; exact r1Mem1 hRel u hu)
          have hFrG : HndlR1Frame P c_L c_r2 :=
            ⟨hTcR2Sub, fun _ _ => by rw [hmemR2, hmemRt], fun _ _ => by rw [hmemR2, hmemRt],
             fun rg hP => hR2OfL rg (by
               simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
               repeat (first
                 | constructor; exact h_r1Pres_ne_of_val P hP ⟨by hndl_reg_val, by hndl_reg_val⟩
                 | exact h_r1Pres_ne_of_val P hP ⟨by hndl_reg_val, by hndl_reg_val⟩))⟩
          have hSlotGq : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords := by
            have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega)
            have := env.hSlot; omega
          have hGQ := r1GameQSeg_det P G (maxTime := maxTime_L) st.snap2 c_r2 gq hpcR2 hRelG.1
            hRelG.2.1 hUnpR2 (by rw [hAPR2, hALR2, ← hALRt]; exact hSrcBankRt) hSlotGq
            (r1Mem2 hRelG) (by dsimp [c_st] at htRt; unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
          have hNotLenGt : ¬ (min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length) := by
            have := env.hLenFit; omega
          simp only [hNotLenGt, ↓reduceIte, hRelG.2.2.2.2.2.2.2.2.2.1,
            hRelG.2.2.2.2.2.2.2.2.2.2.1, hRelG.2.2.2.2.2.2.2.2.2.2.2.1] at hGQ
          cases hSt : stepBhCounts st.fuelBh st.c0 st.c1 gq with
          | none =>
              rw [hSt] at hGQ
              obtain ⟨c_ab, dGQ, hpcAb, hSysAb, hTcAb, htAb⟩ := hGQ
              exact H.onGameQNone gq rem ptr len outR outLen hp_R hpre_R hFitsIn_R hDec_R hGqLen
                hSt (dToR2.trans dGQ) hpcAb hSysAb
                (fun a ha => (hTcAb a ha).elim (h_tc_sub_bank1 hTcL hFrG.1 a) id)
                (by dsimp [c_st] at htRt; unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
          | some tri =>
              rcases tri with ⟨fuel', c0', c1'⟩; rw [hSt] at hGQ
              obtain ⟨c_R0, c_h0, hLoad0, dGQ, hpcH0, hc0pc, hc0t, _, hc0r, hSysH0, hFitsH0,
                hBankH0, hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0, hMem2H0, hMemLoH0,
                hMemAdvH0, hFrH0, _, hTcH0, htH0⟩ := hGQ
              obtain ⟨hFuelEq, hKindPos, hC0Eq, hC1Eq⟩ := stepBhCounts_some_iff hSt
              have hLoop' := hLoop; dsimp only [hndlLoopW] at hLoop'; rw [hFuelEq] at hLoop'
              obtain ⟨tH, cH, wH, htHDecl, htHLe, hcHLe, hwHLe, ⟨c_R0', hLoadH, hHH⟩,
                hCanH, hCntH, hWdsH⟩ := hLoop'.2 gq hGqLen hKindPos
              have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadH.symm.trans hLoad0); subst c_R0'
              have hRelH0 : FB3AR2Rel P st.caps c_R0 c_h0 :=
                ⟨hSysH0, hFitsH0, hBankH0,
                 (hFrH0 _ (by h_nmem)).trans hRelG.2.2.2.1,
                 (hFrH0 _ (by h_nmem)).trans hRelG.2.2.2.2.1,
                 (hFrH0 _ (by h_nmem)).trans hRelG.2.2.2.2.2.1,
                 (hFrH0 _ (by h_nmem)).trans hRelG.2.2.2.2.2.2.1,
                 (hFrH0 _ (by h_nmem)).trans hRelG.2.2.2.2.2.2.2.1,
                 (hFrH0 _ (by h_nmem)).trans hRelG.2.2.2.2.2.2.2.2.1,
                 fun i => (hFrH0 _ (by h_nmem)).trans ((r1Emb2 hRelG i).trans (congrFun hc0r i).symm),
                 hMem2H0⟩
              have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * st.fuelBh =
                  fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                rw [hFuelEq]; unfold fb3aStepGlueBh; ring
              have htH0L : c_h0.time ≤ c_L.time + 22 * P.nIO + 57 := by dsimp [c_st] at htRt; omega
              refine H.onGameQSome gq rem ptr len outR outLen fuel' c0' c1' tH cH wH
                hp_R hpre_R hFitsIn_R hDec_R hGqLen hFuelEq hKindPos hC0Eq hC1Eq hSt
                htHDecl htHLe hcHLe hwHLe hLoadH (dToR2.trans dGQ)
                (by rw [hpcH0, hc0pc, relocR2Off_zero, Nat.add_zero]) hc0t
                (by unfold FB3AR1RunSt.timeRemR2 at hTime; rw [hc0t]; omega)
                htH0L (fun a ha => (hTcH0 a ha).elim (h_tc_sub_bank1 hTcL hFrG.1 a) id)
                (ramDataFits_ramLoad hFitsSnap hLoad0) hRelH0
                (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
                  (fun _ (hs : ∀ a ∈ _, a < S_R2) a ha => lt_of_lt_of_le (hs a ha) env.hSR2Le) hHH)
                (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanH c_R0 hLoadH))
                (fb3aRamMPrimCountAt_mono_ans hAnsLe
                  (hndlRamMPrimCountAt_to_modelAdvKLink (hCntH c_R0 hLoadH)))
                (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsH c_R0 hLoadH))
                fun ans out_R c_R_end c_ex caps_ex hOutNe hEnc hOutLenLe hLoopNext hFitsEnd
                    hpcEx hRelEx hOutEq hOutB hCapExLe htEx hTcEx hMemOutEx hPresEx => ?_
              have hShortAns : ShortAnsAt W₁ ansW1 (.inr gq) ans := by
                change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤
                  (true :: BitCodec.encode gq).length + hndlBhAnsBudget S ℓ b qStart gq
                rw [hEnc]; simp; omega
              obtain ⟨hF1, hF2R, htNR, hMemAns, hHAns, hFR_n⟩ :=
                ramRunHaltsAt_query_ans hp_R hpre_R hFitsIn_R hDec_R hHalts hFitsR hShortAns
              have hCAns := hCanon.2 (.next (hQueryNext P.w c_R1 ptr len outR outLen
                (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')))) hMemAns
              have hMemOutR : ∀ x ∈ Finset.Ico (c_R1.data.regs outR)
                  (c_R1.data.regs outR + (packBits P.w
                    (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length),
                  x < bankSz P.w :=
                fun x hx => ramRunHaltsAt_memOK hHAns x (Finset.mem_union_right _ hx)
              have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q') =
                  true :: (BitCodec.encode gq ++ out_R) := by
                change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _; rw [hEnc]
              have hWsLenEq : (packBits P.w
                  (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length =
                  wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
                rw [packBits_length (by omega), hBitsEq]; simp [Nat.add_comm]
              obtain ⟨hOutRLt, hOutEndLt⟩ := h_out_bank_bounds (by omega)
                (show 1 ≤ (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length
                  by rw [hBitsEq]; simp) hMemOutR
              have hAOEq : c_r2.data.regs regAOut = bankSz P.w + c_R1.data.regs outR := by
                rw [hAOR2, hAORt]; simp [hOutRLt]
              let st' := st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH
              have hLe' : st'.le st := hndl_stepBh_le hFuelEq hCapExLe
              have hRemEq := hndl_timeRemR2_eq (P := P) hLe' rfl
              have hDel : st.timeDelta P st' = fb3aStepGlueBh P.nIO P.nAns1 + 2 * tH + 12 * cH +
                  140 * (st.caps.2.2.2.2.2 - caps_ex.2.2.2.2.2) :=
                hndl_timeDelta_stepBh (P := P) (st := st) (snap2' := ⟨c_R_end.data, c_R_end.touched⟩)
                  (caps' := caps_ex) (c0' := c0') (c1' := c1') (wH := wH) hFuelEq htHLe hcHLe
              have hOutN1 : out_R.length ≤ P.nAns1 := le_trans hOutLenLe (env.hTightAns gq)
              obtain ⟨c_n, dRetBin, hpcN, hRelN, hTcN, htN, hMLoN, hMS0N, hPrN⟩ :=
                hndl_r1_gameRet_return env U (maxTime_L := maxTime_L) gq ans out_R hk
                  (Nat.zero_add c_R1.pc ▸ hSiteQ) hDispP hGqLen hOutNe hOutN1 hEnc hRelG hFrG
                  hRetR2 hPhR2 hAOEq hOutRLt (by rwa [← hBitsEq])
                  ⟨by rw [hAOEq]; omega, by rw [hAOEq, ← hWsLenEq]; omega⟩
                  hSO hSR hSQL hF'H0 hC0'H0 hC1'H0 hSlot1H0 hMemLoH0 hMemAdvH0 hFrH0
                  hpcEx hRelEx hOutEq hOutB hTcEx hMemOutEx hPresEx
                  (by unfold fb3aStepGlueBh at hDel; omega)
              have htR_lt : c_R1.time < (hQueryNext P.w c_R1 ptr len outR outLen
                  (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).time ∧
                  (hQueryNext P.w c_R1 ptr len outR outLen
                  (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).time ≤ maxTime_R1 :=
                ⟨by dsimp [hQueryNext]; omega, htNR⟩
              have htNLe : c_n.time ≤ c_L.time + 2 * ((hQueryNext P.w c_R1 ptr len outR outLen
                  (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).time -
                  c_R1.time) + st.timeDelta P st' := by
                unfold fb3aStepGlueBh at hDel; omega
              exact ⟨c_n, hF1, hF2R, htR_lt, dRetBin, htNLe, hMLoN, hMS0N, hPrN,
                hndlR1Phase_rec env ansK hAnsKLe U H (st := st') hHAns hCAns hFR_n hFitsEnd
                  hLoopNext hRelN hpcN hTcN (by omega)⟩

private theorem hndlR1Phase_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {b bK : QueryBudget} {qStart : ℕ}
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : HndlR1Env S ℓ Pt b bK qStart P G S_R2)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    (U : FB3AR1CallUnit P) {maxTime_R1 Q_R1 S_R1 maxTime_L W_other : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 Q_R1 S_R1
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w
      (hndlStage1OnlyBhQBufOK S ℓ P.nIO) U.p_R1 maxTime_R1
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart)) fuel c_R1)
    (hFitsR : RAMDataFits P.w c_R1.data) (hFitsSnap : RAMDataFits P.w st.snap2.data)
    (hLoop : hndlLoopW S ℓ Pt b bK qStart S_R2 st) (hRel : st.rel c_R1 c_L)
    (hpcL : c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRemR2 P + 22 * P.nIO + 120 ≤
      maxTime_L)
    (hExit : ∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs)
        (st_ex : FB3AR1RunSt P),
      HndlR1Exit S ℓ Pt b bK qStart P S_R2 maxTime_R1 U.exitPC post_R1
        st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
      SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
        maxTime_L (W_other + st_ex.wR2) c_ex) :
    SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
      maxTime_L (W_other + st.wR2) c_L := by
  let ansB := ansBudgetSum (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let hooks : HndlR1RecHooks (S := S) (ℓ := ℓ) (Pt := Pt) b bK qStart P S_R2 ansB U
      maxTime_R1 maxTime_L post_R1 :=
    { Goal := fun st c_R1 c_L =>
        (∀ out_R1 c_R1_end c_ex st_ex,
          HndlR1Exit S ℓ Pt b bK qStart P S_R2 maxTime_R1 U.exitPC post_R1
            st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
          SafeFrom P ansB maxTime_L (W_other + st_ex.wR2) c_ex) →
        SafeFrom P ansB maxTime_L (W_other + st.wR2) c_L
      onDet := fun {st _ _ _ _} _ dNQ hTR hTL hFr hRec hEx =>
        SafeFrom.of_detNonQuery dNQ (hRec fun _ _ _ _ hE =>
          hEx _ _ _ _ (hE.lift hTR st.le_refl rfl (by rw [st.timeDelta_self]; omega)
            hFr.2.1 hFr.2.2.1 hFr.2.2.2))
      onRand := fun {st c_R1 _} _ s _ _ hpL hRegS hFitS hTimeL hNLDef _ _ hBr hEx =>
        SafeFrom.of_rand hpL hTimeL (by rw [hRegS]; exact hFitS) fun v => by
          let v' : Fin (c_R1.data.regs s + 1) := ⟨v.val, by rw [← hRegS]; exact v.isLt⟩
          obtain ⟨hTR, hTL, hFr, hRec⟩ := hBr v'
          rw [← hNLDef v']
          exact hRec fun _ _ _ _ hE =>
            hEx _ _ _ _ (hE.lift hTR st.le_refl rfl (by rw [st.timeDelta_self]; omega)
              hFr.2.1 hFr.2.2.1 hFr.2.2.2)
      onHalt := fun _ dNQ hE hEx => SafeFrom.of_detNonQuery dNQ (hEx _ _ _ _ hE)
      onGameQNone := fun _ _ _ _ _ _ _ _ _ _ _ _ dAb hpcAb hSysAb hTcAb htAb _ =>
        SafeFrom.of_detNonQuery dAb
          (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB _ hpcAb
            hSysAb.1 hSysAb.2.1 hTcAb (by omega)).1
      onGameQSome := fun {st _ _ c_h0 _} gq _ _ _ _ _ fuel' c0' c1' tH cH wH
          _ _ _ _ _ hFuelEq _ hC0Eq hC1Eq _ _ _ _ hwHLe
          _ dToH0 hpcH0 hc0t hTime1 _ hTcH0 hFR0 hRelH0 hHH hCan hCnt hWds retCont hEx => by
        refine SafeFrom.of_detNonQuery dToH0
          (SafeFrom.mono_words (W₁ := (W_other + (st.wR2 - wH)) + wH) ?_ (by omega))
        exact fb3aR2Phase_safe P G (phIdx := 1) (by decide) rfl env.hLen40_R2 env.hnKiFit
          P.prog_segments.2.2.2.2.2.1 hHH hCan hCnt hWds hFR0 hRelH0 hpcH0 hTcH0 hTime1
          fun out_R c_R_end c_ex caps_ex _ _ hpcEx hPost hFitsEnd hRelEx hOutEq hOutB _ _
              hCapExLe htEx hTcEx hMemOutEx hPresEx => by
            by_cases hOutNil : out_R = []
            · have hOL0 : c_ex.data.regs regOutLen = 0 := by
                have h := unpackWords_length (w := P.w) (by have := G.hw_lo; omega) c_ex.data.mem
                  (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
                rw [hOutEq, hOutNil] at h; simpa using h.symm
              obtain ⟨c_ab, dAb0, hpcAb, hDataAb, hTcAb, htAb⟩ :=
                r1GameRetSeg_abort_zero P (maxTime := maxTime_L) c_ex hpcEx hRelEx.1.1 hOL0
                  (by rw [hc0t] at htEx; omega)
              exact SafeFrom.of_detNonQuery dAb0
                (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb
                  (hDataAb ▸ hRelEx.1.1) (hDataAb ▸ hRelEx.1.2.1) (hTcAb ▸ hTcEx)
                  (by rw [hc0t] at htEx; omega)).1
            · obtain ⟨⟨ans, hEnc⟩, hOutLenLe, _, hLoop'⟩ := hPost hOutNil
              rw [← hC0Eq, ← hC1Eq] at hLoop'
              obtain ⟨c_n, _, _, htR, dRetBin, htN, hMLoN, hMS0N, hPrN, hRec⟩ :=
                retCont ans out_R c_R_end c_ex caps_ex hOutNil hEnc hOutLenLe hLoop' hFitsEnd
                  hpcEx hRelEx hOutEq hOutB hCapExLe (by rw [hc0t] at htEx; omega)
                  hTcEx hMemOutEx hPresEx
              exact SafeFrom.of_detNonQuery dRetBin
                (SafeFrom.mono_words (W₁ := W_other + (st.wR2 - wH))
                  (hRec fun _ _ _ _ hE =>
                    hEx _ _ _ _ (hE.lift (by omega) (hndl_stepBh_le hFuelEq hCapExLe) rfl
                      htN hMLoN hMS0N hPrN)) (by omega)) }
  exact hndlR1Phase_rec env ansK hAnsKLe U hooks hHalts hCanon hFitsR hFitsSnap hLoop
    hRel hpcL hTcL hTime hExit

private theorem hndlR1Phase_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {b bK : QueryBudget} {qStart : ℕ}
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : HndlR1Env S ℓ Pt b bK qStart P G S_R2)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (U : FB3AR1CallUnit P) {maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {K_exit : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)) Bool}
    (hAbsExit : ∀ o, DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
      (pure false) (K_exit (o, none)))
    {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 Q_R1 S_R1
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w
      (hndlStage1OnlyBhQBufOK S ℓ P.nIO) U.p_R1 maxTime_R1
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart)) fuel c_R1)
    (hFitsR : RAMDataFits P.w c_R1.data) (hFitsSnap : RAMDataFits P.w st.snap2.data)
    (hLoop : hndlLoopW S ℓ Pt b bK qStart S_R2 st)
    (hObsLoop : hndlObsLoopW S MP b bK qStart st)
    (hRel : st.rel c_R1 c_L) (hpcL : c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRemR2 P + 22 * P.nIO + 120 ≤
      maxTime_L)
    (hExit : ∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs)
        (st_ex : FB3AR1RunSt P),
      HndlR1Exit S ℓ Pt b bK qStart P S_R2 maxTime_R1 U.exitPC post_R1
        st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
      hndlObsLoopW S MP b bK qStart st_ex →
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
        (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
          (decodeExecBool <$> simulateQ
            (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_ex)))
        (K_exit (some (out_R1, c_R1_end), st_ex.obs))) :
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
      (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        (decodeExecBool <$> simulateQ
          (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L)))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        ((simulateQ (fb3aObsLiftImpl P MP)
          (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w U.p_R1 maxTime_R1 c_R1))).run st.obs) >>=
          K_exit) := by
  let W₁ := MPrimGA ℓ Pt + BhGA S ℓ; let W₂ := MPrimGA ℓ Pt + keyIndSpec S
  let ansK := hndlKeyIndAnsBudget S bK
  let ansB : W₂.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let hooks : HndlR1RecHooks (S := S) (ℓ := ℓ) (Pt := Pt) b bK qStart P S_R2 ansB U
      maxTime_R1 maxTime_L post_R1 :=
    { Goal := fun st c_R1 c_L =>
        hndlObsLoopW S MP b bK qStart st →
        (∀ out_R1 c_R1_end c_ex st_ex,
          HndlR1Exit S ℓ Pt b bK qStart P S_R2 maxTime_R1 U.exitPC post_R1
            st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
          hndlObsLoopW S MP b bK qStart st_ex →
          DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
            (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
              (decodeExecBool <$> simulateQ (restrictAnsAt (spec := W₂) ansB)
                (ramExec (spec := W₂) P.w P.prog maxTime_L c_ex)))
            (K_exit (some (out_R1, c_R1_end), st_ex.obs))) →
        DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
          (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
            (decodeExecBool <$> simulateQ (restrictAnsAt (spec := W₂) ansB)
              (ramExec (spec := W₂) P.w P.prog maxTime_L c_L)))
          (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            ((simulateQ (fb3aObsLiftImpl P MP)
              (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1))).run st.obs) >>= K_exit)
      onDet := fun {st _ _ _ _} hExecR dNQ hTR hTL hFr hRec hObs hEx => by
        rw [dNQ.ramExec_eq, hExecR]
        exact hRec hObs fun _ _ _ _ hE =>
          hEx _ _ _ _ (hE.lift hTR st.le_refl rfl (by rw [st.timeDelta_self]; omega)
            hFr.2.1 hFr.2.2.1 hFr.2.2.2)
      onRand := fun {st c_R1 _} _ s nextR1 _ _ _ _ _ _ hExecR hSimL hBr hObs hEx => by
        rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query, hExecR]
        have hSimUnif : fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
            (.inl (c_R1.data.regs s)) =
            liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
              (.inl (c_R1.data.regs s))) := by
          simpa [ansK, restrictAnsAt, simMPrimAdv] using (fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr
            (W := keyIndSpec S) ansK (OracleSpec.query (spec := unifSpec + W₂)
              (.inl (c_R1.data.regs s)))).symm
        have hRHS_unif :
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inl (c_R1.data.regs s))) >>=
                  fun v => ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (nextR1 v)))).run st.obs) >>=
                K_exit =
            liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                (.inl (c_R1.data.regs s))) >>= fun v =>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (nextR1 v)))).run st.obs) >>=
                  K_exit := by
          rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
          change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((fun v => (v, st.obs)) <$> (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (.inl (c_R1.data.regs s))) : OracleComp (unifSpec + keyIndSpec S) _)) >>= _ = _
          simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]; rfl
        rw [hSimUnif, hRHS_unif]
        refine DEqS.bind (DEqS.refl _) fun v => ?_
        obtain ⟨hTR, hTL, hFr, hRec⟩ := hBr v
        exact hRec hObs fun _ _ _ _ hE =>
          hEx _ _ _ _ (hE.lift hTR st.le_refl rfl (by rw [st.timeDelta_self]; omega)
            hFr.2.1 hFr.2.2.1 hFr.2.2.2)
      onHalt := fun hExecR dNQ hE hObs hEx => by
        rw [dNQ.ramExec_eq, hExecR]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hEx _ _ _ _ hE hObs
      onGameQNone := fun {st c_R1 _ c_ab} gq _ ptr len outR outLen
          hpR hpreR hFitsInR hDecR hGqLen hSt dAb hpcAb hSysAb hTcAb htAb _ _ => by
        rw [dAb.ramExec_eq, fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1
          hpR hpreR hFitsInR hDecR]
        obtain ⟨_, hAb⟩ := (abortSeg_safe_and_exec P G (maxTime := maxTime_L) (W_rem := 0) ansB
          c_ab hpcAb hSysAb.1 hSysAb.2.1 hTcAb (by omega)).2
        rw [hAb, simulateQ_pure, map_pure, simulateQ_pure]
        change DEqS _ (pure false) (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) >>= _))).run
            st.obs) >>= K_exit)
        rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
        have hQ1 : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) :
              OracleComp (unifSpec + W₁) _) =
            (liftM (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr gq)) :
              OracleComp (unifSpec + BhGA S ℓ) _) := by rw [simulateQ_spec_query]; rfl
        rw [hQ1, simulateQ_spec_query]
        change DEqS _ (pure false) (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          ((fb3aObsHandleImpl P S MP gq).run st.obs) >>= _)
        dsimp only [fb3aObsHandleImpl, FB3AR1RunSt.obs]
        simp only [hGqLen, ↓reduceIte, StateT.run_mk, hSt, simulateQ_pure, pure_bind]
        exact hndlObsLift_none_deq P MP ansK _ hAbsExit
      onGameQSome := fun {st c_R1 _ c_h0 c_R0} gq _ ptr len outR outLen fuel' c0' c1' tH cH wH
          hpR hpreR hFitsInR hDecR hGqLen hFuelEq hKindPos hC0Eq hC1Eq hSt htHDecl _ _ _
          hLoad dToH0 hpcH0 hc0t hTime1 _ hTcH0 hFR0 hRelH0 hHH hCan hCnt hWds retCont hObs hEx => by
        have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
        let contR1 : (BhGA S ℓ).Range gq → OracleComp (unifSpec + W₁) (Option (List Bool × RAMCfg P.R₁.r)) :=
          fun a =>
            let bits := BitCodec.encode (⟨.inr gq, a⟩ : Σ q' : W₁.Domain, W₁.Range q')
            let ws := packBits P.w bits; let nw := wordsFor P.w (c_R1.data.regs len)
            if Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧
               c_R1.time + 1 + nw + ws.length ≤ maxTime_R1 then
              ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (hQueryNext P.w c_R1 ptr len outR outLen bits)
            else pure none
        rw [dToH0.ramExec_eq, hRaw]
        let K_state : (BhGA S ℓ).Range gq × FB3AObsState P →
            OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool := fun p =>
          simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            ((simulateQ (fb3aObsLiftImpl P MP)
              (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (contR1 p.1))).run p.2) >>= K_exit
        have hRHS_gq :
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) >>= contR1))).run
                st.obs) >>= K_exit =
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((fb3aObsHandleImpl P S MP gq).run st.obs) >>= K_state := by
          rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
          have hQ1 : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
              (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) :
                OracleComp (unifSpec + W₁) _) =
              (liftM (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr gq)) :
                OracleComp (unifSpec + BhGA S ℓ) _) := by rw [simulateQ_spec_query]; rfl
          rw [hQ1, simulateQ_spec_query]; rfl
        change DEqS _ _ (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) >>= contR1))).run
            st.obs) >>= K_exit)
        rw [hRHS_gq]
        dsimp only [fb3aObsHandleImpl, FB3AR1RunSt.obs]
        simp only [hGqLen, ↓reduceIte, StateT.run_mk, hSt, simulateQ_bind, bind_assoc]
        let F_hdl : List Bool → RAMSnapshot P.R₂.r → SixCaps →
            OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
          fun out_R snap' caps' =>
            if out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length then
              K_state (bhDfltWF S ℓ gq, none)
            else K_state ((bhGame S ℓ).decR gq out_R, some (snap', caps', fuel', c0', c1'))
        have hPhaseDeq := fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 1) (by decide) rfl
          env.hLen40_R2 env.hnKiFit P.prog_segments.2.2.2.2.2.1 (maxTime_L := maxTime_L)
          (F_cont := F_hdl) hHH hCan hCnt hWds hFR0 hRelH0 hpcH0 hTcH0 hTime1
          fun out_R c_R_end c_ex caps_ex hMemS hpcEx hPost hFitsEnd hRelEx hOutEq hOutB
              hCapExLe htEx hTcEx hMemOutEx hPresEx => by
            have hMemCap : some ((out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot P.R₂.r)),
                caps_ex) ∈
                support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                  (fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S)
                    P.w RAMMacros.none P.R₂.handleP
                    (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq)
                    st.snap2 (BitCodec.encode gq)) st.caps)) := by
              rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ st.caps,
                fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH,
                runRestrictedSixCaps_map, simulateQ_map, support_map, Set.mem_image]
              exact ⟨some (some (out_R, c_R_end), caps_ex), hMemS, rfl⟩
            have hObs' := hObs; dsimp only [hndlObsLoopW] at hObs'; rw [hFuelEq] at hObs'
            obtain ⟨hNeObs, ⟨ans, hEnc, hDec⟩, hOutLenLe, _, hObsLoop'⟩ :=
              hObs' gq hGqLen hKindPos _
                (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
            rw [← hC0Eq, ← hC1Eq] at hObsLoop'
            obtain ⟨_, _, _, hLoop'⟩ := hPost hNeObs; rw [← hC0Eq, ← hC1Eq] at hLoop'
            obtain ⟨c_n, hF1, hF2R, htR, dRetBin, htN, hMLoN, hMS0N, hPrN, hRec⟩ :=
              retCont ans out_R c_R_end c_ex caps_ex hNeObs hEnc hOutLenLe hLoop' hFitsEnd hpcEx
                hRelEx hOutEq hOutB hCapExLe (by rw [hc0t] at htEx; exact htEx)
                hTcEx hMemOutEx hPresEx
            have hNotBad : ¬ (out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length) := by
              have := env.hLenFit; have := env.hTightAns gq
              rintro (h0 | hGt); exact hNeObs h0; omega
            have hContEq : contR1 ans = ramExec (spec := W₁) P.w U.p_R1 maxTime_R1
                (hQueryNext P.w c_R1 ptr len outR outLen
                  (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))) := by
              dsimp only [contR1]
              have hC : Fits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ∧
                  Fits P.w (c_R1.data.regs outR +
                    (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) ∧
                  c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) +
                    (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤
                      maxTime_R1 := ⟨hF1, hF2R, htR.2⟩
              simp only [hC, and_self, ↓reduceIte]
            rw [dRetBin.ramExec_eq]; dsimp only [F_hdl]; simp only [hNotBad, ↓reduceIte, hDec]
            dsimp only [K_state]; rw [hContEq]
            exact hRec hObsLoop' fun _ _ _ _ hE =>
              hEx _ _ _ _ (hE.lift (by omega) (hndl_stepBh_le hFuelEq hCapExLe) rfl
                htN hMLoN hMS0N hPrN)
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ st.caps,
          fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, runRestrictedSixCaps_map]
        conv_rhs => rw [simulateQ_map, bind_map_left]
        exact hPhaseDeq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
          rcases o with _ | ⟨_ | ⟨out_R, c_R_end⟩, caps_ex⟩
          · exact hndlObsLift_none_deq P MP ansK _ hAbsExit
          · exfalso
            exact fb3aNone_not_mem_support_ramExec_of_halts hHH
              (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ st.caps
                (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ ho))
          · dsimp only [Option.map, F_hdl]; split_ifs <;> exact DEqS.refl _) }
  exact hndlR1Phase_rec env ansK (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK) U hooks
    hHalts hCanon hFitsR hFitsSnap hLoop hRel hpcL hTcL hTime hObsLoop hExit

end R1PhaseSim

/-! ## §4. Bank-0 `HndlFB3AStage1Spec`, `HndlProgEnv`, Adversary Loop, & Whole-Program Theorems -/

section AdvLoopAndProg

/-- Direct `RAMPhaseHaltsStepAt` Stage-1 transducer specification bundle matching
`HndlHop1Wrap.hndlHop1_flatStage1_bundle` (`BhGA`-only queries, `out.length ≤ nAns0` on
all `supportAnsAt`). -/
structure HndlFB3AStage1Spec {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (b : QueryBudget) (qStart : ℕ)
    (w n0 nAns0 nIO qTot S_R1 : ℕ)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (R₁ : OracleRAMTransducer) where
  K : ℕ
  kindOf : G_in.Domain → Fin K
  counts : Fin K → ℕ
  stepMax : Fin K → ℕ
  qInit : ℕ
  qKind : Fin K → ℕ
  qFin : ℕ
  S_mem_card : ℕ
  Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R₁.r → Prop
  hEncQ : ∀ gq : G_in.Domain, ws₁.game.encQ gq = BitCodec.encode gq
  hInEnc : ws₁.cIn.encode () = []
  hAOutEnc : ∀ b : Bool, ws₁.cAOut.encode b = BitCodec.encode b
  hOutDec : ∀ bs, ws₁.cOut.decodeOut bs = decodeOrDefault false bs
  hStepLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n0 →
    stepFuel w R₁.tStep R₁.tStepK ws₁.game gq ≤ stepMax (kindOf gq)
  hInitHalts : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w R₁.initP R₁.tInit qInit S_mem_card
    (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
    (fun s => ∀ a ∈ s, a < S_R1) (fun _ snap₀ => Inv_loop qTot counts snap₀)
    (RAMSnapshot.empty R₁.r) (BitCodec.encode ())
  hInitCanon : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
    (hndlStage1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit
    (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
    (RAMSnapshot.empty R₁.r) (BitCodec.encode ())
  hHandle : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (gq : G_in.Domain),
    Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n0 →
    let tH := stepFuel w R₁.tStep R₁.tStepK ws₁.game gq
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w R₁.handleP tH (qKind (kindOf gq)) S_mem_card
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      (fun s => ∀ a ∈ s, a < S_R1)
      (fun out snap' =>
        out.length ≤ nAns0 ∧
        BitCodec.encode gq ++ out =
          BitCodec.encode (⟨gq, ws₁.game.decR gq out⟩ : Σ q', G_in.Range q') ∧
        Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) snap')
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w (hndlStage1OnlyBhQBufOK S ℓ nIO)
      R₁.handleP tH (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      snap (BitCodec.encode gq)
  hFin : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
    Inv_loop qRem rem snap →
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w R₁.finishP R₁.tFin qFin S_mem_card
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      (fun s => ∀ a ∈ s, a < S_R1)
      (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
      snap (BitCodec.encode bOut) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w (hndlStage1OnlyBhQBufOK S ℓ nIO)
      R₁.finishP R₁.tFin
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      snap (BitCodec.encode bOut)

/-- Bundled static side conditions for HNDL Bank-0 adversary loop & whole-program simulation
(`hndlProg_safe`, `hndlProg_obs_deq`). -/
structure HndlProgEnv {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (b bK : QueryBudget) (qStart : ℕ)
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ)
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁) :
    Prop where
  hSR1Le : S_R1 ≤ bankSz P.w
  hSR2Le : S_R2 ≤ bankSz P.w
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
  hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1
  hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords
  hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords
  hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
    P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
    P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
    P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w

section AdvLoopCommon

variable {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {b bK : QueryBudget} {qStart : ℕ}
  {P : FB3AParams} {G : FB3AGeom P.w P.slotWords}
  {ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool}
  {S_R1 S_R2 : ℕ}
  {S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁}

private abbrev hndlAdvRelSt (st : FB3AR1RunSt P)
    (snap1 : RAMSnapshot P.R₁.r) (qFuel1 : ℕ) (c_A : RAMCfg P.r_A) (c_L : RAMCfg P.regs) : Prop :=
  FB3AAdvRel P st.cMp snap1 st.snap2 st.caps st.fuelBh st.c0 st.c1 qFuel1 c_A c_L

private theorem HndlProgEnv.r1Env (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1) :
    HndlR1Env S ℓ Pt b bK qStart P G S_R2 :=
  ⟨E.hSR2Le, E.hLen40_R2.2.1, E.hnKiFit, E.hLenFit, E.hTightAns, E.hSlot1⟩

private abbrev HndlProgEnv.uInit (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1) :
    FB3AR1CallUnit P :=
  ⟨P.R₁.initP, 0, P.r1InitPC, P.advBasePC, by decide, rfl, E.hLen40_R1.1,
   P.prog_segments.2.2.2.2.2.2.2.1⟩

private abbrev HndlProgEnv.uHandle (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1) :
    FB3AR1CallUnit P :=
  ⟨P.R₁.handleP, 1, P.r1HandlePC, P.advQRetPC, by decide, rfl, E.hLen40_R1.2.1,
   P.prog_segments.2.2.2.2.2.2.2.2.1⟩

private abbrev HndlProgEnv.uFin (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1) :
    FB3AR1CallUnit P :=
  ⟨P.R₁.finishP, 2, P.r1FinPC, P.r1HaltPC, by decide, rfl, E.hLen40_R1.2.2,
   P.prog_segments.2.2.2.2.2.2.2.2.2.1⟩

private theorem hndlIsQueryBoundP_unif_step {ι : Type} {T : OracleSpec ι} {α : Type}
    {u n : ℕ} {f : Fin (u + 1) → OracleComp (unifSpec + T) α} {p : T.Domain → Bool}
    (h : IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + T) (.inl u)) :
        OracleComp (unifSpec + T) _) >>= f)
      (fun t => liftPred p t = true) n) (v : Fin (u + 1)) :
    IsQueryBoundP (f v) (fun t => liftPred p t = true) n := by
  have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 v
  have hF0 : liftPred p (Sum.inl u : (unifSpec + T).Domain) = false := rfl
  rw [hF0] at hqb; simpa using hqb

private theorem hndlIsQueryBoundP_query_pos {ι : Type} {G_in : OracleSpec ι} {α : Type}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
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

private theorem hndlAdv_query_qb_next {r_A w T_A : ℕ} {p_A : RAMProgram r_A}
    {ans0 : G_in.Domain → ℕ} {c_A : RAMCfg r_A} {gq : G_in.Domain} {rem0 : List Bool}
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
      (hQueryNext w c_A ptr len outR outLen
        (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).time ≤ T_A)
    {p : G_in.Domain → Bool} {n : ℕ}
    (hBnd : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0)
      (ramExec (spec := G_in) w p_A T_A c_A)) (fun t => liftPred p t = true) n) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0)
      (ramExec (spec := G_in) w p_A T_A (hQueryNext w c_A ptr len outR outLen
        (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')))))
      (fun t => liftPred p t = true) (if p gq then n - 1 else n) := by
  have hShort : ShortAnsAt G_in ans0 gq ans := by
    change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤
      (BitCodec.encode gq).length + ans0 gq
    rw [hEnc]; simp; omega
  have hRawA := fb3aRamExec_query_raw (spec := G_in) w T_A c_A hpA hpreA hFitsInA hDecA
  rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hBnd
  simp only [restrictAnsAt, bind_map_left] at hBnd
  have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hBnd).2 ⟨ans, hShort⟩
  dsimp only [hQueryNext] at hCondA ⊢
  by_cases hp : p gq = true
  · have hT : liftPred p (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ans0).Domain) = true := by
      simp [liftPred, hp]
    rw [hT] at hqb; simpa only [hp, ↓reduceIte, hCondA, and_self] using hqb
  · have hF : liftPred p (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ans0).Domain) = false := by
      simp [liftPred, hp]
    rw [hF] at hqb; simpa only [hp, Bool.false_eq_true, ↓reduceIte, hCondA, and_self] using hqb

private theorem hndlAdv_kindNext {K r_A w T_A : ℕ} {p_A : RAMProgram r_A}
    {ans0 : G_in.Domain → ℕ} {kindOf : G_in.Domain → Fin K} {rem : Fin K → ℕ}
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
      Fits w (c_A.data.regs outR +
        (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧
      (hQueryNext w c_A ptr len outR outLen
        (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).time ≤ T_A)
    (hKindBnd : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0)
      (ramExec (spec := G_in) w p_A T_A c_A))
      (fun t => liftPred (fun q' => decide (kindOf q' = k)) t = true) (rem k)) :
    ∀ k' : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0)
      (ramExec (spec := G_in) w p_A T_A
        (hQueryNext w c_A ptr len outR outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')))))
      (fun t => liftPred (fun q' => decide (kindOf q' = k')) t = true)
      (Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k') := fun k' => by
  have hqb := hndlAdv_query_qb_next hpA hpreA hFitsInA hDecA hEnc hOutLe hCondA (hKindBnd k')
  by_cases hEqK : k' = kindOf gq
  · subst hEqK; simpa using hqb
  · rw [Function.update_of_ne hEqK]; simpa [Ne.symm hEqK] using hqb

private abbrev hndlStage1Tail (P : FB3AParams)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (advComp : OracleComp (unifSpec + G_in) Bool) (qFuel : ℕ) (snap1 : RAMSnapshot P.R₁.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool :=
  runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) P.w RAMMacros.none P.R₁.handleP
    (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut advComp qFuel snap1 >>=
    fun p => evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w RAMMacros.none P.R₁.finishP
      P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q => pure (ws₁.cOut.decodeOut q.1)

private abbrev hndlObsEval [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (bK : QueryBudget)
    (comp : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) (st : FB3AObsState P) :
    OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)) Bool :=
  simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
    (((simulateQ (fb3aObsLiftImpl P MP)
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) comp)).run st) >>= fb3aObsFinComp P S MP)

private theorem hndlObsEval_bind [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {α : Type} (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (bK : QueryBudget)
    (mx : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) α)
    (k : α → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) (st : FB3AObsState P) :
    hndlObsEval P MP bK (mx >>= k) st =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        ((simulateQ (fb3aObsLiftImpl P MP)
          (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) mx)).run st) >>=
        fun p => hndlObsEval P MP bK (k p.1) p.2 := by
  simp only [hndlObsEval, simulateQ_bind, StateT.run_bind, bind_assoc]

private theorem hndlObsEval_none [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (bK : QueryBudget)
    (comp : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
      (pure false) (hndlObsEval P MP bK comp none) := by
  dsimp only [hndlObsEval]; rw [simulateQ_bind]
  exact hndlObsLift_none_deq P MP (hndlKeyIndAnsBudget S bK) _
    fun _ => by simp [fb3aObsFinComp]; exact DEqS.refl _

private theorem hndlObsEval_unif [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (bK : QueryBudget) (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
    (st : FB3AObsState P) :
    hndlObsEval P MP bK
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u)) :
          OracleComp _ _) >>= k) st =
      (liftM (OracleSpec.query
          (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
          (.inl u)) : OracleComp _ (unifSpec.Range u)) >>=
        fun v => hndlObsEval P MP bK (k v) st := by
  rw [hndlObsEval_bind]
  change simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
      ((fun v => (v, st)) <$>
        (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) :
          OracleComp (unifSpec + keyIndSpec S) _)) >>= _ = _
  simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]; rfl

private theorem hndlStepGlueA_mul_succ (n0 nAns0 w q : ℕ) :
    fb3aStepGlueA n0 nAns0 w * (q + 1) =
      fb3aStepGlueA n0 nAns0 w * q + (42 * n0 + 21 * (n0 + nAns0) + 2 * w + 50) := by
  unfold fb3aStepGlueA; ring

private theorem hndlAdvLoop_halt_prep (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1)
    {maxTime_L qFuel1 : ℕ} {st : FB3AR1RunSt P} {rem : Fin S1.K → ℕ}
    {snap1 : RAMSnapshot P.R₁.r} {c_A_end : RAMCfg P.r_A} {c_L c_h : RAMCfg P.regs}
    {out_A : List Bool} {y : Bool}
    (hInv1 : S1.Inv_loop qFuel1 rem snap1) (hDecY : ∀ dOut : Bool, decodeOrDefault dOut out_A = y)
    (hpcH : c_h.pc = P.advHaltPC) (hRelH : hndlAdvRelSt st snap1 qFuel1 c_A_end c_h)
    (hOutEq : unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = out_A)
    (hAPtrLt : c_h.data.regs regAPtr < bankSz P.w)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w) (htcH : c_h.touched = c_L.touched)
    (hTimeH : c_h.time + 10 ≤ maxTime_L) :
    let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
    let ansW1 : W₁.Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart)
    ∃ (c1_fin0 : RAMCfg P.R₁.r) (c_f0 : RAMCfg P.regs),
      ramLoad P.w snap1 (BitCodec.encode y) = some c1_fin0 ∧
      DetNonQuery P.w P.prog maxTime_L c_h c_f0 ∧
      c_f0.pc = P.r1FinPC + callOff2 P.R₁.finishP c1_fin0.pc ∧ c1_fin0.time = 0 ∧
      c_f0.time ≤ c_h.time + 10 ∧
      ramRunHaltsAt W₁ P.w P.R₁.finishP P.R₁.tFin S1.qFin S1.S_mem_card ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y' tail, BitCodec.decode (α := Bool) out = some (y', tail))
        P.R₁.tFin c1_fin0 ∧
      ramCanonQueriesWhere W₁ P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
        P.R₁.finishP P.R₁.tFin ansW1 P.R₁.tFin c1_fin0 ∧
      st.rel c1_fin0 c_f0 ∧ (∀ a ∈ c_f0.touched, a < 4 * bankSz P.w) := by
  have hBkGe := G.bank_ge_32
  obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1pc, hc1t, _, hc1r, hMem1F0, hMemOutF0, _,
    hFrF0, _, hTcF0, htF0⟩ :=
    advHaltSeg_det P G (maxTime := maxTime_L) snap1 c_h hpcH hRelH.1 (advMem1 hRelH) hTimeH
  rw [hOutEq, hDecY false] at hLoadF0
  obtain ⟨⟨c1_fin0', hLoadF0', hFinH0⟩, hFinCan⟩ := S1.hFin qFuel1 rem snap1 y hInv1
  have hEqF0 : c1_fin0' = c1_fin0 := Option.some.inj (hLoadF0'.symm.trans hLoadF0); subst hEqF0
  have hKeep : ∀ rg : Fin P.regs,
      rg.val ∉ ([3, 16, 45] : List ℕ) → c_f0.data.regs rg = c_h.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact hFrF0 rg (by h_ne) (by h_ne) (by h_ne)
  have hSysF0 : FB3ASysInv P c_f0.data := h_sysInv_of_keep hRelH.1 fun rg hrg =>
    hKeep rg (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg ⊢; omega)
  exact ⟨c1_fin0', c_f0, hLoadF0', dAdvH, by rw [hpcF0, hc1pc, callOff2_zero, Nat.add_zero],
    hc1t, htF0,
    fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
      (fun _ hs a ha => lt_of_lt_of_le (hs a ha) E.hSR1Le) hFinH0,
    hFinCan c1_fin0' hLoadF0',
    advRel_toR1_of_keep hRelH hSysF0 (dAdvH.preserves_ramDataFits hRelH.2.1)
      (fun rg hGe => hKeep rg (by hndl_reg_val))
      (fun u hu => by rw [hMemOutF0 _ (Or.inr (by omega))]; exact advMem2 hRelH u hu)
      hc1r hMem1F0,
    fun a ha => by
      have ha1 := hTcF0 ha
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with (rfl | haH) | (rfl | rfl) <;>
        [omega; exact hTcL a (htcH ▸ haH); omega; omega]⟩

private theorem hndlAdvLoop_query_entry_prep (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1)
    {T_A maxTime_L qFuel' : ℕ} {st : FB3AR1RunSt P} {rem : Fin S1.K → ℕ}
    {snap1 : RAMSnapshot P.R₁.r} {c_A : RAMCfg P.r_A} {c_L c_q : RAMCfg P.regs}
    {gq : G_in.Domain} {rem0 : List Bool} {ptr len outR outLen : Fin P.r_A} {k : ℕ}
    (hpA : P.p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hpreA : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A)
    (hFitsInA : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)))
    (hDecA : BitCodec.decode (α := G_in.Domain)
      (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem0))
    (hKindBnd : ∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in)
        (fun _ => P.nAns0)) (ramExec (spec := G_in) P.w P.p_A T_A c_A))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k))
    (hInv1 : S1.Inv_loop (qFuel' + 1) rem snap1) (hGqLen : (BitCodec.encode gq).length ≤ P.n0)
    (hpcQ : c_q.pc = P.advQPC) (hRelQ : hndlAdvRelSt st snap1 (qFuel' + 1) c_A c_q)
    (hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      BitCodec.encode gq)
    (hLenQ : c_q.data.regs regALen = (BitCodec.encode gq).length)
    (hSrcBank : c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen) ≤ bankSz P.w)
    (hAOutQ : c_q.data.regs regAOut = c_A.data.regs outR) (hRetQ : c_q.data.regs regRetIdx = k)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w) (htcQ : c_q.touched = c_L.touched)
    (hTimeQ : c_q.time + 42 * P.n0 + 27 ≤ maxTime_L) :
    let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
    let ansW1 : W₁.Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart)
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
      unpackWords P.w c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords) (BitCodec.encode gq).length =
        BitCodec.encode gq ∧
      (∀ addr < bankSz P.w, c_h0.data.mem addr = c_q.data.mem addr) ∧
      (∀ rg : Fin P.regs,
        rg ∉ ([sFuel1 fb3aJ0, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen,
          regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_h0.data.regs rg = c_q.data.regs rg) ∧
      0 < rem (S1.kindOf gq) ∧
      (∑ k : Fin S1.K, rem' k * S1.stepMax k) + S1.stepMax (S1.kindOf gq) =
        ∑ k : Fin S1.K, rem k * S1.stepMax k ∧
      tH_R1 ≤ S1.stepMax (S1.kindOf gq) ∧
      ramRunHaltsAt W₁ P.w P.R₁.handleP tH_R1 (S1.qKind (S1.kindOf gq)) S1.S_mem_card ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out σ => out.length ≤ P.nAns0 ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws₁.game.decR gq out⟩ : Σ q', G_in.Range q') ∧
          S1.Inv_loop qFuel' rem' σ)
        tH_R1 c1_load ∧
      ramCanonQueriesWhere W₁ P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
        P.R₁.handleP tH_R1 ansW1 tH_R1 c1_load ∧
      st.rel c1_load c_h0 ∧ (∀ a ∈ c_h0.touched, a < 4 * bankSz P.w) := by
  have hSlotGq : wordsFor P.w (c_q.data.regs regALen) + 1 ≤ P.slotWords := by
    rw [hLenQ]; exact le_trans (Nat.add_le_add_right (wordsFor_mono P.w hGqLen) 1) E.hSlot0
  have hAdvQ := advQSeg_det P G (maxTime := maxTime_L) snap1 c_q hpcQ hRelQ.1 hRelQ.2.1
    hSrcBank hSlotGq (advMem1 hRelQ) (by rw [hLenQ]; omega)
  rw [advFuel1 hRelQ] at hAdvQ; simp only [Nat.succ_ne_zero, ↓reduceIte] at hAdvQ
  obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1pc, hc1t, _, hc1r, hSysH0, hFitsH0,
    hFuelH0, hSOH0, hSRH0, hSQLH0, hSlot0H0, hMem1H0, hMemLoH0, hMem2H0, hFrH0, _,
    hTcH0, htH0⟩ := hAdvQ
  rw [hUnpQ] at hLoad1 hSlot0H0; rw [hLenQ] at hSQLH0 htH0 hSlot0H0
  rw [hAOutQ] at hSOH0; rw [hRetQ] at hSRH0
  have hKindPos : 0 < rem (S1.kindOf gq) := by
    have hk0 := hKindBnd (S1.kindOf gq)
    rw [fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA,
      simulateQ_bind, simulateQ_spec_query] at hk0
    simp only [restrictAnsAt, bind_map_left] at hk0
    exact hndlIsQueryBoundP_query_pos (by simp) hk0
  obtain ⟨⟨c1_load', hLoad1', hHdlH0⟩, hHdlCan⟩ := S1.hHandle qFuel' rem snap1 gq hInv1 hKindPos hGqLen
  have hEq1 : c1_load' = c1_load := Option.some.inj (hLoad1'.symm.trans hLoad1); subst hEq1
  exact ⟨c1_load', c_h0, hLoad1', dAdvQ, by rw [hpcH0, hc1pc, callOff2_zero, Nat.add_zero],
    hc1t, htH0, by simpa using hFuelH0, hSOH0, hSRH0, hSQLH0, hSlot0H0, hMemLoH0, hFrH0,
    hKindPos, fb3aSumUpdate_add rem S1.stepMax (S1.kindOf gq) hKindPos, S1.hStepLe gq hGqLen,
    fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
      (fun _ hs a ha => lt_of_lt_of_le (hs a ha) E.hSR1Le) hHdlH0,
    hHdlCan c1_load' hLoad1',
    advRel_toR1_of_keep hRelQ hSysH0 hFitsH0 (fun rg hGe => hFrH0 rg (by h_nmem))
      (fun u hu => (hMem2H0 u hu).trans (advMem2 hRelQ u hu)) hc1r hMem1H0,
    fun a ha => (hTcH0 a ha).elim (fun h => hTcL a (htcQ ▸ h)) id⟩

private theorem hndlAdvLoop_qret_prep (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1)
    {maxTime_R1 maxTime_L qFuel' k : ℕ} {st st_ex : FB3AR1RunSt P}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {snap1 : RAMSnapshot P.R₁.r} {c_A : RAMCfg P.r_A} {c1_load c_R1_end : RAMCfg P.R₁.r}
    {c_q c_h0 c_ex : RAMCfg P.regs}
    {gq : G_in.Domain} {ans : G_in.Range gq} {out_R1 : List Bool} {ptr len outR outLen : Fin P.r_A}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q') =
      BitCodec.encode gq ++ out_R1)
    (hGqLen : (BitCodec.encode gq).length ≤ P.n0) (hOutLe : out_R1.length ≤ P.nAns0)
    (hRelQ : hndlAdvRelSt st snap1 (qFuel' + 1) c_A c_q)
    (hFuelH0 : c_h0.data.regs (sFuel1 fb3aJ0) = qFuel')
    (hSOH0 : c_h0.data.regs regAdvSaveOut = c_A.data.regs outR)
    (hSRH0 : c_h0.data.regs regAdvSaveRet = k)
    (hSQLH0 : c_h0.data.regs regAdvSaveQLen = (BitCodec.encode gq).length)
    (hSlot0H0 : unpackWords P.w c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords)
      (BitCodec.encode gq).length = BitCodec.encode gq)
    (hMemLoH0 : ∀ addr < bankSz P.w, c_h0.data.mem addr = c_q.data.mem addr)
    (hFrH0 : ∀ rg : Fin P.regs,
      rg ∉ ([sFuel1 fb3aJ0, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen,
        regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_h0.data.regs rg = c_q.data.regs rg)
    (hEx : HndlR1Exit S ℓ Pt b bK qStart P S_R2 maxTime_R1 P.advQRetPC post_R1
      st c1_load c_h0 out_R1 c_R1_end c_ex st_ex)
    (hDstBankA : c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + out_R1.length) ≤
      bankSz P.w)
    (hTimeEx : c_ex.time + (21 * ((BitCodec.encode gq).length + out_R1.length) + 18) +
      (2 * P.w + 2) ≤ maxTime_L)
    (hDispFn : ∀ (c_mp' : ℕ) (snap1' : RAMSnapshot P.R₁.r) (snap2' : RAMSnapshot P.R₂.r)
        (caps' : SixCaps) (fuel_bh' c0' c1' qFuel1' : ℕ) (c_disp : RAMCfg P.regs),
      c_disp.pc = P.advDispPC → FB3ASysInv P c_disp.data → RAMDataFits P.w c_disp.data →
      c_disp.data.regs regRetIdx = k →
      c_disp.data.regs regSrcB =
        (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')).length →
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
        writeWords c_A.data.mem (c_A.data.regs outR)
          (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))) addr) →
      c_disp.time + (2 * P.w + 2) ≤ maxTime_L →
      ∃ c_n : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime_L c_disp c_n ∧ c_n.pc = P.advBasePC + (c_A.pc + 1) ∧
        FB3AAdvRel P c_mp' snap1' snap2' caps' fuel_bh' c0' c1' qFuel1'
          (hQueryNext P.w c_A ptr len outR outLen
            (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))) c_n ∧
        c_n.touched = c_disp.touched ∧ c_n.time ≤ c_disp.time + (2 * P.w + 2)) :
    ∃ c_n : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime_L c_ex c_n ∧ c_n.pc = P.advBasePC + (c_A.pc + 1) ∧
      hndlAdvRelSt st_ex ⟨c_R1_end.data, c_R1_end.touched⟩ qFuel'
        (hQueryNext P.w c_A ptr len outR outLen
          (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))) c_n ∧
      (∀ a ∈ c_n.touched, a < 4 * bankSz P.w) ∧
      c_n.time ≤ c_ex.time + (21 * ((BitCodec.encode gq).length + out_R1.length) + 18) +
        (2 * P.w + 2) := by
  have hwLo := G.hw_lo; have hLen0Fit := E.hLen0Fit; have hSlot0 := E.hSlot0
  have hOLeq : c_ex.data.regs regALen = out_R1.length := by
    have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem
      (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)
    rw [hEx.hOutEq] at h; exact h.symm
  have hNotGt : ¬ min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen := by
    have := Nat.two_pow_pos P.w; rw [Nat.min_eq_left (by omega)]; omega
  have hSOEx : c_ex.data.regs regAdvSaveOut = c_A.data.regs outR :=
    (hEx.hPres _ (Or.inl rfl)).trans hSOH0
  have hSREx : c_ex.data.regs regAdvSaveRet = k :=
    (hEx.hPres _ (Or.inr (Or.inl rfl))).trans hSRH0
  have hSQLEx : c_ex.data.regs regAdvSaveQLen = (BitCodec.encode gq).length :=
    (hEx.hPres _ (Or.inr (Or.inr (Or.inl rfl)))).trans hSQLH0
  have hFuelEx : c_ex.data.regs (sFuel1 fb3aJ0) = qFuel' :=
    (hEx.hPres _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hFuelH0
  have hSlot0Ex' : unpackWords P.w c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords)
      (c_ex.data.regs regAdvSaveQLen) = BitCodec.encode gq := by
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
    fun rg hGe => hFrDisp rg (by h_nmem)
  have hWriteOut : ∀ addr, bankSz P.w ≤ addr →
      writeWords c_ex.data.mem (c_A.data.regs outR)
        (packBits P.w (BitCodec.encode gq ++ out_R1)) addr = c_ex.data.mem addr :=
    fun addr hge => writeWords_out _ _ _ _
      (Or.inr (by rw [packBits_length (by omega), List.length_append]; omega))
  obtain ⟨c_n, dBin, hpcN, hRelN, htcN, htN⟩ :=
    hDispFn st_ex.cMp ⟨c_R1_end.data, c_R1_end.touched⟩ st_ex.snap2 st_ex.caps st_ex.fuelBh
      st_ex.c0 st_ex.c1 qFuel' c_disp hpcDisp hSysDisp hFitsDisp hRetDisp
      (hSrcBDisp.trans (by rw [hEnc])) ((hKeepD _ (by hndl_reg_val)).trans hMpEx)
      ⟨(hKeepD _ (by hndl_reg_val)).trans hR2MpEx, (hKeepD _ (by hndl_reg_val)).trans hRoEx,
       (hKeepD _ (by hndl_reg_val)).trans hSdEx, (hKeepD _ (by hndl_reg_val)).trans hRcEx,
       (hKeepD _ (by hndl_reg_val)).trans hOnEx, (hKeepD _ (by hndl_reg_val)).trans hTotEx⟩
      ⟨(hKeepD _ (by hndl_reg_val)).trans hBhEx, (hKeepD _ (by hndl_reg_val)).trans hC0Ex,
       (hKeepD _ (by hndl_reg_val)).trans hC1Ex⟩
      ((hKeepD _ (by hndl_reg_val)).trans hFuelEx)
      (fun i => (hKeepD _ (by hndl_reg_val)).trans (hEmb2Ex i))
      (fun u hu => by rw [hMemDisp, hWriteOut _ (by omega)]; exact hMem2Ex u hu)
      (fun i => (hKeepD _ (by hndl_reg_val)).trans (hEmb1Ex i))
      (fun u hu => by rw [hMemDisp, hWriteOut _ (by omega)]; exact hMem1Ex u hu)
      (fun j => (hKeepD _ (by hndl_reg_val)).trans
        ((hEx.hPres _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))).trans
          ((hFrH0 _ (by h_nmem)).trans (advRegA hRelQ j))))
      (fun addr haddr => by
        rw [hMemDisp, hEnc]; unfold writeWords; split_ifs with hIn
        · rfl
        · exact (hEx.hMemLo addr haddr).trans ((hMemLoH0 addr haddr).trans (advMemA hRelQ addr haddr)))
      (by omega)
  exact ⟨c_n, dRet.trans dBin, hpcN, hRelN,
    fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hEx.hTc a) id, by omega⟩

private theorem hndlProg_boot_prep (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    {T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀)
    (hTimeB : 19 ≤ maxTime_L) :
    let ansB := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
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
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.initP tI tI S_R2 ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun _ snap' => HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂
          P.qTot_bh_cap P.cnt0_cap P.cnt1_cap (T_R2_tot - tI) (P.c_R2_cap - cI) (W_R2_tot - wI)
          snap') tI c_R2_0 ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun _ qbs => match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        P.R₂.initP tI ansB tI c_R2_0 ∧
      Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat.ramMPrimCountAt
        (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.initP tI ansB tI cI c_R2_0 ∧
      Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.ramMPrimWordsAt
        (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.initP tI ansB tI wI c_R2_0 := by
  intro ansB caps₀
  have hwLo := G.hw_lo; have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (_ | kq); exact le_rfl; exact hAnsKLe kq
  obtain ⟨c_boot, dBoot, hpcB, htB, _, htcB, hmemB, hSysB, hFitsB, hBankB, hFuelB, hCap1B, hCap2B,
    hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB, hBhTotB, hCnt0B, hCnt1B, hEmb2B, hEmb1B,
    hAdvRegB⟩ := bootSeg_det P G (maxTime := maxTime_L) c₀ hLoad₀ hTimeB
  rcases E.hCapsFit with ⟨hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10⟩
  have hMinEq : ∀ x, x < 2 ^ P.w → min x (2 ^ P.w - 1) = x := fun x hx => by omega
  rw [hMinEq _ hF0] at hFuelB; rw [hMinEq _ hF1] at hCap1B; rw [hMinEq _ hF2] at hCap2B
  rw [hMinEq _ hF3] at hCapRoB; rw [hMinEq _ hF4] at hCapSdB; rw [hMinEq _ hF5] at hCapRcB
  rw [hMinEq _ hF6] at hCapOnB; rw [hMinEq _ hF7] at hCapTotB; rw [hMinEq _ hF8] at hBhTotB
  rw [hMinEq _ hF9] at hCnt0B; rw [hMinEq _ hF10] at hCnt1B
  obtain ⟨tI, cI, wI, htIDecl, htILe, hcILe, hwILe, ⟨c_R2_0, hLoad20, hHI2⟩, hCan2, hCnt2, hWds2⟩ :=
    hKindChain
  obtain ⟨c_R2_0', hLoad20', hc20pc, hc20t, _, _, hc20r, hc20m⟩ :=
    fb3aRamLoad_unit_empty (r := P.R₂.r) (w := P.w) (by omega)
  have hEq20 : c_R2_0' = c_R2_0 := Option.some.inj (hLoad20'.symm.trans hLoad20); subst hEq20
  exact ⟨c_boot, tI, cI, wI, c_R2_0', dBoot, by rw [hpcB, hc20pc, relocR2Off_zero, Nat.add_zero],
    htB, fun a ha => by rw [htcB] at ha; simp at ha; subst ha; omega, fun a => congrFun hmemB a,
    hFuelB, hCap1B, hBhTotB, hCnt0B, hCnt1B, hEmb1B, hAdvRegB, htIDecl, htILe, hcILe, hwILe,
    hLoad20, hc20t, ramDataFits_ramLoad (ramDataFits_empty P.w P.R₂.r) hLoad20,
    ⟨hSysB, hFitsB, hBankB, hCap2B, hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB,
     fun i => (hEmb2B i).trans (hc20r i).symm, fun u _ => by rw [hmemB, hc20m]⟩,
    fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
      (fun _ (hs : ∀ a ∈ _, a < S_R2) a ha => lt_of_lt_of_le (hs a ha) E.hSR2Le) hHI2,
    fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCan2 c_R2_0' hLoad20),
    fb3aRamMPrimCountAt_mono_ans hAnsLe (hndlRamMPrimCountAt_to_modelAdvKLink (hCnt2 c_R2_0' hLoad20)),
    fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWds2 c_R2_0' hLoad20)⟩

private theorem hndlProg_r1Init_prep (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1)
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
    let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
    let ansW1 : W₁.Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart)
    let st₁ : FB3AR1RunSt P :=
      ⟨P.c_R1_cap, ⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap,
       T_R2_rem, c_R2_rem, W_R2_rem⟩
    ∃ c_R1_0 : RAMCfg P.R₁.r,
      ramLoad P.w (RAMSnapshot.empty P.R₁.r) (BitCodec.encode ()) = some c_R1_0 ∧
      c_r1_0.pc = P.r1InitPC + callOff2 P.R₁.initP c_R1_0.pc ∧ c_R1_0.time = 0 ∧
      RAMDataFits P.w c_R1_0.data ∧
      ramRunHaltsAt W₁ P.w P.R₁.initP P.R₁.tInit S1.qInit S1.S_mem_card ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w) (fun _ σ => S1.Inv_loop P.qFuel1 S1.counts σ)
        P.R₁.tInit c_R1_0 ∧
      st₁.rel c_R1_0 c_r1_0 := by
  have hwLo := G.hw_lo
  obtain ⟨c_R1_0, hLoad10, hc10pc, hc10t, _, _, hc10r, hc10m⟩ :=
    fb3aRamLoad_unit_empty (r := P.R₁.r) (w := P.w) (by omega)
  obtain ⟨c_R1_0', hLoad10', hR1InitH0⟩ := S1.hInitHalts
  have hEq10 : c_R1_0' = c_R1_0 := Option.some.inj (hLoad10'.symm.trans hLoad10); subst hEq10
  rcases hRel2_0 with ⟨hSys, hFits, _, hR2Mp, hRo, hSd, hRc, hOn, hTot, hEmb2, hMem2⟩
  exact ⟨c_R1_0', hLoad10', by rw [hpcR10, hc10pc, callOff2_zero, Nat.add_zero], hc10t,
    ramDataFits_ramLoad (ramDataFits_empty P.w P.R₁.r) hLoad10',
    fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
      (fun _ hs a ha => lt_of_lt_of_le (hs a ha) E.hSR1Le) hR1InitH0,
    ⟨hSys, hFits, (hPresR10 fbCapR1Mp (by simp [IsR2PreservedReg])).trans hCap1B,
     hR2Mp, hRo, hSd, hRc, hOn, hTot,
     (hPresR10 fbBhTot (by simp [IsR2PreservedReg])).trans hBhTotB,
     (hPresR10 fbKindCnt0 (by simp [IsR2PreservedReg])).trans hCnt0B,
     (hPresR10 fbKindCnt1 (by simp [IsR2PreservedReg])).trans hCnt1B,
     hEmb2, hMem2,
     fun i => (hPresR10 _ (by h_r2_pres)).trans ((hEmb1B i).trans (hc10r i).symm),
     fun u hu => by rw [hMemOutR10 _ (Or.inl (by omega)), hmemB, hc10m]⟩⟩

include G in
private theorem hndlProg_adv_prep {st_ex : FB3AR1RunSt P}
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
    hndlAdvRelSt st_ex ⟨c_R1_end.data, c_R1_end.touched⟩ P.qFuel1 c_A0 c_adv0 := by
  have hwLo := G.hw_lo
  obtain ⟨c_A0', hLoadA0', hcA0pc, hcA0t, _, _, hcA0r, hcA0m⟩ :=
    fb3aRamLoad_unit_empty (r := P.r_A) (w := P.w) (by omega)
  have hEqA0 : c_A0' = c_A0 := Option.some.inj (hLoadA0'.symm.trans hLoadA0); subst hEqA0
  exact ⟨by rw [hpcAdv0, hcA0pc, Nat.add_zero], hcA0t,
    ramDataFits_ramLoad (ramDataFits_empty P.w P.r_A) hLoadA0,
    advRel_of_r1 hRel1_1
      ((hPresAdv0 _ (by simp [IsR1PreservedReg])).trans
        ((hPresR10 _ (by simp [IsR2PreservedReg])).trans hFuelB))
      (fun j => (hPresAdv0 _ (by simp [IsR1PreservedReg])).trans
        ((hPresR10 _ (by simp [IsR2PreservedReg])).trans ((hAdvRegB j).trans (hcA0r j).symm)))
      (fun addr haddr => by
        rw [hMemLoAdv0 addr haddr, hMemOutR10 addr (Or.inl (by omega)), hmemB, hcA0m])⟩

private theorem hndlAdvLoop_safe
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1) {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A : ℕ} {st : FB3AR1RunSt P} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {qFuel1 : ℕ} {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A (fun _ => P.nAns0) fuel_A c_A →
      (∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      RAMDataFits P.w c_A.data → RAMDataFits P.w snap1.data → RAMDataFits P.w st.snap2.data →
      S1.Inv_loop qFuel1 rem snap1 → hndlLoopW S ℓ Pt b bK qStart S_R2 st →
      hndlAdvRelSt st snap1 qFuel1 c_A c_L → c_L.pc = P.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        st.timeRemR2 P + 22 * P.nIO + 240 ≤ maxTime_L →
      SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK) maxTime_L st.wR2 c_L
  | 0, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel_A + 1, st, rem, snap1, qFuel1, c_A, c_L, hHalts, hCanon, hKindBnd, hFitsA, hFitsS1,
      hFitsS2, hInv1, hLoop2, hRel, hpcL, hTcL, hTime => by
      let ansB := ansBudgetSum (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansK
      have hStep := fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK
        (fun _ => P.nAns0) E.hDecEncG E.hLenA (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel
        hpcL (by unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
      cases hStep with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          exact SafeFrom.of_detNonQuery dNQ
            (hndlAdvLoop_safe ansK hAnsKLe E hH' hC' (fun k => hExecA ▸ hKindBnd k)
              hF' hFitsS1 hFitsS2 hInv1 hLoop2 hRel' hpc' (h_tc_sub_bank0 hTcL hTc') (by omega))
      | randStep d s nextA nextL hpL hRegS hFitS hTimeL hNextLDef hExecA _ hBr =>
          refine SafeFrom.of_rand hpL hTimeL (by rw [hRegS]; exact hFitS) fun v => ?_
          let v' : Fin (c_A.data.regs s + 1) := ⟨v.val, by rw [← hRegS]; exact v.isLt⟩
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v'
          have hKindV : ∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in)
              (fun _ => P.nAns0)) (ramExec (spec := G_in) P.w P.p_A T_A (nextA v')))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := fun k => by
            have hk0 := hKindBnd k
            rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            simp only [restrictAnsAt] at hk0
            exact hndlIsQueryBoundP_unif_step hk0 v'
          rw [← hNextLDef v']
          exact hndlAdvLoop_safe ansK hAnsKLe E hH' hC' hKindV hF' hFitsS1 hFitsS2 hInv1 hLoop2
            hRel' hpc' (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h _ hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1t, htF0, hFinH, hFinCan, hRelF0, hTcF0⟩ :=
            hndlAdvLoop_halt_prep E (maxTime_L := maxTime_L) hInv1 hDecY hpcH hRelH hOutEq hAPtrLt
              hTcL htcH (by unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
          refine SafeFrom.of_detNonQuery (dToH.trans dAdvH) ?_
          rw [show st.wR2 = 0 + st.wR2 by omega]
          exact hndlR1Phase_safe E.r1Env ansK hAnsKLe E.uFin hFinH hFinCan
            (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hRelF0 hpcF0 hTcF0
            (by rw [hc1t]; omega)
            fun _ _ c_ex st_ex hEx => by
              have hRemEq := hndl_timeRemR2_eq (P := P) hEx.hLe hEx.hCMp
              have := hEx.hTimeR1.2; have := hEx.hTimeEx; have := hEx.hOutB
              exact hndlR2Fin_roundtrip_safe P G b bK qStart ansK hAnsKLe S_R2 E.hSR2Le
                E.hLen40_R2.2.2 E.hnKiFit (W_other := 0) c_ex hEx.hpc hEx.hRel.1 hEx.hRel.2.1
                hEx.hFitsS2
                ⟨hEx.hRel.2.2.2.1, hEx.hRel.2.2.2.2.1, hEx.hRel.2.2.2.2.2.1,
                 hEx.hRel.2.2.2.2.2.2.1, hEx.hRel.2.2.2.2.2.2.2.1, hEx.hRel.2.2.2.2.2.2.2.2.1⟩
                (r1Emb2 hEx.hRel) (r1Mem2 hEx.hRel) (by omega) hEx.hTc hEx.hLoop
                (by unfold FB3AR1RunSt.timeRemR2 at hRemEq hTime; rw [hc1t] at *; omega)
      | queryExit gq rem0 ptr len outR outLen k _ c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ
          hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          refine SafeFrom.of_detNonQuery dToQ ?_
          cases qFuel1 with
          | zero =>
              obtain ⟨c_ab, dAb, hpcAb, hDataAb, hTcAb, htAb⟩ :=
                advQSeg_abort_zero P (maxTime := maxTime_L) c_q hpcQ hRelQ.1 (advFuel1 hRelQ)
                  (by unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
              exact SafeFrom.of_detNonQuery dAb
                (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb
                  (hDataAb ▸ hRelQ.1.1) (hDataAb ▸ hRelQ.1.2.1)
                  (fun a ha => hTcL a (htcQ ▸ hTcAb ▸ ha))
                  (by unfold FB3AR1RunSt.timeRemR2 at hTime; omega)).1
          | succ qFuel' =>
              have hGlueA := hndlStepGlueA_mul_succ P.n0 P.nAns0 P.w qFuel'
              obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1t, htH0, hFuelH0, hSOH0, hSRH0,
                hSQLH0, hSlot0H0, hMemLoH0, hFrH0, _, hSumDec, hStepMaxLe, hHdlH, hHdlCan,
                hRelH0, hTcH0⟩ :=
                hndlAdvLoop_query_entry_prep E (maxTime_L := maxTime_L) hpA hpreA hFitsInA hDecA
                  hKindBnd hInv1 hGqLen hpcQ hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ hTcL htcQ
                  (by unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
              refine SafeFrom.of_detNonQuery dAdvQ ?_
              rw [show st.wR2 = 0 + st.wR2 by omega]
              exact hndlR1Phase_safe E.r1Env ansK hAnsKLe E.uHandle hHdlH hHdlCan
                (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hRelH0 hpcH0 hTcH0
                (by rw [hc1t]; omega)
                fun out_R1 c_R1_end c_ex st_ex hEx => by
                  have hRemEq := hndl_timeRemR2_eq (P := P) hEx.hLe hEx.hCMp
                  have := hEx.hTimeR1.2; have := hEx.hTimeEx
                  let ans := ws₁.game.decR gq out_R1
                  have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ out_R1 := hEx.hPost.2.1.symm
                  obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ :=
                    hRetAns ans out_R1 hEnc hEx.hPost.1
                  have := hEx.hPost.1
                  obtain ⟨c_n, dRetBin, hpcN, hRelN, hTcN, htN⟩ :=
                    hndlAdvLoop_qret_prep E (maxTime_L := maxTime_L) hEnc hGqLen hEx.hPost.1
                      hRelQ hFuelH0 hSOH0 hSRH0 hSQLH0 hSlot0H0 hMemLoH0 hFrH0 hEx hDstBankA
                      (by rw [hc1t] at *; omega) hDispFn
                  have hKindNext := hndlAdv_kindNext hpA hpreA hFitsInA hDecA hEnc hEx.hPost.1
                    ⟨hF1A, hF2A, htANext.2⟩ hKindBnd
                  refine SafeFrom.of_detNonQuery dRetBin ?_
                  rw [show 0 + st_ex.wR2 = st_ex.wR2 by omega]
                  exact hndlAdvLoop_safe ansK hAnsKLe E hHA' hCA' hKindNext hFA' hEx.hFitsR1
                    hEx.hFitsS2 hEx.hPost.2.2 hEx.hLoop hRelN hpcN hTcN
                    (by rw [hc1t] at *; dsimp [hQueryNext] at htANext ⊢; omega)

private theorem hndlAdvLoop_deq [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1)
    (dOut_A : Bool) {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A : ℕ} {st : FB3AR1RunSt P} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {qFuel1 : ℕ} {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A (fun _ => P.nAns0) fuel_A c_A →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun _ => true) t = true) qFuel1 →
      (∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      RAMDataFits P.w c_A.data → RAMDataFits P.w snap1.data → RAMDataFits P.w st.snap2.data →
      S1.Inv_loop qFuel1 rem snap1 → hndlLoopW S ℓ Pt b bK qStart S_R2 st →
      hndlObsLoopW S MP b bK qStart st →
      hndlAdvRelSt st snap1 qFuel1 c_A c_L → c_L.pc = P.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        st.timeRemR2 P + 22 * P.nIO + 240 ≤ maxTime_L →
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
        (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
          (decodeExecBool <$> simulateQ
            (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L)))
        (hndlObsEval P MP bK
          (hndlStage1Tail P ws₁ (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A)
            qFuel1 snap1) st.obs)
  | 0, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel_A + 1, st, rem, snap1, qFuel1, c_A, c_L, hHalts, hCanon, hTotBnd, hKindBnd, hFitsA,
      hFitsS1, hFitsS2, hInv1, hLoop2, hObs2, hRel, hpcL, hTcL, hTime => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ; let ansK := hndlKeyIndAnsBudget S bK
      let ansB := ansBudgetSum (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansK
      have hStep := fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK
        (fun _ => P.nAns0) E.hDecEncG E.hLenA (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel
        hpcL (by unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
      cases hStep with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          rw [dNQ.ramExec_eq, hExecA]
          exact hndlAdvLoop_deq hPt MP hP hSpqr E dOut_A hH' hC' (hExecA ▸ hTotBnd)
            (fun k => hExecA ▸ hKindBnd k) hF' hFitsS1 hFitsS2 hInv1 hLoop2 hObs2 hRel' hpc'
            (h_tc_sub_bank0 hTcL hTc') (by omega)
      | randStep d s nextA nextL _ _ _ _ _ hExecA hSimL hBr =>
          rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query, hExecA, map_bind]
          have hSimUnif : fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
              (.inl (c_A.data.regs s)) =
              liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                (.inl (c_A.data.regs s))) := by
            simpa [ansK, restrictAnsAt, simMPrimAdv] using (fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr
              (W := keyIndSpec S) ansK (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                (.inl (c_A.data.regs s)))).symm
          have hTailUnif : hndlStage1Tail P ws₁
              ((liftM (OracleSpec.query (spec := unifSpec + G_in) (.inl (c_A.data.regs s))) :
                  OracleComp _ _) >>= fun v =>
                fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A (nextA v))
              qFuel1 snap1 =
              (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inl (c_A.data.regs s))) :
                OracleComp _ _) >>= fun v =>
                hndlStage1Tail P ws₁
                  (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A (nextA v))
                  qFuel1 snap1 := by
            dsimp only [hndlStage1Tail]; rw [fb3aRunRAMHandleLoop_query_inl, bind_assoc]
          rw [hSimUnif, hTailUnif, hndlObsEval_unif]
          refine DEqS.bind (DEqS.refl _) fun v => ?_
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v
          have hTotV : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
              (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun _ => true) t = true) qFuel1 := by
            rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hTotBnd
            exact hndlIsQueryBoundP_unif_step (by simpa [restrictAnsAt] using hTotBnd) v
          have hKindV : ∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in)
              (fun _ => P.nAns0)) (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := fun k => by
            have hk0 := hKindBnd k
            rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            simp only [restrictAnsAt] at hk0
            exact hndlIsQueryBoundP_unif_step hk0 v
          exact hndlAdvLoop_deq hPt MP hP hSpqr E dOut_A hH' hC' hTotV hKindV hF' hFitsS1 hFitsS2
            hInv1 hLoop2 hObs2 hRel' hpc' (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h hExecA hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1t, htF0, hFinH, hFinCan, hRelF0, hTcF0⟩ :=
            hndlAdvLoop_halt_prep E (maxTime_L := maxTime_L) hInv1 hDecY hpcH hRelH hOutEq hAPtrLt
              hTcL htcH (by unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
          rw [(dToH.trans dAdvH).ramExec_eq, hExecA, map_pure]
          have hTailHalt : hndlStage1Tail P ws₁ (pure (fb3aDecOptBool dOut_A (some (out_A, c_A_end))))
              qFuel1 snap1 =
              ramExec (spec := W₁) P.w P.R₁.finishP P.R₁.tFin c1_fin0 >>= fun o =>
                pure (ws₁.cOut.decodeOut (match o with | none => [] | some (out, _) => out)) := by
            dsimp only [hndlStage1Tail, fb3aDecOptBool]
            rw [hDecY dOut_A, fb3aRunRAMHandleLoop_pure, pure_bind, S1.hAOutEnc y,
              fb3aEvalRAMPhase_eq_bind_ramExec hLoadF0, bind_assoc]
            exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
              cases o <;> simp
          rw [hTailHalt, hndlObsEval_bind]
          exact hndlR1Phase_deq E.r1Env hPt MP hP hSpqr E.uFin
            (K_exit := fun p => hndlObsEval P MP bK
              (pure (ws₁.cOut.decodeOut (match p.1 with | none => [] | some (out, _) => out))) p.2)
            (fun o => hndlObsEval_none P MP bK _)
            hFinH hFinCan (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hObs2 hRelF0 hpcF0
            hTcF0 (by rw [hc1t]; omega)
            fun out_R1 _ c_ex st_ex hEx _ => by
              have hRemEq := hndl_timeRemR2_eq (P := P) hEx.hLe hEx.hCMp
              have := hEx.hTimeR1.2; have := hEx.hTimeEx; have := hEx.hOutB
              obtain ⟨y', _, hDecOut⟩ := hEx.hPost
              have hOutDec : decodeOrDefault false (unpackWords P.w c_ex.data.mem
                  (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)) = ws₁.cOut.decodeOut out_R1 := by
                rw [hEx.hOutEq, S1.hOutDec]
              simpa [hndlObsEval, simulateQ_pure, StateT.run_pure, pure_bind] using
                hndlR2Fin_roundtrip_obs P G hPt MP hP hSpqr b bK qStart S_R2 E.hSR2Le
                  E.hLen40_R2.2.2 E.hnKiFit (maxTime_L := maxTime_L) c_ex (ws₁.cOut.decodeOut out_R1)
                  hEx.hpc hEx.hRel.1 hEx.hRel.2.1 hEx.hFitsS2
                  ⟨hEx.hRel.2.2.2.1, hEx.hRel.2.2.2.2.1, hEx.hRel.2.2.2.2.2.1,
                   hEx.hRel.2.2.2.2.2.2.1, hEx.hRel.2.2.2.2.2.2.2.1, hEx.hRel.2.2.2.2.2.2.2.2.1⟩
                  (r1Emb2 hEx.hRel) (r1Mem2 hEx.hRel) (by omega) hOutDec hEx.hTc hEx.hLoop
                  (by unfold FB3AR1RunSt.timeRemR2 at hRemEq hTime; rw [hc1t] at *; omega)
      | queryExit gq rem0 ptr len outR outLen k _ c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ
          hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          have hRawA := fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA
          have hQPos : 0 < qFuel1 := by
            rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hTotBnd
            simp only [restrictAnsAt, bind_map_left] at hTotBnd
            exact hndlIsQueryBoundP_query_pos rfl hTotBnd
          obtain ⟨qFuel', rfl⟩ : ∃ q', qFuel1 = q' + 1 := ⟨qFuel1 - 1, by omega⟩
          have hGlueA := hndlStepGlueA_mul_succ P.n0 P.nAns0 P.w qFuel'
          obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1t, htH0, hFuelH0, hSOH0, hSRH0,
            hSQLH0, hSlot0H0, hMemLoH0, hFrH0, _, hSumDec, hStepMaxLe, hHdlH, hHdlCan,
            hRelH0, hTcH0⟩ :=
            hndlAdvLoop_query_entry_prep E (maxTime_L := maxTime_L) hpA hpreA hFitsInA hDecA
              hKindBnd hInv1 hGqLen hpcQ hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ hTcL htcQ
              (by unfold FB3AR1RunSt.timeRemR2 at hTime; omega)
          let contA : G_in.Range gq → OracleComp (unifSpec + G_in) Bool := fun a =>
            let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G_in.Range q')
            let ws := packBits P.w bits; let nw := wordsFor P.w (c_A.data.regs len)
            fb3aDecOptBool dOut_A <$>
              if Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧
                 c_A.time + 1 + nw + ws.length ≤ T_A then
                ramExec (spec := G_in) P.w P.p_A T_A (hQueryNext P.w c_A ptr len outR outLen bits)
              else pure none
          let K_rest_h : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + W₁) Bool :=
            fun o => match o with
              | none => hndlStage1Tail P ws₁ (contA (ws₁.game.decR gq [])) qFuel' (RAMSnapshot.empty P.R₁.r)
              | some (out, c') => hndlStage1Tail P ws₁ (contA (ws₁.game.decR gq out)) qFuel' ⟨c'.data, c'.touched⟩
          have hTailQ : hndlStage1Tail P ws₁
              (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A) (qFuel' + 1) snap1 =
              ramExec (spec := W₁) P.w P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq)
                c1_load >>= K_rest_h := by
            dsimp only [hndlStage1Tail]
            rw [hRawA, map_bind, fb3aRunRAMHandleLoop_query_inr_succ, S1.hEncQ gq,
              fb3aEvalRAMPhase_eq_bind_ramExec hLoad1, bind_assoc, bind_assoc]
            exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
              cases o <;> simp [K_rest_h, contA, hndlStage1Tail, hQueryNext, Finset.union_assoc]
          rw [(dToQ.trans dAdvQ).ramExec_eq, hTailQ, hndlObsEval_bind]
          exact hndlR1Phase_deq E.r1Env hPt MP hP hSpqr E.uHandle
            (K_exit := fun p => hndlObsEval P MP bK (K_rest_h p.1) p.2)
            (fun o => hndlObsEval_none P MP bK (K_rest_h o))
            hHdlH hHdlCan (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hObs2 hRelH0 hpcH0
            hTcH0 (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex st_ex hEx hObsEx => by
              have hRemEq := hndl_timeRemR2_eq (P := P) hEx.hLe hEx.hCMp
              have := hEx.hTimeR1.2; have := hEx.hTimeEx
              let ans := ws₁.game.decR gq out_R1
              have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ out_R1 := hEx.hPost.2.1.symm
              obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ :=
                hRetAns ans out_R1 hEnc hEx.hPost.1
              have := hEx.hPost.1
              obtain ⟨c_n, dRetBin, hpcN, hRelN, hTcN, htN⟩ :=
                hndlAdvLoop_qret_prep E (maxTime_L := maxTime_L) hEnc hGqLen hEx.hPost.1
                  hRelQ hFuelH0 hSOH0 hSRH0 hSQLH0 hSlot0H0 hMemLoH0 hFrH0 hEx hDstBankA
                  (by rw [hc1t] at *; omega) hDispFn
              have hCondA : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧
                  Fits P.w (c_A.data.regs outR +
                    (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧
                  (hQueryNext P.w c_A ptr len outR outLen
                    (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).time ≤ T_A :=
                ⟨hF1A, hF2A, htANext.2⟩
              have hTotNext : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                  (ramExec (spec := G_in) P.w P.p_A T_A (hQueryNext P.w c_A ptr len outR outLen
                    (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')))))
                  (fun t => liftPred (fun _ => true) t = true) qFuel' := by
                simpa using hndlAdv_query_qb_next hpA hpreA hFitsInA hDecA hEnc hEx.hPost.1
                  hCondA hTotBnd
              have hKindNext := hndlAdv_kindNext hpA hpreA hFitsInA hDecA hEnc hEx.hPost.1
                hCondA hKindBnd
              have hContA : contA ans = fb3aDecOptBool dOut_A <$>
                  ramExec (spec := G_in) P.w P.p_A T_A (hQueryNext P.w c_A ptr len outR outLen
                    (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))) := by
                dsimp only [contA, hQueryNext] at hCondA ⊢; simp only [hCondA, and_self, ↓reduceIte]
              rw [dRetBin.ramExec_eq]; dsimp only [K_rest_h]; rw [show ws₁.game.decR gq out_R1 = ans from rfl, hContA]
              exact hndlAdvLoop_deq hPt MP hP hSpqr E dOut_A hHA' hCA' hTotNext hKindNext
                hFA' hEx.hFitsR1 hEx.hFitsS2 hEx.hPost.2.2 hEx.hLoop hObsEx hRelN hpcN hTcN
                (by rw [hc1t] at *; dsimp [hQueryNext] at htANext ⊢; omega)

end AdvLoopCommon

/-- Whole-program `SafeFrom` certificate for `P.prog` under HNDL budgets (`MPrimGA`-free Stage 1). -/
theorem hndlProg_safe {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {b bK : QueryBudget} {qStart : ℕ}
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords}
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool}
    {S_R1 S_R2 : ℕ}
    {S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁}
    (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1)
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A (fun _ => P.nAns0) T_A c_A0)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀) :
    SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK) maxTime_L W_R2_tot c₀ := by
  obtain ⟨c_boot, tI, cI, wI, c_R2_0, dBoot, hpcB, htB, htcB, hmemB, hFuelB, hCap1B, hBhTotB,
    hCnt0B, hCnt1B, hEmb1B, hAdvRegB, _, htILe, hcILe, hwILe, _, hc20t, hF20, hRel20,
    hHI2, hCan2, hCnt2, hWds2⟩ :=
    hndlProg_boot_prep E ansK hAnsKLe (maxTime_L := maxTime_L) hKindChain hLoad₀ (by omega)
  refine SafeFrom.of_detNonQuery dBoot ?_
  rw [show W_R2_tot = (W_R2_tot - wI) + wI by omega]
  exact fb3aR2Phase_safe P G (phIdx := 0) (by decide) rfl E.hLen40_R2.1 E.hnKiFit
    P.prog_segments.2.2.2.2.1 hHI2 hCan2 hCnt2 hWds2 hF20 hRel20 hpcB htcB
    (by dsimp only; rw [hc20t, htB]; omega)
    fun _ c_R2_end c_r1_0 caps₁ _ _ hpcR10 hLoop2_0 hFS2_0 hRel2_0 _ _ _ _ hCap1Le
        htR10 hTcR10 hMemOutR10 hPresR10 => by
      let st₁ : FB3AR1RunSt P :=
        ⟨P.c_R1_cap, ⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap,
         T_R2_tot - tI, P.c_R2_cap - cI, W_R2_tot - wI⟩
      have hSt1Rem : st₁.timeRemR2 P = fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
          2 * (T_R2_tot - tI) + 12 * (P.c_R2_cap - cI) + 140 * caps₁.2.2.2.2.2 := rfl
      obtain ⟨c_R1_0, hLoad10, hpcR10', hc10t, hF10, hR1InitH, hRel10⟩ :=
        hndlProg_r1Init_prep E (T_R2_rem := T_R2_tot - tI) (c_R2_rem := P.c_R2_cap - cI)
          (W_R2_rem := W_R2_tot - wI) hmemB hCap1B hBhTotB hCnt0B hCnt1B hEmb1B hpcR10 hRel2_0
          hMemOutR10 hPresR10
      refine SafeFrom.mono_words (W₁ := 0 + st₁.wR2) ?_ (by dsimp [st₁]; omega)
      exact hndlR1Phase_safe E.r1Env ansK hAnsKLe E.uInit (st := st₁) hR1InitH
        (S1.hInitCanon c_R1_0 hLoad10) hF10 hFS2_0 hLoop2_0 hRel10 hpcR10' hTcR10
        (by dsimp only at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
        fun _ c_R1_end c_adv0 st_ex hEx => by
          have hRemEq := hndl_timeRemR2_eq (P := P) hEx.hLe hEx.hCMp
          have := hEx.hTimeR1.2; have := hEx.hTimeEx
          obtain ⟨hpcAdv0', hcA0t, hFA0, hRelAdv0⟩ :=
            hndlProg_adv_prep (G := G) hLoadA0 hmemB hFuelB hAdvRegB hMemOutR10 hPresR10
              hEx.hpc hEx.hRel hEx.hMemLo hEx.hPres
          rw [show 0 + st_ex.wR2 = st_ex.wR2 by omega]
          exact hndlAdvLoop_safe ansK hAnsKLe E hHaltsA0 hCanonA0 hKindBnd0 hFA0 hEx.hFitsR1
            hEx.hFitsS2 hEx.hPost hEx.hLoop hRelAdv0 hpcAdv0' hEx.hTc
            (by dsimp only at htR10 hCap1Le; rw [hc10t] at *; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)

/-- Whole-program observational `deqOnAnsAt (hndlKeyIndAnsBudget S bK)` theorem for `P.prog`. -/
theorem hndlProg_obs_deq {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {b bK : QueryBudget} {qStart : ℕ}
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool}
    {S_R1 S_R2 : ℕ}
    {S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁}
    (E : HndlProgEnv b bK qStart P G ws₁ S_R1 S_R2 S1) (dOut_A : Bool)
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hObsChain : HndlKindObsChain S ℓ MP b bK qStart P.w P.nIO P.qTot_bh_cap P.cnt0_cap
      P.cnt1_cap P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A (fun _ => P.nAns0) T_A c_A0)
    (hTotBnd0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun _ => true) t = true) P.qFuel1)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L) :
    let A_ram : Unit → OracleComp (unifSpec + G_in) Bool :=
      fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()
    let B₁ : OracleComp (unifSpec + BhGA S ℓ) Bool :=
      simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1)
    deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalOracleRAM P.w RAMMacros.none P.prog false maxTime_L ()))
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B₁).run st₀) >>= fb3aObsFinComp P S MP) := by
  intro A_ram B₁
  let W₁ := MPrimGA ℓ Pt + BhGA S ℓ; let ansK := hndlKeyIndAnsBudget S bK
  let ansB := ansBudgetSum (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hwLo := G.hw_lo
  obtain ⟨c₀, hLoad₀, _, _, _, _, _, _⟩ := fb3aRamLoad_unit_empty (r := P.regs) (w := P.w) (by omega)
  obtain ⟨c_boot, tI, cI, wI, c_R2_0, dBoot, hpcB, htB, htcB, hmemB, hFuelB, hCap1B, hBhTotB,
    hCnt0B, hCnt1B, hEmb1B, hAdvRegB, htIDecl, htILe, hcILe, hwILe, hLoad20, hc20t, hF20, hRel20,
    hHI2_ansB, hCan2, hCnt2, hWds2⟩ :=
    hndlProg_boot_prep E ansK (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK)
      (maxTime_L := maxTime_L) hKindChain hLoad₀ (by omega)
  unfold deqOnAnsAt
  rw [fb3aEvalOracleRAM_eq_map_ramExec hLoad₀, fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK,
    dBoot.ramExec_eq]
  unfold fb3aObsInitComp
  rw [simulateQ_bind, simulateQ_bind,
    fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀,
    fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB, runRestrictedSixCaps_map]
  conv_rhs => rw [simulateQ_map, bind_map_left]
  let F_init : List Bool → RAMSnapshot P.R₂.r → SixCaps →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
    fun _ snap2 caps₁ => hndlObsEval P MP bK
      (P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1)
      (some (snap2, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))
  have hPhase2Deq := fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 0) (by decide) rfl
    E.hLen40_R2.1 E.hnKiFit P.prog_segments.2.2.2.2.1 (maxTime_L := maxTime_L) (F_cont := F_init)
    hHI2_ansB hCan2 hCnt2 hWds2 hF20 hRel20 hpcB htcB (by dsimp only; rw [hc20t, htB]; omega)
    fun out_R2 c_R2_end c_r1_0 caps₁ hMemS hpcR10 hLoop2_0 hFS2_0 hRel2_0 _ _ hCap1Le htR10
        hTcR10 hMemOutR10 hPresR10 => by
      have hMemCap : some ((out_R2, (⟨c_R2_end.data, c_R2_end.touched⟩ : RAMSnapshot P.R₂.r)),
          caps₁) ∈
          support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (fb3aRunPhaseCapMP P.n_ki MP
              (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none P.R₂.initP
                P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ())) caps₀)) := by
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀,
          fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB,
          runRestrictedSixCaps_map, simulateQ_map, support_map, Set.mem_image]
        exact ⟨some (some (out_R2, c_R2_end), caps₁), hMemS, rfl⟩
      have hObs2_0 : HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ P.qTot_bh_cap P.cnt0_cap
          P.cnt1_cap ⟨c_R2_end.data, c_R2_end.touched⟩ :=
        hObsChain _ (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
      let st₁ : FB3AR1RunSt P :=
        ⟨P.c_R1_cap, ⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap,
         T_R2_tot - tI, P.c_R2_cap - cI, W_R2_tot - wI⟩
      have hSt1Rem : st₁.timeRemR2 P = fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
          2 * (T_R2_tot - tI) + 12 * (P.c_R2_cap - cI) + 140 * caps₁.2.2.2.2.2 := rfl
      obtain ⟨c_R1_0, hLoad10, hpcR10', hc10t, hF10, hR1InitH, hRel10⟩ :=
        hndlProg_r1Init_prep E (T_R2_rem := T_R2_tot - tI) (c_R2_rem := P.c_R2_cap - cI)
          (W_R2_rem := W_R2_tot - wI) hmemB hCap1B hBhTotB hCnt0B hCnt1B hEmb1B hpcR10 hRel2_0
          hMemOutR10 hPresR10
      let K_rest_init : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + W₁) Bool :=
        fun o => hndlStage1Tail P ws₁ (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A0)
          P.qFuel1 (match o with | none => RAMSnapshot.empty P.R₁.r | some (_, c') => ⟨c'.data, c'.touched⟩)
      have hKernEq : P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1 =
          (ramExec (spec := W₁) P.w P.R₁.initP P.R₁.tInit c_R1_0 >>= K_rest_init) := by
        unfold OracleRAMTransducer.evalKernel
        rw [S1.hInEnc, show ([] : List Bool) = BitCodec.encode () from rfl,
          fb3aEvalRAMPhase_eq_bind_ramExec hLoad10, bind_assoc]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
          cases o <;> (dsimp only [K_rest_init, hndlStage1Tail, A_ram]
                       rw [pure_bind, fb3aEvalOracleRAM_eq_map_ramExec hLoadA0])
      dsimp only [F_init]; rw [hKernEq, hndlObsEval_bind]
      exact hndlR1Phase_deq E.r1Env hPt MP hP hSpqr E.uInit (st := st₁)
        (K_exit := fun p => hndlObsEval P MP bK (K_rest_init p.1) p.2)
        (fun o => hndlObsEval_none P MP bK (K_rest_init o))
        hR1InitH (S1.hInitCanon c_R1_0 hLoad10) hF10 hFS2_0 hLoop2_0 hObs2_0 hRel10 hpcR10'
        hTcR10 (by dsimp only at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
        fun _ c_R1_end c_adv0 st_ex hEx hObs2_1 => by
          have hRemEq := hndl_timeRemR2_eq (P := P) hEx.hLe hEx.hCMp
          have := hEx.hTimeR1.2; have := hEx.hTimeEx
          obtain ⟨hpcAdv0', hcA0t, hFA0, hRelAdv0⟩ :=
            hndlProg_adv_prep (G := G) hLoadA0 hmemB hFuelB hAdvRegB hMemOutR10 hPresR10
              hEx.hpc hEx.hRel hEx.hMemLo hEx.hPres
          exact hndlAdvLoop_deq hPt MP hP hSpqr E dOut_A hHaltsA0 hCanonA0 hTotBnd0 hKindBnd0
            hFA0 hEx.hFitsR1 hEx.hFitsS2 hEx.hPost hEx.hLoop hObs2_1 hRelAdv0 hpcAdv0' hEx.hTc
            (by dsimp only at htR10 hCap1Le; rw [hc10t] at *; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)
  have hDecExecEq : fb3aDecOptBool (r := P.regs) false = decodeExecBool :=
    funext fun o => by cases o <;> rfl
  conv_lhs => rw [hDecExecEq, simulateQ_map]
  conv_rhs => rw [bind_assoc]
  exact hPhase2Deq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
    rcases o with _ | ⟨_ | ⟨out_R, c_R_end⟩, caps₁⟩
    · simp only [Option.map_none, simulateQ_pure, pure_bind]
      exact hndlObsEval_none P MP bK (P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1)
    · exfalso
      exact fb3aNone_not_mem_support_ramExec_of_halts hHI2_ansB
        (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ caps₀
          (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ ho))
    · dsimp only [Option.map, F_init, hndlObsEval, B₁]
      simp only [simulateQ_pure, pure_bind]; exact DEqS.refl _)

end AdvLoopAndProg

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRamExec
