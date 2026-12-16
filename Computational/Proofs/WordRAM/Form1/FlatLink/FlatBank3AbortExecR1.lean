/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 -- proof-setup: allow-public-import FB3AObsState, fb3aObsHandleImpl, fb3aR2Phase_safe, fb3aR2Phase_deq appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat appears in public fb3aHonestW signature
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import supportHonest appears in public fb3aR1Phase_deq signature
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import ProofLib.Solvers

/-!
# Bank-1 `R₁` Phase Execution & `r1GameQSeg → r2HandleSeg → r1GameRetSeg` Bridge (`FlatBank3AbortExecR1`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. `fb3aStepGlueBh`, `fb3aObsLiftImpl` + absorbing-state/bind lemmas, and `r1GameRetSeg_abort_zero`.
2. `fb3aStage1QBufOK` (parametric in `Pt`, matching `hop1QBufOK` at `X25519Pt`) and the `≤ 4096`
   per-`MPrimGA`-query word budget lemma `fb3aWordsFor_mprim_le`.
3. `compileCallQStub_detNonQuery` / `compileCallHStub_detNonQuery`, `FB3AR1Rel`, `IsR1PreservedReg`,
   bundled runtime/exit descriptors (`FB3AR1Env`, `FB3AR1CallUnit`, `FB3AR1RunSt`, `FB3AR1Exit`),
   and unified Bank-1 phase recursion (`fb3aR1Phase_rec`) instantiating `fb3aR1Phase_safe` and
   `fb3aR1Phase_deq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum
  decodeOrDefault evalRAMPhase packBits ramCanonQueriesWhere
  ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives Setup keyIndSpec
  primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.RAM (bhGame)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle
  mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append binTreeAux
  liftPred ramExec ramExec_det_halt ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits clsPredTwoSum fA fR fR_injective
  fR_ne_fA linkRegs packBits_length packBits_mem_lt ramDataFits_ramLoad ramDataFits_ramStepWithin
  regALen regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx
  regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_bank_eq unpackWords_congr unpackWords_length
  wordsFor_mono wordsFor_zero writeWords_bank_eq writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat KindNoHkdfLoop
  NoMPrimHkdfFree RAMPhaseMPrimWordsAt bhAnsBudgetTight noMPrimHkdfFree_map_iff
  noMPrimHkdfFree_pure noMPrimHkdfFree_query_bind_iff ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advHaltSitesAux advQuerySitesAux le_two_pow_advDispFuel mapCond)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStub compileCallHStubsAux
  compileCallHStubsAux_length compileCallHStubsAux_progAt compileCallQStub compileCallQStubsAux
  compileCallQStubsAux_length compileCallQStubsAux_progAt idxTableCode regHubCaller)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callDispLeaves2 callInstrLen2 callOff2
  callOff2_succ callOff2_zero compileCallBodyAux2 compileCallBodyAux2_length
  compileCallBodyAux2_progAt compileCallInstr2 relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage embStage_injective
  hrChain rChain regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh
  sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (KindLoopWithin KindObsLoop
  RAMPhaseMPrimCountAt ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams
  fb3aAdvQSlot fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot fb3aSlot fbBhTot fbCapOn fbCapR1Mp fbCapR2Mp
  fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen mprimGuardQueryCode
  relocR2Off relocR2Off_zero)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_bin
  dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_const dnq_copy
  dnq_jump dnq_load dnq_store isDetRAMInstr relocDetCode relocDetCode_length_le relocDetStep_dnq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (FB3ASysInv
  SafeFrom SafeFromP SixCaps abortSeg_safe_and_exec abortSeg_safe_and_exec_gen bhDfltWF
  binTreeAux_detNonQuery decodeExecBool idxTableCode_detNonQuery mprimGuard_det_gen r1GameQSeg_det
  r1GameRetSeg_det ramExec_query_raw ramExec_rand_raw ramRunHaltsAt_memOK ramRunHaltsAt_pc_lt
  ramRunHaltsAt_query_ans runRestrictedSixCaps runRestrictedSixCaps_map
  simulateQ_ramExec_query' simulateQ_ramExec_rand' stagePhaseRouter_det stepBhCounts
  stepBhCounts_some_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsLive FB3AObsState
  FB3AR2Rel IsR2PreservedReg advQuerySitesAux_length_le decode_sum_inl_transfer
  encode_sum_inl_sigma_transfer fb3aDecode_inr_bhGA fb3aDeqS_bind_of_mem_support
  fb3aDeqS_coin_const fb3aNone_not_mem_support_ramExec_of_halts fb3aObsHandleImpl
  fb3aR2Phase_deq fb3aR2Phase_safeP fb3aRamCanonQueriesWhere_mono_ans fb3aRamMPrimCountAt_mono_ans
  fb3aRamMPrimWordsAt_mono_ans fb3aRamRunHaltsAt_mono_ans_mem fb3aRunPhaseCapMP
  fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec fb3aSimMPrimShort fb3aSimulateQ_evalRAMPhase_eq_ramExec
  fb3aSimulateQ_restrictAnsAt_runPhaseCapMP fb3aSimulateQ_simMPrimShort
  fb3aSupport_runPhaseCapMP_subset fb3aSupport_runRestrictedSixCaps_fst r2_ramDataFits_query_after)

local notation:max "WBH " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + BhGA S ℓ
local notation:max "WKI " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "OComp " sp:arg => OracleComp (unifSpec + sp)
local notation:max "SimAns " sp:arg b:arg => simulateQ (restrictAnsAt (spec := sp) b)
local notation:max "AnsBH " ℓ:arg Pt:arg S:arg =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
local notation:max "AnsKI " ℓ:arg Pt:arg S:arg =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)
local notation:max "Emb1 " hr₁:arg i:arg => fR (embStage fb3aJ0 hr₁ i)
local notation:max "OCAnsKI " S:arg =>
  OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
local notation:max "DEqKI " S:arg =>
  DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
local notation:max "EncPair " W:arg q:arg a:arg =>
  BitCodec.encode (⟨q, a⟩ : Sigma (OracleSpec.Range W))

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff

/-! ## §1. Register Helpers & Public Contracts (`FB3AR1Rel`, `FB3AR1RunSt`, `FB3AR1Env`, `FB3AR1Exit`) -/

local macro "fb3aR1_reg_val" : tactic =>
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

private theorem r1_ne_of_val {r : ℕ} {a b : Fin r} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem r1_not_mem_of_val {r : ℕ} {a : Fin r} {l : List (Fin r)}
    (h : a.val ∉ l.map Fin.val) : a ∉ l :=
  fun hm => h (List.mem_map.mpr ⟨a, hm, rfl⟩)

private theorem r1_upd_ne {r : ℕ} {a b : Fin r} {f : Fin r → ℕ} {v : ℕ}
    (h : a.val ≠ b.val) : Function.update f a v b = f b :=
  Function.update_of_ne (r1_ne_of_val h.symm) v f

local macro "r1_upd" : tactic =>
  `(tactic| (repeat (first
    | rw [Function.update_self]
    | (rw [r1_upd_ne]; first | focus (fb3aR1_reg_val; done) | (swap; focus (fb3aR1_reg_val; done))))))

local macro "r1_ne" : tactic => `(tactic| exact r1_ne_of_val (by fb3aR1_reg_val))
local macro "r1_nmem" : tactic => `(tactic| exact r1_not_mem_of_val (by fb3aR1_reg_val))

local macro "r2_pres" : tactic =>
  `(tactic| (
    unfold IsR2PreservedReg
    repeat (first | exact Or.inl rfl | exact Or.inl ⟨_, rfl⟩ | exact ⟨_, rfl⟩ | apply Or.inr)))

private theorem r1_wordsFor_pos {w n : ℕ} (hw : 0 < w) (hn : n ≠ 0) : 1 ≤ wordsFor w n := by
  simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
  exact Nat.div_pos (by omega) hw

private theorem fb3aSysInv_of_keep {P : FB3AParams} {d₁ d₂ : RAMData P.regs}
    (h : FB3ASysInv P d₁)
    (hKeep : ∀ rg : Fin P.regs, rg.val ∈ ([0, 1, 2, 4, 46, 62] : List ℕ) → d₂.regs rg = d₁.regs rg) :
    FB3ASysInv P d₂ :=
  h.of_eq (hKeep _ (by fb3aR1_reg_val)) (hKeep _ (by fb3aR1_reg_val))
    (hKeep _ (by fb3aR1_reg_val)) (hKeep _ (by fb3aR1_reg_val))
    (hKeep _ (by fb3aR1_reg_val)) (hKeep _ (by fb3aR1_reg_val))

private theorem fb3aSysInv_of_fr2 {P : FB3AParams} {d₁ d₂ : RAMData P.regs}
    (h : FB3ASysInv P d₁) {a b : Fin P.regs} (ha : a.val ∉ ([0, 1, 2, 4, 46, 62] : List ℕ))
    (hb : b.val ∉ ([0, 1, 2, 4, 46, 62] : List ℕ))
    (hFr : ∀ rg : Fin P.regs, rg ≠ a → rg ≠ b → d₂.regs rg = d₁.regs rg) :
    FB3ASysInv P d₂ :=
  fb3aSysInv_of_keep h fun rg hrg =>
    hFr rg (r1_ne_of_val fun heq => ha (heq ▸ hrg)) (r1_ne_of_val fun heq => hb (heq ▸ hrg))

private theorem fb3aSysInv_of_not_mem {P : FB3AParams} {d₁ d₂ : RAMData P.regs}
    (h : FB3ASysInv P d₁) {W : List (Fin P.regs)}
    (hDisj : ∀ r ∈ W, r.val ∉ ([0, 1, 2, 4, 46, 62] : List ℕ))
    (hFr : ∀ rg : Fin P.regs, rg ∉ W → d₂.regs rg = d₁.regs rg) :
    FB3ASysInv P d₂ :=
  fb3aSysInv_of_keep h fun rg hrg => hFr rg fun hm => hDisj rg hm hrg

section PublicContracts

/-- Honest answer predicate on `WBH ℓ Pt S` (definitionally equal to
`CliHop1Linker.hop1HonestW w S ℓ` when `Pt = X25519Pt`). -/
abbrev fb3aHonestW (w : ℕ) (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (WBH ℓ Pt S).Domain) → (WBH ℓ Pt S).Range q → Prop
  | .inl mq, a => ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a
  | .inr bq, a => ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) bq a ∧ BhAnsWordWFSat w S ℓ bq a

/-- Per-`BhGA`-query glue budget (excluding `R₁` and `R₂` own step budgets and `140 * Δcaps`). -/
@[expose] def fb3aStepGlueBh (nIO nAns1 : ℕ) : ℕ := 44 * nIO + 22 * nAns1 + 200

/-- Per-`R₁`-`MPrimGA`-query glue budget (stub + router + guard + idxTable + binTree ≤ 111 ≤ 120). -/
@[expose] def fb3aStepGlueR1Mp : ℕ := 120

/-- Bank-1 `R₁` simulation relation between raw `c_R1 : RAMCfg P.R₁.r` and linked
`c_L : RAMCfg P.regs`, tracking Bank-2's live snapshot `snap2`, `R₁` MPrim cap `c_R1_mp`,
`R₂` `SixCaps`, and `(fuel_bh, c0, c1)`. -/
@[expose] def FB3AR1Rel (P : FB3AParams) (c_R1_mp : ℕ) (snap2 : RAMSnapshot P.R₂.r) (caps : SixCaps)
    (fuel_bh c0 c1 : ℕ) (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs) : Prop :=
  FB3ASysInv P c_L.data ∧ RAMDataFits P.w c_L.data ∧
  c_L.data.regs fbCapR1Mp = c_R1_mp ∧
  c_L.data.regs fbCapR2Mp = caps.1 ∧ c_L.data.regs fbCapRo = caps.2.1 ∧
  c_L.data.regs fbCapSend = caps.2.2.1 ∧ c_L.data.regs fbCapRecv = caps.2.2.2.1 ∧
  c_L.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_L.data.regs fbCapTot = caps.2.2.2.2.2 ∧
  c_L.data.regs fbBhTot = fuel_bh ∧ c_L.data.regs fbKindCnt0 = c0 ∧ c_L.data.regs fbKindCnt1 = c1 ∧
  (∀ i : Fin P.R₂.r, c_L.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (2 * bankSz P.w + u) = snap2.data.mem u) ∧
  (∀ i : Fin P.R₁.r, c_L.data.regs (Emb1 P.hr₁ i) = c_R1.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (bankSz P.w + u) = c_R1.data.mem u)

/-- Registers preserved across every Bank-1 `R₁` phase (`A`'s registers + `A`-query save slots). -/
@[expose] def IsR1PreservedReg (P : FB3AParams) (rg : Fin P.regs) : Prop :=
  rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨
  rg = sFuel1 fb3aJ0 ∨ (∃ j : Fin P.r_A, rg = fA j)

/-- Bundled static environment for Bank-1/Bank-2 phase bridges (`fb3aR1Phase_{safe,deq}`). -/
structure FB3AR1Env (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) (S_R2 : ℕ) : Prop where
  hSR2Le : S_R2 ≤ bankSz P.w
  hLen40_R2 : P.R₂.handleP.length < 2 ^ 40
  hnKiFit : P.n_ki + 1 < 2 ^ P.w
  hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w
  hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1
  hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords

/-- Bundled Bank-1 `relocCallUnit2` call-unit description (`initP`, `handleP`, or `finishP`). -/
structure FB3AR1CallUnit (P : FB3AParams) where
  p_R1 : RAMProgram P.R₁.r
  phIdx : ℕ
  basePC : ℕ
  exitPC : ℕ
  hPh : phIdx < 3
  hDispTgt : ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) =
    relocCallDispPC2 basePC p_R1
  hLen40 : p_R1.length < 2 ^ 40
  hProg : ProgAt P.prog basePC
    (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
      (bankSz P.w) (bankSz P.w) basePC (P.r1QPC + 6 * phIdx) exitPC P.abortPC p_R1)

/-- Live Bank-1/Bank-2 budget & snapshot state threaded across `R₁` phases and the `A` loop. -/
structure FB3AR1RunSt (P : FB3AParams) where
  cMp : ℕ
  snap2 : RAMSnapshot P.R₂.r
  caps : SixCaps
  fuelBh : ℕ
  c0 : ℕ
  c1 : ℕ
  tR2 : ℕ
  cR2 : ℕ
  wR2 : ℕ

abbrev FB3AR1RunSt.obs {P : FB3AParams} (st : FB3AR1RunSt P) : FB3AObsState P :=
  some (st.snap2, st.caps, st.fuelBh, st.c0, st.c1)

abbrev FB3AR1RunSt.le {P : FB3AParams} (st' st : FB3AR1RunSt P) : Prop :=
  st'.cMp ≤ st.cMp ∧ st'.fuelBh ≤ st.fuelBh ∧ st'.tR2 ≤ st.tR2 ∧
  st'.cR2 ≤ st.cR2 ∧ st'.wR2 ≤ st.wR2 ∧ st'.caps.2.2.2.2.2 ≤ st.caps.2.2.2.2.2

@[expose] def FB3AR1RunSt.timeRemR2 (P : FB3AParams) (st : FB3AR1RunSt P) : ℕ :=
  fb3aStepGlueBh P.nIO P.nAns1 * st.fuelBh + 2 * st.tR2 + 12 * st.cR2 + 140 * st.caps.2.2.2.2.2

@[expose] def FB3AR1RunSt.timeRem (P : FB3AParams) (st : FB3AR1RunSt P) : ℕ :=
  fb3aStepGlueR1Mp * st.cMp + st.timeRemR2 P

@[expose] def FB3AR1RunSt.timeDelta (P : FB3AParams) (st st' : FB3AR1RunSt P) : ℕ :=
  fb3aStepGlueR1Mp * (st.cMp - st'.cMp) +
  fb3aStepGlueBh P.nIO P.nAns1 * (st.fuelBh - st'.fuelBh) +
  2 * (st.tR2 - st'.tR2) + 12 * (st.cR2 - st'.cR2) +
  140 * (st.caps.2.2.2.2.2 - st'.caps.2.2.2.2.2)

abbrev FB3AR1RunSt.rel {P : FB3AParams} (st : FB3AR1RunSt P)
    (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs) : Prop :=
  FB3AR1Rel P st.cMp st.snap2 st.caps st.fuelBh st.c0 st.c1 c_R1 c_L

abbrev FB3AR1RunSt.loopW {P : FB3AParams} (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (S_R2 : ℕ) (st : FB3AR1RunSt P) : Prop :=
  KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ st.fuelBh st.c0 st.c1 st.tR2 st.cR2 st.wR2 st.snap2

@[expose] def FB3AR1RunSt.decMp {P : FB3AParams} (st : FB3AR1RunSt P) : FB3AR1RunSt P :=
  { st with cMp := st.cMp - 1 }

@[expose] def FB3AR1RunSt.stepBh {P : FB3AParams} (st : FB3AR1RunSt P)
    (snap2' : RAMSnapshot P.R₂.r) (caps' : SixCaps) (fuel' c0' c1' tH cH wH : ℕ) :
    FB3AR1RunSt P :=
  { st with snap2 := snap2', caps := caps', fuelBh := fuel', c0 := c0', c1 := c1',
            tR2 := st.tR2 - tH, cR2 := st.cR2 - cH, wR2 := st.wR2 - wH }

theorem FB3AR1RunSt.le_refl {P : FB3AParams} (st : FB3AR1RunSt P) : st.le st :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem FB3AR1RunSt.le_trans {P : FB3AParams} {st₂ st₁ st₀ : FB3AR1RunSt P}
    (h21 : st₂.le st₁) (h10 : st₁.le st₀) : st₂.le st₀ :=
  ⟨Nat.le_trans h21.1 h10.1, Nat.le_trans h21.2.1 h10.2.1, Nat.le_trans h21.2.2.1 h10.2.2.1,
   Nat.le_trans h21.2.2.2.1 h10.2.2.2.1, Nat.le_trans h21.2.2.2.2.1 h10.2.2.2.2.1,
   Nat.le_trans h21.2.2.2.2.2 h10.2.2.2.2.2⟩

theorem FB3AR1RunSt.timeDelta_self {P : FB3AParams} (st : FB3AR1RunSt P) :
    st.timeDelta P st = 0 := by simp [FB3AR1RunSt.timeDelta]

theorem FB3AR1RunSt.timeDelta_trans {P : FB3AParams} {st₂ st₁ st₀ : FB3AR1RunSt P}
    (h21 : st₂.le st₁) (h10 : st₁.le st₀) :
    st₀.timeDelta P st₂ = st₀.timeDelta P st₁ + st₁.timeDelta P st₂ := by
  have h1 : fb3aStepGlueR1Mp * (st₀.cMp - st₂.cMp) =
      fb3aStepGlueR1Mp * (st₀.cMp - st₁.cMp) + fb3aStepGlueR1Mp * (st₁.cMp - st₂.cMp) := by
    rw [← Nat.mul_add]; congr 1; omega
  have h2 : fb3aStepGlueBh P.nIO P.nAns1 * (st₀.fuelBh - st₂.fuelBh) =
      fb3aStepGlueBh P.nIO P.nAns1 * (st₀.fuelBh - st₁.fuelBh) +
      fb3aStepGlueBh P.nIO P.nAns1 * (st₁.fuelBh - st₂.fuelBh) := by
    rw [← Nat.mul_add]; congr 1; omega
  unfold FB3AR1RunSt.timeDelta; omega

theorem FB3AR1RunSt.timeRem_eq_add_timeDelta {P : FB3AParams} {st' st : FB3AR1RunSt P}
    (h : st'.le st) : st.timeRem P = st'.timeRem P + st.timeDelta P st' := by
  have h1 : fb3aStepGlueR1Mp * st.cMp =
      fb3aStepGlueR1Mp * st'.cMp + fb3aStepGlueR1Mp * (st.cMp - st'.cMp) := by
    rw [← Nat.mul_add]; congr 1; omega
  have h2 : fb3aStepGlueBh P.nIO P.nAns1 * st.fuelBh =
      fb3aStepGlueBh P.nIO P.nAns1 * st'.fuelBh +
      fb3aStepGlueBh P.nIO P.nAns1 * (st.fuelBh - st'.fuelBh) := by
    rw [← Nat.mul_add]; congr 1; omega
  unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2 FB3AR1RunSt.timeDelta; omega

private theorem FB3AR1RunSt.decMp_le {P : FB3AParams} (st : FB3AR1RunSt P) : st.decMp.le st :=
  ⟨Nat.sub_le _ _, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem FB3AR1RunSt.timeDelta_decMp {P : FB3AParams} {st : FB3AR1RunSt P}
    (hPos : 1 ≤ st.cMp) : st.timeDelta P st.decMp = fb3aStepGlueR1Mp := by
  simp only [FB3AR1RunSt.timeDelta, FB3AR1RunSt.decMp, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have h1 : st.cMp - (st.cMp - 1) = 1 := by omega
  rw [h1, Nat.mul_one]

private theorem FB3AR1RunSt.stepBh_le {P : FB3AParams} {st : FB3AR1RunSt P}
    {snap2' : RAMSnapshot P.R₂.r} {caps' : SixCaps} {fuel' c0' c1' tH cH wH : ℕ}
    (hFuel : st.fuelBh = fuel' + 1) (hCap : caps'.2.2.2.2.2 ≤ st.caps.2.2.2.2.2) :
    (st.stepBh snap2' caps' fuel' c0' c1' tH cH wH).le st := by
  dsimp only [FB3AR1RunSt.stepBh, FB3AR1RunSt.le]
  exact ⟨le_rfl, by omega, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, hCap⟩

private theorem FB3AR1RunSt.timeDelta_stepBh {P : FB3AParams} {st : FB3AR1RunSt P}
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

/-- Bundled Bank-1 phase exit invariants shared by `fb3aR1Phase_safe` and `fb3aR1Phase_deq`. -/
structure FB3AR1Exit (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (P : FB3AParams) (S_R2 maxTime_R1 exitPC : ℕ)
    (post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop)
    (st : FB3AR1RunSt P) (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs)
    (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs)
    (st_ex : FB3AR1RunSt P) : Prop where
  hpc : c_ex.pc = exitPC
  hPost : post_R1 out_R1 ⟨c_R1_end.data, c_R1_end.touched⟩
  hFitsR1 : RAMDataFits P.w c_R1_end.data
  hFitsS2 : RAMDataFits P.w st_ex.snap2.data
  hLoop : st_ex.loopW S ℓ Pt S_R2
  hRel : st_ex.rel c_R1_end c_ex
  hOutEq : unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R1
  hOutB : bankSz P.w ≤ c_ex.data.regs regAPtr ∧
    c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w
  hTimeR1 : c_R1.time ≤ c_R1_end.time ∧ c_R1_end.time ≤ maxTime_R1
  hLe : st_ex.le st
  hTimeEx : c_ex.time ≤ c_L.time + 2 * (c_R1_end.time - c_R1.time) + st.timeDelta P st_ex + 6
  hTc : ∀ a ∈ c_ex.touched, a < 4 * bankSz P.w
  hMemLo : ∀ addr < bankSz P.w, c_ex.data.mem addr = c_L.data.mem addr
  hSlot0 : ∀ u < P.slotWords, c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
    c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)
  hPres : ∀ rg, IsR1PreservedReg P rg → c_ex.data.regs rg = c_L.data.regs rg

private theorem FB3AR1Exit.lift {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {S_R2 maxTime_R1 exitPC : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {st st' st_ex : FB3AR1RunSt P} {c_R1 c_R1' c_R1_end : RAMCfg P.R₁.r}
    {c_L c_L' c_ex : RAMCfg P.regs} {out_R1 : List Bool}
    (hEx : FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 exitPC post_R1 st' c_R1' c_L' out_R1 c_R1_end c_ex st_ex)
    (hTR : c_R1.time ≤ c_R1'.time) (hLe' : st'.le st)
    (hTL : c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) + st.timeDelta P st')
    (hML : ∀ a < bankSz P.w, c_L'.data.mem a = c_L.data.mem a)
    (hMS : ∀ u < P.slotWords, c_L'.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
      c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
    (hPr : ∀ rg, IsR1PreservedReg P rg → c_L'.data.regs rg = c_L.data.regs rg) :
    FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex :=
  ⟨hEx.hpc, hEx.hPost, hEx.hFitsR1, hEx.hFitsS2, hEx.hLoop, hEx.hRel, hEx.hOutEq, hEx.hOutB,
   ⟨Nat.le_trans hTR hEx.hTimeR1.1, hEx.hTimeR1.2⟩, FB3AR1RunSt.le_trans hEx.hLe hLe',
   by have hD := FB3AR1RunSt.timeDelta_trans (P := P) hEx.hLe hLe'
      have := hEx.hTimeR1.1; have := hEx.hTimeEx; omega,
   hEx.hTc, fun a ha => (hEx.hMemLo a ha).trans (hML a ha),
   fun u hu => (hEx.hSlot0 u hu).trans (hMS u hu),
   fun rg hP => (hEx.hPres rg hP).trans (hPr rg hP)⟩

/-- Fast 1-step Catch-C abort at `r1GameRetPC` when `regOutLen = 0` (needs no `hDstBank`!). -/
theorem r1GameRetSeg_abort_zero (P : FB3AParams) {maxTime : ℕ}
    (c : RAMCfg P.regs) (hpc : c.pc = P.r1GameRetPC)
    (hZ : c.data.regs regZero = 0) (hOL0 : c.data.regs regOutLen = 0)
    (hTime : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
      c_ab.pc = P.abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧
      c_ab.time = c.time + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGRetP, _⟩ := P.prog_segments
  unfold FB3AParams.r1GameRetSeg at hGRetP
  have hHdrP :=
    (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append
      (ProgAt.split_append (ProgAt.split_append hGRetP).1).1).1).1).1
  have hp0 : P.prog[P.r1GameRetPC]? = some (.branch (.eq regOutLen regZero) P.abortPC) := by
    simpa using hHdrP 0 (by simp)
  exact ⟨⟨P.abortPC, c.data, c.time + 1, c.queries, c.touched⟩,
    dnq_branch_eq_true c (by rw [hpc]; exact hp0) (by rw [hOL0, hZ]) hTime,
    rfl, rfl, rfl, rfl⟩

/-- Combined `unifSpec + BhGA S ℓ` → `StateT (FB3AObsState P) (OComp (keyIndSpec S))`
query implementation driving Bank-2 `R₂` observations. -/
@[expose] def fb3aObsLiftImpl {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + BhGA S ℓ) (StateT (FB3AObsState P) (OComp (keyIndSpec S))) :=
  (QueryImpl.ofLift unifSpec (OComp (keyIndSpec S))).liftTarget
      (StateT (FB3AObsState P) (OComp (keyIndSpec S))) +
    fb3aObsHandleImpl P S MP

private def fb3aObsLiftImplClamped {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + BhGA S ℓ) (StateT (FB3AObsState P) (OCAnsKI S)) :=
  (QueryImpl.ofLift unifSpec (OCAnsKI S)).liftTarget (StateT (FB3AObsState P) (OCAnsKI S)) +
    (fun gq => StateT.mk fun st =>
      SimAns (keyIndSpec S) (keyIndAnsBudget S) ((fb3aObsHandleImpl P S MP gq).run st))

private theorem fb3aObsLift_restrict_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (Y : OComp (BhGA S ℓ) α) (st : FB3AObsState P) :
    SimAns (keyIndSpec S) (keyIndAnsBudget S) ((simulateQ (fb3aObsLiftImpl P MP) Y).run st) =
    (simulateQ (fb3aObsLiftImplClamped P MP) Y).run st := by
  induction Y using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q mx ih =>
      rcases q with u | gq
      · change SimAns (keyIndSpec S) (keyIndAnsBudget S) (((fun v => (v, st)) <$>
              (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
                OComp (keyIndSpec S) _)) >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          ((fun v => (v, st)) <$> (OracleSpec.query
              (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) (.inl u) :
              OCAnsKI S _)) >>=
            fun p => (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2
        simp only [bind_map_left, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact congrArg _ (funext fun v => ih v st)
      · change SimAns (keyIndSpec S) (keyIndAnsBudget S)
            ((fb3aObsHandleImpl P S MP gq).run st >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          SimAns (keyIndSpec S) (keyIndAnsBudget S)
            ((fb3aObsHandleImpl P S MP gq).run st) >>= fun p =>
            (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2
        rw [simulateQ_bind]
        exact congrArg _ (funext fun p => ih p.1 p.2)

/-- Absorbing `none` state collapses any `fb3aObsLiftImpl` continuation to `pure false` (`DEqS`). -/
theorem fb3aObsLift_none_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (Y : OComp (BhGA S ℓ) α)
    {K_abs : α × FB3AObsState P → OCAnsKI S Bool}
    (hAbsK : ∀ a, DEqKI S (pure false) (K_abs (a, none))) :
    DEqKI S (pure false) (SimAns (keyIndSpec S) (keyIndAnsBudget S)
        ((simulateQ (fb3aObsLiftImpl P MP) Y).run none) >>= K_abs) := by
  rw [fb3aObsLift_restrict_eq]
  induction Y using OracleComp.inductionOn with
  | pure a => simpa using hAbsK a
  | query_bind q mx ih =>
      rcases q with u | gq
      · change DEqS _ (pure false) (((fun v => (v, (none : FB3AObsState P))) <$>
              (liftM (OracleSpec.query
                (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
                (.inl u)) : OracleComp _ _)) >>= fun p =>
              (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2 >>= K_abs)
        rw [bind_map_left]
        exact (fb3aDeqS_coin_const _ u false).symm.trans (DEqS.bind (DEqS.refl _) fun v => ih v)
      · change DEqS _ (pure false) (SimAns (keyIndSpec S) (keyIndAnsBudget S)
              ((fb3aObsHandleImpl P S MP gq).run none) >>= fun p =>
              (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2 >>= K_abs)
        simp only [fb3aObsHandleImpl, StateT.run_mk, simulateQ_pure, pure_bind]
        exact ih (bhDfltWF S ℓ gq)

private theorem fb3aObsLift_liftM_probComp {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (X : ProbComp α) (st : FB3AObsState P) :
    (simulateQ (fb3aObsLiftImpl P MP) (liftM X : OComp (BhGA S ℓ) α)).run st =
    (fun a => (a, st)) <$> (liftM X : OComp (keyIndSpec S) α) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n mx ih =>
      change (simulateQ (fb3aObsLiftImpl P MP)
        ((liftM ((unifSpec + BhGA S ℓ).query (.inl n)) : OComp (BhGA S ℓ) _) >>=
          fun v => (liftM (mx v) : OComp (BhGA S ℓ) α))).run st =
        (fun a => (a, st)) <$> ((liftM ((unifSpec + keyIndSpec S).query (.inl n)) :
              OComp (keyIndSpec S) _) >>=
            fun v => (liftM (mx v) : OComp (keyIndSpec S) α))
      simp only [fb3aObsLiftImpl, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
        QueryImpl.add_apply, StateT.run_monadLift, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, map_bind, bind_assoc, pure_bind]
      exact congrArg _ (funext fun v => ih v)

private theorem fb3aObsLift_simMPrim_query_inl {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (mp : (MPrimGA ℓ Pt).Domain) {α : Type}
    (k : (MPrimGA ℓ Pt).Range mp → OracleComp (unifSpec + (WBH ℓ Pt S)) α)
    (st : FB3AObsState P) :
    let ansK := keyIndAnsBudget S
    let ansB : (WKI ℓ Pt S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    SimAns (keyIndSpec S) ansK ((simulateQ (fb3aObsLiftImpl P MP)
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
          ((OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S)) (.inr (.inl mp)) :
            OracleComp (unifSpec + (WBH ℓ Pt S)) ((MPrimGA ℓ Pt).Range mp)) >>= k))).run st) =
    (simS (.inr (.inl mp)) :
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
        { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp) a }) >>=
      fun ans =>
        SimAns (keyIndSpec S) ansK ((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (k ans.1))).run st) := by
  intro ansK ansB simS
  have hQEq : SimAns (keyIndSpec S) ansK (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp))) =
      Subtype.val <$> (simS (.inr (.inl mp)) :
        OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
          { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp) a }) := by
    have h0 := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK
      (OracleSpec.query (spec := unifSpec + (WKI ℓ Pt S)) (.inr (.inl mp)) :
        OracleComp (unifSpec + (WKI ℓ Pt S)) ((MPrimGA ℓ Pt).Range mp))
    rw [simulateQ_spec_query, simulateQ_spec_query] at h0
    change SimAns (keyIndSpec S) ansK (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp))) =
      simulateQ simS (Subtype.val <$>
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S) ansB)
          (.inr (.inl mp)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S) ansB)
            { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp) a })) at h0
    rw [simulateQ_map, simulateQ_spec_query] at h0; exact h0
  rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, simulateQ_bind]
  have hLiftMp : (simulateQ (fb3aObsLiftImpl P MP)
      (simMPrimAdv ℓ Pt MP (BhGA S ℓ) (.inr (.inl mp)))).run st =
      (fun a => (a, st)) <$> simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp)) := by
    rcases mp with p | sp <;> exact fb3aObsLift_liftM_probComp P MP _ st
  rw [hLiftMp, simulateQ_map, hQEq, Functor.map_map, bind_map_left]; rfl

/-- Raw `ramExec` expansion at a `.query` instruction (without `restrictAnsAt`). -/
theorem fb3aRamExec_query_raw {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} (c : RAMCfg r)
    {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramExec (spec := spec) w p maxTime c =
      (OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a =>
        let bits := BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')
        let ws := packBits w bits
        let nw := wordsFor w (c.data.regs len)
        if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
           c.time + 1 + nw + ws.length ≤ maxTime then
          ramExec (spec := spec) w p maxTime {
              pc := c.pc + 1
              data := ⟨Function.update c.data.regs outLen bits.length,
                writeWords c.data.mem (c.data.regs outR) ws⟩
              time := c.time + 1 + nw + ws.length
              queries := c.queries + 1
              touched := c.touched ∪
                Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
        else pure none :=
  ramExec_query_raw w maxTime c hp hpre hFitsIn hDec

/-- Raw `ramExec` expansion at a `.rand` instruction (without `restrictAnsAt`). -/
theorem fb3aRamExec_rand_raw {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} (c : RAMCfg r)
    {d s : Fin r}
    (hp : p[c.pc]? = some (.rand d s))
    (hpre : c.time + 1 ≤ maxTime) (hFitS : Fits w (c.data.regs s)) :
    ramExec (spec := spec) w p maxTime c =
      (OracleSpec.query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1))) >>= fun v =>
        ramExec (spec := spec) w p maxTime
          ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ :=
  ramExec_rand_raw w maxTime c hp hpre hFitS

end PublicContracts

/-! ## §2. Stage-1 Canonical Query Predicate & Per-`MPrimGA`-Query Word Budget -/

section Stage1BufSpec

/-- Parametric Stage-1 canonical query-buffer invariant (definitionally equal to
`CliHop1Linker.hop1QBufOK` when `Pt = X25519Pt`). -/
@[expose] def fb3aStage1QBufOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ nIO rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ =>
      rawLen ≤ 1024 ∧
      ∀ (mq : (MPrimGA ℓ Pt).Domain) (rem : List Bool),
        BitCodec.decode (α := (WBH ℓ Pt S).Domain) bs = some (.inl mq, rem) →
        (BitCodec.encode mq).length ≤ 1024 ∧ mprimAnsBudget ℓ mq ≤ 2 ^ 17
  | _ =>
      rawLen ≤ nIO + 1 ∧
      ∃ bq : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode bq

/-- Every `MPrimGA` query of Stage 1 satisfying `fb3aStage1QBufOK` uses `≤ 4096` total I/O words
(`nw + ws.length ≤ 4096`) for any `w ≥ 64`. -/
theorem fb3aWordsFor_mprim_le {S : Setup} {ℓ w rawLen : ℕ} {Pt : Type} [BitCodec Pt]
    {ansB : (WKI ℓ Pt S).Domain → ℕ}
    (hw64 : 64 ≤ w) (hRaw : rawLen ≤ 1024)
    {mq : (MPrimGA ℓ Pt).Domain}
    (hMqLen : (BitCodec.encode mq).length ≤ 1024)
    (hMqAns : mprimAnsBudget ℓ mq ≤ 2 ^ 17)
    (hAnsMLe : ansB (.inl mq) ≤ mprimAnsBudget ℓ mq)
    {ans : (MPrimGA ℓ Pt).Range mq}
    (hShort : ShortAnsAt (WKI ℓ Pt S) ansB (.inl mq) ans) :
    wordsFor w rawLen + (packBits w (BitCodec.encode (⟨.inl mq, ans⟩ :
        Σ q' : (WKI ℓ Pt S).Domain, (WKI ℓ Pt S).Range q'))).length ≤ 4096 := by
  have hEncLen : (BitCodec.encode (⟨.inl mq, ans⟩ :
      Σ q' : (WKI ℓ Pt S).Domain, (WKI ℓ Pt S).Range q')).length ≤ 1 + 1024 + 2 ^ 17 := by
    have h0 : (BitCodec.encode (.inl mq : (WKI ℓ Pt S).Domain)).length =
        1 + (BitCodec.encode mq).length := by
      change (false :: BitCodec.encode mq).length = _; simp; omega
    have hS : _ ≤ (BitCodec.encode (.inl mq : (WKI ℓ Pt S).Domain)).length +
        ansB (.inl mq) := hShort
    omega
  rw [packBits_length (by omega)]
  have h1 : wordsFor w rawLen ≤ 17 := by
    have := wordsFor_mono w hRaw
    have : wordsFor w 1024 ≤ 17 := by
      simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by omega)
    omega
  have h2 : wordsFor w (EncPair (WKI ℓ Pt S) (.inl mq) ans).length ≤ 2066 := by
    have := wordsFor_mono w hEncLen
    have : wordsFor w (1 + 1024 + 2 ^ 17) ≤ 2066 := by
      simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by omega)
    omega
  omega

end Stage1BufSpec

/-! ## §3. Bank-1 Stubs, `FB3AR1Rel` Builders, & Unified Phase Engine (`fb3aR1Phase_rec`) -/

section R1PhaseSim

private theorem compileCallPtrLen_dnq (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime off : ℕ}
    {ptr len : Fin P.R₁.r}
    (hp0 : P.prog[off]? = some (.const regAPtr (bankSz P.w)))
    (hp1 : P.prog[off + 1]? = some (.copy regALen (Emb1 P.hr₁ len)))
    (hp2 : P.prog[off + 2]? = some (.branch (.eq regALen regZero) (off + 4)))
    (hp3 : P.prog[off + 3]? = some (.bin .add regAPtr regAPtr (Emb1 P.hr₁ ptr)))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (Emb1 P.hr₁ len) ≠ 0 → c.data.regs (Emb1 P.hr₁ ptr) < bankSz P.w)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ s4 : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c s4 ∧
      s4.pc = off + 4 ∧ s4.data.mem = c.data.mem ∧ s4.queries = c.queries ∧
      s4.touched = c.touched ∧ s4.time ≤ c.time + 4 ∧
      s4.data.regs regAPtr = (if c.data.regs (Emb1 P.hr₁ len) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (Emb1 P.hr₁ ptr)) ∧
      s4.data.regs regALen = c.data.regs (Emb1 P.hr₁ len) ∧
      (∀ rg : Fin P.regs, rg ≠ regAPtr → rg ≠ regALen → s4.data.regs rg = c.data.regs rg) := by
  have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hFitB : Fits P.w (bankSz P.w) := by unfold Fits; omega
  let s1 : RAMCfg P.regs :=
    ⟨off + 1, c.data.set regAPtr (bankSz P.w), c.time + 1, c.queries, c.touched⟩
  let s2 : RAMCfg P.regs :=
    ⟨off + 2, s1.data.set regALen (c.data.regs (Emb1 P.hr₁ len)),
     s1.time + 1, s1.queries, s1.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by
    simpa [s1, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitB (by omega)
  have d1 : DetNonQuery P.w P.prog maxTime s1 s2 :=
    dnq_copy s1 hp1 (by dsimp only [s1, RAMData.set]; r1_upd) (by dsimp [s1]; omega)
  have hZ2 : s2.data.regs regZero = 0 := by
    dsimp only [s2, s1, RAMData.set]; r1_upd; exact hZ
  have hAL2 : s2.data.regs regALen = c.data.regs (Emb1 P.hr₁ len) := by
    simp [s2, RAMData.set]
  by_cases hl0 : c.data.regs (Emb1 P.hr₁ len) = 0
  · refine ⟨⟨off + 4, s2.data, s2.time + 1, s2.queries, s2.touched⟩,
      d0.trans (d1.trans (dnq_branch_eq_true s2 hp2 (by rw [hAL2, hZ2, hl0])
        (by dsimp [s2, s1]; omega))),
      rfl, rfl, rfl, rfl, by dsimp [s2, s1]; omega,
      by simp only [s2, s1, RAMData.set, hl0, ↓reduceIte]; r1_upd,
      hAL2, fun rg h1 h2 => by
        simp [s2, s1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]⟩
  · have hPtrLt := hPtrFit hl0
    let s3 : RAMCfg P.regs := ⟨off + 3, s2.data, s2.time + 1, s2.queries, s2.touched⟩
    let s4 : RAMCfg P.regs :=
      ⟨off + 4, s3.data.set regAPtr (bankSz P.w + c.data.regs (Emb1 P.hr₁ ptr)),
       s3.time + 1, s3.queries, s3.touched⟩
    have d2 := dnq_branch_eq_false (w := P.w) (maxTime := maxTime) s2 hp2
      (by rw [hAL2, hZ2]; exact hl0) (by dsimp [s2, s1]; omega)
    have d3 : DetNonQuery P.w P.prog maxTime s3 s4 :=
      dnq_bin s3 hp3 (by dsimp only [s3, s2, s1, RAMData.set, RAMBinOp.eval]; r1_upd)
        (by unfold Fits; omega) (by dsimp [s3, s2, s1]; omega)
    exact ⟨s4, d0.trans (d1.trans (d2.trans d3)), rfl, rfl, rfl, rfl,
      by dsimp [s4, s3, s2, s1]; omega, by simp [s4, RAMData.set, hl0],
      by dsimp only [s4, s3, RAMData.set]; r1_upd; exact hAL2,
      fun rg h1 h2 => by
        simp [s4, s3, s2, s1, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]⟩

/-- 11-instruction `compileCallQStub` executes in `≤ 10` deterministic non-query steps. -/
theorem compileCallQStub_detNonQuery (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    {qCallPC off k pc : ℕ} {ptr len outR outLen : Fin P.R₁.r}
    (hProg : ProgAt P.prog off (compileCallQStub (r_A := P.r_A) (embStage fb3aJ0 P.hr₁)
      (bankSz P.w) (bankSz P.w) qCallPC off k (pc, ptr, len, outR, outLen)))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (Emb1 P.hr₁ len) ≠ 0 → c.data.regs (Emb1 P.hr₁ ptr) < bankSz P.w)
    (hFitK : Fits P.w k) (hTime : c.time + 10 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = qCallPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + 10 ∧
      c'.data.regs regAPtr = (if c.data.regs (Emb1 P.hr₁ len) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (Emb1 P.hr₁ ptr)) ∧
      c'.data.regs regALen = c.data.regs (Emb1 P.hr₁ len) ∧
      c'.data.regs regAOut = (if c.data.regs (Emb1 P.hr₁ outR) < bankSz P.w
         then bankSz P.w + c.data.regs (Emb1 P.hr₁ outR) else bankSz P.w) ∧
      c'.data.regs regRetIdx = k ∧
      ∀ rg : Fin P.regs, rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hFitB : Fits P.w (bankSz P.w) := by unfold Fits; omega
  have hp : ∀ (i : ℕ) (hi : i < 11), P.prog[off + i]? = some ((compileCallQStub (r_A := P.r_A)
      (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w) qCallPC off k
      (pc, ptr, len, outR, outLen))[i]'(by simp [compileCallQStub]; exact hi)) :=
    fun i hi => hProg i (by simp [compileCallQStub]; exact hi)
  obtain ⟨s4, dP1, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    compileCallPtrLen_dnq P G (maxTime := maxTime)
      (by simpa [compileCallQStub] using hp 0 (by decide))
      (by simpa [compileCallQStub] using hp 1 (by decide))
      (by simpa [compileCallQStub] using hp 2 (by decide))
      (by simpa [compileCallQStub] using hp 3 (by decide)) c hpc hZ hPtrFit (by omega)
  let s5 : RAMCfg P.regs :=
    ⟨off + 5, s4.data.set regAOut (bankSz P.w), s4.time + 1, s4.queries, s4.touched⟩
  let s6 : RAMCfg P.regs :=
    ⟨off + 6, s5.data.set regTmp1 (bankSz P.w), s5.time + 1, s5.queries, s5.touched⟩
  have d4 : DetNonQuery P.w P.prog maxTime s4 s5 := by
    simpa [s5, hpc4] using dnq_const s4 (by rw [hpc4]; exact hp 4 (by decide)) hFitB (by omega)
  have d5 : DetNonQuery P.w P.prog maxTime s5 s6 :=
    dnq_const s5 (hp 5 (by decide)) hFitB (by dsimp [s5]; omega)
  have hOut6 : s6.data.regs (Emb1 P.hr₁ outR) = c.data.regs (Emb1 P.hr₁ outR) := by
    dsimp only [s6, s5, RAMData.set]; r1_upd
    exact hFr4 (Emb1 P.hr₁ outR) (by r1_ne) (by r1_ne)
  have hT1_6 : s6.data.regs regTmp1 = bankSz P.w := by simp [s6, RAMData.set]
  have hP2 : ∃ s9 : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime s6 s9 ∧ s9.pc = off + 9 ∧ s9.data.mem = c.data.mem ∧
      s9.queries = c.queries ∧ s9.touched = c.touched ∧ s9.time ≤ c.time + 8 ∧
      s9.data.regs regAPtr = s4.data.regs regAPtr ∧ s9.data.regs regALen = s4.data.regs regALen ∧
      s9.data.regs regAOut = (if c.data.regs (Emb1 P.hr₁ outR) < bankSz P.w
        then bankSz P.w + c.data.regs (Emb1 P.hr₁ outR) else bankSz P.w) ∧
      (∀ rg : Fin P.regs, rg ∉ ([regAPtr, regALen, regAOut, regTmp1] : List _) →
        s9.data.regs rg = c.data.regs rg) := by
    by_cases hOutLt : c.data.regs (Emb1 P.hr₁ outR) < bankSz P.w
    · let s8 : RAMCfg P.regs := ⟨off + 8, s6.data, s6.time + 1, s6.queries, s6.touched⟩
      let s9 : RAMCfg P.regs :=
        ⟨off + 9, s8.data.set regAOut (bankSz P.w + c.data.regs (Emb1 P.hr₁ outR)),
         s8.time + 1, s8.queries, s8.touched⟩
      have d6 := dnq_branch_lt_true (w := P.w) (maxTime := maxTime) s6 (hp 6 (by decide))
        (by rw [hOut6, hT1_6]; exact hOutLt) (by dsimp [s6, s5]; omega)
      have d8 : DetNonQuery P.w P.prog maxTime s8 s9 :=
        dnq_bin s8 (hp 8 (by decide))
          (by dsimp only [s8, RAMBinOp.eval]; rw [hOut6]; dsimp only [s6, s5, RAMData.set]; r1_upd)
          (by unfold Fits; omega) (by dsimp [s8, s6, s5]; omega)
      exact ⟨s9, d6.trans d8, rfl, hmem4, hq4, htc4, by dsimp [s9, s8, s6, s5]; omega,
        by dsimp only [s9, s8, s6, s5, RAMData.set]; r1_upd,
        by dsimp only [s9, s8, s6, s5, RAMData.set]; r1_upd,
        by simp [s9, RAMData.set, hOutLt], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [s9, s8, s6, s5, RAMData.set, Function.update_of_ne hrg.2.2.1,
            Function.update_of_ne hrg.2.2.2, hFr4 rg hrg.1 hrg.2.1]⟩
    · let s7 : RAMCfg P.regs := ⟨off + 7, s6.data, s6.time + 1, s6.queries, s6.touched⟩
      exact ⟨⟨off + 9, s7.data, s7.time + 1, s7.queries, s7.touched⟩,
        (dnq_branch_lt_false s6 (hp 6 (by decide)) (by rw [hOut6, hT1_6]; exact hOutLt)
          (by dsimp [s6, s5]; omega)).trans
          (dnq_jump s7 (hp 7 (by decide)) (by dsimp [s7, s6, s5]; omega)),
        rfl, hmem4, hq4, htc4, by dsimp [s7, s6, s5]; omega,
        by dsimp only [s7, s6, s5, RAMData.set]; r1_upd,
        by dsimp only [s7, s6, s5, RAMData.set]; r1_upd,
        by simp only [s7, s6, s5, RAMData.set, hOutLt, ↓reduceIte]; r1_upd,
        fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [s7, s6, s5, RAMData.set, Function.update_of_ne hrg.2.2.2,
            Function.update_of_ne hrg.2.2.1, hFr4 rg hrg.1 hrg.2.1]⟩
  obtain ⟨s9, dP2, hpc9, hmem9, hq9, htc9, ht9, hAP9, hAL9, hAO9, hFr9⟩ := hP2
  let s10 : RAMCfg P.regs :=
    ⟨off + 10, s9.data.set regRetIdx k, s9.time + 1, s9.queries, s9.touched⟩
  have d9 : DetNonQuery P.w P.prog maxTime s9 s10 := by
    simpa [s10, hpc9] using dnq_const s9 (by rw [hpc9]; exact hp 9 (by decide)) hFitK (by omega)
  have d10 := dnq_jump (w := P.w) (maxTime := maxTime) s10 (hp 10 (by decide)) (by dsimp [s10]; omega)
  exact ⟨_, dP1.trans (d4.trans (d5.trans (dP2.trans (d9.trans d10)))),
    rfl, hmem9, hq9, htc9, by dsimp [s10]; omega,
    by dsimp only [s10, RAMData.set]; r1_upd; rw [hAP9, hAP4],
    by dsimp only [s10, RAMData.set]; r1_upd; rw [hAL9, hAL4],
    by dsimp only [s10, RAMData.set]; r1_upd; exact hAO9,
    by simp [s10, RAMData.set], fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [s10, RAMData.set, Function.update_of_ne hrg.2.2.2.2]
      exact hFr9 rg (by simp [hrg])⟩

/-- 5-instruction `compileCallHStub` executes in `≤ 5` deterministic non-query steps. -/
theorem compileCallHStub_detNonQuery (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    {exitPC off pc : ℕ} {ptr len : Fin P.R₁.r}
    (hProg : ProgAt P.prog off (compileCallHStub (r_A := P.r_A) (embStage fb3aJ0 P.hr₁)
      (bankSz P.w) exitPC off (pc, ptr, len)))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (Emb1 P.hr₁ len) ≠ 0 → c.data.regs (Emb1 P.hr₁ ptr) < bankSz P.w)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = exitPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + 5 ∧
      c'.data.regs regAPtr = (if c.data.regs (Emb1 P.hr₁ len) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (Emb1 P.hr₁ ptr)) ∧
      c'.data.regs regALen = c.data.regs (Emb1 P.hr₁ len) ∧
      ∀ rg : Fin P.regs, rg ≠ regAPtr → rg ≠ regALen → c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ (i : ℕ) (hi : i < 5), P.prog[off + i]? = some ((compileCallHStub (r_A := P.r_A)
      (embStage fb3aJ0 P.hr₁) (bankSz P.w) exitPC off (pc, ptr, len))[i]'(by simp [compileCallHStub]; exact hi)) :=
    fun i hi => hProg i (by simp [compileCallHStub]; exact hi)
  obtain ⟨s4, d4, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    compileCallPtrLen_dnq P G (maxTime := maxTime)
      (by simpa [compileCallHStub] using hp 0 (by decide))
      (by simpa [compileCallHStub] using hp 1 (by decide))
      (by simpa [compileCallHStub] using hp 2 (by decide))
      (by simpa [compileCallHStub] using hp 3 (by decide)) c hpc hZ hPtrFit (by omega)
  exact ⟨⟨exitPC, s4.data, s4.time + 1, s4.queries, s4.touched⟩,
    d4.trans (dnq_jump s4 (by rw [hpc4]; exact hp 4 (by decide)) (by omega)),
    rfl, hmem4, hq4, htc4, by dsimp; omega, hAP4, hAL4, hFr4⟩

private theorem isR1PreservedReg_ne_of_val (P : FB3AParams) {rg x : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (hx : x.val < 23 ∨ (40 ≤ x.val ∧ x.val < 2198)) : rg ≠ x := by
  intro heq; subst heq
  rcases hP with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
  all_goals (try (have := j.isLt))
  all_goals simp only [regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sFuel1, fb3aJ0,
    rChain, fR, fA, Fin.val_mk] at hx
  all_goals omega

private theorem isR1PreservedReg_ne_low (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (x : Fin P.regs) (hx : x.val < 23) : rg ≠ x :=
  isR1PreservedReg_ne_of_val P hP (Or.inl hx)

private theorem isR1PreservedReg_ne_embR1 (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (d : Fin P.R₁.r) : rg ≠ Emb1 P.hr₁ d :=
  isR1PreservedReg_ne_of_val P hP
    (Or.inr ⟨by fb3aR1_reg_val, by have := d.isLt; have := P.hr₁; fb3aR1_reg_val⟩)

theorem isR1PreservedReg_disj (P : FB3AParams) {rg : Fin P.regs} (h : IsR1PreservedReg P rg) :
    rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ rg ≠ regTmp3 ∧ rg ≠ regCur ∧ rg ≠ regSrcB ∧
    rg ≠ regAPtr ∧ rg ≠ regALen ∧ rg ≠ regAOut ∧ rg ≠ regRetIdx ∧
    rg ≠ regOutPtr ∧ rg ≠ regOutLen ∧ rg ≠ regHubCaller hrChain ∧
    rg ≠ sSavePh fb3aJ0 ∧ rg ≠ fbCapR1Mp ∧
    (∀ i : Fin P.R₁.r, rg ≠ Emb1 P.hr₁ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i => isR1PreservedReg_ne_embR1 P h i⟩
  all_goals exact isR1PreservedReg_ne_of_val P h (by fb3aR1_reg_val)

private theorem embR1_ne_of_val (P : FB3AParams) {x : Fin P.regs} (hx : x.val < 150) (d : Fin P.R₁.r) :
    x ≠ Emb1 P.hr₁ d := by r1_ne

private abbrev r1QueryNext {r : ℕ} (w : ℕ) (c : RAMCfg r) (ptr len outR outLen : Fin r)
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

private def FB3AR1Frame (P : FB3AParams) (c_L c_n : RAMCfg P.regs) : Prop :=
  c_n.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) ∧
  (∀ addr < bankSz P.w, c_n.data.mem addr = c_L.data.mem addr) ∧
  (∀ u < P.slotWords, c_n.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
    c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
  (∀ rg, IsR1PreservedReg P rg → c_n.data.regs rg = c_L.data.regs rg)

private abbrev FB3AR1Rel.capR1 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.1
private abbrev FB3AR1Rel.embR2 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev FB3AR1Rel.memR2 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev FB3AR1Rel.embR1 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev FB3AR1Rel.memR1 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem FB3AR1Rel.of_low_c1 {P : FB3AParams} {c_R1_mp c_R1_mp' : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 c_R1' : RAMCfg P.R₁.r} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (hKeep : ∀ rg : Fin P.regs,
      (rg.val ∈ ([0, 1, 2, 4, 46, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ) ∨ 406 ≤ rg.val) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFits' : RAMDataFits P.w c_L'.data) (hCap1' : c_L'.data.regs fbCapR1Mp = c_R1_mp')
    (hMem2' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hEmb1' : ∀ i : Fin P.R₁.r, c_L'.data.regs (Emb1 P.hr₁ i) = c_R1'.data.regs i)
    (hMem1' : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = c_R1'.data.mem u) :
    FB3AR1Rel P c_R1_mp' snap2 caps fuel_bh c0 c1 c_R1' c_L' :=
  ⟨fb3aSysInv_of_keep hRel.1 fun rg hrg =>
      hKeep rg (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg ⊢; omega)),
    hFits', hCap1',
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i => (hKeep _ (Or.inr (by fb3aR1_reg_val))).trans (hRel.embR2 i),
    hMem2', hEmb1', hMem1'⟩

private theorem FB3AR1Rel.of_low {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 c_R1' : RAMCfg P.R₁.r} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (hKeep : ∀ rg : Fin P.regs,
      (rg.val ∈ ([0, 1, 2, 4, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ) ∨ 406 ≤ rg.val) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFits' : RAMDataFits P.w c_L'.data)
    (hMem2' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hEmb1' : ∀ i : Fin P.R₁.r, c_L'.data.regs (Emb1 P.hr₁ i) = c_R1'.data.regs i)
    (hMem1' : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = c_R1'.data.mem u) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' :=
  hRel.of_low_c1 (fun rg hrg => hKeep rg (by
      rcases hrg with h | h
      · left; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega
      · exact Or.inr h))
    hFits' ((hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.capR1) hMem2' hEmb1' hMem1'

private theorem FB3AR1Rel.of_frame {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 c_R1' : RAMCfg P.R₁.r} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) (W : List (Fin P.regs))
    (hFr : ∀ rg : Fin P.regs, rg ∉ W → c_L'.data.regs rg = c_L.data.regs rg)
    (hDisj : ∀ r ∈ W, r.val ∉ ([0, 1, 2, 4, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ) ∧
      r.val < 150)
    (hFits' : RAMDataFits P.w c_L'.data)
    (hR1' : ∀ i : Fin P.R₁.r, c_R1'.data.regs i = c_R1.data.regs i)
    (hMem2' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hMem1' : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = c_R1'.data.mem u) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' :=
  hRel.of_low (fun rg hrg => hFr rg fun hm => by
      have ⟨h1, h2⟩ := hDisj rg hm; rcases hrg with h | h; exact h1 h; omega)
    hFits' hMem2'
    (fun i => (hFr _ fun hm => by
      have h1 := (hDisj _ hm).2
      have h2 : 150 ≤ (fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ i)).val := by fb3aR1_reg_val
      omega).trans ((hRel.embR1 i).trans (hR1' i).symm))
    hMem1'

theorem FB3AR1Rel.set_embR1 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (d : Fin P.R₁.r) {v : ℕ} (hv : Fits P.w v)
    (c_R1' : RAMCfg P.R₁.r) (c_L' : RAMCfg P.regs)
    (hdR : c_R1'.data = c_R1.data.set d v)
    (hdL : c_L'.data = c_L.data.set (Emb1 P.hr₁ d) v) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' :=
  hRel.of_low (fun rg hrg => by
      have hRg : rg.val < 150 ∨ 406 ≤ rg.val := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; omega
      have := d.isLt; have := P.hr₁
      rw [hdL]; dsimp only [RAMData.set]; r1_upd)
    ⟨fun rg => by
      rw [hdL]; dsimp only [RAMData.set]
      by_cases h : rg = Emb1 P.hr₁ d
      · subst h; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne h]; exact hRel.2.1.1 rg,
     by rw [hdL]; exact hRel.2.1.2⟩
    (fun u hu => by rw [hdL]; exact hRel.memR2 u hu)
    (fun i => by
      rw [hdR, hdL]; dsimp only [RAMData.set]
      by_cases hEq : i = d
      · subst hEq; simp
      · rw [Function.update_of_ne (fun h => hEq (embStage_injective fb3aJ0 P.hr₁ (fR_injective h))),
            Function.update_of_ne hEq]
        exact hRel.embR1 i)
    (fun u hu => by rw [hdR, hdL]; exact hRel.memR1 u hu)

private theorem r1_binTree_disp (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (p_R1 : RAMProgram P.R₁.r) (basePC maxTime_L k pc_R1 : ℕ) (ptr len outR outLen : Fin P.R₁.r)
    (hLen40 : p_R1.length < 2 ^ 40)
    (hk : k < (advQuerySitesAux 0 p_R1).length)
    (hSite : (advQuerySitesAux 0 p_R1)[k]'hk = (pc_R1, ptr, len, outR, outLen))
    (hDispP : ProgAt P.prog (relocCallDispPC2 basePC p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p_R1).length) 0
        (relocCallDispPC2 basePC p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1 (advQuerySitesAux 0 p_R1))))
    (c_in : RAMCfg P.regs) (hpc : c_in.pc = relocCallDispPC2 basePC p_R1)
    (hRet : c_in.data.regs regRetIdx = k) (hTime : c_in.time + 82 ≤ maxTime_L) :
    ∃ c_n : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime_L c_in c_n ∧
      c_n.pc = basePC + callOff2 p_R1 (pc_R1 + 1) ∧
      c_n.data.mem = c_in.data.mem ∧ c_n.touched = c_in.touched ∧ c_n.time ≤ c_in.time + 82 ∧
      c_n.data.regs (Emb1 P.hr₁ outLen) = c_in.data.regs regOutLen ∧
      ∀ rg : Fin P.regs, rg ≠ Emb1 P.hr₁ outLen → rg ≠ regTmp1 →
        c_n.data.regs rg = c_in.data.regs rg := by
  have hwLo := G.hw_lo
  have hSitesLen : (advQuerySitesAux 0 p_R1).length ≤ p_R1.length := advQuerySitesAux_length_le 0 p_R1
  have hPow40 : 2 ^ 40 < 2 ^ P.w := by bound_solve
  have hFuel40 : advDispFuel (advQuerySitesAux 0 p_R1).length ≤ 40 :=
    advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt hSitesLen hLen40)
  let leaves := callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1 (advQuerySitesAux 0 p_R1)
  have hLeavesLen : leaves.length = (advQuerySitesAux 0 p_R1).length :=
    by simp [leaves, callDispLeaves2]
  have hkLeaves : k < leaves.length := hLeavesLen ▸ hk
  have hLeafEq : leaves[k]'hkLeaves =
      (Emb1 P.hr₁ outLen, basePC + callOff2 p_R1 (pc_R1 + 1)) := by
    simp only [leaves, callDispLeaves2, List.getElem_map, hSite]
  obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
    binTreeAux_detNonQuery (w := P.w) (maxTime := maxTime_L) regRetIdx regTmp1 regOutLen
      ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
      (advDispFuel (advQuerySitesAux 0 p_R1).length) 0
      (relocCallDispPC2 basePC p_R1) leaves k hkLeaves
      (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _)
      (by unfold Fits; rw [Nat.zero_add, hLeavesLen]; omega)
      hDispP c_in hpc (by rw [hRet]; omega) (by omega)
  rw [hLeafEq] at hpcN hOutN hFrN
  have hNeT1 : fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ outLen) ≠ regTmp1 :=
    (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) outLen).symm
  exact ⟨c_n, dBin, hpcN, hmemN, htcN, by omega, by simpa only [hNeT1, ↓reduceIte] using hOutN, hFrN⟩

private theorem r1_out_bank_bounds {w outVal : ℕ} {bits : List Bool}
    (hw : 0 < w) (hbPos : 1 ≤ bits.length)
    (hMemOutR : ∀ x ∈ Finset.Ico outVal (outVal + (packBits w bits).length), x < bankSz w) :
    outVal < bankSz w ∧ outVal + (packBits w bits).length ≤ bankSz w := by
  have hWsPos : 1 ≤ (packBits w bits).length := by
    rw [packBits_length hw]; exact r1_wordsFor_pos hw (by omega)
  exact ⟨hMemOutR outVal (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), by
    have := hMemOutR (outVal + (packBits w bits).length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    omega⟩

private theorem r1_tc_sub {P : FB3AParams} {c_L : RAMCfg P.regs}
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    {t : Finset ℕ} (ht : t ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w)) :
    ∀ a ∈ t, a < 4 * bankSz P.w := fun a ha => by
  rcases Finset.mem_union.1 (ht ha) with h0 | h1
  · exact hTcL a h0
  · rw [Finset.mem_Ico] at h1; omega

/-- Shared `r1GameRetSeg → binTreeAux` return step for non-empty `out_R` from Bank-2 `R₂`. -/
private theorem r1_gameRet_return {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 maxTime_L : ℕ}
    (env : FB3AR1Env S ℓ Pt P G S_R2) (U : FB3AR1CallUnit P)
    {st : FB3AR1RunSt P} {fuel' c0' c1' tH cH wH k : ℕ} {caps_ex : SixCaps}
    {ptr len outR outLen : Fin P.R₁.r}
    {c_R1 : RAMCfg P.R₁.r} {c_R_end : RAMCfg P.R₂.r} {c_L c_g c_h0 c_ex : RAMCfg P.regs}
    (gq : (BhGA S ℓ).Domain) (ans : (BhGA S ℓ).Range gq) (out_R : List Bool)
    (hk : k < (advQuerySitesAux 0 U.p_R1).length)
    (hSite : (advQuerySitesAux 0 U.p_R1)[k]'hk = (c_R1.pc, ptr, len, outR, outLen))
    (hDispP : ProgAt P.prog (relocCallDispPC2 U.basePC U.p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 U.p_R1).length) 0
        (relocCallDispPC2 U.basePC U.p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) U.basePC U.p_R1 (advQuerySitesAux 0 U.p_R1))))
    (hGqLen : (BitCodec.encode gq).length ≤ P.nIO)
    (hOutNe : out_R ≠ []) (hOutLenLe : out_R.length ≤ P.nAns1)
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
      BitCodec.encode gq ++ out_R)
    (hRelG : st.rel c_R1 c_g) (hFrG : FB3AR1Frame P c_L c_g)
    (hRetG : c_g.data.regs regRetIdx = k) (hPhG : c_g.data.regs (sSavePh fb3aJ0) = U.phIdx)
    (hAOEq : c_g.data.regs regAOut = bankSz P.w + c_R1.data.regs outR)
    (hOutRLt : c_R1.data.regs outR < bankSz P.w)
    (hMemOutR : ∀ x ∈ Finset.Ico (c_R1.data.regs outR)
      (c_R1.data.regs outR + (packBits P.w (true :: (BitCodec.encode gq ++ out_R))).length), x < bankSz P.w)
    (hDstB : bankSz P.w ≤ c_g.data.regs regAOut ∧
      c_g.data.regs regAOut + wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) ≤ 2 * bankSz P.w)
    (hSO : c_h0.data.regs (sSaveOut fb3aJ0) = c_g.data.regs regAOut)
    (hSR : c_h0.data.regs (sSaveRet fb3aJ0) = c_g.data.regs regRetIdx)
    (hSQL : c_h0.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length)
    (hF' : c_h0.data.regs fbBhTot = fuel') (hC0' : c_h0.data.regs fbKindCnt0 = c0')
    (hC1' : c_h0.data.regs fbKindCnt1 = c1')
    (hSlot1 : unpackWords P.w c_h0.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq).length =
      BitCodec.encode gq)
    (hMemLoH0 : ∀ addr < 2 * bankSz P.w, c_h0.data.mem addr = c_g.data.mem addr)
    (hMemAdvH0 : ∀ u < P.slotWords,
      c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords + u) = c_g.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
    (hFrH0 : ∀ rg : Fin P.regs,
      rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, fbBhTot, fbKindCnt0, fbKindCnt1,
        regOutPtr, regOutLen, regStage, regPaused, regSrcB, regBank, regCur, regTmp1, regTmp2,
        regTmp3] : List _) → c_h0.data.regs rg = c_g.data.regs rg)
    (hpcEx : c_ex.pc = P.r1GameRetPC) (hRelEx : FB3AR2Rel P caps_ex c_R_end c_ex)
    (hOutEq : unpackWords P.w c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen) = out_R)
    (hOutB : 2 * bankSz P.w ≤ c_ex.data.regs regOutPtr ∧
      c_ex.data.regs regOutPtr + wordsFor P.w (c_ex.data.regs regOutLen) ≤ 3 * bankSz P.w)
    (hTcEx : ∀ a ∈ c_ex.touched, a < 4 * bankSz P.w)
    (hMemOutEx : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
      c_ex.data.mem addr = c_h0.data.mem addr)
    (hPresEx : ∀ rg, IsR2PreservedReg P rg → c_ex.data.regs rg = c_h0.data.regs rg)
    (htEx : c_ex.time + (22 * ((BitCodec.encode gq).length + out_R.length) + 39) + 82 ≤ maxTime_L) :
    let bits := BitCodec.encode (⟨.inr gq, ans⟩ :
      Σ q' : (WBH ℓ Pt S).Domain, (WBH ℓ Pt S).Range q')
    let c_R1' := r1QueryNext P.w c_R1 ptr len outR outLen bits
    let st' := st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH
    ∃ c_n : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime_L c_ex c_n ∧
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
    (hPresEx _ (by r2_pres)).trans ((hFrH0 _ (by r1_nmem)).trans hPhG)
  have hSOEx : c_ex.data.regs (sSaveOut fb3aJ0) = c_g.data.regs regAOut :=
    (hPresEx _ (by r2_pres)).trans hSO
  have hSREx : c_ex.data.regs (sSaveRet fb3aJ0) = c_g.data.regs regRetIdx :=
    (hPresEx _ (by r2_pres)).trans hSR
  have hSQLEx : c_ex.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length :=
    (hPresEx _ (by r2_pres)).trans hSQL
  have hSlot1Ex : unpackWords P.w c_ex.data.mem (fb3aR1QSlot P.w P.slotWords)
      (c_ex.data.regs (sSaveQLen fb3aJ0)) = BitCodec.encode gq := by
    rw [hSQLEx]
    exact (unpackWords_congr P.w (fb3aR1QSlot P.w P.slotWords) _ fun j _ =>
      hMemOutEx _ (Or.inr (by unfold fb3aR1QSlot fb3aSlot; omega))).trans hSlot1
  have hRet := r1GameRetSeg_det P G (maxTime := maxTime_L) c_ex (BitCodec.encode gq) U.phIdx U.hPh
    hpcEx hRelEx.1 hRelEx.2.1 hPhEx hSlot1Ex hOutB (by rw [hSOEx, hSQLEx, hOLeq]; exact hDstB)
    (by rw [hSQLEx]; have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega); omega)
    (by rw [hSQLEx, hOLeq]; have := wordsFor_mono P.w (show (BitCodec.encode gq).length + out_R.length ≤ P.nIO + P.nAns1 by omega); omega)
    (by rw [hSQLEx, hOLeq]; unfold Fits; omega) (by rw [hSQLEx, hOLeq]; omega)
  have hNotAbort : ¬ (c_ex.data.regs regOutLen = 0 ∨ min P.nAns1 (2 ^ P.w - 1) < c_ex.data.regs regOutLen) := by
    rw [hOLeq]; rintro (h0 | hGt); exact hOutNe (List.eq_nil_of_length_eq_zero h0); omega
  simp only [hNotAbort, ↓reduceIte] at hRet
  obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hOLDisp, hMemDisp, hFrDisp, _,
    hTcDisp, htDisp⟩ := hRet
  rw [hOutEq] at hOLDisp hMemDisp; rw [hSQLEx, hOLeq] at htDisp
  obtain ⟨c_n, dBin, hpcN, hmemN, htcN, htN, hOutN, hFrN⟩ :=
    r1_binTree_disp P G U.p_R1 U.basePC maxTime_L k c_R1.pc ptr len outR outLen U.hLen40 hk hSite
      hDispP c_disp (hpcDisp.trans U.hDispTgt) (hRetDisp.trans (hSREx.trans hRetG)) (by omega)
  have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ :
      Σ q' : (WBH ℓ Pt S).Domain, (WBH ℓ Pt S).Range q') =
      true :: (BitCodec.encode gq ++ out_R) := by
    change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _; rw [hEnc]
  have hKeepD : ∀ rg : Fin P.regs, (rg.val ≠ 16 ∧ (rg.val < 150 ∨ 406 ≤ rg.val)) →
      c_n.data.regs rg = c_disp.data.regs rg :=
    fun rg _ => hFrN rg (r1_ne_of_val (by have := outLen.isLt; have := P.hr₁; fb3aR1_reg_val)) (by r1_ne)
  have hDispPresH0 : ∀ rg : Fin P.regs, IsR2PreservedReg P rg → rg.val ≥ 23 →
      c_disp.data.regs rg = c_h0.data.regs rg :=
    fun rg hP2 _ => (hFrDisp rg (by r1_nmem)).trans (hPresEx rg hP2)
  have hPackLen : (packBits P.w (true :: (BitCodec.encode gq ++ out_R))).length =
      wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
    rw [packBits_length (by omega)]; simp [Nat.add_comm]
  have hWriteOut : ∀ addr, (addr < bankSz P.w ∨ 2 * bankSz P.w ≤ addr) →
      writeWords c_ex.data.mem (c_ex.data.regs (sSaveOut fb3aJ0))
        (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) addr = c_ex.data.mem addr :=
    fun addr hOut => by
      rw [hSOEx]; exact writeWords_out _ _ _ _ (by rw [hPackLen]; rcases hOut with h | h <;> omega)
  have hRelN : (st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH).rel
      (r1QueryNext P.w c_R1 ptr len outR outLen (BitCodec.encode (⟨.inr gq, ans⟩ :
        Σ q' : (WBH ℓ Pt S).Domain, (WBH ℓ Pt S).Range q'))) c_n :=
    ⟨fb3aSysInv_of_keep hSysDisp fun rg hrg =>
        hKeepD rg ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; omega,
          Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; omega)⟩,
      dBin.preserves_ramDataFits hFitsDisp,
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans
        ((hDispPresH0 _ (by r2_pres) (by fb3aR1_reg_val)).trans ((hFrH0 _ (by r1_nmem)).trans hRelG.capR1)),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hFrDisp _ (by r1_nmem)).trans hRelEx.2.2.2.1),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hFrDisp _ (by r1_nmem)).trans hRelEx.2.2.2.2.1),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hFrDisp _ (by r1_nmem)).trans hRelEx.2.2.2.2.2.1),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hFrDisp _ (by r1_nmem)).trans hRelEx.2.2.2.2.2.2.1),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hFrDisp _ (by r1_nmem)).trans hRelEx.2.2.2.2.2.2.2.1),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hFrDisp _ (by r1_nmem)).trans hRelEx.2.2.2.2.2.2.2.2.1),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hDispPresH0 _ (by r2_pres) (by fb3aR1_reg_val)).trans hF'),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hDispPresH0 _ (by r2_pres) (by fb3aR1_reg_val)).trans hC0'),
      (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans ((hDispPresH0 _ (by r2_pres) (by fb3aR1_reg_val)).trans hC1'),
      fun i => (hKeepD _ ⟨by fb3aR1_reg_val, Or.inr (by fb3aR1_reg_val)⟩).trans ((hFrDisp _ (by r1_nmem)).trans (hRelEx.2.2.2.2.2.2.2.2.2.1 i)),
      fun u hu => by
        rw [hmemN, hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)), hWriteOut _ (Or.inr (by omega))]
        exact hRelEx.2.2.2.2.2.2.2.2.2.2 u hu,
      fun i => by
        dsimp only [r1QueryNext]; by_cases hEq : i = outLen
        · subst hEq; rw [Function.update_self, hOutN, hOLDisp, hBitsEq]
        · rw [Function.update_of_ne hEq]
          exact (hFrN _ (fun h => hEq (embStage_injective fb3aJ0 P.hr₁ (fR_injective h)))
            (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) i).symm).trans
            ((hDispPresH0 _ (by r2_pres) (by fb3aR1_reg_val)).trans ((hFrH0 _ (by r1_nmem)).trans (hRelG.embR1 i))),
      fun u hu => by
        dsimp only [r1QueryNext]; rw [hmemN, hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)), hSOEx, hBitsEq]
        have hMemG1 : writeWords c_ex.data.mem (c_g.data.regs regAOut) (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) (bankSz P.w + u) =
            writeWords c_g.data.mem (c_R1.data.regs outR + bankSz P.w) (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) (bankSz P.w + u) := by
          rw [hAOEq, show bankSz P.w + c_R1.data.regs outR = c_R1.data.regs outR + bankSz P.w by omega]
          unfold writeWords; split_ifs with hIn
          · rfl
          · exact (hMemOutEx _ (Or.inl (by omega))).trans (hMemLoH0 _ (by omega))
        rw [hMemG1]
        simpa [hOutRLt] using (writeWords_bank_eq (outR := c_R1.data.regs outR) hRelG.memR1 hMemOutR).1 u hu⟩
  exact ⟨c_n, dRet.trans dBin, hpcN, hRelN, fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hTcEx a) id, by omega,
    fun addr haddr => by
      rw [hmemN, hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)), hWriteOut _ (Or.inl haddr),
          hMemOutEx _ (Or.inl (by omega)), hMemLoH0 _ (by omega), hFrG.2.1 addr haddr],
    fun u hu => by
      rw [hmemN, hMemDisp _ (Or.inl (by unfold fb3aAdvQSlot fb3aR1AnsSlot fb3aSlot; omega)),
          hWriteOut _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega)),
          hMemOutEx _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega)), hMemAdvH0 u hu, hFrG.2.2.1 u hu],
    fun rg hP => (hFrN rg (isR1PreservedReg_ne_embR1 P hP outLen)
      (isR1PreservedReg_ne_low P hP regTmp1 (by fb3aR1_reg_val))).trans
      ((show c_disp.data.regs rg = c_g.data.regs rg by
          rcases hP with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ <;>
            exact (hDispPresH0 _ (by r2_pres) (by fb3aR1_reg_val)).trans (hFrH0 _ (by r1_nmem))).trans
        (hFrG.2.2.2 rg hP))⟩

/-- Polymorphic hook table for the unified Bank-1 phase induction engine `fb3aR1Phase_rec`. -/
private structure R1RecHooks {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (S_R2 : ℕ)
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (U : FB3AR1CallUnit P) (maxTime_R1 maxTime_L : ℕ)
    (post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop) where
  Goal : FB3AR1RunSt P → RAMCfg P.R₁.r → RAMCfg P.regs → Prop
  onDet : ∀ {st : FB3AR1RunSt P} {c_R1 c_R1' : RAMCfg P.R₁.r} {c_L c_L' : RAMCfg P.regs},
    ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1 =
      ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1' →
    DetNonQuery P.w P.prog maxTime_L c_L c_L' →
    c_R1.time ≤ c_R1'.time → c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) →
    FB3AR1Frame P c_L c_L' → Goal st c_R1' c_L' → Goal st c_R1 c_L
  onRand : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs} (d s : Fin P.R₁.r)
    (nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r)
    (nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs),
    P.prog[c_L.pc]? = some (.rand (Emb1 P.hr₁ d) (Emb1 P.hr₁ s)) →
    c_L.data.regs (Emb1 P.hr₁ s) = c_R1.data.regs s →
    Fits P.w (c_R1.data.regs s) → c_L.time + 1 ≤ maxTime_L →
    (∀ v, nextL v = ⟨c_L.pc + 1, c_L.data.set (Emb1 P.hr₁ d) v.val,
      c_L.time + 1, c_L.queries, c_L.touched⟩) →
    ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1 =
      ((liftM (OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S)) (.inl (c_R1.data.regs s))) :
        OracleComp _ _) >>= fun v =>
        ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 (nextR1 v)) →
    SimAns (WKI ℓ Pt S) ansB (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_L) =
      ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S) ansB)
        (.inl (c_R1.data.regs s))) : OracleComp _ _) >>= fun v =>
        SimAns (WKI ℓ Pt S) ansB
          (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L (nextL v))) →
    (∀ v, c_R1.time ≤ (nextR1 v).time ∧ (nextL v).time ≤ c_L.time + 2 * ((nextR1 v).time - c_R1.time) ∧
      FB3AR1Frame P c_L (nextL v) ∧ Goal st (nextR1 v) (nextL v)) →
    Goal st c_R1 c_L
  onHalt : ∀ {st : FB3AR1RunSt P} {c_R1 c_R1_end : RAMCfg P.R₁.r} {c_L c_ex : RAMCfg P.regs}
    {out_R1 : List Bool},
    ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1 = pure (some (out_R1, c_R1_end)) →
    DetNonQuery P.w P.prog maxTime_L c_L c_ex →
    FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 U.exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st →
    Goal st c_R1 c_L
  onMpAbort : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_ab : RAMCfg P.regs}
    (mp : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (ptr len outR outLen : Fin P.R₁.r),
    st.cMp = 0 → U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen) →
    c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 →
    Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) →
    BitCodec.decode (α := (WBH ℓ Pt S).Domain)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) = some (.inl mp, rem) →
    DetNonQuery P.w P.prog maxTime_L c_L c_ab → c_ab.pc = P.abortPC → FB3ASysInv P c_ab.data →
    (∀ a ∈ c_ab.touched, a < 4 * bankSz P.w) → c_ab.time + 15 ≤ maxTime_L → Goal st c_R1 c_L
  onMpStep : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_q : RAMCfg P.regs}
    (mp : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (ptr len outR outLen : Fin P.R₁.r)
    (nextR1 : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp) a } → RAMCfg P.R₁.r)
    (c_after nextL : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp) a } → RAMCfg P.regs),
    1 ≤ st.cMp → U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen) →
    c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 →
    Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) →
    BitCodec.decode (α := (WBH ℓ Pt S).Domain)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) = some (.inl mp, rem) →
    DetNonQuery P.w P.prog maxTime_L c_L c_q →
    P.prog[c_q.pc]? = some (.query regAPtr regALen regAOut regOutLen) →
    c_q.time + (1 + wordsFor P.w (c_q.data.regs regALen)) ≤ maxTime_L →
    Fits P.w (c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen)) →
    BitCodec.decode (α := (WKI ℓ Pt S).Domain)
      (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (.inl mp, rem) →
    SimAns (WKI ℓ Pt S) ansB (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_L) =
      ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S) ansB)
        (.inr (.inl mp))) : OracleComp _ _) >>= fun ans =>
        SimAns (WKI ℓ Pt S) ansB
          (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L (nextL ans))) →
    (∀ ans,
      let bits := BitCodec.encode (⟨.inl mp, ans.1⟩ :
        Σ q' : (WKI ℓ Pt S).Domain, (WKI ℓ Pt S).Range q')
      let ws := packBits P.w bits
      c_after ans = r1QueryNext P.w c_q regAPtr regALen regAOut regOutLen bits ∧
      nextR1 ans = r1QueryNext P.w c_R1 ptr len outR outLen bits ∧
      Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧
      Fits P.w (c_q.data.regs regAOut + ws.length) ∧ (c_after ans).time ≤ maxTime_L ∧
      DetNonQuery P.w P.prog maxTime_L (c_after ans) (nextL ans) ∧
      wordsFor P.w (c_q.data.regs regALen) + ws.length ≤ 4096 ∧
      (c_R1.time < (nextR1 ans).time ∧ (nextR1 ans).time ≤ maxTime_R1) ∧
      (nextL ans).time ≤ c_L.time + 2 * ((nextR1 ans).time - c_R1.time) + fb3aStepGlueR1Mp ∧
      FB3AR1Frame P c_L (nextL ans) ∧ Goal st.decMp (nextR1 ans) (nextL ans)) →
    Goal st c_R1 c_L
  onGameQNone : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_ab : RAMCfg P.regs}
    (gq : (BhGA S ℓ).Domain) (rem : List Bool)
    (ptr len outR outLen : Fin P.R₁.r),
    U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen) →
    c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 →
    Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) →
    BitCodec.decode (α := (WBH ℓ Pt S).Domain)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) = some (.inr gq, rem) →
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
    BitCodec.decode (α := (WBH ℓ Pt S).Domain)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) = some (.inr gq, rem) →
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
    ramRunHaltsAt (WKI ℓ Pt S) P.w P.R₂.handleP tH tH S_R2 ansB
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out_R snap' => out_R ≠ [] →
        (∃ ans, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
          BitCodec.encode gq ++ out_R) ∧
        out_R.length ≤ bhAnsBudgetTight S ℓ gq ∧
        BhAnsWordWFSat P.w S ℓ gq ((bhGame S ℓ).decR gq out_R) ∧
        KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel'
          (if bhQueryKind gq = 1 then st.c0 else st.c0 - 1)
          (if bhQueryKind gq = 1 then st.c1 - 1 else st.c1)
          (st.tR2 - tH) (st.cR2 - cH) (st.wR2 - wH) snap') tH c_R0 →
    ramCanonQueriesWhere (WKI ℓ Pt S) P.w (fun _ qbs => match qbs with
        | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
      P.R₂.handleP tH ansB tH c_R0 →
    ramMPrimCountAt (WKI ℓ Pt S) P.w P.R₂.handleP tH ansB tH cH c_R0 →
    ramMPrimWordsAt (WKI ℓ Pt S) P.w P.R₂.handleP tH ansB tH wH c_R0 →
    (∀ (ans : (BhGA S ℓ).Range gq) (out_R : List Bool)
       (c_R_end : RAMCfg P.R₂.r) (c_ex : RAMCfg P.regs) (caps_ex : SixCaps),
      let bits := BitCodec.encode (⟨.inr gq, ans⟩ :
        Σ q' : (WBH ℓ Pt S).Domain, (WBH ℓ Pt S).Range q')
      let c_R1' := r1QueryNext P.w c_R1 ptr len outR outLen bits
      let st' := st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH
      out_R ≠ [] →
      BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq ++ out_R →
      out_R.length ≤ bhAnsBudgetTight S ℓ gq →
      st'.loopW S ℓ Pt S_R2 → RAMDataFits P.w c_R_end.data →
      c_ex.pc = P.r1GameRetPC → FB3AR2Rel P caps_ex c_R_end c_ex →
      unpackWords P.w c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen) = out_R →
      (2 * bankSz P.w ≤ c_ex.data.regs regOutPtr ∧
        c_ex.data.regs regOutPtr + wordsFor P.w (c_ex.data.regs regOutLen) ≤ 3 * bankSz P.w) →
      caps_ex.2.2.2.2.2 ≤ st.caps.2.2.2.2.2 →
      c_ex.time + 140 * caps_ex.2.2.2.2.2 ≤ c_h0.time + 2 * tH + 12 * cH + 140 * st.caps.2.2.2.2.2 + 3 →
      (∀ a ∈ c_ex.touched, a < 4 * bankSz P.w) →
      (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → c_ex.data.mem addr = c_h0.data.mem addr) →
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

private theorem fb3aR1Phase_query_mp {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (U : FB3AR1CallUnit P) {maxTime_R1 Q_R1 S_R1 maxTime_L fuel : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    (H : R1RecHooks (S := S) (ℓ := ℓ) (Pt := Pt) P S_R2 ansB U maxTime_R1 maxTime_L post_R1)
    {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_rt c_r2 : RAMCfg P.regs}
    {ptr len outR outLen : Fin P.R₁.r} {q : (WBH ℓ Pt S).Domain} {rem tl : List Bool} {k : ℕ}
    (hFitsSnap : RAMDataFits P.w st.snap2.data) (hLoop : st.loopW S ℓ Pt S_R2)
    (hRel : st.rel c_R1 c_L) (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L)
    (hDispP : ProgAt P.prog (relocCallDispPC2 U.basePC U.p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 U.p_R1).length) 0
        (relocCallDispPC2 U.basePC U.p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) U.basePC U.p_R1 (advQuerySitesAux 0 U.p_R1))))
    (hp_R : U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen))
    (hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1)
    (hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)))
    (hDec_R : BitCodec.decode (α := (WBH ℓ Pt S).Domain)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) = some (q, rem))
    (hQBuf : fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO (c_R1.data.regs len)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)))
    (hk : k < (advQuerySitesAux 0 U.p_R1).length)
    (hSiteQ : (advQuerySitesAux 0 U.p_R1)[k]'hk = (0 + c_R1.pc, ptr, len, outR, outLen))
    (hALRt : c_rt.data.regs regALen = c_R1.data.regs len)
    (hAORt : c_rt.data.regs regAOut =
      if c_R1.data.regs outR < bankSz P.w then bankSz P.w + c_R1.data.regs outR else bankSz P.w)
    (hmemRt : c_rt.data.mem = c_L.data.mem)
    (hAPInBank : bankSz P.w ≤ c_rt.data.regs regAPtr ∧ c_rt.data.regs regAPtr < 2 * bankSz P.w)
    (hSrcBankRt : bankSz P.w ≤ c_rt.data.regs regAPtr ∧
      c_rt.data.regs regAPtr + wordsFor P.w (c_rt.data.regs regALen) ≤ 2 * bankSz P.w)
    (hBs : unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) = false :: tl)
    (dToR2 : DetNonQuery P.w P.prog maxTime_L c_L c_r2)
    (hpcR2 : c_r2.pc = P.r1MPrimHubPC)
    (hmemR2 : c_r2.data.mem = c_rt.data.mem)
    (htR2 : c_r2.time ≤ c_L.time + 19)
    (hHCR2 : c_r2.data.regs (regHubCaller hrChain) = U.phIdx)
    (hR2OfL : ∀ rg : Fin P.regs,
      rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0, regHubCaller hrChain] : List _) →
      c_r2.data.regs rg = c_L.data.regs rg)
    (hSysR2 : FB3ASysInv P c_r2.data) (hFitsR2 : RAMDataFits P.w c_r2.data)
    (hAPR2 : c_r2.data.regs regAPtr = c_rt.data.regs regAPtr)
    (hALR2 : c_r2.data.regs regALen = c_R1.data.regs len)
    (hAOR2 : c_r2.data.regs regAOut = c_rt.data.regs regAOut)
    (hRetR2 : c_r2.data.regs regRetIdx = k)
    (hUnpR2 : unpackWords P.w c_r2.data.mem (c_r2.data.regs regAPtr) (c_r2.data.regs regALen) = false :: tl)
    (hTcR2Sub : c_r2.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w))
    (hAnsR1 : ∀ ans : { a : (WBH ℓ Pt S).Range q // ShortAnsAt (WBH ℓ Pt S) (AnsBH ℓ Pt S) q a },
      let bits := EncPair (WBH ℓ Pt S) q ans.1
      let ws := packBits P.w bits
      let nR := r1QueryNext P.w c_R1 ptr len outR outLen bits
      Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧ nR.time ≤ maxTime_R1 ∧
      ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel nR ∧
      ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) fuel nR ∧
      RAMDataFits P.w nR.data ∧
      (∀ x ∈ Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length), x < bankSz P.w))
    (hRec : ∀ {st' : FB3AR1RunSt P} {c_R1' : RAMCfg P.R₁.r} {c_L' : RAMCfg P.regs},
      ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1' →
      ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) fuel c_R1' →
      RAMDataFits P.w c_R1'.data → RAMDataFits P.w st'.snap2.data →
      st'.loopW S ℓ Pt S_R2 → st'.rel c_R1' c_L' →
      c_L'.pc = U.basePC + callOff2 U.p_R1 c_R1'.pc →
      (∀ a ∈ c_L'.touched, a < 4 * bankSz P.w) →
      c_L'.time + 2 * (maxTime_R1 - c_R1'.time) + st'.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L →
      H.Goal st' c_R1' c_L') :
    H.Goal st c_R1 c_L := by
  let W₁ := WBH ℓ Pt S; let W₂ := WKI ℓ Pt S
  let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
  have hwLo := G.hw_lo; have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hTimeStep : c_L.time + 2 * (maxTime_R1 - c_R1.time) + fb3aStepGlueR1Mp * st.cMp + 40 ≤ maxTime_L := by
    unfold FB3AR1RunSt.timeRem at hTime; omega
  have hqIsL : ∃ mp : (MPrimGA ℓ Pt).Domain, q = .inl mp := by
    rw [hBs] at hDec_R
    change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) tl).map (fun (x, r) => (Sum.inl x, r)) =
      some (q, rem) at hDec_R
    supp_solve
  obtain ⟨mp, rfl⟩ := hqIsL
  rw [hBs] at hQBuf; obtain ⟨hRaw1024, hMqSpec⟩ := hQBuf
  obtain ⟨hMqLen, hMqAns⟩ := hMqSpec mp rem (by rw [← hBs]; exact hDec_R)
  obtain ⟨_, _, hR1MpSeg, _⟩ := P.prog_segments; unfold FB3AParams.r1MPrimHubSeg at hR1MpSeg
  obtain ⟨hMpP, hIdxP0⟩ := ProgAt.split_append hR1MpSeg
  have hIdxP : ProgAt P.prog (P.r1MPrimHubPC + 7) (idxTableCode (regHubCaller hrChain) regTmp1 0
        [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC) := by
    simpa [mprimGuardQueryCode] using hIdxP0
  have hMpRes := mprimGuard_det_gen (maxTime := maxTime_L)
    ⟨by r1_ne, by r1_ne, by r1_ne⟩ ⟨by r1_ne, by r1_ne, by r1_ne⟩ ⟨by r1_ne, by r1_ne⟩
    hMpP c_r2 (by omega) hpcR2 hSysR2.1 hSysR2.2.1 hFitsR2 (by omega)
  rw [hUnpR2] at hMpRes; dsimp only at hMpRes
  have hCapR2 : c_r2.data.regs fbCapR1Mp = st.cMp := (hR2OfL _ (by r1_nmem)).trans hRel.capR1
  rw [hCapR2] at hMpRes
  by_cases hc0_mp : st.cMp = 0
  · simp only [hc0_mp, ↓reduceIte] at hMpRes
    obtain ⟨c_ab, dMp, hpcAb, _, _, htcAb, htAb, hFrAb⟩ := hMpRes
    exact H.onMpAbort mp rem ptr len outR outLen hc0_mp hp_R hpre_R hFitsIn_R hDec_R
      (dToR2.trans dMp) hpcAb (fb3aSysInv_of_fr2 hSysR2 (by fb3aR1_reg_val) (by fb3aR1_reg_val) hFrAb)
      (r1_tc_sub hTcL fun x hx => by
        rw [htcAb] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0
        · rw [hAPR2]; exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hAPInBank.1, hAPInBank.2⟩)
        · exact hTcR2Sub hx0)
      (by omega)
  · simp only [hc0_mp, ↓reduceIte] at hMpRes
    obtain ⟨c_q, dMp, hpcQ, hmemQ, _, htcQ, htQ, hCapQ, hFrQ⟩ := hMpRes
    have hQAP : c_q.data.regs regAPtr = c_rt.data.regs regAPtr :=
      (hFrQ _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hAPR2
    have hQAL : c_q.data.regs regALen = c_R1.data.regs len :=
      (hFrQ _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hALR2
    have hQAO : c_q.data.regs regAOut = c_rt.data.regs regAOut :=
      (hFrQ _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hAOR2
    have hQRet : c_q.data.regs regRetIdx = k := (hFrQ _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hRetR2
    have hQHC : c_q.data.regs (regHubCaller hrChain) = U.phIdx :=
      (hFrQ _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hHCR2
    have hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = false :: tl := by
      rw [hmemQ, hQAP, hQAL, ← hAPR2, ← hALR2]; exact hUnpR2
    have hDecQ : BitCodec.decode (α := W₂.Domain)
        (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (.inl mp, rem) := by
      rw [hUnpQ]; exact decode_sum_inl_transfer (by rw [← hBs]; exact hDec_R)
    have hpQ : P.prog[c_q.pc]? = some (.query regAPtr regALen regAOut regOutLen) := by
      rw [hpcQ]; simpa [mprimGuardQueryCode] using hMpP 6 (by simp)
    have hPreQ : c_q.time + (1 + wordsFor P.w (c_q.data.regs regALen)) ≤ maxTime_L := by
      rw [hQAL]; unfold fb3aStepGlueR1Mp at hTimeStep; omega
    have hFitsInQ : Fits P.w (c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen)) := by
      rw [hQAP, hQAL, ← hALRt]; unfold Fits; omega
    have hFitsQ : RAMDataFits P.w c_q.data := dMp.preserves_ramDataFits hFitsR2
    have hAnsMLe : ansB (.inl mp) ≤ mprimAnsBudget ℓ mp := hAnsLe (.inl mp)
    have hShortW1 : ∀ ans : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ ansB (.inl mp) a },
        ShortAnsAt W₁ ansW1 (.inl mp) ans.1 :=
      fun ans => le_trans ans.2 (Nat.add_le_add_left hAnsMLe _)
    let nextR1 : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ ansB (.inl mp) a } → RAMCfg P.R₁.r :=
      fun ans => r1QueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inl mp) ans.1)
    let c_after : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ ansB (.inl mp) a } → RAMCfg P.regs :=
      fun ans => r1QueryNext P.w c_q regAPtr regALen regAOut regOutLen (EncPair W₂ (.inl mp) ans.1)
    have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) (FB3AR1RunSt.decMp_le st)
    have hDel := FB3AR1RunSt.timeDelta_decMp (P := P) (st := st) (by omega)
    have hPostEx : ∀ ans : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ ansB (.inl mp) a },
        let bits := EncPair W₂ (.inl mp) ans.1; let ws := packBits P.w bits
        ∃ c_n : RAMCfg P.regs,
          Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧
          Fits P.w (c_q.data.regs regAOut + ws.length) ∧ (c_after ans).time ≤ maxTime_L ∧
          DetNonQuery P.w P.prog maxTime_L (c_after ans) c_n ∧
          wordsFor P.w (c_q.data.regs regALen) + ws.length ≤ 4096 ∧
          (c_R1.time < (nextR1 ans).time ∧ (nextR1 ans).time ≤ maxTime_R1) ∧
          c_n.time ≤ c_L.time + 2 * ((nextR1 ans).time - c_R1.time) + fb3aStepGlueR1Mp ∧
          FB3AR1Frame P c_L c_n ∧ H.Goal st.decMp (nextR1 ans) c_n := by
      intro ans
      obtain ⟨hF1, hF2R, htNR, hHAns, hCAns, hFR_n, hMemOutR⟩ := hAnsR1 ⟨ans.1, hShortW1 ans⟩
      dsimp only at hF1 hF2R htNR hMemOutR
      let bits := EncPair W₂ (.inl mp) ans.1; let ws := packBits P.w bits
      have hBitsRfl : bits = EncPair W₁ (.inl mp) ans.1 := rfl
      obtain ⟨hOutRLt, hOutEndLt⟩ := r1_out_bank_bounds (by omega)
        (show 1 ≤ bits.length by change 1 ≤ (false :: _).length; simp) hMemOutR
      have hWsEndLt : c_R1.data.regs outR + ws.length ≤ bankSz P.w := hOutEndLt
      have hWsW1 : (packBits P.w (EncPair W₁ (.inl mp) ans.1)).length = ws.length := rfl
      have hAOEq : c_q.data.regs regAOut = bankSz P.w + c_R1.data.regs outR := by
        rw [hQAO, hAORt]; cond_solve!
      have hF2L : Fits P.w (c_q.data.regs regAOut + ws.length) := by
        rw [hAOEq]; unfold Fits; omega
      have hAfterT : (c_after ans).time + 6 + 82 ≤ maxTime_L := by
        dsimp [c_after, nextR1, ws, bits] at htNR ⊢; unfold fb3aStepGlueR1Mp at hTimeStep
        rw [hQAL]
        omega
      have hPh := U.hPh
      obtain ⟨c_idx, dIdx, hpcIdx, hFrIdx, hmemIdx, _, htcIdx, htIdx⟩ :=
        idxTableCode_detNonQuery (w := P.w) (maxTime := maxTime_L) (by r1_ne) 0 U.phIdx
          (P.r1MPrimHubPC + 7) P.abortPC [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] U.hPh hIdxP
          (c_after ans) (by dsimp [c_after]; omega)
          (by dsimp only [c_after, r1QueryNext]; r1_upd; change c_q.data.regs (regHubCaller hrChain) = _; rw [hQHC]; omega)
          (by unfold Fits; omega) (by omega)
      rw [U.hDispTgt] at hpcIdx
      obtain ⟨c_n, dBin, hpcN, hmemN, htcN, htN, hOutN, hFrN⟩ :=
        r1_binTree_disp P G U.p_R1 U.basePC maxTime_L k c_R1.pc ptr len outR outLen U.hLen40 hk
          (Nat.zero_add c_R1.pc ▸ hSiteQ) hDispP c_idx hpcIdx
          (by rw [hFrIdx _ (by r1_ne)]; dsimp only [c_after, r1QueryNext]; r1_upd; exact hQRet)
          (by omega)
      have hOutN' : c_n.data.regs (Emb1 P.hr₁ outLen) = bits.length := by
        rw [hOutN, hFrIdx _ (by r1_ne)]; dsimp [c_after]; rw [Function.update_self]
      have hRegPost : ∀ rg : Fin P.regs, rg ≠ Emb1 P.hr₁ outLen → rg ≠ regTmp1 → rg ≠ regOutLen →
          c_n.data.regs rg = c_q.data.regs rg :=
        fun rg h1 h2 h3 => by
          rw [hFrN rg h1 h2, hFrIdx rg h2]; dsimp [c_after]; rw [Function.update_of_ne h3]
      have hRegOfL : ∀ rg : Fin P.regs,
          rg ∉ ([Emb1 P.hr₁ outLen, regTmp1, regTmp3, regCur, regAPtr, regALen,
            regAOut, regRetIdx, regOutLen, sSavePh fb3aJ0, regHubCaller hrChain, fbCapR1Mp] : List _) →
          c_n.data.regs rg = c_L.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hRegPost rg hrg.1 hrg.2.1 hrg.2.2.2.2.2.2.2.2.1).trans
          ((hFrQ rg hrg.2.2.2.1 hrg.2.2.1 hrg.2.2.2.2.2.2.2.2.2.2.2).trans (hR2OfL rg (by simp [hrg])))
      have dPost := dIdx.trans dBin
      have hMemN_eq : c_n.data.mem = writeWords c_L.data.mem (c_R1.data.regs outR + bankSz P.w) ws := by
        rw [hmemN, hmemIdx]; dsimp only [c_after]
        rw [hmemQ, hmemR2, hmemRt, hAOEq, show bankSz P.w + c_R1.data.regs outR = c_R1.data.regs outR + bankSz P.w by omega]
      have hRelN : st.decMp.rel (nextR1 ans) c_n := hRel.of_low_c1
        (fun rg hrg => hRegOfL rg (r1_not_mem_of_val (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
          have := outLen.isLt; have := P.hr₁; fb3aR1_reg_val)))
        (dPost.preserves_ramDataFits (r2_ramDataFits_query_after hFitsQ regOutLen (c_q.data.regs regAOut) bits hF1))
        ((hRegPost _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hCapQ)
        (fun u hu => by rw [hMemN_eq, writeWords_out _ _ ws _ (by omega)]; exact hRel.memR2 u hu)
        (fun i => by
          dsimp only [nextR1, r1QueryNext]; by_cases hEq : i = outLen
          · subst hEq; rw [Function.update_self]; exact hOutN'
          · rw [Function.update_of_ne hEq]
            exact (hRegOfL _ (r1_not_mem_of_val (by have : i.val ≠ outLen.val := fun h => hEq (Fin.ext h); fb3aR1_reg_val))).trans (hRel.embR1 i))
        (fun u hu => by
          rw [hMemN_eq]; dsimp only [nextR1, r1QueryNext, ws]; rw [hBitsRfl]
          simpa [hOutRLt] using (writeWords_bank_eq (outR := c_R1.data.regs outR) hRel.memR1 hMemOutR).1 u hu)
      have hFrNAll : FB3AR1Frame P c_L c_n :=
        ⟨fun x hx => by
          rw [htcN, htcIdx] at hx; dsimp only [c_after, r1QueryNext] at hx
          rw [htcQ, hQAP, hAOEq, hQAL, ← hALRt] at hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx
          rcases hx with ((rfl | hx0) | ⟨hx1, hx2⟩) | ⟨hx1, hx2⟩
          · rw [hAPR2]; exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hAPInBank.1, hAPInBank.2⟩)
          · exact hTcR2Sub hx0
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by dsimp only [ws, bits] at hOutEndLt; omega⟩),
         fun addr haddr => by rw [hMemN_eq, writeWords_out _ _ ws _ (by omega)],
         fun u hu => by rw [hMemN_eq, writeWords_out _ _ ws _ (by unfold fb3aAdvQSlot fb3aSlot; omega)],
         fun rg hP => hRegOfL rg (by
           simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
           refine ⟨isR1PreservedReg_ne_embR1 P hP outLen, ?_⟩
           repeat (first | constructor; exact isR1PreservedReg_ne_of_val P hP (by fb3aR1_reg_val) | exact isR1PreservedReg_ne_of_val P hP (by fb3aR1_reg_val)))⟩
      have htNLe : c_n.time ≤ c_L.time + 2 * ((nextR1 ans).time - c_R1.time) + fb3aStepGlueR1Mp := by
        dsimp [c_after, nextR1, r1QueryNext] at htIdx htN ⊢; rw [hQAL] at htIdx; rw [hWsW1]
        unfold fb3aStepGlueR1Mp; omega
      have htNR_lt : c_R1.time < (nextR1 ans).time ∧ (nextR1 ans).time ≤ maxTime_R1 :=
        ⟨by dsimp [nextR1, r1QueryNext]; omega, htNR⟩
      exact ⟨c_n, hF1, hF2R, hF2L, by omega, dPost,
        by rw [hQAL]; exact fb3aWordsFor_mprim_le hwLo hRaw1024 hMqLen hMqAns hAnsMLe ans.2,
        htNR_lt, htNLe, hFrNAll, hRec hHAns hCAns hFR_n hFitsSnap hLoop hRelN hpcN (r1_tc_sub hTcL hFrNAll.1) (by omega)⟩
    choose nextL hNextSpec using hPostEx
    have hSimL : SimAns W₂ ansB (ramExec (spec := W₂) P.w P.prog maxTime_L c_L) =
        ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W₂ ansB) (.inr (.inl mp))) :
          OComp (MainSecurity.specAnsAt W₂ ansB) _) >>= fun ans =>
          SimAns W₂ ansB (ramExec (spec := W₂) P.w P.prog maxTime_L (nextL ans))) := by
      rw [(dToR2.trans dMp).ramExec_eq, simulateQ_ramExec_query' P.w maxTime_L c_q hpQ hPreQ hFitsInQ hDecQ
        fun ans => ⟨(hNextSpec ans).1, (hNextSpec ans).2.2.1, (hNextSpec ans).2.2.2.1⟩]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun ans _ =>
        congrArg (SimAns W₂ ansB) (hNextSpec ans).2.2.2.2.1.ramExec_eq
    refine H.onMpStep mp rem ptr len outR outLen nextR1 c_after nextL (Nat.pos_of_ne_zero hc0_mp)
      hp_R hpre_R hFitsIn_R hDec_R (dToR2.trans dMp) hpQ hPreQ hFitsInQ hDecQ hSimL fun ans => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hNextSpec ans
    exact ⟨rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem fb3aR1Phase_step_query {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : FB3AR1Env S ℓ Pt P G S_R2) (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (U : FB3AR1CallUnit P) {maxTime_R1 Q_R1 S_R1 maxTime_L fuel : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    (H : R1RecHooks (S := S) (ℓ := ℓ) (Pt := Pt) P S_R2 ansB U maxTime_R1 maxTime_L post_R1)
    {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 (fuel + 1) c_R1)
    (hCanon : ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
      U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) (fuel + 1) c_R1)
    (hFitsR : RAMDataFits P.w c_R1.data) (hFitsSnap : RAMDataFits P.w st.snap2.data)
    (hLoop : st.loopW S ℓ Pt S_R2) (hRel : st.rel c_R1 c_L)
    (hpcL : c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L)
    (hQStubsP : ProgAt P.prog (U.basePC + (U.p_R1.map callInstrLen2).sum + 1)
      (compileCallQStubsAux (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w)
        (P.r1QPC + 6 * U.phIdx) (U.basePC + (U.p_R1.map callInstrLen2).sum + 1) 0 (advQuerySitesAux 0 U.p_R1)))
    (hDispP : ProgAt P.prog (relocCallDispPC2 U.basePC U.p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 U.p_R1).length) 0
        (relocCallDispPC2 U.basePC U.p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) U.basePC U.p_R1 (advQuerySitesAux 0 U.p_R1))))
    {ptr len outR outLen : Fin P.R₁.r} (hpc_lt : c_R1.pc < U.p_R1.length)
    (hI : U.p_R1[c_R1.pc]'hpc_lt = .query ptr len outR outLen)
    {k : ℕ} (hk : k < (advQuerySitesAux 0 U.p_R1).length)
    (hJmpQ : ProgAt P.prog (U.basePC + ((U.p_R1.take c_R1.pc).map callInstrLen2).sum)
      [.jump ((U.basePC + (U.p_R1.map callInstrLen2).sum + 1) + 11 * k)])
    (hSiteQ : (advQuerySitesAux 0 U.p_R1)[k]'hk = (0 + c_R1.pc, ptr, len, outR, outLen))
    (hRec : ∀ {st' : FB3AR1RunSt P} {c_R1' : RAMCfg P.R₁.r} {c_L' : RAMCfg P.regs},
      ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1' →
      ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) fuel c_R1' →
      RAMDataFits P.w c_R1'.data → RAMDataFits P.w st'.snap2.data →
      st'.loopW S ℓ Pt S_R2 → st'.rel c_R1' c_L' →
      c_L'.pc = U.basePC + callOff2 U.p_R1 c_R1'.pc →
      (∀ a ∈ c_L'.touched, a < 4 * bankSz P.w) →
      c_L'.time + 2 * (maxTime_R1 - c_R1'.time) + st'.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L →
      H.Goal st' c_R1' c_L') :
    H.Goal st c_R1 c_L := by
  let W₁ := WBH ℓ Pt S; let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
  let qSites := advQuerySitesAux 0 U.p_R1
  let qStubsBase := U.basePC + (U.p_R1.map callInstrLen2).sum + 1
  have hwLo := G.hw_lo; have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hNoFault := hHalts.2.2.2.2.2 .fault
  have hOffEq : U.basePC + ((U.p_R1.take c_R1.pc).map callInstrLen2).sum = c_L.pc := hpcL.symm
  have hp_R : U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen) := by
    rw [List.getElem?_eq_getElem hpc_lt, hI]
  have hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 := by
    by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hN, supportAnsAt])
  have hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) := by
    by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hN, supportAnsAt])
  have hQPre := hHalts.2.2.2.2.1; unfold ramQueryPreOK at hQPre; simp only [hp_R] at hQPre
  have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr)
      (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)), x < bankSz P.w :=
    fun x hx => hQPre.2.2 x (Finset.mem_union_right _ hx)
  cases hDec_R : BitCodec.decode (α := W₁.Domain)
      (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) with
  | none => exfalso; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, supportAnsAt])
  | some p =>
  rcases p with ⟨q, rem⟩
  have hCanonHere := hCanon.1; simp only [hp_R] at hCanonHere; have hQBuf := hCanonHere (by omega)
  have hPtrLt : c_R1.data.regs len ≠ 0 → c_R1.data.regs ptr < bankSz P.w := fun hne => by
    have hpos := r1_wordsFor_pos (w := P.w) (by omega) hne
    exact hRangeIn (c_R1.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  have hSitesLen : qSites.length ≤ U.p_R1.length := advQuerySitesAux_length_le 0 U.p_R1
  have hPow40 : 2 ^ 40 < 2 ^ P.w := by bound_solve
  have hFitK : Fits P.w k := by
    unfold Fits; dsimp only [qSites] at hSitesLen; have := U.hLen40; omega
  let c_st : RAMCfg P.regs := ⟨qStubsBase + 11 * k, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
  have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st :=
    dnq_jump c_L (by rw [← hOffEq]; simpa using hJmpQ 0 (by simp)) (by omega)
  have hQStubP := compileCallQStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w)
    (P.r1QPC + 6 * U.phIdx) qStubsBase 0 qSites hQStubsP k hk
  rw [hSiteQ, Nat.zero_add] at hQStubP
  obtain ⟨c_rt, dStub, hpcRt, hmemRt, _, htcRt, htRt, hAPRt, hALRt, hAORt, hRetRt, hFrRt⟩ :=
    compileCallQStub_detNonQuery P G (maxTime := maxTime_L) hQStubP c_st rfl hRel.1.1
      (fun hne => by rw [hRel.embR1 ptr]; rw [hRel.embR1 len] at hne; exact hPtrLt hne)
      hFitK (by dsimp [c_st]; omega)
  rw [hRel.embR1 len, hRel.embR1 ptr] at hAPRt; rw [hRel.embR1 len] at hALRt
  rw [hRel.embR1 outR] at hAORt
  have hSysRt : FB3ASysInv P c_rt.data := fb3aSysInv_of_not_mem hRel.1 (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> fb3aR1_reg_val) hFrRt
  have hUnpRt : unpackWords P.w c_rt.data.mem (c_rt.data.regs regAPtr) (c_rt.data.regs regALen) =
      unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) := by
    rw [hmemRt, hAPRt, hALRt, Nat.add_comm (bankSz P.w)]
    exact unpackWords_bank_eq hRel.memR1 hRangeIn
  have hAPInBank : bankSz P.w ≤ c_rt.data.regs regAPtr ∧ c_rt.data.regs regAPtr < 2 * bankSz P.w := by
    rw [hAPRt]; split_ifs with hl0; omega; have := hPtrLt hl0; omega
  have hSrcBankRt : bankSz P.w ≤ c_rt.data.regs regAPtr ∧
      c_rt.data.regs regAPtr + wordsFor P.w (c_rt.data.regs regALen) ≤ 2 * bankSz P.w := by
    rw [hAPRt, hALRt]; split_ifs with hl0
    · simp [hl0, wordsFor_zero]; omega
    · have hpos := r1_wordsFor_pos (w := P.w) (by omega) hl0
      have hEnd := hRangeIn (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len) - 1)
        (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
  let nextR1Aux : { a : W₁.Range q // ShortAnsAt W₁ ansW1 q a } → RAMCfg P.R₁.r := fun ans =>
    r1QueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ q ans.1)
  have hAnsR1 : ∀ ans : { a : W₁.Range q // ShortAnsAt W₁ ansW1 q a },
      let bits := EncPair W₁ q ans.1; let ws := packBits P.w bits
      Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧
      (nextR1Aux ans).time ≤ maxTime_R1 ∧
      ramRunHaltsAt W₁ P.w U.p_R1 maxTime_R1 Q_R1 S_R1 ansW1 (fun s => ∀ a ∈ s, a < bankSz P.w)
        post_R1 fuel (nextR1Aux ans) ∧
      ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO) U.p_R1 maxTime_R1
        ansW1 fuel (nextR1Aux ans) ∧
      RAMDataFits P.w (nextR1Aux ans).data ∧
      (∀ x ∈ Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length), x < bankSz P.w) := by
    intro ans; dsimp only
    obtain ⟨hF1, hF2, hTAns, hMemAns, hHAns, hFitsAns⟩ :=
      ramRunHaltsAt_query_ans hp_R hpre_R hFitsIn_R hDec_R hHalts hFitsR ans.2
    exact ⟨hF1, hF2, hTAns, hHAns, hCanon.2 (.next (nextR1Aux ans)) hMemAns, hFitsAns,
      fun x hx => ramRunHaltsAt_memOK hHAns x (Finset.mem_union_right _ hx)⟩
  cases hBs : unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) with
  | nil => exfalso; rw [hBs] at hDec_R; simp [BitCodec.decode] at hDec_R
  | cons hd tl =>
      obtain ⟨c_r2, dRouter, hpcR2, hmemR2, _, htcR2, htR2, hPhR2, hHCR2, hFrR2⟩ :=
        stagePhaseRouter_det P G (maxTime := maxTime_L) U.phIdx U.hPh c_rt hpcRt hSysRt
          (by rw [hUnpRt, hBs]) (by dsimp [c_st] at htRt; omega)
      have dToR2 := dJmp.trans (dStub.trans dRouter)
      have hR2OfL : ∀ rg : Fin P.regs,
          rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0, regHubCaller hrChain] : List _) →
          c_r2.data.regs rg = c_L.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrR2 rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2 hrg.2.2.2.1).trans (hFrRt rg (by simp [hrg]))
      have hSysR2 : FB3ASysInv P c_r2.data := fb3aSysInv_of_not_mem hRel.1 (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fb3aR1_reg_val) hR2OfL
      have hFitsR2 : RAMDataFits P.w c_r2.data := dToR2.preserves_ramDataFits hRel.2.1
      have hAPR2 : c_r2.data.regs regAPtr = c_rt.data.regs regAPtr :=
        hFrR2 _ (by r1_ne) (by r1_ne) (by r1_ne)
      have hALR2 : c_r2.data.regs regALen = c_R1.data.regs len :=
        (hFrR2 _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hALRt
      have hAOR2 : c_r2.data.regs regAOut = c_rt.data.regs regAOut :=
        hFrR2 _ (by r1_ne) (by r1_ne) (by r1_ne)
      have hRetR2 : c_r2.data.regs regRetIdx = k :=
        (hFrR2 _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hRetRt
      have hUnpR2 : unpackWords P.w c_r2.data.mem (c_r2.data.regs regAPtr) (c_r2.data.regs regALen) = hd :: tl := by
        rw [hmemR2, hAPR2, hALR2, ← hALRt, hUnpRt, hBs]
      have hTcR2Sub : c_r2.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) :=
        fun x hx => by
        rw [htcR2, htcRt] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hAPInBank.1, hAPInBank.2⟩)
        · exact Finset.mem_union_left _ hx0
      cases hd with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hpcR2
          exact fb3aR1Phase_query_mp (G := G) ansB hAnsLe U H hFitsSnap hLoop hRel hTcL hTime hDispP
            hp_R hpre_R hFitsIn_R hDec_R hQBuf hk hSiteQ hALRt hAORt hmemRt hAPInBank hSrcBankRt
            hBs dToR2 hpcR2 hmemR2 (by dsimp [c_st] at htRt; omega) hHCR2 hR2OfL hSysR2 hFitsR2
            hAPR2 hALR2 hAOR2 hRetR2 hUnpR2 hTcR2Sub hAnsR1 hRec
      | true =>
          simp only [↓reduceIte] at hpcR2; rw [hBs] at hQBuf; obtain ⟨hRawLe, gq, hGqEq⟩ := hQBuf
          have hqEq : q = .inr gq := by
            rw [hBs, hGqEq, fb3aDecode_inr_bhGA gq] at hDec_R
            simp only [Option.some.injEq, Prod.mk.injEq] at hDec_R; exact hDec_R.1.symm
          subst hqEq
          have hGqLen : (BitCodec.encode gq).length ≤ P.nIO := by
            have hL := unpackWords_length (w := P.w) (by omega) c_R1.data.mem
              (c_R1.data.regs ptr) (c_R1.data.regs len)
            rw [hBs, hGqEq] at hL; simp at hL; omega
          have hRelG : st.rel c_R1 c_r2 :=
            hRel.of_frame [regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0, regHubCaller hrChain]
              hR2OfL (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> fb3aR1_reg_val)
              hFitsR2 (fun _ => rfl)
              (fun u hu => by rw [hmemR2, hmemRt]; exact hRel.memR2 u hu)
              (fun u hu => by rw [hmemR2, hmemRt]; exact hRel.memR1 u hu)
          have hFrG : FB3AR1Frame P c_L c_r2 :=
            ⟨hTcR2Sub, fun _ _ => by rw [hmemR2, hmemRt], fun _ _ => by rw [hmemR2, hmemRt],
             fun rg hP => hR2OfL rg (by
               simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
               repeat (first | constructor; exact isR1PreservedReg_ne_of_val P hP (by fb3aR1_reg_val) | exact isR1PreservedReg_ne_of_val P hP (by fb3aR1_reg_val)))⟩
          have hSlotGq : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords := by
            have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega)
            have := env.hSlot; omega
          have hGQ := r1GameQSeg_det P G (maxTime := maxTime_L) st.snap2 c_r2 gq hpcR2 hRelG.1 hRelG.2.1
            (by rw [hUnpR2, hGqEq]) (by rw [hAPR2, hALR2, ← hALRt]; exact hSrcBankRt) hSlotGq hRelG.memR2
            (by dsimp [c_st] at htRt; unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2 at hTime; omega)
          have hNotLenGt : ¬ (min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length) := by
            have := env.hLenFit; omega
          simp only [hNotLenGt, ↓reduceIte, hRelG.2.2.2.2.2.2.2.2.2.1,
            hRelG.2.2.2.2.2.2.2.2.2.2.1, hRelG.2.2.2.2.2.2.2.2.2.2.2.1] at hGQ
          cases hSt : stepBhCounts st.fuelBh st.c0 st.c1 gq with
          | none =>
              rw [hSt] at hGQ
              obtain ⟨c_ab, dGQ, hpcAb, hSysAb, hTcAb, htAb⟩ := hGQ
              exact H.onGameQNone gq rem ptr len outR outLen hp_R hpre_R hFitsIn_R hDec_R hGqLen hSt
                (dToR2.trans dGQ) hpcAb hSysAb (fun a ha => (hTcAb a ha).elim (r1_tc_sub hTcL hFrG.1 a) id)
                (by dsimp [c_st] at htRt; unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2 at hTime; omega)
          | some tri =>
              rcases tri with ⟨fuel', c0', c1'⟩; rw [hSt] at hGQ
              obtain ⟨c_R0, c_h0, hLoad0, dGQ, hpcH0, hc0pc, hc0t, _, hc0r, hSysH0, hFitsH0, hBankH0,
                hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0, hMem2H0, hMemLoH0, hMemAdvH0,
                hFrH0, _, hTcH0, htH0⟩ := hGQ
              obtain ⟨hFuelEq, hKindPos, hC0Eq, hC1Eq⟩ := stepBhCounts_some_iff hSt
              have hLoop' := hLoop; dsimp only [FB3AR1RunSt.loopW] at hLoop'
              rw [hFuelEq] at hLoop'
              obtain ⟨tH, cH, wH, htHDecl, htHLe, hcHLe, hwHLe, ⟨c_R0', hLoadH, hHH⟩, hCanH, hCntH, hWdsH⟩ :=
                hLoop'.2 gq hGqLen hKindPos
              have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadH.symm.trans hLoad0); subst c_R0'
              have hRelH0 : FB3AR2Rel P st.caps c_R0 c_h0 :=
                ⟨hSysH0, hFitsH0, hBankH0,
                 (hFrH0 _ (by r1_nmem)).trans hRelG.2.2.2.1, (hFrH0 _ (by r1_nmem)).trans hRelG.2.2.2.2.1,
                 (hFrH0 _ (by r1_nmem)).trans hRelG.2.2.2.2.2.1, (hFrH0 _ (by r1_nmem)).trans hRelG.2.2.2.2.2.2.1,
                 (hFrH0 _ (by r1_nmem)).trans hRelG.2.2.2.2.2.2.2.1, (hFrH0 _ (by r1_nmem)).trans hRelG.2.2.2.2.2.2.2.2.1,
                 fun i => (hFrH0 _ (by r1_nmem)).trans ((hRelG.embR2 i).trans (congrFun hc0r i).symm), hMem2H0⟩
              have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * st.fuelBh =
                  fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                rw [hFuelEq]; unfold fb3aStepGlueBh; nat_ring
              have htH0L : c_h0.time ≤ c_L.time + 22 * P.nIO + 57 := by
                dsimp [c_st] at htRt; omega
              refine H.onGameQSome gq rem ptr len outR outLen fuel' c0' c1' tH cH wH
                hp_R hpre_R hFitsIn_R hDec_R hGqLen hFuelEq hKindPos hC0Eq hC1Eq hSt
                htHDecl htHLe hcHLe hwHLe hLoadH (dToR2.trans dGQ)
                (by rw [hpcH0, hc0pc, relocR2Off_zero, Nat.add_zero]) hc0t
                (by unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2 at hTime; rw [hc0t]; omega)
                htH0L (fun a ha => (hTcH0 a ha).elim (r1_tc_sub hTcL hFrG.1 a) id)
                (ramDataFits_ramLoad hFitsSnap hLoad0) hRelH0
                (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ (hs : ∀ a ∈ _, a < S_R2) a ha => lt_of_lt_of_le (hs a ha) env.hSR2Le) hHH)
                (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanH c_R0 hLoadH))
                (fb3aRamMPrimCountAt_mono_ans hAnsLe (hCntH c_R0 hLoadH))
                (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsH c_R0 hLoadH))
                fun ans out_R c_R_end c_ex caps_ex hOutNe hEnc hOutLenLe hLoopNext hFitsEnd
                    hpcEx hRelEx hOutEq hOutB hCapExLe htEx hTcEx hMemOutEx hPresEx => ?_
              have hShortAns : ShortAnsAt W₁ ansW1 (.inr gq) ans := by
                change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤
                  (true :: BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
                rw [hEnc]; simp; omega
              obtain ⟨hF1, hF2R, htNR, hHAns, hCAns, hFR_n, hMemOutR⟩ := hAnsR1 ⟨ans, hShortAns⟩
              dsimp only at hF1 hF2R htNR hMemOutR
              have hBitsEq : EncPair W₁ (.inr gq) ans = true :: (BitCodec.encode gq ++ out_R) := by
                change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _
                rw [hEnc]
              have hWsLenEq : (packBits P.w (EncPair W₁ (.inr gq) ans)).length =
                  wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
                rw [packBits_length (by omega), hBitsEq]; simp [Nat.add_comm]
              obtain ⟨hOutRLt, hOutEndLt⟩ := r1_out_bank_bounds (by omega)
                (show 1 ≤ (EncPair W₁ (.inr gq) ans).length by rw [hBitsEq]; simp) hMemOutR
              have hAOEq : c_r2.data.regs regAOut = bankSz P.w + c_R1.data.regs outR := by
                rw [hAOR2, hAORt]; cond_solve!
              let st' := st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH
              have hLe' : st'.le st := FB3AR1RunSt.stepBh_le hFuelEq hCapExLe
              have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) hLe'
              have hDel : st.timeDelta P st' = fb3aStepGlueBh P.nIO P.nAns1 + 2 * tH + 12 * cH +
                  140 * (st.caps.2.2.2.2.2 - caps_ex.2.2.2.2.2) :=
                FB3AR1RunSt.timeDelta_stepBh hFuelEq htHLe hcHLe
              have hOutN1 : out_R.length ≤ P.nAns1 := le_trans hOutLenLe (env.hTightAns gq)
              obtain ⟨c_n, dRetBin, hpcN, hRelN, hTcN, htN, hMLoN, hMS0N, hPrN⟩ :=
                r1_gameRet_return env U (maxTime_L := maxTime_L) gq ans out_R hk (Nat.zero_add c_R1.pc ▸ hSiteQ) hDispP
                  hGqLen hOutNe hOutN1 hEnc hRelG hFrG hRetR2 hPhR2 hAOEq hOutRLt
                  (by rwa [← hBitsEq]) ⟨by rw [hAOEq]; omega, by rw [hAOEq, ← hWsLenEq]; omega⟩
                  hSO hSR hSQL hF'H0 hC0'H0 hC1'H0 hSlot1H0 hMemLoH0 hMemAdvH0 hFrH0
                  hpcEx hRelEx hOutEq hOutB hTcEx hMemOutEx hPresEx
                  (by unfold fb3aStepGlueBh at hDel; omega)
              have htR_lt : c_R1.time < (r1QueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inr gq) ans)).time ∧
                  (r1QueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inr gq) ans)).time ≤ maxTime_R1 :=
                ⟨by dsimp [r1QueryNext]; omega, htNR⟩
              have htNLe : c_n.time ≤ c_L.time + 2 * ((r1QueryNext P.w c_R1 ptr len outR outLen
                  (EncPair W₁ (.inr gq) ans)).time - c_R1.time) + st.timeDelta P st' := by
                unfold fb3aStepGlueBh at hDel; omega
              exact ⟨c_n, hF1, hF2R, htR_lt, dRetBin, htNLe, hMLoN, hMS0N, hPrN,
                hRec (st' := st') hHAns hCAns hFR_n hFitsEnd hLoopNext hRelN hpcN hTcN (by omega)⟩

/-- Unified Bank-1 `relocCallUnit2` phase recursion driving both `fb3aR1Phase_safe` and
`fb3aR1Phase_deq` from one shared step + `r1GameQSeg`/`r1GameRetSeg` proof. -/
private theorem fb3aR1Phase_rec {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : FB3AR1Env S ℓ Pt P G S_R2)
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (U : FB3AR1CallUnit P) {maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    (H : R1RecHooks (S := S) (ℓ := ℓ) (Pt := Pt) P S_R2 ansB U maxTime_R1 maxTime_L post_R1) :
    ∀ {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1 →
      ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) fuel c_R1 →
      RAMDataFits P.w c_R1.data → RAMDataFits P.w st.snap2.data →
      st.loopW S ℓ Pt S_R2 → st.rel c_R1 c_L →
      c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L →
      H.Goal st c_R1 c_L
  | 0, _, _, _, hHalts, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel + 1, st, c_R1, c_L, hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hRel, hpcL, hTcL, hTime => by
      let W₁ := WBH ℓ Pt S; let W₂ := WKI ℓ Pt S; let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
      have hwLo := G.hw_lo; have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
      have hTimeStep : c_L.time + 2 * (maxTime_R1 - c_R1.time) + fb3aStepGlueR1Mp * st.cMp + 40 ≤ maxTime_L := by
        unfold FB3AR1RunSt.timeRem at hTime; omega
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
      dsimp only at hBodyInstr; change match U.p_R1[c_R1.pc]'hpc_lt with | _ => _ at hBodyInstr
      have hOffEq : U.basePC + ((U.p_R1.take c_R1.pc).map callInstrLen2).sum = c_L.pc := hpcL.symm
      have hStepTime1 : c_R1.time + 1 ≤ maxTime_R1 := by
        by_contra hGt
        have hPre : ¬ (c_R1.time + ramInstrPreCost P.w RAMMacros.none (U.p_R1[c_R1.pc]'hpc_lt)
            c_R1.data.regs ≤ maxTime_R1) := by
          cases U.p_R1[c_R1.pc]'hpc_lt <;> simp [ramInstrPreCost] <;> omega
        exact hNoFault (by simp [ramStepWithin, List.getElem?_eq_getElem hpc_lt, hPre, supportAnsAt])
      have hStepDet : ∀ c_R1' : RAMCfg P.R₁.r,
          ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 U.p_R1 c_R1 = pure (.next c_R1') →
          ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1 = ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1' ∧
          ramRunHaltsAt W₁ P.w U.p_R1 maxTime_R1 Q_R1 S_R1 ansW1 (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1' ∧
          ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO) U.p_R1 maxTime_R1 ansW1 fuel c_R1' ∧
          RAMDataFits P.w c_R1'.data := fun c_R1' hSt => by
        have hMem : RAMStep.next c_R1' ∈ supportAnsAt (spec := W₁) ansW1
            (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 U.p_R1 c_R1) := by
          rw [hSt]; simp [supportAnsAt]
        exact ⟨by rw [ramExec_step P.w U.p_R1 maxTime_R1 c_R1 (by omega), hSt, pure_bind],
          hHalts.2.2.2.2.2 (.next c_R1') hMem, hCanon.2 (.next c_R1') hMem,
          (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMem)).1 c_R1' rfl⟩
      by_cases hDet : isDetRAMInstr (U.p_R1[c_R1.pc]'hpc_lt) = true
      · let regOf : Fin P.R₁.r → Fin P.regs := fun i => Emb1 P.hr₁ i
        have hCode : ProgAt P.prog c_L.pc (relocDetCode regOf (some (regTmp1, sBank fb3aJ0))
            U.p_R1.length U.basePC P.abortPC (callOff2 U.p_R1) (U.p_R1[c_R1.pc]'hpc_lt)) := by
          rw [← hOffEq]; cases hI : U.p_R1[c_R1.pc]'hpc_lt with
          | branch cnd _ =>
              rw [hI] at hBodyInstr
              cases cnd <;> simpa [relocDetCode, compileCallInstr2, mapCond, regOf] using hBodyInstr
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
              rw [hI] at hBodyInstr
              simpa [relocDetCode, compileCallInstr2, regOf] using hBodyInstr
          | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
        have hOffSucc : callOff2 U.p_R1 (c_R1.pc + 1) = callOff2 U.p_R1 c_R1.pc +
            (relocDetCode regOf (some (regTmp1, sBank fb3aJ0)) U.p_R1.length U.basePC
              P.abortPC (callOff2 U.p_R1) (U.p_R1[c_R1.pc]'hpc_lt)).length := by
          rw [callOff2_succ U.p_R1 hpc_lt]; cases hI : U.p_R1[c_R1.pc]'hpc_lt with
          | branch cnd _ => cases cnd <;> rfl
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rfl
          | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
        have hLenLe := relocDetCode_length_le regOf (some (regTmp1, sBank fb3aJ0)) U.p_R1.length
          U.basePC P.abortPC (callOff2 U.p_R1) _ hDet
        simp only [Option.isSome_some, ↓reduceIte] at hLenLe
        obtain ⟨c_R1', c_L', hSW, _, dL, hpc', htL', htR', htRLe, _, hRegs', hFr', hMem', hMemOut', hTc'⟩ :=
          relocDetStep_dnq (G := W₁) (w := P.w) (maxTime_L := maxTime_L) (bankBase := bankSz P.w)
            (bankSize := bankSz P.w) regOf (fun _ _ h => embStage_injective fb3aJ0 P.hr₁ (fR_injective h))
            (some (regTmp1, sBank fb3aJ0)) (callOff2 U.p_R1) (List.getElem?_eq_getElem hpc_lt)
            hDet hCode hpcL hOffSucc hRel.embR1 hRel.memR1 (fun _ h => by cases h; exact hRel.1.2.2.2.2.1)
            (fun _ i h => by cases h; exact (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) i).symm)
            (by simp) (by omega) (by omega) (fun h => hNoFault (by rw [h]; simp [supportAnsAt]))
            (fun c' hSt => ramRunHaltsAt_memOK (hStepDet c' hSt).2.1)
            (fun c' hSt => ramRunHaltsAt_pc_lt (hStepDet c' hSt).2.1)
        obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' hSW
        have hRel' : st.rel c_R1' c_L' := hRel.of_low (fun rg hrg => by
            have hRg : (rg.val < 150 ∨ 406 ≤ rg.val) ∧ rg.val ≠ 16 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg; omega
            exact hFr' rg (fun i => r1_ne_of_val (by have := i.isLt; have := P.hr₁; dsimp only [regOf]; fb3aR1_reg_val))
              (fun _ h => by cases h; r1_ne))
          (dL.preserves_ramDataFits hRel.2.1)
          (fun u hu => (hMemOut' _ (Or.inr (by omega))).trans (hRel.memR2 u hu)) hRegs' hMem'
        have hFrAll : FB3AR1Frame P c_L c_L' :=
          ⟨by simpa [show bankSz P.w + bankSz P.w = 2 * bankSz P.w by omega] using hTc',
           fun a ha => hMemOut' a (Or.inl ha),
           fun u hu => hMemOut' _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega)),
           fun rg hP => hFr' rg (fun i => isR1PreservedReg_ne_embR1 P hP i)
             (fun _ h => by cases h; exact isR1PreservedReg_ne_low P hP regTmp1 (by fb3aR1_reg_val))⟩
        exact H.onDet hEx dL (by omega) (by omega) hFrAll
          (fb3aR1Phase_rec env ansB hAnsLe U H hH' hC' hF' hFitsSnap hLoop hRel' hpc'
            (r1_tc_sub hTcL hFrAll.1) (by omega))
      cases hI : U.p_R1[c_R1.pc]'hpc_lt with
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
          simp [hI, isDetRAMInstr] at hDet
      | rand d s =>
          rw [hI] at hBodyInstr; dsimp only at hBodyInstr
          have hp_R : U.p_R1[c_R1.pc]? = some (.rand d s) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
          have hp_L : P.prog[c_L.pc]? = some (.rand (Emb1 P.hr₁ d) (Emb1 P.hr₁ s)) := by
            rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
          have hFitS : Fits P.w (c_R1.data.regs s) := hFitsR.1 s
          let nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r := fun v =>
            ⟨c_R1.pc + 1, c_R1.data.set d v.val, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
          let nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs := fun v =>
            ⟨c_L.pc + 1, c_L.data.set (Emb1 P.hr₁ d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
          refine H.onRand d s nextR1 nextL hp_L (hRel.embR1 s) hFitS (by omega) (fun _ => rfl)
            (fb3aRamExec_rand_raw (spec := W₁) P.w maxTime_R1 c_R1 hp_R hStepTime1 hFitS)
            (simulateQ_ramExec_rand' (spec := W₂) (ansB := ansB) P.w maxTime_L c_L hp_L (hRel.embR1 s)
              (by omega) hFitS) fun v => ?_
          have hvFit : Fits P.w v.val := by unfold Fits at hFitS ⊢; omega
          have hMemV : RAMStep.next (nextR1 v) ∈ supportAnsAt (spec := W₁) ansW1
              (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 U.p_R1 c_R1) := by
            unfold ramStepWithin ramStep
            simp only [hp_R, ramInstrPreCost, hStepTime1, ↓reduceIte, bind_assoc, supportAnsAt,
              simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, by simp [restrictAnsAt], by simp [hvFit, nextR1, show c_R1.time < maxTime_R1 by omega]⟩
          have hFrV : FB3AR1Frame P c_L (nextL v) :=
            ⟨Finset.subset_union_left, fun _ _ => rfl, fun _ _ => rfl,
             fun rg hP => by simp [nextL, RAMData.set, Function.update_of_ne (isR1PreservedReg_ne_embR1 P hP d)]⟩
          exact ⟨by dsimp [nextR1]; omega, by dsimp [nextL, nextR1]; omega, hFrV,
            fb3aR1Phase_rec env ansB hAnsLe U H (hHalts.2.2.2.2.2 (.next (nextR1 v)) hMemV)
              (hCanon.2 (.next (nextR1 v)) hMemV)
              ((ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMemV)).1 (nextR1 v) rfl)
              hFitsSnap hLoop (hRel.set_embR1 d hvFit (nextR1 v) (nextL v) rfl rfl)
              (by dsimp [nextL, nextR1]; rw [hpcL, callOff2_succ U.p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
              (r1_tc_sub hTcL hFrV.1) (by dsimp [nextL, nextR1]; omega)⟩
      | «macro» id ptr len outR outLen =>
          exfalso
          have hp_R : U.p_R1[c_R1.pc]? = some (.«macro» id ptr len outR outLen) := by
            rw [List.getElem?_eq_getElem hpc_lt, hI]
          exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, RAMMacros.none, supportAnsAt])
      | halt ptr len =>
          rw [hI] at hBodyInstr; dsimp only at hBodyInstr
          obtain ⟨m, hm, hJmpH, hSiteH⟩ := hBodyInstr
          have hp_R : U.p_R1[c_R1.pc]? = some (.halt ptr len) :=
            by rw [List.getElem?_eq_getElem hpc_lt, hI]
          have hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 := by
            by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hN, supportAnsAt])
          have hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) := by
            by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hN, supportAnsAt])
          let nw := wordsFor P.w (c_R1.data.regs len)
          let out_R1 := unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)
          let c_R1_end : RAMCfg P.R₁.r :=
            { c_R1 with
              time := c_R1.time + 1 + nw
              touched := c_R1.touched ∪ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw) }
          have hStepH : ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 U.p_R1 c_R1 =
              pure (.halt out_R1 c_R1_end) := by
            simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, nw, out_R1, c_R1_end, Nat.add_assoc]
          obtain ⟨_, _, _, hMemEnd, hPostEnd⟩ :=
            hHalts.2.2.2.2.2 (.halt out_R1 c_R1_end) (by rw [hStepH]; simp [supportAnsAt])
          have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw), x < bankSz P.w :=
            fun x hx => hMemEnd x (Finset.mem_union_right _ hx)
          have hPtrLt : c_R1.data.regs len ≠ 0 → c_R1.data.regs ptr < bankSz P.w := fun hne => by
            have hpos := r1_wordsFor_pos (w := P.w) (by omega) hne
            exact hRangeIn (c_R1.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by dsimp [nw]; omega⟩)
          let c_st : RAMCfg P.regs := ⟨hStubsBase + 5 * m, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
          have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st :=
            dnq_jump c_L (by rw [← hOffEq]; simpa using hJmpH 0 (by simp)) (by omega)
          have hHStubP := compileCallHStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w) U.exitPC
            hStubsBase hSites hHStubsP m hm
          rw [hSiteH] at hHStubP
          obtain ⟨c_ex, dStub, hpcEx, hmemEx, _, htcEx, htEx, hAPEx, hALEx, hFrEx⟩ :=
            compileCallHStub_detNonQuery P G (maxTime := maxTime_L) hHStubP c_st rfl hRel.1.1
              (fun hne => by rw [hRel.embR1 ptr]; rw [hRel.embR1 len] at hne; exact hPtrLt hne)
              (by dsimp [c_st]; omega)
          rw [hRel.embR1 len, hRel.embR1 ptr] at hAPEx; rw [hRel.embR1 len] at hALEx
          have hRelEnd : st.rel c_R1_end c_ex :=
            hRel.of_frame [regAPtr, regALen]
              (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrEx rg h.1 h.2)
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl <;> constructor <;> fb3aR1_reg_val)
              ((dJmp.trans dStub).preserves_ramDataFits hRel.2.1) (fun _ => rfl)
              (fun u hu => by rw [hmemEx]; exact hRel.memR2 u hu)
              (fun u hu => by rw [hmemEx]; exact hRel.memR1 u hu)
          have hOutB : bankSz P.w ≤ c_ex.data.regs regAPtr ∧
              c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w := by
            rw [hAPEx, hALEx]; by_cases hl0 : c_R1.data.regs len = 0
            · simp [hl0, wordsFor_zero]; omega
            · simp only [hl0, ↓reduceIte]
              have hpos := r1_wordsFor_pos (w := P.w) (by omega) hl0
              have hEnd := hRangeIn (c_R1.data.regs ptr + nw - 1)
                (Finset.mem_Ico.2 ⟨by dsimp [nw]; omega, by dsimp [nw]; omega⟩)
              dsimp [nw] at hEnd; omega
          exact H.onHalt (by rw [ramExec_step P.w U.p_R1 maxTime_R1 c_R1 (by omega), hStepH, pure_bind])
            (dJmp.trans dStub)
            ⟨hpcEx, hPostEnd, hFitsR, hFitsSnap, hLoop, hRelEnd,
             by rw [hmemEx, hAPEx, hALEx, Nat.add_comm (bankSz P.w)]
                exact unpackWords_bank_eq hRel.memR1 hRangeIn,
             hOutB, ⟨by dsimp [c_R1_end]; omega, by dsimp [c_R1_end]; omega⟩, st.le_refl,
             by rw [st.timeDelta_self]; dsimp [c_st, c_R1_end] at htEx ⊢; omega,
             fun a ha => hTcL a (htcEx ▸ ha), fun _ _ => by rw [hmemEx], fun _ _ => by rw [hmemEx],
             fun rg hP => hFrEx rg (isR1PreservedReg_ne_low P hP regAPtr (by fb3aR1_reg_val))
               (isR1PreservedReg_ne_low P hP regALen (by fb3aR1_reg_val))⟩
      | query ptr len outR outLen =>
          rw [hI] at hBodyInstr; dsimp only at hBodyInstr
          obtain ⟨k, hk, hJmpQ, hSiteQ⟩ := hBodyInstr
          exact fb3aR1Phase_step_query env ansB hAnsLe U H hHalts hCanon hFitsR hFitsSnap hLoop
            hRel hpcL hTcL hTime hQStubsP hDispP hpc_lt hI hk (by simpa only [Nat.zero_add] using hJmpQ) hSiteQ
            (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 => fb3aR1Phase_rec env ansB hAnsLe U H h1 h2 h3 h4 h5 h6 h7 h8 h9)

private theorem r1Mp_short_of_sum {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {mp : (MPrimGA ℓ Pt).Domain} {a : (MPrimGA ℓ Pt).Range mp}
    (h : ShortAnsAt (WKI ℓ Pt S) (AnsKI ℓ Pt S) (.inl mp) a) :
    ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mp a := by
  change (false :: BitCodec.encode (⟨mp, a⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length ≤
    (false :: BitCodec.encode mp).length + mprimAnsBudget ℓ mp at h
  change (BitCodec.encode (⟨mp, a⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length ≤
    (BitCodec.encode mp).length + mprimAnsBudget ℓ mp
  simp at h ⊢; omega

/-- Parametric `SafeFromP` (`noHkdf : Bool`) phase lifting for Bank-1 `relocCallUnit2`
(`r1InitSeg`, `r1HandleSeg`, `r1FinSeg`), instantiated from `fb3aR1Phase_rec`. -/
theorem fb3aR1Phase_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : FB3AR1Env S ℓ Pt P G S_R2)
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (U : FB3AR1CallUnit P)
    {noHkdf : Bool} {maxTime_R1 Q_R1 S_R1 maxTime_L W_other : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1)
    (hCanon : ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
      U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) fuel c_R1)
    (hZeroMp : noHkdf = true → IsQueryBoundP (simulateQ (restrictAnsAt (spec := WBH ℓ Pt S)
        (AnsBH ℓ Pt S))
        (ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1))
      (fun t => liftPred (clsPredTwoSum 0) t = true) 0)
    (hFitsR : RAMDataFits P.w c_R1.data) (hFitsSnap : RAMDataFits P.w st.snap2.data)
    (hLoop : st.loopW S ℓ Pt S_R2)
    (hNoLoop : noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st.fuelBh st.c0 st.c1 st.snap2)
    (hRel : st.rel c_R1 c_L) (hpcL : c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L)
    (hExit : ∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs) (st_ex : FB3AR1RunSt P),
      FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 U.exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
      (noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st_ex.fuelBh st_ex.c0 st_ex.c1 st_ex.snap2) →
      SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + 4096 * st_ex.cMp + st_ex.wR2) c_ex noHkdf) :
    SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + 4096 * st.cMp + st.wR2) c_L noHkdf := by
  let W₁ := WBH ℓ Pt S
  let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
  let hooks : R1RecHooks (S := S) (ℓ := ℓ) (Pt := Pt) P S_R2 ansB U maxTime_R1 maxTime_L post_R1 :=
    { Goal := fun st c_R1 c_L =>
        (noHkdf = true → IsQueryBoundP (SimAns W₁ ansW1
          (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1)) (fun t => liftPred (clsPredTwoSum 0) t = true) 0) →
        (noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st.fuelBh st.c0 st.c1 st.snap2) →
        (∀ out_R1 c_R1_end c_ex st_ex,
          FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 U.exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
          (noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st_ex.fuelBh st_ex.c0 st_ex.c1 st_ex.snap2) →
          SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + 4096 * st_ex.cMp + st_ex.wR2) c_ex noHkdf) →
        SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + 4096 * st.cMp + st.wR2) c_L noHkdf
      onDet := fun {st _ _ _ _} hExecR dNQ hTR hTL hFr hRec hZ hNL hEx =>
        SafeFromP.of_detNonQuery dNQ (hRec (fun h => hExecR ▸ hZ h) hNL fun _ _ _ _ hE =>
          hEx _ _ _ _ (hE.lift hTR st.le_refl (by rw [st.timeDelta_self]; omega) hFr.2.1 hFr.2.2.1 hFr.2.2.2))
      onRand := fun {st c_R1 _} _ s nextR1 _ hpL hRegS hFitS hTimeL hNLDef hExecR _ hBr hZ hNL hEx =>
        SafeFromP.of_rand hpL hTimeL (by rw [hRegS]; exact hFitS) fun v => by
          let v' : Fin (c_R1.data.regs s + 1) := ⟨v.val, by rw [← hRegS]; exact v.isLt⟩
          obtain ⟨hTR, hTL, hFr, hRec⟩ := hBr v'
          have hZV : noHkdf = true → IsQueryBoundP (SimAns W₁ ansW1
              (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (nextR1 v')))
              (fun t => liftPred (clsPredTwoSum 0) t = true) 0 := fun h => by
            have h0 := hZ h; rw [hExecR, simulateQ_bind, simulateQ_spec_query] at h0
            simp only [restrictAnsAt] at h0
            have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 v'
            have hF0 : liftPred (clsPredTwoSum 0) (Sum.inl (c_R1.data.regs s) : (unifSpec + MainSecurity.specAnsAt W₁ ansW1).Domain) = false := rfl
            rw [hF0] at h1; simpa using h1
          rw [← hNLDef v']
          exact hRec hZV hNL fun _ _ _ _ hE =>
            hEx _ _ _ _ (hE.lift hTR st.le_refl (by rw [st.timeDelta_self]; omega) hFr.2.1 hFr.2.2.1 hFr.2.2.2)
      onHalt := fun _ dNQ hE _ hNL hEx => SafeFromP.of_detNonQuery dNQ (hEx _ _ _ _ hE hNL)
      onMpAbort := fun _ _ _ _ _ _ _ _ _ _ _ dAb hpcAb hSysAb hTcAb htAb _ _ _ =>
        SafeFromP.of_detNonQuery dAb (abortSeg_safe_and_exec_gen (n_ki := P.n_ki) (noHkdf := noHkdf)
          G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo P.prog_segments.2.1 ansB _ hpcAb hSysAb.1 hSysAb.2.1 hTcAb (by omega)).1
      onMpStep := fun {st c_R1 _ c_q} mp rem _ _ _ _ _ _ _ hcPos hpR hpreR hFitsInR hDecR dPre hpL hpreL hFitsInL hDecL _ hBr hZ hNL hEx => by
        have hNoNH : noHkdf = true → False := fun h => by
          have h0 := hZ h
          rw [fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR, simulateQ_bind, simulateQ_spec_query] at h0
          simp only [restrictAnsAt, bind_map_left] at h0
          rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).1 with hF | hPos
          exact hF rfl; omega
        have hZero : (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)).head? = some false := by
          cases hbs : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) with
          | nil => rw [hbs] at hDecL; simp [BitCodec.decode] at hDecL
          | cons b tl =>
              cases b with
              | false => rfl
              | true =>
                  rw [hbs] at hDecL
                  change (BitCodec.decode (α := (keyIndSpec S).Domain) tl).map (fun (x, r) => (Sum.inr x, r)) =
                    some (.inl mp, rem) at hDecL
                  cases hd0 : BitCodec.decode (α := (keyIndSpec S).Domain) tl <;> simp [hd0] at hDecL
        refine SafeFromP.of_detNonQuery dPre (SafeFromP.of_query (q := .inl mp) hpL hpreL hFitsInL hDecL ?_ (fun ans => ?_) (fun h => False.elim (hNoNH h)))
        · cases hbs : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) with
          | nil => rw [hbs] at hZero; simp at hZero
          | cons b tl =>
              rw [hbs] at hZero
              simp only [List.head?_cons, Option.some.injEq] at hZero
              subst hZero; trivial
        · obtain ⟨hcAfterEq, _, hF1, _, hF2L, hAT, dPost, hW4096, htR, htL, hFr, hRec⟩ := hBr ans
          dsimp only [r1QueryNext] at hcAfterEq
          refine ⟨hF1, hF2L, by rw [← hcAfterEq]; exact hAT, ?_⟩
          simp only [hZero, ↓reduceIte]; refine ⟨by omega, ?_⟩; rw [← hcAfterEq]
          have hDel := FB3AR1RunSt.timeDelta_decMp (P := P) hcPos
          refine SafeFromP.of_detNonQuery dPost (SafeFromP.mono_words (W₁ := W_other + 4096 * st.decMp.cMp + st.decMp.wR2) ?_ (by dsimp [FB3AR1RunSt.decMp]; omega))
          exact hRec (fun h => False.elim (hNoNH h)) hNL fun _ _ _ _ hE =>
            hEx _ _ _ _ (hE.lift (by omega) st.decMp_le (by omega) hFr.2.1 hFr.2.2.1 hFr.2.2.2)
      onGameQNone := fun _ _ _ _ _ _ _ _ _ _ _ _ dAb hpcAb hSysAb hTcAb htAb _ _ _ =>
        SafeFromP.of_detNonQuery dAb (abortSeg_safe_and_exec_gen (n_ki := P.n_ki) (noHkdf := noHkdf)
          G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo P.prog_segments.2.1 ansB _ hpcAb hSysAb.1 hSysAb.2.1 hTcAb (by omega)).1
      onGameQSome := fun {st c_R1 _ c_h0 c_R0} gq _ ptr len outR outLen fuel' c0' c1' tH cH wH
          hpR hpreR hFitsInR hDecR hGqLen hFuelEq hKindPos hC0Eq hC1Eq _ htHDecl htHLe hcHLe hwHLe
          hLoad dToH0 hpcH0 hc0t hTime1 _ hTcH0 hFR0 hRelH0 hHH hCan hCnt hWds retCont hZ hNL hEx => by
        obtain ⟨_, _, _, _, _, hHandleP, _⟩ := P.prog_segments
        have hNoHExec : noHkdf = true → NoMPrimHkdfFree (SimAns (WKI ℓ Pt S) ansB
              (ramExec (spec := WKI ℓ Pt S) P.w P.R₂.handleP tH c_R0)) := fun hNH => by
          have h1 := ((hFuelEq ▸ hNL hNH).2 gq hGqLen hKindPos).1
          rwa [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, noMPrimHkdfFree_map_iff] at h1
        refine SafeFromP.of_detNonQuery dToH0 (SafeFromP.mono_words (W₁ := (W_other + 4096 * st.cMp + (st.wR2 - wH)) + wH) ?_ (by omega))
        exact fb3aR2Phase_safeP P G (phIdx := 1) (by decide) rfl env.hLen40_R2 env.hnKiFit hHandleP
          hHH hCan hCnt hWds hNoHExec hFR0 hRelH0 hpcH0 hTcH0 hTime1
          fun out_R c_R_end c_ex caps_ex _ _ hMemR hpcEx hPost hFitsEnd hRelEx hOutEq hOutB _ _
              hCapExLe htEx hTcEx hMemOutEx hPresEx => by
            by_cases hOutNil : out_R = []
            · have hOL0 : c_ex.data.regs regOutLen = 0 := by
                have h := unpackWords_length (w := P.w) (by have := G.hw_lo; omega) c_ex.data.mem
                  (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
                rw [hOutEq, hOutNil] at h; simpa using h.symm
              obtain ⟨c_ab, dAb0, hpcAb, hDataAb, hTcAb, htAb⟩ :=
                r1GameRetSeg_abort_zero P (maxTime := maxTime_L) c_ex hpcEx hRelEx.1.1 hOL0 (by rw [hc0t] at htEx; omega)
              exact SafeFromP.of_detNonQuery dAb0 (abortSeg_safe_and_exec_gen (n_ki := P.n_ki) (noHkdf := noHkdf)
                G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo P.prog_segments.2.1 ansB c_ab hpcAb
                (hDataAb ▸ hRelEx.1.1) (hDataAb ▸ hRelEx.1.2.1) (hTcAb ▸ hTcEx) (by rw [hc0t] at htEx; omega)).1
            · obtain ⟨⟨ans, hEnc⟩, hOutLenLe, _, hLoop'⟩ := hPost hOutNil
              rw [← hC0Eq, ← hC1Eq] at hLoop'
              have hNoLoop' : noHkdf = true →
                  KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ fuel' c0' c1' ⟨c_R_end.data, c_R_end.touched⟩ := fun hNH => by
                have hMemEval : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot P.R₂.r)) ∈
                    support (SimAns (WKI ℓ Pt S) ansB
                      (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.handleP
                        (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq) st.snap2 (BitCodec.encode gq))) := by
                  rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, support_map, Set.mem_image]
                  exact ⟨some (out_R, c_R_end), hMemR, rfl⟩
                have h := ((hFuelEq ▸ hNL hNH).2 gq hGqLen hKindPos).2 (out_R, ⟨c_R_end.data, c_R_end.touched⟩) hMemEval
                rwa [← hC0Eq, ← hC1Eq] at h
              obtain ⟨c_n, hF1, hF2R, htR, dRetBin, htN, hMLoN, hMS0N, hPrN, hRec⟩ :=
                retCont ans out_R c_R_end c_ex caps_ex hOutNil hEnc hOutLenLe hLoop' hFitsEnd hpcEx hRelEx
                  hOutEq hOutB hCapExLe (by rw [hc0t] at htEx; omega) hTcEx hMemOutEx hPresEx
              have hZeroNext : noHkdf = true → IsQueryBoundP (SimAns W₁ ansW1
                  (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (r1QueryNext P.w c_R1 ptr len outR outLen
                    (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')))))
                  (fun t => liftPred (clsPredTwoSum 0) t = true) 0 := fun hNH => by
                have hShortW1 : ShortAnsAt W₁ ansW1 (.inr gq) ans := by
                  change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤
                    (true :: BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
                  rw [hEnc]; simp; omega
                have h0 := hZ hNH
                rw [fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR,
                  simulateQ_bind, simulateQ_spec_query] at h0
                simp only [restrictAnsAt, bind_map_left] at h0
                have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 ⟨ans, hShortW1⟩
                have hCond : Fits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ∧
                    Fits P.w (c_R1.data.regs outR + (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) ∧
                    c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) + (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ maxTime_R1 :=
                  ⟨hF1, hF2R, htR.2⟩
                simp only [liftPred, clsPredTwoSum, Bool.false_eq_true, ↓reduceIte, hCond, and_self] at h1; exact h1
              exact SafeFromP.of_detNonQuery dRetBin
                (SafeFromP.mono_words (W₁ := W_other + 4096 * st.cMp + (st.wR2 - wH))
                  (hRec hZeroNext hNoLoop' fun _ _ _ _ hE =>
                    hEx _ _ _ _ (hE.lift (by omega) (FB3AR1RunSt.stepBh_le hFuelEq hCapExLe) htN hMLoN hMS0N hPrN))
                  (by omega)) }
  exact fb3aR1Phase_rec env ansB hAnsLe U hooks hHalts hCanon hFitsR hFitsSnap hLoop hRel hpcL hTcL hTime hZeroMp hNoLoop hExit

/-- `DEqS` phase simulation for Bank-1 `relocCallUnit2` (`r1InitSeg`, `r1HandleSeg`, `r1FinSeg`),
instantiated from `fb3aR1Phase_rec`. -/
theorem fb3aR1Phase_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : FB3AR1Env S ℓ Pt P G S_R2)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (U : FB3AR1CallUnit P) {maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {K_rest : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + (WBH ℓ Pt S)) Bool}
    {K_exit : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P → OCAnsKI S Bool}
    (hAbsExit : ∀ o, DEqKI S (pure false) (K_exit (o, none)))
    {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1)
    (hCanon : ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
      U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) fuel c_R1)
    (hMpBnd : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
        (ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1 >>= K_rest))
      (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp)
    (hFitsR : RAMDataFits P.w c_R1.data) (hFitsSnap : RAMDataFits P.w st.snap2.data)
    (hLoop : st.loopW S ℓ Pt S_R2)
    (hObsLoop : KindObsLoop S ℓ MP P.w P.nIO P.R₂ st.fuelBh st.c0 st.c1 st.snap2)
    (hRel : st.rel c_R1 c_L) (hpcL : c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L)
    (hExit : ∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs) (st_ex : FB3AR1RunSt P),
      FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 U.exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
      some (out_R1, c_R1_end) ∈ supportHonest (fb3aHonestW P.w S ℓ Pt)
        (ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1) →
      IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt)) (K_rest (some (out_R1, c_R1_end))))
        (fun t => liftPred (clsPredTwoSum 0) t = true) st_ex.cMp →
      KindObsLoop S ℓ MP P.w P.nIO P.R₂ st_ex.fuelBh st_ex.c0 st_ex.c1 st_ex.snap2 →
      DEqKI S (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
          (decodeExecBool <$> simulateQ (restrictAnsAt (spec := WKI ℓ Pt S) (AnsKI ℓ Pt S))
            (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_ex)))
        (K_exit (some (out_R1, c_R1_end), st_ex.obs))) :
    DEqKI S (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
        (decodeExecBool <$> simulateQ (restrictAnsAt (spec := WKI ℓ Pt S) (AnsKI ℓ Pt S))
          (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_L)))
      (SimAns (keyIndSpec S) (keyIndAnsBudget S) ((simulateQ (fb3aObsLiftImpl P MP)
          (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1))).run st.obs) >>= K_exit) := by
  let W₁ := WBH ℓ Pt S; let W₂ := WKI ℓ Pt S
  let ansK := keyIndAnsBudget S
  let ansB : W₂.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let hooks : R1RecHooks (S := S) (ℓ := ℓ) (Pt := Pt) P S_R2 ansB U maxTime_R1 maxTime_L post_R1 :=
    { Goal := fun st c_R1 c_L =>
        IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
            (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1 >>= K_rest))
          (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp →
        KindObsLoop S ℓ MP P.w P.nIO P.R₂ st.fuelBh st.c0 st.c1 st.snap2 →
        (∀ out_R1 c_R1_end c_ex st_ex,
          FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 U.exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
          some (out_R1, c_R1_end) ∈ supportHonest (fb3aHonestW P.w S ℓ Pt)
            (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1) →
          IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt)) (K_rest (some (out_R1, c_R1_end))))
            (fun t => liftPred (clsPredTwoSum 0) t = true) st_ex.cMp →
          KindObsLoop S ℓ MP P.w P.nIO P.R₂ st_ex.fuelBh st_ex.c0 st_ex.c1 st_ex.snap2 →
          DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
            (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
              (decodeExecBool <$> SimAns W₂ ansB
                (ramExec (spec := W₂) P.w P.prog maxTime_L c_ex)))
            (K_exit (some (out_R1, c_R1_end), st_ex.obs))) →
        DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
          (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
            (decodeExecBool <$> SimAns W₂ ansB (ramExec (spec := W₂) P.w P.prog maxTime_L c_L)))
          (SimAns (keyIndSpec S) ansK ((simulateQ (fb3aObsLiftImpl P MP)
              (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 c_R1))).run st.obs) >>= K_exit)
      onDet := fun {st _ _ _ _} hExecR dNQ hTR hTL hFr hRec hMp hObs hEx => by
        rw [dNQ.ramExec_eq, hExecR]; rw [hExecR] at hMp
        exact hRec hMp hObs fun _ _ _ _ hE hHon =>
          hEx _ _ _ _ (hE.lift hTR st.le_refl (by rw [st.timeDelta_self]; omega) hFr.2.1 hFr.2.2.1 hFr.2.2.2) (hExecR.symm ▸ hHon)
      onRand := fun {st c_R1 _} _ s nextR1 _ _ _ _ _ _ hExecR hSimL hBr hMp hObs hEx => by
        rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query, hExecR]
        rw [hExecR, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMp
        have hSimUnif : fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK (.inl (c_R1.data.regs s)) =
            liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl (c_R1.data.regs s))) := by
          simpa [ansK, restrictAnsAt, simMPrimAdv] using (fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr
            (W := keyIndSpec S) ansK (OracleSpec.query (spec := unifSpec + W₂) (.inl (c_R1.data.regs s)))).symm
        have hRHS_unif :
            SimAns (keyIndSpec S) ansK
              ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inl (c_R1.data.regs s))) >>=
                    fun v => ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (nextR1 v)))).run st.obs) >>= K_exit =
            liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl (c_R1.data.regs s))) >>= fun v =>
              SimAns (keyIndSpec S) ansK
                ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (nextR1 v)))).run st.obs) >>= K_exit :=
                      by
          rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
          change SimAns (keyIndSpec S) ansK
              ((fun v => (v, st.obs)) <$> (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl (c_R1.data.regs s))) :
                OComp (keyIndSpec S) _)) >>= _ = _
          simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]; rfl
        rw [hSimUnif, hRHS_unif]
        refine DEqS.bind (DEqS.refl _) fun v => ?_
        obtain ⟨hTR, hTL, hFr, hRec⟩ := hBr v
        have hMpV : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
            (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (nextR1 v) >>= K_rest))
            (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp := by
          have h0 : liftPred (clsPredTwoSum 0) (Sum.inl (c_R1.data.regs s) : (unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)).Domain) = false := rfl
          have hqb := ((isQueryBoundP_query_bind_iff (fun t => liftPred (clsPredTwoSum 0) t = true) _ _ _).1
            (by simpa [restrictHonest] using hMp : IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)) (.inl (c_R1.data.regs s))) >>= _) _ st.cMp)).2 v
          rw [h0] at hqb; simpa using hqb
        exact hRec hMpV hObs fun _ _ _ _ hE hHon =>
          hEx _ _ _ _ (hE.lift hTR st.le_refl (by rw [st.timeDelta_self]; omega) hFr.2.1 hFr.2.2.1 hFr.2.2.2)
            (by rw [hExecR]; simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
                exact ⟨v, by simp [restrictHonest], hHon⟩)
      onHalt := fun hExecR dNQ hE hMp hObs hEx => by
        rw [dNQ.ramExec_eq, hExecR]; rw [hExecR, pure_bind] at hMp
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hEx _ _ _ _ hE (by rw [hExecR]; simp [supportHonest]) hMp hObs
      onMpAbort := fun {st c_R1 _ _} _ _ _ _ _ _ hc0 hpR hpreR hFitsInR hDecR _ _ _ _ _ hMp _ _ => by
        exfalso
        rw [fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR,
          bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMp
        simp only [restrictHonest, bind_map_left] at hMp
        rcases ((isQueryBoundP_query_bind_iff (fun t => liftPred (clsPredTwoSum 0) t = true) _ _ _).1 hMp).1 with hF | hPos
        · exact hF rfl
        · omega
      onMpStep := fun {st c_R1 _ _} mp _ ptr len outR outLen nextR1 _ _ hcPos hpR hpreR hFitsInR hDecR _ _ _ _ _ hSimL hBr hMp hObs hEx => by
        have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
        rw [hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMp
        simp only [restrictHonest, bind_map_left] at hMp
        rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query, hRaw,
          fb3aObsLift_simMPrim_query_inl P hPt MP hP hSpqr mp _ st.obs, bind_assoc]
        refine DEqS.bind (DEqS.refl _) fun ans => ?_
        obtain ⟨_, hNR, hF1, hF2R, _, _, _, _, htR, htL, hFr, hRec⟩ := hBr ans
        have hCond : Fits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ∧
            Fits P.w (c_R1.data.regs outR + (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) ∧
            c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) + (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ maxTime_R1 :=
          ⟨hF1, hF2R, by rw [hNR] at htR; exact htR.2⟩
        have hMpSh : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mp ans.1 := r1Mp_short_of_sum ans.2
        have hMpNext : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
            (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (nextR1 ans) >>= K_rest))
            (fun t => liftPred (clsPredTwoSum 0) t = true) st.decMp.cMp := by
          have hqb := ((isQueryBoundP_query_bind_iff (fun t => liftPred (clsPredTwoSum 0) t = true) _ _ _).1 hMp).2 ⟨ans.1, hMpSh⟩
          have hTrue : liftPred (clsPredTwoSum 0) (Sum.inr (Sum.inl mp) : (unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)).Domain) = true := rfl
          rw [hTrue] at hqb; simp only [↓reduceIte, hCond, and_self] at hqb; rw [hNR]; exact hqb
        simp only [hCond, and_self, ↓reduceIte]
        have hDel := FB3AR1RunSt.timeDelta_decMp (P := P) hcPos
        have hNR' : r1QueryNext P.w c_R1 ptr len outR outLen (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')) = nextR1 ans := hNR.symm
        dsimp only [r1QueryNext] at hNR'; rw [hNR']
        exact hRec hMpNext hObs fun _ _ _ _ hE hHon =>
          hEx _ _ _ _ (hE.lift (by omega) st.decMp_le (by omega) hFr.2.1 hFr.2.2.1 hFr.2.2.2)
            (by rw [hRaw]; simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans.1, by simp only [simulateQ_spec_query, restrictHonest, support_map, Set.mem_image]; exact ⟨⟨ans.1, hMpSh⟩, by simp, rfl⟩,
                  by simp only [hCond, and_self, ↓reduceIte]; rw [hNR']; exact hHon⟩)
      onGameQNone := fun {st c_R1 _ c_ab} gq _ ptr len outR outLen hpR hpreR hFitsInR hDecR hGqLen hSt dAb hpcAb hSysAb hTcAb htAb _ _ _ => by
        rw [dAb.ramExec_eq, fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR]
        obtain ⟨_, hAb⟩ := (abortSeg_safe_and_exec P G (maxTime := maxTime_L) (W_rem := 0) ansB c_ab hpcAb hSysAb.1 hSysAb.2.1 hTcAb (by omega)).2
        rw [hAb, simulateQ_pure, map_pure, simulateQ_pure]
        change DEqS _ (pure false) (SimAns (keyIndSpec S) ansK
          ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) >>= _))).run st.obs) >>= K_exit)
        rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
        have hQ1 : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) : OComp W₁ _) =
            (liftM (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr gq)) : OComp (BhGA S ℓ) _) :=
              by rw [simulateQ_spec_query]; rfl
        rw [hQ1, simulateQ_spec_query]
        change DEqS _ (pure false) (SimAns (keyIndSpec S) ansK ((fb3aObsHandleImpl P S MP gq).run st.obs) >>= _)
        dsimp only [fb3aObsHandleImpl, FB3AR1RunSt.obs]
        simp only [hGqLen, ↓reduceIte, StateT.run_mk, hSt, simulateQ_pure, pure_bind]
        exact fb3aObsLift_none_deq P MP _ hAbsExit
      onGameQSome := fun {st c_R1 _ c_h0 c_R0} gq _ ptr len outR outLen fuel' c0' c1' tH cH wH
          hpR hpreR hFitsInR hDecR hGqLen hFuelEq hKindPos hC0Eq hC1Eq hSt htHDecl htHLe hcHLe hwHLe
          hLoad dToH0 hpcH0 hc0t hTime1 _ hTcH0 hFR0 hRelH0 hHH hCan hCnt hWds retCont hMp hObs hEx => by
        have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
        rw [hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMp
        simp only [restrictHonest, bind_map_left] at hMp
        let contR1 : (BhGA S ℓ).Range gq → OComp W₁ (Option (List Bool × RAMCfg P.R₁.r)) := fun a =>
          let bits := BitCodec.encode (⟨.inr gq, a⟩ : Σ q' : W₁.Domain, W₁.Range q')
          let ws := packBits P.w bits; let nw := wordsFor P.w (c_R1.data.regs len)
          if Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧
            c_R1.time + 1 + nw + ws.length ≤ maxTime_R1 then
            ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (r1QueryNext P.w c_R1 ptr len outR outLen bits)
          else pure none
        rw [dToH0.ramExec_eq, hRaw]
        let K_state : (BhGA S ℓ).Range gq × FB3AObsState P →
          OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool := fun p =>
          SimAns (keyIndSpec S) ansK
            ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (contR1 p.1))).run p.2) >>= K_exit
        have hRHS_gq :
            SimAns (keyIndSpec S) ansK
              ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) >>= contR1))).run st.obs) >>= K_exit =
            SimAns (keyIndSpec S) ansK ((fb3aObsHandleImpl P S MP gq).run st.obs) >>= K_state := by
          rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
          have hQ1 : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) : OComp W₁ _) =
              (liftM (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr gq)) : OComp (BhGA S ℓ) _) :=
                by rw [simulateQ_spec_query]; rfl
          rw [hQ1, simulateQ_spec_query]; rfl
        change DEqS _ _ (SimAns (keyIndSpec S) ansK
          ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq))) >>= contR1))).run st.obs) >>= K_exit)
        rw [hRHS_gq]
        obtain ⟨_, _, _, _, _, hHandleP, _⟩ := P.prog_segments
        dsimp only [fb3aObsHandleImpl, FB3AR1RunSt.obs]
        simp only [hGqLen, ↓reduceIte, StateT.run_mk, hSt, simulateQ_bind, bind_assoc]
        let F_hdl : List Bool → RAMSnapshot P.R₂.r → SixCaps →
          OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
          fun out_R snap' caps' =>
            if out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length then K_state (bhDfltWF S ℓ gq, none)
            else K_state ((bhGame S ℓ).decR gq out_R, some (snap', caps', fuel', c0', c1'))
        have hPhaseDeq := fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 1) (by decide) rfl
          env.hLen40_R2 env.hnKiFit hHandleP (maxTime_L := maxTime_L) (F_cont := F_hdl)
          hHH hCan hCnt hWds hFR0 hRelH0 hpcH0 hTcH0 hTime1
          fun out_R c_R_end c_ex caps_ex hMemS hpcEx hPost hFitsEnd hRelEx hOutEq hOutB hCapExLe htEx hTcEx hMemOutEx hPresEx => by
            have hMemCap : some ((out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot P.R₂.r)), caps_ex) ∈
                support (SimAns (keyIndSpec S) ansK
                  (fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none
                    P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq) st.snap2 (BitCodec.encode gq)) st.caps)) := by
              rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ st.caps,
                fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, runRestrictedSixCaps_map, simulateQ_map, support_map, Set.mem_image]
              exact ⟨some (some (out_R, c_R_end), caps_ex), hMemS, rfl⟩
            obtain ⟨hNeObs, ⟨ans, hEnc, hDec⟩, hOutLenLe, _, hObsLoop'⟩ :=
              (hFuelEq ▸ hObs) gq hGqLen hKindPos _ (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
            rw [← hC0Eq, ← hC1Eq] at hObsLoop'
            obtain ⟨_, _, hWfObs, hLoop'⟩ := hPost hNeObs; rw [hDec] at hWfObs
            rw [← hC0Eq, ← hC1Eq] at hLoop'
            obtain ⟨c_n, hF1, hF2R, htR, dRetBin, htN, hMLoN, hMS0N, hPrN, hRec⟩ :=
              retCont ans out_R c_R_end c_ex caps_ex hNeObs hEnc hOutLenLe hLoop' hFitsEnd hpcEx hRelEx
                hOutEq hOutB hCapExLe (by rw [hc0t] at htEx; exact htEx) hTcEx hMemOutEx hPresEx
            have hNotBad : ¬ (out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length) := by
              have := env.hLenFit; have := env.hTightAns gq; rintro (h0 | hGt)
              exact hNeObs h0; omega
            have hShortGq : ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq ans := by
              change (BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤ (BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
              rw [hEnc]; simp; omega
            have hContEq : contR1 ans = ramExec (spec := W₁) P.w U.p_R1 maxTime_R1
                (r1QueryNext P.w c_R1 ptr len outR outLen (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))) := by
              dsimp only [contR1]
              have hC : Fits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ∧
                  Fits P.w (c_R1.data.regs outR + (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) ∧
                  c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) + (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ maxTime_R1 :=
                ⟨hF1, hF2R, htR.2⟩
              simp only [hC, and_self, ↓reduceIte]
            have hMpNext : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
                (ramExec (spec := W₁) P.w U.p_R1 maxTime_R1 (r1QueryNext P.w c_R1 ptr len outR outLen
                  (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))) >>= K_rest))
                (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp := by
              have hFalse : liftPred (clsPredTwoSum 0) (Sum.inr (Sum.inr gq) : (unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)).Domain) = false := rfl
              have hqb := ((isQueryBoundP_query_bind_iff (fun t => liftPred (clsPredTwoSum 0) t = true) _ _ _).1 hMp).2 ⟨ans, ⟨hShortGq, hWfObs⟩⟩
              rw [hFalse] at hqb; simp only [Bool.false_eq_true, ↓reduceIte] at hqb
              rwa [← hContEq]
            rw [dRetBin.ramExec_eq]; dsimp only [F_hdl]; simp only [hNotBad, ↓reduceIte, hDec]
            dsimp only [K_state]; rw [hContEq]
            exact hRec hMpNext hObsLoop' fun _ _ _ _ hE hHon =>
              hEx _ _ _ _ (hE.lift (by omega) (FB3AR1RunSt.stepBh_le hFuelEq hCapExLe) htN hMLoN hMS0N hPrN)
                (by rw [hRaw]; simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
                    exact ⟨ans, by simp only [simulateQ_spec_query, restrictHonest, support_map, Set.mem_image]; exact ⟨⟨ans, ⟨hShortGq, hWfObs⟩⟩, by simp, rfl⟩,
                      by change _ ∈ supportHonest (fb3aHonestW P.w S ℓ Pt) (contR1 ans)
                         rw [hContEq]; exact hHon⟩)
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ st.caps,
          fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, runRestrictedSixCaps_map]
        conv_rhs => rw [simulateQ_map, bind_map_left]
        exact hPhaseDeq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
          rcases o with _ | ⟨_ | ⟨out_R, c_R_end⟩, caps_ex⟩
          · exact fb3aObsLift_none_deq P MP _ hAbsExit
          · exfalso
            exact fb3aNone_not_mem_support_ramExec_of_halts hHH
              (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ st.caps
                (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ ho))
          · dsimp only [Option.map, F_hdl]; split_ifs <;> exact DEqS.refl _) }
  exact fb3aR1Phase_rec env ansB
    (fun q => by rcases q with _ | kq; exact le_rfl; dsimp [ansB, ansBudgetSum]; unfold ansK keyIndAnsBudget; omega)
    U hooks hHalts hCanon hFitsR hFitsSnap hLoop hRel hpcL hTcL hTime hMpBnd hObsLoop hExit

end R1PhaseSim

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1
