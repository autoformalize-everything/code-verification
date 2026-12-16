/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import KeyIndHndlMPrimRAMWithin appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimExec -- proof-setup: allow-public-import HMGeom, HndlMPrimCert1 appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs -- proof-setup: allow-public-import KemIndCcaMPrimRAMWithin, HkdfPrfMPrimRAMWithin, MPrimChalHonest appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 -- proof-setup: allow-public-import HndlRes1, kemCcaAdvOf, hkdfPrfAdvOf appear in public signatures
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap
import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At
import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.PqMFTightReloc
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs

/-!
# Single-Stage HNDL `MPrim` Passthrough Word-RAM Linker (`HndlLink1MPrim`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Assembles the execution gadgets of `HndlLink1MPrimExec` and the syntactic query/description bounds
of `HndlLink1MPrimProg` into the complete 1-stage `MPrimGA ℓ Pt` passthrough Word-RAM linker:

1. **Answer-Budget Narrowing, Honest-Input Bounds, & `mprimEval1Hndl` Query Bounds (§1):**
   * Narrows `KeyIndHndlMPrimRAMWithin` from `HndlHop1Wrap.hndlKeyIndAnsBudget` to
     `SignalPqxdh.Hndl.hndlKeyIndAnsBudget S b 0`.
   * Pulls `AdvGameBounded` across `simMPrimAdv` onto `simulateQ (restrictHonest H_in)`.
   * Transfers `hRes.queryCaps` + `g_B` `MPrimGA` call bounds onto all 3 oracle classes of
     `mprimEval1Hndl` (`primSpec ≤ qPrimR + cAdvK`, `sessPrimSpec ≤ cAdvK`, `C ≤ qChalR`).
2. **Adversary Loop Halting & Honest Observational Equivalence (§2):**
   * `advLoop_halts`: proves halting in `≤ 2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK`
     for both uniform and kind-split transducer schedules.
   * `advLoop_obs`: proves exact honest-challenger observational equivalence with
     `mprimHandleLoopHndl` + `finishP`.
3. **Unified Core & Concrete HNDL `MPrim` Linkers (§3):**
   * `hndlLink1MPrim_core`: builds the native macro-free `TargetRAMWithin` witness with all 3
     syntactic class query bounds, description bound `pqxdhDescH D_tight D_B`, and honest
     equivalence to `mprimEval1Hndl`.
   * `hndlLink1MPrim_kemCca` and `hndlLink1MPrim_hkdfPrf`: produce `KemIndCcaMPrimRAMWithin` and
     `HkdfPrfMPrimRAMWithin` witnesses preserving `KemIndCca` and `HkdfPrf` advantage, yielding
     direct bounds by `InSecKemIndCcaMPrim` and `InSecHkdfPrfMPrim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrim

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec
  OracleRAMTransducer RAMCfg RAMData RAMMacros RAMProgram RAMSnapshot RAMStep
  RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec ansBudgetSum decodeOrDefault
  eqOnAnsAt evalOracleRAM evalRAMPhase packBits ramInstrPreCost ramKindIO ramLoad
  ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  runRAMHandleLoop specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary
  KeyIndQuery KeyIndResponse QueryBudget Setup keyIndSpec primImpl primSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhDescH pqxdhTimeH primAnsBudget
  ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv KemIndCca KemIndCcaAdv hkdfPrfAnsBudget
  hkdfPrfSpec hndlKeyIndAnsBound hndlKeyIndAnsBudget kemCcaAnsBudget kemCcaSpec)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (countQuery)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  RAMHandleLoopHaltsByKind UnitInHonest isGameKind isQueryBoundP_mono_pred
  keyIndBoundedAdv_advGameBounded liftChalPred pqChalAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight_jump straightData)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_restrictAnsAt)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (isQueryBoundP_bind_add)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At (eqOnAnsAt_mono_ans
  ramCanonQueriesWhere_mono_ans ramRunHaltsAt_mono_ans)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt
  fR packBits_length packBits_mem_lt ramDataFits_ramStepWithin ramInstrBits_ge_six
  regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2 regCur
  regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW
  regZero supportAnsAt_subset_support unpackWords_getElem unpackWords_length
  wordsFor_le_self wordsFor_mono wordsFor_succ writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec
  ramExec_det_halt ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2)
open Computational.Proofs.WordRAM.Link.TransducerCompose (advQuerySitesAux_len_le)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (embA1 embA1_injective
  np_ramRunHaltsAt_iff np_ramRunHaltsAt_of_phaseSupport ramPhaseHaltsStepAt_of_ramExec
  ramRunHaltsAt_weaken_memOK restrictHonest specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advQuerySitesAux adv_step_classify_at)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_right_mem_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (regKiFuel regKiRem0
  regKiRem1 regKiSavePh)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest KemCcaAnsHonest KemCcaInHonest
  hkdfPrfChalPreds hndlHkdfPrfWire hndlKemCcaWire kemCcaChalPreds pqChalAnsBudget_eq_hkdfPrf
  pqChalAnsBudget_eq_kemCca)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlRAMHandleLoopHonestResp HndlRes1
  hkdfPrfAdvOf kemCcaAdvOf)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (KeyIndHndlMPrimRAMWithin)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs (InSecHkdfPrfMPrim
  InSecKemIndCcaMPrim MPrimAnsHonest MPrimChalHonest embedChalHndl
  hkdfPrf_adv_le_of_mprimEval1Hndl isQueryBoundP_routeMPrimToChal_chal_of
  isQueryBoundP_routeMPrimToChal_prim_of kemIndCca_adv_le_of_mprimEval1Hndl
  le_inSecHkdfPrfMPrim le_inSecKemIndCcaMPrim mprimAnsHonest_shortAnsAt
  mprimChalHonest_shortAnsAt mprimEval1Hndl mprimEval1Hndl_honest_congr_adv
  mprimHandleLoopHndl mprimHkdfPrf_shortAns_nonempty mprimKemCca_shortAns_nonempty
  mprimProbImpl routeMPrimToHkdfPrf routeMPrimToKemCca)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg (HMCfg HMProg HMReg
  HndlMPrim1Layout HndlMPrimCert1 clsPredThreeLeft embHM hmBankBase hmStageBase
  hndlMPrim1Prog hndlMPrim1Prog_parts hndlMPrim1Prog_queryBound
  hndlMPrim1Prog_ramProgramBits_le regBSaveOut regBSaveQL regBSaveRet regRCaller
  regSaveOL regSaveOP)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimExec (HMGeom HMGlobalInv
  decode_sum_inl_transfer hmAbort_exec hmAdvDisp_exec hmAdvHHandler_exec hmAdvQHandler_ki_exec
  hmAdvQHandler_mprim_exec hmBoot_exec hmDispatch3Left_exec hmDispatchRet_exec hmHdlExit_exec
  hmInvRegs hmPhaseBasePC hmPhaseExitPC hmPhaseProg hmRPhaseMutRegs hmRPhase_halts
  hmRPhase_obs hmReg_val_ne hm_embA1_val hm_embHM_val memFit_writeWords_packBits)

local macro "hm_ne" : term =>
  `(hmReg_val_ne (by
    simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.sysReg, fR,
      regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, regCap1, regCap2, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh,
      regBSaveOut, regBSaveRet, regBSaveQL, regSaveOP, regSaveOL, regRCaller,
      hm_embHM_val, hm_embA1_val, embHM, rChain, Fin.val_mk]
    omega))

local macro "hm_nm" : term =>
  `(by
    simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq, Fin.ext_iff,
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.sysReg, fR,
      regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, regCap1, regCap2, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh,
      regBSaveOut, regBSaveRet, regBSaveQL, regSaveOP, regSaveOL, regRCaller,
      hm_embHM_val, hm_embA1_val, embHM, rChain, Fin.val_mk]
    first | decide | omega)

local macro "hm_ne_emb" : term =>
  `(fun i => by have := i.isLt; exact hm_ne)

private theorem hm_fR_embHM_ne_embA1 {r_B r₀ : ℕ} {hr₀ : r₀ ≤ 20} (i : Fin r₀) (j : Fin r_B) :
    fR (r_A := r_B + 1) (embHM hr₀ i) ≠ embA1 (r_R := rChain) j := by
  have := i.isLt; have := j.isLt; exact hm_ne

private theorem hm_embA1_ne_fR_embHM {r_B r₀ : ℕ} {hr₀ : r₀ ≤ 20} (j : Fin r_B) (i : Fin r₀) :
    embA1 (r_R := rChain) j ≠ fR (r_A := r_B + 1) (embHM hr₀ i) :=
  (hm_fR_embHM_ne_embA1 i j).symm

private theorem hmInvRegs_ne_embA1 {r_B : ℕ} {rg : HMReg r_B} (hrg : rg ∈ hmInvRegs) (j : Fin r_B) :
    rg ≠ embA1 (r_R := rChain) j := by
  simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hm_ne_emb j

local macro "hm_inv_disj" : term =>
  `(fun rg hrg => by
    simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with h | h | h | h | h | h | h | h | h | h | h <;> (subst h; exact hm_nm))

/-! ## §1. Answer-Budget Narrowing, Honest-Input Bounds, & `mprimEval1Hndl` Query Bounds -/

section NarrowAndQB

private theorem supportAnsAt_pure {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ans : spec.Domain → ℕ) {α : Type} (a : α) :
    supportAnsAt (spec := spec) ans (pure a) = {a} := by
  simp [supportAnsAt]

private theorem writeWords_at_in (m : ℕ → ℕ) (base : ℕ) (ws : List ℕ) (a : ℕ)
    (h1 : base ≤ a) (h2 : a < base + ws.length) :
    writeWords m base ws a = ws[a - base]'(by omega) := by
  have h := writeWords_in m base ws (a - base) (by omega)
  rwa [Nat.add_sub_cancel' h1] at h

private theorem div_lt_wordsFor {w i n : ℕ} (hw0 : 0 < w) (hi : i < n) : i / w < wordsFor w n := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  have h1 := Nat.div_add_mod (n + w - 1) w
  have h2 := Nat.mod_lt (n + w - 1) hw0
  exact Nat.div_lt_of_lt_mul (by omega)

private theorem ramLoad_exists {r w : ℕ} (snap : RAMSnapshot r) (bs : List Bool)
    (h1 : Fits w bs.length) (h2 : Fits w ((packBits w bs).length + 1)) :
    ∃ c₀ : RAMCfg r, ramLoad w snap bs = some c₀ := by
  unfold ramLoad; simp [h1, h2]

private theorem ramLoad_props {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (h : ramLoad w snap bs = some c₀) :
    c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) ∧
      Fits w bs.length := by
  unfold ramLoad at h; dsimp only at h; split_ifs at h with hF; cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, hF.1⟩

private theorem ramLoad_fits_data {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (h : ramLoad w snap bs = some c₀) (hS : RAMDataFits w snap.data) : RAMDataFits w c₀.data := by
  obtain ⟨_, _, _, hR, hM, hFitL⟩ := ramLoad_props h
  refine ⟨hR ▸ hS.1, fun a => ?_⟩
  rw [hM]
  by_cases ha : a < 1 + (packBits w bs).length
  · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
    rcases a with _ | a'
    · exact hFitL
    · exact packBits_mem_lt _ (List.getElem_mem _)
  · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega))]; exact hS.2 a

private theorem ramLoad_mem_bank {r w bankSize : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    {cR₀ : RAMCfg r} {m₀ m₁ : ℕ → ℕ} (hLoad : ramLoad w snap bs = some cR₀)
    (hBk : ∀ a < bankSize, m₁ (hmBankBase w + a) =
      writeWords (fun i => m₀ (hmBankBase w + i)) 0 (bs.length :: packBits w bs) a)
    (hOld : ∀ a < bankSize, m₀ (hmBankBase w + a) = snap.data.mem a) :
    ∀ a < bankSize, m₁ (hmBankBase w + a) = cR₀.data.mem a := by
  intro a ha
  obtain ⟨_, _, _, _, hM, _⟩ := ramLoad_props hLoad
  rw [hBk a ha, hM]
  by_cases hIn : a < 1 + (packBits w bs).length
  · rw [writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega),
      writeWords_at_in _ 0 _ a (Nat.zero_le a) (by simp; omega)]
  · rw [writeWords_out _ 0 _ a (Or.inr (by simp; omega)),
      writeWords_out _ 0 _ a (Or.inr (by simp; omega))]
    exact hOld a ha

private theorem evalOracleRAM_eq_map_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {In Out : Type} [BitCodec In] [BitCodec Out] {r w T : ℕ}
    {p : RAMProgram r} {dOut : Out} {x : In} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x =
      (fun o : Option (List Bool × RAMCfg r) =>
        match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut) <$>
        ramExec (spec := spec) w p T c₀ := by
  unfold evalOracleRAM
  rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun o => by
    cases o with
    | none => rfl
    | some p =>
      dsimp only [Function.comp_def, decodeOrDefault]
      cases BitCodec.decode (α := Out) p.1 <;> simp

private theorem pred_mul_add_self {a b : ℕ} (ha : 0 < a) : (a - 1) * b + b = a * b := by
  rw [← Nat.add_one_mul, Nat.sub_add_cancel ha]

private theorem evalRAMPhase_eq_map_ramRunWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs =
      (fun o => match o with
        | some (out, c') => (out, ⟨c'.data, c'.touched⟩)
        | none => ([], RAMSnapshot.empty r)) <$>
        ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ := by
  have ht0 := (ramLoad_props hLoad).2.1
  unfold evalRAMPhase
  rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
  rw [← ramRunWithin_eq_ramExec w p T T c₀ (by omega), map_eq_bind_pure_comp]
  exact bind_congr fun o => by cases o <;> rfl

/-- `SignalPqxdh.Hndl.hndlKeyIndAnsBudget S b 0` is pointwise `≤ HndlHop1Wrap.hndlKeyIndAnsBudget S b`. -/
theorem hndlKeyIndAnsBudget_zero_le_wrap (S : Setup) (b : QueryBudget) (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudget S b 0 kq ≤ HndlHop1Wrap.hndlKeyIndAnsBudget S b kq := by
  cases kq <;>
    dsimp only [hndlKeyIndAnsBudget, HndlHop1Wrap.hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;>
    omega

private theorem restrictHonest_eq_of_eqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans : spec.Domain → ℕ} {H : (q : spec.Domain) → spec.Range q → Prop}
    (hImp : ∀ q a, H q a → ShortAnsAt spec ans q a)
    {α : Type} {X Y : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ans X Y) :
    simulateQ (restrictHonest H) X = simulateQ (restrictHonest H) Y := by
  let liftImpl : QueryImpl (unifSpec + specAnsAt spec ans)
      (OracleComp (unifSpec + specHonest spec H)) := fun q =>
    match q with
    | .inl u => query (spec := unifSpec + specHonest spec H) (.inl u)
    | .inr sq => (fun a : { a : spec.Range sq // H sq a } =>
        (⟨a.1, hImp sq a.1 a.2⟩ : { a : spec.Range sq // ShortAnsAt spec ans sq a })) <$>
        query (spec := unifSpec + specHonest spec H) (.inr sq)
  have hComp : ∀ oa : OracleComp (unifSpec + spec) α,
      simulateQ (restrictHonest H) oa =
        simulateQ liftImpl (simulateQ (restrictAnsAt (spec := spec) ans) oa) := fun oa => by
    rw [← QueryImpl.simulateQ_compose]
    refine congrArg (fun f => simulateQ f oa) (funext fun q => ?_)
    rcases q with u | sq <;> simp [QueryImpl.compose, restrictHonest, restrictAnsAt, liftImpl,
      map_eq_bind_pure_comp]
  rw [hComp X, hComp Y, hEq]

/-- Honest input-oracle predicate on `MPrimGA ℓ Pt + keyIndSpec S`:
`MPrimAnsHonest` on `.inl mpq` and `ShortAnsAt` at `hndlKeyIndAnsBudget S b 0` on `.inr kq`. -/
@[expose] def MPrimKeyIndInHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (S : Setup) (b : QueryBudget) (MP : ModelPrimBundle ℓ Pt) :
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) → (MPrimGA ℓ Pt + keyIndSpec S).Range q → Prop
  | .inl mpq, a => MPrimAnsHonest ℓ Pt MP mpq a
  | .inr kq, a => ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq a

private theorem mprimKeyIndInHonest_shortAnsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {S : Setup} {b : QueryBudget} {MP : ModelPrimBundle ℓ Pt}
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) (a : (MPrimGA ℓ Pt + keyIndSpec S).Range q)
    (h : MPrimKeyIndInHonest ℓ Pt S b MP q a) :
    ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) q a := by
  rcases q with mpq | kq
  · exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq a).2
      (mprimAnsHonest_shortAnsAt mpq a h)
  · exact (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq a).2 h

private theorem liftM_mem_support_l1 {ι : Type} {G : OracleSpec ι} {α : Type}
    {m : ProbComp α} {a : α} (hm : a ∈ support m) :
    a ∈ support (liftM m : OracleComp (unifSpec + G) α) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simpa using hm
  | query_bind u _ ih =>
    rcases (mem_support_bind_iff _ _ _).1 hm with ⟨v, _, hv⟩
    change a ∈ support ((liftM ((unifSpec + G).query (.inl u)) : OracleComp (unifSpec + G) _) >>= _)
    exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v hv⟩

private theorem isQueryBoundP_restrictHonest_inHonest_of_simMPrimAdv
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {S : Setup} {b : QueryBudget} {MP : ModelPrimBundle ℓ Pt}
    (P : (unifSpec + keyIndSpec S).Domain → Bool) (hInl : ∀ u, P (.inl u) = false)
    {α : Type} (Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) {m : ℕ}
    (hBnd : IsQueryBoundP (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y) (fun q => P q = true) m) :
    IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt S b MP)) Y)
      (fun q => (match q with
        | .inl _ => false | .inr (.inl _) => false | .inr (.inr kq) => P (.inr kq)) = true) m := by
  induction Y using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q mx ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at hBnd ⊢
    rcases q with u | (mpq | kq)
    · have h1 := (isQueryBoundP_query_bind_iff ..).1 hBnd
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun v => ?_⟩
      simpa using ih v (by simpa [hInl u] using h1.2 v)
    · dsimp only [restrictHonest]; rw [bind_map_left]
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun ⟨a, ha⟩ => ?_⟩
      have haS : a ∈ support (mprimProbImpl ℓ Pt MP mpq) := by rcases mpq with _ | _ <;> exact ha.1
      rw [show simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mpq)) =
          liftM (mprimProbImpl ℓ Pt MP mpq) by rcases mpq with _ | _ <;> rfl] at hBnd
      simpa using ih a (isQueryBoundP_of_bind_right_mem_support
        (liftM (mprimProbImpl ℓ Pt MP mpq) : OracleComp (unifSpec + keyIndSpec S) _)
        (fun v => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v))
        (fun q => P q = true) (liftM_mem_support_l1 haS) hBnd)
    · dsimp only [restrictHonest]; rw [bind_map_left]
      have h1 := (isQueryBoundP_query_bind_iff ..).1 hBnd
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨by simpa using h1.1, fun ⟨a, _⟩ => ?_⟩
      cases hp : P (.inr kq) <;> simpa [hp] using ih a (by simpa [hp] using h1.2 a)

private theorem isQueryBoundP_restrictHonest_of {ι : Type} {W : OracleSpec ι}
    {H : (q : W.Domain) → W.Range q → Prop} (P : (unifSpec + W).Domain → Bool)
    {α : Type} (X : OracleComp (unifSpec + W) α) {m : ℕ}
    (h : IsQueryBoundP X (fun q => P q = true) m) :
    IsQueryBoundP (simulateQ (restrictHonest H) X)
      (fun q => (match q with | .inl u => P (.inl u) | .inr sq => P (.inr sq)) = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h; rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with u | sq
    · refine (isQueryBoundP_query_bind_iff ..).2 ⟨h.1, fun v => ?_⟩
      cases hp : P (.inl u) <;> simpa [hp] using ih v (by simpa [hp] using h.2 v)
    · dsimp only [restrictHonest]; rw [bind_map_left]
      refine (isQueryBoundP_query_bind_iff ..).2 ⟨h.1, fun ⟨a, _⟩ => ?_⟩
      cases hp : P (.inr sq) <;> simpa [hp] using ih a (by simpa [hp] using h.2 a)

private theorem isQueryBoundP_embedChalHndl_zero_sess {ℓ : ℕ} {Pt : Type}
    {ιC : Type} {C : OracleSpec ιC} {α : Type} (Z : OracleComp (unifSpec + (primSpec + C)) α) :
    IsQueryBoundP (simulateQ (embedChalHndl ℓ Pt C) Z)
      (fun q => q matches .inr (.inl (.inr _))) 0 := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with u | (pq | cq) <;>
      exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun v => by simpa using ih v⟩

private theorem isQueryBoundP_mprimEval1Hndl_sess {ℓ : ℕ} {Pt : Type}
    {ιG ιC ιT : Type} {G : OracleSpec ιG} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type}
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + C) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel cAdvK : ℕ)
    (hMP : IsQueryBoundP oa (fun q => q matches .inr (.inl _)) cAdvK) :
    IsQueryBoundP (mprimEval1Hndl ℓ Pt R w ws oa x qFuel)
      (fun q => q matches .inr (.inl (.inr _))) cAdvK := by
  let stepF := stepFuel w R.tStep R.tStepK ws.game
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel c : ℕ)
      (snap : RAMSnapshot R.r),
      IsQueryBoundP oa' (fun q => q matches .inr (.inl _)) c →
      IsQueryBoundP (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP stepF ws.game ws.cAOut oa' fuel snap)
        (fun q => q matches .inr (.inl (.inr _))) c := by
    intro oa'; induction oa' with
    | pure _ => intro _ _ _ _; exact isQueryBoundP_pure _ _ _
    | queryBind q mx ih =>
      intro fuel c snap hQ
      change IsQueryBoundP (liftM ((unifSpec + (MPrimGA ℓ Pt + G)).query q) >>= mx) _ c at hQ
      rw [isQueryBoundP_query_bind_iff] at hQ
      rcases q with u | ((pq | spq) | gq)
      · change IsQueryBoundP ((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inl u)) : OracleComp _ _) >>=
          fun v => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP stepF ws.game ws.cAOut (mx v) fuel snap) _ c
        exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp),
          fun v => by simpa using ih v fuel c snap (by simpa using hQ.2 v)⟩
      · change IsQueryBoundP ((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inr (.inl (.inl pq)))) : OracleComp _ _) >>=
          fun a => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP stepF ws.game ws.cAOut (mx a) fuel snap) _ c
        have hcPos : 0 < c := hQ.1.resolve_left (by simp)
        exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp),
          fun a => by simpa using (ih a fuel (c - 1) snap (by simpa using hQ.2 a)).mono (by omega)⟩
      · change IsQueryBoundP ((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inr (.inl (.inr spq)))) : OracleComp _ _) >>=
          fun a => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP stepF ws.game ws.cAOut (mx a) fuel snap) _ c
        have hcPos : 0 < c := hQ.1.resolve_left (by simp)
        exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr hcPos,
          fun a => by simpa using ih a fuel (c - 1) snap (by simpa using hQ.2 a)⟩
      · cases fuel with
        | zero => exact isQueryBoundP_pure _ _ _
        | succ fuel' =>
          exact (isQueryBoundP_bind_add (isQueryBoundP_embedChalHndl_zero_sess (ℓ := ℓ) (Pt := Pt) _)
            (fun (p : List Bool × RAMSnapshot R.r) _ =>
              ih (ws.game.decR gq p.1) fuel' c p.2 (by simpa using hQ.2 _))).mono (by omega)
  unfold mprimEval1Hndl
  exact (isQueryBoundP_bind_add (isQueryBoundP_embedChalHndl_zero_sess _)
    fun (p₀ : List Bool × RAMSnapshot R.r) _ =>
      isQueryBoundP_bind_add (hLoop oa qFuel cAdvK p₀.2 hMP)
        fun (p₁ : Bool × RAMSnapshot R.r) _ =>
          isQueryBoundP_bind_add (isQueryBoundP_embedChalHndl_zero_sess _) fun _ _ =>
            isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem isQueryBoundP_embedChalHndl_bind {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt} (P_W : (primSpec + C).Domain → Bool)
    {α β : Type} (Z : OracleComp (unifSpec + (primSpec + C)) α)
    (k₁ : α → OracleComp (unifSpec + (primSpec + C)) β)
    (k₂ : α → OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + C)
      (MPrimChalHonest ℓ Pt C ansC honestChal MP)) β)
    {m c : ℕ}
    (hZ : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C)
        (ansBudgetSum primAnsBudget ansC)) (Z >>= k₁))
      (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
        P_W q = true) m)
    (hK : ∀ v m', IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C)
        (ansBudgetSum primAnsBudget ansC)) (k₁ v))
      (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
        P_W q = true) m' →
      IsQueryBoundP (k₂ v)
        (fun q => (match q with
          | .inr (.inl (.inl pq)) => P_W (.inl pq)
          | .inr (.inr cq) => P_W (.inr cq)
          | _ => false) = true) (m' + c)) :
    IsQueryBoundP (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (simulateQ (embedChalHndl ℓ Pt C) Z) >>= k₂)
      (fun q => (match q with
        | .inr (.inl (.inl pq)) => P_W (.inl pq)
        | .inr (.inr cq) => P_W (.inr cq)
        | _ => false) = true) (m + c) := by
  induction Z using OracleComp.inductionOn generalizing m with
  | pure a =>
    simp only [pure_bind] at hZ; simpa only [simulateQ_pure, pure_bind] using hK a m hZ
  | query_bind q mx ih =>
    simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query] at hZ ⊢
    rcases q with u | (pq | cq)
    · have h1 := (isQueryBoundP_query_bind_iff ..).1 hZ
      exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp),
        fun v => by simpa using ih v (by simpa [liftChalPred, simulateQ_bind] using h1.2 v)⟩
    · dsimp only [restrictAnsAt, restrictHonest, embedChalHndl] at hZ ⊢
      rw [bind_map_left] at hZ; rw [simulateQ_spec_query]; dsimp only [restrictHonest]; rw [bind_map_left]
      have h1 := (isQueryBoundP_query_bind_iff ..).1 hZ
      have hSh : ∀ (a : primSpec.Range pq), MPrimChalHonest ℓ Pt C ansC honestChal MP (.inl (.inl pq)) a →
          ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inl pq) a := fun a ha =>
        (shortAnsAt_sum_inl_iff primSpec C primAnsBudget ansC pq a).2
          ((shortAnsAt_sum_inl_iff primSpec (SessionPrim.sessPrimSpec ℓ Pt) primAnsBudget
            (CryptoVerification.E2E.Abstract.sessPrimAnsBudget ℓ) pq a).1
            ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) C (mprimAnsBudget ℓ) ansC (.inl pq) a).1
              (mprimChalHonest_shortAnsAt (.inl (.inl pq)) a ha)))
      cases hp : P_W (.inl pq)
      · exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [hp]),
          fun ⟨a, ha⟩ => by simpa [hp] using ih a (by simpa [liftChalPred, hp, simulateQ_bind] using h1.2 ⟨a, hSh a ha⟩)⟩
      · have hmPos : 0 < m := h1.1.resolve_left (by simp [liftChalPred, hp])
        exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr (by omega),
          fun ⟨a, ha⟩ => by simpa [hp, Nat.sub_add_comm hmPos] using ih a (by simpa [liftChalPred, hp, simulateQ_bind] using h1.2 ⟨a, hSh a ha⟩)⟩
    · dsimp only [restrictAnsAt, restrictHonest, embedChalHndl] at hZ ⊢
      rw [bind_map_left] at hZ; rw [simulateQ_spec_query]; dsimp only [restrictHonest]; rw [bind_map_left]
      have h1 := (isQueryBoundP_query_bind_iff ..).1 hZ
      have hSh : ∀ (a : C.Range cq), MPrimChalHonest ℓ Pt C ansC honestChal MP (.inr cq) a →
          ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inr cq) a := fun a ha =>
        (shortAnsAt_sum_inr_iff primSpec C primAnsBudget ansC cq a).2
          ((shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) C (mprimAnsBudget ℓ) ansC cq a).1
            (mprimChalHonest_shortAnsAt (.inr cq) a ha))
      cases hp : P_W (.inr cq)
      · exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [hp]),
          fun ⟨a, ha⟩ => by simpa [hp] using ih a (by simpa [liftChalPred, hp, simulateQ_bind] using h1.2 ⟨a, hSh a ha⟩)⟩
      · have hmPos : 0 < m := h1.1.resolve_left (by simp [liftChalPred, hp])
        exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr (by omega),
          fun ⟨a, ha⟩ => by simpa [hp, Nat.sub_add_comm hmPos] using ih a (by simpa [liftChalPred, hp, simulateQ_bind] using h1.2 ⟨a, hSh a ha⟩)⟩

private theorem runRAMHandleLoop_liftM_bind_l1 {ιG ιW α aOut : Type} {G : OracleSpec ιG}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W) α) >>= fun a =>
        runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    change runRAMHandleLoop w RAMMacros.none handleP tStep game cAOut
        (((liftM ((unifSpec + G).query (.inl u)) : OracleComp _ _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + G) α)) >>= k) fuel snap =
      ((liftM ((unifSpec + W).query (.inl u)) : OracleComp _ _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) >>= _
    rw [bind_assoc, bind_assoc]; exact bind_congr ih

private theorem restrictAnsAt_liftM_bind {ι α β : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (m : ProbComp α) (k : α → OracleComp (unifSpec + W) β) :
    simulateQ (restrictAnsAt (spec := W) ansW) ((liftM m : OracleComp (unifSpec + W) α) >>= k) =
      (liftM m : OracleComp (unifSpec + specAnsAt W ansW) α) >>=
        fun a => simulateQ (restrictAnsAt (spec := W) ansW) (k a) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
    change simulateQ (restrictAnsAt (spec := W) ansW)
        (((liftM ((unifSpec + W).query (.inl u)) : OracleComp _ _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) >>= k) =
      ((liftM ((unifSpec + specAnsAt W ansW).query (.inl u)) : OracleComp _ _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + specAnsAt W ansW) α)) >>= _
    rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih

private theorem isQueryBoundP_mprimEval1Hndl_prim_or_chal {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {ιG ιC ιT : Type} {G : OracleSpec ιG} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type}
    (MP : ModelPrimBundle ℓ Pt) (ansC : C.Domain → ℕ)
    (honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop)
    (R : OracleRAMTransducer) (w : ℕ)
    (ws : TransducerWireSpec G (primSpec + C) T In Unit Bool Out)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (x : In) (qFuel qR cAdvK : ℕ)
    (P_W : (primSpec + C).Domain → Bool) (chargePrim : Bool)
    (hNoPrim : chargePrim = false → ∀ pq, P_W (.inl pq) = false)
    (hMP : IsQueryBoundP oa (fun q => q matches .inr (.inl _)) cAdvK)
    (hKer : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC))
        (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP G) oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
        P_W q = true) qR) :
    IsQueryBoundP
      (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (mprimEval1Hndl ℓ Pt R w ws oa x qFuel))
      (fun q => (match q with
        | .inr (.inl (.inl pq)) => P_W (.inl pq)
        | .inr (.inr cq) => P_W (.inr cq)
        | _ => false) = true) (qR + if chargePrim then cAdvK else 0) := by
  let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
  let ansW := ansBudgetSum (W₁ := primSpec) primAnsBudget ansC
  let stepF := stepFuel w R.tStep R.tStepK ws.game
  let finR : Bool × RAMSnapshot R.r → OracleComp (unifSpec + (primSpec + C)) Out := fun p₁ =>
    evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2
      (ws.cAOut.encode p₁.1) >>= fun p => pure (ws.cOut.decodeOut p.1)
  let finM : Bool × RAMSnapshot R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Out := fun p₁ =>
    simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
      R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p => pure (ws.cOut.decodeOut p.1)
  have hFin : ∀ (bOut : Bool) (snap₁ : RAMSnapshot R.r) (m : ℕ),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C) ansW) (finR (bOut, snap₁)))
        (fun q => liftChalPred (W := specAnsAt (primSpec + C) ansW) P_W q = true) m →
      IsQueryBoundP (simulateQ (restrictHonest H) (finM (bOut, snap₁)))
        (fun q => (match q with
          | .inr (.inl (.inl pq)) => P_W (.inl pq) | .inr (.inr cq) => P_W (.inr cq) | _ => false) = true) m :=
    fun bOut snap₁ m hF => by
      dsimp only [finR, finM] at hF ⊢; rw [simulateQ_bind]
      simpa only [Nat.add_zero] using isQueryBoundP_embedChalHndl_bind (c := 0) P_W _ _ _ hF (fun _ _ _ => by simp)
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) (fuel m c : ℕ)
      (snap : RAMSnapshot R.r),
      IsQueryBoundP oa' (fun q => q matches .inr (.inl _)) c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C) ansW)
          (runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP stepF ws.game ws.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP G) oa') fuel snap >>= finR))
        (fun q => liftChalPred (W := specAnsAt (primSpec + C) ansW) P_W q = true) m →
      IsQueryBoundP (simulateQ (restrictHonest H)
          (mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP stepF ws.game ws.cAOut oa' fuel snap >>= finM))
        (fun q => (match q with
          | .inr (.inl (.inl pq)) => P_W (.inl pq) | .inr (.inr cq) => P_W (.inr cq) | _ => false) = true)
        (m + if chargePrim then c else 0) := by
    intro oa'; induction oa' with
    | pure bOut =>
      intro _ m c snap _ hK
      simp only [mprimHandleLoopHndl, runRAMHandleLoop] at hK ⊢
      exact (hFin bOut snap m hK).mono (Nat.le_add_right _ _)
    | queryBind q mx ih =>
      intro fuel m c snap hQ hK
      change IsQueryBoundP (liftM ((unifSpec + (MPrimGA ℓ Pt + G)).query q) >>= mx) _ c at hQ
      rw [isQueryBoundP_query_bind_iff] at hQ
      rcases q with u | (mpq | gq)
      · change IsQueryBoundP (simulateQ (restrictAnsAt ansW)
            ((liftM ((unifSpec + (primSpec + C)).query (.inl u)) : OracleComp _ _) >>=
              fun v => runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP stepF ws.game ws.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP G) (mx v)) fuel snap >>= finR)) _ m at hK
        change IsQueryBoundP (simulateQ (restrictHonest H)
            ((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inl u)) : OracleComp _ _) >>=
              fun v => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP stepF ws.game ws.cAOut
                (mx v) fuel snap >>= finM)) _ _
        rw [simulateQ_bind, simulateQ_spec_query] at hK ⊢
        refine (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun v => ?_⟩
        simpa using ih v fuel m c snap (by simpa using hQ.2 v) (((isQueryBoundP_query_bind_iff ..).1 hK).2 v)
      · have hcPos : 0 < c := hQ.1.resolve_left (by simp)
        have hKstep : ∀ a, MPrimAnsHonest ℓ Pt MP mpq a →
            IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C) ansW)
              (runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP stepF ws.game ws.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP G) (mx a)) fuel snap >>= finR))
              (fun q => liftChalPred (W := specAnsAt (primSpec + C) ansW) P_W q = true) m := by
          intro a ha
          have haS : a ∈ support (mprimProbImpl ℓ Pt MP mpq) := by rcases mpq with _ | _ <;> exact ha.1
          rw [show (queryBind (.inr (.inl mpq)) mx : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) =
              liftM ((unifSpec + (MPrimGA ℓ Pt + G)).query (.inr (.inl mpq))) >>= mx from rfl,
            simulateQ_bind (impl := simMPrimAdv ℓ Pt MP G), simulateQ_spec_query,
            show simMPrimAdv ℓ Pt MP G (.inr (.inl mpq)) = liftM (mprimProbImpl ℓ Pt MP mpq) by
              rcases mpq with _ | _ <;> rfl] at hK
          change IsQueryBoundP (simulateQ (restrictAnsAt ansW)
              (runRAMHandleLoop w RAMMacros.none R.handleP stepF ws.game ws.cAOut
                ((liftM (mprimProbImpl ℓ Pt MP mpq) : OracleComp (unifSpec + G) _) >>= _) fuel snap >>= finR)) _ m at hK
          rw [runRAMHandleLoop_liftM_bind_l1, bind_assoc, restrictAnsAt_liftM_bind] at hK
          exact isQueryBoundP_of_bind_right_mem_support
            (liftM (mprimProbImpl ℓ Pt MP mpq) : OracleComp (unifSpec + specAnsAt (primSpec + C) ansW) _)
            _ _ (liftM_mem_support_l1 haS) hK
        change IsQueryBoundP (simulateQ (restrictHonest H)
            (((liftM ((unifSpec + (MPrimGA ℓ Pt + C)).query (.inr (.inl mpq))) : OracleComp _ _) >>=
              fun a => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP stepF ws.game ws.cAOut (mx a) fuel snap) >>= finM)) _ _
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]; rw [bind_map_left]
        rcases mpq with pq | spq
        · cases hCh : chargePrim
          · have hF := hNoPrim hCh pq
            exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [hF]), fun ⟨a, ha⟩ => by
              simpa [hF, hCh] using ih a fuel m (c - 1) snap (by simpa using hQ.2 a) (hKstep a ha)⟩
          · by_cases hP : P_W (.inl pq) = true
            · exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inr (by simp; omega), fun ⟨a, ha⟩ => by
                simpa [hP, hCh, Nat.add_sub_assoc hcPos] using ih a fuel m (c - 1) snap (by simpa using hQ.2 a) (hKstep a ha)⟩
            · exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp [hP]), fun ⟨a, ha⟩ => by
                simpa [hP, hCh] using (ih a fuel m (c - 1) snap (by simpa using hQ.2 a) (hKstep a ha)).mono (by simp [hCh])⟩
        · exact (isQueryBoundP_query_bind_iff ..).2 ⟨Or.inl (by simp), fun ⟨a, ha⟩ => by
            simpa using (ih a fuel m (c - 1) snap (by simpa using hQ.2 a) (hKstep a ha)).mono
              (by cases chargePrim <;> simp)⟩
      · cases fuel with
        | zero =>
          change IsQueryBoundP (simulateQ (restrictAnsAt ansW) (pure (ws.cAOut.defaultVal, snap) >>= finR)) _ m at hK
          change IsQueryBoundP (simulateQ (restrictHonest H) (pure (ws.cAOut.defaultVal, snap) >>= finM)) _ _
          simp only [pure_bind] at hK ⊢
          exact (hFin ws.cAOut.defaultVal snap m hK).mono (Nat.le_add_right _ _)
        | succ fuel' =>
          change IsQueryBoundP (simulateQ (restrictAnsAt ansW)
              ((evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.handleP (stepF gq) snap (ws.game.encQ gq) >>=
                fun p => runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP stepF ws.game ws.cAOut
                  (simulateQ (simMPrimAdv ℓ Pt MP G) (mx (ws.game.decR gq p.1))) fuel' p.2) >>= finR)) _ m at hK
          change IsQueryBoundP (simulateQ (restrictHonest H)
              ((simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
                R.handleP (stepF gq) snap (ws.game.encQ gq)) >>=
                fun p => mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP stepF ws.game ws.cAOut
                  (mx (ws.game.decR gq p.1)) fuel' p.2) >>= finM)) _ _
          rw [bind_assoc] at hK ⊢; rw [simulateQ_bind]
          exact isQueryBoundP_embedChalHndl_bind (c := if chargePrim then c else 0) P_W _ _ _ hK
            (fun p m' hM' => ih (ws.game.decR gq p.1) fuel' m' c p.2 (by simpa using hQ.2 _) hM')
  unfold mprimEval1Hndl; unfold OracleRAMTransducer.evalKernel at hKer; rw [simulateQ_bind]
  exact isQueryBoundP_embedChalHndl_bind (c := if chargePrim then cAdvK else 0) P_W _ _ _ hKer
    (fun p₀ m' hM' => hLoop oa qFuel m' cAdvK p₀.2 hMP hM')

private theorem isQueryBoundP_evalRAMPhase_fuel_l1 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (pred : ι → Bool) :
    (∀ c : RAMCfg r, IsQueryBoundP (ramStepWithin (spec := W) w RAMMacros.none maxTime p c)
        (fun t => liftPred pred t = true) 1) ∧
    (∀ fuel c, IsQueryBoundP (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c)
        (fun t => liftPred pred t = true) fuel) ∧
    (∀ snap bs, IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none p maxTime snap bs)
        (fun t => liftPred pred t = true) maxTime) := by
  have hStep : ∀ c : RAMCfg r, IsQueryBoundP (ramStepWithin (spec := W) w RAMMacros.none maxTime p c)
      (fun t => liftPred pred t = true) 1 := fun c => by
    unfold ramStepWithin; rcases hp : p[c.pc]? with _ | ins
    · simp
    · dsimp only; split_ifs
      · refine (isQueryBoundP_bind_add (q₁ := 1) (q₂ := 0) ?_ (fun st _ => by cases st <;> (dsimp only; try split_ifs) <;> simp)).mono (by omega)
        unfold ramStep; simp only [hp]
        cases ins with
        | rand _ _ =>
          change IsQueryBoundP (liftM ((unifSpec + W).query (.inl _)) >>= _) _ 1
          rw [isQueryBoundP_query_bind_iff]; simp [liftPred]
        | query ptr len _ _ =>
          dsimp only; split_ifs
          · rcases BitCodec.decode (α := W.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | qr
            · simp
            · change IsQueryBoundP (liftM ((unifSpec + W).query (.inr qr.1)) >>= _) _ 1
              rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inr (by decide), fun _ => by split_ifs <;> simp⟩
          · simp
        | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
        | halt _ _ => dsimp only; split_ifs <;> simp
        | _ => simp
      · simp
  have hRun : ∀ fuel c, IsQueryBoundP (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c)
      (fun t => liftPred pred t = true) fuel := by
    intro fuel; induction fuel with
    | zero => intro _; simp [ramRunWithin]
    | succ fuel ih =>
      intro c; simp only [ramRunWithin]
      exact (isQueryBoundP_bind_add (hStep c) fun st _ => by cases st with | next c' => exact ih c' | _ => simp).mono (by omega)
  refine ⟨hStep, hRun, fun snap bs => ?_⟩
  unfold evalRAMPhase ramRunPhase
  refine (isQueryBoundP_bind_add (q₁ := maxTime) (q₂ := 0) ?_ (fun o _ => by cases o <;> simp)).mono (by omega)
  cases ramLoad w snap bs with | none => simp | some c₀ => exact hRun maxTime c₀

private theorem stepFuel_le_split2 {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    {In Out : Type} {S : Setup} {w n_ki : ℕ}
    {ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Out}
    (hGameEq : ws.game = keyIndGame S) (R : OracleRAMTransducer) (htStepKLen : R.tStepK.length = 2)
    (kq : KeyIndQuery S) (hLen : (BitCodec.encode kq).length ≤ n_ki) :
    stepFuel w R.tStep R.tStepK ws.game kq ≤
      R.tStepK.getD (keyIndQueryKind kq).val 0 + ramKindIO w n_ki := by
  unfold stepFuel
  rcases hKeq : R.tStepK with _ | ⟨hd, tl⟩
  · rw [hKeq] at htStepKLen; simp at htStepKLen
  · refine le_trans (Nat.min_le_right _ _) ?_
    have hKVal : ws.game.kind kq = (keyIndQueryKind kq).val := by rw [hGameEq]; rfl
    have hLtLen : (keyIndQueryKind kq).val < (hd :: tl).length := by
      rw [← hKeq, htStepKLen]; exact (keyIndQueryKind kq).isLt
    have hGetD : (hd :: tl).getD (ws.game.kind kq) R.tStep = (hd :: tl).getD (keyIndQueryKind kq).val 0 := by
      simp [List.getD, hKVal, List.getElem?_eq_getElem hLtLen]
    have hMulLe : MainSecurity.runnerIOK * ((ws.game.encQ kq).length / w + 1) ≤ ramKindIO w n_ki := by
      unfold ramKindIO; rw [hGameEq]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hLen) 1)
    rw [hGetD]; exact Nat.add_le_add_left hMulLe _

private theorem isQueryBoundP_evalKernel_min_fuel_l1 {ιC ιT : Type} {C : OracleSpec ιC}
    {T : OracleSpec ιT} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In : Type} {S : Setup} {b : QueryBudget} {w n_ki T_unif T_split : ℕ}
    (ansC : C.Domain → ℕ) (pred : (primSpec + C).Domain → Bool)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Bool)
    (hGameEq : ws.game = keyIndGame S) (R : OracleRAMTransducer)
    (hTimeU : R.tInit + b.q_total * R.tStep + R.tFin ≤ T_unif) (htStepKLen : R.tStepK.length = 2)
    (hKindSum : R.tInit +
      (keyIndKindCounts b 0 * (R.tStepK.getD 0 0 + ramKindIO w n_ki) +
       keyIndKindCounts b 1 * (R.tStepK.getD 1 0 + ramKindIO w n_ki)) + R.tFin ≤ T_split)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAdvBnd : AdvGameBounded ws.game b.q_total (keyIndKindCounts b) n_ki oa) (x : In) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC))
        (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total))
      (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
        pred q = true)
      (min T_unif T_split) := by
  refine isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | _ <;> exact hq)
    (isQueryBoundP_restrictAnsAt (ansBudgetSum primAnsBudget ansC) pred ?_)
  unfold OracleRAMTransducer.evalKernel
  have hPh : ∀ {t : ℕ} {p : RAMProgram R.r} {snap : RAMSnapshot R.r} {bs : List Bool},
      IsQueryBoundP (evalRAMPhase (spec := primSpec + C) w RAMMacros.none p t snap bs)
        (fun t => liftPred pred t = true) t := fun {t p snap bs} =>
    (isQueryBoundP_evalRAMPhase_fuel_l1 (W := primSpec + C) w t p pred).2.2 snap bs
  let stepF := stepFuel w R.tStep R.tStepK ws.game
  have hKerOf : ∀ (qLoop : ℕ),
      (∀ snap, IsQueryBoundP (runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP
        stepF ws.game ws.cAOut oa b.q_total snap) (fun t => liftPred pred t = true) qLoop) →
      R.tInit + qLoop + R.tFin ≤ min T_unif T_split →
      IsQueryBoundP (evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x) >>= fun p₀ =>
        runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP stepF ws.game ws.cAOut
          oa b.q_total p₀.2 >>= fun p₁ =>
        evalRAMPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1) >>=
          fun p₂ => pure (ws.cOut.decodeOut p₂.1)) (fun t => liftPred pred t = true) (min T_unif T_split) :=
    fun qLoop hL hLe => (isQueryBoundP_bind_add hPh fun p₀ _ =>
      isQueryBoundP_bind_add (hL p₀.2) fun p₁ _ =>
        isQueryBoundP_bind_add hPh fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  by_cases hU : T_unif ≤ T_split
  · refine hKerOf (b.q_total * R.tStep) (fun snap => ?_) (by rw [min_eq_left hU]; omega)
    have hLoopU : ∀ (oa' : OracleComp (unifSpec + keyIndSpec S) Bool) fuel snap,
        IsQueryBoundP (runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP
          stepF ws.game ws.cAOut oa' fuel snap) (fun t => liftPred pred t = true) (fuel * R.tStep) := by
      intro oa'; induction oa' using OracleComp.inductionOn with
      | pure _ => intro _ _; exact isQueryBoundP_pure _ _ _
      | query_bind q _ ih =>
        intro fuel snap; rcases q with u | kq
        · change IsQueryBoundP (liftM ((unifSpec + (primSpec + C)).query (.inl u)) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and]
          exact fun v => ih v fuel snap
        · cases fuel with
          | zero => exact isQueryBoundP_pure _ _ _
          | succ fuel' =>
            have hStepU : stepF kq ≤ R.tStep := by
              dsimp only [stepF]; unfold stepFuel; rcases R.tStepK with _ | ⟨_, _⟩ <;> [exact le_rfl; exact Nat.min_le_left _ _]
            exact (isQueryBoundP_bind_add (hPh.mono hStepU) fun p _ => ih (ws.game.decR kq p.1) fuel' p.2).mono
              (by rw [Nat.succ_mul, Nat.add_comm])
    exact hLoopU oa b.q_total snap
  · let sk : Fin 2 → ℕ := fun k => R.tStepK.getD k.val 0 + ramKindIO w n_ki
    refine hKerOf (keyIndKindCounts b 0 * sk 0 + keyIndKindCounts b 1 * sk 1) (fun snap => ?_)
      (by rw [min_eq_right (le_of_not_ge hU)]; dsimp only [sk, Fin.val_zero, Fin.val_one]; omega)
    have hLoopS : ∀ (oa' : OracleComp (unifSpec + keyIndSpec S) Bool) fuel (rem : Fin 2 → ℕ) snap,
        AllGameQueriesFit n_ki oa' →
        (∀ k : Fin 2, IsQueryBoundP oa' (fun q => isGameKind ws.game k.val q = true) (rem k)) →
        IsQueryBoundP (runRAMHandleLoop (W_chal := primSpec + C) w RAMMacros.none R.handleP
          stepF ws.game ws.cAOut oa' fuel snap) (fun t => liftPred pred t = true) (rem 0 * sk 0 + rem 1 * sk 1) := by
      intro oa'; induction oa' using OracleComp.inductionOn with
      | pure _ => intro _ _ _ _ _; exact isQueryBoundP_pure _ _ _
      | query_bind q _ ih =>
        intro fuel rem snap hFit hKB; rcases q with u | kq
        · change IsQueryBoundP (liftM ((unifSpec + (primSpec + C)).query (.inl u)) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and]
          exact fun v => ih v fuel rem snap (hFit v) fun k => by
            have h2 := ((isQueryBoundP_query_bind_iff ..).1 (hKB k)).2 v
            simp only [isGameKind, Bool.false_eq_true, ↓reduceIte] at h2; exact h2
        · cases fuel with
          | zero => exact isQueryBoundP_pure _ _ _
          | succ fuel' =>
            let k₀ := keyIndQueryKind kq
            have hKeq : ws.game.kind kq = k₀.val := by rw [hGameEq]; rfl
            have hPos : 0 < rem k₀ := ((isQueryBoundP_query_bind_iff ..).1 (hKB k₀)).1.resolve_left (by simp [isGameKind, hKeq])
            let rem' := Function.update rem k₀ (rem k₀ - 1)
            have hSum : sk k₀ + (rem' 0 * sk 0 + rem' 1 * sk 1) = rem 0 * sk 0 + rem 1 * sk 1 := by
              have hP := pred_mul_add_self (b := sk k₀) hPos
              rcases (show k₀ = 0 ∨ k₀ = 1 by omega) with hk₀ | hk₀
              · rw [hk₀] at hP ⊢; dsimp only [rem']
                rw [hk₀, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; omega
              · rw [hk₀] at hP ⊢; dsimp only [rem']
                rw [hk₀, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; omega
            refine hSum ▸ isQueryBoundP_bind_add (hPh.mono (stepFuel_le_split2 hGameEq R htStepKLen kq hFit.1))
              fun p _ => ih (ws.game.decR kq p.1) fuel' rem' p.2 (hFit.2 _) fun k => ?_
            have hSub := ((isQueryBoundP_query_bind_iff ..).1 (hKB k)).2 (ws.game.decR kq p.1)
            rwa [show (if isGameKind ws.game k.val (.inr kq) = true then rem k - 1 else rem k) = rem' k by
              by_cases hkk : k = k₀
              · subst hkk; simp [isGameKind, hKeq, rem']
              · have hne : k₀.val ≠ k.val := fun hv => hkk (Fin.ext hv.symm)
                simp [isGameKind, hKeq, rem', Function.update_of_ne hkk, hne]] at hSub
    exact hLoopS oa b.q_total (keyIndKindCounts b) snap hAdvBnd.2.2 hAdvBnd.2.1

private theorem support_embedChalHndl_restrictHonest_l1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    {α : Type} (Z : OracleComp (unifSpec + (primSpec + C)) α) {x : α}
    (hx : x ∈ support (simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
        (simulateQ (embedChalHndl ℓ Pt C) Z))) :
    x ∈ supportHonest honestChal Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ =>
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; simp [supportHonest]
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    dsimp only [supportHonest]; rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with u | (pq | cq)
    · exact (mem_support_bind_iff ..).2
        ⟨v, by simp [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest], ih v hxv⟩
    all_goals
      dsimp only [embedChalHndl] at hv; rw [simulateQ_spec_query] at hv
      dsimp only [restrictHonest] at hv; rw [support_map, Set.mem_image] at hv
      obtain ⟨⟨a, hHon⟩, -, rfl⟩ := hv
      dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest]
      rw [bind_map_left, mem_support_bind_iff]
      first
      | exact ⟨⟨a, hPrimHon _ a hHon.1⟩, by simp, ih a hxv⟩
      | exact ⟨⟨a, hHon.1⟩, by simp, ih a hxv⟩

end NarrowAndQB

/-! ## §2. Adversary Loop Halting & Honest Observational Equivalence -/

section AdvLoop

local macro "hm_sub_nm" h:ident : tactic =>
  `(tactic| (clear * - $h:ident;
             simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at $h:ident ⊢; tauto))

/-- Bundled static parameters for the adversary execution loop (`AdvLoop`). -/
private structure HMLoopParams where
  S : Setup
  b : QueryBudget
  r_B : ℕ
  w : ℕ
  bankSize : ℕ
  inWords : ℕ
  n_ki : ℕ
  nIO : ℕ
  Q_L : ℕ
  qPrimR : ℕ
  cAdvK : ℕ
  qChalR : ℕ
  qFuel : ℕ
  cnt0 : ℕ
  cnt1 : ℕ
  maxTime : ℕ
  T_B : ℕ
  Q_B : ℕ
  Sp_B : ℕ
  R : OracleRAMTransducer
  hr₀ : R.r ≤ 20
  p_B : RAMProgram r_B
  qKind : Fin 2 → ℕ
  qFin : ℕ
  stepMax : Fin 2 → ℕ
  useUnif : Bool
  G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L

private abbrev HMLoopParams.maxAns (P : HMLoopParams) : ℕ :=
  hndlKeyIndAnsBound P.S P.b 0

private abbrev HMLoopParams.layout (P : HMLoopParams) :
    HndlMPrim1Layout P.r_B P.w P.bankSize P.R P.hr₀ P.p_B := {}

private abbrev HMLoopParams.prog (P : HMLoopParams) : HMProg P.r_B :=
  hndlMPrim1Prog P.w P.bankSize P.inWords P.maxAns P.qPrimR P.cAdvK P.qChalR
    P.qFuel P.cnt0 P.cnt1 P.R P.hr₀ P.p_B

private abbrev HMLoopParams.qBufOK (P : HMLoopParams) : ℕ → List Bool → Prop := fun rawLen bs =>
  match bs with
  | false :: _ => True
  | _ => rawLen ≤ P.n_ki + 1 ∧ ∃ kq : KeyIndQuery P.S, bs = true :: BitCodec.encode kq

private abbrev HMLoopParams.remR (P : HMLoopParams) (f r0 r1 : ℕ) : ℕ :=
  if P.useUnif then 12 * (f * P.R.tStep) + 96 * (f * max (P.qKind 0) (P.qKind 1))
  else 12 * (r0 * P.stepMax 0 + r1 * P.stepMax 1) + 96 * (r0 * P.qKind 0 + r1 * P.qKind 1)

private abbrev HMLoopParams.budget (P : HMLoopParams) (c_B : RAMCfg P.r_B) (c_L : HMCfg P.r_B) : ℕ :=
  (P.T_B - c_B.time) + (P.Q_B - c_B.queries) * 512 +
    c_L.data.regs regKiFuel * (64 * P.n_ki + 21 * P.maxAns + 200) +
    P.remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) +
    (12 * P.R.tFin + 96 * P.qFin + P.bankSize + 32 * P.n_ki + 100)

private abbrev hmAdvNextCfg {r_B : ℕ} (w : ℕ) (c_B : RAMCfg r_B)
    (ptr len outR outLen : Fin r_B) (bBits : List Bool) : RAMCfg r_B :=
  { pc := c_B.pc + 1
    data := ⟨Function.update c_B.data.regs outLen bBits.length,
      writeWords c_B.data.mem (c_B.data.regs outR) (packBits w bBits)⟩
    time := c_B.time + 1 + wordsFor w (c_B.data.regs len) + (packBits w bBits).length
    queries := c_B.queries + 1
    touched := c_B.touched ∪
      Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor w (c_B.data.regs len)) ∪
      Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits w bBits).length) }

private abbrev hmFOut {r_B : ℕ} {Out : Type} [BitCodec Out] (dOut : Out) :
    Option (List Bool × HMCfg r_B) → Out
  | some (bs, _) => decodeOrDefault dOut bs
  | none => dOut

private abbrev hmFB {r_B : ℕ} (dOut_B : Bool) : Option (List Bool × RAMCfg r_B) → Bool
  | some (bs, _) => decodeOrDefault dOut_B bs
  | none => dOut_B

private abbrev hmObsRhs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type}
    (P : HMLoopParams) (ansC : C.Domain → ℕ)
    (honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop)
    (MP : ModelPrimBundle ℓ Pt)
    (ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out)
    (X_cur : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec P.S)) Bool)
    (kiFuel : ℕ) (snap : RAMSnapshot P.R.r) :
    OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + C) (MPrimChalHonest ℓ Pt C ansC honestChal MP)) Out :=
  simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
    (mprimHandleLoopHndl ℓ Pt (C := C) P.w P.R.handleP (stepFuel P.w P.R.tStep P.R.tStepK ws.game)
      ws.game ws.cAOut X_cur kiFuel snap >>= fun p₁ =>
      simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) P.w RAMMacros.none
        P.R.finishP P.R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1))

/-- Core loop invariant relating adversary `c_B`, transducer snapshot `snap`, and linked `c_L`. -/
private structure HMLoopRel {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (P : HMLoopParams)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop)
    (fuel : ℕ) (c_B : RAMCfg P.r_B) (c_L : HMCfg P.r_B) (snap : RAMSnapshot P.R.r) : Prop where
  hH : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec P.S) P.w P.p_B P.T_B P.Q_B P.Sp_B
    (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0))
    (fun s => ∀ a ∈ s, a < 4 * bankSz P.w)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B
  hC : MainSecurity.ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec P.S) P.w P.qBufOK P.p_B P.T_B
    (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0)) fuel c_B
  hFitB : RAMDataFits P.w c_B.data
  hFitS : RAMDataFits P.w snap.data
  hInvL : Inv_loop (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap
  hpcL : c_L.pc = P.layout.advBasePC + c_B.pc
  hInv : HMGlobalInv P.w P.bankSize P.Q_L c_L
  hStg : c_L.data.regs regStage = hmStageBase P.w
  hPh : c_L.data.regs regKiSavePh = 1
  hRegsB : ∀ j : Fin P.r_B, c_L.data.regs (embA1 j) = c_B.data.regs j
  hMemB : ∀ a < 4 * bankSz P.w, c_L.data.mem a = c_B.data.mem a
  hRegsR : ∀ i : Fin P.R.r, c_L.data.regs (fR (embHM P.hr₀ i)) = snap.data.regs i
  hMemR : ∀ a < P.bankSize, c_L.data.mem (hmBankBase P.w + a) = snap.data.mem a
  hTime : c_L.time + P.budget c_B c_L ≤ P.maxTime

/-- Additional honest-simulation query-bound invariants for `advLoop_obs`. -/
private structure HMObsRel {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type}
    (P : HMLoopParams) (ansC : C.Domain → ℕ)
    (honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop)
    (MP : ModelPrimBundle ℓ Pt)
    (ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out)
    (dOut_B : Bool) (Inv_hon : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop)
    (fuel : ℕ) (c_B : RAMCfg P.r_B) (c_L : HMCfg P.r_B) (snap : RAMSnapshot P.R.r) : Prop where
  hInvHon : Inv_hon (c_L.data.regs regKiFuel) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap
  hQF : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt P.S P.b MP))
      (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B))
    (fun q => q matches .inr (.inr _)) (c_L.data.regs regKiFuel)
  hQR0 : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt P.S P.b MP))
      (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B))
    (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 0) | _ => false) = true)
    (c_L.data.regs regKiRem0)
  hQR1 : IsQueryBoundP (simulateQ (restrictHonest (MPrimKeyIndInHonest ℓ Pt P.S P.b MP))
      (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B))
    (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = 1) | _ => false) = true)
    (c_L.data.regs regKiRem1)
  hQB0 : IsQueryBoundP (hmObsRhs P ansC honestChal MP ws
      (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B)
      (c_L.data.regs regKiFuel) snap)
    (fun q => q matches .inr (.inl (.inl _))) (c_L.data.regs regCap0)
  hQB1 : IsQueryBoundP (hmObsRhs P ansC honestChal MP ws
      (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B)
      (c_L.data.regs regKiFuel) snap)
    (fun q => q matches .inr (.inl (.inr _))) (c_L.data.regs regCap1)
  hQB2 : IsQueryBoundP (hmObsRhs P ansC honestChal MP ws
      (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B)
      (c_L.data.regs regKiFuel) snap)
    (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2)

/-- Post-query-stub configuration state shared between `halts` and `obs` adversary loops. -/
private structure HMAdvQStep (P : HMLoopParams) (c_B : RAMCfg P.r_B) (c_L c_q : HMCfg P.r_B)
    (ptr len outR outLen : Fin P.r_B) (kSite : ℕ) : Prop where
  hpcQ : c_q.pc = P.layout.advQHandlerPC
  hInvQ : HMGlobalInv P.w P.bankSize P.Q_L c_q
  hMemQ : c_q.data.mem = c_L.data.mem
  htQ : c_q.time ≤ c_L.time + 6
  hPtrQ : c_q.data.regs regAPtr = c_B.data.regs ptr
  hLenQ : c_q.data.regs regALen = c_B.data.regs len
  hOutQ : c_q.data.regs regAOut = c_B.data.regs outR
  hRetQ : c_q.data.regs regRetIdx = kSite
  hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg
  hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
    unpackWords P.w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len)
  hPtrWFPos : 1 ≤ wordsFor P.w (c_B.data.regs len)
  hPtrHi4 : c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len) ≤ 4 * bankSz P.w
  hUnpB : unpackWords P.w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
    unpackWords P.w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len)

/-- Static loop-level context shared by `advLoop_halts`, `advLoop_obs`, and their helpers. -/
private structure HMLoopCtx {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In Out : Type} [BitCodec Out] (P : HMLoopParams) (ansC : C.Domain → ℕ)
    (ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop) : Prop where
  hQCntH : (advQuerySitesAux 0 P.R.handleP).length ≤ 256
  hQCntF : (advQuerySitesAux 0 P.R.finishP).length ≤ 256
  hDispB : advDispFuel (advQuerySitesAux 0 P.p_B).length ≤ 192
  hFitsBQ : Fits P.w (advQuerySitesAux 0 P.p_B).length
  hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC)
  hWordsKi : wordsFor P.w P.n_ki + 1 ≤ P.bankSize
  hStepFuel : ∀ kq : KeyIndQuery P.S, (BitCodec.encode kq).length ≤ P.n_ki →
    stepFuel P.w P.R.tStep P.R.tStepK ws.game kq ≤ P.stepMax (keyIndQueryKind kq)
  hUnifStep : P.useUnif = true → ∀ k : Fin 2, P.stepMax k = P.R.tStep
  hStepH : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot P.R.r) (kq : KeyIndQuery P.S),
    Inv_loop (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
    (BitCodec.encode kq).length ≤ P.n_ki →
    ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
        (ramRunPhase (spec := primSpec + C) P.w RAMMacros.none P.R.handleP
          (stepFuel P.w P.R.tStep P.R.tStepK ws.game kq) snap (BitCodec.encode kq)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P.w P.R.tStep P.R.tStepK ws.game kq ∧
        c.queries ≤ P.qKind (keyIndQueryKind kq) ∧ (∀ a ∈ c.touched, a < P.bankSize) ∧
        BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
          Σ q', (keyIndSpec P.S).Range q') ∧
        Inv_loop qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
          ⟨c.data, c.touched⟩
  hFinH : ∀ (qRem : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot P.R.r) (bOut : Bool),
    Inv_loop qRem rem snap →
    ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
        (ramRunPhase (spec := primSpec + C) P.w RAMMacros.none P.R.finishP P.R.tFin snap
          (BitCodec.encode bOut)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ P.R.tFin ∧ c.queries ≤ P.qFin ∧
        (∀ a ∈ c.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)

/-- Bundled adversary `querySite` properties shared across MPrim & KeyInd query continuations. -/
private structure HMAdvQSite {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (P : HMLoopParams)
    (c_B : RAMCfg P.r_B) (ptr len outR outLen : Fin P.r_B) (kSite : ℕ)
    (gq : (MPrimGA ℓ Pt + keyIndSpec P.S).Domain) (rem : List Bool) : Prop where
  hpB : P.p_B[c_B.pc]? = some (.query ptr len outR outLen)
  hk : kSite < (advQuerySitesAux 0 P.p_B).length
  hSiteEq : (advQuerySitesAux 0 P.p_B)[kSite]'hk = (c_B.pc, ptr, len, outR, outLen)
  hQB : c_B.queries < P.Q_B
  hPreTB : c_B.time + (1 + wordsFor P.w (c_B.data.regs len)) ≤ P.T_B
  hFitQ : Fits P.w (c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len))
  hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec P.S).Domain)
    (unpackWords P.w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (gq, rem)

/-- Bundled post-`hmAdvQHandler_ki_exec` + `ramLoad` state passed to `hmRPhase_*` and `hmAdvLoop_ki_finish`. -/
private structure HMKiPrep {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type}
    (P : HMLoopParams) (ansC : C.Domain → ℕ)
    (ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop)
    (c_B : RAMCfg P.r_B) (c_L c_q c_h : HMCfg P.r_B)
    (snap : RAMSnapshot P.R.r) (cR₀ : RAMCfg P.R.r) (kq : KeyIndQuery P.S) : Prop where
  hLoadR : ramLoad P.w snap (BitCodec.encode kq) = some cR₀
  eH : ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_q =
    ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_h
  hHaltsR : ramRunHaltsAt (primSpec + C) P.w P.R.handleP
    (stepFuel P.w P.R.tStep P.R.tStepK ws.game kq) (P.qKind (keyIndQueryKind kq)) P.bankSize
    (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < P.bankSize)
    (fun out σ =>
      BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
        Σ q', (keyIndSpec P.S).Range q') ∧
      Inv_loop (c_L.data.regs regKiFuel - 1)
        (Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] (keyIndQueryKind kq)
          ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) (keyIndQueryKind kq) - 1)) σ ∧
      ∀ a ∈ σ.touched, a < P.bankSize) (stepFuel P.w P.R.tStep P.R.tStepK ws.game kq) cR₀
  hFitR0 : RAMDataFits P.w cR₀.data
  hpcH : c_h.pc = hmPhaseBasePC P.w P.bankSize P.R P.hr₀ P.p_B 1 + callOff2 (hmPhaseProg P.R 1) cR₀.pc
  hInvH : HMGlobalInv P.w P.bankSize P.Q_L c_h
  hStgH : c_h.data.regs regStage = hmStageBase P.w
  hPhH : c_h.data.regs regKiSavePh = 1
  hRegsH : ∀ i : Fin P.R.r, c_h.data.regs (fR (embHM P.hr₀ i)) = cR₀.data.regs i
  hMemR0 : ∀ a < P.bankSize, c_h.data.mem (hmBankBase P.w + a) = cR₀.data.mem a
  hBOutH : c_h.data.regs regBSaveOut = c_q.data.regs regAOut
  hBRetH : c_h.data.regs regBSaveRet = c_q.data.regs regRetIdx
  hBQLH : c_h.data.regs regBSaveQL = (BitCodec.encode kq).length
  hFuelH : c_h.data.regs regKiFuel = c_q.data.regs regKiFuel - 1
  hRem0H : c_h.data.regs regKiRem0 =
    if keyIndQueryKind kq = 0 then c_q.data.regs regKiRem0 - 1 else c_q.data.regs regKiRem0
  hRem1H : c_h.data.regs regKiRem1 =
    if keyIndQueryKind kq = 1 then c_q.data.regs regKiRem1 - 1 else c_q.data.regs regKiRem1
  hUnpStgH : unpackWords P.w c_h.data.mem (hmStageBase P.w) (BitCodec.encode kq).length = BitCodec.encode kq
  hMem4H : ∀ a < 4 * bankSz P.w, c_h.data.mem a = c_q.data.mem a
  hFrH : ∀ rg ∉ [regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel, regKiRem0, regKiRem1],
    c_h.data.regs rg = c_q.data.regs rg
  htH : c_h.time + (12 * (stepFuel P.w P.R.tStep P.R.tStepK ws.game kq - cR₀.time) +
      96 * (P.qKind (keyIndQueryKind kq) - cR₀.queries) + 16) +
    (P.T_B - c_B.time) + (P.Q_B - c_B.queries) * 512 +
    (c_L.data.regs regKiFuel - 1) * (64 * P.n_ki + 21 * P.maxAns + 200) +
    P.remR (c_h.data.regs regKiFuel) (c_h.data.regs regKiRem0) (c_h.data.regs regKiRem1) +
    (12 * P.R.tFin + 96 * P.qFin + P.bankSize + 32 * P.n_ki + 100) +
    (32 * P.n_ki + 21 * P.maxAns + 100) ≤ P.maxTime

/-- Bundled `hmRPhase` exit state passed to `hmAdvLoop_ki_finish`. -/
private structure HMRPhaseExit (P : HMLoopParams) (c_h c_ex : HMCfg P.r_B)
    (cR' : RAMCfg P.R.r) (out_R : List Bool) : Prop where
  hFitR' : RAMDataFits P.w cR'.data
  hpcEx : c_ex.pc = hmPhaseExitPC P.w P.bankSize P.R P.hr₀ P.p_B 1
  hInvEx : HMGlobalInv P.w P.bankSize P.Q_L c_ex
  hStgEx : c_ex.data.regs regStage = hmStageBase P.w
  hPhEx : c_ex.data.regs regKiSavePh = 1
  hPLo : hmBankBase P.w ≤ c_ex.data.regs regAPtr
  hPHi : c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ hmBankBase P.w + P.bankSize
  hUnpEx : unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R
  hRegsEx : ∀ i : Fin P.R.r, c_ex.data.regs (fR (embHM P.hr₀ i)) = cR'.data.regs i
  hMemBkEx : ∀ a < P.bankSize, c_ex.data.mem (hmBankBase P.w + a) = cR'.data.mem a
  hMem4Ex : ∀ a, (a < 4 * bankSz P.w ∨ (hmStageBase P.w ≤ a ∧ a < hmStageBase P.w + bankSz P.w)) →
    c_ex.data.mem a = c_h.data.mem a
  hFrEx : ∀ rg ∉ hmRPhaseMutRegs, (∀ i : Fin P.R.r, rg ≠ fR (embHM P.hr₀ i)) →
    c_ex.data.regs rg = c_h.data.regs rg

/-- Bundled post-`hmAdvQHandler_mprim_exec` state shared by MPrim dispatch and resume. -/
private structure HMMPrimDisp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    (P : HMLoopParams) (c_q c_d : HMCfg P.r_B) : Prop where
  eD : ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_q =
    ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_d
  hpcD : c_d.pc = 14
  hInvD : HMGlobalInv P.w P.bankSize P.Q_L c_d
  hT1D : c_d.data.regs regTmp1 = c_q.data.regs regAPtr
  hT2D : c_d.data.regs regTmp2 = c_q.data.regs regAOut
  hSBD : c_d.data.regs regSrcB = c_q.data.regs regALen
  hRCD : c_d.data.regs regRCaller = 0
  hMemD : c_d.data.mem = c_q.data.mem
  htD : c_d.time ≤ c_q.time + 8
  hFrD : ∀ rg ∉ [regTmp1, regTmp2, regTmp3, regSrcB, regRCaller], c_d.data.regs rg = c_q.data.regs rg

private theorem advStep_det_preserves_hmInv {r_B w bankSize Q_L : ℕ}
    {c_B' : RAMCfg r_B} {c_L c_L' : HMCfg r_B}
    (hFitB' : RAMDataFits w c_B'.data) (hInv : HMGlobalInv w bankSize Q_L c_L)
    (hFr : ∀ rg : HMReg r_B, (∀ j : Fin r_B, rg ≠ embA1 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMem4 : ∀ a < 4 * bankSz w, c_L'.data.mem a = c_B'.data.mem a)
    (hMemHi : ∀ a, 4 * bankSz w ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hq : c_L'.queries = c_L.queries)
    (hTc : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 (4 * bankSz w)) :
    HMGlobalInv w bankSize Q_L c_L' :=
  hInv.of_pres (fun rg hrg => hFr rg (hmInvRegs_ne_embA1 hrg))
    (fun a ha => by
      by_cases h4 : a < 4 * bankSz w
      · rw [hMem4 a h4]; exact hFitB'.2 a
      · rw [hMemHi a (by omega)]; exact hInv.hMemFit a ha)
    (fun a ha => by
      rcases Finset.mem_union.1 (hTc ha) with h0 | h4
      · exact hInv.hTouched a h0
      · rw [Finset.mem_Ico] at h4; omega) hq

private theorem hmInv_pres_disp_adv {r_B w bankSize Q_L : ℕ} {outLen : Fin r_B}
    {c32 cDisp cNext : HMCfg r_B} (hInv32 : HMGlobalInv w bankSize Q_L c32)
    (hMemDisp : cDisp.data.mem = c32.data.mem) (hqDisp : cDisp.queries = c32.queries)
    (hTcDisp : cDisp.touched = c32.touched)
    (hFrDisp : ∀ rg : HMReg r_B, rg ≠ regSrcB → cDisp.data.regs rg = c32.data.regs rg)
    (hMemNext : cNext.data.mem = cDisp.data.mem) (hqNext : cNext.queries = cDisp.queries)
    (hTcNext : cNext.touched = cDisp.touched)
    (hFrNext : ∀ rg : HMReg r_B, rg ≠ regTmp1 → rg ≠ embA1 outLen →
      cNext.data.regs rg = cDisp.data.regs rg) :
    HMGlobalInv w bankSize Q_L cNext :=
  hInv32.of_pres (fun rg hrg =>
    (hFrNext rg (by simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
                    rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hm_ne)
      (hmInvRegs_ne_embA1 hrg outLen)).trans
      (hFrDisp rg (by simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
                      rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hm_ne)))
    (hMemNext ▸ hMemDisp ▸ hInv32.hMemFit) (hTcNext ▸ hTcDisp ▸ hInv32.hTouched) (hqNext.trans hqDisp)

private theorem hmInv_pres_next {r_B w bankSize Q_L : ℕ} {outLen : Fin r_B}
    {cDisp cNext : HMCfg r_B} (hInvDisp : HMGlobalInv w bankSize Q_L cDisp)
    (hMemNext : cNext.data.mem = cDisp.data.mem) (hqNext : cNext.queries = cDisp.queries)
    (hTcNext : cNext.touched = cDisp.touched)
    (hFrNext : ∀ rg : HMReg r_B, rg ≠ regTmp1 → rg ≠ embA1 outLen →
      cNext.data.regs rg = cDisp.data.regs rg) :
    HMGlobalInv w bankSize Q_L cNext :=
  hmInv_pres_disp_adv hInvDisp rfl rfl rfl (fun _ _ => rfl) hMemNext hqNext hTcNext hFrNext

private theorem decode_mprim_sum_pair_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q') =
      BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q') := rfl

private theorem qBufOK_keyInd_extract {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {w n_ki rawLen : ℕ} {mem : ℕ → ℕ} {ptr : ℕ} {kq : KeyIndQuery S} {rem : List Bool}
    (hw0 : 0 < w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w mem ptr rawLen) = some (.inr kq, rem))
    (hOK : match unpackWords w mem ptr rawLen with
      | false :: _ => True
      | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq' : KeyIndQuery S,
          unpackWords w mem ptr rawLen = true :: BitCodec.encode kq') :
    rawLen = (BitCodec.encode kq).length + 1 ∧
      (BitCodec.encode kq).length ≤ n_ki ∧
      unpackWords w mem ptr rawLen = true :: BitCodec.encode kq := by
  have hLen := unpackWords_length hw0 mem ptr rawLen
  cases hU : unpackWords w mem ptr rawLen with
  | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
  | cons b tl =>
    cases b
    · rw [hU] at hDec; simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
      obtain ⟨_, _, hEq⟩ := hDec; cases hEq
    · rw [hU] at hOK hDec hLen
      obtain ⟨hRL, kq', hEq⟩ := hOK
      rw [hEq] at hDec hLen
      change Option.map (fun p : KeyIndQuery S × List Bool => (Sum.inr p.1, p.2))
        (BitCodec.decode (α := KeyIndQuery S) (BitCodec.encode kq')) = some (.inr kq, rem) at hDec
      rw [← List.append_nil (BitCodec.encode kq'), lawful_keyIndQuery S kq' []] at hDec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hDec
      obtain ⟨hEqK, _⟩ := hDec; subst hEqK; simp only [List.length_cons] at hLen
      exact ⟨by omega, by omega, hEq⟩

private theorem ico_hi_le_of_pos {a len B : ℕ} (hPos : 1 ≤ len)
    (h : ∀ x ∈ Finset.Ico a (a + len), x < B) : a + len ≤ B := by
  have hLast := h (a + len - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega

private theorem bool_decode_eq_some_iff {bs : List Bool} {y : Bool} {rem : List Bool} :
    BitCodec.decode (α := Bool) bs = some (y, rem) ↔ bs = y :: rem := by
  cases bs <;> simp [BitCodec.decode]

private theorem hmDispatchRet_adv_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    (P : HMLoopParams) (c : HMCfg P.r_B) :
    c.pc = 32 → c.data.regs regZero = 0 → c.data.regs regOne = 1 →
    c.data.regs regRCaller = 0 → c.time + 5 ≤ P.maxTime →
    ∃ c' : HMCfg P.r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c' ∧
      c'.pc = P.layout.advDispPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + 5 ∧
      c'.data.regs regSrcB = c.data.regs regOutLen ∧
      ∀ rg : HMReg P.r_B, rg ≠ regSrcB → c'.data.regs rg = c.data.regs rg := by
  intro hpc hZ hO hRC hTime
  have hParts := hndlMPrim1Prog_parts P.w P.bankSize P.inWords P.maxAns P.qPrimR P.cAdvK P.qChalR
    P.qFuel P.cnt0 P.cnt1 P.R P.hr₀ P.p_B
  obtain ⟨c1, e1, hpc1, hD1, hq1, hTc1, ht1⟩ :=
    hmDispatchRet_exec (spec := MPrimGA ℓ Pt + C) (w := P.w) (maxTime := P.maxTime) hParts.2.2.1 c hpc hZ hO (by omega)
  simp only [hRC, ↓reduceIte] at hpc1
  have hPM : ProgAt P.prog P.layout.advMPrimRetPC ([.copy regSrcB regOutLen] ++ [.jump P.layout.advDispPC]) :=
    hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e2 := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := P.w) (maxTime := P.maxTime)
    (is := [.copy regSrcB regOutLen]) (c := c1) hPM hpc1 trivial (by dsimp only [List.length_singleton]; omega)
  refine ⟨⟨P.layout.advDispPC, _, c1.time + 2, c1.queries, c1.touched⟩, e1.trans e2, rfl,
    by dsimp only [straightData, RAMData.set]; rw [hD1], hq1, hTc1, by dsimp only; omega,
    by dsimp only [straightData, RAMData.set]; rw [Function.update_self, hD1],
    fun rg hrg => by dsimp only [straightData, RAMData.set]; rw [Function.update_of_ne hrg, hD1]⟩

private theorem hmInitExit_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    (P : HMLoopParams) (c : HMCfg P.r_B) :
    c.pc = P.layout.initExitPC → c.data.regs regOne = 1 → c.time + 2 ≤ P.maxTime →
    ∃ c' : HMCfg P.r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c' ∧
      c'.pc = P.layout.advBasePC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time = c.time + 2 ∧ c'.data.regs regKiSavePh = 1 ∧
      ∀ rg : HMReg P.r_B, rg ≠ regKiSavePh → c'.data.regs rg = c.data.regs rg := by
  intro hpc hO hTime
  have hParts := hndlMPrim1Prog_parts P.w P.bankSize P.inWords P.maxAns P.qPrimR P.cAdvK P.qChalR
    P.qFuel P.cnt0 P.cnt1 P.R P.hr₀ P.p_B
  have hPI : ProgAt P.prog P.layout.initExitPC ([.copy regKiSavePh regOne] ++ [.jump P.layout.advBasePC]) :=
    hParts.2.2.2.2.2.2.2.2.1
  have e := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := P.w) (maxTime := P.maxTime)
    (is := [.copy regKiSavePh regOne]) (c := c) hPI hpc trivial (by omega)
  refine ⟨⟨P.layout.advBasePC, _, c.time + 2, c.queries, c.touched⟩, e, rfl, rfl, rfl, rfl, rfl,
    by simp [straightData, RAMData.set, hO],
    fun rg hrg => by simp [straightData, RAMData.set, Function.update_of_ne hrg]⟩

private theorem hmFinExit_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    (P : HMLoopParams) (c : HMCfg P.r_B) (outBits : List Bool) :
    c.pc = P.layout.finExitPC → HMGlobalInv P.w P.bankSize P.Q_L c →
    hmBankBase P.w ≤ c.data.regs regAPtr →
    c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ hmBankBase P.w + P.bankSize →
    unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = outBits →
    c.time + 1 + P.bankSize ≤ P.maxTime →
    ∃ c_end : HMCfg P.r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c = pure (some (outBits, c_end)) ∧
      c_end.time ≤ c.time + 1 + P.bankSize ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 8 * bankSz P.w) := by
  intro hpc hInv hPLo hPHi hUnp hTime
  have hParts := hndlMPrim1Prog_parts P.w P.bankSize P.inWords P.maxAns P.qPrimR P.cAdvK P.qChalR
    P.qFuel P.cnt0 P.cnt1 P.R P.hr₀ P.p_B
  have hP : P.prog[P.layout.finExitPC]? = some (.halt regAPtr regALen) :=
    hParts.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (by simp)
  have hBkLt := P.G.hBankLt; have hBP := P.G.bankPos
  have hFitEnd : Fits P.w (c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen)) :=
    P.G.fits_of_lt8 (by unfold hmBankBase at hPHi; omega)
  let c_end : HMCfg P.r_B := ⟨c.pc, c.data, c.time + 1 + wordsFor P.w (c.data.regs regALen),
    c.queries, c.touched ∪ Finset.Ico (c.data.regs regAPtr)
      (c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen))⟩
  have eH : ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c = pure (some (outBits, c_end)) := by
    refine ramExec_det_halt (hpc ▸ hP) (by dsimp [ramInstrPreCost]; omega) ?_ (by dsimp [c_end]; omega)
    unfold ramStep; rw [show P.prog[c.pc]? = some (.halt regAPtr regALen) from hpc ▸ hP]
    simp only [hFitEnd, ↓reduceIte, hUnp]; rfl
  refine ⟨c_end, eH, by dsimp [c_end]; omega, rfl, fun a ha => ?_⟩
  rcases Finset.mem_union.1 ha with ha0 | haI
  · exact hInv.hTouched a ha0
  · rw [Finset.mem_Ico] at haI; unfold hmBankBase at hPHi; omega

private theorem ramStepWithin_query_mem_supportAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {gq : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hPreT : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T)
    (hFitQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (gq, rem))
    (a : spec.Range gq) (hSh : ShortAnsAt spec ansB gq a)
    (hFitP : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q')).length)
    (hFitOut : Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q'))).length))
    (hTime : c.time + 1 + wordsFor w (c.data.regs len) +
      (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q'))).length ≤ T) :
    RAMStep.next (hmAdvNextCfg w c ptr len outR outLen (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q'))) ∈
      supportAnsAt (spec := spec) ansB (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hPreT, ↓reduceIte, hFitQ, hDec, bind_assoc,
    supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  refine ⟨a, ?_, ?_⟩
  · change a ∈ support (simulateQ (restrictAnsAt ansB)
      (liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inr gq))))
    rw [simulateQ_spec_query]; simp only [restrictAnsAt, support_map, Set.mem_image]
    exact ⟨⟨a, hSh⟩, by simp, rfl⟩
  · simp only [hFitP, hFitOut, and_self, ↓reduceIte, simulateQ_pure,
      support_pure, Set.mem_singleton_iff, exists_eq_left, hTime]

private theorem mprimHandleLoopHndl_query_bind_mprim {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιC : Type} {G : OracleSpec ιG} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {aOut : Type} {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (mpq : (MPrimGA ℓ Pt).Domain)
    (k : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    mprimHandleLoopHndl ℓ Pt (C := C) w handleP tStep game cAOut
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inl mpq))) :
            OracleComp _ _) >>= k) fuel snap =
      (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr (.inl mpq))) :
          OracleComp _ _) >>= fun a =>
        mprimHandleLoopHndl ℓ Pt (C := C) w handleP tStep game cAOut (k a) fuel snap := by
  dsimp only [mprimHandleLoopHndl]; rw [OracleComp.construct_query_bind]

private theorem mprimHandleLoopHndl_query_bind_ki {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιC : Type} {G : OracleSpec ιG} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {aOut : Type} {r : ℕ} (w : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : MainSecurity.WireCodec aOut)
    (kq : G.Domain)
    (k : G.Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) aOut)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    mprimHandleLoopHndl ℓ Pt (C := C) w handleP tStep game cAOut
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr kq))) :
            OracleComp _ _) >>= k) (fuel + 1) snap =
      simulateQ (embedChalHndl ℓ Pt C)
          (evalRAMPhase (spec := primSpec + C) w RAMMacros.none handleP (tStep kq) snap (game.encQ kq)) >>=
        fun p => mprimHandleLoopHndl ℓ Pt (C := C) w handleP tStep game cAOut (k (game.decR kq p.1)) fuel p.2 := by
  dsimp only [mprimHandleLoopHndl]; rw [OracleComp.construct_query_bind]

/-- Shared single-step `HMLoopRel` preservation for `detStep` and `randStep`. -/
private theorem hmAdvLoop_step_rel {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : HMLoopParams) (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop)
    {fuel : ℕ} {c_B c_B' : RAMCfg P.r_B} {c_L c_L' : HMCfg P.r_B} {snap : RAMSnapshot P.R.r}
    (rel : HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop (fuel + 1) c_B c_L snap)
    (hH' : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec P.S) P.w P.p_B P.T_B P.Q_B P.Sp_B
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0))
      (fun s => ∀ a ∈ s, a < 4 * bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (hStepV : RAMStep.next c_B' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec P.S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0))
      (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.T_B P.p_B c_B))
    (hFitB' : RAMDataFits P.w c_B'.data)
    (htLe : c_B.time + 1 ≤ P.T_B) (htB' : c_B'.time = c_B.time + 1) (hqB' : c_B'.queries = c_B.queries)
    (hpc' : c_L'.pc = P.layout.advBasePC + c_B'.pc)
    (hRegsB' : ∀ j : Fin P.r_B, c_L'.data.regs (embA1 j) = c_B'.data.regs j)
    (hFr' : ∀ rg : HMReg P.r_B, (∀ j : Fin P.r_B, rg ≠ embA1 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMem4' : ∀ a < 4 * bankSz P.w, c_L'.data.mem a = c_B'.data.mem a)
    (hMemHi' : ∀ a, 4 * bankSz P.w ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (htL' : c_L'.time = c_L.time + 1) (hqL' : c_L'.queries = c_L.queries)
    (hTc' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 (4 * bankSz P.w)) :
    HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop fuel c_B' c_L' snap :=
  { hH := hH', hC := rel.hC.2 (.next c_B') hStepV, hFitB := hFitB', hFitS := rel.hFitS
    hInvL := by rw [hFr' _ hm_ne_emb, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]; exact rel.hInvL
    hpcL := hpc'
    hInv := advStep_det_preserves_hmInv hFitB' rel.hInv hFr' hMem4' hMemHi' hqL' hTc'
    hStg := (hFr' _ hm_ne_emb).trans rel.hStg
    hPh := (hFr' _ hm_ne_emb).trans rel.hPh
    hRegsB := hRegsB', hMemB := hMem4'
    hRegsR := fun i => (hFr' _ (hm_fR_embHM_ne_embA1 i)).trans (rel.hRegsR i)
    hMemR := fun a ha => (hMemHi' (hmBankBase P.w + a) (by unfold hmBankBase; omega)).trans (rel.hMemR a ha)
    hTime := by
      have hT := rel.hTime; dsimp only [HMLoopParams.budget, HMLoopParams.remR] at hT ⊢
      rw [htL', htB', hqB', hFr' _ hm_ne_emb, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]; omega }

/-- Shared `detStep` transition for `HMLoopRel`. -/
private theorem hmAdvLoop_det_rel {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : HMLoopParams) (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop)
    {fuel : ℕ} {c_B c_B' : RAMCfg P.r_B} {c_L c_L' : HMCfg P.r_B} {snap : RAMSnapshot P.R.r}
    (rel : HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop (fuel + 1) c_B c_L snap)
    (hStep : ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.T_B P.p_B c_B =
      pure (.next c_B'))
    (hH' : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec P.S) P.w P.p_B P.T_B P.Q_B P.Sp_B
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0))
      (fun s => ∀ a ∈ s, a < 4 * bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (htB' : c_B'.time = c_B.time + 1) (hqB' : c_B'.queries = c_B.queries)
    (hpc' : c_L'.pc = P.layout.advBasePC + c_B'.pc)
    (hRegsB' : ∀ j : Fin P.r_B, c_L'.data.regs (embA1 j) = c_B'.data.regs j)
    (hFr' : ∀ rg : HMReg P.r_B, (∀ j : Fin P.r_B, rg ≠ embA1 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMem4' : ∀ a < 4 * bankSz P.w, c_L'.data.mem a = c_B'.data.mem a)
    (hMemHi' : ∀ a, 4 * bankSz P.w ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (htL' : c_L'.time = c_L.time + 1) (hqL' : c_L'.queries = c_L.queries)
    (hTc' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 (4 * bankSz P.w)) :
    HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop fuel c_B' c_L' snap :=
  hmAdvLoop_step_rel P Inv_loop rel hH' (by rw [hStep, supportAnsAt_pure]; rfl)
    ((ramDataFits_ramStepWithin rel.hFitB (by rw [hStep]; simp)).1 c_B' rfl)
    (by cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega)
    htB' hqB' hpc' hRegsB' hFr' hMem4' hMemHi' htL' hqL' hTc'

/-- Shared `randStep` transition for `HMLoopRel`. -/
private theorem hmAdvLoop_rand_rel {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : HMLoopParams) (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop)
    {fuel : ℕ} {c_B : RAMCfg P.r_B} {c_L : HMCfg P.r_B} {snap : RAMSnapshot P.R.r}
    {d s : Fin P.r_B} {c_B_next : Fin (c_B.data.regs s + 1) → RAMCfg P.r_B}
    {c_L_next : Fin (c_B.data.regs s + 1) → HMCfg P.r_B}
    (rel : HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop (fuel + 1) c_B c_L snap)
    (hpR : P.p_B[c_B.pc]? = some (.rand d s)) (htLe : c_B.time + 1 ≤ P.T_B)
    (hStep : ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.T_B P.p_B c_B =
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec P.S)) (.inl (c_B.data.regs s))) :
          OracleComp _ _) >>= fun v => pure (.next (c_B_next v))))
    (hH' : ∀ v, ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec P.S) P.w P.p_B P.T_B P.Q_B P.Sp_B
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0))
      (fun s => ∀ a ∈ s, a < 4 * bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel (c_B_next v))
    (hNextProps : ∀ v, (c_B_next v).time = c_B.time + 1 ∧ (c_B_next v).queries = c_B.queries)
    (v : Fin (c_B.data.regs s + 1))
    (hpc' : (c_L_next v).pc = P.layout.advBasePC + (c_B_next v).pc)
    (hRegsB' : ∀ j : Fin P.r_B, (c_L_next v).data.regs (embA1 j) = (c_B_next v).data.regs j)
    (hFr' : ∀ rg : HMReg P.r_B, (∀ j : Fin P.r_B, rg ≠ embA1 j) →
      (c_L_next v).data.regs rg = c_L.data.regs rg)
    (hMem' : (c_L_next v).data.mem = c_L.data.mem)
    (htL' : (c_L_next v).time = c_L.time + 1) (hqL' : (c_L_next v).queries = c_L.queries)
    (hTc' : (c_L_next v).touched = c_L.touched) :
    HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop fuel (c_B_next v) (c_L_next v) snap := by
  have hMem : RAMStep.next (c_B_next v) ∈
      support (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.T_B P.p_B c_B) := by
    rw [hStep, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
  have hMemB_next : (c_B_next v).data.mem = c_B.data.mem := by
    have hM := hMem; unfold ramStepWithin ramStep at hM
    simp only [hpR, ramInstrPreCost, htLe, ↓reduceIte, bind_assoc, pure_bind, mem_support_bind_iff] at hM
    obtain ⟨w', _, hEq⟩ := hM
    dsimp only [OracleSpec.Range, unifSpec] at w' hEq
    by_cases hFw : Fits P.w w'.val <;>
      (simp only [hFw, ↓reduceIte] at hEq
       simp only [htLe, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hEq)
    rw [hEq]; rfl
  exact hmAdvLoop_step_rel P Inv_loop rel (hH' v)
    (by rw [hStep]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff,
          simulateQ_pure, support_pure, Set.mem_singleton_iff]; exact ⟨v, by simp [restrictAnsAt], rfl⟩)
    ((ramDataFits_ramStepWithin rel.hFitB hMem).1 _ rfl) htLe (hNextProps v).1 (hNextProps v).2
    hpc' hRegsB' hFr' (fun a ha => (congrFun hMem' a).trans (hMemB_next ▸ rel.hMemB a ha))
    (fun a _ => congrFun hMem' a) htL' hqL' (by rw [hTc']; exact Finset.subset_union_left)

private theorem hmAdvLoop_nextFitB {r_B w : ℕ} {c_B : RAMCfg r_B} {ptr len outR outLen : Fin r_B}
    {bBits : List Bool} (hFitB : RAMDataFits w c_B.data) (hFitP : Fits w bBits.length) :
    RAMDataFits w (hmAdvNextCfg w c_B ptr len outR outLen bBits).data :=
  ⟨fun j => by
    by_cases hj : j = outLen
    · subst hj; dsimp only [hmAdvNextCfg]; rw [Function.update_self]; exact hFitP
    · dsimp only [hmAdvNextCfg]; rw [Function.update_of_ne hj]; exact hFitB.1 j,
   memFit_writeWords_packBits hFitB.2 _ _⟩

private theorem hmAdvDisp_P {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    (P : HMLoopParams) {pcQ : ℕ} {ptr len outR outLen : Fin P.r_B} {kSite : ℕ}
    (hk : kSite < (advQuerySitesAux 0 P.p_B).length)
    (hSiteEq : (advQuerySitesAux 0 P.p_B)[kSite]'hk = (pcQ, ptr, len, outR, outLen))
    (hFitsBQ : Fits P.w (advQuerySitesAux 0 P.p_B).length) (c : HMCfg P.r_B)
    (hpc : c.pc = P.layout.advDispPC) (hRet : c.data.regs regRetIdx = kSite)
    (hTime : c.time + (2 * advDispFuel (advQuerySitesAux 0 P.p_B).length + 2) ≤ P.maxTime) :
    ∃ c' : HMCfg P.r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c' ∧
      c'.pc = P.layout.advBasePC + (pcQ + 1) ∧ c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 P.p_B).length + 2) ∧
      c'.data.regs (embA1 outLen) = c.data.regs regSrcB ∧
      ∀ rg : HMReg P.r_B, rg ≠ regTmp1 → rg ≠ embA1 outLen → c'.data.regs rg = c.data.regs rg :=
  hmAdvDisp_exec (spec := MPrimGA ℓ Pt + C) (w := P.w) (bankSize := P.bankSize)
    (inWords := P.inWords) (maxAns := P.maxAns) (qPrimR := P.qPrimR) (cAdvK := P.cAdvK)
    (qChalR := P.qChalR) (qFuel := P.qFuel) (cnt0 := P.cnt0) (cnt1 := P.cnt1)
    (maxTime := P.maxTime) (R := P.R) (hr₀ := P.hr₀) (p_B := P.p_B) hk hSiteEq hFitsBQ c hpc hRet hTime

/-- Shared `querySite` preparation producing `HMAdvQStep`. -/
private theorem hmAdvLoop_q_prep {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : HMLoopParams) {c_B : RAMCfg P.r_B} {c_L c_q : HMCfg P.r_B}
    {ptr len outR outLen : Fin P.r_B} {kSite : ℕ}
    {gq : (MPrimGA ℓ Pt + keyIndSpec P.S).Domain} {rem : List Bool}
    (hInv : HMGlobalInv P.w P.bankSize P.Q_L c_L)
    (hMemB : ∀ a < 4 * bankSz P.w, c_L.data.mem a = c_B.data.mem a)
    (hPtr4 : ∀ x ∈ Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len)),
      x < 4 * bankSz P.w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec P.S).Domain)
      (unpackWords P.w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len)) = some (gq, rem))
    (hpcQ : c_q.pc = P.layout.advQHandlerPC)
    (hMemQ : c_q.data.mem = c_L.data.mem) (hqQ : c_q.queries = c_L.queries)
    (hTcQ : c_q.touched = c_L.touched) (htQ : c_q.time ≤ c_L.time + 6)
    (hPtrQ : c_q.data.regs regAPtr = c_B.data.regs ptr)
    (hLenQ : c_q.data.regs regALen = c_B.data.regs len)
    (hOutQ : c_q.data.regs regAOut = c_B.data.regs outR)
    (hRetQ : c_q.data.regs regRetIdx = kSite)
    (hFrQ : ∀ rg ∉ [regAPtr, regALen, regAOut, regRetIdx], c_q.data.regs rg = c_L.data.regs rg) :
    HMAdvQStep P c_B c_L c_q ptr len outR outLen kSite := by
  have hw0 := P.G.hw0
  have hPtrWFPos : 1 ≤ wordsFor P.w (c_B.data.regs len) := by
    have h1 : 1 ≤ c_B.data.regs len := by
      cases hU : unpackWords P.w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) with
      | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
      | cons _ _ =>
        have := congrArg List.length hU; rw [unpackWords_length hw0] at this; simp at this; omega
    rw [show c_B.data.regs len = (c_B.data.regs len - 1) + 1 by omega, wordsFor_succ hw0]
    exact Nat.succ_pos _
  have hPtrHi4 : c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len) ≤ 4 * bankSz P.w :=
    ico_hi_le_of_pos hPtrWFPos hPtr4
  exact
    { hpcQ, hMemQ, htQ, hPtrQ, hLenQ, hOutQ, hRetQ, hFrQ, hPtrWFPos, hPtrHi4
      hInvQ := hInv.of_frame hFrQ hm_inv_disj (hMemQ ▸ hInv.hMemFit) (hTcQ ▸ hInv.hTouched) hqQ
      hUnpQ := by rw [hMemQ, hPtrQ, hLenQ]
      hUnpB := by
        refine List.ext_getElem (by rw [unpackWords_length hw0, unpackWords_length hw0]) fun i hi _ => ?_
        rw [unpackWords_length hw0] at hi
        rw [unpackWords_getElem hw0 _ _ _ i hi, unpackWords_getElem hw0 _ _ _ i hi]
        exact congrArg (fun v => Nat.testBit v (i % P.w))
          (hMemB (c_B.data.regs ptr + i / P.w) (by have := div_lt_wordsFor hw0 hi; omega)).symm }

private theorem ico_hi_le_of_nonempty {w a B : ℕ} (hw0 : 0 < w) {bs : List Bool}
    (h1 : 1 ≤ bs.length) (h : ∀ x ∈ Finset.Ico a (a + (packBits w bs).length), x < B) :
    a + (packBits w bs).length ≤ B :=
  ico_hi_le_of_pos (by
    rw [packBits_length hw0, show bs.length = (bs.length - 1) + 1 by omega, wordsFor_succ hw0]
    exact Nat.succ_pos _) h

private theorem hm_qb_congr {ι : Type} {W : OracleSpec ι} {α : Type}
    {P₁ P₂ : W.Domain → Prop} [DecidablePred P₁] [DecidablePred P₂]
    {oa₁ oa₂ : OracleComp W α} {m : ℕ}
    (hEq : oa₁ = oa₂) (hImp : ∀ q, P₂ q → P₁ q) (h : IsQueryBoundP oa₁ P₁ m) :
    IsQueryBoundP oa₂ P₂ m :=
  hEq ▸ isQueryBoundP_mono_pred oa₁ hImp h

private theorem hmAdv_ramRunWithin_query_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T fuel : ℕ} {p : RAMProgram r} {c : RAMCfg r} {ptr len outR outLen : Fin r}
    {gq : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hPreT : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T)
    (hFitQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (gq, rem)) :
    ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c =
      ((liftM (OracleSpec.query (spec := unifSpec + spec) (.inr gq)) :
          OracleComp _ (spec.Range gq)) >>= fun a =>
        let b := BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q')
        let c' := hmAdvNextCfg w c ptr len outR outLen b
        if Fits w b.length ∧ Fits w (c.data.regs outR + (packBits w b).length) then
          if c'.time ≤ T then ramRunWithin (spec := spec) w RAMMacros.none p T fuel c'
          else pure none
        else pure none) := by
  rw [ramRunWithin]; unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hPreT, ↓reduceIte, hFitQ, hDec, bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
  dsimp only [hmAdvNextCfg]
  by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q'))).length)
  · simp only [h1.1, h1.2, and_self, ↓reduceIte]
    by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', spec.Range q'))).length ≤ T <;>
      simp only [h2, ↓reduceIte, pure_bind, Finset.union_assoc]
  · simp [h1]

private theorem hmAdv_nodup_ctrl (r_B : ℕ) :
    List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (HMReg r_B)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hm_ne, hm_ne, hm_ne⟩, ⟨hm_ne, hm_ne⟩, hm_ne⟩

private theorem hmAdv_disj_ctrl (r_B : ℕ) (j : Fin r_B) :
    embA1 (r_R := rChain) j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List (HMReg r_B)) := by
  have := j.isLt; exact hm_nm

/-- Shared `haltSite` setup running `hExec`, `hmAdvHHandler_exec`, and `ramLoad` for `R.finishP`. -/
private theorem hmAdvLoop_finish_prep {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type} [BitCodec Out]
    (P : HMLoopParams) {ansC : C.Domain → ℕ}
    {ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out}
    {Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop}
    (ctx : HMLoopCtx P ansC ws Inv_loop)
    {fuel : ℕ} {c_B : RAMCfg P.r_B} {c_L : HMCfg P.r_B} {snap : RAMSnapshot P.R.r}
    {ptr len : Fin P.r_B} {outBits : List Bool}
    (rel : HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop fuel c_B c_L snap)
    (hUnpEq : unpackWords P.w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len) = outBits)
    (hPtr4 : ∀ x ∈ Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len)),
      x < 4 * bankSz P.w)
    (hPost : ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
    (hExec : c_L.time + 4 ≤ P.maxTime → ∃ c_h : HMCfg P.r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_L =
        ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_h ∧
      c_h.pc = P.layout.advHHandlerPC ∧ c_h.data.mem = c_L.data.mem ∧
      c_h.queries = c_L.queries ∧ c_h.touched = c_L.touched ∧ c_h.time ≤ c_L.time + 4 ∧
      c_h.data.regs regAPtr = c_B.data.regs ptr ∧ c_h.data.regs regALen = c_B.data.regs len ∧
      ∀ rg ∉ [regAPtr, regALen], c_h.data.regs rg = c_L.data.regs rg) :
    ∃ (bVal : Bool) (c_f : HMCfg P.r_B) (cR₀ : RAMCfg P.R.r),
      (∃ rem, BitCodec.decode (α := Bool) outBits = some (bVal, rem)) ∧
      ramLoad P.w snap (BitCodec.encode bVal) = some cR₀ ∧
      ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_L =
        ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_f ∧
      ramRunHaltsAt (primSpec + C) P.w P.R.finishP P.R.tFin P.qFin P.bankSize
        (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < P.bankSize)
        (fun out σ => (∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)) ∧
          ∀ a ∈ σ.touched, a < P.bankSize) P.R.tFin cR₀ ∧
      RAMDataFits P.w cR₀.data ∧
      c_f.pc = hmPhaseBasePC P.w P.bankSize P.R P.hr₀ P.p_B 2 + callOff2 (hmPhaseProg P.R 2) cR₀.pc ∧
      HMGlobalInv P.w P.bankSize P.Q_L c_f ∧
      c_f.data.regs regStage = hmStageBase P.w ∧ c_f.data.regs regKiSavePh = 2 ∧
      (∀ i : Fin P.R.r, c_f.data.regs (fR (embHM P.hr₀ i)) = cR₀.data.regs i) ∧
      (∀ a < P.bankSize, c_f.data.mem (hmBankBase P.w + a) = cR₀.data.mem a) ∧
      c_f.time + (12 * (P.R.tFin - cR₀.time) + 96 * (P.qFin - cR₀.queries) + 16) +
        (1 + P.bankSize) ≤ P.maxTime ∧
      c_f.data.regs regCap0 = c_L.data.regs regCap0 ∧
      c_f.data.regs regCap1 = c_L.data.regs regCap1 ∧
      c_f.data.regs regCap2 = c_L.data.regs regCap2 := by
  have hw0 := P.G.hw0; have hBkLt := P.G.hBankLt; have hT := rel.hTime
  dsimp only [HMLoopParams.budget, HMLoopParams.remR] at hT
  obtain ⟨bVal, rem, hDecB⟩ := hPost
  have hOutCons : outBits = bVal :: rem := bool_decode_eq_some_iff.1 hDecB
  have hPtrWFPos : 1 ≤ wordsFor P.w (c_B.data.regs len) := by
    have h1 : 1 ≤ c_B.data.regs len := by
      have := congrArg List.length hUnpEq; rw [unpackWords_length hw0, hOutCons] at this; simp at this; omega
    rw [show c_B.data.regs len = (c_B.data.regs len - 1) + 1 by omega, wordsFor_succ hw0]; exact Nat.succ_pos _
  have hPtrLt4 : c_B.data.regs ptr < 4 * bankSz P.w :=
    hPtr4 (c_B.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  obtain ⟨c_h, eH, hpcH, hMemH, hqH, hTcH, htH, hPtrH, hLenH, hFrH⟩ := hExec (by omega)
  have hInvH := rel.hInv.of_frame hFrH hm_inv_disj (hMemH ▸ rel.hInv.hMemFit) (hTcH ▸ rel.hInv.hTouched) hqH
  obtain ⟨c_f, eF, hpcF, hInvF, hPhF, hMemBkF, _, htF, hFrF⟩ :=
    hmAdvHHandler_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := P.maxTime) P.G c_h bVal rem hpcH hInvH
      (hPtrH ▸ hPtrLt4) (by rw [hMemH, hPtrH, hLenH, hUnpEq, hOutCons]) (by omega)
  obtain ⟨cR₀, hLoadR⟩ := ramLoad_exists snap (BitCodec.encode bVal)
    (by rw [encode_bool_len]; exact P.G.fits_of_lt8 (by omega))
    (P.G.fits_of_lt8 (by rw [packBits_length hw0, encode_bool_len]; have := wordsFor_le_self P.w 1; omega))
  obtain ⟨hpcR0, htR0, hqR0, hRegsR0, _, _⟩ := ramLoad_props hLoadR
  have hHaltsF : ramRunHaltsAt (primSpec + C) P.w P.R.finishP P.R.tFin P.qFin P.bankSize
      (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < P.bankSize)
      (fun out σ => (∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)) ∧
        ∀ a ∈ σ.touched, a < P.bankSize) P.R.tFin cR₀ := by
    refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport ctx.hNE_W hLoadR (fun _ _ hp => hp.2) fun o ho => ?_)
    obtain ⟨out, c', rfl, ht', hq', hT', hDecOut⟩ := ctx.hFinH _ _ snap bVal rel.hInvL o ho
    exact ⟨out, c', rfl, ht', hq', hDecOut, hT'⟩
  refine ⟨bVal, c_f, cR₀, ⟨rem, hDecB⟩, hLoadR, eH.trans eF, hHaltsF,
    ramLoad_fits_data hLoadR rel.hFitS, by rw [hpcF, hpcR0]; rfl, hInvF,
    (hFrF _ hm_nm).trans ((hFrH _ hm_nm).trans rel.hStg), hPhF,
    fun i => by have := i.isLt; have := P.hr₀; rw [hRegsR0]; exact (hFrF _ hm_nm).trans ((hFrH _ hm_nm).trans (rel.hRegsR i)),
    ramLoad_mem_bank hLoadR hMemBkF (fun a ha => hMemH ▸ rel.hMemR a ha), by rw [htR0, hqR0]; omega,
    (hFrF _ hm_nm).trans (hFrH _ hm_nm), (hFrF _ hm_nm).trans (hFrH _ hm_nm),
    (hFrF _ hm_nm).trans (hFrH _ hm_nm)⟩

/-- Cap register selected by an `MPrimGA` query (`regCap0` for `primSpec`, `regCap1` for `sessPrimSpec`). -/
private def hmMPrimCapReg {ℓ : ℕ} {Pt : Type} {r_B : ℕ} : (MPrimGA ℓ Pt).Domain → HMReg r_B
  | .inl _ => regCap0
  | .inr _ => regCap1

/-- Shared `hmAdvQHandler_mprim_exec` + `hmDispatch3Left_exec` invocation for MPrim queries. -/
private theorem hmAdvLoop_mprim_dispatch {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    (P : HMLoopParams) {Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop}
    {fuel : ℕ} {c_B : RAMCfg P.r_B} {c_L c_q : HMCfg P.r_B} {snap : RAMSnapshot P.R.r}
    {ptr len outR outLen : Fin P.r_B} {kSite : ℕ}
    {mpq : (MPrimGA ℓ Pt).Domain} {rem : List Bool}
    (rel : HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop (fuel + 1) c_B c_L snap)
    (qS : HMAdvQStep P c_B c_L c_q ptr len outR outLen kSite)
    (qSite : HMAdvQSite (ℓ := ℓ) (Pt := Pt) P c_B ptr len outR outLen kSite (.inl mpq) rem) :
    ∃ c_d : HMCfg P.r_B,
      HMMPrimDisp (ℓ := ℓ) (Pt := Pt) (C := C) P c_q c_d ∧
      let capRg : HMReg P.r_B := hmMPrimCapReg mpq
      if c_d.data.regs capRg = 0 then
        ∃ c_ab : HMCfg P.r_B,
          ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_d =
            ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_ab ∧
          c_ab.pc = 35 ∧ HMGlobalInv P.w P.bankSize P.Q_L c_ab ∧
          c_ab.data.mem = c_d.data.mem ∧ c_ab.queries = c_d.queries ∧ c_ab.time ≤ c_d.time + 8 ∧
          ∀ rg ∉ [regCur, regTmp3], c_ab.data.regs rg = c_d.data.regs rg
      else
        ∃ (cont : (MPrimGA ℓ Pt).Range mpq →
              OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg P.r_B)))
            (cNext : (MPrimGA ℓ Pt).Range mpq → HMCfg P.r_B),
          ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_d =
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr (.inl mpq)) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) ((MPrimGA ℓ Pt + C).Range (.inl mpq))) >>= cont) ∧
          ∀ a : (MPrimGA ℓ Pt).Range mpq,
            let b := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
            Fits P.w b.length →
            c_d.data.regs regTmp2 + wordsFor P.w b.length ≤ 8 * bankSz P.w →
            c_d.time + 10 + wordsFor P.w (c_d.data.regs regSrcB) + wordsFor P.w b.length ≤ P.maxTime →
            cont a = ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime (cNext a) ∧
            (cNext a).pc = 32 ∧ HMGlobalInv P.w P.bankSize P.Q_L (cNext a) ∧
            (cNext a).data.mem = writeWords c_d.data.mem (c_d.data.regs regTmp2) (packBits P.w b) ∧
            (cNext a).data.regs regOutLen = b.length ∧
            (cNext a).data.regs capRg = c_d.data.regs capRg - 1 ∧
            (cNext a).queries = c_d.queries + 1 ∧
            (cNext a).time ≤ c_d.time + 10 + wordsFor P.w (c_d.data.regs regSrcB) + wordsFor P.w b.length ∧
            ∀ rg ∉ [regCur, regTmp3, capRg, regOutLen], (cNext a).data.regs rg = c_d.data.regs rg := by
  have hParts := hndlMPrim1Prog_parts P.w P.bankSize P.inWords P.maxAns P.qPrimR P.cAdvK P.qChalR
    P.qFuel P.cnt0 P.cnt1 P.R P.hr₀ P.p_B
  have hT := rel.hTime; have htQ := qS.htQ; have hQB := qSite.hQB; have hPreTB := qSite.hPreTB
  dsimp only [HMLoopParams.budget, HMLoopParams.remR] at hT
  obtain ⟨c_d, eD, hpcD, hInvD, hT1D, hT2D, hSBD, hRCD, hMemD, _, htD, hFrD⟩ :=
    hmAdvQHandler_mprim_exec (C := C) (maxTime := P.maxTime) P.G c_q mpq rem qS.hpcQ qS.hInvQ
      (by rw [qS.hPtrQ]; have := qS.hPtrWFPos; have := qS.hPtrHi4; omega)
      (by rw [qS.hUnpQ, ← qS.hUnpB]; exact qSite.hDec) (by omega)
  have hDecC : BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain)
      (unpackWords P.w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regSrcB)) = some (.inl mpq, rem) :=
    decode_sum_inl_transfer (by rw [hMemD, hT1D, hSBD, qS.hUnpQ, ← qS.hUnpB]; exact qSite.hDec)
  have hD3 := hmDispatch3Left_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := P.maxTime) P.G hParts.2.1 c_d hpcD hInvD
    (by rw [hT1D, hSBD, qS.hPtrQ, qS.hLenQ]; have := qS.hPtrHi4; omega)
    (by rw [hT1D, qS.hPtrQ]; have := qS.hPtrWFPos; have := qS.hPtrHi4; omega) hDecC
    (by rw [hSBD, qS.hLenQ]; omega)
  refine ⟨c_d, { eD, hpcD, hInvD, hT1D, hT2D, hSBD, hRCD, hMemD, htD, hFrD }, ?_⟩
  rcases mpq with _ | _ <;> exact hD3

/-- Shared post-MPrim-query continuation for both `advLoop_halts` and `advLoop_obs`. -/
private theorem hmAdvLoop_mprim_resume {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type} [BitCodec Out]
    (P : HMLoopParams) {ansC : C.Domain → ℕ}
    {ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out}
    {Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop}
    (ctx : HMLoopCtx P ansC ws Inv_loop)
    {fuel : ℕ} {c_B : RAMCfg P.r_B} {c_L c_q c_d : HMCfg P.r_B} {snap : RAMSnapshot P.R.r}
    {ptr len outR outLen : Fin P.r_B} {kSite : ℕ}
    {mpq : (MPrimGA ℓ Pt).Domain} {rem : List Bool} (a : (MPrimGA ℓ Pt).Range mpq)
    {cont : (MPrimGA ℓ Pt).Range mpq →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg P.r_B))}
    {cNext : (MPrimGA ℓ Pt).Range mpq → HMCfg P.r_B}
    (rel : HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop (fuel + 1) c_B c_L snap)
    (qS : HMAdvQStep P c_B c_L c_q ptr len outR outLen kSite)
    (qSite : HMAdvQSite (ℓ := ℓ) (Pt := Pt) P c_B ptr len outR outLen kSite (.inl mpq) rem)
    (dS : HMMPrimDisp (ℓ := ℓ) (Pt := Pt) (C := C) P c_q c_d)
    (hShB : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec P.S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0)) (.inl mpq) a)
    (hFitP : Fits P.w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')).length)
    (hFitOut : Fits P.w (c_B.data.regs outR +
      (packBits P.w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q'))).length))
    (htNextB : (hmAdvNextCfg P.w c_B ptr len outR outLen
      (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q'))).time ≤ P.T_B)
    (hOut4 : ∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR +
      (packBits P.w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q'))).length),
      x < 4 * bankSz P.w)
    (hH' : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec P.S) P.w P.p_B P.T_B P.Q_B P.Sp_B
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0))
      (fun s => ∀ a ∈ s, a < 4 * bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel
      (hmAdvNextCfg P.w c_B ptr len outR outLen
        (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q'))))
    (hCont : let ansBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
      let capRg : HMReg P.r_B := hmMPrimCapReg mpq
      Fits P.w ansBits.length →
      c_d.data.regs regTmp2 + wordsFor P.w ansBits.length ≤ 8 * bankSz P.w →
      c_d.time + 10 + wordsFor P.w (c_d.data.regs regSrcB) + wordsFor P.w ansBits.length ≤ P.maxTime →
      cont a = ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime (cNext a) ∧
      (cNext a).pc = 32 ∧ HMGlobalInv P.w P.bankSize P.Q_L (cNext a) ∧
      (cNext a).data.mem = writeWords c_d.data.mem (c_d.data.regs regTmp2) (packBits P.w ansBits) ∧
      (cNext a).data.regs regOutLen = ansBits.length ∧
      (cNext a).data.regs capRg = c_d.data.regs capRg - 1 ∧
      (cNext a).queries = c_d.queries + 1 ∧
      (cNext a).time ≤ c_d.time + 10 + wordsFor P.w (c_d.data.regs regSrcB) + wordsFor P.w ansBits.length ∧
      ∀ rg ∉ [regCur, regTmp3, capRg, regOutLen], (cNext a).data.regs rg = c_d.data.regs rg) :
    let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')
    let c_B' := hmAdvNextCfg P.w c_B ptr len outR outLen bBits
    ∃ cNextB : HMCfg P.r_B,
      cont a = ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime cNextB ∧
      HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop fuel c_B' cNextB snap ∧
      cNextB.data.regs regKiFuel = c_L.data.regs regKiFuel ∧
      cNextB.data.regs regKiRem0 = c_L.data.regs regKiRem0 ∧
      cNextB.data.regs regKiRem1 = c_L.data.regs regKiRem1 ∧
      cNextB.data.regs regCap0 = (match mpq with | .inl _ => c_L.data.regs regCap0 - 1 | .inr _ => c_L.data.regs regCap0) ∧
      cNextB.data.regs regCap1 = (match mpq with | .inl _ => c_L.data.regs regCap1 | .inr _ => c_L.data.regs regCap1 - 1) ∧
      cNextB.data.regs regCap2 = c_L.data.regs regCap2 := by
  intro bBits c_B'
  have hw0 := P.G.hw0; have hBkLt := P.G.hBankLt; have hT := rel.hTime
  have htQ := qS.htQ; have htD := dS.htD; have hQB := qSite.hQB; have hDispB := ctx.hDispB
  dsimp only [HMLoopParams.budget, HMLoopParams.remR] at hT
  have hPairEq := decode_mprim_sum_pair_eq (ℓ := ℓ) (Pt := Pt) (C := C) (S := P.S) mpq a
  have hWFP : wordsFor P.w bBits.length = (packBits P.w bBits).length := (packBits_length hw0 bBits).symm
  have hOutHi4 : c_B.data.regs outR + (packBits P.w bBits).length ≤ 4 * bankSz P.w :=
    ico_hi_le_of_nonempty hw0 (by dsimp only [bBits]; simp [BitCodec.encode]) hOut4
  have htNextB' : c_B.time + 1 + wordsFor P.w (c_B.data.regs len) + (packBits P.w bBits).length ≤ P.T_B := htNextB
  obtain ⟨eCont, hpc32, hInv32, hMem32, hOL32, hCap32, _, ht32, hFr32⟩ :=
    hCont (by rw [hPairEq]; exact hFitP)
      (by rw [dS.hT2D, qS.hOutQ, hPairEq]; dsimp only [bBits] at hWFP hOutHi4; omega)
      (by rw [dS.hSBD, qS.hLenQ, hPairEq]; dsimp only [bBits] at hWFP htNextB'; omega)
  obtain ⟨cDisp, eRet, hpcDisp, hMemDisp, hqDisp, hTcDisp, htDisp, hSBDisp, hFrDisp⟩ :=
    hmDispatchRet_adv_exec (ℓ := ℓ) (Pt := Pt) (C := C) P (cNext a) hpc32 hInv32.hZ hInv32.hO
      ((hFr32 _ (by rcases mpq with _ | _ <;> (dsimp only [hmMPrimCapReg]; exact hm_nm))).trans dS.hRCD)
      (by rw [dS.hSBD, qS.hLenQ, hPairEq] at ht32; dsimp only [bBits] at hWFP htNextB'; omega)
  obtain ⟨cNextB, eDispB, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOLNext, hFrNext⟩ :=
    hmAdvDisp_P (ℓ := ℓ) (Pt := Pt) (C := C) P qSite.hk qSite.hSiteEq ctx.hFitsBQ cDisp hpcDisp
      ((hFrDisp _ hm_ne).trans ((hFr32 _ (by rcases mpq with _ | _ <;> (dsimp only [hmMPrimCapReg]; exact hm_nm))).trans
        ((dS.hFrD _ hm_nm).trans qS.hRetQ)))
      (by rw [dS.hSBD, qS.hLenQ, hPairEq] at ht32; dsimp only [bBits] at hWFP htNextB'; omega)
  have hFrAll : ∀ rg : HMReg P.r_B,
      rg ∉ [regTmp1, regTmp2, regTmp3, regSrcB, regRCaller, regCur, regOutLen,
        regAPtr, regALen, regAOut, regRetIdx, regCap0, regCap1] →
      rg ≠ embA1 outLen → cNextB.data.regs rg = c_L.data.regs rg := fun rg hNm hNeOut =>
    (hFrNext rg (by hm_sub_nm hNm) hNeOut).trans ((hFrDisp rg (by hm_sub_nm hNm)).trans
      ((hFr32 rg (by rcases mpq with _ | _ <;> (dsimp only [hmMPrimCapReg]; hm_sub_nm hNm))).trans
        ((dS.hFrD rg (by hm_sub_nm hNm)).trans (qS.hFrQ rg (by hm_sub_nm hNm)))))
  have hFuelEq : cNextB.data.regs regKiFuel = c_L.data.regs regKiFuel := hFrAll _ hm_nm hm_ne
  have hRem0Eq : cNextB.data.regs regKiRem0 = c_L.data.regs regKiRem0 := hFrAll _ hm_nm hm_ne
  have hRem1Eq : cNextB.data.regs regKiRem1 = c_L.data.regs regKiRem1 := hFrAll _ hm_nm hm_ne
  refine ⟨cNextB, eCont.trans (eRet.trans eDispB),
    { hH := hH'
      hC := rel.hC.2 (.next c_B') (ramStepWithin_query_mem_supportAnsAt qSite.hpB qSite.hPreTB qSite.hFitQ qSite.hDec a hShB hFitP hFitOut htNextB')
      hFitB := hmAdvLoop_nextFitB rel.hFitB hFitP, hFitS := rel.hFitS
      hInvL := by rw [hFuelEq, hRem0Eq, hRem1Eq]; exact rel.hInvL
      hpcL := hpcNext
      hInv := hmInv_pres_disp_adv hInv32 hMemDisp hqDisp hTcDisp hFrDisp hMemNext hqNext hTcNext hFrNext
      hStg := (hFrAll _ hm_nm hm_ne).trans rel.hStg
      hPh := (hFrAll _ hm_nm hm_ne).trans rel.hPh
      hRegsB := fun j => by
        by_cases hj : j = outLen
        · subst hj; rw [hOLNext, hSBDisp, hOL32, hPairEq]; dsimp only [c_B', hmAdvNextCfg, bBits]; rw [Function.update_self]
        · have hNe : embA1 (r_R := rChain) j ≠ embA1 outLen := embA1_injective.ne hj
          have := j.isLt; rw [hFrAll _ hm_nm hNe, rel.hRegsB j]; dsimp only [c_B', hmAdvNextCfg]; rw [Function.update_of_ne hj]
      hMemB := fun a' ha4 => by
        rw [hMemNext, hMemDisp, hMem32, dS.hT2D, qS.hOutQ, hPairEq, dS.hMemD, qS.hMemQ]
        by_cases hIn : c_B.data.regs outR ≤ a' ∧ a' < c_B.data.regs outR + (packBits P.w bBits).length
        · dsimp only [c_B', hmAdvNextCfg, bBits] at hIn ⊢
          rw [writeWords_at_in _ _ _ _ hIn.1 hIn.2, writeWords_at_in _ _ _ _ hIn.1 hIn.2]
        · dsimp only [c_B', hmAdvNextCfg, bBits] at hIn ⊢
          rw [writeWords_out _ _ _ a' (by omega), writeWords_out _ _ _ a' (by omega)]; exact rel.hMemB a' ha4
      hRegsR := fun i => by
        have := i.isLt; have := P.hr₀; exact (hFrAll _ hm_nm (hm_fR_embHM_ne_embA1 i outLen)).trans (rel.hRegsR i)
      hMemR := fun a' ha => by
        dsimp only [bBits] at hOutHi4
        rw [hMemNext, hMemDisp, hMem32, dS.hT2D, qS.hOutQ, hPairEq,
          writeWords_out _ _ _ (hmBankBase P.w + a') (Or.inr (by unfold hmBankBase; omega)),
          dS.hMemD, qS.hMemQ]; exact rel.hMemR a' ha
      hTime := by
        dsimp only [HMLoopParams.budget, HMLoopParams.remR]
        rw [hFuelEq, hRem0Eq, hRem1Eq]; rw [dS.hSBD, qS.hLenQ, hPairEq] at ht32
        dsimp only [c_B', hmAdvNextCfg, bBits] at hWFP htNextB' ⊢; omega },
    hFuelEq, hRem0Eq, hRem1Eq,
    by rw [hFrNext _ hm_ne hm_ne, hFrDisp _ hm_ne]
       rcases mpq with _ | _ <;> dsimp only [hmMPrimCapReg] at hCap32 hFr32 ⊢
       · rw [hCap32, dS.hFrD _ hm_nm, qS.hFrQ _ hm_nm]
       · rw [hFr32 _ hm_nm, dS.hFrD _ hm_nm, qS.hFrQ _ hm_nm],
    by rw [hFrNext _ hm_ne hm_ne, hFrDisp _ hm_ne]
       rcases mpq with _ | _ <;> dsimp only [hmMPrimCapReg] at hCap32 hFr32 ⊢
       · rw [hFr32 _ hm_nm, dS.hFrD _ hm_nm, qS.hFrQ _ hm_nm]
       · rw [hCap32, dS.hFrD _ hm_nm, qS.hFrQ _ hm_nm],
    hFrAll _ hm_nm hm_ne⟩

/-- Shared non-zero-fuel `keyInd` query setup producing `HMKiPrep`. -/
private theorem hmAdvLoop_ki_prep {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type} [BitCodec Out]
    (P : HMLoopParams) {ansC : C.Domain → ℕ}
    {ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out}
    {Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop}
    (ctx : HMLoopCtx P ansC ws Inv_loop)
    {fuel : ℕ} {c_B : RAMCfg P.r_B} {c_L c_q : HMCfg P.r_B} {snap : RAMSnapshot P.R.r}
    {ptr len outR outLen : Fin P.r_B} {kSite : ℕ} {kq : KeyIndQuery P.S}
    (rel : HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop (fuel + 1) c_B c_L snap)
    (qS : HMAdvQStep P c_B c_L c_q ptr len outR outLen kSite)
    (hLenEq : c_B.data.regs len = (BitCodec.encode kq).length + 1)
    (hkLen : (BitCodec.encode kq).length ≤ P.n_ki)
    (hUnpEq : unpackWords P.w c_L.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      true :: BitCodec.encode kq)
    (hFuelLPos : 0 < c_L.data.regs regKiFuel)
    (hCurLPos : 0 < (![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) (keyIndQueryKind kq)) :
    ∃ (c_h : HMCfg P.r_B) (cR₀ : RAMCfg P.R.r),
      HMKiPrep (ℓ := ℓ) (Pt := Pt) P ansC ws Inv_loop c_B c_L c_q c_h snap cR₀ kq := by
  let k := keyIndQueryKind kq
  let tFuel := stepFuel P.w P.R.tStep P.R.tStepK ws.game kq
  have hw0 := P.G.hw0; have hBkLt := P.G.hBankLt; have hT := rel.hTime; have htQ := qS.htQ
  dsimp only [HMLoopParams.budget, HMLoopParams.remR] at hT
  have hInBank : wordsFor P.w (BitCodec.encode kq).length + 1 ≤ P.bankSize := by
    have := wordsFor_mono P.w hkLen; have := ctx.hWordsKi; omega
  have hKi := hmAdvQHandler_ki_exec (ℓ := ℓ) (Pt := Pt) (C := C)
    (qPrimR := P.qPrimR) (cAdvK := P.cAdvK) (qChalR := P.qChalR)
    (qFuel := P.qFuel) (cnt0 := P.cnt0) (cnt1 := P.cnt1) (maxTime := P.maxTime)
    P.G c_q kq qS.hpcQ qS.hInvQ ((qS.hFrQ _ hm_nm).trans rel.hStg)
    (by rw [qS.hPtrQ, qS.hLenQ]; exact qS.hPtrHi4)
    (by rw [qS.hLenQ]; exact hLenEq) hkLen hInBank (by rw [qS.hUnpQ]; exact hUnpEq) (by omega)
  have hK01 : k = 0 ∨ k = 1 := by
    cases hK : k with | mk v hv => interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hNotZero : ¬ (c_q.data.regs regKiFuel = 0 ∨
      (if keyIndQueryKind kq = 0 then c_q.data.regs regKiRem0 else c_q.data.regs regKiRem1) = 0) := by
    rw [qS.hFrQ _ hm_nm, qS.hFrQ _ hm_nm, qS.hFrQ _ hm_nm]
    push Not; refine ⟨by omega, ?_⟩
    rcases hK01 with hk0 | hk1 <;> (rw [show keyIndQueryKind kq = _ from ‹_›] at hCurLPos ⊢; simp at hCurLPos ⊢; omega)
  dsimp only at hKi; simp only [hNotZero, ↓reduceIte] at hKi
  obtain ⟨c_h, eH, hpcH, hInvH, hStgH, hBOutH, hBRetH, hBQLH, hFuelH, hRem0H, hRem1H,
    hUnpStgH, hMem4H, hMemBkH, _, htH, hFrH⟩ := hKi
  obtain ⟨cR₀, hLoadR⟩ := ramLoad_exists snap (BitCodec.encode kq)
    (P.G.fits_of_lt8 (by have := P.G.hnLeIO; have := P.G.hIOLt; omega))
    (P.G.fits_of_lt8 (by rw [packBits_length hw0]; omega))
  obtain ⟨hpcR0, htR0, hqR0, hRegsR0, _, _⟩ := ramLoad_props hLoadR
  have hHaltsR : ramRunHaltsAt (primSpec + C) P.w P.R.handleP tFuel (P.qKind k) P.bankSize
      (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < P.bankSize)
      (fun out σ =>
        BitCodec.encode kq ++ out = BitCodec.encode (⟨kq, ws.game.decR kq out⟩ :
          Σ q', (keyIndSpec P.S).Range q') ∧
        Inv_loop (c_L.data.regs regKiFuel - 1)
          (Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] k
            ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k - 1)) σ ∧
        ∀ a ∈ σ.touched, a < P.bankSize) tFuel cR₀ := by
    refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport ctx.hNE_W hLoadR (fun _ _ hp => hp.2.2) fun o ho => ?_)
    have hInvS : Inv_loop ((c_L.data.regs regKiFuel - 1) + 1) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap := by
      rw [Nat.sub_add_cancel hFuelLPos]; exact rel.hInvL
    obtain ⟨out, c', rfl, ht', hq', hT', hCan', hNext'⟩ :=
      ctx.hStepH (c_L.data.regs regKiFuel - 1) _ snap kq hInvS hCurLPos hkLen o ho
    exact ⟨out, c', rfl, ht', hq', hCan', hNext', hT'⟩
  have htFuelLe : tFuel ≤ P.stepMax k := ctx.hStepFuel kq hkLen
  have hRemDrop : 12 * tFuel + 96 * P.qKind k +
      P.remR (c_h.data.regs regKiFuel) (c_h.data.regs regKiRem0) (c_h.data.regs regKiRem1) ≤
      P.remR (c_L.data.regs regKiFuel) (c_L.data.regs regKiRem0) (c_L.data.regs regKiRem1) := by
    rw [hFuelH, hRem0H, hRem1H, qS.hFrQ _ hm_nm, qS.hFrQ _ hm_nm, qS.hFrQ _ hm_nm]
    dsimp only [HMLoopParams.remR]
    cases hU : P.useUnif
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [k] at htFuelLe ⊢
      rcases hK01 with hk0 | hk1 <;>
        (rw [show keyIndQueryKind kq = _ from ‹_›] at hCurLPos htFuelLe ⊢
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte] at hCurLPos ⊢
         have := pred_mul_add_self (b := P.stepMax (if keyIndQueryKind kq = 0 then 0 else 1)) hCurLPos
         have := pred_mul_add_self (b := P.qKind (if keyIndQueryKind kq = 0 then 0 else 1)) hCurLPos
         simp only [show keyIndQueryKind kq = _ from ‹_›, Fin.reduceEq, ↓reduceIte] at *; omega)
    · simp only [↓reduceIte]
      have htR : tFuel ≤ P.R.tStep := by rw [← ctx.hUnifStep hU k]; exact htFuelLe
      have hqR : P.qKind k ≤ max (P.qKind 0) (P.qKind 1) := by
        rcases hK01 with hk0 | hk1 <;> [rw [hk0]; rw [hk1]] <;> first | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _
      have := pred_mul_add_self (b := P.R.tStep) hFuelLPos
      have := pred_mul_add_self (b := max (P.qKind 0) (P.qKind 1)) hFuelLPos; omega
  have hFuelSub := pred_mul_add_self (b := 64 * P.n_ki + 21 * P.maxAns + 200) hFuelLPos
  exact ⟨c_h, cR₀,
    { hLoadR, eH, hHaltsR, hFitR0 := ramLoad_fits_data hLoadR rel.hFitS
      hpcH := by rw [hpcH, hpcR0]; rfl, hInvH, hStgH
      hPhH := (hFrH _ hm_nm).trans ((qS.hFrQ _ hm_nm).trans rel.hPh)
      hRegsH := fun i => by have := i.isLt; have := P.hr₀; rw [hRegsR0]; exact (hFrH _ hm_nm).trans ((qS.hFrQ _ hm_nm).trans (rel.hRegsR i))
      hMemR0 := ramLoad_mem_bank hLoadR hMemBkH (fun a ha => qS.hMemQ ▸ rel.hMemR a ha)
      hBOutH, hBRetH, hBQLH, hFuelH, hRem0H, hRem1H, hUnpStgH, hMem4H, hFrH
      htH := by dsimp only [HMLoopParams.remR, tFuel, k] at hRemDrop ⊢; rw [htR0, hqR0]; omega }⟩

/-- Shared post-`handleP` continuation for both `advLoop_halts` and `advLoop_obs`. -/
private theorem hmAdvLoop_ki_finish {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type} [BitCodec Out]
    (P : HMLoopParams) {ansC : C.Domain → ℕ}
    {ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out}
    {Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop}
    (ctx : HMLoopCtx P ansC ws Inv_loop)
    {fuel : ℕ} {c_B : RAMCfg P.r_B} {c_L c_q c_h c_ex : HMCfg P.r_B} {snap : RAMSnapshot P.R.r}
    {cR₀ cR' : RAMCfg P.R.r} {ptr len outR outLen : Fin P.r_B} {kSite : ℕ}
    {kq : KeyIndQuery P.S} {rem out_R : List Bool}
    (rel : HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop (fuel + 1) c_B c_L snap)
    (qS : HMAdvQStep P c_B c_L c_q ptr len outR outLen kSite)
    (qSite : HMAdvQSite (ℓ := ℓ) (Pt := Pt) P c_B ptr len outR outLen kSite (.inr kq) rem)
    (hkLen : (BitCodec.encode kq).length ≤ P.n_ki)
    (hAns : ∀ (a : KeyIndResponse),
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec P.S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0)) (.inr kq) a →
      let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')
      let c_B' := hmAdvNextCfg P.w c_B ptr len outR outLen bBits
      Fits P.w bBits.length ∧ Fits P.w (c_B.data.regs outR + (packBits P.w bBits).length) ∧
        c_B'.time ≤ P.T_B ∧
        (∀ x ∈ Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + (packBits P.w bBits).length),
          x < 4 * bankSz P.w) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec P.S) P.w P.p_B P.T_B P.Q_B P.Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0))
          (fun s => ∀ a ∈ s, a < 4 * bankSz P.w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_B')
    (kp : HMKiPrep (ℓ := ℓ) (Pt := Pt) P ansC ws Inv_loop c_B c_L c_q c_h snap cR₀ kq)
    (ex : HMRPhaseExit P c_h c_ex cR' out_R)
    (hCanR : BitCodec.encode kq ++ out_R = BitCodec.encode (⟨kq, ws.game.decR kq out_R⟩ : Σ q', (keyIndSpec P.S).Range q'))
    (hInvNextL : Inv_loop (c_L.data.regs regKiFuel - 1)
      (Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] (keyIndQueryKind kq)
        ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) (keyIndQueryKind kq) - 1))
      ⟨cR'.data, cR'.touched⟩)
    (htEx : c_ex.time ≤ c_h.time + (12 * (stepFuel P.w P.R.tStep P.R.tStepK ws.game kq - cR₀.time) +
      96 * (P.qKind (keyIndQueryKind kq) - cR₀.queries) + 16)) :
    ∃ (cNextB : HMCfg P.r_B) (ans_eff : KeyIndResponse),
      let bBits := BitCodec.encode (⟨.inr kq, ans_eff⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')
      let c_B' := hmAdvNextCfg P.w c_B ptr len outR outLen bBits
      ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_ex =
        ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime cNextB ∧
      (out_R.length ≤ hndlKeyIndAnsBudget P.S P.b 0 kq → ans_eff = ws.game.decR kq out_R) ∧
      HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop fuel c_B' cNextB ⟨cR'.data, cR'.touched⟩ ∧
      cNextB.data.regs regKiFuel = c_L.data.regs regKiFuel - 1 ∧
      cNextB.data.regs regKiRem0 =
        (if keyIndQueryKind kq = 0 then c_L.data.regs regKiRem0 - 1 else c_L.data.regs regKiRem0) ∧
      cNextB.data.regs regKiRem1 =
        (if keyIndQueryKind kq = 1 then c_L.data.regs regKiRem1 - 1 else c_L.data.regs regKiRem1) ∧
      ![cNextB.data.regs regKiRem0, cNextB.data.regs regKiRem1] =
        Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] (keyIndQueryKind kq)
          ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) (keyIndQueryKind kq) - 1) ∧
      cNextB.data.regs regCap0 = c_ex.data.regs regCap0 ∧
      cNextB.data.regs regCap1 = c_ex.data.regs regCap1 ∧
      cNextB.data.regs regCap2 = c_ex.data.regs regCap2 := by
  have hw0 := P.G.hw0; have hBkLt := P.G.hBankLt; have := P.hr₀
  have hDispB := ctx.hDispB; have hWordsKi := ctx.hWordsKi
  have hQB := qSite.hQB; have hPreTB := qSite.hPreTB
  have hTimeEx := le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right htEx _) _) _) _) _) _) kp.htH
  dsimp only [HMLoopParams.maxAns] at hTimeEx
  let k : Fin 2 := keyIndQueryKind kq
  have hBOutEx : c_ex.data.regs regBSaveOut = c_B.data.regs outR :=
    (ex.hFrEx _ hm_nm hm_ne_emb).trans (kp.hBOutH.trans qS.hOutQ)
  have hBRetEx : c_ex.data.regs regBSaveRet = kSite :=
    (ex.hFrEx _ hm_nm hm_ne_emb).trans (kp.hBRetH.trans qS.hRetQ)
  have hBQLEx : c_ex.data.regs regBSaveQL = (BitCodec.encode kq).length :=
    (ex.hFrEx _ hm_nm hm_ne_emb).trans kp.hBQLH
  have hUnpStgEx : unpackWords P.w c_ex.data.mem (hmStageBase P.w) (BitCodec.encode kq).length =
      BitCodec.encode kq := by
    suffices unpackWords P.w c_ex.data.mem (hmStageBase P.w) (BitCodec.encode kq).length =
        unpackWords P.w c_h.data.mem (hmStageBase P.w) (BitCodec.encode kq).length by rw [this, kp.hUnpStgH]
    refine List.ext_getElem (by rw [unpackWords_length hw0, unpackWords_length hw0]) fun i hi _ => ?_
    rw [unpackWords_length hw0] at hi
    rw [unpackWords_getElem hw0 _ _ _ i hi, unpackWords_getElem hw0 _ _ _ i hi]
    rw [ex.hMem4Ex _ (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left
      (lt_trans (div_lt_wordsFor hw0 hi) (by have := wordsFor_mono P.w hkLen; omega)) _⟩)]
  have hOutB4 : ∀ ans_eff : KeyIndResponse,
      ShortAnsAt (keyIndSpec P.S) (hndlKeyIndAnsBudget P.S P.b 0) kq ans_eff →
      c_ex.data.regs regBSaveOut + wordsFor P.w
        (BitCodec.encode (⟨.inr kq, ans_eff⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')).length ≤
        4 * bankSz P.w := fun ans_eff hShK => by
    obtain ⟨_, _, _, hOut4, _⟩ := hAns ans_eff
      ((shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec P.S)
        (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0) kq ans_eff).2 hShK)
    rw [hBOutEx, ← packBits_length hw0]
    exact ico_hi_le_of_nonempty hw0 (by simp [BitCodec.encode]) hOut4
  obtain ⟨c_disp, ans_eff, eHdlEx, hpcDisp, hInvDisp, _, hRetDisp, hSBDisp, hShAns,
    hHonEq, hMem4Disp, hMemBkDisp, _, htDisp, hFrDisp⟩ :=
    hmHdlExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := P.maxTime) P.G c_ex kq out_R ws.game.decR
      ex.hpcEx ex.hInvEx ex.hStgEx hBQLEx hkLen ex.hPLo ex.hPHi hUnpStgEx ex.hUnpEx hCanR hOutB4 (by omega)
  obtain ⟨cNextB, eDispB, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOLNext, hFrNext⟩ :=
    hmAdvDisp_P (ℓ := ℓ) (Pt := Pt) (C := C) P qSite.hk qSite.hSiteEq ctx.hFitsBQ c_disp hpcDisp
      (hRetDisp.trans hBRetEx) (by omega)
  have hShB := (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec P.S)
    (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0) kq ans_eff).2 hShAns
  obtain ⟨hFitP, hFitOut, htNextB, _, hH'⟩ := hAns ans_eff hShB
  let bBits := BitCodec.encode (⟨.inr kq, ans_eff⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')
  let c_B' := hmAdvNextCfg P.w c_B ptr len outR outLen bBits
  have hFuelEqH : cNextB.data.regs regKiFuel = c_h.data.regs regKiFuel :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (ex.hFrEx _ hm_nm hm_ne_emb))
  have hRem0EqH : cNextB.data.regs regKiRem0 = c_h.data.regs regKiRem0 :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (ex.hFrEx _ hm_nm hm_ne_emb))
  have hRem1EqH : cNextB.data.regs regKiRem1 = c_h.data.regs regKiRem1 :=
    (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans (ex.hFrEx _ hm_nm hm_ne_emb))
  have hFuelEq : cNextB.data.regs regKiFuel = c_L.data.regs regKiFuel - 1 :=
    hFuelEqH.trans (kp.hFuelH.trans (congrArg (· - 1) (qS.hFrQ _ hm_nm)))
  have hRem0Eq : cNextB.data.regs regKiRem0 =
      (if k = 0 then c_L.data.regs regKiRem0 - 1 else c_L.data.regs regKiRem0) := by
    rw [hRem0EqH, kp.hRem0H, qS.hFrQ _ hm_nm]
  have hRem1Eq : cNextB.data.regs regKiRem1 =
      (if k = 1 then c_L.data.regs regKiRem1 - 1 else c_L.data.regs regKiRem1) := by
    rw [hRem1EqH, kp.hRem1H, qS.hFrQ _ hm_nm]
  have hRemVecEq : ![cNextB.data.regs regKiRem0, cNextB.data.regs regKiRem1] =
      Function.update ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] k
        ((![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k - 1) := by
    funext j
    rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1 <;>
      [rw [hk0] at hRem0Eq hRem1Eq ⊢; rw [hk1] at hRem0Eq hRem1Eq ⊢] <;>
      fin_cases j <;> simp [hRem0Eq, hRem1Eq]
  refine ⟨cNextB, ans_eff, eHdlEx.trans eDispB, hHonEq,
    { hH := hH'
      hC := rel.hC.2 (.next c_B') (ramStepWithin_query_mem_supportAnsAt qSite.hpB qSite.hPreTB qSite.hFitQ qSite.hDec ans_eff hShB hFitP hFitOut htNextB)
      hFitB := hmAdvLoop_nextFitB rel.hFitB hFitP, hFitS := ex.hFitR'
      hInvL := by rw [hFuelEq, hRemVecEq]; exact hInvNextL
      hpcL := hpcNext
      hInv := hmInv_pres_next hInvDisp hMemNext hqNext hTcNext hFrNext
      hStg := (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans ex.hStgEx)
      hPh := (hFrNext _ hm_ne hm_ne).trans ((hFrDisp _ hm_nm).trans ex.hPhEx)
      hRegsB := fun j => by
        by_cases hj : j = outLen
        · subst hj; rw [hOLNext, hSBDisp]; dsimp only [c_B', hmAdvNextCfg, bBits]; rw [Function.update_self]
        · have hNe : embA1 (r_R := rChain) j ≠ embA1 outLen := embA1_injective.ne hj
          have := j.isLt
          rw [hFrNext _ hm_ne hNe, hFrDisp _ hm_nm, ex.hFrEx _ hm_nm (hm_embA1_ne_fR_embHM j), kp.hFrH _ hm_nm,
            qS.hFrQ _ hm_nm, rel.hRegsB j]
          dsimp only [c_B', hmAdvNextCfg]; rw [Function.update_of_ne hj]
      hMemB := fun a ha4 => by
        rw [hMemNext, hMem4Disp a ha4, hBOutEx]
        by_cases hIn : c_B.data.regs outR ≤ a ∧ a < c_B.data.regs outR + (packBits P.w bBits).length
        · dsimp only [c_B', hmAdvNextCfg, bBits] at hIn ⊢
          rw [writeWords_at_in _ _ _ _ hIn.1 hIn.2, writeWords_at_in _ _ _ _ hIn.1 hIn.2]
        · dsimp only [c_B', hmAdvNextCfg, bBits] at hIn ⊢
          rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega),
            ex.hMem4Ex a (Or.inl ha4), kp.hMem4H a ha4, qS.hMemQ, rel.hMemB a ha4]
      hRegsR := fun i => by
        have := i.isLt; exact (hFrNext _ hm_ne (hm_fR_embHM_ne_embA1 i outLen)).trans ((hFrDisp _ hm_nm).trans (ex.hRegsEx i))
      hMemR := fun a ha => by
        rw [hMemNext, hMemBkDisp (hmBankBase P.w + a) (by omega) (by omega), ex.hMemBkEx a ha]
      hTime := by
        dsimp only [HMLoopParams.budget, HMLoopParams.remR, HMLoopParams.maxAns, c_B', hmAdvNextCfg] at htNextB hTimeEx ⊢
        rw [hFuelEqH, hRem0EqH, hRem1EqH, kp.hFuelH, qS.hFrQ _ hm_nm]
        rw [kp.hFuelH, qS.hFrQ _ hm_nm] at hTimeEx; omega },
    hFuelEq, hRem0Eq, hRem1Eq, hRemVecEq,
    (hFrNext _ hm_ne hm_ne).trans (hFrDisp _ hm_nm),
    (hFrNext _ hm_ne hm_ne).trans (hFrDisp _ hm_nm),
    (hFrNext _ hm_ne hm_ne).trans (hFrDisp _ hm_nm)⟩

/-- Worst-case halting of the linked adversary loop. -/
private theorem advLoop_halts {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type} [BitCodec Out]
    (P : HMLoopParams) {ansC : C.Domain → ℕ}
    {ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out}
    {Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop}
    (ctx : HMLoopCtx P ansC ws Inv_loop)
    (P_final : Option (List Bool × HMCfg P.r_B) → Prop)
    (hAbort : ∀ c_end : HMCfg P.r_B, c_end.queries ≤ P.Q_L →
      (∀ a ∈ c_end.touched, a < 8 * bankSz P.w) → P_final (some ([false], c_end)))
    (hDone : ∀ (out : List Bool) (c_end : HMCfg P.r_B),
      c_end.queries ≤ P.Q_L → (∀ a ∈ c_end.touched, a < 8 * bankSz P.w) →
      (∃ y tail, BitCodec.decode (α := Out) out = some (y, tail)) → P_final (some (out, c_end))) :
    ∀ (fuel : ℕ) (c_B : RAMCfg P.r_B) (c_L : HMCfg P.r_B) (snap : RAMSnapshot P.R.r),
      HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop fuel c_B c_L snap →
      ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
        (ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_L), P_final res := by
  have hParts := hndlMPrim1Prog_parts P.w P.bankSize P.inWords P.maxAns P.qPrimR P.cAdvK P.qChalR
    P.qFuel P.cnt0 P.cnt1 P.R P.hr₀ P.p_B
  have hAdvU := hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAbP := hParts.2.2.2.1; have hw0 := P.G.hw0
  intro fuel; induction fuel with
  | zero => intro _ _ _ rel; exact False.elim rel.hH
  | succ fuel ih =>
    intro c_B c_L snap rel
    have hT := rel.hTime; dsimp only [HMLoopParams.budget, HMLoopParams.remR] at hT
    have hCls := adv_step_classify_at (MPrimGA ℓ Pt + keyIndSpec P.S) (MPrimGA ℓ Pt + C)
      (embA1 (r_R := rChain) (r_A := P.r_B)) embA1_injective
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (hmAdv_nodup_ctrl P.r_B)
      (hmAdv_disj_ctrl P.r_B) (maxTime_L := P.maxTime) hAdvU rel.hH rel.hpcL rel.hRegsB rel.hMemB
    cases hCls with
    | detStep c_B' hStep hH' htB' hqB' hExec =>
      obtain ⟨c_L', eL, hpc', hRegsB', hFr', hMem4', hMemHi', htL', hqL', hTc'⟩ := hExec (by omega)
      rw [eL]
      exact ih c_B' c_L' snap
        (hmAdvLoop_det_rel P Inv_loop rel hStep hH' htB' hqB' hpc' hRegsB' hFr' hMem4' hMemHi' htL' hqL' hTc')
    | randStep d s c_B_next hpR htLe hStep hH' hNextProps hExec =>
      obtain ⟨c_L_next, eL, hNextL⟩ := hExec (by omega)
      rw [eL]; intro res hRes
      simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
      obtain ⟨v, _, hResV⟩ := hRes
      obtain ⟨hpc', hRegsB', hFr', hMem', htL', hqL', hTc'⟩ := hNextL v
      exact ih (c_B_next v) (c_L_next v) snap
        (hmAdvLoop_rand_rel P Inv_loop rel hpR htLe hStep hH' hNextProps v hpc' hRegsB' hFr' hMem' htL' hqL' hTc')
        res hResV
    | querySite ptr len outR outLen kSite gq rem hpB hSite hQB hPreTB hFitQ hPtr4 _ hDec hAns hExec =>
      obtain ⟨hk, hSiteEq⟩ := hSite
      obtain ⟨c_q, eQ, hpcQ, hMemQ, hqQ, hTcQ, htQ, hPtrQ, hLenQ, hOutQ, hRetQ, hFrQ⟩ :=
        hExec (lt_trans hk ctx.hFitsBQ) (by omega)
      have qS := hmAdvLoop_q_prep (outLen := outLen) P rel.hInv rel.hMemB hPtr4 hDec hpcQ hMemQ hqQ hTcQ (by omega)
        hPtrQ hLenQ hOutQ hRetQ hFrQ
      have qSite : HMAdvQSite (ℓ := ℓ) (Pt := Pt) P c_B ptr len outR outLen kSite gq rem :=
        { hpB, hk, hSiteEq, hQB, hPreTB := by omega, hFitQ, hDec }
      rw [eQ]
      rcases gq with mpq | kq
      · obtain ⟨c_d, dS, hD3⟩ := hmAdvLoop_mprim_dispatch (C := C) P rel qS qSite
        rw [dS.eD]; dsimp only at hD3
        split_ifs at hD3 with hCapZ
        · obtain ⟨c_ab, eAb, hpcAb, hInvAb, _, _, htAb, _⟩ := hD3
          have htD := dS.htD
          obtain ⟨c_end, eEnd, _, hqEnd, hTcEnd, _⟩ :=
            hmAbort_exec (spec := MPrimGA ℓ Pt + C) (maxTime := P.maxTime) P.G hAbP c_ab hpcAb hInvAb (by omega)
          rw [eAb, eEnd]; intro res hRes; rw [supportAnsAt_pure] at hRes; subst hRes
          exact hAbort c_end (hqEnd ▸ by have := hInvAb.hQSum; omega) hTcEnd
        · obtain ⟨cont, cNext, eDisp, hCont⟩ := hD3
          rw [eDisp]; intro res hRes
          simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
          obtain ⟨a', ha', hResA⟩ := hRes
          simp only [restrictAnsAt, support_map, Set.mem_image] at ha'
          obtain ⟨⟨a, hShOut⟩, -, rfl⟩ := ha'
          have hShB := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec P.S)
            (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0) mpq a).2
            ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) C (mprimAnsBudget ℓ) ansC mpq a).1 hShOut)
          obtain ⟨hFitP, hFitOut, htNextB, hOut4, hH'⟩ := hAns a hShB
          obtain ⟨cNextB, eStep, rel', _, _, _, _, _, _⟩ :=
            hmAdvLoop_mprim_resume (cont := cont) (cNext := cNext) P ctx a rel qS qSite dS
              hShB hFitP hFitOut htNextB hOut4 hH' (hCont a)
          rw [eStep] at hResA; exact ih _ cNextB snap rel' res hResA
      · have hOKCur := rel.hC.1; rw [hpB] at hOKCur
        obtain ⟨hLenEq, hkLen, hUnpEq⟩ := qBufOK_keyInd_extract hw0 hDec (hOKCur (by omega))
        rw [qS.hUnpB] at hUnpEq
        by_cases hZero : c_q.data.regs regKiFuel = 0 ∨
            (if keyIndQueryKind kq = 0 then c_q.data.regs regKiRem0 else c_q.data.regs regKiRem1) = 0
        · have hInBank : wordsFor P.w (BitCodec.encode kq).length + 1 ≤ P.bankSize := by
            have := wordsFor_mono P.w hkLen; have := ctx.hWordsKi; omega
          have hKi := hmAdvQHandler_ki_exec (ℓ := ℓ) (Pt := Pt) (C := C)
            (qPrimR := P.qPrimR) (cAdvK := P.cAdvK) (qChalR := P.qChalR)
            (qFuel := P.qFuel) (cnt0 := P.cnt0) (cnt1 := P.cnt1) (maxTime := P.maxTime)
            P.G c_q kq qS.hpcQ qS.hInvQ ((qS.hFrQ _ hm_nm).trans rel.hStg)
            (by rw [qS.hPtrQ, qS.hLenQ]; exact qS.hPtrHi4)
            (by rw [qS.hLenQ]; exact hLenEq) hkLen hInBank (by rw [qS.hUnpQ]; exact hUnpEq) (by omega)
          dsimp only at hKi; simp only [hZero, ↓reduceIte] at hKi
          obtain ⟨c_ab, eAb, hpcAb, hInvAb, htAb⟩ := hKi
          obtain ⟨c_end, eEnd, _, hqEnd, hTcEnd, _⟩ :=
            hmAbort_exec (spec := MPrimGA ℓ Pt + C) (maxTime := P.maxTime) P.G hAbP c_ab hpcAb hInvAb (by omega)
          rw [eAb, eEnd]; intro res hRes; rw [supportAnsAt_pure] at hRes; subst hRes
          exact hAbort c_end (hqEnd ▸ by have := hInvAb.hQSum; omega) hTcEnd
        · push Not at hZero
          have hFuelLPos : 0 < c_L.data.regs regKiFuel := by rw [qS.hFrQ _ hm_nm] at hZero; omega
          have hCurLPos : 0 < (![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) (keyIndQueryKind kq) := by
            have hc := hZero.2; rw [qS.hFrQ regKiRem0 hm_nm, qS.hFrQ regKiRem1 hm_nm] at hc
            cases hK : keyIndQueryKind kq with | mk v hv =>
              interval_cases v <;> (simp only [hK] at hc ⊢; simp at hc ⊢; omega)
          obtain ⟨c_h, cR₀, kp⟩ := hmAdvLoop_ki_prep P ctx rel qS hLenEq hkLen hUnpEq hFuelLPos hCurLPos
          obtain ⟨_, htR0, hqR0, _, _, _⟩ := ramLoad_props kp.hLoadR
          rw [kp.eH]
          refine hmRPhase_halts (R := P.R) (T₀ := stepFuel P.w P.R.tStep P.R.tStepK ws.game kq)
            (Q₀ := P.qKind (keyIndQueryKind kq)) (maxTime := P.maxTime) P.G (1 : Fin 3) ctx.hQCntH _
            P_final hAbort _ cR₀ c_h kp.hHaltsR kp.hFitR0 kp.hpcH kp.hInvH kp.hStgH kp.hPhH kp.hRegsH kp.hMemR0
            (by have htH := kp.htH; rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero] at htH ⊢; clear * - htH; omega) ?_
          intro out_R cR' c_ex ⟨hCanR, hInvNextL, _⟩ hFitR' hpcEx hInvEx hStgEx hPhEx hPLo hPHi
            hUnpEx hRegsEx hMemBkEx hMem4Ex hFrEx htEx
          obtain ⟨cNextB, _, eFin, _, rel', _, _, _, _, _, _, _⟩ :=
            hmAdvLoop_ki_finish P ctx rel qS qSite hkLen hAns kp
              { hFitR', hpcEx, hInvEx, hStgEx, hPhEx, hPLo, hPHi, hUnpEx, hRegsEx, hMemBkEx, hMem4Ex, hFrEx }
              hCanR hInvNextL htEx
          rw [eFin]; exact ih _ cNextB ⟨cR'.data, cR'.touched⟩ rel'
    | haltSite ptr len outBits _ _ _ _ hUnpEq _ _ hPtr4 hPost hExec =>
      obtain ⟨_, c_f, cR₀, _, _, eHF, hHaltsF, hFitR0, hpcF, hInvF, hStgF, hPhF, hRegsF, hMemR0,
        htF, _, _, _⟩ := hmAdvLoop_finish_prep P ctx rel hUnpEq hPtr4 hPost hExec
      rw [eHF]
      refine hmRPhase_halts (R := P.R) (T₀ := P.R.tFin) (Q₀ := P.qFin) (maxTime := P.maxTime)
        P.G (2 : Fin 3) ctx.hQCntF _ P_final hAbort P.R.tFin cR₀ c_f hHaltsF hFitR0 hpcF hInvF hStgF hPhF
        hRegsF hMemR0 (by omega) ?_
      intro out_F _ c_ex ⟨hDecOut, _⟩ _ hpcEx hInvEx _ _ hPLo hPHi hUnpEx _ _ _ _ htEx
      obtain ⟨c_end, eEnd, _, hqEnd, hTcEnd⟩ :=
        hmFinExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) P c_ex out_F hpcEx hInvEx hPLo hPHi hUnpEx (by omega)
      rw [eEnd]; intro res hRes; rw [supportAnsAt_pure] at hRes; subst hRes
      exact hDone out_F c_end (hqEnd ▸ by have := hInvEx.hQSum; omega) hTcEnd hDecOut

/-- Honest observational equivalence of the linked adversary loop. -/
private theorem advLoop_obs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)] {In Out : Type} [BitCodec Out]
    (P : HMLoopParams) {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {MP : ModelPrimBundle ℓ Pt}
    {ws : TransducerWireSpec (keyIndSpec P.S) (primSpec + C) T In Unit Bool Out}
    {Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop}
    (ctx : HMLoopCtx P ansC ws Inv_loop) (dOut_B : Bool) (dOut : Out)
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut)
    (Inv_hon : ℕ → (Fin 2 → ℕ) → RAMSnapshot P.R.r → Prop)
    (hStepHon : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot P.R.r) (kq : KeyIndQuery P.S),
      Inv_hon (qRem' + 1) rem snap → 0 < rem (keyIndQueryKind kq) →
      (BitCodec.encode kq).length ≤ P.n_ki →
      ∀ p ∈ supportHonest honestChal (evalRAMPhase (spec := primSpec + C) P.w RAMMacros.none
            P.R.handleP (stepFuel P.w P.R.tStep P.R.tStepK ws.game kq) snap (BitCodec.encode kq)),
        p.1.length ≤ hndlKeyIndAnsBudget P.S P.b 0 kq ∧
        Inv_hon qRem' (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) p.2) :
    ∀ (fuel : ℕ) (c_B : RAMCfg P.r_B) (c_L : HMCfg P.r_B) (snap : RAMSnapshot P.R.r),
      HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop fuel c_B c_L snap →
      HMObsRel P ansC honestChal MP ws dOut_B Inv_hon fuel c_B c_L snap →
      hmFOut dOut <$> simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
          (ramExec (spec := MPrimGA ℓ Pt + C) P.w P.prog P.maxTime c_L) =
        hmObsRhs P ansC honestChal MP ws
          (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B)
          (c_L.data.regs regKiFuel) snap := by
  let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
  let H_in := MPrimKeyIndInHonest ℓ Pt P.S P.b MP
  have hParts := hndlMPrim1Prog_parts P.w P.bankSize P.inWords P.maxAns P.qPrimR P.cAdvK P.qChalR
    P.qFuel P.cnt0 P.cnt1 P.R P.hr₀ P.p_B
  have hAdvU := hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have hw0 := P.G.hw0
  intro fuel; induction fuel with
  | zero => intro _ _ _ rel _; exact False.elim rel.hH
  | succ fuel ih =>
    intro c_B c_L snap rel obs
    have hT := rel.hTime; dsimp only [HMLoopParams.budget, HMLoopParams.remR] at hT
    have hCls := adv_step_classify_at (MPrimGA ℓ Pt + keyIndSpec P.S) (MPrimGA ℓ Pt + C)
      (embA1 (r_R := rChain) (r_A := P.r_B)) embA1_injective
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (hmAdv_nodup_ctrl P.r_B)
      (hmAdv_disj_ctrl P.r_B) (maxTime_L := P.maxTime) hAdvU rel.hH rel.hpcL rel.hRegsB rel.hMemB
    cases hCls with
    | detStep c_B' hStep hH' htB' hqB' hExec =>
      obtain ⟨c_L', eL, hpc', hRegsB', hFr', hMem4', hMemHi', htL', hqL', hTc'⟩ := hExec (by omega)
      have hRunEq : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B =
          ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B' := by
        rw [ramRunWithin, hStep]; simp
      have hF : c_L'.data.regs regKiFuel = c_L.data.regs regKiFuel := hFr' _ hm_ne_emb
      rw [eL, hRunEq, ← hF]
      exact ih c_B' c_L' snap
        (hmAdvLoop_det_rel P Inv_loop rel hStep hH' htB' hqB' hpc' hRegsB' hFr' hMem4' hMemHi' htL' hqL' hTc')
        ⟨by rw [hF, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]; exact obs.hInvHon,
         by rw [hF]; exact hRunEq ▸ obs.hQF, by rw [hFr' _ hm_ne_emb]; exact hRunEq ▸ obs.hQR0,
         by rw [hFr' _ hm_ne_emb]; exact hRunEq ▸ obs.hQR1, by rw [hF, hFr' _ hm_ne_emb]; exact hRunEq ▸ obs.hQB0,
         by rw [hF, hFr' _ hm_ne_emb]; exact hRunEq ▸ obs.hQB1, by rw [hF, hFr' _ hm_ne_emb]; exact hRunEq ▸ obs.hQB2⟩
    | randStep d s c_B_next hpR htLe hStep hH' hNextProps hExec =>
      obtain ⟨c_L_next, eL, hNextL⟩ := hExec (by omega)
      have hRunEq : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B =
          ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec P.S)) (.inl (c_B.data.regs s))) :
              OracleComp _ _) >>= fun v =>
            ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel (c_B_next v)) := by
        rw [ramRunWithin, hStep]; simp
      have hInEq : simulateQ (restrictHonest H_in)
          (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B) =
          ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec P.S) H_in)
              (.inl (c_B.data.regs s))) : OracleComp _ _) >>= fun v =>
            simulateQ (restrictHonest H_in)
              (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel (c_B_next v))) := by
        rw [hRunEq, simulateQ_bind, simulateQ_spec_query]; rfl
      have hRhsEq : hmObsRhs P ansC honestChal MP ws
          (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B)
          (c_L.data.regs regKiFuel) snap =
          ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H)
              (.inl (c_B.data.regs s))) : OracleComp _ _) >>= fun v =>
            hmObsRhs P ansC honestChal MP ws
              (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel (c_B_next v))
              (c_L.data.regs regKiFuel) snap) := by
        dsimp only [hmObsRhs]; rw [hRunEq, map_bind]
        change simulateQ (restrictHonest H)
          (((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inl (c_B.data.regs s))) : OracleComp _ _) >>= _) >>= _) = _
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]; rfl
      have hQF := hInEq ▸ obs.hQF; have hQR0 := hInEq ▸ obs.hQR0; have hQR1 := hInEq ▸ obs.hQR1
      have hQB0 := hRhsEq ▸ obs.hQB0; have hQB1 := hRhsEq ▸ obs.hQB1; have hQB2 := hRhsEq ▸ obs.hQB2
      rw [hRhsEq, eL, simulateQ_bind, simulateQ_spec_query, map_bind]
      change ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H)
          (.inl (c_B.data.regs s))) : OracleComp _ _) >>= _) = _
      refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
      obtain ⟨hpc', hRegsB', hFr', hMem', htL', hqL', hTc'⟩ := hNextL v
      have hF : (c_L_next v).data.regs regKiFuel = c_L.data.regs regKiFuel := hFr' _ hm_ne_emb
      rw [← hF]
      exact ih (c_B_next v) (c_L_next v) snap
        (hmAdvLoop_rand_rel P Inv_loop rel hpR htLe hStep hH' hNextProps v hpc' hRegsB' hFr' hMem' htL' hqL' hTc')
        ⟨by rw [hF, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]; exact obs.hInvHon,
         by rw [hF]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQF).2 v,
         by rw [hFr' _ hm_ne_emb]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQR0).2 v,
         by rw [hFr' _ hm_ne_emb]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQR1).2 v,
         by rw [hF, hFr' _ hm_ne_emb]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 v,
         by rw [hF, hFr' _ hm_ne_emb]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 v,
         by rw [hF, hFr' _ hm_ne_emb]; simpa using ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 v⟩
    | querySite ptr len outR outLen kSite gq rem hpB hSite hQB hPreTB hFitQ hPtr4 _ hDec hAns hExec =>
      obtain ⟨hk, hSiteEq⟩ := hSite
      obtain ⟨c_q, eQ, hpcQ, hMemQ, hqQ, hTcQ, htQ, hPtrQ, hLenQ, hOutQ, hRetQ, hFrQ⟩ :=
        hExec (lt_trans hk ctx.hFitsBQ) (by omega)
      have qS := hmAdvLoop_q_prep (outLen := outLen) P rel.hInv rel.hMemB hPtr4 hDec hpcQ hMemQ hqQ hTcQ (by omega)
        hPtrQ hLenQ hOutQ hRetQ hFrQ
      have qSite : HMAdvQSite (ℓ := ℓ) (Pt := Pt) P c_B ptr len outR outLen kSite gq rem :=
        { hpB, hk, hSiteEq, hQB, hPreTB := by omega, hFitQ, hDec }
      have hRunQ := hmAdv_ramRunWithin_query_eq (T := P.T_B) (fuel := fuel) hpB qSite.hPreTB hFitQ hDec
      have hInQ : simulateQ (restrictHonest H_in)
          (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B) =
          ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + keyIndSpec P.S) H_in) (.inr gq)) :
              OracleComp _ { a // H_in gq a }) >>= fun ⟨a, _⟩ =>
            let bBits := BitCodec.encode (⟨gq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')
            let c_B' := hmAdvNextCfg P.w c_B ptr len outR outLen bBits
            simulateQ (restrictHonest H_in)
              (if Fits P.w bBits.length ∧ Fits P.w (c_B.data.regs outR + (packBits P.w bBits).length) then
                if c_B'.time ≤ P.T_B then
                  ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B'
                else pure none else pure none)) := by
        rw [hRunQ, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]; rw [bind_map_left]
      have hQF := hInQ ▸ obs.hQF; have hQR0 := hInQ ▸ obs.hQR0; have hQR1 := hInQ ▸ obs.hQR1
      rw [eQ]
      rcases gq with mpq | kq
      · have hRhsQ : hmObsRhs P ansC honestChal MP ws
            (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B)
            (c_L.data.regs regKiFuel) snap =
            ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (.inr (.inl mpq))) :
                OracleComp _ { a // H (.inl mpq) a }) >>= fun ⟨a, _⟩ =>
              let bBits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')
              let c_B' := hmAdvNextCfg P.w c_B ptr len outR outLen bBits
              hmObsRhs P ansC honestChal MP ws
                (hmFB dOut_B <$> if Fits P.w bBits.length ∧ Fits P.w (c_B.data.regs outR + (packBits P.w bBits).length) then
                  if c_B'.time ≤ P.T_B then
                    ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B'
                  else pure none else pure none)
                (c_L.data.regs regKiFuel) snap) := by
          dsimp only [hmObsRhs]
          rw [hRunQ, map_bind, mprimHandleLoopHndl_query_bind_mprim, bind_assoc,
            simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]; rw [bind_map_left]
        have hQB0 := hRhsQ ▸ obs.hQB0; have hQB1 := hRhsQ ▸ obs.hQB1; have hQB2 := hRhsQ ▸ obs.hQB2
        rw [hRhsQ]
        obtain ⟨c_d, dS, hD3⟩ := hmAdvLoop_mprim_dispatch (C := C) P rel qS qSite
        rw [dS.eD]; dsimp only at hD3
        split_ifs at hD3 with hCapZ
        · exfalso
          rcases mpq with pq | spq
          · have hPos : 0 < c_L.data.regs regCap0 := ((isQueryBoundP_query_bind_iff ..).1 hQB0).1.resolve_left (by simp)
            dsimp only [hmMPrimCapReg] at hCapZ; rw [dS.hFrD _ hm_nm, qS.hFrQ _ hm_nm] at hCapZ; omega
          · have hPos : 0 < c_L.data.regs regCap1 := ((isQueryBoundP_query_bind_iff ..).1 hQB1).1.resolve_left (by simp)
            dsimp only [hmMPrimCapReg] at hCapZ; rw [dS.hFrD _ hm_nm, qS.hFrQ _ hm_nm] at hCapZ; omega
        obtain ⟨cont, cNext, eDisp, hCont⟩ := hD3
        rw [eDisp, simulateQ_bind, simulateQ_spec_query, map_bind]
        dsimp only [restrictHonest]; rw [bind_map_left]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨a, ha⟩ _ => ?_
        have hShB := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec P.S)
          (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0) mpq a).2 (mprimAnsHonest_shortAnsAt mpq a ha)
        obtain ⟨hFitP, hFitOut, htNextB, hOut4, hH'⟩ := hAns a hShB
        obtain ⟨cNextB, eStep, rel', hFuelEq, hRem0Eq, hRem1Eq, hCap0N, hCap1N, hCap2N⟩ :=
          hmAdvLoop_mprim_resume (cont := cont) (cNext := cNext) P ctx a rel qS qSite dS
            hShB hFitP hFitOut htNextB hOut4 hH' (hCont a)
        have hQFa := ((isQueryBoundP_query_bind_iff ..).1 hQF).2 ⟨a, ha⟩
        have hQR0a := ((isQueryBoundP_query_bind_iff ..).1 hQR0).2 ⟨a, ha⟩
        have hQR1a := ((isQueryBoundP_query_bind_iff ..).1 hQR1).2 ⟨a, ha⟩
        have hQB0a := ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 ⟨a, ha⟩
        have hQB1a := ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 ⟨a, ha⟩
        have hQB2a := ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 ⟨a, ha⟩
        simp only [hFitP, hFitOut, and_self, ↓reduceIte, htNextB, Bool.false_eq_true] at hQFa hQR0a hQR1a hQB0a hQB1a hQB2a ⊢
        rw [eStep, ← hFuelEq]
        exact ih _ cNextB snap rel'
          ⟨by rw [hFuelEq, hRem0Eq, hRem1Eq]; exact obs.hInvHon,
           by rw [hFuelEq]; exact hQFa, by rw [hRem0Eq]; exact hQR0a, by rw [hRem1Eq]; exact hQR1a,
           by rw [hCap0N, hFuelEq]; rcases mpq with _ | _ <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hQB0a,
           by rw [hCap1N, hFuelEq]; rcases mpq with _ | _ <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hQB1a,
           by rw [hCap2N, hFuelEq]; exact hQB2a⟩
      · have hOKCur := rel.hC.1; rw [hpB] at hOKCur
        obtain ⟨hLenEq, hkLen, hUnpEq⟩ := qBufOK_keyInd_extract hw0 hDec (hOKCur hPreTB)
        rw [qS.hUnpB] at hUnpEq
        have hFuelLPos : 0 < c_L.data.regs regKiFuel :=
          ((isQueryBoundP_query_bind_iff ..).1 hQF).1.resolve_left (by simp)
        let k : Fin 2 := keyIndQueryKind kq
        have hK01 : k = 0 ∨ k = 1 := by
          cases hK : k with | mk v hv => interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hCurLPos : 0 < (![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] : Fin 2 → ℕ) k := by
          rcases hK01 with hk0 | hk1
          · rw [hk0]; exact ((isQueryBoundP_query_bind_iff ..).1 hQR0).1.resolve_left (by simp [show keyIndQueryKind kq = 0 from hk0])
          · rw [hk1]; exact ((isQueryBoundP_query_bind_iff ..).1 hQR1).1.resolve_left (by simp [show keyIndQueryKind kq = 1 from hk1])
        obtain ⟨c_h, cR₀, kp⟩ := hmAdvLoop_ki_prep P ctx rel qS hLenEq hkLen hUnpEq hFuelLPos hCurLPos
        rw [kp.eH]
        let tFuel := stepFuel P.w P.R.tStep P.R.tStepK ws.game kq
        let nextM : KeyIndResponse → RAMSnapshot P.R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Out :=
          fun a snap' =>
            let bBits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec P.S).Range q')
            let c_B' := hmAdvNextCfg P.w c_B ptr len outR outLen bBits
            mprimHandleLoopHndl ℓ Pt (C := C) P.w P.R.handleP (stepFuel P.w P.R.tStep P.R.tStepK ws.game)
              ws.game ws.cAOut (hmFB dOut_B <$> if Fits P.w bBits.length ∧ Fits P.w (c_B.data.regs outR + (packBits P.w bBits).length) then
                if c_B'.time ≤ P.T_B then
                  ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B fuel c_B'
                else pure none else pure none)
              (c_L.data.regs regKiFuel - 1) snap' >>= fun p₁ =>
              simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) P.w RAMMacros.none
                P.R.finishP P.R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)
        let contM : List Bool → RAMCfg P.R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Out :=
          fun out_R cR' => nextM (ws.game.decR kq out_R) ⟨cR'.data, cR'.touched⟩
        let dfltM : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Out :=
          nextM (ws.game.decR kq []) (RAMSnapshot.empty P.R.r)
        obtain ⟨_, htR0, hqR0, _, _, _⟩ := ramLoad_props kp.hLoadR
        have hRhsEq : hmObsRhs P ansC honestChal MP ws
            (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B)
            (c_L.data.regs regKiFuel) snap =
            simulateQ (restrictHonest H)
              (simulateQ (embedChalHndl ℓ Pt C)
                (ramRunWithin (spec := primSpec + C) P.w RAMMacros.none P.R.handleP tFuel tFuel cR₀) >>=
                fun res => match res with | some (out_R, cR') => contM out_R cR' | none => dfltM) := by
          dsimp only [hmObsRhs]
          rw [hRunQ, map_bind, ← Nat.sub_add_cancel hFuelLPos, mprimHandleLoopHndl_query_bind_ki, bind_assoc,
            hGameEnc, evalRAMPhase_eq_map_ramRunWithin kp.hLoadR, simulateQ_map, bind_map_left]
          congr 2; funext o; cases o <;> rfl
        have hQB0 := hRhsEq ▸ obs.hQB0; have hQB1 := hRhsEq ▸ obs.hQB1; have hQB2 := hRhsEq ▸ obs.hQB2
        rw [hRhsEq]
        refine (hmRPhase_obs (ansC := ansC) (honestChal := honestChal) (R := P.R)
          (qPrimR := P.qPrimR) (cAdvK := P.cAdvK) (qChalR := P.qChalR) (qFuel := P.qFuel)
          (cnt0 := P.cnt0) (cnt1 := P.cnt1) (T₀ := tFuel) (Q₀ := P.qKind k) (maxTime := P.maxTime)
          MP P.G (1 : Fin 3) ctx.hQCntH _ (hmFOut dOut) contM dfltM tFuel cR₀ c_h
          kp.hHaltsR kp.hFitR0 kp.hpcH kp.hInvH kp.hStgH kp.hPhH kp.hRegsH kp.hMemR0
          (by have htH := kp.htH; rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero] at htH ⊢; dsimp only [tFuel, k] at htH ⊢; clear * - htH; omega)
          (by rw [kp.hFrH _ hm_nm, qS.hFrQ _ hm_nm]; simp only [hmPhaseProg, Fin.val_one]
              exact hm_qb_congr (by congr 2; funext o; cases o <;> rfl) (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB0)
          (by rw [kp.hFrH _ hm_nm, qS.hFrQ _ hm_nm]; simp only [hmPhaseProg, Fin.val_one]
              exact hm_qb_congr (by congr 2; funext o; cases o <;> rfl) (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB1)
          (by rw [kp.hFrH _ hm_nm, qS.hFrQ _ hm_nm]; simp only [hmPhaseProg, Fin.val_one]
              exact hm_qb_congr (by congr 2; funext o; cases o <;> rfl) (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB2)
          ?_).trans (by simp only [hmPhaseProg, Fin.val_one]; congr 2; funext o; cases o <;> rfl)
        intro out_R cR' c_ex ⟨hCanR, hInvNextL, _⟩ hMemS hFitR' hpcEx hInvEx hStgEx hPhEx hPLo hPHi
          hUnpEx hRegsEx hMemBkEx hMem4Ex hFrEx htEx hQB0Ex hQB1Ex hQB2Ex
        have hMemEv : (out_R, ⟨cR'.data, cR'.touched⟩) ∈ supportHonest honestChal
            (evalRAMPhase (spec := primSpec + C) P.w RAMMacros.none P.R.handleP tFuel snap (BitCodec.encode kq)) := by
          rw [evalRAMPhase_eq_map_ramRunWithin kp.hLoadR]
          refine support_embedChalHndl_restrictHonest_l1 (ansC := ansC) hPrimHon _ ?_
          rw [simulateQ_map, simulateQ_map, support_map, Set.mem_image]
          exact ⟨some (out_R, cR'), hMemS, rfl⟩
        have hInvHonS : Inv_hon ((c_L.data.regs regKiFuel - 1) + 1) ![c_L.data.regs regKiRem0, c_L.data.regs regKiRem1] snap := by
          rw [Nat.sub_add_cancel hFuelLPos]; exact obs.hInvHon
        obtain ⟨hOutLenLe, hInvHonNext⟩ := hStepHon (c_L.data.regs regKiFuel - 1) _ snap kq hInvHonS hCurLPos hkLen _ hMemEv
        have hShAns : ShortAnsAt (keyIndSpec P.S) (hndlKeyIndAnsBudget P.S P.b 0) kq (ws.game.decR kq out_R) := by
          change (BitCodec.encode (⟨kq, ws.game.decR kq out_R⟩ : Σ q', (keyIndSpec P.S).Range q')).length ≤
            (BitCodec.encode kq).length + hndlKeyIndAnsBudget P.S P.b 0 kq
          rw [← hCanR, List.length_append]; exact Nat.add_le_add_left hOutLenLe _
        obtain ⟨hFitP, hFitOut, htNextB, _, _⟩ := hAns (ws.game.decR kq out_R)
          ((shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec P.S)
            (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget P.S P.b 0) kq _).2 hShAns)
        obtain ⟨cNextB, ans_eff, eFin, hHonEq, rel', hFuelEq, hRem0Eq, hRem1Eq, hRemVecEq, hC0N, hC1N, hC2N⟩ :=
          hmAdvLoop_ki_finish P ctx rel qS qSite hkLen hAns kp
            { hFitR', hpcEx, hInvEx, hStgEx, hPhEx, hPLo, hPHi, hUnpEx, hRegsEx, hMemBkEx, hMem4Ex, hFrEx }
            hCanR hInvNextL htEx
        have hAnsEq : ans_eff = ws.game.decR kq out_R := hHonEq hOutLenLe
        subst hAnsEq
        have hQFa := ((isQueryBoundP_query_bind_iff ..).1 hQF).2 ⟨ws.game.decR kq out_R, hShAns⟩
        have hQR0a := ((isQueryBoundP_query_bind_iff ..).1 hQR0).2 ⟨ws.game.decR kq out_R, hShAns⟩
        have hQR1a := ((isQueryBoundP_query_bind_iff ..).1 hQR1).2 ⟨ws.game.decR kq out_R, hShAns⟩
        simp only [hFitP, hFitOut, and_self, ↓reduceIte, htNextB, contM, nextM] at hQFa hQR0a hQR1a hQB0Ex hQB1Ex hQB2Ex ⊢
        rw [eFin, ← hFuelEq]
        exact ih _ cNextB ⟨cR'.data, cR'.touched⟩ rel'
          ⟨by rw [hFuelEq, hRemVecEq]; exact hInvHonNext,
           by rw [hFuelEq]; simpa only [↓reduceIte] using hQFa,
           by rw [hRem0Eq]; rcases hK01 with hk0 | hk1 <;>
                simpa only [show keyIndQueryKind kq = _ from ‹_›, Fin.reduceEq, decide_true, decide_false,
                  Bool.false_eq_true, ↓reduceIte] using hQR0a,
           by rw [hRem1Eq]; rcases hK01 with hk0 | hk1 <;>
                simpa only [show keyIndQueryKind kq = _ from ‹_›, Fin.reduceEq, decide_true, decide_false,
                  Bool.false_eq_true, ↓reduceIte] using hQR1a,
           by rw [hC0N, hFuelEq]; exact hQB0Ex, by rw [hC1N, hFuelEq]; exact hQB1Ex,
           by rw [hC2N, hFuelEq]; exact hQB2Ex⟩
    | haltSite ptr len outBits c_B' _ hStep _ hUnpEq _ _ hPtr4 hPost hExec =>
      obtain ⟨bVal, c_f, cR₀, ⟨rem, hDecB⟩, hLoadR, eHF, hHaltsF, hFitR0, hpcF, hInvF, hStgF, hPhF,
        hRegsF, hMemR0, htF, hC0F, hC1F, hC2F⟩ :=
        hmAdvLoop_finish_prep P ctx rel hUnpEq hPtr4 hPost hExec
      have hRunB : ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B =
          pure (some (outBits, c_B')) := by rw [ramRunWithin, hStep]; simp
      have hRhsFin : hmObsRhs P ansC honestChal MP ws
          (hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec P.S) P.w RAMMacros.none P.p_B P.T_B (fuel + 1) c_B)
          (c_L.data.regs regKiFuel) snap =
          simulateQ (restrictHonest H)
            (simulateQ (embedChalHndl ℓ Pt C)
              (ramRunWithin (spec := primSpec + C) P.w RAMMacros.none P.R.finishP P.R.tFin P.R.tFin cR₀) >>=
              fun res => match res with | some (out_F, _) => pure (ws.cOut.decodeOut out_F) | none => pure (ws.cOut.decodeOut [])) := by
        dsimp only [hmObsRhs]; rw [hRunB, map_pure]
        change simulateQ (restrictHonest H) (pure (decodeOrDefault dOut_B outBits, snap) >>= _) = _
        rw [pure_bind, show decodeOrDefault dOut_B outBits = bVal by unfold decodeOrDefault; rw [hDecB],
          hWireAOut, evalRAMPhase_eq_map_ramRunWithin hLoadR, simulateQ_map, bind_map_left]
        congr 2; funext o; cases o <;> rfl
      have hQB0 := hRhsFin ▸ obs.hQB0; have hQB1 := hRhsFin ▸ obs.hQB1; have hQB2 := hRhsFin ▸ obs.hQB2
      rw [eHF, hRhsFin]
      refine (hmRPhase_obs (ansC := ansC) (honestChal := honestChal) (R := P.R)
        (qPrimR := P.qPrimR) (cAdvK := P.cAdvK) (qChalR := P.qChalR) (qFuel := P.qFuel)
        (cnt0 := P.cnt0) (cnt1 := P.cnt1) (T₀ := P.R.tFin) (Q₀ := P.qFin) (maxTime := P.maxTime)
        MP P.G (2 : Fin 3) ctx.hQCntF _ (hmFOut dOut)
        (fun out_F _ => pure (ws.cOut.decodeOut out_F)) (pure (ws.cOut.decodeOut []))
        P.R.tFin cR₀ c_f hHaltsF hFitR0 hpcF hInvF hStgF hPhF hRegsF hMemR0 (by omega)
        (by rw [hC0F]; simp only [hmPhaseProg, Fin.val_two]
            exact hm_qb_congr (by congr 2; funext o; cases o <;> rfl) (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB0)
        (by rw [hC1F]; simp only [hmPhaseProg, Fin.val_two]
            exact hm_qb_congr (by congr 2; funext o; cases o <;> rfl) (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB1)
        (by rw [hC2F]; simp only [hmPhaseProg, Fin.val_two]
            exact hm_qb_congr (by congr 2; funext o; cases o <;> rfl) (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB2)
        ?_).trans (by simp only [hmPhaseProg, Fin.val_two]; congr 2; funext o; cases o <;> rfl)
      intro out_F _ c_ex _ _ _ hpcEx hInvEx _ _ hPLo hPHi hUnpEx _ _ _ _ htEx _ _ _
      obtain ⟨c_end, eEnd, _, _, _⟩ :=
        hmFinExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) P c_ex out_F hpcEx hInvEx hPLo hPHi hUnpEx (by omega)
      rw [eEnd, simulateQ_pure, simulateQ_pure, map_pure, hWireOut]

end AdvLoop

/-! ## §3. Unified 1-Stage `MPrim` Core & Concrete `KemIndCca` / `HkdfPrf` Linkers -/

section CoreAndConcreteLinkers

private theorem ramRunWithin_halt_time_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ {fuel : ℕ} {c : RAMCfg r} {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
      c_end.time ≤ maxTime
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_end, h => by
    rw [ramRunWithin, mem_support_bind_iff] at h
    obtain ⟨st, hst, hcont⟩ := h
    cases st with
    | fault => simp at hcont
    | next c' => exact ramRunWithin_halt_time_le hcont
    | halt out' c' =>
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont
      obtain ⟨rfl, rfl⟩ := hcont
      unfold ramStepWithin at hst
      rcases hP : p[c.pc]? with _ | instr
      · simp [hP] at hst
      · rw [hP] at hst; dsimp only at hst; split_ifs at hst with hPre
        · obtain ⟨st', _, hEq⟩ := (mem_support_bind_iff ..).1 hst
          cases st' with
          | fault => simp at hEq
          | next _ => dsimp only at hEq; split_ifs at hEq <;> simp at hEq
          | halt _ _ =>
            dsimp only at hEq; split_ifs at hEq with hT
            · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hEq; exact hEq.2 ▸ hT
            · simp at hEq
        · simp at hst

private theorem p_length_lt_pow_of_bits_l1 {r_B w D_B : ℕ} (p_B : RAMProgram r_B)
    (hDB : Fits w D_B) (hBits : ramProgramBits p_B ≤ D_B) : p_B.length < 2 ^ w := by
  have hLen : p_B.length ≤ (p_B.map MainSecurity.ramInstrBits).sum := by
    clear hBits hDB
    induction p_B with
    | nil => simp
    | cons ins tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := ramInstrBits_ge_six ins; omega
  unfold Fits at hDB; unfold ramProgramBits at hBits; omega

private theorem advQuerySites_eq_countQuery_l1 {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = countQuery p
  | _, [] => rfl
  | pc, ins :: tl => by
    cases ins <;> simp [advQuerySitesAux, countQuery, advQuerySites_eq_countQuery_l1]

private theorem hndlLink1MPrim_time_le
    {S : Setup} {b : QueryBudget} {inWords n_ki maxAns nIO T_B cAdvK : ℕ}
    {T_unif T_split qInit qFin qk0 qk1 c0 c1 tInit tStep tFin sk0 sk1 : ℕ}
    (hInW : inWords ≤ nIO) (hnKi : n_ki ≤ nIO) (hMaxA : maxAns ≤ nIO)
    (hTu : 2 * T_unif + 16 * (qInit + b.q_total * max qk0 qk1 + qFin) + 64 ≤ pqxdhRAMTime S b nIO)
    (hTs : 2 * T_split + 16 * (qInit + c0 * qk0 + c1 * qk1 + qFin) + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro nIO)
    (hTimeU : tInit + b.q_total * tStep + tFin ≤ T_unif)
    (hTimeS : tInit + (c0 * sk0 + c1 * sk1) + tFin ≤ T_split) :
    let useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro)
    let bankSize := min T_unif T_split + nIO + 2
    (10 * (inWords + 1) + 22) + (12 * tInit + 96 * qInit + 16) + 2 +
      (T_B + (b.q_total + cAdvK) * 512 + b.q_total * (64 * n_ki + 21 * maxAns + 200) +
        (if useUnif then 12 * (b.q_total * tStep) + 96 * (b.q_total * max qk0 qk1)
         else 12 * (c0 * sk0 + c1 * sk1) + 96 * (c0 * qk0 + c1 * qk1)) +
        (12 * tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤
      2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK := by
  intro useUnif bankSize
  have hTH : T_B + 4 * (if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro then
        pqxdhRAMTime S b nIO else pqxdhRAMTimeSplit S b b.q_ro nIO) +
      1024 * ((b.q_total + 1) * (nIO + 1)) ≤ pqxdhTimeH S b b.q_ro T_B nIO := by
    unfold pqxdhTimeH pqxdhRAMTime pqxdhRAMTimeSplit MainSecurity.linkOverhead; dsimp only
    split_ifs with hC
    · rw [Nat.min_eq_left hC]; exact Nat.le_add_right _ _
    · rw [Nat.min_eq_right (Nat.le_of_not_le hC)]; exact Nat.le_add_right _ _
  have hPerQ : b.q_total * (64 * n_ki + 21 * maxAns + 712) ≤ 800 * ((b.q_total + 1) * (nIO + 1)) := by
    have h1 : 64 * n_ki + 21 * maxAns + 712 ≤ 800 * (nIO + 1) := by clear * - hnKi hMaxA; omega
    calc b.q_total * (64 * n_ki + 21 * maxAns + 712)
        ≤ b.q_total * (800 * (nIO + 1)) := Nat.mul_le_mul_left _ h1
      _ = 800 * (b.q_total * (nIO + 1)) := by ring
      _ ≤ 800 * ((b.q_total + 1) * (nIO + 1)) :=
          Nat.mul_le_mul_left 800 (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hSplit : b.q_total * (64 * n_ki + 21 * maxAns + 200) + (b.q_total + cAdvK) * 512 =
      b.q_total * (64 * n_ki + 21 * maxAns + 712) + 512 * cAdvK := by ring
  have hFix : 43 * nIO + 154 ≤ 200 * ((b.q_total + 1) * (nIO + 1)) := by
    have : nIO + 1 ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  dsimp only [useUnif, bankSize]
  by_cases hC : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro
  · simp only [hC, decide_true, ↓reduceIte] at hTH ⊢
    have := Nat.min_le_left T_unif T_split; omega
  · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte] at hTH ⊢
    have := Nat.min_le_right T_unif T_split; omega

/-- **Unified 1-stage `MPrimGA ℓ Pt` passthrough Word-RAM linker (`hndlLink1MPrim_core`).** -/
theorem hndlLink1MPrim_core {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {ιC ιT : Type} {C : OracleSpec ιC} {T : OracleSpec ιT}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {In : Type} [BitCodec In]
    {D_tight : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget}
    {w n_in n_ki nIO T_B D_B cAdvK qChalR qPrimR : ℕ}
    {ansC : C.Domain → ℕ}
    {honestIn : In → Prop}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    {chalPreds : Fin 2 → (primSpec + C).Domain → Bool}
    (hWin : RAMWordWindow w)
    (hDB : Fits w D_B)
    (hnIn : n_in ≤ ramWireMin) (hnKiMin : ramWireMin ≤ n_ki)
    (hnKiIO : n_ki ≤ nIO) (hnAnsIO : hndlKeyIndAnsBound S b 0 ≤ nIO)
    (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total)
    (hPrimHon : ∀ pq a, a ∈ support (primImpl MP.P pq) → honestChal (.inl pq) a)
    (hNE_W : ShortAnsNonemptyAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
    (hNE_Out : ShortAnsNonemptyAt (MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC))
    (hPred0 : ∀ q, chalPreds 0 q = match q with | .inl _ => false | .inr _ => true)
    (hPred1 : ∀ q, chalPreds 1 q = match q with | .inl _ => true | .inr _ => false)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + C) T In Unit Bool Bool)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault false)
    (hWireOutDec : ws.cOut.decode = BitCodec.decode)
    (hGameEq : ws.game = keyIndGame S)
    (R : OracleRAMTransducer)
    (hCert : HndlMPrimCert1 D_tight R)
    (hQCnt : countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ 256)
    (hRes : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      (ansBudgetSum primAnsBudget ansC) honestIn honestChal chalPreds ![qChalR, qPrimR] ws R
      (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hB : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T_B D_B b cAdvK B.1.run) :
    ∃ (g_B X_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (g_nat : In → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Bool),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0)) X_B g_B ∧
      B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B ∧
      TargetRAMWithin (MPrimGA ℓ Pt + C) w n_in (ansBudgetSum (mprimAnsBudget ℓ) ansC)
        (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        ((qPrimR + cAdvK) + cAdvK + qChalR) (pqxdhDescH D_tight D_B) g_nat ∧
      (∀ x : In, IsQueryBoundP (g_nat x) (fun q => q matches .inr (.inl (.inl _))) (qPrimR + cAdvK)) ∧
      (∀ x : In, IsQueryBoundP (g_nat x) (fun q => q matches .inr (.inl (.inr _))) cAdvK) ∧
      (∀ x : In, IsQueryBoundP (g_nat x) (fun q => q matches .inr (.inr _)) qChalR) ∧
      (∀ x : In, honestIn x → (BitCodec.encode x).length ≤ n_in →
        simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP)) (g_nat x) =
          simulateQ (restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP))
            (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total)) := by
  obtain ⟨⟨g_B_fn, hGB_ki, hGB_mp, ⟨Sp_B, r_B, p_B, dOut_B, hBitsB, hRunB0⟩, hSimB⟩, hFitB⟩ := hB
  obtain ⟨hHaltsB_wrap, hCanonB_wrap, hEqB_wrap⟩ := hRunB0 () (by decide)
  obtain ⟨c_B0, hLoadB0, hRunB_wrap⟩ := hHaltsB_wrap
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b 0) q ≤
        ansBudgetSum (mprimAnsBudget ℓ) (HndlHop1Wrap.hndlKeyIndAnsBudget S b) q := fun q => by
    rcases q with _ | kq
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_zero_le_wrap S b kq
  have hRunB := ramRunHaltsAt_mono_ans hAnsLe T_B c_B0 hRunB_wrap
  have hCanonB := ramCanonQueriesWhere_mono_ans hAnsLe T_B c_B0 (hCanonB_wrap c_B0 hLoadB0)
  have hEqB := eqOnAnsAt_mono_ans hAnsLe hEqB_wrap
  obtain ⟨T_unif, T_split, qInit, qFin, qKind, hTu, hTs, _, hTimeU, ⟨htStepKLen, hKindSum⟩, hChainH⟩ :=
    hRes.budgetAndChain
  have hr₀ : R.r ≤ 20 := by
    obtain ⟨_, _, _, _, _, _, _, _, hRaw, -⟩ := hCert
    have hEq := hRaw.r_eq; unfold numRegs at hEq; omega
  let bankSize := min T_unif T_split + nIO + 2
  let inWords := wordsFor w n_in
  let maxAns := hndlKeyIndAnsBound S b 0
  let qPrimEff := min qPrimR (min T_unif T_split)
  let qChalEff := min qChalR (min T_unif T_split)
  let Q_L := (qPrimEff + cAdvK) + cAdvK + qChalEff
  let T_out := 2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK
  have hw0 : 0 < w := by have := hWin.1; omega
  have hPowSub : 16 * bankSz w = 2 ^ w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + (w - 4) = w by have := hWin.1; omega]
  have hBankLeMin : bankSize ≤ min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2 := by
    dsimp only [bankSize]; omega
  have hQLFit : Fits w Q_L := by unfold Fits; dsimp only [Q_L, qPrimEff, qChalEff]; omega
  have hInWLeKi : inWords ≤ n_ki := (wordsFor_le_self w n_in).trans (hnIn.trans hnKiMin)
  let useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro)
  let stepMax : Fin 2 → ℕ :=
    if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro then fun _ => R.tStep
    else fun k => R.tStepK.getD k.val 0 + ramKindIO w n_ki
  let P : HMLoopParams :=
    { S, b, r_B, w, bankSize, inWords, n_ki, nIO, Q_L, qPrimR := qPrimEff, cAdvK, qChalR := qChalEff,
      qFuel := b.q_total, cnt0 := keyIndKindCounts b 0, cnt1 := keyIndKindCounts b 1,
      maxTime := T_out, T_B, Q_B := b.q_total + cAdvK, Sp_B, R, hr₀, p_B, qKind, qFin, stepMax, useUnif,
      G := { hw := hWin, hBankGe := by dsimp only [bankSize]; omega, hBank16 := by omega,
             hInWords := by dsimp only [bankSize]; omega, hnLeIO := hnKiIO, hAnsLeIO := hnAnsIO,
             hIOLt, hQLFit } }
  have hQCntI : (advQuerySitesAux 0 R.initP).length ≤ 256 := by rw [advQuerySites_eq_countQuery_l1]; omega
  have hFitsBQ : Fits w (advQuerySitesAux 0 p_B).length :=
    lt_of_le_of_lt (advQuerySitesAux_len_le 0 p_B) (p_length_lt_pow_of_bits_l1 p_B hDB (le_trans (Nat.le_add_right _ _) hBitsB))
  have hBitsL : ramProgramBits P.prog + (BitCodec.encode false).length ≤ pqxdhDescH D_tight D_B := by
    rw [encode_bool_len]
    exact hndlMPrim1Prog_ramProgramBits_le hWin (P.G.fits_of_lt8 (by have := P.G.hBankLt; omega))
      (P.G.fits_of_lt8 (by have := P.G.hBankLt; have := P.G.hInWords; omega))
      (P.G.fits_of_lt8 (by have h1 := P.G.hIOLt; have h2 := P.G.hAnsLeIO; change hndlKeyIndAnsBound S b 0 < 8 * bankSz w; omega)) hDB R hr₀ hCert p_B (le_trans (Nat.le_add_right _ _) hBitsB)
  have hTimeTot :
      (10 * (inWords + 1) + 22) + (12 * R.tInit + 96 * qInit + 16) + 2 +
        (T_B + (b.q_total + cAdvK) * 512 + b.q_total * (64 * n_ki + 21 * maxAns + 200) +
          P.remR b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) +
          (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ T_out := by
    rw [Fin.sum_univ_two] at hKindSum
    have h0 := hndlLink1MPrim_time_le (S := S) (b := b) (inWords := inWords) (n_ki := n_ki)
      (maxAns := maxAns) (nIO := nIO) (T_B := T_B) (cAdvK := cAdvK)
      (T_unif := T_unif) (T_split := T_split) (qInit := qInit) (qFin := qFin)
      (qk0 := qKind 0) (qk1 := qKind 1) (c0 := keyIndKindCounts b 0) (c1 := keyIndKindCounts b 1)
      (tInit := R.tInit) (tStep := R.tStep) (tFin := R.tFin)
      (sk0 := R.tStepK.getD 0 0 + ramKindIO w n_ki) (sk1 := R.tStepK.getD 1 0 + ramKindIO w n_ki)
      (hInWLeKi.trans hnKiIO) hnKiIO hnAnsIO hTu hTs hTimeU hKindSum
    dsimp only [P, HMLoopParams.remR, useUnif, stepMax] at h0 ⊢
    by_cases hC : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro <;>
      simp only [hC, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h0 ⊢ <;> exact h0
  let Inv_loop := RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n_ki bankSize
    (ansBudgetSum primAnsBudget ansC)
  let Inv_hon := HndlRAMHandleLoopHonestResp ws R w RAMMacros.none 2 n_ki
    (hndlKeyIndAnsBudget S b 0) honestChal
  have ctx : HMLoopCtx P ansC ws Inv_loop :=
    { hQCntH := by dsimp only [P]; rw [advQuerySites_eq_countQuery_l1]; omega
      hQCntF := by dsimp only [P]; rw [advQuerySites_eq_countQuery_l1]; omega
      hDispB := advDispFuel_le_of_lt_pow (by decide : 1 ≤ 192)
        (lt_of_lt_of_le hFitsBQ (Nat.pow_le_pow_right (by decide) hWin.2))
      hFitsBQ, hNE_W
      hWordsKi := by have := wordsFor_le_self w n_ki; dsimp only [P, bankSize]; omega
      hStepFuel := fun kq hLen => by
        dsimp only [P, stepMax]; split_ifs
        · unfold stepFuel; rcases R.tStepK with _ | ⟨_, _⟩ <;> [exact le_rfl; exact Nat.min_le_left _ _]
        · exact stepFuel_le_split2 hGameEq R htStepKLen kq hLen
      hUnifStep := fun hU k => by
        dsimp only [P, useUnif] at hU; rw [decide_eq_true_eq] at hU; dsimp only [P, stepMax]; simp [hU]
      hStepH := fun qRem' rem snap kq hInvL hPos hLen o ho => by
        have hK : ws.game.kind kq = (keyIndQueryKind kq).val := by rw [hGameEq]; rfl
        have hEnc : ws.game.encQ kq = BitCodec.encode kq := by rw [hGameEq]; rfl
        obtain ⟨out, c, rfl, ht, hq, _, hT, hCan, hNext⟩ :=
          hInvL.2 kq (keyIndQueryKind kq) hK hPos (by rw [hEnc]; exact hLen) o (by rw [hEnc]; exact ho)
        exact ⟨out, c, rfl, ht, hq, hT, congrArg (BitCodec.encode kq ++ ·) hCan, hNext⟩
      hFinH := fun qRem rem snap bOut hInvL o ho => by
        have hbLen : (ws.cAOut.encode bOut).length ≤ n_ki := by
          rw [hWireAOut, encode_bool_len]; unfold ramWireMin at hnKiMin; omega
        have hFP : ∀ o ∈ supportAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC)
            (ramRunPhase (spec := primSpec + C) w RAMMacros.none R.finishP R.tFin snap (ws.cAOut.encode bOut)),
            ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧ c.touched.card ≤ bankSize ∧
              (∀ a ∈ c.touched, a < bankSize) ∧ ∃ y tail, ws.cOut.decode out = some (y, tail) := by
          cases qRem with | zero => exact hInvL bOut hbLen | succ _ => exact hInvL.1 bOut hbLen
        rw [hWireAOut] at hFP
        obtain ⟨out, c, rfl, ht, hq, _, hT, y, tail, hDec⟩ := hFP o ho
        rw [hWireOutDec] at hDec; exact ⟨out, c, rfl, ht, hq, hT, y, tail, hDec⟩ }
  obtain ⟨hpcB0, htB0, hqB0, hRegsB0, hMemB0', _⟩ := ramLoad_props hLoadB0
  have hFitB0 : RAMDataFits w c_B0.data :=
    ramLoad_fits_data hLoadB0 ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩
  have hMemB0 : ∀ a < 4 * bankSz w, (0 : ℕ) = c_B0.data.mem a := fun a _ => by
    rw [hMemB0']
    have hEncU : (BitCodec.encode () : List Bool) = [] := rfl
    have hW0 : wordsFor w 0 = 0 := by
      unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_eq_of_lt (by omega)
    have hPk0 : packBits w [] = [] := by unfold packBits; simp only [List.length_nil, hW0]; rfl
    rw [hEncU, hPk0]; rcases a with _ | _ <;> simp [writeWords, RAMSnapshot.empty, RAMData.zero]
  -- Shared boot + `initP` load helper for both halting and honest-obs branches
  have hBootInit : ∀ (x : In), (BitCodec.encode x).length ≤ n_in →
      ∃ (c₀ c_init : HMCfg r_B) (cR₀ : RAMCfg R.r),
        ramLoad w (RAMSnapshot.empty _) (BitCodec.encode x) = some c₀ ∧
        ramLoad w (RAMSnapshot.empty R.r) (BitCodec.encode x) = some cR₀ ∧
        ramExec (spec := MPrimGA ℓ Pt + C) w P.prog T_out c₀ =
          ramExec (spec := MPrimGA ℓ Pt + C) w P.prog T_out c_init ∧
        ramRunHaltsAt (primSpec + C) w R.initP R.tInit qInit bankSize
          (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < bankSize)
          (fun _ σ => Inv_loop b.q_total (keyIndKindCounts b) σ ∧ ∀ a ∈ σ.touched, a < bankSize)
          R.tInit cR₀ ∧
        RAMDataFits w cR₀.data ∧
        c_init.pc = hmPhaseBasePC w bankSize R hr₀ p_B 0 + callOff2 (hmPhaseProg R 0) cR₀.pc ∧
        HMGlobalInv w bankSize Q_L c_init ∧
        c_init.data.regs regCap0 = qPrimEff + cAdvK ∧
        c_init.data.regs regCap1 = cAdvK ∧ c_init.data.regs regCap2 = qChalEff ∧
        c_init.data.regs regKiFuel = b.q_total ∧
        c_init.data.regs regKiRem0 = keyIndKindCounts b 0 ∧
        c_init.data.regs regKiRem1 = keyIndKindCounts b 1 ∧
        c_init.data.regs regKiSavePh = 0 ∧ c_init.data.regs regStage = hmStageBase w ∧
        (∀ i : Fin R.r, c_init.data.regs (fR (embHM hr₀ i)) = cR₀.data.regs i) ∧
        (∀ j : Fin r_B, c_init.data.regs (embA1 j) = c_B0.data.regs j) ∧
        (∀ a < bankSize, c_init.data.mem (hmBankBase w + a) = cR₀.data.mem a) ∧
        (∀ a < 4 * bankSz w, c_init.data.mem a = c_B0.data.mem a) ∧
        c_init.time + (12 * (R.tInit - cR₀.time) + 96 * (qInit - cR₀.queries) + 16) +
          2 + (T_B + (b.q_total + cAdvK) * 512 + b.q_total * (64 * n_ki + 21 * maxAns + 200) +
            P.remR b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) +
            (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ T_out := by
    intro x hx
    have hWFx : wordsFor w (BitCodec.encode x).length ≤ inWords := wordsFor_mono w hx
    have hF1 : Fits w (BitCodec.encode x).length :=
      P.G.fits_of_lt8 (by have := P.G.hIOLt; dsimp only [P]; omega)
    have hF2 : Fits w ((packBits w (BitCodec.encode x)).length + 1) :=
      P.G.fits_of_lt8 (by
        rw [packBits_length hw0]
        have h1 := P.G.hBankLt; have h2 := P.G.hInWords; have h3 := P.G.bankPos
        dsimp only [P] at h1 h2 ⊢; omega)
    obtain ⟨c₀, hLoad0⟩ := ramLoad_exists
      (RAMSnapshot.empty (Computational.Proofs.WordRAM.Link.NativePhaseReloc.linkRegs rChain (r_B + 1)))
      (BitCodec.encode x) hF1 hF2
    obtain ⟨cR₀, hLoadR0⟩ := ramLoad_exists (RAMSnapshot.empty R.r) (BitCodec.encode x) hF1 hF2
    obtain ⟨hpcR0, htR0, hqR0, hRegsR0, _, _⟩ := ramLoad_props hLoadR0
    obtain ⟨c_init, eBoot, hpcI, hInvI, hCap0I, hCap1I, hCap2I, hFuelI, hRem0I, hRem1I, hPhI,
      hStgI, hRegsRI, hRegsBI, hMemRI, hMem4I, _, htI⟩ :=
      hmBoot_exec (spec := MPrimGA ℓ Pt + C) (maxTime := T_out) P.G le_rfl
        (lt_of_le_of_lt (by dsimp only [Q_L]; omega) hQLFit)
        (lt_of_le_of_lt (by dsimp only [Q_L]; omega) hQLFit)
        (lt_of_le_of_lt (by dsimp only [Q_L]; omega) hQLFit)
        hFuelFit (lt_of_le_of_lt (Nat.min_le_right _ _) hFuelFit)
        (lt_of_le_of_lt (Nat.min_le_right _ _) hFuelFit) hWFx hLoad0 hLoadR0
        (by dsimp only [P] at hTimeTot ⊢; omega)
    have hHaltsInit : ramRunHaltsAt (primSpec + C) w R.initP R.tInit qInit bankSize
        (ansBudgetSum primAnsBudget ansC) (fun s => ∀ a ∈ s, a < bankSize)
        (fun _ σ => Inv_loop b.q_total (keyIndKindCounts b) σ ∧ ∀ a ∈ σ.touched, a < bankSize)
        R.tInit cR₀ := by
      refine np_ramRunHaltsAt_iff.2 (np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR0 (fun _ _ hp => hp.2) fun o ho => ?_)
      obtain ⟨out, c', rfl, ht', hq', _, hT', _, hLoop'⟩ :=
        hChainH x (by rw [hWireIn]; omega) o (by rw [hWireIn]; exact ho)
      exact ⟨out, c', rfl, ht', hq', hLoop', hT'⟩
    refine ⟨c₀, c_init, cR₀, hLoad0, hLoadR0, eBoot, hHaltsInit,
      ramLoad_fits_data hLoadR0 ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩,
      by rw [hpcI, hpcR0]; rfl, hInvI, hCap0I, hCap1I, hCap2I, hFuelI, hRem0I, hRem1I, hPhI, hStgI,
      fun i => by rw [hRegsR0]; exact hRegsRI i,
      fun j => by rw [hRegsB0]; exact hRegsBI j, hMemRI,
      fun a ha => (hMem4I a ha).trans (hMemB0 a ha),
      by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]
         change c_init.time ≤ 10 * (inWords + 1) + 22 at htI
         clear * - htI hTimeTot; omega⟩
  -- Shared `initExit → advBasePC` transition producing `HMLoopRel`
  have hInitToAdv : ∀ (c_init c_ix : HMCfg r_B) (cR1 : RAMCfg R.r),
      c_init.data.regs regKiFuel = b.q_total →
      c_init.data.regs regKiRem0 = keyIndKindCounts b 0 →
      c_init.data.regs regKiRem1 = keyIndKindCounts b 1 →
      (∀ j : Fin r_B, c_init.data.regs (embA1 j) = c_B0.data.regs j) →
      (∀ a < 4 * bankSz w, c_init.data.mem a = c_B0.data.mem a) →
      Inv_loop b.q_total (keyIndKindCounts b) ⟨cR1.data, cR1.touched⟩ →
      RAMDataFits w cR1.data → c_ix.pc = P.layout.initExitPC →
      HMGlobalInv w bankSize Q_L c_ix → c_ix.data.regs regStage = hmStageBase w →
      (∀ i : Fin R.r, c_ix.data.regs (fR (embHM hr₀ i)) = cR1.data.regs i) →
      (∀ a < bankSize, c_ix.data.mem (hmBankBase w + a) = cR1.data.mem a) →
      (∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
        c_ix.data.mem a = c_init.data.mem a) →
      (∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
        c_ix.data.regs rg = c_init.data.regs rg) →
      c_ix.time + 2 + (T_B + (b.q_total + cAdvK) * 512 + b.q_total * (64 * n_ki + 21 * maxAns + 200) +
        P.remR b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) +
        (12 * R.tFin + 96 * qFin + bankSize + 32 * n_ki + 100)) ≤ T_out →
      ∃ c_adv0 : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w P.prog T_out c_ix =
          ramExec (spec := MPrimGA ℓ Pt + C) w P.prog T_out c_adv0 ∧
        HMLoopRel (ℓ := ℓ) (Pt := Pt) P Inv_loop T_B c_B0 c_adv0 ⟨cR1.data, cR1.touched⟩ ∧
        c_adv0.data.regs regKiFuel = b.q_total ∧
        c_adv0.data.regs regKiRem0 = keyIndKindCounts b 0 ∧
        c_adv0.data.regs regKiRem1 = keyIndKindCounts b 1 ∧
        ![c_adv0.data.regs regKiRem0, c_adv0.data.regs regKiRem1] = keyIndKindCounts b ∧
        c_adv0.data.regs regCap0 = c_ix.data.regs regCap0 ∧
        c_adv0.data.regs regCap1 = c_ix.data.regs regCap1 ∧
        c_adv0.data.regs regCap2 = c_ix.data.regs regCap2 := by
    intro c_init c_ix cR1 hFuelI hRem0I hRem1I hRegsBI hMem4I hInvL0 hFitR1 hpcIx hInvIx hStgIx
      hRegsRIx hMemRIx hMem4Ix hFrIx htIx
    obtain ⟨c_adv0, eIx, hpcAdv0, hMemAdv0, hqAdv0, hTcAdv0, htAdv0, hPhAdv0, hFrAdv0⟩ :=
      hmInitExit_exec (ℓ := ℓ) (Pt := Pt) (C := C) P c_ix hpcIx hInvIx.hO (by dsimp only [P] at htIx ⊢; omega)
    have hFuelA0 : c_adv0.data.regs regKiFuel = b.q_total :=
      (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hFuelI)
    have hRem0A0 : c_adv0.data.regs regKiRem0 = keyIndKindCounts b 0 :=
      (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hRem0I)
    have hRem1A0 : c_adv0.data.regs regKiRem1 = keyIndKindCounts b 1 :=
      (hFrAdv0 _ hm_ne).trans ((hFrIx _ hm_nm hm_ne_emb).trans hRem1I)
    have hRemVecA0 : ![c_adv0.data.regs regKiRem0, c_adv0.data.regs regKiRem1] = keyIndKindCounts b := by
      funext j; fin_cases j <;> simp [hRem0A0, hRem1A0]
    refine ⟨c_adv0, eIx,
      { hH := hRunB, hC := hCanonB, hFitB := hFitB0, hFitS := hFitR1
        hInvL := by rw [hFuelA0, hRemVecA0]; exact hInvL0
        hpcL := by rw [hpcAdv0, hpcB0, Nat.add_zero]
        hInv := hInvIx.of_pres (fun rg hrg => hFrAdv0 rg (by
            simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
            rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hm_ne))
          (hMemAdv0 ▸ hInvIx.hMemFit) (hTcAdv0 ▸ hInvIx.hTouched) hqAdv0
        hStg := (hFrAdv0 _ hm_ne).trans hStgIx, hPh := hPhAdv0
        hRegsB := fun j => by have := j.isLt; rw [hFrAdv0 _ hm_ne, hFrIx _ hm_nm hm_ne_emb, hRegsBI j]
        hMemB := fun a ha4 => by rw [hMemAdv0, hMem4Ix a (Or.inl ha4), hMem4I a ha4]
        hRegsR := fun i => by have := i.isLt; have := P.hr₀; rw [hFrAdv0 _ hm_ne, hRegsRIx i]
        hMemR := fun a ha => by rw [hMemAdv0, hMemRIx a ha]
        hTime := by
          dsimp only [HMLoopParams.budget, HMLoopParams.remR, HMLoopParams.maxAns]
          rw [hFuelA0, hRem0A0, hRem1A0, htB0, hqB0, Nat.sub_zero, Nat.sub_zero]
          dsimp only [P, HMLoopParams.remR, maxAns] at htIx ⊢; omega },
      hFuelA0, hRem0A0, hRem1A0, hRemVecA0, hFrAdv0 _ hm_ne, hFrAdv0 _ hm_ne, hFrAdv0 _ hm_ne⟩
  let g_nat : In → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Bool := fun x =>
    evalOracleRAM (spec := MPrimGA ℓ Pt + C) w RAMMacros.none P.prog false T_out x
  let X_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
    evalOracleRAM (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B dOut_B T_B ()
  have hQBound : ∀ (idx : Fin 3) (x : In),
      IsQueryBoundP (g_nat x) (fun q => liftPred (clsPredThreeLeft idx) q = true)
        ((![qPrimEff + cAdvK, cAdvK, qChalEff] : Fin 3 → ℕ) idx) := fun idx x =>
    hndlMPrim1Prog_queryBound (ℓ := ℓ) (Pt := Pt) (C := C) (r_B := r_B)
      w bankSize inWords maxAns qPrimEff cAdvK qChalEff b.q_total
      (keyIndKindCounts b 0) (keyIndKindCounts b 1) T_out (by have := hWin.1; omega) R hr₀ p_B idx false x
  refine ⟨g_B_fn (), X_B, g_nat, hEqB, hSimB,
    ⟨8 * bankSz w, _, P.prog, false, hBitsL, fun x hx => ⟨?_, rfl⟩⟩,
    fun x => (isQueryBoundP_mono_pred _ (fun q hq => by
        rcases q with _ | ((_ | _) | _) <;> first | exact Bool.noConfusion hq | rfl)
      (hQBound 0 x)).mono (by dsimp only [qPrimEff, Matrix.cons_val_zero]; omega),
    fun x => isQueryBoundP_mono_pred _ (fun q hq => by
        rcases q with _ | ((_ | _) | _) <;> first | exact Bool.noConfusion hq | rfl)
      (hQBound 1 x),
    fun x => (isQueryBoundP_mono_pred _ (fun q hq => by
        rcases q with _ | ((_ | _) | _) <;> first | exact Bool.noConfusion hq | rfl)
      (hQBound 2 x)).mono (by change min qChalR (min T_unif T_split) ≤ qChalR; exact Nat.min_le_left _ _),
    fun x hHonX hx => ?_⟩
  · -- TargetRAMWithin halting at `x`
    obtain ⟨c₀, c_init, cR₀, hLoad0, _, eBoot, hHaltsInit, hFitR0, hpcI, hInvI, _, _, _, hFuelI,
      hRem0I, hRem1I, hPhI, hStgI, hRegsRI, hRegsBI, hMemRI, hMem4I, htBoot⟩ := hBootInit x hx
    have hExecHalt : ∀ o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
        (ramExec (spec := MPrimGA ℓ Pt + C) w P.prog T_out c₀),
        ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_out ∧
          c_end.queries ≤ (qPrimR + cAdvK) + cAdvK + qChalR ∧
          (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧
          ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) := by
      rw [eBoot]
      have hTimeLe : ∀ o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
          (ramExec (spec := MPrimGA ℓ Pt + C) w P.prog T_out c_init),
          ∀ out c_end, o = some (out, c_end) → c_end.time ≤ T_out := fun o ho out c_end hEq => by
        subst hEq; have hS := supportAnsAt_subset_support _ _ ho
        rw [← ramRunWithin_eq_ramExec w P.prog T_out T_out c_init (by omega)] at hS
        exact ramRunWithin_halt_time_le hS
      intro o ho
      suffices hNoT : ∃ out c_end, o = some (out, c_end) ∧ c_end.queries ≤ Q_L ∧
          (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧ ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) by
        obtain ⟨out, c_end, hEq, hq, hTc, hDec⟩ := hNoT
        exact ⟨out, c_end, hEq, hTimeLe o ho out c_end hEq,
          Nat.le_trans hq (by dsimp only [Q_L, qPrimEff, qChalEff]; omega), hTc, hDec⟩
      refine hmRPhase_halts (R := R) (T₀ := R.tInit) (Q₀ := qInit) (maxTime := T_out) P.G (0 : Fin 3) hQCntI _
        (fun res => ∃ out c_end, res = some (out, c_end) ∧ c_end.queries ≤ Q_L ∧
          (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧ ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (fun c_end hq hTc => ⟨[false], c_end, rfl, hq, hTc, false, [], rfl⟩)
        R.tInit cR₀ c_init hHaltsInit hFitR0 hpcI hInvI hStgI hPhI hRegsRI hMemRI (by omega) ?_ o ho
      intro _ cR1 c_ix ⟨hInvL0, _⟩ hFitR1 hpcIx hInvIx hStgIx _ _ _ _ hRegsRIx hMemRIx hMem4Ix hFrIx htIx
      obtain ⟨c_adv0, eIx, rel0, _, _, _, _, _, _, _⟩ :=
        hInitToAdv c_init c_ix cR1 hFuelI hRem0I hRem1I hRegsBI hMem4I hInvL0 hFitR1 hpcIx hInvIx
          hStgIx hRegsRIx hMemRIx hMem4Ix hFrIx (by omega)
      rw [eIx]
      exact advLoop_halts (ℓ := ℓ) (Pt := Pt) P ctx
        (fun res => ∃ out c_end, res = some (out, c_end) ∧ c_end.queries ≤ Q_L ∧
          (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧ ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (fun c_end hq hTc => ⟨[false], c_end, rfl, hq, hTc, false, [], rfl⟩)
        (fun out c_end hq hTc hDec => ⟨out, c_end, rfl, hq, hTc, hDec⟩) T_B c_B0 c_adv0 ⟨cR1.data, cR1.touched⟩ rel0
    obtain ⟨c₀', hL', hR'⟩ := ramPhaseHaltsStepAt_of_ramExec hNE_Out hLoad0 (S := 8 * bankSz w)
      (Q := (qPrimR + cAdvK) + cAdvK + qChalR)
      (post := fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) hExecHalt
    exact ⟨c₀', hL', ramRunHaltsAt_weaken_memOK (fun _ _ => trivial) hR'⟩
  · -- Honest observational equivalence at `x`
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    let H_in := MPrimKeyIndInHonest ℓ Pt S b MP
    obtain ⟨c₀, c_init, cR₀, hLoad0, hLoadR0, eBoot, hHaltsInit, hFitR0, hpcI, hInvI, hCap0I, hCap1I,
      hCap2I, hFuelI, hRem0I, hRem1I, hPhI, hStgI, hRegsRI, hRegsBI, hMemRI, hMem4I, htBoot⟩ := hBootInit x hx
    have hXBEq : X_B = hmFB dOut_B <$> ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B T_B c_B0 := by
      dsimp only [X_B]
      rw [evalOracleRAM_eq_map_ramExec hLoadB0, ← ramRunWithin_eq_ramExec w p_B T_B T_B c_B0 (by omega)]
    have hGnatEq : simulateQ (restrictHonest H) (g_nat x) =
        hmFOut false <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w P.prog T_out c₀) := by
      dsimp only [g_nat]
      rw [evalOracleRAM_eq_map_ramExec hLoad0, simulateQ_map]; congr 1; funext o; cases o <;> rfl
    have hAdvBnd : AdvGameBounded ws.game b.q_total (keyIndKindCounts b) n_ki B.1.run := by
      rw [hGameEq]; exact keyIndBoundedAdv_advGameBounded B hFitB
    have hSimHInEq : simulateQ (restrictHonest H_in) X_B = simulateQ (restrictHonest H_in) (g_B_fn ()) :=
      restrictHonest_eq_of_eqOnAnsAt mprimKeyIndInHonest_shortAnsAt hEqB
    have hQF : IsQueryBoundP (simulateQ (restrictHonest H_in)
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B T_B c_B0))
        (fun q => q matches .inr (.inr _)) b.q_total := by
      have h1 := isQueryBoundP_restrictHonest_inHonest_of_simMPrimAdv (S := S) (b := b) (MP := MP)
        (fun q => q.isRight) (fun _ => by simp) (g_B_fn ()) (hSimB ▸ hAdvBnd.1)
      rw [← hSimHInEq, hXBEq, simulateQ_map, isQueryBoundP_map_iff] at h1
      exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) h1
    have hQRK : ∀ k : Fin 2, IsQueryBoundP (simulateQ (restrictHonest H_in)
        (ramRunWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B T_B T_B c_B0))
        (fun q => (match q with | .inr (.inr kq) => decide (keyIndQueryKind kq = k) | _ => false) = true)
        (keyIndKindCounts b k) := fun k => by
      have h1 := isQueryBoundP_restrictHonest_inHonest_of_simMPrimAdv (S := S) (b := b) (MP := MP)
        (isGameKind ws.game k.val) (fun _ => by simp [isGameKind]) (g_B_fn ()) (hSimB ▸ hAdvBnd.2.1 k)
      rw [← hSimHInEq, hXBEq, simulateQ_map, isQueryBoundP_map_iff] at h1
      refine isQueryBoundP_mono_pred _ (fun q hq => ?_) h1
      rcases q with _ | (_ | kq)
      · simp at hq
      · simp at hq
      · simp only [isGameKind, hGameEq, keyIndGame, decide_eq_true_eq] at hq ⊢; exact congrArg Fin.val hq
    have hCongrG : simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total) =
        simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws (g_B_fn ()) x b.q_total) :=
      mprimEval1Hndl_honest_congr_adv MP hPrimHon R w n_ki b.q_total (keyIndKindCounts b)
        (hndlKeyIndAnsBudget S b 0) ws (by rw [hGameEq]; rfl) (by rw [hGameEq]; rfl)
        hRes.honestResp hEqB (hSimB ▸ hAdvBnd) hHonX
    have hKindSum2 : R.tInit + (keyIndKindCounts b 0 * (R.tStepK.getD 0 0 + ramKindIO w n_ki) +
        keyIndKindCounts b 1 * (R.tStepK.getD 1 0 + ramKindIO w n_ki)) + R.tFin ≤ T_split := by
      simpa [Fin.sum_univ_two] using hKindSum
    have hKerCap : ∀ (idx : Fin 2) (qB : ℕ), qB = (![qChalR, qPrimR] : Fin 2 → ℕ) idx →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + C) (ansBudgetSum primAnsBudget ansC))
          (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (g_B_fn ())) x b.q_total))
          (fun q => liftChalPred (W := specAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC))
            (chalPreds idx) q = true) (min qB (min T_unif T_split)) := fun idx qB hqB => by
      subst hqB
      by_cases hLe : (![qChalR, qPrimR] : Fin 2 → ℕ) idx ≤ min T_unif T_split
      · rw [min_eq_left hLe]
        have h := hRes.queryCaps x hHonX (by rw [hWireIn]; omega) B.1.run hAdvBnd B.2 idx
        rwa [hSimB] at h
      · rw [min_eq_right (le_of_not_ge hLe)]
        have h := isQueryBoundP_evalKernel_min_fuel_l1 (S := S) (b := b) (w := w) (n_ki := n_ki)
          ansC (chalPreds idx) ws hGameEq R hTimeU htStepKLen hKindSum2 B.1.run hAdvBnd x
        rwa [hSimB] at h
    have hQB0_top : IsQueryBoundP (simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total))
        (fun q => q matches .inr (.inl (.inl _))) (qPrimEff + cAdvK) := by
      rw [hCongrG]
      have h1 := isQueryBoundP_mprimEval1Hndl_prim_or_chal MP ansC honestChal R w ws (g_B_fn ())
        x b.q_total qPrimEff cAdvK (chalPreds 1) true (fun h => by cases h)
        (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hGB_mp)
        (hKerCap 1 qPrimR rfl)
      exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((pq | _) | _) <;> simp [hPred1] at hq ⊢) h1
    have hQB1_top : IsQueryBoundP (simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total))
        (fun q => q matches .inr (.inl (.inr _))) cAdvK := by
      rw [hCongrG]
      have h1 := isQueryBoundP_restrictHonest_of (H := H) (m := cAdvK)
        (fun q => match q with | .inr (.inl (.inr _)) => true | _ => false)
        (mprimEval1Hndl ℓ Pt R w ws (g_B_fn ()) x b.q_total)
        (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> simp at hq ⊢)
          (isQueryBoundP_mprimEval1Hndl_sess R w ws (g_B_fn ()) x b.q_total cAdvK
            (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hGB_mp)))
      exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> simp at hq ⊢) h1
    have hQB2_top : IsQueryBoundP (simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total))
        (fun q => q matches .inr (.inr _)) qChalEff := by
      rw [hCongrG]
      have h1 := isQueryBoundP_mprimEval1Hndl_prim_or_chal MP ansC honestChal R w ws (g_B_fn ())
        x b.q_total qChalEff cAdvK (chalPreds 0) false (fun _ pq => hPred0 (.inl pq))
        (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hGB_mp)
        (hKerCap 0 qChalR rfl)
      exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | cq) <;> simp [hPred0] at hq ⊢) (h1.mono (by simp))
    let loopCont : RAMSnapshot R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) Bool := fun snap =>
      mprimHandleLoopHndl ℓ Pt (C := C) w R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut X_B b.q_total snap >>= fun p₁ =>
        simulateQ (embedChalHndl ℓ Pt C) (evalRAMPhase (spec := primSpec + C) w RAMMacros.none
          R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1)) >>= fun p₂ => pure (ws.cOut.decodeOut p₂.1)
    have hTopEq : simulateQ (restrictHonest H) (mprimEval1Hndl ℓ Pt R w ws X_B x b.q_total) =
        simulateQ (restrictHonest H)
          (simulateQ (embedChalHndl ℓ Pt C)
            (ramRunWithin (spec := primSpec + C) w RAMMacros.none R.initP R.tInit R.tInit cR₀) >>=
            fun res => match res with | some (_, cR') => loopCont ⟨cR'.data, cR'.touched⟩ | none => loopCont (RAMSnapshot.empty R.r)) := by
      unfold mprimEval1Hndl; rw [hWireIn, evalRAMPhase_eq_map_ramRunWithin hLoadR0, simulateQ_map, bind_map_left]
      congr 2; funext o; cases o <;> rfl
    rw [hGnatEq, eBoot]; rw [hTopEq] at hQB0_top hQB1_top hQB2_top ⊢
    refine hmRPhase_obs (ansC := ansC) (honestChal := honestChal) (R := R) (T₀ := R.tInit)
      (Q₀ := qInit) (maxTime := T_out) MP P.G (0 : Fin 3) hQCntI _
      (hmFOut false) (fun _ cR' => loopCont ⟨cR'.data, cR'.touched⟩) (loopCont (RAMSnapshot.empty R.r))
      R.tInit cR₀ c_init hHaltsInit hFitR0 hpcI hInvI hStgI hPhI hRegsRI hMemRI (by omega)
      (by rw [hCap0I]; exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB0_top)
      (by rw [hCap1I]; exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB1_top)
      (by rw [hCap2I]; exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> exact hq) hQB2_top) ?_
    intro out₀ cR1 c_ix ⟨hInvL0, _⟩ hMemS0 hFitR1 hpcIx hInvIx hStgIx _ _ _ _ hRegsRIx hMemRIx
      hMem4Ix hFrIx htIx hQB0Ix hQB1Ix hQB2Ix
    have hInvHon0 : Inv_hon b.q_total (keyIndKindCounts b) ⟨cR1.data, cR1.touched⟩ := by
      refine hRes.honestResp x hHonX (out₀, ⟨cR1.data, cR1.touched⟩) ?_
      rw [hWireIn, evalRAMPhase_eq_map_ramRunWithin hLoadR0]
      refine support_embedChalHndl_restrictHonest_l1 (ansC := ansC) hPrimHon _ ?_
      rw [simulateQ_map, simulateQ_map, support_map, Set.mem_image]
      exact ⟨some (out₀, cR1), hMemS0, rfl⟩
    obtain ⟨c_adv0, eIx, rel0, hFuelA0, hRem0A0, hRem1A0, hRemVecA0, hC0A0, hC1A0, hC2A0⟩ :=
      hInitToAdv c_init c_ix cR1 hFuelI hRem0I hRem1I hRegsBI hMem4I hInvL0 hFitR1 hpcIx hInvIx
        hStgIx hRegsRIx hMemRIx hMem4Ix hFrIx (by omega)
    dsimp only [loopCont] at hQB0Ix hQB1Ix hQB2Ix ⊢
    change hmFOut false <$> simulateQ (restrictHonest H) (ramExec w P.prog T_out c_ix) = _
    rw [eIx]; rw [hXBEq, ← hFuelA0] at hQB0Ix hQB1Ix hQB2Ix ⊢
    exact advLoop_obs (ℓ := ℓ) (Pt := Pt) P ctx dOut_B false hPrimHon (by rw [hGameEq]; rfl)
      hWireAOut hWireOut Inv_hon (fun _ _ _ kq hIH hPos hLen p' hp' => by
        have hK : ws.game.kind kq = (keyIndQueryKind kq).val := by rw [hGameEq]; rfl
        have hEnc : ws.game.encQ kq = BitCodec.encode kq := by rw [hGameEq]; rfl
        obtain ⟨_, hLenLe, hNext⟩ := hIH kq (keyIndQueryKind kq) hK hPos (by rw [hEnc]; exact hLen) p' (by rw [hEnc]; exact hp')
        exact ⟨hLenLe, hNext⟩) T_B c_B0 c_adv0 ⟨cR1.data, cR1.touched⟩ rel0
      ⟨by rw [hFuelA0, hRemVecA0]; exact hInvHon0,
       by rw [hFuelA0]; exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> exact hq) hQF,
       by rw [hRem0A0]; exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> exact hq) (hQRK 0),
       by rw [hRem1A0]; exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> exact hq) (hQRK 1),
       hC0A0.symm ▸ hQB0Ix, hC1A0.symm ▸ hQB1Ix, hC2A0.symm ▸ hQB2Ix⟩


/-- **Concrete `KemIndCca` `MPrim` Word-RAM linker (`hndlLink1MPrim_kemCca`).** -/
theorem hndlLink1MPrim_kemCca {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {D_tight : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget}
    {w n_ki nIO T_B D_B cAdvK q_dec q_prim : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hDB : Fits w D_B)
    (hnKiMin : ramWireMin ≤ n_ki) (hnKiIO : n_ki ≤ nIO)
    (hnAnsIO : hndlKeyIndAnsBound S b 0 ≤ nIO) (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total)
    (R_cca : OracleRAMTransducer) (hCert : HndlMPrimCert1 D_tight R_cca)
    (hQCnt : countQuery R_cca.initP + countQuery R_cca.handleP + countQuery R_cca.finishP ≤ 256)
    (hRes : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget KemCcaInHonest KemCcaAnsHonest kemCcaChalPreds ![q_dec, q_prim]
      (hndlKemCcaWire (keyIndGame S)) R_cca (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hB : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T_B D_B b cAdvK B.1.run) :
    KemIndCca MP.P (kemCcaAdvOf w R_cca (keyIndGame S) B.1.run b.q_total q_dec q_prim) ≤
      InSecKemIndCcaMPrim ℓ Pt MP w (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        (pqxdhDescH D_tight D_B) q_dec (q_prim + cAdvK) cAdvK := by
  have hRes' : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      (ansBudgetSum primAnsBudget kemCcaAnsBudget) KemCcaInHonest KemCcaAnsHonest kemCcaChalPreds
      ![q_dec, q_prim] (hndlKemCcaWire (keyIndGame S)) R_cca (KeyIndAdvOK S b) := by
    rwa [← pqChalAnsBudget_eq_kemCca]
  obtain ⟨g_B, X_B, g_nat, hEqB, hSimB, hTarget, hQPrim, hQSess, hQChal, hObs⟩ :=
    hndlLink1MPrim_core (ℓ := ℓ) (Pt := Pt) (C := kemCcaSpec) (n_in := ramWireMin)
      hWin hDB le_rfl hnKiMin hnKiIO hnAnsIO hIOLt hBank16 hcAdvK hFuelFit
      (fun _ _ ha => ⟨MP.P, hP, hSpqr, ha⟩)
      (Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_sum
        Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_primSpec
        Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.shortAnsNonemptyAt_kemCcaSpec)
      (mprimKemCca_shortAns_nonempty hPt MP hP hSpqr)
      (fun q => by cases q <;> rfl) (fun q => by cases q <;> rfl)
      (hndlKemCcaWire (keyIndGame S)) rfl rfl rfl rfl rfl R_cca hCert hQCnt hRes' B hB
  let ccaNat : KemIndCcaAdv :=
    { run := fun pk ct ss => simulateQ (routeMPrimToKemCca ℓ Pt MP.sP) (g_nat (pk, ct, ss))
      q_dec := q_dec
      q_prim := q_prim + cAdvK }
  have hAdvLe : KemIndCca MP.P (kemCcaAdvOf w R_cca (keyIndGame S) B.1.run b.q_total q_dec q_prim) ≤
      KemIndCca MP.P ccaNat :=
    kemIndCca_adv_le_of_mprimEval1Hndl ℓ Pt hPt hP hSpqr (hnKiMin.trans hnKiIO) B hB.2 hEqB hSimB
      hRes (fun _ _ _ _ => rfl) hObs
  have hBnd : ccaNat.Bounded ∧ ccaNat.q_dec ≤ q_dec ∧ ccaNat.q_prim ≤ q_prim + cAdvK :=
    ⟨⟨fun pk ct ss => isQueryBoundP_routeMPrimToChal_chal_of MP.sP (g_nat (pk, ct, ss)) (hQChal (pk, ct, ss)),
      fun pk ct ss => isQueryBoundP_routeMPrimToChal_prim_of MP.sP (g_nat (pk, ct, ss)) (hQPrim (pk, ct, ss))⟩,
     le_rfl, le_rfl⟩
  have hTargetEq : TargetRAMWithin (MPrimGA ℓ Pt + kemCcaSpec) w ramWireMin
      (ansBudgetSum (mprimAnsBudget ℓ) kemCcaAnsBudget)
      (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
      (ccaNat.q_dec + ccaNat.q_prim + cAdvK) (pqxdhDescH D_tight D_B) g_nat := by
    have hQEq : ccaNat.q_dec + ccaNat.q_prim + cAdvK = (q_prim + cAdvK) + cAdvK + q_dec := by
      dsimp only [ccaNat]; omega
    rw [hQEq]; exact hTarget
  exact hAdvLe.trans (le_inSecKemIndCcaMPrim ℓ Pt hBnd
    ⟨g_nat, fun x => isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> simp at hq ⊢) (hQSess x),
      hTargetEq, fun _ _ _ _ => rfl⟩)

/-- **Concrete `HkdfPrf` `MPrim` Word-RAM linker (`hndlLink1MPrim_hkdfPrf`).** -/
theorem hndlLink1MPrim_hkdfPrf {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {D_tight : ℕ} {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget}
    {w n_ki nIO T_B D_B cAdvK q_prf q_prim : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hDB : Fits w D_B)
    (hnKiMin : ramWireMin ≤ n_ki) (hnKiIO : n_ki ≤ nIO)
    (hnAnsIO : hndlKeyIndAnsBound S b 0 ≤ nIO) (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total)
    (R_prf : OracleRAMTransducer) (hCert : HndlMPrimCert1 D_tight R_prf)
    (hQCnt : countQuery R_prf.initP + countQuery R_prf.handleP + countQuery R_prf.finishP ≤ 256)
    (hRes : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget UnitInHonest HkdfPrfAnsHonest hkdfPrfChalPreds ![q_prf, q_prim]
      (hndlHkdfPrfWire (keyIndGame S)) R_prf (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hB : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T_B D_B b cAdvK B.1.run) :
    HkdfPrf MP.P (hkdfPrfAdvOf w R_prf (keyIndGame S) B.1.run b.q_total q_prf q_prim) ≤
      InSecHkdfPrfMPrim ℓ Pt MP w (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        (pqxdhDescH D_tight D_B) q_prf (q_prim + cAdvK) cAdvK := by
  have hRes' : HndlRes1 S b w n_ki (hndlKeyIndAnsBudget S b 0) nIO b.q_ro (keyIndKindCounts b)
      (ansBudgetSum primAnsBudget hkdfPrfAnsBudget) (fun _ => True) HkdfPrfAnsHonest hkdfPrfChalPreds
      ![q_prf, q_prim] (hndlHkdfPrfWire (keyIndGame S)) R_prf (KeyIndAdvOK S b) := by
    rwa [← pqChalAnsBudget_eq_hkdfPrf]
  obtain ⟨g_B, X_B, g_nat, hEqB, hSimB, hTarget, hQPrim, hQSess, hQChal, hObs⟩ :=
    hndlLink1MPrim_core (ℓ := ℓ) (Pt := Pt) (C := hkdfPrfSpec) (n_in := 0)
      hWin hDB (Nat.zero_le _) hnKiMin hnKiIO hnAnsIO hIOLt hBank16 hcAdvK hFuelFit
      (fun _ _ ha => ⟨MP.P, hP, hSpqr, ha⟩)
      (Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_sum
        Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_primSpec
        Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.shortAnsNonemptyAt_hkdfPrfSpec)
      (mprimHkdfPrf_shortAns_nonempty hPt MP hP hSpqr)
      (fun q => by cases q <;> rfl) (fun q => by cases q <;> rfl)
      (hndlHkdfPrfWire (keyIndGame S)) rfl rfl rfl rfl rfl R_prf hCert hQCnt hRes' B hB
  let prfNat : HkdfPrfAdv :=
    { run := simulateQ (routeMPrimToHkdfPrf ℓ Pt MP.sP) (g_nat ())
      q_prf := q_prf
      q_prim := q_prim + cAdvK }
  have hAdvLe : HkdfPrf MP.P (hkdfPrfAdvOf w R_prf (keyIndGame S) B.1.run b.q_total q_prf q_prim) ≤
      HkdfPrf MP.P prfNat :=
    hkdfPrf_adv_le_of_mprimEval1Hndl ℓ Pt hPt hP hSpqr B hB.2 hEqB hSimB hRes rfl
      (hObs () trivial (by decide))
  have hBnd : prfNat.Bounded ∧ prfNat.q_prf ≤ q_prf ∧ prfNat.q_prim ≤ q_prim + cAdvK :=
    ⟨⟨isQueryBoundP_routeMPrimToChal_chal_of MP.sP (g_nat ()) (hQChal ()),
      isQueryBoundP_routeMPrimToChal_prim_of MP.sP (g_nat ()) (hQPrim ())⟩,
     le_rfl, le_rfl⟩
  have hTargetEq : TargetRAMWithin (MPrimGA ℓ Pt + hkdfPrfSpec) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) hkdfPrfAnsBudget)
      (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
      (prfNat.q_prf + prfNat.q_prim + cAdvK) (pqxdhDescH D_tight D_B) g_nat := by
    have hQEq : prfNat.q_prf + prfNat.q_prim + cAdvK = (q_prim + cAdvK) + cAdvK + q_prf := by
      dsimp only [prfNat]; omega
    rw [hQEq]; exact hTarget
  exact hAdvLe.trans (le_inSecHkdfPrfMPrim ℓ Pt hBnd
    ⟨g_nat, isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | _) <;> simp at hq ⊢) (hQSess ()),
      hTargetEq, rfl⟩)

end CoreAndConcreteLinkers

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrim
