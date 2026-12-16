/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg -- proof-setup: allow-public-import HMCfg, HMProg, HMReg, HndlMPrim1Layout, hndlMPrim1Prog appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs -- proof-setup: allow-public-import MPrimChalHonest, embedChalHndl appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Single-Stage HNDL `MPrim` Passthrough Linker: Gadget & Phase Execution (`HndlLink1MPrimExec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides the atomic execution lemmas and `R`-phase engines for `hndlMPrim1Prog`:

1. **Geometry & Global Invariant (§1):**
   `HMGeom`, `HMGlobalInv`, `hmAbort_exec`, `hmBoot_exec`, `hmDispatch3Left_exec`, and
   `hmAdvDisp_exec`.
2. **`R`-Query Handler, `hmHdlExit`, & `p_B` Handler Execution (§2):**
   `hmRQueryHandler_exec`, `hmHdlExit_exec`, `hmAdvQHandler_mprim_exec`, `hmAdvQHandler_ki_exec`,
   and `hmAdvHHandler_exec`.
3. **Relocated `R`-Phase Halting & Honest Simulation (§3):**
   `hmRPhase_halts` (worst-case halting along `supportAnsAt`, aborts halt cleanly) and
   `hmRPhase_obs` (exact `restrictHonest` simulation against `embedChalHndl ∘ evalRAMPhase`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg RAMData
  RAMMacros RAMProgram RAMSnapshot RAMStep RAMWordWindow ShortAnsAt ansBudgetSum packBits
  ramInstrPreCost ramLoad ramRunHaltsAt ramRunWithin ramStep ramStepWithin restrictAnsAt
  supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup keyIndSpec primSpec)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound hndlKeyIndAnsBudget)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget)
open _root_.SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux_exec ramExec
  ramExec_det_halt ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits concatPackToACode
  concatPackToACode_exec concatPackToACode_length exec_bin exec_branch_eq_false exec_branch_eq_true
  exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump exec_load fR linkRegs
  packBits_length packBits_mem_lt ramDataFits_ramStepWithin ramLoadAtBankCode
  ramLoadAtBankCode_exec ramLoadAtBankCode_length regALen regAOut regAPtr regBank regBankSz
  regCap0 regCap1 regCap2 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage
  regTmp1 regTmp2 regTmp3 regW regZero sysReg unpackWords_congr unpackWords_getElem
  unpackWords_length wordsFor_ge wordsFor_le_self wordsFor_mono wordsFor_succ writeWords_cons
  writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_jump straightData straightData_mem_of_no_store straightData_regs_of_not_mem
  straightTouched straightWrittenRegs)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (boolLoadAtBankCode boolLoadAtBankCode_exec
  boolLoadAtBankCode_length embA1 restrictHonest specHonest zeroMemBelow zeroWordsCode_exec
  zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel
  advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux compileAdvBodyAux_length
  compileAdvUnit compileHaltStubs_length compileQueryStubsAux_length copyMemRange copyWordsCode_exec
  copyWordsCode_length le_two_pow_advDispFuel unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff wordShiftLeft1Code wordShiftLeft1Code_exec wordShiftLeft1Code_length
  wordShiftRight1PackCode wordShiftRight1PackCode_exec wordShiftRight1PackCode_length)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz rChain)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 relocCallDisp2_exec relocCallUnit2
  relocCall2_step_classify)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (kiKindGuardCode
  kiKindGuardCode_exec kiKindGuardCode_length ki_phaseRet_exec regKiFuel regKiRem0 regKiRem1
  regKiSavePh)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At (hndlAnsCapFallbackCode
  hndlAnsCapFallback_spec)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs (MPrimChalHonest embedChalHndl
  mprimChalHonest_shortAnsAt)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg (HMCfg HMProg HMReg
  HndlMPrim1Layout decode_threeLeft_bits dispatch3Left embHM embHM_injective hmAbortCode
  hmAbortOutBase hmAdvHHandler hmAdvQHandler hmBankBase hmBootBody hmBootHeader hmDfltBase
  hmDispatchRet hmHdlExit hmPrimBufBase hmRQueryHandler hmStageBase hndlMPrim1Prog
  hndlMPrim1Prog_parts regBSaveOut regBSaveQL regBSaveRet regRCaller regSaveOL regSaveOP
  testBit_of_and_two_pow)

/-! ## §1. Register Helpers, Geometry, Global Invariant, & Core Gadgets -/

theorem hmReg_val_ne {r_B : ℕ} {a b : HMReg r_B} (h : a.val ≠ b.val) : a ≠ b :=
  fun hEq => h (congrArg Fin.val hEq)

theorem hm_embHM_val {r_B r₀ : ℕ} (hr₀ : r₀ ≤ 20) (i : Fin r₀) :
    (fR (r_A := r_B + 1) (embHM hr₀ i)).val = 22 + i.val := rfl

theorem hm_embA1_val {r_B : ℕ} (j : Fin r_B) :
    (embA1 (r_R := rChain) j).val = 2198 + j.val := rfl

/-- Cap register selected by an `R`-phase query (`regCap0` for `primSpec`, `regCap2` for `C`). -/
@[expose] def hmRQueryCapReg {ιC : Type} {C : OracleSpec ιC} {r_B : ℕ} :
    (primSpec + C).Domain → HMReg r_B
  | .inl _ => regCap0
  | .inr _ => regCap2

local macro "hm_ne" : term =>
  `(hmReg_val_ne (by
    simp only [sysReg, fR, regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, regCap1, regCap2, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh,
      regBSaveOut, regBSaveRet, regBSaveQL, regSaveOP, regSaveOL, regRCaller,
      hmRQueryCapReg, hm_embHM_val, hm_embA1_val, embHM, rChain, Fin.val_mk]
    first | decide | omega))

local macro "hm_nm" : term =>
  `(by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq, Fin.ext_iff,
      sysReg, fR, regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, regCap1, regCap2, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh,
      regBSaveOut, regBSaveRet, regBSaveQL, regSaveOP, regSaveOL, regRCaller,
      hmRQueryCapReg, hm_embHM_val, hm_embA1_val, embHM, rChain, Fin.val_mk]
    first | decide | omega)

local macro "hm_ne_emb" : term =>
  `(fun i => by have := i.isLt; exact hm_ne)

local macro "hm_sub_nm" h:ident : tactic =>
  `(tactic| (clear * - $h:ident;
             simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at $h:ident ⊢; tauto))

local macro "hm_sub_nm2" h1:ident h2:ident : tactic =>
  `(tactic| (clear * - $h1:ident $h2:ident;
             simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at $h1:ident ⊢; tauto))

local macro "hm_sval" : tactic =>
  `(tactic| (try dsimp only [straightData, RAMData.set]
             repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])))

section CoreGadgets

/-- Geometry bundle for `hndlMPrim1Prog`: 8 disjoint `bankSz w = 2 ^ (w - 4)` banks. -/
structure HMGeom (w bankSize inWords n_ki maxAns nIO Q_L : ℕ) : Prop where
  hw : RAMWordWindow w
  hBankGe : 2 ≤ bankSize
  hBank16 : 16 * bankSize < bankSz w
  hInWords : inWords + 1 ≤ bankSize
  hnLeIO : n_ki ≤ nIO
  hAnsLeIO : maxAns ≤ nIO
  hIOLt : 8 * nIO + 1024 < bankSz w
  hQLFit : Fits w Q_L

theorem HMGeom.hBankLt {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) :
    bankSize < bankSz w := by
  have := G.hBank16; omega

theorem HMGeom.fits_succ_of_wordsFor_le_bank {w bankSize inWords n_ki maxAns nIO Q_L len : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hWF : wordsFor w len ≤ bankSize) : Fits w (len + 1) := by
  have hLenLe : len ≤ w * wordsFor w len := by
    have hw0 : 0 < w := by have := G.hw.1; omega
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    have h1 := Nat.div_add_mod' (len + w - 1) w
    have h2 := Nat.mod_lt (len + w - 1) hw0
    rw [Nat.mul_comm]; omega
  have h1 : len ≤ 192 * bankSize := le_trans hLenLe (Nat.mul_le_mul G.hw.2 hWF)
  have h2 := G.hBank16
  have h3 : 16 * bankSz w = 2 ^ w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add,
      show 4 + (w - 4) = w by have := G.hw.1; omega]
  unfold Fits; omega

theorem HMGeom.pow16 {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) :
    16 * bankSz w = 2 ^ w := by
  unfold bankSz
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add,
    show 4 + (w - 4) = w by have := G.hw.1; omega]

theorem HMGeom.bankPos {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (_G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) :
    0 < bankSz w :=
  Nat.two_pow_pos (w - 4)

theorem HMGeom.fits_of_lt8 {w bankSize inWords n_ki maxAns nIO Q_L a : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) (ha : a < 8 * bankSz w) :
    Fits w a := by
  have := G.pow16; unfold Fits; omega

theorem HMGeom.hw0 {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) : 0 < w := by
  have := G.hw.1; omega

theorem HMGeom.hw2 {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) : 2 ≤ w := by
  have := G.hw.1; omega

theorem HMGeom.fits_of_lt64 {w bankSize inWords n_ki maxAns nIO Q_L a : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) (ha : a < 2 ^ 64) : Fits w a :=
  lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) G.hw.1)

/-- Global machine invariant maintained throughout `hndlMPrim1Prog`. -/
structure HMGlobalInv {r_B : ℕ} (w bankSize Q_L : ℕ) (c : HMCfg r_B) : Prop where
  hZ : c.data.regs regZero = 0
  hO : c.data.regs regOne = 1
  hW : c.data.regs regW = w
  hBank : c.data.regs regBank = hmBankBase w
  hBankSz : c.data.regs regBankSz = bankSize
  hMemFit : ∀ a < hmDfltBase w, c.data.mem a < 2 ^ w
  hTouched : ∀ a ∈ c.touched, a < 8 * bankSz w
  hCap0Fit : Fits w (c.data.regs regCap0)
  hCap1Fit : Fits w (c.data.regs regCap1)
  hCap2Fit : Fits w (c.data.regs regCap2)
  hFuelFit : Fits w (c.data.regs regKiFuel)
  hRem0Fit : Fits w (c.data.regs regKiRem0)
  hRem1Fit : Fits w (c.data.regs regKiRem1)
  hQSum : c.queries + c.data.regs regCap0 + c.data.regs regCap1 + c.data.regs regCap2 ≤ Q_L

/-- The 11 registers tracked by `HMGlobalInv`. -/
@[expose] def hmInvRegs {r_B : ℕ} : List (HMReg r_B) :=
  [regZero, regOne, regW, regBank, regBankSz, regCap0, regCap1, regCap2,
   regKiFuel, regKiRem0, regKiRem1]

/-- Variant of `HMGlobalInv.of_pres` allowing `regKiFuel`/`regKiRem0`/`regKiRem1` updates. -/
theorem HMGlobalInv.of_pres_ki {r_B w bankSize Q_L : ℕ} {c c' : HMCfg r_B}
    (hInv : HMGlobalInv w bankSize Q_L c)
    (hPres : ∀ rg : HMReg r_B, rg ∈ ([regZero, regOne, regW, regBank, regBankSz,
      regCap0, regCap1, regCap2] : List _) → c'.data.regs rg = c.data.regs rg)
    (hMemFit : ∀ a < hmDfltBase w, c'.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c'.touched, a < 8 * bankSz w) (hQ : c'.queries = c.queries)
    (hFuelFit : Fits w (c'.data.regs regKiFuel))
    (hRem0Fit : Fits w (c'.data.regs regKiRem0))
    (hRem1Fit : Fits w (c'.data.regs regKiRem1)) : HMGlobalInv w bankSize Q_L c' :=
  { hZ := (hPres _ (by simp)).trans hInv.hZ, hO := (hPres _ (by simp)).trans hInv.hO
    hW := (hPres _ (by simp)).trans hInv.hW, hBank := (hPres _ (by simp)).trans hInv.hBank
    hBankSz := (hPres _ (by simp)).trans hInv.hBankSz, hMemFit, hTouched
    hCap0Fit := by rw [hPres _ (by simp)]; exact hInv.hCap0Fit
    hCap1Fit := by rw [hPres _ (by simp)]; exact hInv.hCap1Fit
    hCap2Fit := by rw [hPres _ (by simp)]; exact hInv.hCap2Fit
    hFuelFit, hRem0Fit, hRem1Fit
    hQSum := by rw [hQ, hPres regCap0 (by simp), hPres regCap1 (by simp), hPres regCap2 (by simp)]; exact hInv.hQSum }

theorem HMGlobalInv.of_pres {r_B w bankSize Q_L : ℕ} {c c' : HMCfg r_B}
    (hInv : HMGlobalInv w bankSize Q_L c)
    (hPres : ∀ rg : HMReg r_B, rg ∈ hmInvRegs → c'.data.regs rg = c.data.regs rg)
    (hMemFit : ∀ a < hmDfltBase w, c'.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c'.touched, a < 8 * bankSz w)
    (hQ : c'.queries = c.queries) : HMGlobalInv w bankSize Q_L c' :=
  hInv.of_pres_ki
    (fun rg hrg => hPres rg (by simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg ⊢; tauto))
    hMemFit hTouched hQ
    (by rw [hPres _ (by simp [hmInvRegs])]; exact hInv.hFuelFit)
    (by rw [hPres _ (by simp [hmInvRegs])]; exact hInv.hRem0Fit)
    (by rw [hPres _ (by simp [hmInvRegs])]; exact hInv.hRem1Fit)

theorem HMGlobalInv.of_frame {r_B w bankSize Q_L : ℕ} {c c' : HMCfg r_B} {muts : List (HMReg r_B)}
    (hInv : HMGlobalInv w bankSize Q_L c)
    (hFr : ∀ rg, rg ∉ muts → c'.data.regs rg = c.data.regs rg)
    (hDisj : ∀ rg ∈ hmInvRegs, rg ∉ muts)
    (hMemFit : ∀ a < hmDfltBase w, c'.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c'.touched, a < 8 * bankSz w)
    (hQ : c'.queries = c.queries) : HMGlobalInv w bankSize Q_L c' :=
  hInv.of_pres (fun rg hrg => hFr rg (hDisj rg hrg)) hMemFit hTouched hQ

/-- Variant of `HMGlobalInv.of_pres` allowing cap & query count updates. -/
theorem HMGlobalInv.of_pres_caps {r_B w bankSize Q_L : ℕ} {c c' : HMCfg r_B}
    (hInv : HMGlobalInv w bankSize Q_L c)
    (hPres : ∀ rg : HMReg r_B, rg ∈ ([regZero, regOne, regW, regBank, regBankSz,
      regKiFuel, regKiRem0, regKiRem1] : List _) → c'.data.regs rg = c.data.regs rg)
    (hMemFit : ∀ a < hmDfltBase w, c'.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c'.touched, a < 8 * bankSz w)
    (hCap0Fit : Fits w (c'.data.regs regCap0))
    (hCap1Fit : Fits w (c'.data.regs regCap1))
    (hCap2Fit : Fits w (c'.data.regs regCap2))
    (hQSum : c'.queries + c'.data.regs regCap0 + c'.data.regs regCap1 + c'.data.regs regCap2 ≤ Q_L) :
    HMGlobalInv w bankSize Q_L c' :=
  { hZ := (hPres _ (by simp)).trans hInv.hZ, hO := (hPres _ (by simp)).trans hInv.hO
    hW := (hPres _ (by simp)).trans hInv.hW, hBank := (hPres _ (by simp)).trans hInv.hBank
    hBankSz := (hPres _ (by simp)).trans hInv.hBankSz, hMemFit, hTouched
    hCap0Fit, hCap1Fit, hCap2Fit
    hFuelFit := by rw [hPres _ (by simp)]; exact hInv.hFuelFit
    hRem0Fit := by rw [hPres _ (by simp)]; exact hInv.hRem0Fit
    hRem1Fit := by rw [hPres _ (by simp)]; exact hInv.hRem1Fit, hQSum }

theorem HMGlobalInv.of_eqData {r_B w bankSize Q_L : ℕ} {c c' : HMCfg r_B}
    (hInv : HMGlobalInv w bankSize Q_L c) (hD : c'.data = c.data)
    (hQ : c'.queries = c.queries) (hTc : c'.touched = c.touched) :
    HMGlobalInv w bankSize Q_L c' :=
  hInv.of_pres (fun _ _ => by rw [hD]) (hD ▸ hInv.hMemFit) (hTc ▸ hInv.hTouched) hQ

theorem hmInvRegs_ne_emb {r_B r₀ : ℕ} {hr₀ : r₀ ≤ 20} {rg : HMReg r_B} (hrg : rg ∈ hmInvRegs)
    (i : Fin r₀) : rg ≠ fR (embHM hr₀ i) := by
  simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hm_ne_emb i

end CoreGadgets

local macro "hm_inv_disj" : term =>
  `(fun rg hrg => by
    simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with h | h | h | h | h | h | h | h | h | h | h <;> (subst h; exact hm_nm))

local macro "hm_ki_disj" hrg:ident : tactic =>
  `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false] at $hrg:ident
    rcases $hrg:ident with h | h | h | h | h | h | h | h <;> (subst h; exact hm_nm)))

section CoreGadgets

/-- Helper: `writeWords` at `base + a` equals `writeWords` at `0` on shifted memory. -/
private theorem writeWords_shift (m : ℕ → ℕ) (base : ℕ) (ws : List ℕ) (a : ℕ) :
    writeWords m base ws (base + a) = writeWords (fun i => m (base + i)) 0 ws a := by
  by_cases hIn : a < ws.length
  · have h1 := writeWords_in m base ws a hIn
    have h2 := writeWords_in (fun i => m (base + i)) 0 ws a hIn
    simpa only [Nat.zero_add] using h1.trans h2.symm
  · rw [writeWords_out m base ws (base + a) (Or.inr (by omega)),
      writeWords_out (fun i => m (base + i)) 0 ws a (Or.inr (by omega))]

/-- Helper: `writeWords` lookup by absolute address `a ∈ [base, base + ws.length)`. -/
private theorem writeWords_at_in (m : ℕ → ℕ) (base : ℕ) (ws : List ℕ) (a : ℕ)
    (h1 : base ≤ a) (h2 : a < base + ws.length) :
    writeWords m base ws a = ws[a - base]'(by omega) := by
  have h := writeWords_in m base ws (a - base) (by omega)
  rwa [show base + (a - base) = a by omega] at h

private theorem memFitP_writeWords_packBits {w : ℕ} {P : ℕ → Prop} {m : ℕ → ℕ}
    (hm : ∀ a, P a → m a < 2 ^ w) (base : ℕ) (bs : List Bool) :
    ∀ a, P a → writeWords m base (packBits w bs) a < 2 ^ w := fun a ha => by
  by_cases h : base ≤ a ∧ a < base + (packBits w bs).length
  · rw [writeWords_at_in m base (packBits w bs) a h.1 h.2]; exact packBits_mem_lt bs (List.getElem_mem _)
  · rw [writeWords_out m base (packBits w bs) a (by omega)]; exact hm a ha

private theorem memFitP_writeWords_len_packBits {w : ℕ} {P : ℕ → Prop} {m : ℕ → ℕ}
    (hm : ∀ a, P a → m a < 2 ^ w) (base len : ℕ) (hLen : len < 2 ^ w) (bs : List Bool) :
    ∀ a, P a → writeWords m base (len :: packBits w bs) a < 2 ^ w := by
  rw [writeWords_cons]
  refine memFitP_writeWords_packBits (fun a ha => ?_) (base + 1) bs
  by_cases h : a = base
  · subst h; simpa using hLen
  · simp [Function.update_of_ne h, hm a ha]

theorem memFit_writeWords_packBits {w : ℕ} {m : ℕ → ℕ} (hm : ∀ a, m a < 2 ^ w)
    (base : ℕ) (bs : List Bool) : ∀ a, writeWords m base (packBits w bs) a < 2 ^ w :=
  fun a => memFitP_writeWords_packBits (P := fun _ => True) (fun x _ => hm x) base bs a trivial

theorem memFit_writeWords_len_packBits {w : ℕ} {m : ℕ → ℕ} (hm : ∀ a, m a < 2 ^ w)
    (base len : ℕ) (hLen : len < 2 ^ w) (bs : List Bool) :
    ∀ a, writeWords m base (len :: packBits w bs) a < 2 ^ w :=
  fun a => memFitP_writeWords_len_packBits (P := fun _ => True) (fun x _ => hm x) base len hLen bs a trivial

theorem memFitBelow_writeWords_packBits {w B : ℕ} {m : ℕ → ℕ} (hm : ∀ a < B, m a < 2 ^ w)
    (base : ℕ) (bs : List Bool) : ∀ a < B, writeWords m base (packBits w bs) a < 2 ^ w :=
  memFitP_writeWords_packBits (P := (· < B)) hm base bs

theorem memFitBelow_writeWords_len_packBits {w B : ℕ} {m : ℕ → ℕ} (hm : ∀ a < B, m a < 2 ^ w)
    (base len : ℕ) (hLen : len < 2 ^ w) (bs : List Bool) :
    ∀ a < B, writeWords m base (len :: packBits w bs) a < 2 ^ w :=
  memFitP_writeWords_len_packBits (P := (· < B)) hm base len hLen bs

private theorem hm_ramStepWithin_query_eq {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem)) :
    ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
          OracleComp (unifSpec + G) (G.Range gq)) >>= fun a =>
        let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
        let wL := packBits w b
        let cN : RAMCfg r_A :=
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen b.length,
              writeWords c_A.data.mem (c_A.data.regs outR) wL⟩
            time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wL.length) }
        if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
          if cN.time ≤ T_A then pure (.next cN) else pure .fault
        else pure .fault) := by
  have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
  unfold ramStepWithin ramStep
  simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
  split_ifs <;> simp_all [Finset.union_assoc]

/-- Helper: `ramExec` expansion at a single `.query` instruction. -/
theorem hm_ramExec_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime)
    (hFitQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramExec (spec := spec) w p maxTime c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
          OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a =>
        let b := BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')
        let wL := packBits w b
        let cN : RAMCfg r :=
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen b.length,
              writeWords c.data.mem (c.data.regs outR) wL⟩
            time := c.time + 1 + wordsFor w (c.data.regs len) + wL.length
            queries := c.queries + 1
            touched := c.touched ∪
              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
              Finset.Ico (c.data.regs outR) (c.data.regs outR + wL.length) }
        if Fits w b.length ∧ Fits w (c.data.regs outR + wL.length) then
          if cN.time ≤ maxTime then ramExec (spec := spec) w p maxTime cN else pure none
        else pure none) := by
  rw [ramExec_step w p maxTime c (by omega), hm_ramStepWithin_query_eq hp hPreT hFitQ hDec, bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
  dsimp only; split_ifs <;> simp

private theorem hmSet_idem {r : ℕ} (d : RAMData r) (rg : Fin r) (v1 v2 : ℕ) :
    (d.set rg v1).set rg v2 = d.set rg v2 := by
  dsimp only [RAMData.set]; congr 1; funext x; by_cases h : x = rg <;> simp [h]

private theorem hmLoadAnd1_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w maxTime pc0 : ℕ} {p : HMProg r_B}
    (hw : RAMWordWindow w) (c : HMCfg r_B) (hpc : c.pc = pc0)
    (hO : c.data.regs regOne = 1) (dst1 dst2 src : HMReg r_B) (hNe : dst1 ≠ regOne)
    (hp0 : p[pc0]? = some (.load dst1 src))
    (hp1 : p[pc0 + 1]? = some (.bin .and dst2 dst1 regOne))
    (hTime : c.time + 2 ≤ maxTime) :
    let d1 := c.data.set dst1 (c.data.mem (c.data.regs src))
    let c2 : HMCfg r_B := ⟨pc0 + 2, d1.set dst2 (c.data.mem (c.data.regs src) &&& 1),
      c.time + 2, c.queries, insert (c.data.regs src) c.touched⟩
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c2 := by
  dsimp only
  let c1 : HMCfg r_B := ⟨pc0 + 1, c.data.set dst1 (c.data.mem (c.data.regs src)),
    c.time + 1, c.queries, insert (c.data.regs src) c.touched⟩
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
    simpa [c1, hpc] using exec_load (spec := spec) c (hpc ▸ hp0) rfl rfl (by omega)
  have hFit : Fits w (c.data.mem (c.data.regs src) &&& 1) := by
    have h2 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw.1
    have hAnd : c.data.mem (c.data.regs src) &&& 1 ≤ 1 := Nat.and_le_right
    unfold Fits; omega
  have hEv : RAMBinOp.eval .and (c1.data.regs dst1) (c1.data.regs regOne) =
      c.data.mem (c.data.regs src) &&& 1 := by
    dsimp only [c1, RAMData.set, RAMBinOp.eval]
    rw [Function.update_self, Function.update_of_ne hNe.symm, hO]
  exact e0.trans (by simpa [c1] using exec_bin (spec := spec) c1 hp1 hEv hFit (by dsimp [c1]; omega))

/-- Abort stub (`hmAbortCode` at `abortPC = 35`): halts in `≤ 5` steps returning `[false]`. -/
theorem hmAbort_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L maxTime abortPC : ℕ}
    {p : HMProg r_B} (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hProg : ProgAt p abortPC (hmAbortCode w))
    (c : HMCfg r_B) (hpc : c.pc = abortPC) (hInv : HMGlobalInv w bankSize Q_L c)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c_end : HMCfg r_B,
      ramExec (spec := spec) w p maxTime c = pure (some ([false], c_end)) ∧
      c_end.time ≤ c.time + 5 ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧
      BitCodec.decode (α := Bool) [false] = some (false, []) := by
  have hPow := G.pow16; have hBP := G.bankPos
  have hBankGe2 : 2 ≤ bankSz w :=
    le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by have := G.hw.1; omega))
  have hAbLt : hmAbortOutBase w < 8 * bankSz w := by unfold hmAbortOutBase; omega
  let pre3 : HMProg r_B := [.const regTmp1 (hmAbortOutBase w), .store regTmp1 regZero, .const regTmp2 1]
  have hP3 : ProgAt p abortPC pre3 := (ProgAt.split_append (s₁ := pre3) (s₂ := [.halt regTmp1 regTmp2]) hProg).1
  have hP4 : p[abortPC + 3]? = some (.halt regTmp1 regTmp2) := hProg 3 (by simp [hmAbortCode])
  have e3 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := pre3) hP3 hpc
    ⟨G.fits_of_lt8 hAbLt, G.fits_of_lt64 (by decide), trivial⟩ (by dsimp [pre3]; omega)
  let c₃ : HMCfg r_B := ⟨abortPC + 3, straightData pre3 c.data, c.time + 3, c.queries,
    straightTouched pre3 c.data c.touched⟩
  have hT1 : c₃.data.regs regTmp1 = hmAbortOutBase w := by dsimp only [c₃, pre3]; hm_sval
  have hT2 : c₃.data.regs regTmp2 = 1 := by dsimp only [c₃, pre3]; hm_sval
  have hM0 : c₃.data.mem (hmAbortOutBase w) = 0 := by
    dsimp only [c₃, pre3]; hm_sval; exact hInv.hZ
  have hWF1 : wordsFor w 1 = 1 := by
    have := G.hw0; unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    rw [show 1 + w - 1 = w by omega, Nat.div_self this]
  have hUnp : unpackWords w c₃.data.mem (hmAbortOutBase w) 1 = [false] := by
    refine List.ext_getElem (by rw [unpackWords_length G.hw0]; rfl) fun i hi _ => ?_
    obtain rfl : i = 0 := by rw [unpackWords_length G.hw0] at hi; omega
    rw [unpackWords_getElem G.hw0 _ _ _ 0 (by omega)]
    simp [Nat.zero_div, Nat.zero_mod, hM0]
  let c_end : HMCfg r_B := ⟨c₃.pc, c₃.data, c₃.time + 1 + 1, c₃.queries,
    c₃.touched ∪ Finset.Ico (hmAbortOutBase w) (hmAbortOutBase w + 1)⟩
  have eH : ramExec (spec := spec) w p maxTime c₃ = pure (some ([false], c_end)) := by
    refine ramExec_det_halt hP4 (by dsimp [ramInstrPreCost]; rw [hT2, hWF1]; dsimp [c₃]; omega) ?_
      (by dsimp [c_end, c₃]; omega)
    unfold ramStep; rw [hP4]; dsimp only
    simp only [hT1, hT2, hWF1, show Fits w (hmAbortOutBase w + 1) by unfold Fits; omega, ↓reduceIte, hUnp]; rfl
  refine ⟨c_end, e3.trans eH, by dsimp [c_end, c₃]; omega, rfl, fun a ha => ?_, rfl⟩
  dsimp [c_end, c₃, pre3, straightTouched, straightData, RAMData.set] at ha
  rw [Function.update_self] at ha
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha
  rcases ha with (rfl | ha) | ⟨_, _⟩
  · exact hAbLt
  · exact hInv.hTouched a ha
  · omega

/-- Boot sequence (`hmBootHeader` + `hmBootBody`): copies `inWords + 1` input words from Bank 0
to `hmBankBase w`, zeroes `[0, inWords + 1)`, initializes all caps & control registers, and jumps
to `L.initUnitPC` in `≤ 10 * (inWords + 1) + 22` steps. -/
theorem hmBoot_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hQSum : (qPrimR + cAdvK) + cAdvK + qChalR ≤ Q_L)
    (hCap0 : Fits w (qPrimR + cAdvK)) (hCap1 : Fits w cAdvK) (hCap2 : Fits w qChalR)
    (hFuel : Fits w qFuel) (hCnt0 : Fits w cnt0) (hCnt1 : Fits w cnt1)
    {bs : List Bool} (hInLen : wordsFor w bs.length ≤ inWords)
    {c₀ : HMCfg r_B} (hLoad : ramLoad w (RAMSnapshot.empty _) bs = some c₀)
    {cR₀ : RAMCfg R.r} (hLoadR : ramLoad w (RAMSnapshot.empty R.r) bs = some cR₀)
    (hTime : 10 * (inWords + 1) + 22 ≤ maxTime) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    ∃ c_init : HMCfg r_B,
      ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c_init ∧
      c_init.pc = L.initUnitPC ∧
      HMGlobalInv w bankSize Q_L c_init ∧
      c_init.data.regs regCap0 = qPrimR + cAdvK ∧
      c_init.data.regs regCap1 = cAdvK ∧
      c_init.data.regs regCap2 = qChalR ∧
      c_init.data.regs regKiFuel = qFuel ∧
      c_init.data.regs regKiRem0 = cnt0 ∧
      c_init.data.regs regKiRem1 = cnt1 ∧
      c_init.data.regs regKiSavePh = 0 ∧
      c_init.data.regs regStage = hmStageBase w ∧
      (∀ i : Fin R.r, c_init.data.regs (fR (embHM hr₀ i)) = 0) ∧
      (∀ j : Fin r_B, c_init.data.regs (embA1 j) = 0) ∧
      (∀ a < bankSize, c_init.data.mem (hmBankBase w + a) = cR₀.data.mem a) ∧
      (∀ a < 4 * bankSz w, c_init.data.mem a = 0) ∧
      c_init.queries = 0 ∧
      c_init.time ≤ 10 * (inWords + 1) + 22 := by
  intro L p
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hw0 := G.hw0; have hBP := G.bankPos
  unfold ramLoad at hLoad hLoadR; dsimp only at hLoad hLoadR
  split_ifs at hLoad with hFitB
  · split_ifs at hLoadR
    · cases hLoad; cases hLoadR
      have hPackLen : (packBits w bs).length = wordsFor w bs.length := packBits_length hw0 bs
      have hMinEq : ∀ x, Fits w x → min x (2 ^ w - 1) = x := fun x hx => by unfold Fits at hx; omega
      have hFitMin : ∀ x, Fits w x → Fits w (min x (2 ^ w - 1)) := fun x hx => by rw [hMinEq x hx]; exact hx
      let hdr13 : HMProg r_B :=
        [ .const regZero 0, .const regOne 1, .const regW w, .const regBank (hmBankBase w),
          .const regBankSz bankSize, .const regStage (hmStageBase w),
          .const regCap0 (min (qPrimR + cAdvK) (2 ^ w - 1)),
          .const regCap1 (min cAdvK (2 ^ w - 1)), .const regCap2 (min qChalR (2 ^ w - 1)),
          .const regKiFuel (min qFuel (2 ^ w - 1)), .const regKiRem0 (min cnt0 (2 ^ w - 1)),
          .const regKiRem1 (min cnt1 (2 ^ w - 1)), .const regKiSavePh 0 ]
      let d0 : RAMData (linkRegs rChain (r_B + 1)) :=
        ⟨(RAMSnapshot.empty (linkRegs rChain (r_B + 1))).data.regs,
          writeWords (RAMSnapshot.empty (linkRegs rChain (r_B + 1))).data.mem 0 (bs.length :: packBits w bs)⟩
      let c0' : HMCfg r_B := ⟨0, d0, 0, 0,
        (RAMSnapshot.empty (linkRegs rChain (r_B + 1))).touched ∪ Finset.range ((packBits w bs).length + 1)⟩
      have eHdr := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := hdr13)
        (c := c0') hParts.1 rfl
        ⟨G.fits_of_lt64 (by decide), G.fits_of_lt64 (by decide), Nat.lt_two_pow_self,
         G.fits_of_lt8 (by unfold hmBankBase; omega), G.fits_of_lt8 (by have := G.hBankLt; omega),
         G.fits_of_lt8 (by unfold hmStageBase; omega), hFitMin _ hCap0, hFitMin _ hCap1,
         hFitMin _ hCap2, hFitMin _ hFuel, hFitMin _ hCnt0, hFitMin _ hCnt1,
         G.fits_of_lt64 (by decide), trivial⟩ (by dsimp [c0', hdr13]; omega)
      let c1 : HMCfg r_B := ⟨L.bootBodyPC, straightData hdr13 d0, 14, 0, c0'.touched⟩
      have hM1 : c1.data.mem = writeWords (fun _ => 0) 0 (bs.length :: packBits w bs) :=
        straightData_mem_of_no_store hdr13 d0 rfl
      have hFr1 : ∀ rg, rg ∉ ([regZero, regOne, regW, regBank, regBankSz, regStage,
          regCap0, regCap1, regCap2, regKiFuel, regKiRem0, regKiRem1, regKiSavePh] : List _) →
          c1.data.regs rg = 0 := fun rg hrg =>
        straightData_regs_of_not_mem hdr13 d0 rg (by simp [hdr13, straightWrittenRegs, hrg])
      obtain ⟨hZ1, hO1, hW1, hBk1, hBkSz1, hStg1, hC0_1, hC1_1, hC2_1, hFl1, hR0_1, hR1_1, hPh1⟩ :
          c1.data.regs regZero = 0 ∧ c1.data.regs regOne = 1 ∧ c1.data.regs regW = w ∧
          c1.data.regs regBank = hmBankBase w ∧ c1.data.regs regBankSz = bankSize ∧
          c1.data.regs regStage = hmStageBase w ∧ c1.data.regs regCap0 = qPrimR + cAdvK ∧
          c1.data.regs regCap1 = cAdvK ∧ c1.data.regs regCap2 = qChalR ∧
          c1.data.regs regKiFuel = qFuel ∧ c1.data.regs regKiRem0 = cnt0 ∧
          c1.data.regs regKiRem1 = cnt1 ∧ c1.data.regs regKiSavePh = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · dsimp only [c1, hdr13]; hm_sval; try exact hMinEq _ ‹_›
      obtain ⟨hCZ, hJmpInitP⟩ := ProgAt.split_append hParts.2.2.2.2.1
      rw [List.length_append, copyWordsCode_length, zeroWordsCode_length] at hJmpInitP
      obtain ⟨hCopyP, hZeroP⟩ := ProgAt.split_append hCZ
      rw [copyWordsCode_length] at hZeroP
      have hIn1Lt : inWords + 1 < bankSz w := lt_of_le_of_lt G.hInWords G.hBankLt
      have hFS0 : Fits w (0 + (inWords + 1)) := G.fits_of_lt8 (by omega)
      have hFD0 : Fits w (hmBankBase w + (inWords + 1)) := G.fits_of_lt8 (by unfold hmBankBase; omega)
      obtain ⟨c2, eCopy, hpc2, hmem2, hq2, htc2, ht2, hfr2⟩ :=
        copyWordsCode_exec (spec := spec) (maxTime := maxTime) regOne regTmp1 regTmp2 regTmp3 regCur
          (by simp [List.nodup_cons, List.mem_cons]; exact ⟨⟨hm_ne, hm_ne, hm_ne, hm_ne⟩,
              ⟨hm_ne, hm_ne, hm_ne⟩, ⟨hm_ne, hm_ne⟩, hm_ne⟩)
          0 (hmBankBase w) (inWords + 1) L.bootBodyPC hFS0 hFD0
          (Or.inl (by unfold hmBankBase; omega)) hCopyP c1 rfl hO1 (by dsimp [c1]; omega)
      obtain ⟨c3, eZero, hpc3, hmem3, hq3, htc3, ht3, hfr3⟩ :=
        zeroWordsCode_exec (spec := spec) (maxTime := maxTime) (L.bootBodyPC + 9) (inWords + 1)
          (by simpa using hFS0) hZeroP c2 hpc2
          ((hfr2 _ hm_ne hm_ne hm_ne hm_ne).trans hZ1)
          ((hfr2 _ hm_ne hm_ne hm_ne hm_ne).trans hO1) (by dsimp [c1] at ht2; omega)
      let c_init : HMCfg r_B := ⟨L.initUnitPC, c3.data, c3.time + 1, c3.queries, c3.touched⟩
      have eJmp : ramExec (spec := spec) w p maxTime c3 = ramExec (spec := spec) w p maxTime c_init :=
        exec_jump c3 (hpc3 ▸ hJmpInitP 0 (by simp)) (by dsimp [c1] at ht2; omega)
      have hFrAll : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regCur] : List _) →
          c_init.data.regs rg = c1.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hfr3 rg hrg.1 hrg.2.1).trans (hfr2 rg hrg.1 hrg.2.1 hrg.2.2.1 hrg.2.2.2)
      have hMem1Fit : ∀ a, c1.data.mem a < 2 ^ w :=
        hM1 ▸ memFit_writeWords_len_packBits (fun _ => Nat.two_pow_pos w) 0 bs.length hFitB.1 bs
      have hMem3Fit : ∀ a, c_init.data.mem a < 2 ^ w := fun a => by
        change c3.data.mem a < 2 ^ w
        rw [hmem3, zeroMemBelow]; split_ifs
        · exact Nat.two_pow_pos w
        · rw [hmem2]; unfold copyMemRange; split_ifs <;> exact hMem1Fit _
      have hTcInit : ∀ a ∈ c_init.touched, a < 8 * bankSz w := fun a ha => by
        have h1 := htc3 ha; rw [htc2] at h1
        simp only [c1, c0', RAMSnapshot.empty, Finset.empty_union, Finset.mem_union,
          Finset.mem_range, Finset.mem_Ico] at h1
        rcases h1 with ((h1 | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩ <;> [omega; omega; (unfold hmBankBase at *; omega); omega]
      refine ⟨c_init, eHdr.trans (eCopy.trans (eZero.trans eJmp)), rfl,
        { hZ := (hFrAll _ hm_nm).trans hZ1, hO := (hFrAll _ hm_nm).trans hO1
          hW := (hFrAll _ hm_nm).trans hW1, hBank := (hFrAll _ hm_nm).trans hBk1
          hBankSz := (hFrAll _ hm_nm).trans hBkSz1
          hMemFit := fun a _ => hMem3Fit a, hTouched := hTcInit
          hCap0Fit := by rw [(hFrAll _ hm_nm).trans hC0_1]; exact hCap0
          hCap1Fit := by rw [(hFrAll _ hm_nm).trans hC1_1]; exact hCap1
          hCap2Fit := by rw [(hFrAll _ hm_nm).trans hC2_1]; exact hCap2
          hFuelFit := by rw [(hFrAll _ hm_nm).trans hFl1]; exact hFuel
          hRem0Fit := by rw [(hFrAll _ hm_nm).trans hR0_1]; exact hCnt0
          hRem1Fit := by rw [(hFrAll _ hm_nm).trans hR1_1]; exact hCnt1
          hQSum := by
            rw [show c_init.queries = 0 from hq3.trans hq2,
              (hFrAll _ hm_nm).trans hC0_1, (hFrAll _ hm_nm).trans hC1_1,
              (hFrAll _ hm_nm).trans hC2_1]; omega },
        (hFrAll _ hm_nm).trans hC0_1, (hFrAll _ hm_nm).trans hC1_1, (hFrAll _ hm_nm).trans hC2_1,
        (hFrAll _ hm_nm).trans hFl1, (hFrAll _ hm_nm).trans hR0_1, (hFrAll _ hm_nm).trans hR1_1,
        (hFrAll _ hm_nm).trans hPh1, (hFrAll _ hm_nm).trans hStg1,
        fun i => (hFrAll _ hm_nm).trans (hFr1 _ hm_nm),
        fun j => (hFrAll _ hm_nm).trans (hFr1 _ hm_nm),
        fun a ha => ?_, fun a ha => ?_, hq3.trans hq2, by dsimp [c_init, c1] at ht2 ⊢; omega⟩
      · change c3.data.mem (hmBankBase w + a) = writeWords (fun _ => 0) 0 (bs.length :: packBits w bs) a
        rw [hmem3, zeroMemBelow]; simp only [show ¬ hmBankBase w + a < inWords + 1 by unfold hmBankBase; omega, ↓reduceIte]
        rw [hmem2]; dsimp only [copyMemRange]
        by_cases haIn : a < inWords + 1
        · simp only [show hmBankBase w ≤ hmBankBase w + a ∧ hmBankBase w + a < hmBankBase w + (inWords + 1) by omega,
            and_self, ↓reduceIte, show hmBankBase w + a - hmBankBase w = a by omega, Nat.zero_add, hM1]
        · simp only [show ¬ (hmBankBase w ≤ hmBankBase w + a ∧ hmBankBase w + a < hmBankBase w + (inWords + 1)) by omega,
            ↓reduceIte, hM1,
            writeWords_out (fun _ => 0) 0 (bs.length :: packBits w bs) (hmBankBase w + a)
              (Or.inr (by simp only [List.length_cons, hPackLen]; unfold hmBankBase; omega)),
            writeWords_out (fun _ => 0) 0 (bs.length :: packBits w bs) a
              (Or.inr (by simp only [List.length_cons, hPackLen]; omega))]
      · change c3.data.mem a = 0
        rw [hmem3, zeroMemBelow]
        by_cases haIn : a < inWords + 1
        · simp only [haIn, ↓reduceIte]
        · simp only [haIn, ↓reduceIte, hmem2]; dsimp only [copyMemRange]
          simp only [show ¬ (hmBankBase w ≤ a ∧ a < hmBankBase w + (inWords + 1)) by unfold hmBankBase; omega,
            ↓reduceIte, hM1,
            writeWords_out (fun _ => 0) 0 (bs.length :: packBits w bs) a
              (Or.inr (by simp only [List.length_cons, hPackLen]; omega))]

/-- Return dispatcher execution for `compileAdvUnit` at `L.advDispPC`. -/
theorem hmAdvDisp_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {k pc_k : ℕ} {ptr len outR outLen : Fin r_B}
    (hk : k < (advQuerySitesAux 0 p_B).length)
    (hSite : (advQuerySitesAux 0 p_B)[k] = (pc_k, ptr, len, outR, outLen))
    (hFitsN : Fits w (advQuerySitesAux 0 p_B).length)
    (c : HMCfg r_B) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.advDispPC →
    c.data.regs regRetIdx = k →
    c.time + (2 * advDispFuel (advQuerySitesAux 0 p_B).length + 2) ≤ maxTime →
    ∃ c' : HMCfg r_B,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = L.advBasePC + (pc_k + 1) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 p_B).length + 2) ∧
      c'.data.regs (embA1 outLen) = c.data.regs regSrcB ∧
      ∀ rg : HMReg r_B, rg ≠ regTmp1 → rg ≠ embA1 outLen → c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hRet hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hAdvU := hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold compileAdvUnit at hAdvU
  obtain ⟨_, hTree0⟩ := ProgAt.split_append hAdvU
  have hOff : L.advBasePC +
      ((Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvBodyAux
          (embA1 (r_R := rChain) (r_A := r_B)) L.advBasePC (L.advBasePC + p_B.length + 1)
          (L.advBasePC + p_B.length + 1 + 5 * (advQuerySitesAux 0 p_B).length) L.abortPC p_B.length
          0 0 p_B ++
        Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStubsAux
          (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut regRetIdx L.advQHandlerPC 0
          (advQuerySitesAux 0 p_B)) ++
        Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs
          (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen L.advHHandlerPC
          (advHaltSitesAux 0 p_B)).length = L.advDispPC := by
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
      compileHaltStubs_length, L, advDispBasePC]; omega
  let leaves := advDispLeaves (embA1 (r_R := rChain) (r_A := r_B)) L.advBasePC (advQuerySitesAux 0 p_B)
  have hLL : leaves.length = (advQuerySitesAux 0 p_B).length := by simp [leaves, advDispLeaves]
  have hkL : k < leaves.length := hLL ▸ hk
  have hLeaf : leaves[k]'hkL = (embA1 outLen, L.advBasePC + (pc_k + 1)) := by
    simp only [leaves, advDispLeaves, List.getElem_map]; rw [hSite]; dsimp only
    exact Prod.ext rfl (by omega)
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩ :=
    binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB hm_ne hm_ne
      (advDispFuel (advQuerySitesAux 0 p_B).length) 0 L.advDispPC leaves k hkL
      (hLL ▸ le_two_pow_advDispFuel (advQuerySitesAux 0 p_B).length)
      (by simpa [hLL] using hFitsN)
      (by simpa only [hOff, L, advDispBasePC, leaves] using hTree0) c hpc (by simpa using hRet) hTime
  rw [hLeaf] at hpc' hval' hfr'
  exact ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩

private theorem decode_threeLeft_word_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain]
    {w : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ}
    {q : (MPrimGA ℓ Pt + C).Domain} {rem : List Bool}
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain) (unpackWords w mem addr len) = some (q, rem)) :
    match q with
    | .inl (.inl _) => (mem addr &&& 1) = 0 ∧ (mem addr &&& 2) = 0
    | .inl (.inr _) => (mem addr &&& 1) = 0 ∧ (mem addr &&& 2) ≠ 0
    | .inr _ => (mem addr &&& 1) ≠ 0 := by
  have hB := decode_threeLeft_bits hw hDec
  have hEq0 : ∀ x : ℕ, x.testBit 0 = false → (x &&& 1) = 0 := fun x hx =>
    Classical.byContradiction fun h => by rw [(testBit_of_and_two_pow 0).2 h] at hx; cases hx
  have hEq1 : ∀ x : ℕ, x.testBit 1 = false → (x &&& 2) = 0 := fun x hx =>
    Classical.byContradiction fun h => by rw [(testBit_of_and_two_pow 1).2 h] at hx; cases hx
  rcases q with (_ | _) | _
  · exact ⟨hEq0 _ hB.1, hEq1 _ hB.2⟩
  · exact ⟨hEq0 _ hB.1, fun h => by rw [(testBit_of_and_two_pow 1).1 h] at hB; exact Bool.noConfusion hB.2⟩
  · exact fun h => by rw [(testBit_of_and_two_pow 0).1 h] at hB; exact Bool.noConfusion hB

/-- Exact 3-class `dispatch3Left` execution lemma (`dPC = 14`, `abortPC = 35`, `dRetPC = 32`).
* If the selected class cap is `0`, transitions deterministically to `abortPC` in `≤ 8` steps.
* Otherwise decrements that cap by `1`, issues `.query` on `q`, and returns `(cont, cNext)`
  such that for every answer `a` whose encoded pair fits in `w`, fits `< 8 * bankSz w`, and fits
  inside `maxTime`, `cont a = ramExec w p maxTime (cNext a)` with `(cNext a).pc = 32`,
  `HMGlobalInv`, `regOutLen = pairLen`, `capRg` decremented by `1`, and `time` increased by
  `≤ 10 + wordsFor w qLen + wordsFor w pairLen`. -/
theorem hmDispatch3Left_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L maxTime : ℕ} {p : HMProg r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hProg : ProgAt p 14 (dispatch3Left 35 14))
    (c : HMCfg r_B) (hpc : c.pc = 14) (hInv : HMGlobalInv w bankSize Q_L c)
    {q : (MPrimGA ℓ Pt + C).Domain} {rem : List Bool}
    (hSrcLt : c.data.regs regTmp1 + wordsFor w (c.data.regs regSrcB) ≤ 8 * bankSz w)
    (hSrcIn8 : c.data.regs regTmp1 < 8 * bankSz w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain)
      (unpackWords w c.data.mem (c.data.regs regTmp1) (c.data.regs regSrcB)) = some (q, rem))
    (hPreT : c.time + 10 + wordsFor w (c.data.regs regSrcB) ≤ maxTime) :
    let capRg : HMReg r_B := match q with
      | .inl (.inl _) => regCap0 | .inl (.inr _) => regCap1 | .inr _ => regCap2
    if c.data.regs capRg = 0 then
      ∃ c_ab : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ab ∧
        c_ab.pc = 35 ∧ HMGlobalInv w bankSize Q_L c_ab ∧
        c_ab.data.mem = c.data.mem ∧ c_ab.queries = c.queries ∧
        c_ab.time ≤ c.time + 8 ∧
        ∀ rg, rg ∉ ([regCur, regTmp3] : List _) → c_ab.data.regs rg = c.data.regs rg
    else
      ∃ (cont : (MPrimGA ℓ Pt + C).Range q →
            OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg r_B)))
          (cNext : (MPrimGA ℓ Pt + C).Range q → HMCfg r_B),
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr q) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) ((MPrimGA ℓ Pt + C).Range q)) >>= cont) ∧
        ∀ a : (MPrimGA ℓ Pt + C).Range q,
          let b := BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
          Fits w b.length →
          c.data.regs regTmp2 + wordsFor w b.length ≤ 8 * bankSz w →
          c.time + 10 + wordsFor w (c.data.regs regSrcB) + wordsFor w b.length ≤ maxTime →
          cont a = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime (cNext a) ∧
          (cNext a).pc = 32 ∧
          HMGlobalInv w bankSize Q_L (cNext a) ∧
          (cNext a).data.mem = writeWords c.data.mem (c.data.regs regTmp2) (packBits w b) ∧
          (cNext a).data.regs regOutLen = b.length ∧
          (cNext a).data.regs capRg = c.data.regs capRg - 1 ∧
          (cNext a).queries = c.queries + 1 ∧
          (cNext a).time ≤ c.time + 10 + wordsFor w (c.data.regs regSrcB) + wordsFor w b.length ∧
          ∀ rg : HMReg r_B, rg ∉ ([regCur, regTmp3, capRg, regOutLen] : List _) →
            (cNext a).data.regs rg = c.data.regs rg := by
  dsimp only
  have hBits := decode_threeLeft_word_bits G.hw2 hDec
  have hPow := G.pow16; have hw0 := G.hw0
  have hFitSrc : Fits w (c.data.regs regTmp1 + wordsFor w (c.data.regs regSrcB)) := by unfold Fits; omega
  have hFit2 : Fits w 2 := G.fits_of_lt64 (by decide)
  have hFitAnd2 : Fits w (c.data.mem (c.data.regs regTmp1) &&& 2) := lt_of_le_of_lt Nat.and_le_right hFit2
  let d15 := c.data.set regCur (c.data.mem (c.data.regs regTmp1))
  let tc15 := insert (c.data.regs regTmp1) c.touched
  let c16 : HMCfg r_B := ⟨16, d15.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 1),
    c.time + 2, c.queries, tc15⟩
  have e1415 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c16 :=
    hmLoadAnd1_exec G.hw c hpc hInv.hO regCur regTmp3 regTmp1 hm_ne
      (hProg 0 (by simp)) (hProg 1 (by simp)) (by omega)
  have hFr15 : ∀ (v : ℕ) (rg : HMReg r_B), rg ∉ ([regCur, regTmp3] : List _) →
      (d15.set regTmp3 v).regs rg = c.data.regs rg := fun v rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [d15, RAMData.set, Function.update_of_ne hrg.1, Function.update_of_ne hrg.2]
  have runArm : ∀ (armPC : ℕ) (capRg : HMReg r_B) (cA : HMCfg r_B),
      (capRg = regCap0 ∨ capRg = regCap1 ∨ capRg = regCap2) →
      p[armPC]? = some (.branch (.eq capRg regZero) 35) →
      p[armPC + 1]? = some (.bin .sub capRg capRg regOne) →
      p[armPC + 2]? = some (.query regTmp1 regSrcB regTmp2 regOutLen) →
      p[armPC + 3]? = some (.jump 32) →
      cA.pc = armPC → cA.time ≤ c.time + 6 →
      cA.queries = c.queries → cA.touched = tc15 → cA.data.mem = c.data.mem →
      (∀ rg, rg ∉ ([regCur, regTmp3] : List _) → cA.data.regs rg = c.data.regs rg) →
      if c.data.regs capRg = 0 then
        ∃ c_ab : HMCfg r_B,
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cA =
            ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ab ∧
          c_ab.pc = 35 ∧ HMGlobalInv w bankSize Q_L c_ab ∧
          c_ab.data.mem = c.data.mem ∧ c_ab.queries = c.queries ∧
          c_ab.time ≤ c.time + 8 ∧
          ∀ rg, rg ∉ ([regCur, regTmp3] : List _) → c_ab.data.regs rg = c.data.regs rg
      else
        ∃ (cont : (MPrimGA ℓ Pt + C).Range q →
              OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg r_B)))
            (cNext : (MPrimGA ℓ Pt + C).Range q → HMCfg r_B),
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cA =
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr q) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) ((MPrimGA ℓ Pt + C).Range q)) >>= cont) ∧
          ∀ a : (MPrimGA ℓ Pt + C).Range q,
            let b := BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
            Fits w b.length →
            c.data.regs regTmp2 + wordsFor w b.length ≤ 8 * bankSz w →
            c.time + 10 + wordsFor w (c.data.regs regSrcB) + wordsFor w b.length ≤ maxTime →
            cont a = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime (cNext a) ∧
            (cNext a).pc = 32 ∧
            HMGlobalInv w bankSize Q_L (cNext a) ∧
            (cNext a).data.mem = writeWords c.data.mem (c.data.regs regTmp2) (packBits w b) ∧
            (cNext a).data.regs regOutLen = b.length ∧
            (cNext a).data.regs capRg = c.data.regs capRg - 1 ∧
            (cNext a).queries = c.queries + 1 ∧
            (cNext a).time ≤ c.time + 10 + wordsFor w (c.data.regs regSrcB) + wordsFor w b.length ∧
            ∀ rg : HMReg r_B, rg ∉ ([regCur, regTmp3, capRg, regOutLen] : List _) →
              (cNext a).data.regs rg = c.data.regs rg := by
    intro armPC capRg cA hCapOr hpBr hpSub hpQ hpJ hpcA htA hqA htcA hmemA hfrA
    have hCapNe : ∀ rg : HMReg r_B, rg ∉ ([regCap0, regCap1, regCap2] : List _) → rg ≠ capRg :=
      fun rg hrg hEq => by subst hEq; rcases hCapOr with rfl | rfl | rfl <;> exact hrg (by simp)
    have hCapFit : Fits w (c.data.regs capRg) := by
      rcases hCapOr with rfl | rfl | rfl; exact hInv.hCap0Fit; exact hInv.hCap1Fit; exact hInv.hCap2Fit
    have hCapEq : cA.data.regs capRg = c.data.regs capRg :=
      hfrA capRg (by rcases hCapOr with rfl | rfl | rfl <;> exact hm_nm)
    have hZA : cA.data.regs regZero = 0 := (hfrA _ hm_nm).trans hInv.hZ
    have hOA : cA.data.regs regOne = 1 := (hfrA _ hm_nm).trans hInv.hO
    split_ifs with hCap0
    · let cAb : HMCfg r_B := ⟨35, cA.data, cA.time + 1, cA.queries, cA.touched⟩
      have eBr := exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) cA (hpcA ▸ hpBr)
        (by rw [hCapEq, hCap0, hZA]) (by omega)
      exact ⟨cAb, eBr, rfl,
        hInv.of_frame hfrA hm_inv_disj (hmemA ▸ hInv.hMemFit)
          (fun a ha => (Finset.mem_insert.1 (htcA ▸ ha)).elim (fun h => by subst h; exact hSrcIn8) (hInv.hTouched a)) hqA,
        hmemA, hqA, by dsimp [cAb]; omega, hfrA⟩
    · let cSub : HMCfg r_B := ⟨armPC + 1, cA.data, cA.time + 1, cA.queries, cA.touched⟩
      have eBr := exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) cA (hpcA ▸ hpBr)
        (by rw [hCapEq, hZA]; exact hCap0) (by omega)
      let cQ : HMCfg r_B := ⟨armPC + 2, cA.data.set capRg (c.data.regs capRg - 1),
        cA.time + 2, c.queries, tc15⟩
      have hSubFit : Fits w (c.data.regs capRg - 1) := by unfold Fits at hCapFit ⊢; omega
      have eSub : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cSub =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cQ := by
        have hEqQ : (⟨cSub.pc + 1, cSub.data.set capRg (c.data.regs capRg - 1),
            cSub.time + 1, cSub.queries, cSub.touched⟩ : HMCfg r_B) = cQ := by dsimp [cSub, cQ]; rw [hqA, htcA]
        rw [← hEqQ]
        exact exec_bin (spec := MPrimGA ℓ Pt + C) cSub hpSub
          (by simp [cSub, RAMBinOp.eval, hCapEq, hOA]) hSubFit (by dsimp [cSub]; omega)
      have hQT1 : cQ.data.regs regTmp1 = c.data.regs regTmp1 := by
        dsimp [cQ, RAMData.set]; rw [Function.update_of_ne (hCapNe _ hm_nm)]; exact hfrA _ hm_nm
      have hQSB : cQ.data.regs regSrcB = c.data.regs regSrcB := by
        dsimp [cQ, RAMData.set]; rw [Function.update_of_ne (hCapNe _ hm_nm)]; exact hfrA _ hm_nm
      have hQT2 : cQ.data.regs regTmp2 = c.data.regs regTmp2 := by
        dsimp [cQ, RAMData.set]; rw [Function.update_of_ne (hCapNe _ hm_nm)]; exact hfrA _ hm_nm
      have eQ := hm_ramExec_query (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) (c := cQ) hpQ
        (by rw [hQSB]; dsimp [cQ]; omega) (by rw [hQT1, hQSB]; exact hFitSrc)
        (by rw [show cQ.data.mem = c.data.mem from hmemA, hQT1, hQSB]; exact hDec)
      let cNextFn : (MPrimGA ℓ Pt + C).Range q → HMCfg r_B := fun a =>
        let b := BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
        let wL := packBits w b
        { pc := 32
          data := ⟨Function.update cQ.data.regs regOutLen b.length,
            writeWords c.data.mem (c.data.regs regTmp2) wL⟩
          time := cQ.time + 1 + wordsFor w (c.data.regs regSrcB) + wL.length + 1
          queries := c.queries + 1
          touched := tc15 ∪
            Finset.Ico (c.data.regs regTmp1) (c.data.regs regTmp1 + wordsFor w (c.data.regs regSrcB)) ∪
            Finset.Ico (c.data.regs regTmp2) (c.data.regs regTmp2 + wL.length) }
      refine ⟨_, cNextFn, (by rw [hpcA] at eBr; exact eBr.trans (eSub.trans eQ)), fun a hFitB hOut8 hTimeA => ?_⟩
      dsimp only [cNextFn]
      set b := BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
      set wL := packBits w b
      have hwLLen : wL.length = wordsFor w b.length := packBits_length hw0 b
      have hFitOut : Fits w (c.data.regs regTmp2 + wL.length) := by unfold Fits; omega
      have hFrNext : ∀ rg : HMReg r_B, rg ∉ ([regCur, regTmp3, capRg, regOutLen] : List _) →
          Function.update cQ.data.regs regOutLen b.length rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        dsimp [cQ, RAMData.set]
        rw [Function.update_of_ne hrg.2.2.2, Function.update_of_ne hrg.2.2.1]
        exact hfrA rg (by simp [hrg.1, hrg.2.1])
      have hCapDec : Function.update cQ.data.regs regOutLen b.length capRg = c.data.regs capRg - 1 := by
        dsimp [cQ, RAMData.set]; rw [Function.update_of_ne (hCapNe _ hm_nm).symm, Function.update_self]
      have hCapAll : Fits w (Function.update cQ.data.regs regOutLen b.length regCap0) ∧
          Fits w (Function.update cQ.data.regs regOutLen b.length regCap1) ∧
          Fits w (Function.update cQ.data.regs regOutLen b.length regCap2) ∧
          (c.queries + 1) + Function.update cQ.data.regs regOutLen b.length regCap0 +
            Function.update cQ.data.regs regOutLen b.length regCap1 +
            Function.update cQ.data.regs regOutLen b.length regCap2 ≤ Q_L := by
        have hPos : 0 < c.data.regs capRg := Nat.pos_of_ne_zero hCap0
        have hQS := hInv.hQSum
        rcases hCapOr with rfl | rfl | rfl
        · rw [hCapDec, hFrNext regCap1 hm_nm, hFrNext regCap2 hm_nm]
          exact ⟨hSubFit, hInv.hCap1Fit, hInv.hCap2Fit, by omega⟩
        · rw [hFrNext regCap0 hm_nm, hCapDec, hFrNext regCap2 hm_nm]
          exact ⟨hInv.hCap0Fit, hSubFit, hInv.hCap2Fit, by omega⟩
        · rw [hFrNext regCap0 hm_nm, hFrNext regCap1 hm_nm, hCapDec]
          exact ⟨hInv.hCap0Fit, hInv.hCap1Fit, hSubFit, by omega⟩
      refine ⟨?_, rfl,
        hInv.of_pres_caps
          (fun rg hrg => hFrNext rg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢
            rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨hm_ne, hm_ne, hCapNe _ hm_nm, hm_ne⟩))
          (memFitBelow_writeWords_packBits hInv.hMemFit _ _)
          (fun x hx => by
            simp only [tc15, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx
            rcases hx with ((rfl | hx) | ⟨_, _⟩) | ⟨_, _⟩ <;> [exact hSrcIn8; exact hInv.hTouched x hx; omega; omega])
          hCapAll.1 hCapAll.2.1 hCapAll.2.2.1 hCapAll.2.2.2,
        rfl, Function.update_self .., hCapDec, rfl, by dsimp [cQ]; omega, hFrNext⟩
      rw [hQT1, hQSB, hQT2, show cQ.data.mem = c.data.mem from hmemA]
      simp only [hFitB, hFitOut, and_self, show cA.time + 2 + 1 + wordsFor w (c.data.regs regSrcB) + wL.length ≤ maxTime by omega, ↓reduceIte]
      exact exec_jump (spec := MPrimGA ℓ Pt + C) _ hpJ (by dsimp only; omega)
  have stepBit0False : (c.data.mem (c.data.regs regTmp1) &&& 1) = 0 →
      let c23 : HMCfg r_B := ⟨23, d15.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2),
        c.time + 5, c.queries, tc15⟩
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c16 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c23 := fun h0 => by
    dsimp only
    let c21 : HMCfg r_B := ⟨21, c16.data, c.time + 3, c.queries, tc15⟩
    have e16 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c16 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c21 := by
      simpa [c21, c16] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) c16 (hProg 2 (by simp))
        (by dsimp [c16, d15]; hm_sval; rw [h0, hInv.hZ]) (by dsimp [c16]; omega)
    let c22 : HMCfg r_B := ⟨22, c16.data.set regTmp3 2, c.time + 4, c.queries, tc15⟩
    have e21 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c21 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c22 := by
      simpa [c22, c21] using exec_const (spec := MPrimGA ℓ Pt + C) c21 (hProg 7 (by simp)) hFit2 (by dsimp [c21]; omega)
    let c23 : HMCfg r_B := ⟨23, d15.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2),
      c.time + 5, c.queries, tc15⟩
    have e22 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c22 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c23 := by
      have hEv : RAMBinOp.eval .and (c22.data.regs regCur) (c22.data.regs regTmp3) =
          c.data.mem (c.data.regs regTmp1) &&& 2 := by dsimp [c22, c16, d15, RAMBinOp.eval]; hm_sval
      have hDataEq : c22.data.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2) = c23.data := by
        dsimp [c22, c16, c23]; rw [hmSet_idem, hmSet_idem]
      simpa [c23, hDataEq] using exec_bin (spec := MPrimGA ℓ Pt + C) c22 (hProg 8 (by simp)) hEv
        hFitAnd2 (by dsimp [c22]; omega)
    exact e16.trans (e21.trans e22)
  rcases q with (pq | sq) | cq
  · obtain ⟨h0, h1⟩ := hBits
    let c23 : HMCfg r_B := ⟨23, d15.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2), c.time + 5, c.queries, tc15⟩
    let c28 : HMCfg r_B := ⟨28, c23.data, c.time + 6, c.queries, tc15⟩
    have e23 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c23 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c28 := by
      simpa [c28, c23] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) c23 (hProg 9 (by simp))
        (by dsimp [c23, d15]; hm_sval; rw [h1, hInv.hZ]) (by dsimp [c23]; omega)
    rw [e1415.trans ((stepBit0False h0).trans e23)]
    exact runArm 28 regCap0 c28 (Or.inl rfl) (hProg 14 (by simp)) (hProg 15 (by simp))
      (hProg 16 (by simp)) (hProg 17 (by simp)) rfl (by dsimp [c28]; omega) rfl rfl rfl (hFr15 _)
  · obtain ⟨h0, h1⟩ := hBits
    let c23 : HMCfg r_B := ⟨23, d15.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2), c.time + 5, c.queries, tc15⟩
    let c24 : HMCfg r_B := ⟨24, c23.data, c.time + 6, c.queries, tc15⟩
    have e23 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c23 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c24 := by
      simpa [c24, c23] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) c23 (hProg 9 (by simp))
        (by dsimp [c23, d15]; hm_sval; rw [hInv.hZ]; exact h1) (by dsimp [c23]; omega)
    rw [e1415.trans ((stepBit0False h0).trans e23)]
    exact runArm 24 regCap1 c24 (Or.inr (Or.inl rfl)) (hProg 10 (by simp)) (hProg 11 (by simp))
      (hProg 12 (by simp)) (hProg 13 (by simp)) rfl (by dsimp [c24]; omega) rfl rfl rfl (hFr15 _)
  · let c17 : HMCfg r_B := ⟨17, c16.data, c.time + 3, c.queries, tc15⟩
    have e16 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c16 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c17 := by
      simpa [c17, c16] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) c16 (hProg 2 (by simp))
        (by dsimp [c16, d15]; hm_sval; rw [hInv.hZ]; exact hBits) (by dsimp [c16]; omega)
    rw [e1415.trans e16]
    exact runArm 17 regCap2 c17 (Or.inr (Or.inr rfl)) (hProg 3 (by simp)) (hProg 4 (by simp))
      (hProg 5 (by simp)) (hProg 6 (by simp)) rfl (by dsimp [c17]; omega) rfl rfl rfl (hFr15 _)

end CoreGadgets

/-! ## §2. `R`-Query Handler, `hmHdlExit`, & `p_B` Handler Execution -/

section Handlers

private theorem decode_primSum_inl_cons {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain]
    {bs : List Bool} {pq : primSpec.Domain} {rem : List Bool}
    (hDec : BitCodec.decode (α := (primSpec + C).Domain) bs = some (.inl pq, rem)) :
    (∃ bs', bs = false :: bs') ∧
    BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain) (false :: bs) =
      some (.inl (.inl pq), rem) := by
  cases bs with
  | nil => simp [BitCodec.decode] at hDec
  | cons b rest =>
      cases b
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec ⊢
        obtain ⟨⟨q', r'⟩, hq', hEq⟩ := hDec
        injection hEq with h1 h2; injection h1 with hq; rw [← hq, ← h2]
        refine ⟨⟨rest, rfl⟩, ⟨.inl q', r'⟩, ?_, rfl⟩
        exact ⟨⟨q', r'⟩, hq', rfl⟩
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
        obtain ⟨⟨_, _⟩, _, hEq⟩ := hDec; cases hEq

private theorem decode_primSum_inr_cons {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain]
    {bs : List Bool} {cq : C.Domain} {rem : List Bool}
    (hDec : BitCodec.decode (α := (primSpec + C).Domain) bs = some (.inr cq, rem)) :
    (∃ bs', bs = true :: bs') ∧
    BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain) bs = some (.inr cq, rem) := by
  cases bs with
  | nil => simp [BitCodec.decode] at hDec
  | cons b rest =>
      cases b
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
        obtain ⟨⟨_, _⟩, _, hEq⟩ := hDec; cases hEq
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec ⊢
        obtain ⟨⟨q', r'⟩, hq', hEq⟩ := hDec
        injection hEq with h1 h2; injection h1 with hq; rw [← hq, ← h2]
        exact ⟨⟨rest, rfl⟩, ⟨q', r'⟩, hq', rfl⟩

/-- Map a `(primSpec + C)` query into `(MPrimGA ℓ Pt + C)`. -/
@[expose] def liftRQuery {ℓ : ℕ} {Pt : Type} {ιC : Type} {C : OracleSpec ιC} :
    (primSpec + C).Domain → (MPrimGA ℓ Pt + C).Domain
  | .inl pq => .inl (.inl pq)
  | .inr cq => .inr cq

/-- Transport a response of `liftRQuery qR` back to `(primSpec + C).Range qR`. -/
@[expose] def unliftRResp {ℓ : ℕ} {Pt : Type} {ιC : Type} {C : OracleSpec ιC} :
    ∀ (qR : (primSpec + C).Domain),
      (MPrimGA ℓ Pt + C).Range (liftRQuery (ℓ := ℓ) (Pt := Pt) qR) → (primSpec + C).Range qR
  | .inl _, a => a
  | .inr _, a => a

/-- Execute `hmDispatchRet` (`dRetPC = 32`): routes `regRCaller = 0 → advMPrimRetPC`,
`1 → rPhaseRetPC`, `≥ 2 → rPrimUnshiftPC` in `≤ 3` steps preserving data/queries/touched. -/
theorem hmDispatchRet_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w maxTime a0 a1 a2 : ℕ} {p : HMProg r_B}
    (hProg : ProgAt p 32 (hmDispatchRet a0 a1 a2)) (c : HMCfg r_B) (hpc : c.pc = 32)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hTime : c.time + 3 ≤ maxTime) :
    let dst := if c.data.regs regRCaller = 0 then a0
               else if c.data.regs regRCaller = 1 then a1 else a2
    ∃ c' : HMCfg r_B,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = dst ∧ c'.data = c.data ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + 3 := by
  dsimp only
  let c33 : HMCfg r_B := ⟨33, c.data, c.time + 1, c.queries, c.touched⟩
  split_ifs with h0 h1
  · exact ⟨⟨a0, c.data, c.time + 1, c.queries, c.touched⟩,
      (by simpa [hpc] using exec_branch_eq_true (spec := spec) (maxTime := maxTime) c
            (hpc ▸ hProg 0 (by simp [hmDispatchRet])) (h0.trans hZ.symm) (by omega)),
      rfl, rfl, rfl, rfl, by dsimp only; omega⟩
  · have e0 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c
      (hpc ▸ hProg 0 (by simp [hmDispatchRet])) (by rw [hZ]; exact h0) (by omega)
    have e1 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c33
      (hProg 1 (by simp [hmDispatchRet])) (by dsimp [c33]; rw [h1, hO]) (by dsimp [c33]; omega)
    exact ⟨⟨a1, c.data, c.time + 2, c.queries, c.touched⟩, (hpc ▸ e0).trans e1, rfl, rfl, rfl, rfl, by dsimp only; omega⟩
  · have e0 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c
      (hpc ▸ hProg 0 (by simp [hmDispatchRet])) (by rw [hZ]; exact h0) (by omega)
    have e1 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c33
      (hProg 1 (by simp [hmDispatchRet])) (by dsimp [c33]; rw [hO]; exact h1) (by dsimp [c33]; omega)
    have e2 := exec_jump (spec := spec) (w := w) (maxTime := maxTime) ⟨34, c.data, c.time + 2, c.queries, c.touched⟩
      (hProg 2 (by simp [hmDispatchRet])) (by dsimp only; omega)
    exact ⟨⟨a2, c.data, c.time + 3, c.queries, c.touched⟩, (hpc ▸ e0).trans (e1.trans e2),
      rfl, rfl, rfl, rfl, by dsimp only; omega⟩

/-- Helper: bit 0 of the first word equals `b` when `unpackWords` starts with `b :: tl`. -/
private theorem and_one_of_unpackWords_cons {w ptr len : ℕ} (hw : 0 < w) {m : ℕ → ℕ}
    {b : Bool} {tl : List Bool} (hUnp : unpackWords w m ptr len = b :: tl) :
    m ptr &&& 1 = if b then 1 else 0 := by
  have hLen : 0 < len := by
    have hL := unpackWords_length hw m ptr len; rw [hUnp] at hL; simp at hL; omega
  have hG := unpackWords_getElem hw m ptr len 0 hLen
  have h0 : (unpackWords w m ptr len)[0]'(by rw [unpackWords_length hw]; exact hLen) = b := by simp [hUnp]
  have hBit : (m ptr).testBit 0 = b := by simpa [Nat.zero_div, Nat.add_zero, Nat.zero_mod, h0] using hG.symm
  rw [Nat.and_one_is_mod, Nat.testBit_zero] at *
  cases b <;> simp_all

/-- Execute `hmRQueryHandler` (`rQCallPC = 55`) + `dispatch3Left` + `hmDispatchRet` (`dRetPC = 32`)
landing at `rPhaseRetPC = 125` (or `abortPC = 35` when the selected class cap is `0`). -/
theorem hmRQueryHandler_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (qR : (primSpec + C).Domain) (rem : List Bool) :
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = 55 →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regStage = hmStageBase w →
    hmBankBase w ≤ c.data.regs regAPtr →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hmBankBase w + bankSize →
    BitCodec.decode (α := (primSpec + C).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (qR, rem) →
    c.time + 12 * (1 + wordsFor w (c.data.regs regALen)) + 60 ≤ maxTime →
    let capRg : HMReg r_B := hmRQueryCapReg qR
    if c.data.regs capRg = 0 then
      ∃ c_ab : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ab ∧
        c_ab.pc = 35 ∧ HMGlobalInv w bankSize Q_L c_ab ∧
        c_ab.time ≤ c.time + 12 * (1 + wordsFor w (c.data.regs regALen)) + 40
    else
      ∃ cont : (primSpec + C).Range qR →
          OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg r_B)),
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C))
              (.inr (liftRQuery (ℓ := ℓ) (Pt := Pt) qR)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + C))
                ((MPrimGA ℓ Pt + C).Range (liftRQuery (ℓ := ℓ) (Pt := Pt) qR))) >>=
            fun a => cont (unliftRResp qR a)) ∧
        ∀ a : (primSpec + C).Range qR,
          let pairBits := BitCodec.encode (⟨qR, a⟩ : Σ q', (primSpec + C).Range q')
          Fits w (pairBits.length + 1) →
          hmBankBase w ≤ c.data.regs regAOut →
          c.data.regs regAOut + wordsFor w pairBits.length ≤ hmBankBase w + bankSize →
          c.time + 12 * (1 + wordsFor w (c.data.regs regALen) + wordsFor w pairBits.length) + 60 ≤
            maxTime →
          ∃ cN : HMCfg r_B,
            cont a = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cN ∧
            cN.pc = 125 ∧
            HMGlobalInv w bankSize Q_L cN ∧
            cN.data.regs regStage = hmStageBase w ∧
            cN.data.regs regOutLen = pairBits.length ∧
            cN.data.regs capRg = c.data.regs capRg - 1 ∧
            (∀ addr, addr < 6 * bankSz w →
              cN.data.mem addr =
                writeWords c.data.mem (c.data.regs regAOut) (packBits w pairBits) addr) ∧
            cN.time ≤
              c.time + 12 * (1 + wordsFor w (c.data.regs regALen) + wordsFor w pairBits.length) + 60 ∧
            ∀ rg : HMReg r_B,
              rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB,
                regPaused, regRCaller, capRg] : List _) →
              cN.data.regs rg = c.data.regs rg := by
  intro p hpc hInv hStg hPtrLo hPtrHi hDec hPreT
  dsimp only
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hDispP := hParts.2.1; have hDRetP := hParts.2.2.1; have hRQP := hParts.2.2.2.2.2.1
  let pre3 : HMProg r_B := [.load regTmp3 regAPtr, .bin .and regTmp3 regTmp3 regOne, .branch (.eq regTmp3 regZero) 63]
  let fwd4 : HMProg r_B := [.copy regTmp1 regAPtr, .copy regTmp2 regAOut, .copy regSrcB regALen, .copy regRCaller regOne]
  let prep4 : HMProg r_B := [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (hmPrimBufBase w), .copy regPaused regZero]
  let call3 : HMProg r_B := [.const regTmp1 (hmPrimBufBase w), .const regTmp2 (hmPrimBufBase w), .const regRCaller 2]
  let un2 : HMProg r_B := [.const regOutPtr (hmPrimBufBase w), .copy regStage regAOut]
  let epi2 : HMProg r_B := [.copy regOutLen regSrcB, .const regStage (hmStageBase w)]
  have hRQP_app : ProgAt p 55 (pre3 ++ ((fwd4 ++ [.jump 14]) ++ (prep4 ++ (wordShiftLeft1Code 67 ++
      ((call3 ++ [.jump 14]) ++ (un2 ++ (wordShiftRight1PackCode 99 ++ epi2))))))) := by
    simpa only [hmRQueryHandler, pre3, fwd4, prep4, call3, un2, epi2, List.append_assoc, List.cons_append, List.nil_append] using hRQP
  obtain ⟨hPre3, hR0⟩ := ProgAt.split_append hRQP_app
  change ProgAt p 58 _ at hR0; obtain ⟨hFwd4, hR0'⟩ := ProgAt.split_append hR0
  change ProgAt p 63 _ at hR0'; obtain ⟨hPrep4, hR1⟩ := ProgAt.split_append hR0'; change ProgAt p 67 _ at hR1
  obtain ⟨hWSL, hR2⟩ := ProgAt.split_append hR1; rw [wordShiftLeft1Code_length] at hR2
  change ProgAt p 93 _ at hR2; obtain ⟨hCall3, hR2'⟩ := ProgAt.split_append hR2
  change ProgAt p 97 _ at hR2'; obtain ⟨hUn2, hR3⟩ := ProgAt.split_append hR2'; change ProgAt p 99 _ at hR3
  obtain ⟨hWSR, hEpi2⟩ := ProgAt.split_append hR3; rw [wordShiftRight1PackCode_length] at hEpi2
  have hw0 := G.hw0; have hw2 := G.hw2; have hBP := G.bankPos; have hBkLt := G.hBankLt; have hPow := G.pow16
  have hFitLen1 : Fits w (c.data.regs regALen + 1) := G.fits_succ_of_wordsFor_le_bank (by omega)
  have hWFLen1 : wordsFor w (c.data.regs regALen + 1) ≤ bankSz w := by
    have := wordsFor_succ hw0 (c.data.regs regALen); have := wordsFor_ge hw0 (c.data.regs regALen); omega
  have hPtrIn8 : c.data.regs regAPtr < 8 * bankSz w := by unfold hmBankBase at *; omega
  let tc56 := insert (c.data.regs regAPtr) c.touched
  let c57 : HMCfg r_B := ⟨57, c.data.set regTmp3 (c.data.mem (c.data.regs regAPtr) &&& 1),
    c.time + 2, c.queries, tc56⟩
  have e5556 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c57 := by
    have h := hmLoadAnd1_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) G.hw c hpc hInv.hO
      regTmp3 regTmp3 regAPtr hm_ne (hPre3 0 (by simp [pre3])) (hPre3 1 (by simp [pre3])) (by omega)
    simpa only [hmSet_idem] using h
  rcases qR with pq | cq
  · obtain ⟨⟨bs', hBs⟩, hDecM⟩ := decode_primSum_inl_cons (ℓ := ℓ) (Pt := Pt) hDec
    have hBit0 : c.data.mem (c.data.regs regAPtr) &&& 1 = 0 := by simpa using and_one_of_unpackWords_cons hw0 hBs
    let c63 : HMCfg r_B := ⟨63, c57.data, c.time + 3, c.queries, tc56⟩
    have e57 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c57 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c63 := by
      simpa [c63, c57] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) c57 (hPre3 2 (by simp [pre3]))
        (by dsimp [c57]; hm_sval; rw [hBit0, hInv.hZ]) (by dsimp [c57]; omega)
    have hPrimFit : Fits w (hmPrimBufBase w) := G.fits_of_lt8 (by unfold hmPrimBufBase; omega)
    have ePrep := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
      (is := prep4) hPrep4 (c := c63) rfl ⟨hPrimFit, trivial⟩ (by dsimp [c63, prep4]; omega)
    let c67 : HMCfg r_B := ⟨67, straightData prep4 c63.data, c.time + 7, c.queries, tc56⟩
    have hM67 : c67.data.mem = c.data.mem := straightData_mem_of_no_store prep4 c63.data rfl
    have hFr67 : ∀ rg, rg ∉ ([regTmp3, regOutPtr, regOutLen, regStage, regPaused] : List _) →
        c67.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have h1 := straightData_regs_of_not_mem prep4 c63.data rg (by dsimp only [prep4, straightWrittenRegs]; hm_sub_nm hrg)
      simpa [c67, c63, c57, RAMData.set, Function.update_of_ne hrg.1] using h1
    obtain ⟨hOP67, hOL67, hStg67, hP67⟩ : c67.data.regs regOutPtr = c.data.regs regAPtr ∧
        c67.data.regs regOutLen = c.data.regs regALen ∧
        c67.data.regs regStage = hmPrimBufBase w ∧ c67.data.regs regPaused = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> · dsimp only [c67, c63, c57, prep4]; hm_sval; try exact hInv.hZ
    have hDivWF : c.data.regs regALen / w + 1 = wordsFor w (c.data.regs regALen + 1) := (wordsFor_succ hw0 _).symm
    have hDivLeWF : c.data.regs regALen / w ≤ wordsFor w (c.data.regs regALen) := wordsFor_ge hw0 _
    obtain ⟨c93, eWSL, hpc93, hStg93, hSB93, hMem93, hq93, hTc93, ht93, hFr93⟩ :=
      wordShiftLeft1Code_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw2 hWSL false c67 rfl
        ((hFr67 _ hm_nm).trans hInv.hZ) ((hFr67 _ hm_nm).trans hInv.hO) ((hFr67 _ hm_nm).trans hInv.hW)
        (by rw [hP67]; rfl) (hOL67 ▸ hFitLen1)
        (fun j hj => hM67 ▸ hInv.hMemFit _ (by rw [hOL67] at hj; rw [hOP67]; unfold hmBankBase hmDfltBase at *; omega))
        (Or.inl (by rw [hOP67, hOL67, hStg67]; unfold hmBankBase hmPrimBufBase at *; omega))
        (G.fits_of_lt8 (by rw [hOP67, hOL67]; unfold hmBankBase at *; omega))
        (G.fits_of_lt8 (by rw [hOL67, hStg67, hDivWF]; unfold hmPrimBufBase; omega))
        (by rw [hOL67]; dsimp [c67]; omega)
    simp only [hOP67, hOL67, hStg67, hM67] at hStg93 hSB93 hMem93 hTc93 ht93
    have eCall := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
      (is := call3) hCall3 hpc93 ⟨hPrimFit, hPrimFit, G.fits_of_lt64 (by decide), trivial⟩
      (by dsimp [call3, c67] at ht93 ⊢; omega)
    let cD : HMCfg r_B := ⟨14, straightData call3 c93.data, c93.time + 4, c93.queries, c93.touched⟩
    have hMD : cD.data.mem = writeWords c.data.mem (hmPrimBufBase w)
        (packBits w (false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))) :=
      (straightData_mem_of_no_store call3 c93.data rfl).trans hMem93
    have hFrD : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regTmp1, regTmp2, regTmp3,
        regCur, regSrcB, regPaused, regRCaller] : List _) → cD.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (straightData_regs_of_not_mem call3 c93.data rg (by dsimp only [call3, straightWrittenRegs]; hm_sub_nm hrg)).trans
        ((hFr93 rg (by hm_sub_nm hrg)).trans (hFr67 rg (by hm_sub_nm hrg)))
    have hInvD : HMGlobalInv w bankSize Q_L cD :=
      hInv.of_frame hFrD hm_inv_disj (hMD ▸ memFitBelow_writeWords_packBits hInv.hMemFit _ _)
        (fun x hx => by
          have h1 := hTc93 hx
          simp only [c67, tc56, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
          rcases h1 with ((rfl | hx0) | ⟨_, _⟩) | ⟨_, _⟩ <;>
            [exact hPtrIn8; exact hInv.hTouched x hx0; (unfold hmBankBase at *; omega); (unfold hmPrimBufBase at *; omega)]) hq93
    obtain ⟨hT1D, hT2D, hRCD, hSBD⟩ : cD.data.regs regTmp1 = hmPrimBufBase w ∧ cD.data.regs regTmp2 = hmPrimBufBase w ∧
        cD.data.regs regRCaller = 2 ∧ cD.data.regs regSrcB = c.data.regs regALen + 1 :=
      ⟨by dsimp only [cD, call3]; hm_sval, by dsimp only [cD, call3]; hm_sval, by dsimp only [cD, call3]; hm_sval,
       (straightData_regs_of_not_mem call3 c93.data regSrcB (by dsimp [call3, straightWrittenRegs]; exact hm_nm)).trans hSB93⟩
    have hUnpD : unpackWords w cD.data.mem (cD.data.regs regTmp1) (cD.data.regs regSrcB) =
        false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) := by
      rw [hT1D, hSBD, hMD]
      have hL : (false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).length =
          c.data.regs regALen + 1 := by simp [unpackWords_length hw0]
      rw [← hL]; exact unpackWords_writeWords_packBits hw0 c.data.mem (hmPrimBufBase w) _
    have hWFLen1Le : wordsFor w (c.data.regs regALen + 1) ≤ wordsFor w (c.data.regs regALen) + 1 := by
      rw [wordsFor_succ hw0]; omega
    have hDisp := hmDispatch3Left_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G hDispP cD rfl hInvD
      (q := .inl (.inl pq)) (rem := rem) (by rw [hT1D, hSBD]; unfold hmPrimBufBase; omega)
      (by rw [hT1D]; unfold hmPrimBufBase; omega) (by rw [hUnpD]; exact hDecM)
      (by rw [hSBD]; dsimp [cD, c67] at ht93 ⊢; omega)
    have hPreExec := e5556.trans (e57.trans (ePrep.trans (eWSL.trans eCall)))
    dsimp only at hDisp; rw [hFrD _ hm_nm] at hDisp
    by_cases hCap0 : c.data.regs regCap0 = 0
    · simp only [hmRQueryCapReg, hCap0, ↓reduceIte] at hDisp ⊢
      obtain ⟨c_ab, eAb, hpcAb, hInvAb, _, _, htAb, _⟩ := hDisp
      exact ⟨c_ab, hPreExec.trans eAb, hpcAb, hInvAb, by dsimp [cD, c67] at ht93 htAb; omega⟩
    · simp only [hmRQueryCapReg, hCap0, ↓reduceIte] at hDisp ⊢
      obtain ⟨cont, c32, eDisp, hA32⟩ := hDisp
      refine ⟨cont, hPreExec.trans eDisp, fun a hFitP1 hOutLo hOutBank hTimeA => ?_⟩
      set pairBits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (primSpec + C).Range q')
      change c.time + 12 * (1 + wordsFor w (c.data.regs regALen) + wordsFor w pairBits.length) + 60 ≤ maxTime at hTimeA
      have hPairM : BitCodec.encode (⟨.inl (.inl pq), a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q') = false :: pairBits := rfl
      have hLenM : (BitCodec.encode (⟨.inl (.inl pq), a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')).length =
          pairBits.length + 1 := by rw [hPairM, List.length_cons]
      have hWFP1Le : wordsFor w (pairBits.length + 1) ≤ wordsFor w pairBits.length + 1 := by
        rw [wordsFor_succ hw0]; have := wordsFor_ge hw0 pairBits.length; omega
      obtain ⟨eA32, hpc32, hInv32, hMem32, hOL32, hCap32, hq32, ht32, hFr32⟩ :=
        hA32 a (hLenM ▸ hFitP1) (by rw [hT2D, hLenM]; unfold hmPrimBufBase; omega)
          (by rw [hSBD, hLenM]; dsimp [cD, c67] at ht93 ⊢; omega)
      rw [hSBD, hLenM] at ht32
      have hRC32 : (c32 a).data.regs regRCaller = 2 := (hFr32 _ hm_nm).trans hRCD
      obtain ⟨c97, e32, hpc97, hD97, hQ97, hTc97, ht97⟩ :=
        hmDispatchRet_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hDRetP (c32 a) hpc32
          hInv32.hZ hInv32.hO (by dsimp [cD, c67] at ht93 ht32 ⊢; omega)
      simp only [hRC32, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hpc97
      have eUn2 := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
        (is := un2) hUn2 hpc97 ⟨hPrimFit, trivial⟩ (by dsimp [un2, cD, c67] at ht93 ht32 ht97 ⊢; omega)
      let c99 : HMCfg r_B := ⟨99, straightData un2 c97.data, c97.time + 2, c97.queries, c97.touched⟩
      have hM99 : c99.data.mem = writeWords cD.data.mem (hmPrimBufBase w) (packBits w (false :: pairBits)) := by
        rw [straightData_mem_of_no_store un2 _ rfl, hD97, hMem32, hT2D, hPairM]
      have hFr99 : ∀ rg, rg ∉ ([regOutPtr, regStage] : List _) → c99.data.regs rg = (c32 a).data.regs rg :=
        fun rg hrg => by rw [straightData_regs_of_not_mem un2 _ rg (by simp [un2, straightWrittenRegs, hrg]), hD97]
      have hOP99 : c99.data.regs regOutPtr = hmPrimBufBase w := by dsimp only [c99, un2]; hm_sval
      have hStg99 : c99.data.regs regStage = c.data.regs regAOut := by
        dsimp only [c99, un2]; hm_sval; rw [hD97, hFr32 _ hm_nm, hFrD _ hm_nm]
      have hOL99 : c99.data.regs regOutLen = pairBits.length + 1 := (hFr99 _ hm_nm).trans (hOL32.trans hLenM)
      have hDivP : pairBits.length / w ≤ wordsFor w pairBits.length := wordsFor_ge hw0 pairBits.length
      obtain ⟨c123, eWSR, hpc123, _, hSB123, hMem123, hq123, hTc123, ht123, hFr123⟩ :=
        wordShiftRight1PackCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw2 hWSR c99 rfl
          ((hFr99 _ hm_nm).trans hInv32.hZ) ((hFr99 _ hm_nm).trans hInv32.hO) ((hFr99 _ hm_nm).trans hInv32.hW)
          (by rw [hOL99]; omega) (hOL99 ▸ hFitP1)
          (fun j hj => hM99 ▸ memFitBelow_writeWords_packBits hInvD.hMemFit _ _ _
            (by rw [hOL99] at hj; rw [hOP99]; unfold hmPrimBufBase hmDfltBase; omega))
          (Or.inr (by rw [hOP99, hStg99, hOL99, Nat.add_sub_cancel]; unfold hmBankBase hmPrimBufBase at *; omega))
          (G.fits_of_lt8 (by rw [hOP99, hOL99]; unfold hmPrimBufBase; omega))
          (G.fits_of_lt8 (by rw [hStg99, hOL99, Nat.add_sub_cancel]; unfold hmBankBase at *; omega))
          (by rw [hOL99, Nat.add_sub_cancel]; dsimp [c99, cD, c67] at ht93 ht32 ht97 ⊢; omega)
      simp only [hOP99, hStg99, hOL99, Nat.add_sub_cancel] at hSB123 hMem123 hTc123 ht123
      have hUnp99 : unpackWords w c99.data.mem (hmPrimBufBase w) (pairBits.length + 1) = false :: pairBits := by
        rw [hM99]; simpa [List.length_cons] using unpackWords_writeWords_packBits hw0 cD.data.mem (hmPrimBufBase w) (false :: pairBits)
      rw [hUnp99] at hMem123; simp only [List.drop_succ_cons, List.drop_zero] at hMem123
      have eEpi := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
        (is := epi2) hEpi2 hpc123 ⟨G.fits_of_lt8 (by unfold hmStageBase; omega), trivial⟩
        (by dsimp [epi2, c99, cD, c67] at ht93 ht32 ht97 ht123 ⊢; omega)
      let c125 : HMCfg r_B := ⟨125, straightData epi2 c123.data, c123.time + 2, c123.queries, c123.touched⟩
      have hFr125 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur,
          regSrcB, regPaused, regRCaller, regCap0] : List _) → c125.data.regs rg = c.data.regs rg := fun rg hrg => by
        by_cases hSt : rg = regStage
        · subst hSt; dsimp only [c125, epi2]; hm_sval; exact hStg.symm
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact (straightData_regs_of_not_mem epi2 c123.data rg (by dsimp only [epi2, straightWrittenRegs]; hm_sub_nm2 hrg hSt)).trans
            ((hFr123 rg (by hm_sub_nm hrg)).trans ((hFr99 rg (by hm_sub_nm2 hrg hSt)).trans
              ((hFr32 rg (by hm_sub_nm hrg)).trans (hFrD rg (by hm_sub_nm2 hrg hSt)))))
      have hCap125 : c125.data.regs regCap0 = c.data.regs regCap0 - 1 :=
        (straightData_regs_of_not_mem epi2 c123.data regCap0 (by dsimp [epi2, straightWrittenRegs]; exact hm_nm)).trans
          ((hFr123 regCap0 hm_nm).trans ((hFr99 regCap0 hm_nm).trans hCap32))
      have hM125 : c125.data.mem = writeWords c99.data.mem (c.data.regs regAOut) (packBits w pairBits) :=
        (straightData_mem_of_no_store epi2 _ rfl).trans hMem123
      refine ⟨c125, eA32.trans (e32.trans (eUn2.trans (eWSR.trans eEpi))), rfl,
        hInv.of_pres_caps (fun rg hrg => hFr125 rg (by hm_ki_disj hrg))
          (hM125 ▸ memFitBelow_writeWords_packBits (hM99 ▸ memFitBelow_writeWords_packBits hInvD.hMemFit _ _) _ _)
          (fun x hx => by
            have h1 := hTc123 hx; simp only [c99, hTc97, Finset.mem_union, Finset.mem_Ico] at h1
            rcases h1 with (hx32 | ⟨_, _⟩) | ⟨_, _⟩ <;>
              [exact hInv32.hTouched x hx32; (unfold hmPrimBufBase at *; omega); (unfold hmBankBase at *; omega)])
          (by rw [hCap125]; have := hInv.hCap0Fit; unfold Fits at *; omega)
          (by rw [hFr125 _ hm_nm]; exact hInv.hCap1Fit) (by rw [hFr125 _ hm_nm]; exact hInv.hCap2Fit)
          (by rw [show c125.queries = (c32 a).queries from hq123.trans hQ97, hCap125, hFr125 _ hm_nm, hFr125 _ hm_nm]
              have hQS := hInv32.hQSum
              rw [hCap32, hFr32 regCap1 hm_nm, hFr32 regCap2 hm_nm, hFrD regCap1 hm_nm, hFrD regCap2 hm_nm] at hQS
              exact hQS),
        by dsimp only [c125, epi2]; hm_sval,
        by dsimp only [c125, epi2]; hm_sval; exact hSB123, hCap125, fun addr hAddr => ?_,
        by dsimp [c125, c99, cD, c67] at ht93 ht32 ht97 ht123 ⊢; omega, hFr125⟩
      rw [hM125]
      by_cases hIn : c.data.regs regAOut ≤ addr ∧ addr < c.data.regs regAOut + (packBits w pairBits).length
      · rw [writeWords_at_in _ _ _ addr hIn.1 hIn.2, writeWords_at_in _ _ _ addr hIn.1 hIn.2]
      · rw [writeWords_out _ _ _ addr (by omega), writeWords_out _ _ _ addr (by omega), hM99,
          writeWords_out _ _ _ addr (by unfold hmBankBase hmPrimBufBase at *; omega), hMD,
          writeWords_out _ _ _ addr (by unfold hmBankBase hmPrimBufBase at *; omega)]
  · obtain ⟨⟨bs', hBs⟩, hDecM⟩ := decode_primSum_inr_cons (ℓ := ℓ) (Pt := Pt) hDec
    have hBit0 : c.data.mem (c.data.regs regAPtr) &&& 1 = 1 := by simpa using and_one_of_unpackWords_cons hw0 hBs
    let c58 : HMCfg r_B := ⟨58, c57.data, c.time + 3, c.queries, tc56⟩
    have e57 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c57 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c58 := by
      simpa [c58, c57] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) c57 (hPre3 2 (by simp [pre3]))
        (by dsimp [c57]; hm_sval; rw [hBit0, hInv.hZ]; decide) (by dsimp [c57]; omega)
    have eFwd := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
      (is := fwd4) hFwd4 (c := c58) rfl trivial (by dsimp [c58, fwd4]; omega)
    let cD : HMCfg r_B := ⟨14, straightData fwd4 c58.data, c.time + 8, c.queries, tc56⟩
    have hMD : cD.data.mem = c.data.mem := straightData_mem_of_no_store fwd4 c58.data rfl
    have hFrD : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regSrcB, regRCaller] : List _) →
        cD.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have h1 := straightData_regs_of_not_mem fwd4 c58.data rg (by dsimp only [fwd4, straightWrittenRegs]; hm_sub_nm hrg)
      simpa [cD, c58, c57, RAMData.set, Function.update_of_ne hrg.2.2.1] using h1
    obtain ⟨hT1D, hT2D, hSBD, hRCD⟩ : cD.data.regs regTmp1 = c.data.regs regAPtr ∧
        cD.data.regs regTmp2 = c.data.regs regAOut ∧ cD.data.regs regSrcB = c.data.regs regALen ∧
        cD.data.regs regRCaller = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> · dsimp only [cD, c58, c57, fwd4]; hm_sval; try exact hInv.hO
    have hInvD : HMGlobalInv w bankSize Q_L cD :=
      hInv.of_frame hFrD hm_inv_disj (hMD ▸ hInv.hMemFit)
        (fun x hx => (Finset.mem_insert.1 hx).elim (fun h => h ▸ hPtrIn8) (hInv.hTouched x)) rfl
    have hDisp := hmDispatch3Left_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G hDispP cD rfl hInvD
      (q := .inr cq) (rem := rem) (by rw [hT1D, hSBD]; unfold hmBankBase at *; omega)
      (hT1D ▸ hPtrIn8) (by rw [hMD, hT1D, hSBD]; exact hDecM) (by rw [hSBD]; dsimp [cD]; omega)
    have hPreExec := e5556.trans (e57.trans eFwd)
    dsimp only at hDisp; rw [hFrD _ hm_nm] at hDisp
    by_cases hCap2 : c.data.regs regCap2 = 0
    · simp only [hmRQueryCapReg, hCap2, ↓reduceIte] at hDisp ⊢
      obtain ⟨c_ab, eAb, hpcAb, hInvAb, _, _, htAb, _⟩ := hDisp
      exact ⟨c_ab, hPreExec.trans eAb, hpcAb, hInvAb, by dsimp [cD] at htAb; omega⟩
    · simp only [hmRQueryCapReg, hCap2, ↓reduceIte] at hDisp ⊢
      obtain ⟨cont, c32, eDisp, hA32⟩ := hDisp
      refine ⟨cont, hPreExec.trans eDisp, fun a hFitP1 _ hOutBank hTimeA => ?_⟩
      set pairBits := BitCodec.encode (⟨.inr cq, a⟩ : Σ q', (primSpec + C).Range q')
      change c.time + 12 * (1 + wordsFor w (c.data.regs regALen) + wordsFor w pairBits.length) + 60 ≤ maxTime at hTimeA
      have hPairM : BitCodec.encode (⟨.inr cq, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q') = pairBits := rfl
      obtain ⟨eA32, hpc32, hInv32, hMem32, hOL32, hCap32, _, ht32, hFr32⟩ :=
        hA32 a (by rw [hPairM]; unfold Fits at hFitP1 ⊢; omega)
          (by rw [hT2D, hPairM]; unfold hmBankBase at *; omega) (by rw [hSBD, hPairM]; dsimp [cD]; omega)
      rw [hSBD, hPairM] at ht32
      have hRC32 : (c32 a).data.regs regRCaller = 1 := (hFr32 _ hm_nm).trans hRCD
      obtain ⟨c125, e32, hpc125, hD125, hQ125, hTc125, ht125⟩ :=
        hmDispatchRet_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hDRetP (c32 a) hpc32
          hInv32.hZ hInv32.hO (by dsimp [cD] at ht32 ⊢; omega)
      simp only [hRC32, one_ne_zero, ↓reduceIte] at hpc125
      have hFr125 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur,
          regSrcB, regPaused, regRCaller, regCap2] : List _) → c125.data.regs rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rw [hD125]; exact (hFr32 rg (by hm_sub_nm hrg)).trans (hFrD rg (by hm_sub_nm hrg))
      exact ⟨c125, eA32.trans e32, hpc125, hInv32.of_eqData hD125 hQ125 hTc125,
        (hFr125 _ hm_nm).trans hStg, by rw [hD125]; exact hOL32.trans (congrArg List.length hPairM),
        hD125 ▸ hCap32, fun _ _ => by rw [hD125, hMem32, hMD, hT2D, hPairM],
        by dsimp [cD] at ht32 ht125 ⊢; omega, hFr125⟩

/-- Execute `hmHdlExit` (`L.hdlExitPC → L.advDispPC`): clamps `out_R` via `hndlAnsCapFallbackCode`
to `hndlKeyIndAnsBudget S b 0`, prepends `true :: BitCodec.encode kq` in Bank 6, packs the
`(keyIndSpec S)` response pair into `regBSaveOut` (Banks `0..3`), restores `regStage` / `regRetIdx`,
and jumps to `L.advDispPC` in `≤ 32 * n_ki + 21 * maxAns + 80` steps while preserving Bank 4. -/
theorem hmHdlExit_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget}
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (c : HMCfg r_B) (kq : KeyIndQuery S) (out_R : List Bool)
    (decR : (t : KeyIndQuery S) → List Bool → KeyIndResponse) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let maxAns := hndlKeyIndAnsBound S b 0
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.hdlExitPC →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regStage = hmStageBase w →
    c.data.regs regBSaveQL = (BitCodec.encode kq).length →
    (BitCodec.encode kq).length ≤ n_ki →
    hmBankBase w ≤ c.data.regs regAPtr →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hmBankBase w + bankSize →
    unpackWords w c.data.mem (hmStageBase w) (BitCodec.encode kq).length = BitCodec.encode kq →
    unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = out_R →
    BitCodec.encode kq ++ out_R =
      BitCodec.encode (⟨kq, decR kq out_R⟩ : Σ q', (keyIndSpec S).Range q') →
    (∀ ans_eff : KeyIndResponse,
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq ans_eff →
      c.data.regs regBSaveOut +
        wordsFor w (BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ≤ 4 * bankSz w) →
    c.time + (32 * n_ki + 21 * maxAns + 96) ≤ maxTime →
    ∃ (c' : HMCfg r_B) (ans_eff : KeyIndResponse),
      let pairBits := BitCodec.encode (⟨.inr kq, ans_eff⟩ :
        Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
      c'.pc = L.advDispPC ∧
      HMGlobalInv w bankSize Q_L c' ∧
      c'.data.regs regStage = hmStageBase w ∧
      c'.data.regs regRetIdx = c.data.regs regBSaveRet ∧
      c'.data.regs regSrcB = pairBits.length ∧
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq ans_eff ∧
      (out_R.length ≤ hndlKeyIndAnsBudget S b 0 kq → ans_eff = decR kq out_R) ∧
      (∀ a < 4 * bankSz w,
        c'.data.mem a = writeWords c.data.mem (c.data.regs regBSaveOut) (packBits w pairBits) a) ∧
      (∀ a, hmBankBase w ≤ a → a < hmBankBase w + bankSize → c'.data.mem a = c.data.mem a) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (32 * n_ki + 21 * maxAns + 96) ∧
      ∀ rg : HMReg r_B,
        rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2,
          regTmp3, regCur, regSrcB, regPaused, regSaveOP, regSaveOL] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro L maxAns p hpc hInv hStg hSaveQL hkLen hPtrLo hPtrHi hUnpQ hUnpO hEncPair hOutB4 hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hExitP : ProgAt p L.hdlExitPC (hmHdlExit w maxAns L.hdlExitPC L.advDispPC) :=
    hParts.2.2.2.2.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hw2 := G.hw2; have hBP := G.bankPos; have hBkLt := G.hBankLt; have hPow := G.pow16
  have hMaxFit : maxAns < 2 ^ w := G.fits_of_lt8 (by have := G.hAnsLeIO; have := G.hIOLt; omega)
  have hFbSpec := hndlAnsCapFallback_spec (r_R := rChain) (r_A := r_B) S b w 0
    (hmStageBase w) (hmDfltBase w) G.hw.1 hMaxFit
  let pre4 : HMProg r_B :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .copy regALen regBSaveQL, .const regTmp1 (2 ^ 10)]
  let pre6 : HMProg r_B :=
    [.copy regSaveOP regOutPtr, .copy regSaveOL regOutLen, .copy regOutPtr regStage,
     .copy regOutLen regBSaveQL, .const regStage (hmPrimBufBase w), .copy regPaused regOne]
  let mid4 : HMProg r_B :=
    [.copy regOutPtr regSaveOP, .copy regOutLen regSaveOL, .copy regALen regSrcB, .copy regAOut regBSaveOut]
  let tail2 : HMProg r_B := [.const regStage (hmStageBase w), .copy regRetIdx regBSaveRet]
  have hExitP_app : ProgAt p L.hdlExitPC
      (pre4 ++ (([.branch (.lt regTmp1 regOutLen) (L.hdlExitPC + 6), .jump (L.hdlExitPC + 27)] : HMProg r_B) ++
       (hndlAnsCapFallbackCode w (hmDfltBase w) maxAns (L.hdlExitPC + 6) ++
        (pre6 ++ (wordShiftLeft1Code (L.hdlExitPC + 33) ++
         (mid4 ++ (concatPackToACode (L.hdlExitPC + 63) ++ (tail2 ++ [.jump L.advDispPC])))))))) := by
    simpa only [hmHdlExit, pre4, pre6, mid4, tail2, List.append_assoc, List.cons_append, List.nil_append] using hExitP
  obtain ⟨hPre4, hEx0⟩ := ProgAt.split_append hExitP_app; change ProgAt p (L.hdlExitPC + 4) _ at hEx0
  obtain ⟨hBr2, hEx1⟩ := ProgAt.split_append hEx0; rw [Nat.add_assoc] at hEx1; change ProgAt p (L.hdlExitPC + 6) _ at hEx1
  obtain ⟨hFbP, hEx2⟩ := ProgAt.split_append hEx1; rw [hFbSpec.len_eq, Nat.add_assoc] at hEx2
  obtain ⟨hPre6, hEx3⟩ := ProgAt.split_append hEx2; rw [Nat.add_assoc] at hEx3
  obtain ⟨hWSL, hEx4⟩ := ProgAt.split_append hEx3; rw [wordShiftLeft1Code_length, Nat.add_assoc] at hEx4
  obtain ⟨hMid4, hEx5⟩ := ProgAt.split_append hEx4; rw [Nat.add_assoc] at hEx5
  obtain ⟨hCat, hTail2⟩ := ProgAt.split_append hEx5; rw [concatPackToACode_length, Nat.add_assoc] at hTail2
  have ePre := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := pre4) hPre4 hpc ⟨G.fits_of_lt64 (by decide), trivial⟩ (by dsimp [pre4]; omega)
  let c4 : HMCfg r_B := ⟨L.hdlExitPC + 4, straightData pre4 c.data, c.time + 4, c.queries, c.touched⟩
  have hM4 : c4.data.mem = c.data.mem := straightData_mem_of_no_store pre4 c.data rfl
  have hFr4 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regALen, regTmp1] : List _) →
      c4.data.regs rg = c.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem pre4 c.data rg (by simp [pre4, straightWrittenRegs, hrg])
  obtain ⟨hOP4, hOL4, hAL4, hT1_4⟩ : c4.data.regs regOutPtr = c.data.regs regAPtr ∧
      c4.data.regs regOutLen = c.data.regs regALen ∧
      c4.data.regs regALen = (BitCodec.encode kq).length ∧ c4.data.regs regTmp1 = 2 ^ 10 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · dsimp only [c4, pre4]; hm_sval; try exact hSaveQL
  have hOutLenEq : c.data.regs regALen = out_R.length := by rw [← hUnpO, unpackWords_length hw0]
  have hMid : ∃ (c27 : HMCfg r_B) (ans_eff : KeyIndResponse),
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c4 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c27 ∧
      c27.pc = L.hdlExitPC + 27 ∧
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq ans_eff ∧
      (out_R.length ≤ hndlKeyIndAnsBudget S b 0 kq → ans_eff = decR kq out_R) ∧
      c27.data.regs regOutLen ≤ hndlKeyIndAnsBudget S b 0 kq ∧
      BitCodec.encode kq ++ unpackWords w c27.data.mem (c27.data.regs regOutPtr) (c27.data.regs regOutLen) =
        BitCodec.encode (⟨kq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
      ((hmBankBase w ≤ c27.data.regs regOutPtr ∧
        c27.data.regs regOutPtr + wordsFor w (c27.data.regs regOutLen) ≤ hmBankBase w + bankSize) ∨
       (hmDfltBase w ≤ c27.data.regs regOutPtr ∧
        c27.data.regs regOutPtr + wordsFor w (c27.data.regs regOutLen) ≤ hmDfltBase w + 1)) ∧
      (∀ addr, addr < hmDfltBase w → c27.data.mem addr = c.data.mem addr) ∧
      (∀ addr < hmDfltBase w, c27.data.mem addr < 2 ^ w) ∧
      c27.queries = c.queries ∧ (∀ a ∈ c27.touched, a < 8 * bankSz w) ∧ c27.time ≤ c.time + 24 ∧
      ∀ rg : HMReg r_B, rg ∉ ([regALen, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
        c27.data.regs rg = c.data.regs rg := by
    by_cases hGt : 2 ^ 10 < c.data.regs regALen
    · let c6 : HMCfg r_B := ⟨L.hdlExitPC + 6, c4.data, c.time + 5, c.queries, c.touched⟩
      have e4 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c4 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c6 := by
        simpa [c6, c4] using exec_branch_lt_true (spec := MPrimGA ℓ Pt + C) c4
          (by simpa [pre4] using hBr2 0 (by simp)) (by rw [hT1_4, hOL4]; exact hGt) (by dsimp [c4]; omega)
      obtain ⟨c27, ans_eff, eFb, hpc27, hSh, hPres, hOLLe, hPairE, hPtrCase, hMemOut, hq27, hTc27, ht27, hFr27⟩ :=
        hFbSpec.exec (W := MPrimGA ℓ Pt + C) (maxTime := maxTime) (L.hdlExitPC + 6) hFbP kq out_R decR hEncPair c6 rfl
          ((hFr4 _ hm_nm).trans hInv.hZ) ((hFr4 _ hm_nm).trans hInv.hO)
          ((hFr4 _ hm_nm).trans hInv.hW) ((hFr4 _ hm_nm).trans hStg)
          (by dsimp [c6]; rw [hOL4]; exact hGt) (by dsimp [c6]; rw [hM4, hAL4]; exact hUnpQ)
          (by dsimp [c6]; rw [hM4, hOP4, hOL4]; exact hUnpO) (by unfold hmDfltBase; omega) (by dsimp [c6]; omega)
      refine ⟨c27, ans_eff, e4.trans eFb, by simpa using hpc27, hSh, hPres, hOLLe, hPairE,
        hPtrCase.imp (fun ⟨hP1, hP2⟩ => by rw [hP1, hP2]; exact ⟨hOP4 ▸ hPtrLo, hOP4 ▸ hOL4 ▸ hPtrHi⟩) id,
        fun addr ha => (hMemOut addr (Or.inl ha)).trans (congrFun hM4 addr),
        fun addr ha => (hMemOut addr (Or.inl ha)) ▸ hM4 ▸ hInv.hMemFit addr ha, hq27,
        fun a ha => by
          have h1 := hTc27 ha; simp only [c6, Finset.mem_union, Finset.mem_Ico] at h1
          rcases h1 with (hx | ⟨_, _⟩) | ⟨_, _⟩ <;> [exact hInv.hTouched a hx; (unfold hmStageBase at *; omega); (unfold hmDfltBase at *; omega)],
        by dsimp [c6] at ht27; omega, fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact (hFr27 rg (by hm_sub_nm hrg)).trans (hFr4 rg (by hm_sub_nm hrg))⟩
    · let c5 : HMCfg r_B := ⟨L.hdlExitPC + 5, c4.data, c.time + 5, c.queries, c.touched⟩
      let c27 : HMCfg r_B := ⟨L.hdlExitPC + 27, c4.data, c.time + 6, c.queries, c.touched⟩
      have e4 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c4 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c5 := by
        simpa [c5, c4] using exec_branch_lt_false (spec := MPrimGA ℓ Pt + C) c4
          (by simpa [pre4] using hBr2 0 (by simp)) (by rw [hT1_4, hOL4]; omega) (by dsimp [c4]; omega)
      have e5 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c5 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c27 := by
        simpa [c27, c5] using exec_jump (spec := MPrimGA ℓ Pt + C) c5
          (by simpa [pre4, Nat.add_assoc] using hBr2 1 (by simp)) (by dsimp [c5]; omega)
      have hLeAns : out_R.length ≤ hndlKeyIndAnsBudget S b 0 kq := le_trans (by omega) (hFbSpec.ans_ge_min kq)
      exact ⟨c27, decR kq out_R, e4.trans e5, rfl,
        by unfold ShortAnsAt; rw [← hEncPair, List.length_append]; omega,
        fun _ => rfl, by dsimp [c27]; rw [hOL4, hOutLenEq]; exact hLeAns,
        by dsimp [c27]; rw [hM4, hOP4, hOL4, hUnpO]; exact hEncPair,
        Or.inl ⟨by dsimp [c27]; rw [hOP4]; exact hPtrLo, by dsimp [c27]; rw [hOP4, hOL4]; exact hPtrHi⟩,
        fun _ _ => congrFun hM4 _, hM4 ▸ hInv.hMemFit, rfl, hInv.hTouched, by dsimp [c27]; omega,
        fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hFr4 rg (by hm_sub_nm hrg)⟩
  obtain ⟨c27, ans_eff, eMid, hpc27, hSh, hPres, hOLLe, hPairE, hPtrCase, hMem27Eq, hMem27Fit,
    hq27, hTc27, ht27, hFr27⟩ := hMid
  have hOLLeMax : c27.data.regs regOutLen ≤ maxAns := le_trans hOLLe (hFbSpec.ans_le_max kq)
  have hKWF : wordsFor w (BitCodec.encode kq).length ≤ n_ki := le_trans (wordsFor_le_self w _) hkLen
  have hKDiv : (BitCodec.encode kq).length / w ≤ n_ki := le_trans (Nat.div_le_self _ _) hkLen
  have hIOLt := G.hIOLt; have hnLe := G.hnLeIO; have hALe := G.hAnsLeIO
  have ePre6 := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := pre6) hPre6 hpc27 ⟨G.fits_of_lt8 (by unfold hmPrimBufBase; omega), trivial⟩ (by dsimp [pre6]; omega)
  let c33 : HMCfg r_B := ⟨L.hdlExitPC + 33, straightData pre6 c27.data, c27.time + 6, c27.queries, c27.touched⟩
  have hM33 : c33.data.mem = c27.data.mem := straightData_mem_of_no_store pre6 c27.data rfl
  have hFr33 : ∀ rg, rg ∉ ([regSaveOP, regSaveOL, regOutPtr, regOutLen, regStage, regPaused] : List _) →
      c33.data.regs rg = c27.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem pre6 c27.data rg (by simp [pre6, straightWrittenRegs, hrg])
  obtain ⟨hSOP33, hSOL33, hOP33, hOL33, hStg33, hP33⟩ : c33.data.regs regSaveOP = c27.data.regs regOutPtr ∧
      c33.data.regs regSaveOL = c27.data.regs regOutLen ∧ c33.data.regs regOutPtr = hmStageBase w ∧
      c33.data.regs regOutLen = (BitCodec.encode kq).length ∧
      c33.data.regs regStage = hmPrimBufBase w ∧ c33.data.regs regPaused = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [c33, pre6]; hm_sval
      try first | rfl | exact (hFr27 _ hm_nm).trans hStg | exact (hFr27 _ hm_nm).trans hSaveQL | exact (hFr27 _ hm_nm).trans hInv.hO
  have hDivWF : (BitCodec.encode kq).length / w + 1 = wordsFor w ((BitCodec.encode kq).length + 1) := (wordsFor_succ hw0 _).symm
  obtain ⟨c59, eWSL, hpc59, hStg59, hSB59, hMem59, hq59, hTc59, ht59, hFr59⟩ :=
    wordShiftLeft1Code_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw2 hWSL true c33 rfl
      ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hZ))
      ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hO))
      ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hW)) (by rw [hP33]; rfl)
      (G.fits_of_lt8 (by rw [hOL33]; omega))
      (fun j hj => hM33 ▸ hMem27Fit _ (by rw [hOL33] at hj; rw [hOP33]; unfold hmStageBase hmDfltBase; omega))
      (Or.inl (by rw [hOP33, hOL33, hStg33]; unfold hmStageBase hmPrimBufBase; omega))
      (G.fits_of_lt8 (by rw [hOP33, hOL33]; unfold hmStageBase; omega))
      (G.fits_of_lt8 (by rw [hOL33, hStg33]; unfold hmPrimBufBase; omega))
      (by rw [hOL33]; dsimp [c33]; omega)
  simp only [hOP33, hOL33, hStg33, hM33] at hStg59 hSB59 hMem59 hTc59 ht59
  have hUnpStg27 : unpackWords w c27.data.mem (hmStageBase w) (BitCodec.encode kq).length = BitCodec.encode kq :=
    (unpackWords_congr w (hmStageBase w) (BitCodec.encode kq).length fun a ha =>
      hMem27Eq _ (by unfold hmStageBase hmDfltBase at *; omega)).trans hUnpQ
  rw [hUnpStg27] at hMem59
  have eMid4 := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := mid4) hMid4 (by simpa [Nat.add_assoc] using hpc59) trivial (by dsimp [mid4, c33] at ht59 ⊢; omega)
  let c63 : HMCfg r_B := ⟨L.hdlExitPC + 63, straightData mid4 c59.data, c59.time + 4, c59.queries, c59.touched⟩
  have hM63 : c63.data.mem = c59.data.mem := straightData_mem_of_no_store mid4 c59.data rfl
  have hFr63 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regALen, regAOut] : List _) →
      c63.data.regs rg = c59.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem mid4 c59.data rg (by simp [mid4, straightWrittenRegs, hrg])
  have hFr63_c : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regOutPtr, regOutLen, regTmp1, regTmp2,
      regTmp3, regCur, regSrcB, regPaused, regSaveOP, regSaveOL, regStage] : List _) →
      c63.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFr63 rg (by hm_sub_nm hrg)).trans ((hFr59 rg (by hm_sub_nm hrg)).trans
      ((hFr33 rg (by hm_sub_nm hrg)).trans (hFr27 rg (by hm_sub_nm hrg))))
  obtain ⟨hOP63, hOL63, hAL63, hAO63, hStg63⟩ : c63.data.regs regOutPtr = c27.data.regs regOutPtr ∧
      c63.data.regs regOutLen = c27.data.regs regOutLen ∧
      c63.data.regs regALen = (BitCodec.encode kq).length + 1 ∧
      c63.data.regs regAOut = c.data.regs regBSaveOut ∧ c63.data.regs regStage = hmPrimBufBase w := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [c63, mid4]; hm_sval
      first | exact (hFr59 _ hm_nm).trans hSOP33 | exact (hFr59 _ hm_nm).trans hSOL33 | exact hSB59
            | exact (hFr59 _ hm_nm).trans ((hFr33 _ hm_nm).trans (hFr27 _ hm_nm)) | exact hStg59
  set pairBits := BitCodec.encode (⟨.inr kq, ans_eff⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
  have hPairLen : pairBits.length = (BitCodec.encode kq).length + 1 + c27.data.regs regOutLen := by
    change (true :: BitCodec.encode (⟨kq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q')).length = _
    rw [List.length_cons, ← hPairE, List.length_append, unpackWords_length hw0]; omega
  have hOutB4' : c.data.regs regBSaveOut + wordsFor w pairBits.length ≤ 4 * bankSz w := hOutB4 ans_eff hSh
  have hWFPair : wordsFor w ((BitCodec.encode kq).length + 1 + c27.data.regs regOutLen) = wordsFor w pairBits.length := by rw [hPairLen]
  have hWFK1 : wordsFor w ((BitCodec.encode kq).length + 1) ≤ n_ki + 1 := le_trans (wordsFor_le_self w _) (by omega)
  obtain ⟨c108, eCat, hpc108, hSB108, hMem108, hq108, hTc108, ht108, hFr108⟩ :=
    concatPackToACode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw0 hCat c63 rfl
      ((hFr63_c _ hm_nm).trans hInv.hZ) ((hFr63_c _ hm_nm).trans hInv.hO) ((hFr63_c _ hm_nm).trans hInv.hW)
      (Or.inr (by
        rw [hAL63, hAO63, hStg63]
        have := wordsFor_mono w (show (BitCodec.encode kq).length + 1 ≤ pairBits.length by omega)
        unfold hmPrimBufBase; omega))
      (Or.inr (by
        rw [hOP63, hOL63, hAL63, hAO63, hWFPair]
        rcases hPtrCase with ⟨hLo, _⟩ | ⟨hLo, _⟩ <;> [unfold hmBankBase at hLo; unfold hmDfltBase at hLo] <;> omega))
      (G.fits_of_lt8 (by rw [hAL63]; omega))
      (G.fits_of_lt8 (by rw [hAL63, hStg63]; unfold hmPrimBufBase; omega))
      (G.fits_of_lt8 (by rw [hOL63]; omega))
      (G.fits_of_lt8 (by
        rw [hOP63, hOL63]
        rcases hPtrCase with ⟨_, hHi⟩ | ⟨_, hHi⟩ <;> [unfold hmBankBase at hHi; unfold hmDfltBase at hHi] <;> omega))
      (G.fits_of_lt8 (by rw [hAL63, hOL63]; omega))
      (G.fits_of_lt8 (by rw [hAL63, hOL63, hAO63, hWFPair]; omega))
      (by rw [hAL63, hOL63]; dsimp [c63, c33] at ht59 ⊢; omega)
  simp only [hOP63, hOL63, hAL63, hAO63, hStg63] at hSB108 hMem108 hTc108 ht108
  have hQBits63 : unpackWords w c63.data.mem (hmPrimBufBase w) ((BitCodec.encode kq).length + 1) =
      true :: BitCodec.encode kq := by
    rw [hM63, hMem59]
    simpa [List.length_cons] using unpackWords_writeWords_packBits hw0 c27.data.mem (hmPrimBufBase w) (true :: BitCodec.encode kq)
  have hOBits63 : unpackWords w c63.data.mem (c27.data.regs regOutPtr) (c27.data.regs regOutLen) =
      unpackWords w c27.data.mem (c27.data.regs regOutPtr) (c27.data.regs regOutLen) :=
    unpackWords_congr w _ _ fun a ha => by
      rw [hM63, hMem59, writeWords_out _ _ _ _ (by
        rw [packBits_length hw0, List.length_cons]
        rcases hPtrCase with ⟨hLo, hHi⟩ | ⟨hLo, hHi⟩
        · exact Or.inl (by unfold hmBankBase hmPrimBufBase at *; omega)
        · exact Or.inr (by unfold hmDfltBase hmPrimBufBase at *; omega))]
  have hConcatEq : unpackWords w c63.data.mem (hmPrimBufBase w) ((BitCodec.encode kq).length + 1) ++
      unpackWords w c63.data.mem (c27.data.regs regOutPtr) (c27.data.regs regOutLen) = pairBits := by
    rw [hQBits63, hOBits63, List.cons_append, hPairE]; rfl
  rw [hConcatEq] at hSB108 hMem108
  have eTail := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := tail2) hTail2 (by simpa [Nat.add_assoc] using hpc108) ⟨G.fits_of_lt8 (by unfold hmStageBase; omega), trivial⟩
    (by dsimp [tail2, c63, c33] at ht59 ht108 ⊢; omega)
  let c' : HMCfg r_B := ⟨L.advDispPC, straightData tail2 c108.data, c108.time + 3, c108.queries, c108.touched⟩
  have hMC' : c'.data.mem = writeWords c63.data.mem (c.data.regs regBSaveOut) (packBits w pairBits) :=
    (straightData_mem_of_no_store tail2 c108.data rfl).trans hMem108
  have hFrC' : ∀ rg : HMReg r_B,
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2,
        regTmp3, regCur, regSrcB, regPaused, regSaveOP, regSaveOL] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    by_cases hSt : rg = regStage
    · subst hSt; dsimp only [c', tail2]; hm_sval; exact hStg.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (straightData_regs_of_not_mem tail2 c108.data rg (by dsimp only [tail2, straightWrittenRegs]; hm_sub_nm2 hrg hSt)).trans
        ((hFr108 rg (by hm_sub_nm hrg)).trans (hFr63_c rg (by hm_sub_nm2 hrg hSt)))
  have hQEq : c'.queries = c.queries := by
    change c108.queries = c.queries; rw [hq108, show c63.queries = c59.queries from rfl, hq59]; exact hq27
  have hTcC' : ∀ a ∈ c'.touched, a < 8 * bankSz w := fun a ha => by
    have h1 := hTc108 ha; simp only [c63, Finset.mem_union, Finset.mem_Ico] at h1
    rcases h1 with ((h1 | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩
    · have h2 := hTc59 h1; simp only [c33, Finset.mem_union, Finset.mem_Ico] at h2
      rcases h2 with (h2 | ⟨_, _⟩) | ⟨_, _⟩ <;> [exact hTc27 a h2; (unfold hmStageBase at *; omega); (unfold hmPrimBufBase at *; omega)]
    · unfold hmPrimBufBase at *; omega
    · rcases hPtrCase with ⟨_, hHi⟩ | ⟨_, hHi⟩ <;> [unfold hmBankBase at hHi; unfold hmDfltBase at hHi] <;> omega
    · rw [hWFPair] at *; omega
  refine ⟨c', ans_eff, ePre.trans (eMid.trans (ePre6.trans (eWSL.trans (eMid4.trans (eCat.trans eTail))))),
    rfl, hInv.of_frame hFrC' hm_inv_disj
      (hMC' ▸ memFitBelow_writeWords_packBits (hM63 ▸ hMem59 ▸ memFitBelow_writeWords_packBits hMem27Fit _ _) _ _) hTcC' hQEq,
    by dsimp only [c', tail2]; hm_sval,
    by dsimp only [c', tail2]; hm_sval; exact (hFr108 regBSaveRet hm_nm).trans (hFr63_c regBSaveRet hm_nm),
    (straightData_regs_of_not_mem tail2 c108.data regSrcB (by dsimp [tail2, straightWrittenRegs]; exact hm_nm)).trans hSB108,
    hSh, hPres, fun a ha4 => ?_, fun a haLo haHi => ?_, hQEq,
    by dsimp [c', c63, c33] at ht59 ht108 ⊢; omega, hFrC'⟩
  · rw [hMC']
    by_cases hIn : c.data.regs regBSaveOut ≤ a ∧ a < c.data.regs regBSaveOut + (packBits w pairBits).length
    · rw [writeWords_at_in _ _ _ _ hIn.1 hIn.2, writeWords_at_in _ _ _ _ hIn.1 hIn.2]
    · dsimp only [pairBits] at hIn ⊢
      rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega), hM63, hMem59,
        writeWords_out _ _ _ a (Or.inl (by unfold hmPrimBufBase; omega))]
      exact hMem27Eq a (by unfold hmDfltBase; omega)
  · rw [hMC', writeWords_out _ _ _ a (Or.inr (by rw [packBits_length hw0]; unfold hmBankBase at haLo; omega)),
      hM63, hMem59, writeWords_out _ _ _ a (Or.inl (by unfold hmBankBase hmPrimBufBase at *; omega))]
    exact hMem27Eq a (by unfold hmBankBase hmDfltBase at *; omega)

/-- Transfer `BitCodec.decode` on a `Sum` when the decoded tag is `.inl`. -/
theorem decode_sum_inl_transfer {A B₁ B₂ : Type} [BitCodec A] [BitCodec B₁] [BitCodec B₂]
    {bs : List Bool} {a : A} {rem : List Bool}
    (h : BitCodec.decode (α := A ⊕ B₁) bs = some (.inl a, rem)) :
    BitCodec.decode (α := A ⊕ B₂) bs = some (.inl a, rem) := by
  cases bs with
  | nil => simp [BitCodec.decode] at h
  | cons b tl =>
    cases b <;> simp [BitCodec.decode] at h ⊢
    exact h

/-- Shared first 3 instructions of `hmAdvQHandler`: loads word at `regAPtr`, tests bit 0 against `b`,
and lands at `advQHandlerPC + 3` (`b = false`) or `advQHandlerPC + 8` (`b = true`). -/
private theorem hmAdvQHandler_bit0 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L maxTime dPC abortPC advQPC hdlPC : ℕ}
    {p : HMProg r_B} (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hAQP : ProgAt p advQPC (hmAdvQHandler w dPC abortPC advQPC hdlPC))
    (c : HMCfg r_B) (hpc : c.pc = advQPC) (hInv : HMGlobalInv w bankSize Q_L c)
    (b : Bool) (hBit : c.data.mem (c.data.regs regAPtr) &&& 1 = if b then 1 else 0)
    (hTime : c.time + 3 ≤ maxTime) :
    let c' : HMCfg r_B := ⟨if b then advQPC + 8 else advQPC + 3,
      c.data.set regTmp3 (if b then 1 else 0), c.time + 3, c.queries,
      insert (c.data.regs regAPtr) c.touched⟩
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' := by
  dsimp only
  let c2 : HMCfg r_B := ⟨advQPC + 2, c.data.set regTmp3 (if b then 1 else 0),
    c.time + 2, c.queries, insert (c.data.regs regAPtr) c.touched⟩
  have e01 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c2 := by
    have h := hmLoadAnd1_exec (spec := spec) (maxTime := maxTime) G.hw c hpc hInv.hO
      regTmp3 regTmp3 regAPtr hm_ne (hAQP 0 (by simp [hmAdvQHandler])) (hAQP 1 (by simp [hmAdvQHandler])) (by omega)
    simpa only [hmSet_idem, hBit] using h
  have hO2 : c2.data.regs regOne = 1 := by dsimp only [c2]; hm_sval; exact hInv.hO
  cases b
  · exact e01.trans (by
      simpa [c2] using exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c2
        (hAQP 2 (by simp [hmAdvQHandler])) (by rw [hO2]; dsimp [c2]; hm_sval; decide) (by dsimp [c2]; omega))
  · exact e01.trans (by
      simpa [c2] using exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c2
        (hAQP 2 (by simp [hmAdvQHandler])) (by rw [hO2]; dsimp [c2]; hm_sval) (by dsimp [c2]; omega))

/-- Execute `hmAdvQHandler` on an `MPrimGA ℓ Pt` query (`L.advQHandlerPC → 14` in `8` steps). -/
theorem hmAdvQHandler_mprim_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (mpq : (MPrimGA ℓ Pt).Domain) (rem : List Bool) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.advQHandlerPC →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regAPtr < 4 * bankSz w →
    BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) =
      some (.inl mpq, rem) →
    c.time + 8 ≤ maxTime →
    ∃ c' : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
      c'.pc = 14 ∧
      HMGlobalInv w bankSize Q_L c' ∧
      c'.data.regs regTmp1 = c.data.regs regAPtr ∧
      c'.data.regs regTmp2 = c.data.regs regAOut ∧
      c'.data.regs regSrcB = c.data.regs regALen ∧
      c'.data.regs regRCaller = 0 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 8 ∧
      ∀ rg : HMReg r_B,
        rg ∉ ([regTmp1, regTmp2, regTmp3, regSrcB, regRCaller] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hInv hPtrLt hDec hTime
  have hAQP : ProgAt p L.advQHandlerPC (hmAdvQHandler w L.dPC L.abortPC L.advQHandlerPC L.hdlUnitPC) :=
    (hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHeadFalse : ∃ tl, unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl := by
    cases hU : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) with
    | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
    | cons b tl =>
      cases b
      · exact ⟨tl, rfl⟩
      · rw [hU] at hDec; simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
        obtain ⟨_, _, hEq⟩ := hDec; cases hEq
  obtain ⟨tl, hUnp⟩ := hHeadFalse
  have ePre := hmAdvQHandler_bit0 (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) G hAQP c hpc hInv
    false (and_one_of_unpackWords_cons G.hw0 hUnp) (by omega)
  let c3 : HMCfg r_B := ⟨L.advQHandlerPC + 3, c.data.set regTmp3 0, c.time + 3, c.queries,
    insert (c.data.regs regAPtr) c.touched⟩
  let cp4 : HMProg r_B := [.copy regTmp1 regAPtr, .copy regTmp2 regAOut, .copy regSrcB regALen, .copy regRCaller regZero]
  have hCp4 : ProgAt p (L.advQHandlerPC + 3) (cp4 ++ [.jump 14]) := fun j hj => by
    have h := hAQP (3 + j) (by simp [hmAdvQHandler, cp4] at hj ⊢; omega)
    have hj5 : j < 5 := by simpa [cp4] using hj
    interval_cases j <;> simpa [cp4, hmAdvQHandler, Nat.add_assoc] using h
  have eTail := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := cp4) (c := c3) hCp4 rfl trivial (by dsimp [cp4, c3]; omega)
  let c' : HMCfg r_B := ⟨14, straightData cp4 c3.data, c3.time + 5, c.queries, c3.touched⟩
  have hMC' : c'.data.mem = c.data.mem := straightData_mem_of_no_store cp4 c3.data rfl
  have hFrC' : ∀ rg : HMReg r_B, rg ∉ ([regTmp1, regTmp2, regTmp3, regSrcB, regRCaller] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    have h1 := straightData_regs_of_not_mem cp4 c3.data rg (by dsimp only [cp4, straightWrittenRegs]; hm_sub_nm hrg)
    simpa [c', c3, RAMData.set, Function.update_of_ne hrg.2.2.1] using h1
  obtain ⟨hT1, hT2, hSB, hRC⟩ : c'.data.regs regTmp1 = c.data.regs regAPtr ∧ c'.data.regs regTmp2 = c.data.regs regAOut ∧
      c'.data.regs regSrcB = c.data.regs regALen ∧ c'.data.regs regRCaller = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · dsimp only [c', c3, cp4]; hm_sval; try exact hInv.hZ
  exact ⟨c', ePre.trans eTail, rfl,
    hInv.of_frame hFrC' hm_inv_disj (hMC' ▸ hInv.hMemFit)
      (fun a ha => (Finset.mem_insert.1 ha).elim (fun h => by omega) (hInv.hTouched a)) rfl,
    hT1, hT2, hSB, hRC, hMC', rfl, by dsimp [c', c3]; omega, hFrC'⟩

/-- Execute `hmAdvQHandler` on a canonical `keyIndSpec S` query (`true :: BitCodec.encode kq`):
aborts cleanly to `L.abortPC` if `regKiFuel = 0` or the per-kind counter is `0`; otherwise
decrements both, stages `BitCodec.encode kq` at `hmStageBase w`, loads it into `hmBankBase w`,
and jumps to `L.hdlUnitPC` in `≤ 32 * n_ki + 64` steps while preserving Banks `0..3`. -/
theorem hmAdvQHandler_ki_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (kq : KeyIndQuery S) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.advQHandlerPC →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regStage = hmStageBase w →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w →
    c.data.regs regALen = (BitCodec.encode kq).length + 1 →
    (BitCodec.encode kq).length ≤ n_ki →
    wordsFor w (BitCodec.encode kq).length + 1 ≤ bankSize →
    unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      true :: BitCodec.encode kq →
    c.time + (32 * n_ki + 64) ≤ maxTime →
    let k : Fin 2 := keyIndQueryKind kq
    let rCur := if k = 0 then c.data.regs regKiRem0 else c.data.regs regKiRem1
    if c.data.regs regKiFuel = 0 ∨ rCur = 0 then
      ∃ c_ab : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ab ∧
        c_ab.pc = L.abortPC ∧
        HMGlobalInv w bankSize Q_L c_ab ∧
        c_ab.time ≤ c.time + (32 * n_ki + 50)
    else
      ∃ c' : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
        c'.pc = L.hdlUnitPC ∧
        HMGlobalInv w bankSize Q_L c' ∧
        c'.data.regs regStage = hmStageBase w ∧
        c'.data.regs regBSaveOut = c.data.regs regAOut ∧
        c'.data.regs regBSaveRet = c.data.regs regRetIdx ∧
        c'.data.regs regBSaveQL = (BitCodec.encode kq).length ∧
        c'.data.regs regKiFuel = c.data.regs regKiFuel - 1 ∧
        c'.data.regs regKiRem0 =
          (if k = 0 then c.data.regs regKiRem0 - 1 else c.data.regs regKiRem0) ∧
        c'.data.regs regKiRem1 =
          (if k = 1 then c.data.regs regKiRem1 - 1 else c.data.regs regKiRem1) ∧
        unpackWords w c'.data.mem (hmStageBase w) (BitCodec.encode kq).length =
          BitCodec.encode kq ∧
        (∀ a < 4 * bankSz w, c'.data.mem a = c.data.mem a) ∧
        (∀ a < bankSize,
          c'.data.mem (hmBankBase w + a) =
            writeWords (fun i => c.data.mem (hmBankBase w + i)) 0
              ((BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)) a) ∧
        c'.queries = c.queries ∧
        c'.time ≤ c.time + (32 * n_ki + 64) ∧
        ∀ rg : HMReg r_B,
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
            regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel, regKiRem0, regKiRem1] : List _) →
          c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hInv hStg hPtrHi hALen hkLen hInBank hUnp hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hAQP : ProgAt p L.advQHandlerPC (hmAdvQHandler w L.dPC L.abortPC L.advQHandlerPC L.hdlUnitPC) :=
    hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hw2 := G.hw2; have hBP := G.bankPos; have hIOLt := G.hIOLt
  have hnLe := G.hnLeIO; have hBkLt := G.hBankLt
  let sv2 : HMProg r_B := [.copy regBSaveOut regAOut, .copy regBSaveRet regRetIdx]
  let cp2 : HMProg r_B := [.copy regOutPtr regAPtr, .copy regOutLen regALen]
  have hAQP_app : ProgAt p L.advQHandlerPC
      (([.load regTmp3 regAPtr, .bin .and regTmp3 regTmp3 regOne,
         .branch (.eq regTmp3 regOne) (L.advQHandlerPC + 8),
         .copy regTmp1 regAPtr, .copy regTmp2 regAOut, .copy regSrcB regALen,
         .copy regRCaller regZero, .jump L.dPC] : HMProg r_B) ++
       (sv2 ++ (([.branch (.eq regKiFuel regZero) L.abortPC, .bin .sub regKiFuel regKiFuel regOne] : HMProg r_B) ++
        (cp2 ++ (wordShiftRight1PackCode (L.advQHandlerPC + 14) ++
         (([.copy regBSaveQL regSrcB] : HMProg r_B) ++
          (kiKindGuardCode (hmStageBase w) L.abortPC (L.advQHandlerPC + 39) ++
           (ramLoadAtBankCode regStage regBSaveQL (L.advQHandlerPC + 50) ++ [.jump L.hdlUnitPC])))))))) := by
    simpa only [hmAdvQHandler, sv2, cp2, List.append_assoc, List.cons_append, List.nil_append] using hAQP
  obtain ⟨_, hAQ0⟩ := ProgAt.split_append hAQP_app; change ProgAt p (L.advQHandlerPC + 8) _ at hAQ0
  obtain ⟨hSv2, hAQ0'⟩ := ProgAt.split_append hAQ0; rw [Nat.add_assoc] at hAQ0'; change ProgAt p (L.advQHandlerPC + 10) _ at hAQ0'
  obtain ⟨hBrSub, hAQ0''⟩ := ProgAt.split_append hAQ0'; rw [Nat.add_assoc] at hAQ0''; change ProgAt p (L.advQHandlerPC + 12) _ at hAQ0''
  obtain ⟨hCp2, hAQ1⟩ := ProgAt.split_append hAQ0''; rw [Nat.add_assoc] at hAQ1; change ProgAt p (L.advQHandlerPC + 14) _ at hAQ1
  obtain ⟨hWSR, hAQ2⟩ := ProgAt.split_append hAQ1; rw [wordShiftRight1PackCode_length, Nat.add_assoc] at hAQ2
  obtain ⟨hCopy38, hAQ3⟩ := ProgAt.split_append hAQ2; rw [Nat.add_assoc] at hAQ3
  obtain ⟨hKGProg, hAQ4⟩ := ProgAt.split_append hAQ3; rw [kiKindGuardCode_length, Nat.add_assoc] at hAQ4
  obtain ⟨hRLB, hJmp75⟩ := ProgAt.split_append hAQ4; rw [ramLoadAtBankCode_length, Nat.add_assoc] at hJmp75
  have eBit0 := hmAdvQHandler_bit0 (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) G hAQP c hpc hInv
    true (and_one_of_unpackWords_cons hw0 hUnp) (by omega)
  let c8 : HMCfg r_B := ⟨L.advQHandlerPC + 8, c.data.set regTmp3 1, c.time + 3, c.queries,
    insert (c.data.regs regAPtr) c.touched⟩
  have eSv := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := sv2) (c := c8) hSv2 rfl trivial (by dsimp [sv2, c8]; omega)
  let c10 : HMCfg r_B := ⟨L.advQHandlerPC + 10, straightData sv2 c8.data, c.time + 5, c.queries, c8.touched⟩
  have hM10 : c10.data.mem = c.data.mem := straightData_mem_of_no_store sv2 c8.data rfl
  have hFr10 : ∀ rg, rg ∉ ([regTmp3, regBSaveOut, regBSaveRet] : List _) →
      c10.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    have h1 := straightData_regs_of_not_mem sv2 c8.data rg (by dsimp only [sv2, straightWrittenRegs]; hm_sub_nm hrg)
    simpa [c10, c8, RAMData.set, Function.update_of_ne hrg.1] using h1
  have hBO10 : c10.data.regs regBSaveOut = c.data.regs regAOut := by dsimp only [c10, c8, sv2]; hm_sval
  have hBR10 : c10.data.regs regBSaveRet = c.data.regs regRetIdx := by dsimp only [c10, c8, sv2]; hm_sval
  have hTc10 : ∀ a ∈ c10.touched, a < 8 * bankSz w := fun a ha =>
    (Finset.mem_insert.1 ha).elim (fun h => by omega) (hInv.hTouched a)
  dsimp only
  by_cases hFuel0 : c.data.regs regKiFuel = 0
  · simp only [hFuel0, true_or, ↓reduceIte]
    let cAb : HMCfg r_B := ⟨L.abortPC, c10.data, c.time + 6, c.queries, c10.touched⟩
    have eAb : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c10 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cAb := by
      simpa [cAb, c10] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) c10
        (by simpa using hBrSub 0 (by simp)) (by rw [hFr10 _ hm_nm, hFr10 _ hm_nm, hFuel0, hInv.hZ]) (by dsimp [c10]; omega)
    exact ⟨cAb, eBit0.trans (eSv.trans eAb), rfl,
      hInv.of_frame hFr10 hm_inv_disj (hM10 ▸ hInv.hMemFit) hTc10 rfl, by dsimp [cAb]; omega⟩
  · let c11 : HMCfg r_B := ⟨L.advQHandlerPC + 11, c10.data, c.time + 6, c.queries, c10.touched⟩
    have e10 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c10 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c11 := by
      simpa [c11, c10] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) c10
        (by simpa using hBrSub 0 (by simp)) (by rw [hFr10 _ hm_nm, hFr10 _ hm_nm, hInv.hZ]; exact hFuel0) (by dsimp [c10]; omega)
    let c12 : HMCfg r_B := ⟨L.advQHandlerPC + 12, c11.data.set regKiFuel (c.data.regs regKiFuel - 1), c.time + 7, c.queries, c10.touched⟩
    have hFuelFit' : Fits w (c.data.regs regKiFuel - 1) := by have := hInv.hFuelFit; unfold Fits at *; omega
    have e11 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c11 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c12 := by
      simpa [c12, c11] using exec_bin (spec := MPrimGA ℓ Pt + C) (v := c.data.regs regKiFuel - 1) c11
        (by simpa [Nat.add_assoc] using hBrSub 1 (by simp))
        (by dsimp [c11, RAMBinOp.eval]; rw [hFr10 _ hm_nm, hFr10 _ hm_nm, hInv.hO]) hFuelFit' (by dsimp [c11]; omega)
    have e12 := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
      (is := cp2) (c := c12) hCp2 rfl trivial (by dsimp [cp2, c12]; omega)
    let c14 : HMCfg r_B := ⟨L.advQHandlerPC + 14, straightData cp2 c12.data, c.time + 9, c.queries, c10.touched⟩
    have hM14 : c14.data.mem = c.data.mem := (straightData_mem_of_no_store cp2 c12.data rfl).trans hM10
    have hFr14 : ∀ rg, rg ∉ ([regTmp3, regBSaveOut, regBSaveRet, regKiFuel, regOutPtr, regOutLen] : List _) →
        c14.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (straightData_regs_of_not_mem cp2 c12.data rg (by dsimp only [cp2, straightWrittenRegs]; hm_sub_nm hrg)).trans
        ((by simp [c12, c11, RAMData.set, Function.update_of_ne hrg.2.2.2.1] : c12.data.regs rg = c10.data.regs rg).trans
          (hFr10 rg (by hm_sub_nm hrg)))
    obtain ⟨hOP14, hOL14, hFl14, hBO14, hBR14⟩ : c14.data.regs regOutPtr = c.data.regs regAPtr ∧
        c14.data.regs regOutLen = (BitCodec.encode kq).length + 1 ∧
        c14.data.regs regKiFuel = c.data.regs regKiFuel - 1 ∧
        c14.data.regs regBSaveOut = c.data.regs regAOut ∧ c14.data.regs regBSaveRet = c.data.regs regRetIdx := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [c14, c12, c11, cp2]; hm_sval
        try first | exact hFr10 _ hm_nm | exact (hFr10 _ hm_nm).trans hALen | rfl | exact hBO10 | exact hBR10
    have hKWF : wordsFor w (BitCodec.encode kq).length ≤ n_ki := le_trans (wordsFor_le_self w _) hkLen
    have hKDiv : (BitCodec.encode kq).length / w ≤ n_ki := le_trans (Nat.div_le_self _ _) hkLen
    have hPtrHiK : c.data.regs regAPtr + wordsFor w ((BitCodec.encode kq).length + 1) ≤ 4 * bankSz w := hALen ▸ hPtrHi
    obtain ⟨c38, eWSR, hpc38, hStg38, hSB38, hMem38, hq38, hTc38, ht38, hFr38⟩ :=
      wordShiftRight1PackCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw2 hWSR c14 rfl
        ((hFr14 _ hm_nm).trans hInv.hZ) ((hFr14 _ hm_nm).trans hInv.hO) ((hFr14 _ hm_nm).trans hInv.hW)
        (by rw [hOL14]; omega) (G.fits_of_lt8 (by rw [hOL14]; omega))
        (fun j hj => hM14 ▸ hInv.hMemFit _ (by rw [hOL14] at hj; rw [hOP14]; unfold hmDfltBase; omega))
        (Or.inl (by rw [hOP14, hOL14, (hFr14 _ hm_nm).trans hStg]; unfold hmStageBase; omega))
        (G.fits_of_lt8 (by rw [hOP14, hOL14]; omega))
        (G.fits_of_lt8 (by rw [hOL14, (hFr14 _ hm_nm).trans hStg, Nat.add_sub_cancel]; unfold hmStageBase; omega))
        (by rw [hOL14, Nat.add_sub_cancel]; dsimp [c14]; omega)
    simp only [hOP14, hOL14, (hFr14 _ hm_nm).trans hStg, hM14, Nat.add_sub_cancel] at hStg38 hSB38 hMem38 hTc38 ht38
    rw [show unpackWords w c.data.mem (c.data.regs regAPtr) ((BitCodec.encode kq).length + 1) =
        true :: BitCodec.encode kq from hALen ▸ hUnp] at hMem38
    simp only [List.drop_succ_cons, List.drop_zero] at hMem38
    let c39 : HMCfg r_B := ⟨L.advQHandlerPC + 39, c38.data.set regBSaveQL (BitCodec.encode kq).length,
      c38.time + 1, c38.queries, c38.touched⟩
    have e38 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c38 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c39 := by
      simpa [c39, hpc38, show L.advQHandlerPC + 14 + 24 + 1 = L.advQHandlerPC + 39 by omega] using
        exec_copy (spec := MPrimGA ℓ Pt + C) c38
          (by rw [hpc38]; simpa [Nat.add_assoc] using hCopy38 0 (by simp)) hSB38 (by dsimp [c14] at ht38; omega)
    have hM39 : c39.data.mem = writeWords c.data.mem (hmStageBase w) (packBits w (BitCodec.encode kq)) := hMem38
    have hFr39 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB,
        regPaused, regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel] : List _) → c39.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (by simp [c39, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.2.2.2.2.1] : c39.data.regs rg = c38.data.regs rg).trans
        ((hFr38 rg (by hm_sub_nm hrg)).trans (hFr14 rg (by hm_sub_nm hrg)))
    have hFl39 : c39.data.regs regKiFuel = c.data.regs regKiFuel - 1 := by
      dsimp only [c39]; hm_sval; exact (hFr38 _ hm_nm).trans hFl14
    have hStg39 : c39.data.regs regStage = hmStageBase w := by dsimp only [c39]; hm_sval; exact hStg38
    have hBO39 : c39.data.regs regBSaveOut = c.data.regs regAOut := by
      dsimp only [c39]; hm_sval; exact (hFr38 _ hm_nm).trans hBO14
    have hBR39 : c39.data.regs regBSaveRet = c.data.regs regRetIdx := by
      dsimp only [c39]; hm_sval; exact (hFr38 _ hm_nm).trans hBR14
    have hTc39 : ∀ a ∈ c39.touched, a < 8 * bankSz w := fun a ha => by
      have h1 := hTc38 ha; simp only [c14, Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with (ha10 | ⟨_, _⟩) | ⟨_, _⟩ <;> [exact hTc10 a ha10; omega; (unfold hmStageBase at *; omega)]
    have hMem39Fit : ∀ a < hmDfltBase w, c39.data.mem a < 2 ^ w := hM39 ▸ memFitBelow_writeWords_packBits hInv.hMemFit _ _
    have hUnp39 : unpackWords w c39.data.mem (hmStageBase w) (BitCodec.encode kq).length = BitCodec.encode kq :=
      hM39 ▸ unpackWords_writeWords_packBits hw0 c.data.mem (hmStageBase w) (BitCodec.encode kq)
    have hKG := kiKindGuardCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) (kq := kq)
      G.hw.1 (G.fits_of_lt8 (by unfold hmStageBase; omega)) hKGProg c39 rfl
      ((hFr39 _ hm_nm).trans hInv.hZ) ((hFr39 _ hm_nm).trans hInv.hO)
      (hMem39Fit _ (by unfold hmStageBase hmDfltBase; omega)) hUnp39
      (by rw [hFr39 _ hm_nm]; exact hInv.hRem0Fit) (by rw [hFr39 _ hm_nm]; exact hInv.hRem1Fit)
      (by dsimp [c39, c14] at ht38 ⊢; omega)
    dsimp only at hKG; rw [hFr39 regKiRem0 hm_nm, hFr39 regKiRem1 hm_nm] at hKG
    have ePre39 := eBit0.trans (eSv.trans (e10.trans (e11.trans (e12.trans (eWSR.trans e38)))))
    by_cases hCur0 : (if keyIndQueryKind kq = 0 then c.data.regs regKiRem0 else c.data.regs regKiRem1) = 0
    · simp only [hCur0, or_true, ↓reduceIte] at hKG ⊢
      obtain ⟨cAb, eKG, hpcAb, hMemAb, hqAb, hTcAb, htAb, hFrAb⟩ := hKG
      have hFrAllAb : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur,
          regSrcB, regPaused, regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel] : List _) → cAb.data.regs rg = c.data.regs rg :=
        fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                         exact (hFrAb rg (by hm_sub_nm hrg)).trans (hFr39 rg (by hm_sub_nm hrg))
      exact ⟨cAb, ePre39.trans eKG, hpcAb,
        hInv.of_pres_ki (fun rg hrg => hFrAllAb rg (by hm_ki_disj hrg)) (hMemAb ▸ hMem39Fit)
          (fun a ha => (Finset.mem_insert.1 (hTcAb ha)).elim (fun h => by unfold hmStageBase at *; omega) (hTc39 a))
          (hqAb.trans hq38) (((hFrAb _ hm_nm).trans hFl39) ▸ hFuelFit')
          (by rw [hFrAllAb _ hm_nm]; exact hInv.hRem0Fit) (by rw [hFrAllAb _ hm_nm]; exact hInv.hRem1Fit),
        by dsimp [c39, c14] at ht38 htAb; omega⟩
    · simp only [hFuel0, hCur0, or_self, ↓reduceIte] at hKG ⊢
      obtain ⟨c50, eKG, hpc50, hMem50, hq50, hTc50, ht50, hR0_50, hR1_50, hFr50⟩ := hKG
      have hStg50 : c50.data.regs regStage = hmStageBase w := (hFr50 _ hm_nm).trans hStg39
      have hQL50 : c50.data.regs regBSaveQL = (BitCodec.encode kq).length := (hFr50 _ hm_nm).trans (by simp [c39, RAMData.set])
      have hBk50 : c50.data.regs regBank = hmBankBase w := (hFr50 _ hm_nm).trans ((hFr39 _ hm_nm).trans hInv.hBank)
      obtain ⟨c75, eRLB, hpc75, hMem75, hq75, hTc75, ht75, hFr75⟩ :=
        ramLoadAtBankCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
          regStage regBSaveQL (L.advQHandlerPC + 50) hw0
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨hm_ne, hm_ne⟩)
          hRLB c50 (by simpa [Nat.add_assoc] using hpc50)
          ((hFr50 _ hm_nm).trans ((hFr39 _ hm_nm).trans hInv.hZ))
          ((hFr50 _ hm_nm).trans ((hFr39 _ hm_nm).trans hInv.hO))
          ((hFr50 _ hm_nm).trans ((hFr39 _ hm_nm).trans hInv.hW))
          (Or.inr (by rw [hBk50, hStg50, hQL50]; unfold hmBankBase hmStageBase; omega))
          (G.fits_of_lt8 (by rw [hQL50]; omega))
          (G.fits_of_lt8 (by rw [hStg50, hQL50]; unfold hmStageBase; omega))
          (G.fits_of_lt8 (by rw [hBk50, hQL50]; unfold hmBankBase; omega))
          (by rw [hQL50]; dsimp [c39, c14] at ht38 ht50 ⊢; omega)
      rw [hBk50, hStg50, hQL50, hMem50, hUnp39] at hMem75; rw [hBk50, hStg50, hQL50] at hTc75; rw [hQL50] at ht75
      let c' : HMCfg r_B := ⟨L.hdlUnitPC, c75.data, c75.time + 1, c75.queries, c75.touched⟩
      have e75 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c75 = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' := by
        simpa [c'] using exec_jump (spec := MPrimGA ℓ Pt + C) c75
          (by rw [hpc75]; simpa [Nat.add_assoc] using hJmp75 0 (by simp)) (by dsimp [c39, c14] at ht38 ht50 ht75; omega)
      have hFrC' : ∀ rg : HMReg r_B,
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
            regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel, regKiRem0, regKiRem1] : List _) →
          c'.data.regs rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFr75 rg (by hm_sub_nm hrg)).trans ((hFr50 rg (by hm_sub_nm hrg)).trans (hFr39 rg (by hm_sub_nm hrg)))
      have hFlC' : c'.data.regs regKiFuel = c.data.regs regKiFuel - 1 :=
        (hFr75 _ hm_nm).trans ((hFr50 _ hm_nm).trans hFl39)
      have hR0C' : c'.data.regs regKiRem0 = (if keyIndQueryKind kq = 0 then c.data.regs regKiRem0 - 1 else c.data.regs regKiRem0) :=
        (hFr75 _ hm_nm).trans hR0_50
      have hR1C' : c'.data.regs regKiRem1 = (if keyIndQueryKind kq = 1 then c.data.regs regKiRem1 - 1 else c.data.regs regKiRem1) :=
        (hFr75 _ hm_nm).trans hR1_50
      have hQC' : c'.queries = c.queries := hq75.trans (hq50.trans hq38)
      have hMC' : c'.data.mem = writeWords c39.data.mem (hmBankBase w)
          ((BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)) := by simpa [c'] using hMem75
      refine ⟨c', ePre39.trans (eKG.trans (eRLB.trans e75)), rfl,
        hInv.of_pres_ki (fun rg hrg => hFrC' rg (by hm_ki_disj hrg))
          (hMC' ▸ memFitBelow_writeWords_len_packBits hMem39Fit (hmBankBase w)
            (BitCodec.encode kq).length (G.fits_of_lt8 (by omega)) (BitCodec.encode kq))
          (fun a ha => by
            have h1 := hTc75 ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
            rcases h1 with ((rfl | ha50) | ⟨_, _⟩) | ⟨_, _⟩ <;>
              [(unfold hmBankBase; omega);
               exact (Finset.mem_insert.1 (hTc50 ha50)).elim (fun h => by unfold hmStageBase at *; omega) (hTc39 a);
               (unfold hmStageBase at *; omega); (unfold hmBankBase at *; omega)])
          hQC' (hFlC' ▸ hFuelFit')
          (by rw [hR0C']; split_ifs <;> (have := hInv.hRem0Fit; unfold Fits at *; omega))
          (by rw [hR1C']; split_ifs <;> (have := hInv.hRem1Fit; unfold Fits at *; omega)),
        (hFr75 _ hm_nm).trans hStg50,
        (hFr75 _ hm_nm).trans ((hFr50 _ hm_nm).trans hBO39),
        (hFr75 _ hm_nm).trans ((hFr50 _ hm_nm).trans hBR39),
        (hFr75 _ hm_nm).trans hQL50, hFlC', hR0C', hR1C', ?_, ?_, ?_, hQC',
        by dsimp [c', c39, c14] at ht38 ht50 ht75 ⊢; omega, hFrC'⟩
      · refine (unpackWords_congr w (hmStageBase w) (BitCodec.encode kq).length fun a ha => ?_).trans hUnp39
        rw [hMC', writeWords_out _ _ _ (hmStageBase w + a)
          (Or.inr (by simp only [List.length_cons, packBits_length hw0]; unfold hmBankBase hmStageBase at *; omega))]
      · intro a ha4
        rw [hMC', writeWords_out _ _ _ a (Or.inl (by unfold hmBankBase; omega)),
          hM39, writeWords_out _ _ _ a (Or.inl (by unfold hmStageBase; omega))]
      · intro a haBk
        rw [hMC', writeWords_shift]
        let wsK : List ℕ := (BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)
        by_cases hIn : a < wsK.length
        · rw [writeWords_at_in _ 0 wsK a (Nat.zero_le a) (by omega), writeWords_at_in _ 0 wsK a (Nat.zero_le a) (by omega)]
        · rw [writeWords_out _ 0 wsK a (Or.inr (by omega)), writeWords_out _ 0 wsK a (Or.inr (by omega)),
            hM39, writeWords_out _ _ _ (hmBankBase w + a) (Or.inl (by unfold hmBankBase hmStageBase; omega))]

/-- Execute `hmAdvHHandler` (`L.advHHandlerPC → L.finUnitPC` in `7` steps): loads `bVal` into
`hmBankBase w` and sets `regKiSavePh := 2`. -/
theorem hmAdvHHandler_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (bVal : Bool) (rem : List Bool) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.advHHandlerPC →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regAPtr < 4 * bankSz w →
    unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = bVal :: rem →
    c.time + 7 ≤ maxTime →
    ∃ c' : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
      c'.pc = L.finUnitPC ∧
      HMGlobalInv w bankSize Q_L c' ∧
      c'.data.regs regKiSavePh = 2 ∧
      (∀ a < bankSize,
        c'.data.mem (hmBankBase w + a) =
          writeWords (fun i => c.data.mem (hmBankBase w + i)) 0
            (1 :: packBits w (BitCodec.encode bVal)) a) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 7 ∧
      ∀ rg : HMReg r_B,
        rg ∉ ([regTmp1, regTmp2, regKiSavePh] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hInv hPtrLt hUnp hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hAHP := hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hBP := G.bankPos
  have hBLP : ProgAt p L.advHHandlerPC (boolLoadAtBankCode (r_R := rChain) (r_A := r_B)) :=
    (ProgAt.split_append hAHP).1
  have hTailP : ProgAt p (L.advHHandlerPC + 5) [.const regKiSavePh 2, .jump L.finUnitPC] := by
    simpa [boolLoadAtBankCode_length] using (ProgAt.split_append hAHP).2
  obtain ⟨c5, eBL, hpc5, hMem5, hq5, hTc5, ht5, hFr5⟩ :=
    boolLoadAtBankCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
      L.advHHandlerPC (hmBankBase w) (4 * bankSz w) (by have := G.hw.1; omega)
      (G.fits_of_lt8 (by unfold hmBankBase; omega)) hBLP c bVal rem hpc hInv.hO hInv.hBank
      hPtrLt hUnp (by omega)
  have hFit2 : Fits w 2 := G.fits_of_lt8 (by omega)
  have eTail := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := [.const regKiSavePh 2]) (c := c5) hTailP hpc5 ⟨hFit2, trivial⟩
    (by dsimp only [List.length_singleton]; omega)
  let c' : HMCfg r_B := ⟨L.finUnitPC, c5.data.set regKiSavePh 2, c5.time + 2, c5.queries, c5.touched⟩
  have hFrC' : ∀ rg : HMReg r_B, rg ∉ ([regTmp1, regTmp2, regKiSavePh] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    have h1 : c'.data.regs rg = c5.data.regs rg := by
      simp [c', RAMData.set, Function.update_of_ne hrg.2.2]
    exact h1.trans (hFr5 rg hrg.1 hrg.2.1)
  have hTcC' : ∀ a ∈ c'.touched, a < 8 * bankSz w := fun a ha => by
    have h1 := hTc5 ha
    simp only [Finset.mem_union, Finset.mem_Ico] at h1
    rcases h1 with (ha0 | ⟨_, _⟩) | ⟨_, _⟩
    · exact hInv.hTouched a ha0
    · omega
    · unfold hmBankBase at *; omega
  exact ⟨c', eBL.trans eTail, rfl,
    hInv.of_frame hFrC' hm_inv_disj
      (by change ∀ a < hmDfltBase w, c5.data.mem a < 2 ^ w; rw [hMem5]
          exact memFitBelow_writeWords_len_packBits hInv.hMemFit _ 1 (G.fits_of_lt8 (by omega)) _)
      hTcC' hq5,
    by simp [c', RAMData.set], fun a _ => by change c5.data.mem (hmBankBase w + a) = _; rw [hMem5, writeWords_shift],
    hq5, by dsimp [c']; omega, hFrC'⟩

end Handlers

/-! ## §3. Relocated `R`-Phase Halting & Honest Simulation (`hmRPhase_halts`, `hmRPhase_obs`) -/

section RPhaseEngine

/-- Select the `phIdx`-th phase program of `R`. -/
@[expose] def hmPhaseProg (R : OracleRAMTransducer) (phIdx : Fin 3) : RAMProgram R.r :=
  match phIdx.val with | 0 => R.initP | 1 => R.handleP | _ => R.finishP

/-- Entry PC of the `phIdx`-th relocated `R`-phase unit in `hndlMPrim1Prog`. -/
@[expose] def hmPhaseBasePC {r_B : ℕ} (w bankSize : ℕ) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) (phIdx : Fin 3) : ℕ :=
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  match phIdx.val with | 0 => L.initUnitPC | 1 => L.hdlUnitPC | _ => L.finUnitPC

/-- Exit PC of the `phIdx`-th relocated `R`-phase unit in `hndlMPrim1Prog`. -/
@[expose] def hmPhaseExitPC {r_B : ℕ} (w bankSize : ℕ) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) (phIdx : Fin 3) : ℕ :=
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  match phIdx.val with | 0 => L.initExitPC | 1 => L.hdlExitPC | _ => L.finExitPC

/-- Registers outside `R`'s own registers (`fR (embHM hr₀ i)`) that `hmRPhase` may mutate. -/
@[expose] def hmRPhaseMutRegs {r_B : ℕ} : List (HMReg r_B) :=
  [regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
   regCur, regSrcB, regPaused, regRCaller, regCap0, regCap2]

private theorem hmPhase_progAt {r_B : ℕ} (w bankSize inWords maxAns
    qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) (phIdx : Fin 3) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    ProgAt p (hmPhaseBasePC w bankSize R hr₀ p_B phIdx)
      (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize
        (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) L.rQCallPC
        (hmPhaseExitPC w bankSize R hr₀ p_B phIdx) L.abortPC (hmPhaseProg R phIdx)) := by
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  fin_cases phIdx
  · exact hParts.2.2.2.2.2.2.2.1
  · exact hParts.2.2.2.2.2.2.2.2.2.1
  · exact hParts.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `c₀'.data = c₀.data` from `ramStepWithin` returning `pure (.halt outBits c₀')` at a
`.halt` instruction. -/
private theorem halt_stepWithin_data_eq {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {ptr len : Fin r} {outBits : List Bool}
    (hp : p[c.pc]? = some (.halt ptr len))
    (hStep : ramStepWithin (spec := G) w RAMMacros.none T p c = pure (.halt outBits c')) :
    c'.data = c.data := by
  unfold ramStepWithin ramStep at hStep; simp only [hp, ramInstrPreCost] at hStep
  split_ifs at hStep with h1 h2
  · simp only [pure_bind] at hStep; split_ifs at hStep with h3
    · injection hStep with hS; injection hS with _ hC; exact (congrArg RAMCfg.data hC).symm
    · cases hStep
  · cases hStep
  · cases hStep

/-- Helper: `c₀.data.regs outR < bankSize` and `outR + wordsFor w pairLen ≤ bankSize` from
`Finset.Ico` membership of a nonempty encoded `(primSpec + C)` sigma pair. -/
private theorem outR_bounds_of_ico {w bankSize outR : ℕ} (hw : 0 < w) {pairBits : List Bool}
    (hNon : pairBits ≠ [])
    (hOutBk : ∀ x ∈ Finset.Ico outR (outR + (packBits w pairBits).length), x < bankSize) :
    outR < bankSize ∧ outR + wordsFor w pairBits.length ≤ bankSize := by
  have hLenPos : 0 < pairBits.length := List.length_pos_of_ne_nil hNon
  have hWFPos : 0 < wordsFor w pairBits.length := by
    rw [show pairBits.length = (pairBits.length - 1) + 1 by omega, wordsFor_succ hw]; exact Nat.succ_pos _
  have hWFEq : wordsFor w pairBits.length = (packBits w pairBits).length := (packBits_length hw pairBits).symm
  have hLo := hOutBk outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  have hLast := hOutBk (outR + (packBits w pairBits).length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  exact ⟨hLo, by omega⟩

/-- Next source configuration after executing a query instruction on `c₀`. -/
private def hmQueryNextCfg {r₀ : ℕ} (w : ℕ) (c₀ : RAMCfg r₀) (ptr len outR outLen : Fin r₀)
    (bits : List Bool) : RAMCfg r₀ :=
  { pc := c₀.pc + 1
    data := ⟨Function.update c₀.data.regs outLen bits.length,
      writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits)⟩
    time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
    queries := c₀.queries + 1
    touched := c₀.touched ∪
      Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
      Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length) }

/-- Map `ShortAnsAt` for `liftRQuery gq` under `MPrimGA + C` back to `primSpec + C`. -/
private theorem shortAnsAt_unliftRResp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {ansC : C.Domain → ℕ}
    (gq : (primSpec + C).Domain)
    (a : (MPrimGA ℓ Pt + C).Range (liftRQuery (ℓ := ℓ) (Pt := Pt) gq))
    (hShM : ShortAnsAt (MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
      (liftRQuery (ℓ := ℓ) (Pt := Pt) gq) a) :
    ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) gq (unliftRResp gq a) := by
  cases gq with
  | inl pq =>
    rw [shortAnsAt_sum_inl_iff]
    have hM := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansC (.inl pq) a).1 hShM
    dsimp only [MPrimGA, mprimAnsBudget] at hM
    exact (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt)
      primAnsBudget (CryptoVerification.E2E.Abstract.sessPrimAnsBudget ℓ) pq a).1 hM
  | inr cq =>
    exact (shortAnsAt_sum_inr_iff primAnsBudget ansC cq a).2
      ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansC cq a).1 hShM)

/-- Uniform form of `embedChalHndl` on right-summand (`primSpec + C`) queries. -/
private theorem embedChalHndl_inr_eq {ℓ : ℕ} {Pt : Type} {ιC : Type} {C : OracleSpec ιC}
    (gq : (primSpec + C).Domain) :
    embedChalHndl ℓ Pt C (.inr gq) =
      unliftRResp gq <$> (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C))
        (.inr (liftRQuery (ℓ := ℓ) (Pt := Pt) gq)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + C))
          ((MPrimGA ℓ Pt + C).Range (liftRQuery (ℓ := ℓ) (Pt := Pt) gq))) := by
  cases gq <;> exact (id_map _).symm

/-- Preserve `HMGlobalInv` across a `detStep` of a relocated `R`-phase. -/
private theorem hmRPhase_det_inv {r_B w bankSize Q_L r₀ : ℕ} {hr₀ : r₀ ≤ 20}
    {c_L c_L' : HMCfg r_B} {c₀' : RAMCfg r₀}
    (hBkLt : bankSize < bankSz w) (hInv : HMGlobalInv w bankSize Q_L c_L)
    (hFit0' : RAMDataFits w c₀'.data)
    (hFr' : ∀ rg : HMReg r_B, rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (embHM hr₀ i)) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hMem' : ∀ a < bankSize, c_L'.data.mem (hmBankBase w + a) = c₀'.data.mem a)
    (hMemOut' : ∀ a, a < hmBankBase w ∨ hmBankBase w + bankSize ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hqL' : c_L'.queries = c_L.queries)
    (hTc' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (hmBankBase w) (hmBankBase w + bankSize)) :
    HMGlobalInv w bankSize Q_L c_L' :=
  hInv.of_pres
    (fun rg hrg => hFr' rg (by
      simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hm_ne)
      (hmInvRegs_ne_emb hrg))
    (fun a ha => by
      by_cases hIn : hmBankBase w ≤ a ∧ a < hmBankBase w + bankSize
      · have hEq : a = hmBankBase w + (a - hmBankBase w) := by omega
        rw [hEq, hMem' (a - hmBankBase w) (by omega)]; exact hFit0'.2 _
      · rw [hMemOut' a (by omega)]; exact hInv.hMemFit a ha)
    (fun a ha => by
      rcases Finset.mem_union.1 (hTc' ha) with ha0 | haBk
      · exact hInv.hTouched a ha0
      · rw [Finset.mem_Ico] at haBk; unfold hmBankBase at haBk; omega)
    hqL'

/-- Shared `detStep` plumbing for `hmRPhase_halts` and `hmRPhase_obs`. -/
private theorem hmRPhase_det_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize Q_L maxTime T₀ Q₀ Sp₀ fuel : ℕ} {ansC : C.Domain → ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p : HMProg r_B} {p₀ : RAMProgram R.r}
    {basePC phVal : ℕ} {post₀ : List Bool → RAMSnapshot R.r → Prop}
    {c₀ c₀' : RAMCfg R.r} {c_L : HMCfg r_B}
    (hBkLt : bankSize < bankSz w) (hFit0 : RAMDataFits w c₀.data)
    (hInv : HMGlobalInv w bankSize Q_L c_L)
    (hStg : c_L.data.regs regStage = hmStageBase w) (hPh : c_L.data.regs regKiSavePh = phVal)
    (hStep : ramStepWithin (spec := primSpec + C) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀'))
    (hHalts' : ramRunHaltsAt (primSpec + C) w p₀ T₀ Q₀ Sp₀
      (ansBudgetSum primAnsBudget ansC) (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀')
    (ht0' : c₀'.time = c₀.time + 1) (hq0' : c₀'.queries = c₀.queries)
    (hTime : c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ≤ maxTime)
    (hExec : c_L.time + 2 ≤ maxTime → ∃ c_L' : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L' ∧
      c_L'.pc = basePC + callOff2 p₀ c₀'.pc ∧
      (∀ i : Fin R.r, c_L'.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i) ∧
      (∀ rg : HMReg r_B, rg ≠ regTmp1 → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) → c_L'.data.regs rg = c_L.data.regs rg) ∧
      (∀ a < bankSize, c_L'.data.mem (hmBankBase w + a) = c₀'.data.mem a) ∧
      (∀ a, a < hmBankBase w ∨ hmBankBase w + bankSize ≤ a → c_L'.data.mem a = c_L.data.mem a) ∧
      c_L'.time ≤ c_L.time + 2 ∧ c_L'.queries = c_L.queries ∧
      c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (hmBankBase w) (hmBankBase w + bankSize)) :
    ∃ c_L' : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L' ∧
      RAMDataFits w c₀'.data ∧ c_L'.pc = basePC + callOff2 p₀ c₀'.pc ∧ HMGlobalInv w bankSize Q_L c_L' ∧
      c_L'.data.regs regStage = hmStageBase w ∧ c_L'.data.regs regKiSavePh = phVal ∧
      (∀ i : Fin R.r, c_L'.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i) ∧
      (∀ a < bankSize, c_L'.data.mem (hmBankBase w + a) = c₀'.data.mem a) ∧
      c_L'.time + (12 * (T₀ - c₀'.time) + 96 * (Q₀ - c₀'.queries) + 16) ≤
        c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ∧
      (∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
        c_L'.data.mem a = c_L.data.mem a) ∧
      (∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
        c_L'.data.regs rg = c_L.data.regs rg) ∧
      c_L'.data.regs regCap0 = c_L.data.regs regCap0 ∧
      c_L'.data.regs regCap1 = c_L.data.regs regCap1 ∧
      c_L'.data.regs regCap2 = c_L.data.regs regCap2 := by
  have hFit0' : RAMDataFits w c₀'.data := (ramDataFits_ramStepWithin hFit0 (by rw [hStep]; simp)).1 c₀' rfl
  have hT0Lt : c₀.time < T₀ := by cases fuel with | zero => exact False.elim hHalts' | succ _ => have := hHalts'.1; omega
  obtain ⟨c_L', eL, hpc', hRegs', hFr', hMem', hMemOut', htL', hqL', hTc'⟩ := hExec (by omega)
  exact ⟨c_L', eL, hFit0', hpc', hmRPhase_det_inv hBkLt hInv hFit0' hFr' hMem' hMemOut' hqL' hTc',
    (hFr' _ hm_ne hm_ne_emb).trans hStg, (hFr' _ hm_ne hm_ne_emb).trans hPh, hRegs', hMem',
    by rw [hq0']; omega,
    fun a ha4 => hMemOut' a (ha4.elim (fun _ => Or.inl (by unfold hmBankBase; omega))
      (fun _ => Or.inr (by unfold hmBankBase hmStageBase at *; omega))),
    fun rg hrg hni => hFr' rg (fun hEq => hrg (hEq ▸ by simp [hmRPhaseMutRegs])) hni,
    hFr' _ hm_ne hm_ne_emb, hFr' _ hm_ne hm_ne_emb, hFr' _ hm_ne hm_ne_emb⟩

/-- Shared `haltSite` plumbing for `hmRPhase_halts` and `hmRPhase_obs`. -/
private theorem hmRPhase_halt_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize Q_L maxTime T₀ Q₀ exitPC phVal : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p : HMProg r_B} {p₀ : RAMProgram R.r}
    {c₀ c₀' : RAMCfg R.r} {c_L : HMCfg r_B} {ptr len : Fin R.r} {outBits : List Bool}
    (hFit0 : RAMDataFits w c₀.data) (hInv : HMGlobalInv w bankSize Q_L c_L)
    (hStg : c_L.data.regs regStage = hmStageBase w) (hPh : c_L.data.regs regKiSavePh = phVal)
    (hRegs : ∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = c₀.data.regs i)
    (hMem : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = c₀.data.mem a)
    (hpH : p₀[c₀.pc]? = some (.halt ptr len))
    (hStep : ramStepWithin (spec := primSpec + C) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀'))
    (hTime : c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ≤ maxTime)
    (hExec : c_L.time + 6 ≤ maxTime → ∃ c_ex : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ex ∧
      c_ex.pc = exitPC ∧ c_ex.data.mem = c_L.data.mem ∧ c_ex.queries = c_L.queries ∧
      c_ex.touched = c_L.touched ∧ c_ex.time ≤ c_L.time + 6 ∧
      c_ex.data.regs regALen = c₀.data.regs len ∧ hmBankBase w ≤ c_ex.data.regs regAPtr ∧
      c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ hmBankBase w + bankSize ∧
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = outBits ∧
      ∀ rg : HMReg r_B, rg ∉ ([regAPtr, regALen] : List _) → c_ex.data.regs rg = c_L.data.regs rg) :
    ∃ c_ex : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ex ∧
      RAMDataFits w c₀'.data ∧ c_ex.pc = exitPC ∧ HMGlobalInv w bankSize Q_L c_ex ∧
      c_ex.data.regs regStage = hmStageBase w ∧ c_ex.data.regs regKiSavePh = phVal ∧
      hmBankBase w ≤ c_ex.data.regs regAPtr ∧
      c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ hmBankBase w + bankSize ∧
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = outBits ∧
      (∀ i : Fin R.r, c_ex.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i) ∧
      (∀ a < bankSize, c_ex.data.mem (hmBankBase w + a) = c₀'.data.mem a) ∧
      (∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
        c_ex.data.mem a = c_L.data.mem a) ∧
      (∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
        c_ex.data.regs rg = c_L.data.regs rg) ∧
      c_ex.time ≤ c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ∧
      c_ex.data.regs regCap0 = c_L.data.regs regCap0 ∧
      c_ex.data.regs regCap1 = c_L.data.regs regCap1 ∧
      c_ex.data.regs regCap2 = c_L.data.regs regCap2 := by
  have hFit0' : RAMDataFits w c₀'.data := (ramDataFits_ramStepWithin hFit0 (by rw [hStep]; simp)).2 outBits c₀' rfl
  have hDataEq : c₀'.data = c₀.data := halt_stepWithin_data_eq hpH hStep
  obtain ⟨c_ex, eEx, hpcEx, hMemEx, hqEx, hTcEx, htEx, _, hPLo, hPHi, hUnpEx, hFrEx⟩ := hExec (by omega)
  exact ⟨c_ex, eEx, hFit0', hpcEx,
    hInv.of_frame hFrEx hm_inv_disj (hMemEx ▸ hInv.hMemFit) (hTcEx ▸ hInv.hTouched) hqEx,
    (hFrEx _ hm_nm).trans hStg, (hFrEx _ hm_nm).trans hPh, hPLo, hPHi, hUnpEx,
    fun i => (hFrEx _ hm_nm).trans (hDataEq ▸ hRegs i), fun a ha => by rw [hMemEx, hDataEq]; exact hMem a ha,
    fun _ _ => by rw [hMemEx],
    fun rg hrg _ => hFrEx rg (by simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢; exact ⟨hrg.1, hrg.2.1⟩),
    by omega, hFrEx _ hm_nm, hFrEx _ hm_nm, hFrEx _ hm_nm⟩

/-- Shared post-query continuation for both `hmRPhase_halts` and `hmRPhase_obs`, uniform over
`gq : (primSpec + C).Domain`: runs `hCont a'`, `ki_phaseRet_exec`, and `relocCallDisp2_exec`
to step `(c₀, c_L)` to `(hmQueryNextCfg ..., cNext)`. -/
private theorem hmRPhase_query_resume {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T₀ Q₀ : ℕ} {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (phIdx : Fin 3)
    (hQCnt : (advQuerySitesAux 0 (hmPhaseProg R phIdx)).length ≤ 256)
    {c₀ : RAMCfg R.r} {c_L c_q : HMCfg r_B}
    {ptr len outR outLen : Fin R.r} {k : ℕ}
    (gq : (primSpec + C).Domain) (a' : (primSpec + C).Range gq)
    (hk : k < (advQuerySitesAux 0 (hmPhaseProg R phIdx)).length)
    (hSiteEq : (advQuerySitesAux 0 (hmPhaseProg R phIdx))[k]'hk = (c₀.pc, ptr, len, outR, outLen))
    (hFit0 : RAMDataFits w c₀.data)
    (hPh : c_L.data.regs regKiSavePh = phIdx.val)
    (hRegs : ∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = c₀.data.regs i)
    (hMem : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = c₀.data.mem a)
    (hTime : c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ≤ maxTime)
    (hQ1 : c₀.queries + 1 ≤ Q₀)
    (hMemQ : c_q.data.mem = c_L.data.mem) (htQ : c_q.time ≤ c_L.time + 11)
    (hALQ : c_q.data.regs regALen = c₀.data.regs len)
    (hAOutQ : c_q.data.regs regAOut =
      if c₀.data.regs outR < bankSize then c₀.data.regs outR + hmBankBase w else hmBankBase w)
    (hRetQ : c_q.data.regs regRetIdx = k)
    (hFrQ : ∀ rg : HMReg r_B,
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
      c_q.data.regs rg = c_L.data.regs rg)
    {cont : (primSpec + C).Range gq →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg r_B))}
    (hCont : ∀ a : (primSpec + C).Range gq,
      let pairBits := BitCodec.encode (⟨gq, a⟩ : Σ q', (primSpec + C).Range q')
      let capRg : HMReg r_B := hmRQueryCapReg gq
      let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
      Fits w (pairBits.length + 1) →
      hmBankBase w ≤ c_q.data.regs regAOut →
      c_q.data.regs regAOut + wordsFor w pairBits.length ≤ hmBankBase w + bankSize →
      c_q.time + 12 * (1 + wordsFor w (c_q.data.regs regALen) + wordsFor w pairBits.length) + 60 ≤
        maxTime →
      ∃ cN : HMCfg r_B,
        cont a = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cN ∧
        cN.pc = 125 ∧ HMGlobalInv w bankSize Q_L cN ∧
        cN.data.regs regStage = hmStageBase w ∧ cN.data.regs regOutLen = pairBits.length ∧
        cN.data.regs capRg = c_q.data.regs capRg - 1 ∧
        (∀ addr, addr < 6 * bankSz w →
          cN.data.mem addr =
            writeWords c_q.data.mem (c_q.data.regs regAOut) (packBits w pairBits) addr) ∧
        cN.time ≤
          c_q.time + 12 * (1 + wordsFor w (c_q.data.regs regALen) + wordsFor w pairBits.length) + 60 ∧
        ∀ rg : HMReg r_B,
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB,
            regPaused, regRCaller, capRg] : List _) →
          cN.data.regs rg = c_q.data.regs rg)
    (hFitP : Fits w (BitCodec.encode (⟨gq, a'⟩ : Σ q', (primSpec + C).Range q')).length)
    (htNext : (hmQueryNextCfg w c₀ ptr len outR outLen
      (BitCodec.encode (⟨gq, a'⟩ : Σ q', (primSpec + C).Range q'))).time ≤ T₀)
    (hOutBk : ∀ x ∈ Finset.Ico (c₀.data.regs outR)
      (c₀.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a'⟩ : Σ q', (primSpec + C).Range q'))).length),
      x < bankSize) :
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let p₀ := hmPhaseProg R phIdx
    let pairBits := BitCodec.encode (⟨gq, a'⟩ : Σ q', (primSpec + C).Range q')
    let c₀' := hmQueryNextCfg w c₀ ptr len outR outLen pairBits
    let capRg : HMReg r_B := hmRQueryCapReg gq
    ∃ cNext : HMCfg r_B,
      cont a' = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cNext ∧
      RAMDataFits w c₀'.data ∧
      cNext.pc = hmPhaseBasePC w bankSize R hr₀ p_B phIdx + callOff2 p₀ c₀'.pc ∧
      HMGlobalInv w bankSize Q_L cNext ∧
      cNext.data.regs regStage = hmStageBase w ∧
      cNext.data.regs regKiSavePh = phIdx.val ∧
      (∀ i : Fin R.r, cNext.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i) ∧
      (∀ a < bankSize, cNext.data.mem (hmBankBase w + a) = c₀'.data.mem a) ∧
      (∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
        cNext.data.mem a = c_L.data.mem a) ∧
      (∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
        cNext.data.regs rg = c_L.data.regs rg) ∧
      cNext.data.regs capRg = c_L.data.regs capRg - 1 ∧
      (∀ rg : HMReg r_B, rg ∈ ([regCap0, regCap1, regCap2] : List _) → rg ≠ capRg →
        cNext.data.regs rg = c_L.data.regs rg) ∧
      cNext.time + (12 * (T₀ - c₀'.time) + 96 * (Q₀ - c₀'.queries) + 16) ≤
        c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) := by
  intro p p₀ pairBits c₀' capRg
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hPhProg := hmPhase_progAt w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B phIdx
  have hw0 := G.hw0; have hBP := G.bankPos; have hBkLt := G.hBankLt
  have hDispFuel : advDispFuel (advQuerySitesAux 0 p₀).length ≤ 9 :=
    advDispFuel_le_of_lt_pow (w := 9) (by decide) (by dsimp only [p₀]; omega)
  have hWFP : wordsFor w pairBits.length = (packBits w pairBits).length := (packBits_length hw0 pairBits).symm
  obtain ⟨hOutRPos, hOutHiBk⟩ := outR_bounds_of_ico hw0 (by intro hE; cases gq <;> simp [BitCodec.encode] at hE) hOutBk
  have hAOutEq : c_q.data.regs regAOut = c₀.data.regs outR + hmBankBase w := by rw [hAOutQ]; simp only [hOutRPos, ↓reduceIte]
  have htNext' : c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w pairBits).length ≤ T₀ := htNext
  dsimp only [pairBits] at hWFP htNext'
  obtain ⟨c125, eCont, hpc125, hInv125, hStg125, hOL125, hCap125, hMemBk125, ht125, hFr125⟩ :=
    hCont a' (G.fits_succ_of_wordsFor_le_bank (by omega))
      (by rw [hAOutEq]; omega) (by rw [hAOutEq]; omega) (by rw [hALQ]; omega)
  obtain ⟨cDisp, ePRet, hpcDisp, hDataDisp, hqDisp, hTcDisp, htDisp⟩ :=
    ki_phaseRet_exec (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) phIdx
      hParts.2.2.2.2.2.2.1 c125 hpc125 hInv125.hZ hInv125.hO
      ((hFr125 _ (by cases gq <;> exact hm_nm)).trans ((hFrQ _ hm_nm).trans hPh)) (by rw [hALQ] at ht125; omega)
  obtain ⟨cNext, eDisp, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOutLenNext, hFrNext⟩ :=
    relocCallDisp2_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
      (embHM hr₀) regBank (hmBankBase w) bankSize
      (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) L.rQCallPC (hmPhaseExitPC w bankSize R hr₀ p_B phIdx)
      L.abortPC p₀ hPhProg hk hSiteEq (G.fits_of_lt8 (by have := G.hIOLt; dsimp only [p₀]; omega)) cDisp
      (by rw [hpcDisp]; fin_cases phIdx <;> rfl)
      (by rw [hDataDisp, hFr125 _ (by cases gq <;> exact hm_nm), hRetQ]) (by rw [hALQ] at ht125; omega)
  refine ⟨cNext, eCont.trans (ePRet.trans eDisp),
    ⟨fun i => by
      by_cases hi : i = outLen
      · subst hi; simpa [c₀', hmQueryNextCfg, pairBits, Fits] using hFitP
      · simpa [c₀', hmQueryNextCfg, Function.update_of_ne hi] using hFit0.1 i,
     memFit_writeWords_packBits hFit0.2 _ _⟩,
    hpcNext,
    hInv125.of_pres (fun rg hrg => (hFrNext rg (by
      simp only [hmInvRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hm_ne)
      (hmInvRegs_ne_emb hrg outLen)).trans (by rw [hDataDisp]))
      (hMemNext ▸ hDataDisp ▸ hInv125.hMemFit) (hTcNext ▸ hTcDisp ▸ hInv125.hTouched) (hqNext.trans hqDisp),
    (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hStg125),
    (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ (hFr125 _ (by cases gq <;> exact hm_nm)).trans ((hFrQ _ hm_nm).trans hPh)),
    ?_, ?_, ?_, ?_, ?_, ?_,
    by dsimp only [c₀', hmQueryNextCfg]; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP ⊢; omega⟩
  · intro i
    by_cases hi : i = outLen
    · subst hi; rw [hOutLenNext, hDataDisp, hOL125]; simp [c₀', hmQueryNextCfg, pairBits]
    · have hNe : fR (r_A := r_B + 1) (embHM hr₀ i) ≠ fR (embHM hr₀ outLen) := fun hE =>
        hi (embHM_injective hr₀ (Fin.ext (by have hV := congrArg Fin.val hE; simp only [fR, Fin.val_mk] at hV; omega)))
      rw [hFrNext _ hm_ne hNe, hDataDisp, hFr125 _ (by cases gq <;> exact hm_nm), hFrQ _ hm_nm, hRegs i]
      simp [c₀', hmQueryNextCfg, Function.update_of_ne hi]
  · intro a ha
    rw [hMemNext, hDataDisp, hMemBk125 (hmBankBase w + a) (by unfold hmBankBase; omega), hAOutEq]
    dsimp only [c₀', hmQueryNextCfg, pairBits]
    by_cases hIn : c₀.data.regs outR ≤ a ∧
        a < c₀.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a'⟩ : Σ q', (primSpec + C).Range q'))).length
    · rw [writeWords_at_in _ _ _ _ (by omega) (by omega), writeWords_at_in _ _ _ _ hIn.1 hIn.2]; congr 1; omega
    · rw [writeWords_out _ _ _ (hmBankBase w + a) (by omega), writeWords_out _ _ _ a (by omega), hMemQ]; exact hMem a ha
  · intro a ha4
    rw [hMemNext, hDataDisp, hMemBk125 a (by unfold hmStageBase at ha4; omega),
      writeWords_out _ _ _ a (by
        rw [hAOutEq]
        rcases ha4 with _ | _
        · exact Or.inl (by unfold hmBankBase; omega)
        · exact Or.inr (by unfold hmBankBase hmStageBase at *; omega)),
      hMemQ]
  · intro rg hrg hni
    dsimp only [hmRPhaseMutRegs] at hrg
    exact (hFrNext rg (by hm_sub_nm hrg) (hni outLen)).trans
      (by rw [hDataDisp]; exact (hFr125 rg (by cases gq <;> (dsimp only [hmRQueryCapReg]; hm_sub_nm hrg))).trans (hFrQ rg (by hm_sub_nm hrg)))
  · dsimp only [capRg]
    cases gq <;> (dsimp only [hmRQueryCapReg] at hCap125 ⊢; rw [hFrNext _ hm_ne hm_ne, hDataDisp, hCap125, hFrQ _ hm_nm])
  · intro rg hrg hNeCap
    dsimp only [capRg] at hNeCap; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl <;> cases gq <;>
      first | exact absurd rfl hNeCap | exact (hFrNext _ hm_ne hm_ne).trans (by rw [hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm])

/-- Shared `randStep` invariant preservation for `hmRPhase_halts` and `hmRPhase_obs`. -/
private theorem hmRPhase_rand_step {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize Q_L T₀ Q₀ : ℕ} {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20}
    {p₀ : RAMProgram R.r} {basePC phVal : ℕ}
    {c₀ : RAMCfg R.r} {c_L : HMCfg r_B} {s : Fin R.r}
    {c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg R.r}
    {c_L_next : Fin (c₀.data.regs s + 1) → HMCfg r_B}
    (hFit0 : RAMDataFits w c₀.data) (hInv : HMGlobalInv w bankSize Q_L c_L)
    (hStg : c_L.data.regs regStage = hmStageBase w) (hPh : c_L.data.regs regKiSavePh = phVal)
    (hMem : ∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = c₀.data.mem a)
    (htLe : c₀.time + 1 ≤ T₀)
    (hStep : ramStepWithin (spec := primSpec + C) w RAMMacros.none T₀ p₀ c₀ =
      ((liftM (OracleSpec.query (spec := unifSpec + (primSpec + C)) (.inl (c₀.data.regs s))) :
          OracleComp _ _) >>= fun v => pure (.next (c₀_next v))))
    (hNextProps : ∀ v, (c₀_next v).time = c₀.time + 1 ∧ (c₀_next v).queries = c₀.queries ∧
      (c₀_next v).data.mem = c₀.data.mem)
    (hNextL : ∀ v, (c_L_next v).pc = basePC + callOff2 p₀ (c₀_next v).pc ∧
      (∀ i : Fin R.r, (c_L_next v).data.regs (fR (embHM hr₀ i)) = (c₀_next v).data.regs i) ∧
      (∀ rg : HMReg r_B, (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) → (c_L_next v).data.regs rg = c_L.data.regs rg) ∧
      (c_L_next v).data.mem = c_L.data.mem ∧ (c_L_next v).time = c_L.time + 1 ∧
      (c_L_next v).queries = c_L.queries ∧ (c_L_next v).touched = c_L.touched)
    (v : Fin (c₀.data.regs s + 1)) :
    RAMDataFits w (c₀_next v).data ∧ (c_L_next v).pc = basePC + callOff2 p₀ (c₀_next v).pc ∧
    HMGlobalInv w bankSize Q_L (c_L_next v) ∧ (c_L_next v).data.regs regStage = hmStageBase w ∧
    (c_L_next v).data.regs regKiSavePh = phVal ∧
    (∀ i : Fin R.r, (c_L_next v).data.regs (fR (embHM hr₀ i)) = (c₀_next v).data.regs i) ∧
    (∀ a < bankSize, (c_L_next v).data.mem (hmBankBase w + a) = (c₀_next v).data.mem a) ∧
    (c_L_next v).time + (12 * (T₀ - (c₀_next v).time) + 96 * (Q₀ - (c₀_next v).queries) + 16) ≤
      c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ∧
    (c_L_next v).data.mem = c_L.data.mem ∧
    (∀ rg : HMReg r_B, (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) → (c_L_next v).data.regs rg = c_L.data.regs rg) := by
  have hFit0' : RAMDataFits w (c₀_next v).data :=
    (ramDataFits_ramStepWithin hFit0 (by rw [hStep, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩)).1 _ rfl
  obtain ⟨hpc', hRegs', hFr', hMem', htL', hqL', hTc'⟩ := hNextL v
  obtain ⟨ht0', hq0', hM0'⟩ := hNextProps v
  exact ⟨hFit0', hpc',
    hInv.of_pres (fun rg hrg => hFr' rg (hmInvRegs_ne_emb hrg)) (hMem' ▸ hInv.hMemFit) (hTc' ▸ hInv.hTouched) hqL',
    (hFr' _ hm_ne_emb).trans hStg, (hFr' _ hm_ne_emb).trans hPh, hRegs',
    fun a ha => by rw [hMem', hM0']; exact hMem a ha, by omega, hMem', hFr'⟩

/-- **Worst-case halting of any relocated `R`-phase (`hmRPhase_halts`)**:
tracks `c₀` and `c_L` in lockstep along `supportAnsAt (ansBudgetSum (mprimAnsBudget ℓ) ansC)`.
Any cap-0 abort cleanly halts via `hmAbort_exec`; normal halt hands control to `hExit`. -/
theorem hmRPhase_halts {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T₀ Q₀ Sp₀ : ℕ} {ansC : C.Domain → ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (phIdx : Fin 3)
    (hQCnt : (advQuerySitesAux 0 (hmPhaseProg R phIdx)).length ≤ 256)
    (post₀ : List Bool → RAMSnapshot R.r → Prop)
    (P_final : Option (List Bool × HMCfg r_B) → Prop)
    (hAbort : ∀ c_end : HMCfg r_B,
      c_end.queries ≤ Q_L → (∀ a ∈ c_end.touched, a < 8 * bankSz w) →
      P_final (some ([false], c_end))) :
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let p₀ := hmPhaseProg R phIdx
    ∀ (fuel : ℕ) (c₀ : RAMCfg R.r) (c_L : HMCfg r_B),
      ramRunHaltsAt (primSpec + C) w p₀ T₀ Q₀ Sp₀
        (ansBudgetSum primAnsBudget ansC) (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      RAMDataFits w c₀.data →
      c_L.pc = hmPhaseBasePC w bankSize R hr₀ p_B phIdx + callOff2 p₀ c₀.pc →
      HMGlobalInv w bankSize Q_L c_L →
      c_L.data.regs regStage = hmStageBase w →
      c_L.data.regs regKiSavePh = phIdx.val →
      (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = c₀.data.regs i) →
      (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = c₀.data.mem a) →
      c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ≤ maxTime →
      (∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (c_exit : HMCfg r_B),
        post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
        RAMDataFits w c₀'.data →
        c_exit.pc = hmPhaseExitPC w bankSize R hr₀ p_B phIdx →
        HMGlobalInv w bankSize Q_L c_exit →
        c_exit.data.regs regStage = hmStageBase w →
        c_exit.data.regs regKiSavePh = phIdx.val →
        hmBankBase w ≤ c_exit.data.regs regAPtr →
        c_exit.data.regs regAPtr + wordsFor w (c_exit.data.regs regALen) ≤ hmBankBase w + bankSize →
        unpackWords w c_exit.data.mem (c_exit.data.regs regAPtr) (c_exit.data.regs regALen) = outBits →
        (∀ i : Fin R.r, c_exit.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i) →
        (∀ a < bankSize, c_exit.data.mem (hmBankBase w + a) = c₀'.data.mem a) →
        (∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
          c_exit.data.mem a = c_L.data.mem a) →
        (∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
          c_exit.data.regs rg = c_L.data.regs rg) →
        c_exit.time ≤ c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) →
        ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
          (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_exit), P_final res) →
      ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
        (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L), P_final res := by
  intro p p₀ fuel
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
  have hPhProg := hmPhase_progAt w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B phIdx
  have hw0 := G.hw0; have hBP := G.bankPos; have hBkLt := G.hBankLt; have hPow := G.pow16
  induction fuel with
  | zero => intro _ _ hHalts; exact False.elim hHalts
  | succ fuel ih =>
    intro c₀ c_L hHalts hFit0 hpcL hInv hStg hPh hRegs hMem hTime hExit
    have hCls := relocCall2_step_classify (primSpec + C) (MPrimGA ℓ Pt + C)
      (embHM hr₀) (embHM_injective hr₀) (bankReg := regBank) (bankBase := hmBankBase w)
      (bankSize := bankSize) (maxTime_L := maxTime)
      (basePC := hmPhaseBasePC w bankSize R hr₀ p_B phIdx) (qCallPC := L.rQCallPC)
      (exitPC := hmPhaseExitPC w bankSize R hr₀ p_B phIdx) (faultPC := L.abortPC) hw0
      (by unfold hmBankBase; omega) (G.fits_of_lt8 (by unfold hmBankBase; omega)) (G.fits_of_lt8 (by omega))
      hPhProg hHalts hpcL hInv.hZ hRegs hMem hInv.hBank
    cases hCls with
    | detStep c₀' hStep hHalts' ht0' hq0' hExec =>
      obtain ⟨c_L', eL, hFit0', hpc', hInv', hStg', hPh', hRegs', hMem', htLe, hM4, hFrM, _, _, _⟩ :=
        hmRPhase_det_step hBkLt hFit0 hInv hStg hPh hStep hHalts' ht0' hq0' hTime hExec
      rw [eL]
      exact ih c₀' c_L' hHalts' hFit0' hpc' hInv' hStg' hPh' hRegs' hMem' (le_trans htLe hTime)
        (fun outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (hM4 a ha4))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrM rg hrg hni)) (le_trans htE htLe))
    | randStep d s c₀_next _ htLe hStep hHalts' hNextProps hExec =>
      obtain ⟨c_L_next, eL, hNextL⟩ := hExec (by omega)
      rw [eL]; intro res hRes
      simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
      obtain ⟨v, _, hvRes⟩ := hRes
      obtain ⟨hFit0', hpc', hInv', hStg', hPh', hRegs', hMemBk', htLe', hMem', hFr'⟩ :=
        hmRPhase_rand_step (Q₀ := Q₀) hFit0 hInv hStg hPh hMem htLe hStep hNextProps hNextL v
      exact ih (c₀_next v) (c_L_next v) (hHalts' v) hFit0' hpc' hInv' hStg' hPh' hRegs' hMemBk'
        (le_trans htLe' hTime)
        (fun outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (by rw [hMem']))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFr' rg hni)) (le_trans htE htLe')) res hvRes
    | haltSite ptr len outBits c₀' hpH hStep _ _ _ _ hPost hExec =>
      obtain ⟨c_ex, eEx, hFit0', hpcEx, hInvEx, hStgEx, hPhEx, hPLo, hPHi, hUnpEx, hRegsEx, hMemEx,
        hM4Ex, hFrEx, htEx, _, _, _⟩ := hmRPhase_halt_step hFit0 hInv hStg hPh hRegs hMem hpH hStep hTime hExec
      rw [eEx]
      exact hExit outBits c₀' c_ex hPost hFit0' hpcEx hInvEx hStgEx hPhEx hPLo hPHi hUnpEx
        hRegsEx hMemEx hM4Ex hFrEx htEx
    | querySite ptr len outR outLen k gq rem _ hSite hQ1 hPreT hFitQ _ hDec hAns hQStub =>
      obtain ⟨hk, hSiteEq⟩ := hSite
      obtain ⟨c_q, eQStub, hpcQ, hMemQ, hqQ, hTcQ, htQ, hALQ, hPLoQ, hPHiQ, hUnpQ, hAOutQ, hRetQ, hFrQ⟩ :=
        hQStub (G.fits_of_lt8 (by have := G.hIOLt; omega)) (by omega)
      have hInvQ := hInv.of_frame hFrQ hm_inv_disj (hMemQ ▸ hInv.hMemFit) (hTcQ ▸ hInv.hTouched) hqQ
      have hRQ := hmRQueryHandler_exec (ℓ := ℓ) (Pt := Pt) (C := C)
        (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR) (qFuel := qFuel)
        (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime) (R := R) (hr₀ := hr₀) (p_B := p_B)
        G c_q gq rem hpcQ hInvQ ((hFrQ _ hm_nm).trans hStg) hPLoQ hPHiQ
        (by rw [hUnpQ]; exact hDec) (by rw [hALQ]; omega)
      rw [eQStub]; dsimp only at hRQ
      split_ifs at hRQ with hCap
      · obtain ⟨c_ab, eRQ, hpcAb, hInvAb, htAb⟩ := hRQ
        obtain ⟨c_end, eAb, _, hQEnd, hTcEnd, _⟩ := hmAbort_exec (spec := MPrimGA ℓ Pt + C)
          (maxTime := maxTime) G hParts.2.2.2.1 c_ab hpcAb hInvAb (by rw [hALQ] at htAb; omega)
        rw [eRQ, eAb]; intro res hRes
        simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRes; subst hRes
        exact hAbort c_end (by rw [hQEnd]; have := hInvAb.hQSum; omega) hTcEnd
      · obtain ⟨cont, eRQ, hCont⟩ := hRQ
        rw [eRQ]; intro res hRes
        simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
        obtain ⟨a, ha, hResA⟩ := hRes
        simp only [restrictAnsAt, support_map, Set.mem_image] at ha; obtain ⟨⟨aM, hShM⟩, _, rfl⟩ := ha
        obtain ⟨hFitP, _, htNext, hOutBk, hHalts'⟩ := hAns (unliftRResp gq aM) (shortAnsAt_unliftRResp gq aM hShM)
        obtain ⟨cNext, eStep, hFit0', hpcNext, hInvNext, hStgNext, hPhNext, hRegsNext,
          hMemNextBk, hMemNext4, hFrAll, _, _, htNextLe⟩ :=
          hmRPhase_query_resume (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
            (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (R := R) (hr₀ := hr₀) (p_B := p_B)
            G phIdx hQCnt gq (unliftRResp gq aM) hk hSiteEq hFit0 hPh
            hRegs hMem hTime hQ1 hMemQ htQ hALQ hAOutQ hRetQ hFrQ hCont hFitP htNext hOutBk
        rw [eStep] at hResA
        exact ih _ cNext hHalts' hFit0' hpcNext hInvNext hStgNext hPhNext hRegsNext hMemNextBk
          (le_trans htNextLe hTime)
          (fun outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
            hExit outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
              (fun a ha4 => (hM4E a ha4).trans (hMemNext4 a ha4))
              (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrAll rg hrg hni)) (le_trans htE htNextLe))
          res hResA

/-- **Exact honest-oracle simulation of any relocated `R`-phase (`hmRPhase_obs`)**:
under `IsQueryBoundP` caps on `regCap0`, `regCap1`, `regCap2`, the linked phase never aborts
and matches `embedChalHndl ℓ Pt C (ramRunWithin ...) >>= contM` identically under
`restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP)`. -/
theorem hmRPhase_obs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T₀ Q₀ Sp₀ : ℕ} {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    (MP : ModelPrimBundle ℓ Pt)
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (phIdx : Fin 3)
    (hQCnt : (advQuerySitesAux 0 (hmPhaseProg R phIdx)).length ≤ 256)
    (post₀ : List Bool → RAMSnapshot R.r → Prop)
    {α : Type} (fOut : Option (List Bool × HMCfg r_B) → α)
    (contM : List Bool → RAMCfg R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α)
    (dfltM : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α) :
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let p₀ := hmPhaseProg R phIdx
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    ∀ (fuel : ℕ) (c₀ : RAMCfg R.r) (c_L : HMCfg r_B),
      ramRunHaltsAt (primSpec + C) w p₀ T₀ Q₀ Sp₀
        (ansBudgetSum primAnsBudget ansC) (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      RAMDataFits w c₀.data →
      c_L.pc = hmPhaseBasePC w bankSize R hr₀ p_B phIdx + callOff2 p₀ c₀.pc →
      HMGlobalInv w bankSize Q_L c_L →
      c_L.data.regs regStage = hmStageBase w →
      c_L.data.regs regKiSavePh = phIdx.val →
      (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = c₀.data.regs i) →
      (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = c₀.data.mem a) →
      c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ≤ maxTime →
      let rhs := simulateQ (restrictHonest H)
        (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀) >>=
          fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM)
      IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inl _))) (c_L.data.regs regCap0) →
      IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inr _))) (c_L.data.regs regCap1) →
      IsQueryBoundP rhs (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2) →
      (∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (c_exit : HMCfg r_B),
        post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
        some (outBits, c₀') ∈ support (simulateQ (restrictHonest H)
          (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀))) →
        RAMDataFits w c₀'.data →
        c_exit.pc = hmPhaseExitPC w bankSize R hr₀ p_B phIdx →
        HMGlobalInv w bankSize Q_L c_exit →
        c_exit.data.regs regStage = hmStageBase w →
        c_exit.data.regs regKiSavePh = phIdx.val →
        hmBankBase w ≤ c_exit.data.regs regAPtr →
        c_exit.data.regs regAPtr + wordsFor w (c_exit.data.regs regALen) ≤ hmBankBase w + bankSize →
        unpackWords w c_exit.data.mem (c_exit.data.regs regAPtr) (c_exit.data.regs regALen) = outBits →
        (∀ i : Fin R.r, c_exit.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i) →
        (∀ a < bankSize, c_exit.data.mem (hmBankBase w + a) = c₀'.data.mem a) →
        (∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
          c_exit.data.mem a = c_L.data.mem a) →
        (∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
          c_exit.data.regs rg = c_L.data.regs rg) →
        c_exit.time ≤ c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) →
        IsQueryBoundP (simulateQ (restrictHonest H) (contM outBits c₀'))
          (fun q => q matches .inr (.inl (.inl _))) (c_exit.data.regs regCap0) →
        IsQueryBoundP (simulateQ (restrictHonest H) (contM outBits c₀'))
          (fun q => q matches .inr (.inl (.inr _))) (c_exit.data.regs regCap1) →
        IsQueryBoundP (simulateQ (restrictHonest H) (contM outBits c₀'))
          (fun q => q matches .inr (.inr _)) (c_exit.data.regs regCap2) →
        fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_exit) =
          simulateQ (restrictHonest H) (contM outBits c₀')) →
      fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L) =
        rhs := by
  intro p p₀ H fuel
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hPhProg := hmPhase_progAt w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B phIdx
  have hw0 := G.hw0; have hBP := G.bankPos; have hBkLt := G.hBankLt; have hPow := G.pow16
  induction fuel with
  | zero => intro _ _ hHalts; exact False.elim hHalts
  | succ fuel ih =>
    intro c₀ c_L hHalts hFit0 hpcL hInv hStg hPh hRegs hMem hTime rhs hQB0 hQB1 hQB2 hExit
    dsimp only [rhs] at hQB0 hQB1 hQB2 ⊢
    have hCls := relocCall2_step_classify (primSpec + C) (MPrimGA ℓ Pt + C)
      (embHM hr₀) (embHM_injective hr₀) (bankReg := regBank) (bankBase := hmBankBase w)
      (bankSize := bankSize) (maxTime_L := maxTime)
      (basePC := hmPhaseBasePC w bankSize R hr₀ p_B phIdx) (qCallPC := L.rQCallPC)
      (exitPC := hmPhaseExitPC w bankSize R hr₀ p_B phIdx) (faultPC := L.abortPC) hw0
      (by unfold hmBankBase; omega) (G.fits_of_lt8 (by unfold hmBankBase; omega)) (G.fits_of_lt8 (by omega))
      hPhProg hHalts hpcL hInv.hZ hRegs hMem hInv.hBank
    cases hCls with
    | detStep c₀' hStep hHalts' ht0' hq0' hExec =>
      obtain ⟨c_L', eL, hFit0', hpc', hInv', hStg', hPh', hRegs', hMem', htLe, hM4, hFrM, hC0, hC1, hC2⟩ :=
        hmRPhase_det_step hBkLt hFit0 hInv hStg hPh hStep hHalts' ht0' hq0' hTime hExec
      have hRunEq : ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀' := by rw [ramRunWithin, hStep]; simp
      rw [eL, hRunEq]; rw [hRunEq] at hQB0 hQB1 hQB2
      exact ih c₀' c_L' hHalts' hFit0' hpc' hInv' hStg' hPh' hRegs' hMem' (le_trans htLe hTime)
        (hC0.symm ▸ hQB0) (hC1.symm ▸ hQB1) (hC2.symm ▸ hQB2)
        (fun outB c₀E cE hP hMemS hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP (hRunEq ▸ hMemS) hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (hM4 a ha4))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrM rg hrg hni)) (le_trans htE htLe))
    | randStep d s c₀_next _ htLe hStep hHalts' hNextProps hExec =>
      obtain ⟨c_L_next, eL, hNextL⟩ := hExec (by omega)
      have hRunEq : ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          ((liftM (OracleSpec.query (spec := unifSpec + (primSpec + C)) (.inl (c₀.data.regs s))) :
              OracleComp (unifSpec + (primSpec + C)) (Fin (c₀.data.regs s + 1))) >>=
            fun v => ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel (c₀_next v)) := by
        rw [ramRunWithin, hStep]; simp
      have hRhsEq : simulateQ (restrictHonest H)
          (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀) >>=
            fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM) =
          ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (.inl (c₀.data.regs s))) :
              OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (Fin (c₀.data.regs s + 1))) >>= fun v =>
            simulateQ (restrictHonest H)
              (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel (c₀_next v)) >>=
                fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM)) := by
        rw [hRunEq]; simp only [embedChalHndl, simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_assoc]
      rw [hRhsEq] at hQB0 hQB1 hQB2 ⊢
      rw [eL, simulateQ_bind, simulateQ_spec_query, map_bind]; simp only [restrictHonest]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
      obtain ⟨hFit0', hpc', hInv', hStg', hPh', hRegs', hMemBk', htLe', hMem', hFr'⟩ :=
        hmRPhase_rand_step (Q₀ := Q₀) hFit0 hInv hStg hPh hMem htLe hStep hNextProps hNextL v
      exact ih (c₀_next v) (c_L_next v) (hHalts' v) hFit0' hpc' hInv' hStg' hPh' hRegs' hMemBk'
        (le_trans htLe' hTime)
        (by rw [hFr' _ hm_ne_emb]; exact ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 v)
        (by rw [hFr' _ hm_ne_emb]; exact ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 v)
        (by rw [hFr' _ hm_ne_emb]; exact ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 v)
        (fun outB c₀E cE hP hMemS hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP (by
              rw [hRunEq, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff]
              exact ⟨v, by simp [embedChalHndl, restrictHonest], hMemS⟩)
            hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (by rw [hMem']))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFr' rg hni)) (le_trans htE htLe'))
    | haltSite ptr len outBits c₀' hpH hStep _ _ _ _ hPost hExec =>
      obtain ⟨c_ex, eEx, hFit0', hpcEx, hInvEx, hStgEx, hPhEx, hPLo, hPHi, hUnpEx, hRegsEx, hMemEx,
        hM4Ex, hFrEx, htEx, hC0, hC1, hC2⟩ := hmRPhase_halt_step hFit0 hInv hStg hPh hRegs hMem hpH hStep hTime hExec
      have hRunEq : ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          pure (some (outBits, c₀')) := by rw [ramRunWithin, hStep]; simp
      rw [hRunEq, simulateQ_pure, pure_bind] at hQB0 hQB1 hQB2 ⊢; rw [eEx]
      exact hExit outBits c₀' c_ex hPost (by simp [hRunEq]) hFit0' hpcEx hInvEx hStgEx hPhEx hPLo hPHi hUnpEx
        hRegsEx hMemEx hM4Ex hFrEx htEx (hC0.symm ▸ hQB0) (hC1.symm ▸ hQB1) (hC2.symm ▸ hQB2)
    | querySite ptr len outR outLen k gq rem hpQ hSite hQ1 hPreT hFitQ _ hDec hAns hQStub =>
      obtain ⟨hk, hSiteEq⟩ := hSite
      obtain ⟨c_q, eQStub, hpcQ, hMemQ, hqQ, hTcQ, htQ, hALQ, hPLoQ, hPHiQ, hUnpQ, hAOutQ, hRetQ, hFrQ⟩ :=
        hQStub (G.fits_of_lt8 (by have := G.hIOLt; omega)) (by omega)
      have hInvQ := hInv.of_frame hFrQ hm_inv_disj (hMemQ ▸ hInv.hMemFit) (hTcQ ▸ hInv.hTouched) hqQ
      have hRQ := hmRQueryHandler_exec (ℓ := ℓ) (Pt := Pt) (C := C)
        (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR) (qFuel := qFuel)
        (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime) (R := R) (hr₀ := hr₀) (p_B := p_B)
        G c_q gq rem hpcQ hInvQ ((hFrQ _ hm_nm).trans hStg) hPLoQ hPHiQ
        (by rw [hUnpQ]; exact hDec) (by rw [hALQ]; omega)
      have hRunQ : ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          ((OracleSpec.query (spec := unifSpec + (primSpec + C)) (.inr gq) :
              OracleComp (unifSpec + (primSpec + C)) ((primSpec + C).Range gq)) >>= fun a =>
            let b := BitCodec.encode (⟨gq, a⟩ : Σ q', (primSpec + C).Range q')
            let c₀' := hmQueryNextCfg w c₀ ptr len outR outLen b
            if Fits w b.length ∧ Fits w (c₀.data.regs outR + (packBits w b).length) then
              if c₀'.time ≤ T₀ then ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀'
              else pure none else pure none) := by
        rw [ramRunWithin, hm_ramStepWithin_query_eq (G := primSpec + C) hpQ hPreT hFitQ hDec, bind_assoc]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
        dsimp only [hmQueryNextCfg]; split_ifs <;> simp
      have hRhsQ : simulateQ (restrictHonest H)
          (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀) >>=
            fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM) =
          ((OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H)
              (.inr (liftRQuery (ℓ := ℓ) (Pt := Pt) gq)) :
              OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + C) H)
                { a // H (liftRQuery (ℓ := ℓ) (Pt := Pt) gq) a }) >>= fun ⟨a, _⟩ =>
            let b := BitCodec.encode (⟨gq, unliftRResp gq a⟩ : Σ q', (primSpec + C).Range q')
            let c₀' := hmQueryNextCfg w c₀ ptr len outR outLen b
            simulateQ (restrictHonest H)
              (simulateQ (embedChalHndl ℓ Pt C)
                (if Fits w b.length ∧ Fits w (c₀.data.regs outR + (packBits w b).length) then
                  if c₀'.time ≤ T₀ then ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀'
                  else pure none else pure none) >>=
                fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM)) := by
        rw [hRunQ]
        simp only [simulateQ_bind, simulateQ_spec_query, embedChalHndl_inr_eq,
          restrictHonest, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; congr 1
      rw [hRhsQ] at hQB0 hQB1 hQB2 ⊢; dsimp only at hRQ
      split_ifs at hRQ with hCap
      · exfalso; rw [hFrQ _ (by cases gq <;> exact hm_nm)] at hCap
        cases gq with
        | inl _ => have := ((isQueryBoundP_query_bind_iff ..).1 hQB0).1.resolve_left (by simp [liftRQuery]); dsimp [hmRQueryCapReg] at hCap; omega
        | inr _ => have := ((isQueryBoundP_query_bind_iff ..).1 hQB2).1.resolve_left (by simp [liftRQuery]); dsimp [hmRQueryCapReg] at hCap; omega
      obtain ⟨cont, eRQ, hCont⟩ := hRQ
      rw [eQStub, eRQ, simulateQ_bind, simulateQ_spec_query, map_bind]
      simp only [restrictHonest, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨aM, haM⟩ _ => ?_
      obtain ⟨hFitP, hFitOut, htNext, hOutBk, hHalts'⟩ :=
        hAns (unliftRResp gq aM) (shortAnsAt_unliftRResp gq aM (mprimChalHonest_shortAnsAt _ aM haM))
      obtain ⟨cNext, eStep, hFit0', hpcNext, hInvNext, hStgNext, hPhNext, hRegsNext,
        hMemNextBk, hMemNext4, hFrAll, hCapDec, hCapOth, htNextLe⟩ :=
        hmRPhase_query_resume (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR)
          (qFuel := qFuel) (cnt0 := cnt0) (cnt1 := cnt1) (R := R) (hr₀ := hr₀) (p_B := p_B)
          G phIdx hQCnt gq (unliftRResp gq aM) hk hSiteEq hFit0 hPh
          hRegs hMem hTime hQ1 hMemQ htQ hALQ hAOutQ hRetQ hFrQ hCont hFitP htNext hOutBk
      rw [eStep]
      have htNext' : (hmQueryNextCfg w c₀ ptr len outR outLen
          (BitCodec.encode (⟨gq, unliftRResp gq aM⟩ : Σ q', (primSpec + C).Range q'))).time ≤ T₀ := htNext
      have hQ0a := ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 ⟨aM, haM⟩
      have hQ1a := ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 ⟨aM, haM⟩
      have hQ2a := ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 ⟨aM, haM⟩
      simp only [hFitP, hFitOut, and_self, ↓reduceIte, htNext'] at hQ0a hQ1a hQ2a ⊢
      have hCapEqs : cNext.data.regs regCap0 = (if (liftRQuery (ℓ := ℓ) (Pt := Pt) gq) matches .inl (.inl _) then c_L.data.regs regCap0 - 1 else c_L.data.regs regCap0) ∧
          cNext.data.regs regCap1 = c_L.data.regs regCap1 ∧
          cNext.data.regs regCap2 = (if (liftRQuery (ℓ := ℓ) (Pt := Pt) gq) matches .inr _ then c_L.data.regs regCap2 - 1 else c_L.data.regs regCap2) := by
        cases gq with
        | inl _ => exact ⟨hCapDec, hCapOth regCap1 (by simp) hm_ne, hCapOth regCap2 (by simp) hm_ne⟩
        | inr _ => exact ⟨hCapOth regCap0 (by simp) hm_ne, hCapOth regCap1 (by simp) hm_ne, hCapDec⟩
      rw [show (simulateQ (restrictHonest H) (ramExec w p maxTime cNext) >>= fun x => pure (fOut x)) =
          fOut <$> simulateQ (restrictHonest H) (ramExec w p maxTime cNext) by
        simp only [map_eq_bind_pure_comp, Function.comp_def]]
      exact ih _ cNext hHalts' hFit0' hpcNext hInvNext hStgNext hPhNext hRegsNext hMemNextBk
        (le_trans htNextLe hTime)
        (by rw [hCapEqs.1]; cases gq <;> simpa [liftRQuery] using hQ0a)
        (by rw [hCapEqs.2.1]; cases gq <;> simpa [liftRQuery] using hQ1a)
        (by rw [hCapEqs.2.2]; cases gq <;> simpa [liftRQuery] using hQ2a)
        (fun outB c₀E cE hP hMemS hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP (by
              rw [hRunQ, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff]
              refine ⟨unliftRResp gq aM, ?_, by simpa only [hFitP, hFitOut, and_self, ↓reduceIte, htNext'] using hMemS⟩
              rw [embedChalHndl_inr_eq, simulateQ_map, simulateQ_spec_query]
              dsimp only [restrictHonest]; rw [support_map, support_map, Set.mem_image]
              exact ⟨aM, by rw [Set.mem_image]; exact ⟨⟨aM, haM⟩, by simp, rfl⟩, rfl⟩)
            hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (hMemNext4 a ha4))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrAll rg hrg hni)) (le_trans htE htNextLe))

end RPhaseEngine

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimExec
