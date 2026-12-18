/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliCtx, flatCliDfltCtx, flatCliDispR1, flatR1QBufOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatRShift, fc*, embFlatR1, embFlatR2, fAAdv, relocCallUnit2ALen, relocPhaseBitsTight, relocTransducer1BitsTight appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import flatAdvQBridgeCode, flatAdvQRetCode, flatAdvHaltCode, flatPreExitCode, flatR1GameQCode, flatR1GameRetCode appear in public code definitions
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import advUnitLenF, flatLiftStage1ToOut appear in public definitions and signatures
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-! # Flat Bank-`0..3` CLI 2-Stage Prologue Stage-1 Code & Abstract Engines (`FlatSessionPrologueCli1A`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMInstr
  RAMMacros RAMProgram RAMSnapshot TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  decodeOrDefault evalRAMPhase packBits ramInstrBits ramLoad ramStepWithin stepFuel unpackWords
  wordsFor)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (isProtectedCapReg linkRegs
  not_isProtectedCapReg_fA not_isProtectedCapReg_fR regALen regAOut regAPtr regOne regRetIdx
  regSrcB regTmp1 regTmp2 regZero)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispBasePC
  advDispFuel advQuerySitesAux compileAdvUnit progAllowed_append progAllowed_nil zeroWordsCode
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_length
  idxTableCode_progAllowed regHubCaller)
open Computational.Proofs.WordRAM.Link.BankedChainLink (regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InstrSmallC ProgSmallC bankSz
  ctxSlotAddr hrChain idxTableCode_progSmallC immCapC rChain ramInstrBits_sum_le_of_progSmallC
  regSmall_fR_chain slotBase zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (compileAdvUnit_instrSum_le_shifted
  fAShift relocPhaseBitsTight relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (embFlatR1 embFlatR2
  fAAdv fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P fcFuel2P fcHybOwner fcPaused fcR1SavePh
  fcR2SavePh flatCtrl flatExtractCtx768Code flatExtractCtx768Code_length
  flatExtractCtx768Code_progAllowed flatExtractCtx768Code_progSmallC flatHybCallCode
  flatHybCallCode_length flatHybCallCode_progAllowed flatHybCallCode_progSmallC
  flatLoadEmptyCode flatLoadEmptyCode_length flatLoadEmptyCode_progAllowed
  flatLoadEmptyCode_progSmallC flatProlPreCode flatProlPreCode_length flatProlPreCode_progAllowed
  flatProlPreCode_progSmallC flatRShift flatRShift_off_lt not_isProtectedCapReg_embFlatR1
  not_isProtectedCapReg_embFlatR2 not_isProtectedCapReg_flatCtrl regSmall_embFlatR1
  regSmall_embFlatR2 regSmall_flatCtrl relocCallUnit2A relocCallUnit2ALen
  relocCallUnit2A_instrSum_le_sites_immCapC relocCallUnit2A_length relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_length flatAdvHaltCode_progAllowed flatAdvHaltCode_progSmallC flatAdvQBridgeCode
  flatAdvQBridgeCode_length flatAdvQBridgeCode_progAllowed flatAdvQBridgeCode_progSmallC
  flatAdvQRetCode flatAdvQRetCode_length flatAdvQRetCode_progAllowed flatAdvQRetCode_progSmallC
  flatPreExitCode flatPreExitCode_length flatPreExitCode_progAllowed flatPreExitCode_progSmallC
  flatR1GameQCode flatR1GameQCode_length flatR1GameQCode_progAllowed flatR1GameQCode_progSmallC
  flatR1GameRetCode flatR1GameRetCode_length flatR1GameRetCode_progAllowed
  flatR1GameRetCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (advUnitLenF
  compileAdvUnit_length_eq_advUnitLenF compileAdvUnit_progAllowed_bounded flatLiftStage1ToOut
  relocCallUnit2A_progAllowed_bounded zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  flatCliDfltCtx flatCliDispR1 flatCliR1Base flatCliR1Base_lt_immCapC flatCliR1Sz
  flatCliR1Sz_lt_immCapC flatR1QBufOK)
/-! ## §1. Stage-1 Code Layout (`flatCliProlCode`), `ProgAllowed`, & Tight Bit Bound -/
section CliStage1Code
theorem progAllowed_flatten {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (ls : List (RAMProgram r)) (h : ∀ p ∈ ls, ProgAllowed regOK tgtOK p) :
    ProgAllowed regOK tgtOK ls.flatten := by
  induction ls with
  | nil => exact progAllowed_nil regOK tgtOK
  | cons hd tl ih =>
      exact progAllowed_append (h hd List.mem_cons_self)
        (ih fun p hp => h p (List.mem_cons_of_mem _ hp))
theorem instrBits_flatten_le {r : ℕ} {segs : List (RAMProgram r)} {bs : List ℕ}
    (h : List.Forall₂ (fun q b => (q.map ramInstrBits).sum ≤ b) segs bs) :
    (segs.flatten.map ramInstrBits).sum ≤ bs.sum := by
  induction h with
  | nil => exact le_rfl
  | cons h1 _ ih =>
      simpa [List.flatten_cons, List.map_append, List.sum_append] using Nat.add_le_add h1 ih
theorem advDispBasePC_bounds {r_A : ℕ} (p_A : RAMProgram r_A) (b : ℕ) :
    b ≤ advDispBasePC b p_A ∧ advDispBasePC b p_A ≤ b + advUnitLenF p_A := by
  have h1 := compileAdvUnit_length_eq_advUnitLenF p_A b 0 0 0
  unfold compileAdvUnit at h1
  simp only [List.length_append,
    Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvBodyAux_length,
    Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStubsAux_length,
    Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs_length] at h1
  unfold advDispBasePC; omega
private theorem notProt_flatCtrl {r_A : ℕ} (ci : ℕ) (hci : ci < 32) :
    (!isProtectedCapReg (flatCtrl (r_A := r_A) ci hci)) = true := by
  rw [not_isProtectedCapReg_flatCtrl ci hci]; rfl
private theorem lt_immCapC_of_le2 {n : ℕ} (h : n ≤ 2) : n < immCapC :=
  lt_of_le_of_lt h (by unfold immCapC; decide)
/-! ### Shared `ProgAllowed` / `ramInstrBits` Segment Helpers -/
section SharedCodeHelpers
variable {r_A : ℕ}
theorem flatCli_pa_r1 {tgtOK : ℕ → Prop} {r1Base r1Sz r₁ uPC rPC ePC faultPC : ℕ} (hr₁ : r₁ ≤ 256)
    (p₀ : RAMProgram r₁) (hR : tgtOK rPC) (hE : tgtOK ePC) (hF : tgtOK faultPC)
    (hIn : ∀ t, uPC ≤ t → t ≤ uPC + relocCallUnit2ALen p₀ → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 r1Base r1Sz uPC rPC ePC faultPC p₀) :=
  relocCallUnit2A_progAllowed_bounded _ _ (not_isProtectedCapReg_embFlatR1 hr₁) _ _ _ _ _ _ p₀
    hR hE hF hIn
theorem flatCli_pa_r2 {tgtOK : ℕ → Prop} {w r₂ uPC rPC ePC faultPC : ℕ} (hr₂ : r₂ ≤ 256)
    (p₀ : RAMProgram r₂) (hR : tgtOK rPC) (hE : tgtOK ePC) (hF : tgtOK faultPC)
    (hIn : ∀ t, uPC ≤ t → t ≤ uPC + relocCallUnit2ALen p₀ → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀) :=
  relocCallUnit2A_progAllowed_bounded _ _ (not_isProtectedCapReg_embFlatR2 hr₂) _ _ _ _ _ _ p₀
    hR hE hF hIn
theorem flatCli_pa_adv {tgtOK : ℕ → Prop} {bPC qPC hPC fPC : ℕ} (p_A : RAMProgram r_A)
    (hQ : tgtOK qPC) (hH : tgtOK hPC) (hF : tgtOK fPC)
    (hIn : ∀ t, bPC ≤ t → t ≤ bPC + advUnitLenF p_A → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        bPC qPC hPC fPC p_A) :=
  compileAdvUnit_progAllowed_bounded _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ => by simp only [fAAdv, fAShift, not_isProtectedCapReg_fA, Bool.not_false])
    rfl rfl rfl rfl rfl hQ hH hF fun t h1 h2 => by
      rw [compileAdvUnit_length_eq_advUnitLenF] at h2; exact hIn t h1 h2
theorem flatCli_pa_idx3 {tgtOK : ℕ → Prop} {kR : Fin (linkRegs rChain (flatRShift + r_A))}
    {t0 t1 t2 fPC : ℕ} (hF : tgtOK fPC) (h0 : tgtOK t0) (h1 : tgtOK t1) (h2 : tgtOK t2) :
    ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK
      (idxTableCode kR regTmp1 0 [t0, t1, t2] fPC) :=
  idxTableCode_progAllowed _ _ rfl hF 0 _ fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
theorem flatCli_bits_sm {q : RAMProgram (linkRegs rChain (flatRShift + r_A))} {n : ℕ}
    (hq : ProgSmallC q) (hn : q.length ≤ n := by exact le_rfl) :
    (q.map ramInstrBits).sum ≤ 500 * n :=
  le_trans (ramInstrBits_sum_le_of_progSmallC hq) (Nat.mul_le_mul_left 500 hn)
theorem flatCli_bits_r1 {r1Base r1Sz r₁ uPC rPC ePC fPC : ℕ} (hr₁ : r₁ ≤ 256) (p₀ : RAMProgram r₁)
    (hB1 : r1Base < immCapC) (hSz1 : r1Sz < immCapC) (hU : uPC + relocCallUnit2ALen p₀ < immCapC)
    (hR : rPC < immCapC) (hE : ePC < immCapC) (hF : fPC < immCapC) :
    ((relocCallUnit2A (embFlatR1 (r_A := r_A) hr₁) fcBank1 r1Base r1Sz
      uPC rPC ePC fPC p₀).map ramInstrBits).sum ≤ relocPhaseBitsTight p₀ :=
  relocCallUnit2A_instrSum_le_sites_immCapC _ _ _ _ _ _ _ _ _
    (regSmall_embFlatR1 hr₁) (regSmall_flatCtrl 5 (by decide)) hB1 hSz1 hU hR hE hF
theorem flatCli_bits_r2 {w r₂ uPC rPC ePC fPC : ℕ} (hr₂ : r₂ ≤ 256) (p₀ : RAMProgram r₂)
    (hB2 : 2 * bankSz w < immCapC) (hU : uPC + relocCallUnit2ALen p₀ < immCapC)
    (hR : rPC < immCapC) (hE : ePC < immCapC) (hF : fPC < immCapC) :
    ((relocCallUnit2A (embFlatR2 (r_A := r_A) hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uPC rPC ePC fPC p₀).map ramInstrBits).sum ≤ relocPhaseBitsTight p₀ :=
  relocCallUnit2A_instrSum_le_sites_immCapC _ _ _ _ _ _ _ _ _
    (regSmall_embFlatR2 hr₂) (regSmall_flatCtrl 6 (by decide)) hB2 (by omega) hU hR hE hF
theorem flatCli_bits_adv {bPC qPC hPC fPC : ℕ} (p_A : RAMProgram r_A)
    (hB : bPC + advUnitLenF p_A < 2 ^ 198) (hQ : qPC < 2 ^ 198)
    (hH : hPC < 2 ^ 198) (hF : fPC < 2 ^ 198) :
    ((compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      bPC qPC hPC fPC p_A).map ramInstrBits).sum ≤ 512 * (p_A.map ramInstrBits).sum + 456 :=
  compileAdvUnit_instrSum_le_shifted flatRShift_off_lt _ _ _ _ p_A
    (by
      change bPC + (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx
        regTmp1 regSrcB bPC qPC hPC fPC p_A).length < 2 ^ 198
      rw [compileAdvUnit_length_eq_advUnitLenF]; exact hB) hQ hH hF
theorem flatCli_bits_idx3 {ci : ℕ} (hci : ci < 32) {t0 t1 t2 fPC : ℕ}
    (hF : fPC < immCapC) (h0 : t0 < immCapC) (h1 : t1 < immCapC) (h2 : t2 < immCapC) :
    ((idxTableCode (flatCtrl (r_A := r_A) ci hci) regTmp1 0 [t0, t1, t2] fPC).map
      ramInstrBits).sum ≤ 500 * 7 :=
  flatCli_bits_sm (idxTableCode_progSmallC (regKey := flatCtrl ci hci) (regTmp := regTmp1)
    (startIdx := 0) (tgts := [t0, t1, t2]) (faultPC := fPC) (regSmall_flatCtrl ci hci)
    (regSmall_sys _) (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hF
    fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption) (by rw [idxTableCode_length]; rfl)
theorem flatCli_dispPC_bounds {r₀ : ℕ} (uPC : ℕ) (p₀ : RAMProgram r₀) :
    uPC ≤ relocCallDispPC2 uPC p₀ ∧ relocCallDispPC2 uPC p₀ ≤ uPC + relocCallUnit2ALen p₀ := by
  unfold relocCallDispPC2 relocCallUnit2ALen; dsimp only; omega
/-- Shared instruction count of the `R₁ + Adv` 8-segment core block. -/
@[expose] def flatCliR1AdvLen (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) : ℕ :=
  relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP + 122
/-- Shared `R₁ + Adv` 8-segment code block reused by Stage-1 `flatCliProlCodeAt` and
Stage-2 `flatCliSubCodeAt`. -/
@[expose] def flatCliR1AdvBlock (w slotWords : ℕ) (r1InHi3 : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (uR1InitPC r1QPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  let r1Base := flatCliR1Base w slotWords r1InHi3
  let r1Sz := flatCliR1Sz w slotWords r1InHi3
  let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
  let advQBridgePC := loadAdvPC + 2 + advUnitLenF p_A
  let advQRetPC := advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP
  let r1HaltPC := advQRetPC + 64 + relocCallUnit2ALen R₁.finishP
  List.flatten [
    relocCallUnit2A (embFlatR1 hr₁) fcBank1 r1Base r1Sz uR1InitPC r1QPC loadAdvPC faultPC R₁.initP,
    flatLoadEmptyCode 0,
    compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      (loadAdvPC + 2) advQBridgePC (advQRetPC + 52) faultPC p_A,
    flatAdvQBridgeCode w slotWords r1Base 1 advQBridgePC (advQRetPC + 58) fcFuel1A fcR1SavePh,
    relocCallUnit2A (embFlatR1 hr₁) fcBank1 r1Base r1Sz
      (advQBridgePC + 56) r1QPC advQRetPC faultPC R₁.handleP,
    flatAdvQRetCode w slotWords advQRetPC (advDispBasePC (loadAdvPC + 2) p_A),
    flatAdvHaltCode r1Base 2 (advQRetPC + 52) fcBit1 fcR1SavePh,
    relocCallUnit2A (embFlatR1 hr₁) fcBank1 r1Base r1Sz
      (advQRetPC + 64) r1QPC r1HaltPC faultPC R₁.finishP ]
@[simp] theorem flatCliR1AdvBlock_length (w slotWords : ℕ) (r1InHi3 : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (uR1InitPC r1QPC faultPC : ℕ) :
    (flatCliR1AdvBlock w slotWords r1InHi3 p_A R₁ hr₁ uR1InitPC r1QPC faultPC).length =
      flatCliR1AdvLen p_A R₁ := by
  unfold flatCliR1AdvBlock flatCliR1AdvLen
  simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    relocCallUnit2A_length, flatLoadEmptyCode_length, compileAdvUnit_length_eq_advUnitLenF,
    flatAdvQBridgeCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length]
  omega
theorem flatCliR1AdvBlock_progAllowed {tgtOK : ℕ → Prop} (w slotWords : ℕ) (r1InHi3 : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (uR1InitPC r1QPC faultPC : ℕ) (hQ : tgtOK r1QPC) (hF : tgtOK faultPC)
    (hIn : ∀ t, uR1InitPC ≤ t → t ≤ uR1InitPC + flatCliR1AdvLen p_A R₁ → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatCliR1AdvBlock w slotWords r1InHi3 p_A R₁ hr₁ uR1InitPC r1QPC faultPC) := by
  unfold flatCliR1AdvLen at hIn; unfold flatCliR1AdvBlock
  extract_lets r1Base r1Sz loadAdvPC advQBridgePC advQRetPC r1HaltPC
  have hS : ∀ a b, uR1InitPC ≤ a → b ≤ r1HaltPC → ∀ t, a ≤ t → t ≤ b → tgtOK t :=
    fun _ _ h1 h2 t ht1 ht2 => hIn t (by omega) (by omega)
  have hR1 : ∀ (uPC ePC : ℕ) (p₀ : RAMProgram R₁.r),
      uR1InitPC ≤ ePC → ePC ≤ r1HaltPC → uR1InitPC ≤ uPC → uPC + relocCallUnit2ALen p₀ ≤ r1HaltPC →
      ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg)
        tgtOK (relocCallUnit2A (embFlatR1 hr₁) fcBank1 r1Base r1Sz uPC r1QPC ePC faultPC p₀) :=
    fun uPC ePC p₀ h1 h2 h3 h4 => flatCli_pa_r1 hr₁ p₀ hQ (hIn ePC h1 (by omega)) hF (hS uPC _ h3 h4)
  refine progAllowed_flatten _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have hA := advDispBasePC_bounds p_A (loadAdvPC + 2)
  exact ⟨hR1 _ _ _ (by omega) (by omega) (by omega) (by omega),
    flatLoadEmptyCode_progAllowed _,
    flatCli_pa_adv p_A (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) hF
      (hS _ _ (by omega) (by omega)),
    flatAdvQBridgeCode_progAllowed _ _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (hIn _ (by omega) (by omega)) (hS _ _ (by omega) (by omega)),
    hR1 _ _ _ (by omega) (by omega) (by omega) (by omega),
    flatAdvQRetCode_progAllowed _ _ _ _ (hIn _ (by omega) (by omega)) (hS _ _ (by omega) (by omega)),
    flatAdvHaltCode_progAllowed _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (hS _ _ (by omega) (by omega)),
    hR1 _ _ _ (by omega) (by omega) (by omega) (by omega)⟩
theorem flatCliR1AdvBlock_instrBits_le {w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (r1InHi3 : Bool) (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (uR1InitPC r1QPC faultPC : ℕ)
    (hEnd : uR1InitPC + flatCliR1AdvLen p_A R₁ + 10 < immCapC)
    (hQ : r1QPC < immCapC) (hF : faultPC < immCapC) :
    ((flatCliR1AdvBlock w slotWords r1InHi3 p_A R₁ hr₁ uR1InitPC r1QPC faultPC).map
      ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ + 61456 := by
  have hR1B := flatCliR1Base_lt_immCapC G_geom r1InHi3
  have hR1S := flatCliR1Sz_lt_immCapC G_geom r1InHi3
  have hImm : immCapC ≤ 2 ^ 198 := by unfold immCapC; decide
  unfold flatCliR1AdvLen at hEnd; unfold flatCliR1AdvBlock
  extract_lets r1Base r1Sz loadAdvPC advQBridgePC advQRetPC r1HaltPC
  refine le_trans (instrBits_flatten_le (bs := [relocPhaseBitsTight R₁.initP, 500 * 2,
    512 * (p_A.map ramInstrBits).sum + 456, 500 * 56, relocPhaseBitsTight R₁.handleP,
    500 * 52, 500 * 12, relocPhaseBitsTight R₁.finishP]) ?_)
    (by clear * -; simp only [List.sum_cons, List.sum_nil]; unfold relocTransducer1BitsTight; omega)
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
  exact ⟨flatCli_bits_r1 hr₁ _ hR1B hR1S (by omega) hQ (by omega) hF,
    flatCli_bits_sm (flatLoadEmptyCode_progSmallC (lt_immCapC_of_le2 (by decide)))
      (flatLoadEmptyCode_length _).le,
    flatCli_bits_adv p_A (by omega) (by omega) (by omega) (lt_of_lt_of_le hF hImm),
    flatCli_bits_sm (flatAdvQBridgeCode_progSmallC G_geom fcFuel1A fcR1SavePh
      (regSmall_flatCtrl 7 (by decide)) (regSmall_flatCtrl 16 (by decide))
      hR1B (lt_immCapC_of_le2 (by decide)) (by omega) (by omega))
      (flatAdvQBridgeCode_length _ _ _ _ _ _ _ _).le,
    flatCli_bits_r1 hr₁ _ hR1B hR1S (by omega) hQ (by omega) hF,
    flatCli_bits_sm (flatAdvQRetCode_progSmallC G_geom
      (by have := (advDispBasePC_bounds p_A (loadAdvPC + 2)).2; omega) (by omega))
      (flatAdvQRetCode_length _ _ _ _).le,
    flatCli_bits_sm (flatAdvHaltCode_progSmallC fcBit1 fcR1SavePh
      (regSmall_flatCtrl 4 (by decide)) (regSmall_flatCtrl 16 (by decide))
      hR1B (lt_immCapC_of_le2 (by decide)) (by omega)) (flatAdvHaltCode_length _ _ _ _ _).le,
    flatCli_bits_r1 hr₁ _ hR1B hR1S (by omega) hQ (by omega) hF⟩
/-- Shared `87`-instruction hybrid-call + phase-dispatch tail reused by `flatCliProlCodeAt` and
`flatCliSubCodeAt`. -/
@[expose] def flatCliHybDispatchBlock (isCoin : Bool) (w callerBase afterDPC : ℕ)
    (r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  List.flatten [
    [ .const fcHybOwner 0, .jump (hybEntryPC + 3),
      .const fcHybOwner 1, .const (regHubCaller hrChain) callerBase ],
    flatHybCallCode isCoin w afterDPC (hybEntryPC + 4) (hybEntryPC + 72),
    [ .branch (.eq fcHybOwner regZero) (hybEntryPC + 80) ],
    idxTableCode fcR2SavePh regTmp1 0 [r2D0, r2D1, r2D2] faultPC,
    idxTableCode fcR1SavePh regTmp1 0 [r1D0, r1D1, r1D2] faultPC ]
@[simp] theorem flatCliHybDispatchBlock_length (isCoin : Bool) (w callerBase afterDPC : ℕ)
    (r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC : ℕ) :
    (flatCliHybDispatchBlock (r_A := r_A) isCoin w callerBase afterDPC
      r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC).length = 87 := by
  unfold flatCliHybDispatchBlock
  simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, flatHybCallCode_length, idxTableCode_length]; omega
theorem flatCliHybDispatchBlock_progAllowed {tgtOK : ℕ → Prop} (isCoin : Bool)
    (w callerBase afterDPC r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC : ℕ)
    (hAfter : tgtOK (afterDPC + 45)) (hF : tgtOK faultPC)
    (hR20 : tgtOK r2D0) (hR21 : tgtOK r2D1) (hR22 : tgtOK r2D2)
    (hR10 : tgtOK r1D0) (hR11 : tgtOK r1D1) (hR12 : tgtOK r1D2)
    (hIn : ∀ t, hybEntryPC ≤ t → t ≤ hybEntryPC + 87 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatCliHybDispatchBlock isCoin w callerBase afterDPC
        r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC) := by
  have pHC : isProtectedCapReg (regHubCaller (r_A := flatRShift + r_A) hrChain) = false := by
    simp only [regHubCaller, not_isProtectedCapReg_fR]
  refine progAllowed_flatten _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, flatHybCallCode_progAllowed _ _ _ _ _ hAfter (hIn _ (by omega) (by omega))
      (fun t h1 h2 => hIn t (by omega) (by omega)),
    ?_, flatCli_pa_idx3 hF hR20 hR21 hR22, flatCli_pa_idx3 hF hR10 hR11 hR12⟩
  · simp only [ProgAllowed, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, InstrAllowed, fcHybOwner, notProt_flatCtrl, pHC, Bool.not_false, true_and, and_true]
    exact hIn _ (by omega) (by omega)
  · simp only [ProgAllowed, List.mem_singleton, forall_eq, InstrAllowed]
    exact hIn _ (by omega) (by omega)
theorem flatCliHybDispatchBlock_instrBits_le {w slotWords callerBase afterDPC : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool)
    (r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC : ℕ)
    (hCB : callerBase < immCapC) (hAfter45 : afterDPC + 45 < immCapC)
    (hEnd : hybEntryPC + 90 < immCapC) (hF : faultPC < immCapC)
    (hR20 : r2D0 < immCapC) (hR21 : r2D1 < immCapC) (hR22 : r2D2 < immCapC)
    (hR10 : r1D0 < immCapC) (hR11 : r1D1 < immCapC) (hR12 : r1D2 < immCapC) :
    ((flatCliHybDispatchBlock (r_A := r_A) isCoin w callerBase afterDPC
      r2D0 r2D1 r2D2 r1D0 r1D1 r1D2 hybEntryPC faultPC).map ramInstrBits).sum ≤ 500 * 87 := by
  refine le_trans (instrBits_flatten_le (bs := [500 * 4, 500 * 68, 500 * 1, 500 * 7, 500 * 7]) ?_)
    (by decide)
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
  exact ⟨flatCli_bits_sm (by simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, InstrSmallC, fcHybOwner, regHubCaller, regSmall_flatCtrl,
      regSmall_fR_chain, lt_immCapC_of_le2 (by decide : 0 ≤ 2),
      lt_immCapC_of_le2 (by decide : 1 ≤ 2), hCB, true_and, and_true]; omega),
    flatCli_bits_sm (flatHybCallCode_progSmallC G_geom isCoin hAfter45 (by omega) (by omega))
      (flatHybCallCode_length _ _ _ _ _).le,
    flatCli_bits_sm (by simp only [ProgSmallC, List.mem_singleton, forall_eq, InstrSmallC,
      fcHybOwner, regSmall_flatCtrl, regSmall_sys, true_and]; omega),
    flatCli_bits_idx3 (by decide) hF hR20 hR21 hR22,
    flatCli_bits_idx3 (by decide) hF hR10 hR11 hR12⟩
end SharedCodeHelpers
/-- Exact PC-independent instruction count of `flatCliProlCode`. -/
@[expose] def flatCliProlLen {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  (if saveTopSlot28 then 17 else 0) +
    relocCallUnit2ALen R₂.initP + relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP +
    relocCallUnit2ALen R₂.chDoneP + relocCallUnit2ALen R₂.handlePreP + 479
/-- Single `PrimHub` return target of `flatCliProlCode` (shared by `R₁` and `R₂`). -/
@[expose] def flatCliProlRetTargets {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC : ℕ) : List ℕ :=
  let preLen := if saveTopSlot28 then 17 else 0
  let primCallPC := basePC + preLen +
    relocCallUnit2ALen R₂.initP + relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP +
    relocCallUnit2ALen R₂.chDoneP + relocCallUnit2ALen R₂.handlePreP + 395
  [primCallPC + 1 + 34]
/-- Stage-1 flat Bank-`0..3` CLI 2-stage prologue program (`A → R₁ → R₂`), parameterized by
`r1InHi3 : Bool` (`false` = `R₁` in Bank `1`; `true` = `R₁` in upper Bank `3`). -/
@[expose] def flatCliProlCodeAt {r_A : ℕ}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin r1InHi3 : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  let r1Base := flatCliR1Base w slotWords r1InHi3
  let setupPC := basePC + if saveTopSlot28 then 17 else 0
  let uR2InitPC := setupPC + 8 + 2
  let loadR1InitPC := uR2InitPC + relocCallUnit2ALen R₂.initP
  let uR1InitPC := loadR1InitPC + 2
  let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
  let advQBridgePC := loadAdvPC + 2 + advUnitLenF p_A
  let advQRetPC := advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP
  let r1HaltPC := uR1InitPC + flatCliR1AdvLen p_A R₁
  let extractCtxPC := r1HaltPC + 12 + relocCallUnit2ALen R₂.chDoneP
  let preAbortChkPC := extractCtxPC + 122 + relocCallUnit2ALen R₂.handlePreP
  List.flatten [
    flatProlPreCode w slotWords inBitLen basePC saveTopSlot28,
    [ .const fcBank1 r1Base, .const fcBank2 (2 * bankSz w),
      .const fcFuel1A qFuelA, .const fcFuel1P qFuel₁, .const fcFuel2P qFuel₂,
      .const fcPaused 0, .const fcR1SavePh 0, .const fcR2SavePh 0 ],
    flatLoadEmptyCode (2 * bankSz w),
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2InitPC (preAbortChkPC + 126) loadR1InitPC faultPC R₂.initP,
    flatLoadEmptyCode r1Base,
    flatCliR1AdvBlock w slotWords r1InHi3 p_A R₁ hr₁ uR1InitPC (extractCtxPC + 35) faultPC,
    flatAdvHaltCode (2 * bankSz w) 2 r1HaltPC fcBit2 fcR2SavePh,
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (r1HaltPC + 12) (preAbortChkPC + 126) extractCtxPC faultPC R₂.chDoneP,
    flatExtractCtx768Code w slotWords extractCtxPC,
    [ .jump nextPC ],
    zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768)
      (extractCtxPC + 27),
    [ .const fcPaused 2, .jump nextPC ],
    flatR1GameQCode w slotWords 1 (extractCtxPC + 35) (preAbortChkPC + 124) (r1HaltPC + 6) fcFuel1P,
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (extractCtxPC + 122) (preAbortChkPC + 126) preAbortChkPC faultPC R₂.handlePreP,
    [ .branch (.eq regALen regZero) (extractCtxPC + 27) ],
    flatPreExitCode w slotWords (preAbortChkPC + 1) extractCtxPC (preAbortChkPC + 65),
    flatR1GameRetCode w slotWords (preAbortChkPC + 65)
      (relocCallDispPC2 uR1InitPC R₁.initP)
      (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (advQRetPC + 64) R₁.finishP) faultPC,
    flatCliHybDispatchBlock isCoin w callerBase afterDPC
      (relocCallDispPC2 uR2InitPC R₂.initP)
      (relocCallDispPC2 (extractCtxPC + 122) R₂.handlePreP)
      (relocCallDispPC2 (r1HaltPC + 12) R₂.chDoneP)
      (relocCallDispPC2 uR1InitPC R₁.initP)
      (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (advQRetPC + 64) R₁.finishP)
      (preAbortChkPC + 124) faultPC ]
@[simp] theorem flatCliProlCodeAt_length {r_A : ℕ}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin r1InHi3 : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ) :
    (flatCliProlCodeAt w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
      r1InHi3 p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC).length =
      flatCliProlLen saveTopSlot28 p_A R₁ R₂ := by
  unfold flatCliProlCodeAt flatCliProlLen flatCliR1AdvLen
  simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, flatProlPreCode_length, flatLoadEmptyCode_length,
    relocCallUnit2A_length, flatCliR1AdvBlock_length, flatCliR1AdvLen, flatAdvHaltCode_length,
    flatExtractCtx768Code_length, zeroWordsCode_length, flatR1GameQCode_length,
    flatPreExitCode_length, flatR1GameRetCode_length, flatCliHybDispatchBlock_length]
  omega
theorem flatCliProlRetTargets_bounds {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC t : ℕ)
    (ht : t ∈ flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂ basePC) :
    basePC ≤ t ∧ t ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ := by
  simp only [flatCliProlRetTargets, List.mem_singleton] at ht
  subst ht; unfold flatCliProlLen; omega
theorem flatCliProlCodeAt_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin r1InHi3 : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hNext : tgtOK nextPC) (hFault : tgtOK faultPC) (hAfter : tgtOK (afterDPC + 45))
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatCliProlCodeAt w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
        r1InHi3 p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC) := by
  let endPC := basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂
  have hEndDef : endPC = basePC + (if saveTopSlot28 then 17 else 0) +
      relocCallUnit2ALen R₂.initP + flatCliR1AdvLen p_A R₁ +
      relocCallUnit2ALen R₂.chDoneP + relocCallUnit2ALen R₂.handlePreP + 357 := by
    dsimp only [endPC, flatCliProlLen, flatCliR1AdvLen]; omega
  unfold flatCliProlCodeAt
  extract_lets r1Base setupPC uR2InitPC loadR1InitPC uR1InitPC loadAdvPC advQBridgePC advQRetPC
    r1HaltPC extractCtxPC preAbortChkPC
  have hAdvL : r1HaltPC = advQRetPC + 64 + relocCallUnit2ALen R₁.finishP := by
    dsimp only [r1HaltPC, advQRetPC, advQBridgePC, loadAdvPC, flatCliR1AdvLen]; omega
  have hD : ∀ {r₀} uPC (p₀ : RAMProgram r₀),
      basePC ≤ uPC → uPC + relocCallUnit2ALen p₀ ≤ endPC → tgtOK (relocCallDispPC2 uPC p₀) :=
    fun uPC p₀ h1 h2 => let hB := flatCli_dispPC_bounds uPC p₀; hIn _ (by omega) (by omega)
  have hS : ∀ a b, basePC ≤ a → b ≤ endPC → ∀ t, a ≤ t → t ≤ b → tgtOK t :=
    fun _ _ h1 h2 t ht1 ht2 => hIn t (by omega) (by omega)
  have hR2 : ∀ (uPC rPC ePC : ℕ) (p₀ : RAMProgram R₂.r),
      basePC ≤ rPC → rPC ≤ endPC → basePC ≤ ePC → ePC ≤ endPC →
      basePC ≤ uPC → uPC + relocCallUnit2ALen p₀ ≤ endPC →
      ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg)
        tgtOK (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀) :=
    fun uPC rPC ePC p₀ h1 h2 h3 h4 h5 h6 =>
      flatCli_pa_r2 hr₂ p₀ (hIn rPC h1 h2) (hIn ePC h3 h4) hFault (hS uPC _ h5 h6)
  refine progAllowed_flatten _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨flatProlPreCode_progAllowed _ _ _ _ _ (hS _ _ le_rfl (by omega)), ?_,
    flatLoadEmptyCode_progAllowed _,
    hR2 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    flatLoadEmptyCode_progAllowed _,
    flatCliR1AdvBlock_progAllowed _ _ _ _ _ _ _ _ _ (hIn _ (by omega) (by omega)) hFault
      (hS _ _ (by omega) (by omega)),
    flatAdvHaltCode_progAllowed _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (hS _ _ (by omega) (by omega)),
    hR2 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    flatExtractCtx768Code_progAllowed _ _ _ (hS _ _ (by omega) (by omega)), ?_,
    zeroWordsCode_progAllowed _ _ _ _ _ _ _ rfl rfl (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)), ?_,
    flatR1GameQCode_progAllowed _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hS _ _ (by omega) (by omega)),
    hR2 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ?_,
    flatPreExitCode_progAllowed _ _ _ _ _
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hS _ _ (by omega) (by omega)),
    flatR1GameRetCode_progAllowed _ _ _ _ _ _ _ (hD _ _ (by omega) (by omega))
      (hD _ _ (by omega) (by omega)) (hD _ _ (by omega) (by omega)) hFault (hS _ _ (by omega) (by omega)),
    flatCliHybDispatchBlock_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ hAfter hFault
      (hD _ _ (by omega) (by omega)) (hD _ _ (by omega) (by omega)) (hD _ _ (by omega) (by omega))
      (hD _ _ (by omega) (by omega)) (hD _ _ (by omega) (by omega)) (hD _ _ (by omega) (by omega))
      (hS _ _ (by omega) (by omega))⟩
  all_goals
    simp only [ProgAllowed, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, InstrAllowed, fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused,
      fcR1SavePh, fcR2SavePh, notProt_flatCtrl, hNext, and_self]
  exact hIn _ (by omega) (by omega)
private theorem flatCli_add_lt_of {a k m cap : ℕ} (h : a + m < cap) (hkm : k ≤ m) : a + k < cap :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hkm a) h

private theorem flatCli_lt_of_add {a m cap : ℕ} (h : a + m < cap) : a < cap :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a m) h

private theorem flatCli_add_add_lt_of {a k b m cap : ℕ} (h : a + k + b + m < cap) :
    a + k + b < cap :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ m) h

private theorem flatCli_prol_preAbort_lt {base pre l2i l1i lAdv l1h l1f l2c l2h cap : ℕ}
    (h : base + (pre + l2i + l1i + lAdv + l1h + l1f + l2c + l2h + 479) + 10 < cap) :
    (base + pre + 8 + 2 + l2i + 2 + (l1i + lAdv + l1h + l1f + 122) + 12 + l2c + 122 + l2h) + 221 < cap := by
  omega

private theorem flatCli_prol_advRet_eq (u1 l1i lAdv l1h l1f : ℕ) :
    u1 + l1i + 2 + lAdv + 56 + l1h + 64 + l1f = u1 + (l1i + lAdv + l1h + l1f + 122) := by
  omega

private theorem flatCli_prol_u1_le (b pre l2i l1i lAdv l1h l1f l2c l2h : ℕ) :
    b + 20 ≤ (b + pre + 8 + 2 + l2i + 2 + (l1i + lAdv + l1h + l1f + 122) + 12 + l2c + 122 + l2h) := by
  omega

private theorem list_sum18_le
    {x1 x2 x3 b x5 a c k6 x7 e x9 x10 x11 x12 x13 d x15 x16 x17 x18 cap : ℕ}
    (h : x1 + x2 + x3 + x5 + k6 + x7 + x9 + x10 + x11 + x12 + x13 + x15 + x16 + x17 + x18 ≤ cap) :
    ([x1, x2, x3, b, x5, 512 * a + c + k6, x7, e, x9, x10, x11, x12, x13, d,
      x15, x16, x17, x18]).sum ≤ 512 * a + c + b + d + e + cap := by
  simp only [List.sum_cons, List.sum_nil]
  omega

private theorem flatCli_prol_sum_le (a b c d e : ℕ) :
    ([500 * 17, 500 * 8, 500 * 2, b, 500 * 2, 512 * a + c + 61456, 500 * 12, e, 500 * 26,
      500 * 1, 500 * 6, 500 * 2, 500 * 87, d, 500 * 1, 500 * 64, 500 * 59, 500 * 87]).sum ≤
      512 * a + c + b + d + e + 250000 :=
  list_sum18_le (by decide)

/-- Tight `< immCapC` description-bit bound for `flatCliProlCodeAt`. -/
theorem flatCliProlCodeAt_instrBits_le {r_A w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ}
    (G_geom : BankGeom w slotWords) (saveTopSlot28 isCoin r1InHi3 : Bool)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (hFASmall : qFuelA < immCapC) (hF1Small : qFuel₁ < immCapC) (hF2Small : qFuel₂ < immCapC)
    (hCBSmall : callerBase < immCapC)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hEnd : basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ + 10 < immCapC)
    (hNext : nextPC < immCapC) (hAfter : afterDPC + 460 < immCapC) (hFault : faultPC < immCapC) :
    ((flatCliProlCodeAt w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
        r1InHi3 p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
        relocPhaseBitsTight R₂.chDoneP + 250000 := by
  have hB2 : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (k := 2) (by decide)
  have hR1B : flatCliR1Base w slotWords r1InHi3 < immCapC := flatCliR1Base_lt_immCapC G_geom r1InHi3
  have hCtxEndLt : ctxSlotAddr w slotWords + wordsFor w 768 < immCapC := by
    have h15 : 15 * bankSz w < immCapC := G_geom.bank_lt_immCap (k := 15) (by decide)
    have hSf := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  have hAfter45 : afterDPC + 45 < immCapC := flatCli_add_lt_of hAfter (by decide)
  unfold flatCliProlLen at hEnd
  let r1Base := flatCliR1Base w slotWords r1InHi3
  let setupPC := basePC + if saveTopSlot28 then 17 else 0
  let uR2InitPC := setupPC + 8 + 2
  let loadR1InitPC := uR2InitPC + relocCallUnit2ALen R₂.initP
  let uR1InitPC := loadR1InitPC + 2
  let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
  let advQBridgePC := loadAdvPC + 2 + advUnitLenF p_A
  let advQRetPC := advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP
  let r1HaltPC := uR1InitPC + flatCliR1AdvLen p_A R₁
  let extractCtxPC := r1HaltPC + 12 + relocCallUnit2ALen R₂.chDoneP
  let preAbortChkPC := extractCtxPC + 122 + relocCallUnit2ALen R₂.handlePreP
  have hPreLt : preAbortChkPC + 221 < immCapC := flatCli_prol_preAbort_lt hEnd
  have hEx122 : extractCtxPC + 122 + relocCallUnit2ALen R₂.handlePreP < immCapC :=
    flatCli_lt_of_add hPreLt
  have hExLt : extractCtxPC + 122 < immCapC := flatCli_lt_of_add hEx122
  have hR1H12 : r1HaltPC + 12 + relocCallUnit2ALen R₂.chDoneP < immCapC := flatCli_lt_of_add hExLt
  have hR1HLt : r1HaltPC + 12 < immCapC := flatCli_lt_of_add hR1H12
  have hU1Adv : uR1InitPC + flatCliR1AdvLen p_A R₁ + 10 < immCapC :=
    flatCli_add_lt_of hR1HLt (by decide)
  have hAdvRet64 : advQRetPC + 64 + relocCallUnit2ALen R₁.finishP < immCapC := by
    have hEq : advQRetPC + 64 + relocCallUnit2ALen R₁.finishP = r1HaltPC :=
      flatCli_prol_advRet_eq uR1InitPC (relocCallUnit2ALen R₁.initP) (advUnitLenF p_A)
        (relocCallUnit2ALen R₁.handleP) (relocCallUnit2ALen R₁.finishP)
    rw [hEq]; exact flatCli_lt_of_add hR1HLt
  have hAdvBr56 : advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP < immCapC :=
    flatCli_lt_of_add (flatCli_lt_of_add hAdvRet64)
  have hU1Init : uR1InitPC + relocCallUnit2ALen R₁.initP < immCapC :=
    flatCli_lt_of_add (flatCli_lt_of_add (flatCli_lt_of_add (flatCli_lt_of_add hAdvBr56)))
  have hLoadR1Lt : loadR1InitPC < immCapC :=
    flatCli_lt_of_add (flatCli_lt_of_add hU1Init)
  have hU2Init : uR2InitPC + relocCallUnit2ALen R₂.initP < immCapC := hLoadR1Lt
  have hBaseLt : basePC + 20 < immCapC :=
    Nat.lt_of_le_of_lt (flatCli_prol_u1_le basePC _ _ _ _ _ _ _ _) (flatCli_lt_of_add hPreLt)
  have hPre126 : preAbortChkPC + 126 < immCapC := flatCli_add_lt_of hPreLt (by decide)
  have hPre124 : preAbortChkPC + 124 < immCapC := flatCli_add_lt_of hPreLt (by decide)
  have hPre65 : preAbortChkPC + 65 < immCapC := flatCli_add_lt_of hPreLt (by decide)
  have hPre1_64 : preAbortChkPC + 1 + 64 < immCapC := by
    rw [Nat.add_assoc]; exact flatCli_add_lt_of hPreLt (by decide)
  have hPre65_59 : preAbortChkPC + 65 + 59 < immCapC := by
    rw [Nat.add_assoc]; exact flatCli_add_lt_of hPreLt (by decide)
  have hPre124_90 : preAbortChkPC + 124 + 90 < immCapC := by
    rw [Nat.add_assoc]; exact flatCli_add_lt_of hPreLt (by decide)
  have hEx35 : extractCtxPC + 35 < immCapC := flatCli_add_lt_of hExLt (by decide)
  have hEx27 : extractCtxPC + 27 < immCapC := flatCli_add_lt_of hExLt (by decide)
  have hEx27_7 : extractCtxPC + 27 + 7 < immCapC := by
    rw [Nat.add_assoc]; exact flatCli_add_lt_of hExLt (by decide)
  have hEx28 : extractCtxPC + 28 < immCapC := flatCli_add_lt_of hExLt (by decide)
  have hEx35_87 : extractCtxPC + 35 + 87 < immCapC := by
    rw [Nat.add_assoc]; exact hExLt
  have hR1H6 : r1HaltPC + 6 < immCapC := flatCli_add_lt_of hR1HLt (by decide)
  have hDLt : ∀ {r₀} uPC (p₀ : RAMProgram r₀),
      uPC + relocCallUnit2ALen p₀ < immCapC → relocCallDispPC2 uPC p₀ < immCapC :=
    fun uPC p₀ hu => lt_of_le_of_lt (flatCli_dispPC_bounds uPC p₀).2 hu
  have hD_u1i := hDLt _ _ hU1Init
  have hD_u1h := hDLt _ _ hAdvBr56
  have hD_u1f := hDLt _ _ hAdvRet64
  have hD_u2i := hDLt _ _ hU2Init
  have hD_u2h := hDLt _ _ hEx122
  have hD_u2c := hDLt _ _ hR1H12
  let segs : List (RAMProgram (linkRegs rChain (flatRShift + r_A))) := [
    flatProlPreCode w slotWords inBitLen basePC saveTopSlot28,
    [ .const fcBank1 r1Base, .const fcBank2 (2 * bankSz w),
      .const fcFuel1A qFuelA, .const fcFuel1P qFuel₁, .const fcFuel2P qFuel₂,
      .const fcPaused 0, .const fcR1SavePh 0, .const fcR2SavePh 0 ],
    flatLoadEmptyCode (2 * bankSz w),
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2InitPC (preAbortChkPC + 126) loadR1InitPC faultPC R₂.initP,
    flatLoadEmptyCode r1Base,
    flatCliR1AdvBlock w slotWords r1InHi3 p_A R₁ hr₁ uR1InitPC (extractCtxPC + 35) faultPC,
    flatAdvHaltCode (2 * bankSz w) 2 r1HaltPC fcBit2 fcR2SavePh,
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (r1HaltPC + 12) (preAbortChkPC + 126) extractCtxPC faultPC R₂.chDoneP,
    flatExtractCtx768Code w slotWords extractCtxPC,
    [ .jump nextPC ],
    zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768)
      (extractCtxPC + 27),
    [ .const fcPaused 2, .jump nextPC ],
    flatR1GameQCode w slotWords 1 (extractCtxPC + 35) (preAbortChkPC + 124) (r1HaltPC + 6) fcFuel1P,
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (extractCtxPC + 122) (preAbortChkPC + 126) preAbortChkPC faultPC R₂.handlePreP,
    [ .branch (.eq regALen regZero) (extractCtxPC + 27) ],
    flatPreExitCode w slotWords (preAbortChkPC + 1) extractCtxPC (preAbortChkPC + 65),
    flatR1GameRetCode w slotWords (preAbortChkPC + 65)
      (relocCallDispPC2 uR1InitPC R₁.initP)
      (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (advQRetPC + 64) R₁.finishP) faultPC,
    flatCliHybDispatchBlock isCoin w callerBase afterDPC
      (relocCallDispPC2 uR2InitPC R₂.initP)
      (relocCallDispPC2 (extractCtxPC + 122) R₂.handlePreP)
      (relocCallDispPC2 (r1HaltPC + 12) R₂.chDoneP)
      (relocCallDispPC2 uR1InitPC R₁.initP)
      (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (advQRetPC + 64) R₁.finishP)
      (preAbortChkPC + 124) faultPC ]
  have hSegs : flatCliProlCodeAt w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
      r1InHi3 p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC = segs.flatten := rfl
  rw [hSegs]
  refine le_trans (instrBits_flatten_le (segs := segs) (bs := [500 * 17, 500 * 8, 500 * 2,
    relocPhaseBitsTight R₂.initP, 500 * 2,
    512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ + 61456,
    500 * 12, relocPhaseBitsTight R₂.chDoneP, 500 * 26, 500 * 1, 500 * 6, 500 * 2, 500 * 87,
    relocPhaseBitsTight R₂.handlePreP, 500 * 1, 500 * 64, 500 * 59, 500 * 87]) ?_)
    (flatCli_prol_sum_le _ _ _ _ _)
  dsimp only [segs]
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨flatCli_bits_sm (flatProlPreCode_progSmallC G_geom saveTopSlot28 hNwSmall
        (flatCli_add_lt_of hBaseLt (by decide)))
      (by rw [flatProlPreCode_length]; cases saveTopSlot28 <;> decide), ?_,
    flatCli_bits_sm (flatLoadEmptyCode_progSmallC hB2) (flatLoadEmptyCode_length _).le,
    flatCli_bits_r2 hr₂ _ hB2 hU2Init hPre126 hLoadR1Lt hFault,
    flatCli_bits_sm (flatLoadEmptyCode_progSmallC hR1B) (flatLoadEmptyCode_length _).le,
    flatCliR1AdvBlock_instrBits_le G_geom r1InHi3 p_A R₁ hr₁ _ _ _ hU1Adv hEx35 hFault,
    flatCli_bits_sm (flatAdvHaltCode_progSmallC fcBit2 fcR2SavePh (regSmall_flatCtrl 3 (by decide))
      (regSmall_flatCtrl 20 (by decide)) hB2 (lt_immCapC_of_le2 (by decide)) hR1HLt)
      (flatAdvHaltCode_length _ _ _ _ _).le,
    flatCli_bits_r2 hr₂ _ hB2 hR1H12 hPre126 (flatCli_lt_of_add hExLt) hFault,
    flatCli_bits_sm (flatExtractCtx768Code_progSmallC G_geom hEx28)
      (flatExtractCtx768Code_length _ _ _).le, ?_,
    flatCli_bits_sm (zeroWordsCode_progSmallC _ _ _ _ _ _ _ (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) hCtxEndLt hEx27_7) (zeroWordsCode_length _ _ _ _ _ _ _).le, ?_,
    flatCli_bits_sm (flatR1GameQCode_progSmallC G_geom fcFuel1P (regSmall_flatCtrl 8 (by decide))
      (lt_immCapC_of_le2 (by decide)) hPre124 hR1H6 hEx35_87)
      (flatR1GameQCode_length _ _ _ _ _ _ _).le,
    flatCli_bits_r2 hr₂ _ hB2 hEx122 hPre126 (flatCli_lt_of_add hPreLt) hFault, ?_,
    flatCli_bits_sm (flatPreExitCode_progSmallC G_geom (flatCli_lt_of_add hExLt) hPre65 hPre1_64)
      (flatPreExitCode_length _ _ _ _ _).le,
    flatCli_bits_sm (flatR1GameRetCode_progSmallC G_geom hD_u1i hD_u1h hD_u1f hFault hPre65_59)
      (flatR1GameRetCode_length _ _ _ _ _ _ _).le,
    flatCliHybDispatchBlock_instrBits_le G_geom isCoin _ _ _ _ _ _ _ _ hCBSmall hAfter45
      hPre124_90 hFault hD_u2i hD_u2h hD_u2c hD_u1i hD_u1h hD_u1f⟩
  all_goals
    refine flatCli_bits_sm ?_ le_rfl
    simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      InstrSmallC, fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh,
      regSmall_flatCtrl, regSmall_sys, r1Base, hR1B, hB2, hFASmall, hF1Small, hF2Small,
      lt_immCapC_of_le2 (by decide : 0 ≤ 2), lt_immCapC_of_le2 (by decide : 2 ≤ 2), hNext,
      and_self, true_and]
  exact hEx27
end CliStage1Code
/-! ## §2. Stage-1 Abstract Computations (`flatCliStage1R1Run`, `flatCliStage1Raw`, `flatCliStage1Comp`) -/
section CliStage1Comp
variable {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  {spec_out : OracleSpec ιOut}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt] {ℓ r_A r₁ : ℕ}
local notation "spMG" => MPrimGA ℓ Pt + G₁
local notation "spMS" => MPrimGA ℓ Pt + SessGA ℓ
/-- Run a single `R₁` phase `p₁` inside Stage 1 over `MPrimGA ℓ Pt + SessGA ℓ`. -/
@[expose] def flatCliStage1R1Run {β : Type}
    (w : ℕ) (p₁ : RAMProgram r₁) (T₁ : ℕ) (R₂ : TwoStageRAMTransducer)
    (fPre : G₁.Domain → ℕ) (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg r₁ → ℕ →
      Fin r₁ → Fin r₁ → Fin r₁ → Fin r₁ → ℕ → OracleComp (unifSpec + spMS) β)
    (onFuelZero : RAMSnapshot R₂.r → OracleComp (unifSpec + spMS) β)
    (onAbort : OracleComp (unifSpec + spMS) β)
    (onHalt : List Bool → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + spMS) β) :
    ℕ → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + spMS) β
  | 0, _, _, _ => onAbort
  | fuelR1 + 1, c_R1, qFuel₁, snap₂ =>
      match p₁[c_R1.pc]? with
      | some (.query ptr1 len1 outR1 outLen1) =>
          let qLen := c_R1.data.regs len1
          if c_R1.time + 1 + wordsFor w qLen ≤ T₁ then
            if Fits w (c_R1.data.regs ptr1 + wordsFor w qLen) then
              match BitCodec.decode (α := (spMG).Domain)
                  (unpackWords w c_R1.data.mem (c_R1.data.regs ptr1) qLen) with
              | some (.inl pq, _) => do
                  let ans ← (OracleSpec.query (spec := unifSpec + spMS) (.inr (.inl pq)) :
                    OracleComp (unifSpec + spMS) ((MPrimGA ℓ Pt).Range pq))
                  let bits := BitCodec.encode (⟨.inl pq, ans⟩ : Σ q' : (spMG).Domain, (spMG).Range q')
                  let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
                  if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
                    if c_R1'.time ≤ T₁ then
                      flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort onHalt
                        fuelR1 c_R1' qFuel₁ snap₂
                    else onAbort
                  else onAbort
              | some (.inr g1q, _) =>
                  match qFuel₁ with
                  | 0 => onFuelZero snap₂
                  | qFuel₁' + 1 => do
                      let (outBits, snap₂') ← evalRAMPhase (spec := spMS) w RAMMacros.none
                        R₂.handlePreP (fPre g1q) snap₂ (BitCodec.encode g1q)
                      match outBits with
                      | [] => onAbort
                      | true :: chBits =>
                          let k1 := (advQuerySitesAux 0 p₁).findIdx (fun s => s.1 == c_R1.pc)
                          onPause g1q chBits snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
                      | false :: respBits =>
                          let bits := BitCodec.encode
                            (⟨.inr g1q, decR1 g1q respBits⟩ : Σ q' : (spMG).Domain, (spMG).Range q')
                          let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
                          if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
                            if c_R1'.time ≤ T₁ then
                              flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort
                                onHalt fuelR1 c_R1' qFuel₁' snap₂'
                            else onAbort
                          else onAbort
              | none => onAbort
            else onAbort
          else onAbort
      | _ => do
          let st ← ramStepWithin (spec := spMS) w RAMMacros.none T₁ p₁ c_R1
          match st with
          | .next c_R1' =>
              flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort onHalt
                fuelR1 c_R1' qFuel₁ snap₂
          | .halt out c_R1' => onHalt out c_R1' qFuel₁ snap₂
          | .fault => onAbort
/-- Shared Stage-1 `R₂.chDoneP` completion tail. -/
abbrev flatCliStage1ChDone {r₁ : ℕ} (w : ℕ) (R₂ : TwoStageRAMTransducer)
    (dfltCtx : PrefixCtx) (b : Bool) (snap₂ : RAMSnapshot R₂.r) :
    OracleComp (unifSpec + spMS) (FlatCliCtx G₀ G₁ r_A r₁ R₂.r) := do
  let (chBits, snap₂'') ← evalRAMPhase (spec := spMS) w RAMMacros.none R₂.chDoneP R₂.tCD snap₂ [b]
  pure (decodeOrDefault dfltCtx chBits, .done b snap₂'')
/-- Stage-1 tail helper: runs `R₁.finishP` on `[b₁]`, followed by `R₂.chDoneP` on `[b₂]`. -/
@[expose] def flatCliStage1FinRun
    (w : ℕ) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (fPre : G₁.Domain → ℕ) (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (dfltCtx : PrefixCtx) (b₁ : Bool) (snap₁ : RAMSnapshot R₁.r)
    (qFuel₁ : ℕ) (snap₂ : RAMSnapshot R₂.r) :
    OracleComp (unifSpec + spMS) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
  match ramLoad w snap₁ [b₁] with
  | none => pure (zeroPrefixCtx, .aborted)
  | some c_R1 =>
      flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.finishP R₁.tFin R₂ fPre decR1
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits,
            .pausedFin g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 b₁))
        (flatCliStage1ChDone w R₂ dfltCtx false)
        (pure (zeroPrefixCtx, .aborted))
        (fun outFin _ _ snap₂' =>
          flatCliStage1ChDone w R₂ dfltCtx (decodeOrDefault false outFin) snap₂')
        R₁.tFin c_R1 qFuel₁ snap₂
/-- Stage-1 adversary loop (`p_A` querying `G₀`, answered by `R₁.handleP` over `R₂.handlePreP`). -/
@[expose] def flatCliStage1AdvLoop
    (w T_A : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (fStep1 : G₀.Domain → ℕ)
    (decR0 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q)
    (R₂ : TwoStageRAMTransducer) (fPre2 : G₁.Domain → ℕ)
    (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (dfltCtx : PrefixCtx) :
    ℕ → RAMCfg r_A → ℕ → RAMSnapshot R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + spMS) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
  | 0, _, _, snap₁, qFuel₁, snap₂ =>
      flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
  | fuelA + 1, c_A, qFuelA, snap₁, qFuel₁, snap₂ =>
      let fin := flatCliStage1FinRun (G₀ := G₀) (r_A := r_A) w R₁ R₂ fPre2 decR1 dfltCtx
      match p_A[c_A.pc]? with
      | some (.query ptr0 len0 outR0 outLen0) =>
          let qLen := c_A.data.regs len0
          if c_A.time + 1 + wordsFor w qLen ≤ T_A then
            if Fits w (c_A.data.regs ptr0 + wordsFor w qLen) then
              match BitCodec.decode (α := G₀.Domain)
                  (unpackWords w c_A.data.mem (c_A.data.regs ptr0) qLen) with
              | some (g0q, _) =>
                  match qFuelA with
                  | 0 => fin false snap₁ qFuel₁ snap₂
                  | qFuelA' + 1 =>
                      let tStep₁ := fStep1 g0q
                      match ramLoad w snap₁ (BitCodec.encode g0q) with
                      | none => pure (zeroPrefixCtx, .aborted)
                      | some c_R1_0 =>
                          let k0 := (advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc)
                          flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.handleP tStep₁
                            R₂ fPre2 decR1
                            (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
                              pure (decodeOrDefault dfltCtx chBits,
                                .pausedHandle g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1
                                  g0q c_A fuelA qFuelA' ptr0 len0 outR0 outLen0 k0))
                            (flatCliStage1ChDone w R₂ dfltCtx false)
                            (pure (zeroPrefixCtx, .aborted))
                            (fun outR1 c_R1' qFuel₁' snap₂' =>
                              let bits := BitCodec.encode
                                (⟨g0q, decR0 g0q outR1⟩ : Σ q', G₀.Range q')
                              let c_A' := relocQNextCfg w c_A ptr0 len0 outR0 outLen0 bits
                              let sn₁' : RAMSnapshot R₁.r := ⟨c_R1'.data, c_R1'.touched⟩
                              if Fits w bits.length ∧ Fits w (c_A.data.regs outR0 + (packBits w bits).length) then
                                if c_A'.time ≤ T_A then
                                  flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1
                                    dfltCtx fuelA c_A' qFuelA' sn₁' qFuel₁' snap₂'
                                else fin false sn₁' qFuel₁' snap₂'
                              else fin false sn₁' qFuel₁' snap₂')
                            tStep₁ c_R1_0 qFuel₁ snap₂
              | none => fin false snap₁ qFuel₁ snap₂
            else fin false snap₁ qFuel₁ snap₂
          else fin false snap₁ qFuel₁ snap₂
      | _ => do
          let st ← ramStepWithin (spec := spMS) w RAMMacros.none T_A p_A c_A
          match st with
          | .next c_A' =>
              flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1 dfltCtx
                fuelA c_A' qFuelA snap₁ qFuel₁ snap₂
          | .halt out _ => fin (decodeOrDefault false out) snap₁ qFuel₁ snap₂
          | .fault => fin false snap₁ qFuel₁ snap₂
/-- Raw Stage-1 computation over `MPrimGA ℓ Pt + SessGA ℓ` for CLI 2-stage `A → R₁ → R₂`. -/
@[expose] def flatCliStage1Raw
    (w T_A qFuelA qFuel₁ : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (ws₁ : TransducerWireSpec G₀ spMG T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ spMS spMS T₂ Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    OracleComp (unifSpec + spMS) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) := do
  let (_, snap₂_0) ← evalRAMPhase (spec := spMS) w RAMMacros.none
    R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) []
  match ramLoad w (RAMSnapshot.empty R₁.r) [] with
  | none => pure (zeroPrefixCtx, .aborted)
  | some c_R1_0 =>
      let fPre := stepFuel w R₂.tPre R₂.tPreK ws₂.game
      flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.initP R₁.tInit R₂ fPre ws₂.game.decR
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits,
            .pausedInit g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1))
        (flatCliStage1ChDone w R₂ dfltCtx false)
        (pure (zeroPrefixCtx, .aborted))
        (fun _ c_R1' qFuel₁' snap₂' =>
          match ramLoad w (RAMSnapshot.empty r_A) [] with
          | none =>
              flatCliStage1FinRun w R₁ R₂ fPre ws₂.game.decR
                dfltCtx false ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
          | some c_A0 =>
              flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
                ws₁.game.decR R₂ fPre ws₂.game.decR dfltCtx
                T_A c_A0 qFuelA ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
        R₁.tInit c_R1_0 qFuel₁ snap₂_0
/-- Lifted Stage-1 computation over `spec_out` (`TopPrologue.comp`). -/
@[expose] def flatCliStage1Comp
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (w T_A qFuelA qFuel₁ : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (ws₁ : TransducerWireSpec G₀ spMG T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ spMS spMS T₂ Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    OracleComp (unifSpec + spec_out) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
  flatLiftStage1ToOut liftMP (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)
    (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)
theorem flatCliDispR1_ge_init (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.initP).length ≤ flatCliDispR1 R₁ := le_max_left _ _
theorem flatCliDispR1_ge_handle (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.handleP).length ≤ flatCliDispR1 R₁ :=
  le_trans (le_max_left _ _) (le_max_right _ _)
theorem flatCliDispR1_ge_fin (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.finishP).length ≤ flatCliDispR1 R₁ :=
  le_trans (le_max_right _ _) (le_max_right _ _)
omit [BitCodec (Σ q : G₁.Domain, G₁.Range q)] in
theorem decode_flatR1QBufOK {n_1 K₁ rawLen : ℕ}
    {kindOf1 : G₁.Domain → Fin K₁} {g1KindOK : Fin K₁ → Prop}
    {bs rem : List Bool} {q : (spMG).Domain}
    (hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawG1 : LawfulBitCodec G₁.Domain)
    (hOK : flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK rawLen bs)
    (hDec : BitCodec.decode (α := (spMG).Domain) bs = some (q, rem)) :
    match q with
    | .inl pq => bs = BitCodec.encode (.inl pq : (spMG).Domain)
    | .inr g1q => g1KindOK (kindOf1 g1q) ∧ (BitCodec.encode g1q).length ≤ n_1 ∧
        rawLen = (BitCodec.encode g1q).length + 1 ∧ bs = BitCodec.encode (.inr g1q : (spMG).Domain) := by
  rcases hOK with ⟨pq, rfl⟩ | ⟨g1q, hK, hLen, hRaw, rfl⟩
  · have hD : BitCodec.decode (α := (spMG).Domain) (BitCodec.encode (.inl pq : (spMG).Domain)) =
        some (.inl pq, []) := by
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map _ = _
      rw [show BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq) = some (pq, []) by
        simpa using hLawMPrim pq []]; rfl
    rw [hD] at hDec; cases hDec; rfl
  · have hD : BitCodec.decode (α := (spMG).Domain) (BitCodec.encode (.inr g1q : (spMG).Domain)) =
        some (.inr g1q, []) := by
      change (BitCodec.decode (α := G₁.Domain) (BitCodec.encode g1q)).map _ = _
      rw [show BitCodec.decode (α := G₁.Domain) (BitCodec.encode g1q) = some (g1q, []) by
        simpa using hLawG1 g1q []]; rfl
    rw [hD] at hDec; cases hDec; exact ⟨hK, hLen, hRaw, rfl⟩
end CliStage1Comp
end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
