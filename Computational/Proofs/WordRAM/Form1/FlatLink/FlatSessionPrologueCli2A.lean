/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import public sig
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import public sig
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-! # Flat Bank-`0..3` CLI Stage-2 Computation, Semantics Bridges, & Machine Code (`FlatSessionPrologueCli2A`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A
open OracleComp OracleSpec
open CryptoVerification.E2E (stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget simMPrimAdv)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault
  eqOnAnsAt evalOracleRAM evalRAMPhase natFieldBits packBits ramCanonQueriesWhere ramInstrBits
  ramInstrPreCost ramLinkFactor ramLoad ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin
  ramStep ramStepWithin restrictAnsAt runRAMHandleLoop runRAMStage1Loop stepFuel
  supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (eqOnAnsPred restrictAnsPred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (isProtectedCapReg linkRegs
  regALen regAPtr regOne regRetIdx regTmp1 regZero)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed
  advQuerySitesAux)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff simPrimAdv)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InstrSmallC ProgSmallC bankSz
  extractBoolBitCode_progSmallC immCapC rChain)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubSkel capInrChal)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybImpl hybS0CapBudget
  liftMPrimToHybS0)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (natFieldBits_add_le_small
  relocPhaseBitsTight relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (advContOfCfg_at_nonquery
  advContOfCfg_at_query pc_isSome_of_noFault r1_query_step_next runRAMHandleLoop_liftComp_bind
  runRAMHandleLoop_query_succ runRAMHandleLoop_query_zero runRAMHandleLoop_rand
  runRAMStage1Loop_liftComp_bind runRAMStage1Loop_query_succ runRAMStage1Loop_query_zero
  runRAMStage1Loop_rand shortAnsNonemptyAt_sum simMPrimAdv_inl_bind simMPrimAdv_inl_eq_liftComp
  simMPrimAdv_inr_bind simMPrimAdv_liftM_inl simulateQ_restrictAnsAt_liftComp_unif
  simulateQ_restrictAnsPred_liftComp_unif simulateQ_simMPrimAdv_liftComp_unif
  supportAnsAt_ramStepWithin_nonquery_eq support_evalRAMPhase_of_haltsFlat)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  embFlatR2 fcBank2 fcBit2 fcFuel2P fcPaused fcR2SavePh fcR2SaveRet flatCtrl
  flatLoadBoolPairCode flatLoadBoolPairCode_length flatLoadBoolPairCode_progAllowed
  flatLoadBoolPairCode_progSmallC flatLoadFlipCode flatLoadFlipCode_length
  flatLoadFlipCode_progAllowed flatLoadFlipCode_progSmallC flatRShift
  not_isProtectedCapReg_flatCtrl ramRunHaltsFlat ramRunHaltsFlat_counters_le regSmall_flatCtrl
  relocCallUnit2A relocCallUnit2ALen relocCallUnit2A_length relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatR1GameQCode
  flatR1GameQCode_length flatR1GameQCode_progAllowed flatR1GameQCode_progSmallC flatR1GameRetCode
  flatR1GameRetCode_length flatR1GameRetCode_progAllowed flatR1GameRetCode_progSmallC
  flatR2SessBridgeCode flatR2SessBridgeCode_length flatR2SessBridgeCode_progAllowed
  flatR2SessBridgeCode_progSmallC flatR2SessRetCode flatR2SessRetCode_length
  flatR2SessRetCode_progAllowed flatR2SessRetCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (RAMKindBudgetAt
  advContOfCfg advQueryCont advUnitLenF fcSessCap flatR2QBufOK zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
  (allGameQueriesShortWhere_bind allGameQueriesShortWhere_capInrChal
  allGameQueriesShortWhere_liftMPrimToHybS0 allGameQueriesShortWhere_of_ramCanon_true
  allGameQueriesShortWhere_ramStepWithin_nonquery ramStepWithin_nonquery_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (FlatModelNoAbortPred
  advContOfCfg_eq_evalOracleRAM eqOnAnsPred_cap_lift_of_raw flatAdvLoop_ind flatMPrimPred
  flatQBPred flatSessPred isQueryBoundP_mprim_bind_evalRAMPhase_of_flat
  isQueryBoundP_r2_bind_flat isQueryBoundP_ramStepWithin_nonquery_transfer
  mem_supportAnsAt_of_mem_support_simMPrimAdv mem_supportAnsAt_of_mem_support_simMPrimAdv_pred
  ramStepWithin_nonquery_bind_congr stageOneAsProbComp_map_eq_of_eqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK
  flatCliHybDispatchBlock flatCliHybDispatchBlock_instrBits_le flatCliHybDispatchBlock_length
  flatCliHybDispatchBlock_progAllowed flatCliR1AdvBlock flatCliR1AdvBlock_instrBits_le
  flatCliR1AdvBlock_length flatCliR1AdvBlock_progAllowed flatCliR1AdvLen flatCliStage1AdvLoop
  flatCliStage1ChDone flatCliStage1FinRun flatCliStage1R1Run flatCliStage1Raw flatCli_bits_r2
  flatCli_bits_sm flatCli_dispPC_bounds flatCli_pa_r2 instrBits_flatten_le progAllowed_flatten)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  FlatCliDoneValid FlatCliMid FlatCliPausedFinValidAt FlatCliPausedHandleValidAt
  FlatCliPausedInitValidAt FlatCliPausedR1OKAt FlatCliSpec FlatCliSpecAt RemDecN
  flatCliAdvLim flatCliR1Sz flatR1QBufOK r1PhaseContOfCfg r1PhaseQueryCont r1TailFromLoop
  remDecN_pos remDecN_step)

/-! ## §1. Stage-2 Abstract Computations, Traversals, Query Bounds, & Honest Bridges -/

section Stage2Comp
variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt] {ℓ r_A r₁ K₀ K₁ : ℕ}
local notation "spMG" => MPrimGA ℓ Pt + G₁
local notation "spMS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "bMG" a:max => ansBudgetSum (mprimAnsBudget ℓ) a
local notation "bMS" a:max => ansBudgetSum (mprimAnsBudget ℓ) a
local notation "Ws1T" => TransducerWireSpec G₀ spMG T₁ Unit Unit Bool Bool
local notation "Ws2T" => TwoStageWireSpec G₁ spMS spMS T₂ Unit PrefixCtx Bool Unit Bool Bool
local notation "InvR1T" r:max =>
  ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot r → Prop
local notation "InvPauT" r:max => G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot r → Prop
local notation "InvDoneT" r:max => ℕ → ℕ → ℕ → RAMSnapshot r → Prop
abbrev cli2QNextCfg {r : ℕ} (w : ℕ) (c : RAMCfg r)
    (ptr len outR outLen : Fin r) (bits : List Bool) : RAMCfg r :=
  let ws := packBits w bits
  { pc := c.pc + 1
    data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) ws⟩
    time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
    queries := c.queries + 1
    touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
      Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
@[expose] def flatCliStage2R2Fin (w : ℕ) (R₂ : TwoStageRAMTransducer) (flip b₂ : Bool)
    (snap₂ : RAMSnapshot R₂.r) : OracleComp (unifSpec + spMS) Bool := do
  let (outF, _) ← evalRAMPhase (spec := spMS) w RAMMacros.none R₂.finishP R₂.tFin snap₂ [b₂, flip]
  pure (decodeOrDefault false outF)
@[expose] def flatCliStage2R1Run (w : ℕ) (p₁ : RAMProgram r₁) (T₁ : ℕ) (R₂ : TwoStageRAMTransducer)
    (fPost : G₁.Domain → ℕ) (decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q) (flip : Bool)
    (onHalt : List Bool → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + spMS) Bool) :
    ℕ → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + spMS) Bool
  | 0, _, _, _ => pure false
  | fuel + 1, c_R1, qFuel₂, snap₂ =>
      match p₁[c_R1.pc]? with
      | some (.query ptr len outR outLen) =>
          let qLen := c_R1.data.regs len
          if c_R1.time + 1 + wordsFor w qLen ≤ T₁ then
            if Fits w (c_R1.data.regs ptr + wordsFor w qLen) then
              match BitCodec.decode (α := (spMG).Domain)
                  (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) qLen) with
              | some (.inl pq, _) => do
                  let ans ← liftM (OracleSpec.query (spec := spMS) (.inl pq))
                  let bits := BitCodec.encode (⟨.inl pq, ans⟩ : Σ q' : (spMG).Domain, (spMG).Range q')
                  let c_R1' := cli2QNextCfg w c_R1 ptr len outR outLen bits
                  if Fits w bits.length ∧ Fits w (c_R1.data.regs outR + (packBits w bits).length) then
                    if c_R1'.time ≤ T₁ then
                      flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c_R1' qFuel₂ snap₂
                    else pure false
                  else pure false
              | some (.inr g1q, _) =>
                  match qFuel₂ with
                  | 0 => flatCliStage2R2Fin w R₂ flip false snap₂
                  | qFuel₂' + 1 => do
                      let (respBits, snap₂') ← evalRAMPhase (spec := spMS) w RAMMacros.none
                        R₂.handlePostP (fPost g1q) snap₂ (BitCodec.encode g1q)
                      match respBits with
                      | [] => pure false
                      | _ :: _ =>
                          let bits := BitCodec.encode
                            (⟨.inr g1q, decR2 g1q respBits⟩ : Σ q' : (spMG).Domain, (spMG).Range q')
                          let c_R1' := cli2QNextCfg w c_R1 ptr len outR outLen bits
                          if Fits w bits.length ∧ Fits w (c_R1.data.regs outR + (packBits w bits).length) then
                            if c_R1'.time ≤ T₁ then
                              flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c_R1' qFuel₂' snap₂'
                            else pure false
                          else pure false
              | none => pure false
            else pure false
          else pure false
      | _ => do
          let st ← ramStepWithin (spec := spMS) w RAMMacros.none T₁ p₁ c_R1
          match st with
          | .next c_R1' => flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c_R1' qFuel₂ snap₂
          | .halt out c_R1' => onHalt out c_R1' qFuel₂ snap₂
          | .fault => pure false
@[expose] def flatCliStage2FinRun (w : ℕ) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (fPost : G₁.Domain → ℕ) (decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q) (flip b₁ : Bool)
    (snap₁ : RAMSnapshot R₁.r) (qFuel₂ : ℕ) (snap₂ : RAMSnapshot R₂.r) :
    OracleComp (unifSpec + spMS) Bool :=
  match ramLoad w snap₁ [b₁] with
  | none => pure false
  | some c₀_fin =>
      flatCliStage2R1Run (G₁ := G₁) w R₁.finishP R₁.tFin R₂ fPost decR2 flip
        (fun outFin _ _ snap₂' => flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outFin) snap₂')
        R₁.tFin c₀_fin qFuel₂ snap₂
@[expose] def flatCliStage2AdvLoop (w T_A : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (fStep1 : G₀.Domain → ℕ)
    (decR1 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q)
    (R₂ : TwoStageRAMTransducer) (fPost : G₁.Domain → ℕ)
    (decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q) (flip : Bool) :
    ℕ → RAMCfg r_A → ℕ → RAMSnapshot R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + spMS) Bool
  | 0, _, _, snap₁, qFuel₂, snap₂ =>
      flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
  | fuelA + 1, c_A, qFuelA_rem, snap₁, qFuel₂, snap₂ =>
      match p_A[c_A.pc]? with
      | some (.query ptr len outR outLen) =>
          let qLen := c_A.data.regs len
          if c_A.time + 1 + wordsFor w qLen ≤ T_A then
            if Fits w (c_A.data.regs ptr + wordsFor w qLen) then
              match BitCodec.decode (α := G₀.Domain)
                  (unpackWords w c_A.data.mem (c_A.data.regs ptr) qLen) with
              | some (g0q, _) =>
                  match qFuelA_rem with
                  | 0 => flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
                  | qFuelA' + 1 =>
                      let tStep₁ := fStep1 g0q
                      match ramLoad w snap₁ (BitCodec.encode g0q) with
                      | none => pure false
                      | some c₀_h =>
                          flatCliStage2R1Run (G₁ := G₁) w R₁.handleP tStep₁ R₂ fPost decR2 flip
                            (fun outR1 c_R1' qFuel₂' snap₂' =>
                              let bits := BitCodec.encode (⟨g0q, decR1 g0q outR1⟩ : Σ q', G₀.Range q')
                              let c_A' := cli2QNextCfg w c_A ptr len outR outLen bits
                              let sn₁' : RAMSnapshot R₁.r := ⟨c_R1'.data, c_R1'.touched⟩
                              if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) then
                                if c_A'.time ≤ T_A then
                                  flatCliStage2AdvLoop w T_A p_A R₁ fStep1 decR1 R₂ fPost decR2 flip
                                    fuelA c_A' qFuelA' sn₁' qFuel₂' snap₂'
                                else flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false sn₁' qFuel₂' snap₂'
                              else flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false sn₁' qFuel₂' snap₂')
                            tStep₁ c₀_h qFuel₂ snap₂
              | none => flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
            else flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
          else flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
      | _ => do
          let st ← ramStepWithin (spec := spMS) w RAMMacros.none T_A p_A c_A
          match st with
          | .next c_A' => flatCliStage2AdvLoop w T_A p_A R₁ fStep1 decR1 R₂ fPost decR2 flip fuelA c_A' qFuelA_rem snap₁ qFuel₂ snap₂
          | .halt out _ => flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip (decodeOrDefault false out) snap₁ qFuel₂ snap₂
          | .fault => flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
abbrev flatCliStage2Res (w : ℕ) (R₂ : TwoStageRAMTransducer) (ws₂ : Ws2T)
    (flip : Bool) (qFuel₂ : ℕ) (p₁ : RAMProgram r₁) (T₁ : ℕ) (g1q : G₁.Domain)
    (snap₂ : RAMSnapshot R₂.r) (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁)
    (onHalt : List Bool → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r → OracleComp (unifSpec + spMS) Bool) :
    OracleComp (unifSpec + spMS) Bool := do
  let (respBits, snap₂') ← evalRAMPhase (spec := spMS) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ [flip]
  match respBits with
  | [] => pure false
  | _ :: _ =>
      let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q respBits⟩ : Σ q' : (spMG).Domain, (spMG).Range q')
      let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
      if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
        if c_R1'.time ≤ T₁ then
          flatCliStage2R1Run (G₁ := G₁) w p₁ T₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
            ws₂.game.decR flip onHalt fuelR1 c_R1' qFuel₂ snap₂'
        else pure false
      else pure false
noncomputable abbrev flatCliStage2RawAt (w advLim r1Sz T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ)
    (p_A : RAMProgram r_A) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (ws₁ : Ws1T) (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ)
    (g1KindStep : G₀.Domain → Fin K₁ → Prop) (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (ws₂ : Ws2T) (flip : Bool) (Q_P2_tot qFuel₂ : ℕ)
    (InvR1 : InvR1T R₁.r) (InvPaused : InvPauT R₂.r) (InvDone : InvDoneT R₂.r)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) : OracleComp (unifSpec + spMS) Bool :=
  open Classical in
  let fStep1 := stepFuel w R₁.tStep R₁.tStepK ws₁.game
  let fPost := stepFuel w R₂.tPost R₂.tPostK ws₂.game
  let resumeWith := flatCliStage2Res (G₁ := G₁) (T₂ := T₂) (Pt := Pt) (ℓ := ℓ) (r₁ := R₁.r) w R₂ ws₂ flip qFuel₂
  match o.2 with
  | .aborted => pure false
  | .done b₂ snap₂ =>
      if ∃ tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2 then
        flatCliStage2R2Fin w R₂ flip b₂ snap₂
      else pure false
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      if ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedInitValidAt (Pt := Pt) (ℓ := ℓ) w r1Sz counts0 R₁ qFuelA T_R1_tot Q_P1_tot
            Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
            InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then
        resumeWith R₁.initP R₁.tInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          fun _ c_R1_end qFuel₂' snap₂'' =>
            let sn₁' : RAMSnapshot R₁.r := ⟨c_R1_end.data, c_R1_end.touched⟩
            match ramLoad w (RAMSnapshot.empty r_A) [] with
            | none => flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost ws₂.game.decR flip false sn₁' qFuel₂' snap₂''
            | some c_A0 => flatCliStage2AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPost ws₂.game.decR flip T_A c_A0 qFuelA sn₁' qFuel₂' snap₂''
      else pure false
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 _ =>
      if ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedHandleValidAt (Pt := Pt) (ℓ := ℓ) w advLim r1Sz T_A Q_A Sp_A n_A ans_A p_A
            kindOf0 R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
            g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
            ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then
        resumeWith R₁.handleP (fStep1 g0q) g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          fun outR1 c_R1_end qFuel₂' snap₂'' =>
            let bits0 := BitCodec.encode (⟨g0q, ws₁.game.decR g0q outR1⟩ : Σ q', G₀.Range q')
            let c_A' := relocQNextCfg w c_A ptr0 len0 outR0 outLen0 bits0
            let sn₁' : RAMSnapshot R₁.r := ⟨c_R1_end.data, c_R1_end.touched⟩
            let fin := flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost ws₂.game.decR flip false sn₁' qFuel₂' snap₂''
            if Fits w bits0.length ∧ Fits w (c_A.data.regs outR0 + (packBits w bits0).length) then
              if c_A'.time ≤ T_A then
                flatCliStage2AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPost ws₂.game.decR flip
                  fuelA c_A' qFuelA_rem sn₁' qFuel₂' snap₂''
              else fin
            else fin
      else pure false
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      if ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedFinValidAt (Pt := Pt) (ℓ := ℓ) w r1Sz R₁ Q_P1_tot n_1 ansG1 kindOf1
            qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then
        resumeWith R₁.finishP R₁.tFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          fun outFin _ _ snap₂'' => flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outFin) snap₂''
      else pure false
@[expose] noncomputable def flatCliStage2Raw (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ)
    (p_A : RAMProgram r_A) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (ws₁ : Ws1T) (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ)
    (g1KindStep : G₀.Domain → Fin K₁ → Prop) (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (ws₂ : Ws2T) (flip : Bool) (Q_P2_tot qFuel₂ : ℕ)
    (InvR1 : InvR1T R₁.r) (InvPaused : InvPauT R₂.r) (InvDone : InvDoneT R₂.r)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) : OracleComp (unifSpec + spMS) Bool :=
  open Classical in
  let fStep1 := stepFuel w R₁.tStep R₁.tStepK ws₁.game
  let fPost := stepFuel w R₂.tPost R₂.tPostK ws₂.game
  let resumeWith := flatCliStage2Res (G₁ := G₁) (T₂ := T₂) (Pt := Pt) (ℓ := ℓ) (r₁ := R₁.r) w R₂ ws₂ flip qFuel₂
  match o.2 with
  | .aborted => pure false
  | .done b₂ snap₂ =>
      if ∃ tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2 then
        flatCliStage2R2Fin w R₂ flip b₂ snap₂
      else pure false
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      if ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedInitValidAt (Pt := Pt) (ℓ := ℓ) w (bankSz w) counts0 R₁ qFuelA T_R1_tot Q_P1_tot
            Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
            InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then
        resumeWith R₁.initP R₁.tInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          fun _ c_R1_end qFuel₂' snap₂'' =>
            let sn₁' : RAMSnapshot R₁.r := ⟨c_R1_end.data, c_R1_end.touched⟩
            match ramLoad w (RAMSnapshot.empty r_A) [] with
            | none => flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost ws₂.game.decR flip false sn₁' qFuel₂' snap₂''
            | some c_A0 => flatCliStage2AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPost ws₂.game.decR flip T_A c_A0 qFuelA sn₁' qFuel₂' snap₂''
      else pure false
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 _ =>
      if ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedHandleValidAt (Pt := Pt) (ℓ := ℓ) w (bankSz w) (bankSz w) T_A Q_A Sp_A n_A ans_A p_A
            kindOf0 R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
            g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
            ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then
        resumeWith R₁.handleP (fStep1 g0q) g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          fun outR1 c_R1_end qFuel₂' snap₂'' =>
            let bits0 := BitCodec.encode (⟨g0q, ws₁.game.decR g0q outR1⟩ : Σ q', G₀.Range q')
            let c_A' := relocQNextCfg w c_A ptr0 len0 outR0 outLen0 bits0
            let sn₁' : RAMSnapshot R₁.r := ⟨c_R1_end.data, c_R1_end.touched⟩
            let fin := flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost ws₂.game.decR flip false sn₁' qFuel₂' snap₂''
            if Fits w bits0.length ∧ Fits w (c_A.data.regs outR0 + (packBits w bits0).length) then
              if c_A'.time ≤ T_A then
                flatCliStage2AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPost ws₂.game.decR flip
                  fuelA c_A' qFuelA_rem sn₁' qFuel₂' snap₂''
              else fin
            else fin
      else pure false
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      if ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedFinValidAt (Pt := Pt) (ℓ := ℓ) w (bankSz w) R₁ Q_P1_tot n_1 ansG1 kindOf1
            qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then
        resumeWith R₁.finishP R₁.tFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          fun outFin _ _ snap₂'' => flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outFin) snap₂''
      else pure false
noncomputable abbrev flatCliStage2CompAt (w advLim r1Sz T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ)
    (p_A : RAMProgram r_A) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (ws₁ : Ws1T) (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ)
    (g1KindStep : G₀.Domain → Fin K₁ → Prop) (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (ws₂ : Ws2T) (flip : Bool) (Q_P2_tot Q_G2_tot qFuel₂ : ℕ)
    (InvR1 : InvR1T R₁.r) (InvPaused : InvPauT R₂.r) (InvDone : InvDoneT R₂.r)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) : OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) Bool :=
  capInrChal Q_G2_tot (liftMPrimToHybS0 w ℓ
    (flatCliStage2RawAt w advLim r1Sz T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
      Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o))
@[expose] noncomputable def flatCliStage2Comp (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ)
    (p_A : RAMProgram r_A) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (ws₁ : Ws1T) (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ)
    (g1KindStep : G₀.Domain → Fin K₁ → Prop) (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (ws₂ : Ws2T) (flip : Bool) (Q_P2_tot Q_G2_tot qFuel₂ : ℕ)
    (InvR1 : InvR1T R₁.r) (InvPaused : InvPauT R₂.r) (InvDone : InvDoneT R₂.r)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) : OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) Bool :=
  capInrChal Q_G2_tot (liftMPrimToHybS0 w ℓ
    (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
      Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o))
private theorem allGameQueriesShortWhere_evalRAMPhase_true_c2 {w r₀ T₀ n_sess : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop} {p₀ : RAMProgram r₀}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    {snap : RAMSnapshot r₀} {inBits : List Bool}
    (hCanon : RAMPhaseCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess true)
      p₀ T₀ (bMS ansSess) snap inBits) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
      (evalRAMPhase (spec := spMS) w RAMMacros.none p₀ T₀ snap inBits) := by
  unfold evalRAMPhase ramRunPhase
  cases hL : ramLoad w snap inBits with
  | none => trivial
  | some c₀ =>
      exact allGameQueriesShortWhere_bind
        (allGameQueriesShortWhere_of_ramCanon_true hLawMP hLawS T₀ c₀ (hCanon c₀ hL))
        fun res _ => by cases res <;> trivial
private theorem r1PhaseContOfCfg_at_query {w T₁ fuel : ℕ} {p₁ : RAMProgram r₁} {c : RAMCfg r₁}
    {ptr len outR outLen : Fin r₁} {q : (spMG).Domain} {rem : List Bool}
    (hp : p₁[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T₁)
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := (spMG).Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ (fuel + 1) c =
      ((OracleSpec.query (spec := unifSpec + spMG) (.inr q) :
          OracleComp (unifSpec + spMG) ((spMG).Range q)) >>= fun ans =>
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', (spMG).Range q')
        if Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length) then
          if (relocQNextCfg w c ptr len outR outLen bits).time ≤ T₁ then
            r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuel (relocQNextCfg w c ptr len outR outLen bits)
          else pure ([], RAMSnapshot.empty r₁)
        else pure ([], RAMSnapshot.empty r₁)) := by
  conv_lhs => unfold r1PhaseContOfCfg ramRunWithin ramStepWithin ramStep
  have hPre' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T₁ := by omega
  simp only [hp, ramInstrPreCost, hPre', ↓reduceIte, hFit, hDec, bind_assoc]
  refine bind_congr fun ans => ?_; dsimp only [relocQNextCfg]
  by_cases h1 : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (spMG).Range q')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (spMG).Range q'))).length)
  · simp only [h1.1, h1.2, and_self, ↓reduceIte, pure_bind]
    by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (spMG).Range q'))).length ≤ T₁
    · simp only [h2, ↓reduceIte, pure_bind, r1PhaseContOfCfg, Finset.union_assoc]
    · simp only [h2, ↓reduceIte, pure_bind]
  · simp only [h1, ↓reduceIte, pure_bind]
private theorem r1PhaseContOfCfg_at_nonquery {w T₁ fuel : ℕ} {p₁ : RAMProgram r₁} {c : RAMCfg r₁} :
    r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ (fuel + 1) c =
      (ramStepWithin (spec := spMG) w RAMMacros.none T₁ p₁ c >>= fun st =>
        match st with
        | .next c' => r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuel c'
        | .halt out c' => pure (out, ⟨c'.data, c'.touched⟩)
        | .fault => pure ([], RAMSnapshot.empty r₁)) := by
  conv_lhs => unfold r1PhaseContOfCfg ramRunWithin
  rw [bind_assoc]; exact bind_congr fun | .next _ => rfl | .halt _ _ => by simp only [pure_bind] | .fault => rfl
private theorem evalRAMPhase_eq_r1Cont {w T₁ : ℕ} {p₁ : RAMProgram r₁} {sn : RAMSnapshot r₁}
    {inp : List Bool} {c₀ : RAMCfg r₁} (hLoad : ramLoad w sn inp = some c₀) :
    evalRAMPhase (spec := spMG) w RAMMacros.none p₁ T₁ sn inp =
      r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ T₁ c₀ := by
  unfold evalRAMPhase ramRunPhase r1PhaseContOfCfg; simp only [hLoad]; rfl

section NonQueryLemmas
variable {w T₁ T_A fuel fuelA qFA qF1 qF2 : ℕ} {p₁ : RAMProgram r₁} {p_A : RAMProgram r_A}
  {R₁ : OracleRAMTransducer} {R₂ : TwoStageRAMTransducer} {fStep1 : G₀.Domain → ℕ}
  {decR0 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q} {fPre fPost : G₁.Domain → ℕ}
  {decR1 decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q} {dfltCtx : PrefixCtx} {flip : Bool}
  {snap₁ : RAMSnapshot R₁.r} {snap₂ : RAMSnapshot R₂.r}
private theorem flatCliStage1R1Run_nonquery {β : Type} {onPause onFZ onAbort onHalt}
    {c : RAMCfg r₁} {instr : RAMInstr r₁} (hp : p₁[c.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage1R1Run (Pt := Pt) (ℓ := ℓ) (β := β) w p₁ T₁ R₂ fPre decR1 onPause onFZ onAbort onHalt (fuel + 1) c qF1 snap₂ =
      (ramStepWithin (spec := spMS) w RAMMacros.none T₁ p₁ c >>= fun
        | .next c' => flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFZ onAbort onHalt fuel c' qF1 snap₂
        | .halt out c' => onHalt out c' qF1 snap₂ | .fault => onAbort) := by
  conv_lhs => unfold flatCliStage1R1Run; rw [hp]
  cases instr <;> first | exact absurd rfl (hNQ _ _ _ _) | rfl
private theorem flatCliStage1AdvLoop_nonquery {c_A : RAMCfg r_A} {instr : RAMInstr r_A}
    (hp : p_A[c_A.pc]? = some instr) (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage1AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ fStep1 decR0 R₂ fPre decR1 dfltCtx (fuelA + 1) c_A qFA snap₁ qF1 snap₂ =
      (ramStepWithin (spec := spMS) w RAMMacros.none T_A p_A c_A >>= fun
        | .next c_A' => flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre decR1 dfltCtx fuelA c_A' qFA snap₁ qF1 snap₂
        | .halt out _ => flatCliStage1FinRun w R₁ R₂ fPre decR1 dfltCtx (decodeOrDefault false out) snap₁ qF1 snap₂
        | .fault => flatCliStage1FinRun w R₁ R₂ fPre decR1 dfltCtx false snap₁ qF1 snap₂) := by
  conv_lhs => unfold flatCliStage1AdvLoop; rw [hp]
  cases instr <;> first | exact absurd rfl (hNQ _ _ _ _) | rfl
private theorem flatCliStage2R1Run_nonquery {onHalt} {c : RAMCfg r₁} {instr : RAMInstr r₁}
    (hp : p₁[c.pc]? = some instr) (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage2R1Run (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂ fPost decR2 flip onHalt (fuel + 1) c qF2 snap₂ =
      (ramStepWithin (spec := spMS) w RAMMacros.none T₁ p₁ c >>= fun
        | .next c' => flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c' qF2 snap₂
        | .halt out c' => onHalt out c' qF2 snap₂ | .fault => pure false) := by
  conv_lhs => unfold flatCliStage2R1Run; rw [hp]
  cases instr <;> first | exact absurd rfl (hNQ _ _ _ _) | rfl
private theorem flatCliStage2AdvLoop_nonquery {c_A : RAMCfg r_A} {instr : RAMInstr r_A}
    (hp : p_A[c_A.pc]? = some instr) (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    flatCliStage2AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ fStep1 decR0 R₂ fPost decR2 flip (fuelA + 1) c_A qFA snap₁ qF2 snap₂ =
      (ramStepWithin (spec := spMS) w RAMMacros.none T_A p_A c_A >>= fun
        | .next c_A' => flatCliStage2AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPost decR2 flip fuelA c_A' qFA snap₁ qF2 snap₂
        | .halt out _ => flatCliStage2FinRun w R₁ R₂ fPost decR2 flip (decodeOrDefault false out) snap₁ qF2 snap₂
        | .fault => flatCliStage2FinRun w R₁ R₂ fPost decR2 flip false snap₁ qF2 snap₂) := by
  conv_lhs => unfold flatCliStage2AdvLoop; rw [hp]
  cases instr <;> first | exact absurd rfl (hNQ _ _ _ _) | rfl
end NonQueryLemmas

private structure CliR1Pkg (R₁ : OracleRAMTransducer) (K₁ : ℕ) where
  p₁ : RAMProgram R₁.r
  (T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max : ℕ)
  g1KindOK : Fin K₁ → Prop
  rem₁_0 : Fin K₁ → ℕ
  post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop
  hPostB : ∀ out sn tU qP qG wP, post₁ out sn tU qP qG wP →
    tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0
  hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁
private abbrev CliAdvOKAt (G₀ : OracleSpec ιG0) [BitCodec G₀.Domain]
    [BitCodec (Σ q : G₀.Domain, G₀.Range q)] {r_A K₀ : ℕ}
    (w advLim T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀) (fuelA : ℕ) (rem₀ : Fin K₀ → ℕ) (c_A : RAMCfg r_A) : Prop :=
  ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < advLim)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A ∧
  ramCanonQueriesWhere G₀ w
    (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
    p_A T_A ans_A fuelA c_A ∧
  RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A

section SharedTraversals
variable {w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
    nAns_sess : ℕ}
  {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
  {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop} {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ)
    T₂ Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop} {r1InHi3 : Bool}
  (S : FlatCliSpecAt G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
    qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvR1 InvPre InvPaused InvDone InvPost InvFin r1InHi3)
include S
local notation "resMS" => simulateQ (restrictAnsAt (spec := spMS) (bMS ansSess))
local notation "evMS" => evalRAMPhase (spec := spMS) w RAMMacros.none
local notation "evMG" => evalRAMPhase (spec := spMG) w RAMMacros.none
local notation "fPre2" => stepFuel w R₂.tPre R₂.tPreK ws₂.game
local notation "fPost2" => stepFuel w R₂.tPost R₂.tPostK ws₂.game
local notation "fStep1" => stepFuel w R₁.tStep R₁.tStepK ws₁.game
local notation "PR1OK" => FlatCliPausedR1OKAt (Pt := Pt) (ℓ := ℓ) G₁ w
local notation "s1Raw" => flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx
local notation:max "s1R1(" p1 ", " T1 ")" =>
  flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p1 T1 R₂ fPre2 ws₂.game.decR
local notation "s1Fin" =>
  flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (r_A := r_A) w R₁ R₂ fPre2 ws₂.game.decR dfltCtx
local notation "s1Adv" =>
  flatCliStage1AdvLoop (G₀ := G₀) (G₁ := G₁) w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPre2
    ws₂.game.decR dfltCtx
local notation "s1DefFZ" =>
  flatCliStage1ChDone (G₀ := G₀) (G₁ := G₁) (r_A := r_A) w R₂ dfltCtx false
local notation:max "s2R1(" p1 ", " T1 ")" =>
  flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p1 T1 R₂ fPost2 ws₂.game.decR flip
local notation "s2Fin" =>
  flatCliStage2FinRun (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁ R₂ fPost2 ws₂.game.decR flip
local notation "s2Adv" =>
  flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ fStep1 ws₁.game.decR
    R₂ fPost2 ws₂.game.decR flip
local notation "s2Raw" => flatCliStage2RawAt w (flatCliAdvLim w r1InHi3)
  (flatCliR1Sz w slotWords r1InHi3) T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
  qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit qG_step
  g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot qFuel₂ InvR1 InvPaused InvDone
local notation "s2Comp" => flatCliStage2CompAt w (flatCliAdvLim w r1InHi3)
  (flatCliR1Sz w slotWords r1InHi3) T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
  qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit qG_step
  g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot Q_G2_tot qFuel₂ InvR1 InvPaused InvDone
local notation:max "r1Cont(" T1 ", " p1 ")" => r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T1 p1
local notation:max "stepSup(" sp ", " ans ", " T ", " p ", " c ")" =>
  support (simulateQ (restrictAnsAt (spec := sp) ans) (ramStepWithin (spec := sp) w RAMMacros.none T p c))
set_option quotPrecheck false in
local notation:max "r1QAt(" p1 ", " T1 ", " c ", " ptr ", " len ", " outR ", " outLen ", " q ", " rem ")" =>
  (p1)[(c).pc]? = some (.query ptr len outR outLen) ∧
  (c).time + 1 + wordsFor w ((c).data.regs len) ≤ T1 ∧
  Fits w ((c).data.regs ptr + wordsFor w ((c).data.regs len)) ∧
  BitCodec.decode (α := (spMG).Domain)
    (unpackWords w (c).data.mem ((c).data.regs ptr) ((c).data.regs len)) = some (q, rem)
set_option quotPrecheck false in
local notation:max "r1Fits(" T1 ", " c ", " ptr ", " len ", " outR ", " outLen ", " bits ")" =>
  Fits w (bits).length ∧ Fits w ((c).data.regs outR + (packBits w bits).length) ∧
  (relocQNextCfg w c ptr len outR outLen bits).time ≤ T1
local notation "r1Tail" => r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
local notation "advCont" => advContOfCfg (G := G₀) w T_A p_A dOut
local notation "AdvOK" => CliAdvOKAt G₀ w (flatCliAdvLim w r1InHi3) T_A Q_A Sp_A n_A ans_A p_A kindOf0
set_option quotPrecheck false in
local notation:max "s1R1Std(" p1 ", " T1 ", " op ")" =>
  s1R1(p1, T1) op s1DefFZ (pure (zeroPrefixCtx, .aborted))
set_option quotPrecheck false in
local notation "R2PostP" g1q:max qF':max rem':max tR2:max qP2:max wP2:max =>
  fun respBits sn2' tU qP (_ : ℕ) wP => tU ≤ tR2 ∧ qP ≤ qP2 ∧ wP ≤ wP2 ∧
    (respBits = [] ∨ ((respBits).length ≤ ansG1 g1q ∧
      BitCodec.encode (⟨g1q, ws₂.game.decR g1q respBits⟩ : Σ q', G₁.Range q') =
        BitCodec.encode g1q ++ respBits ∧ InvPost qF' rem' (tR2 - tU) (qP2 - qP) (wP2 - wP) sn2'))
local notation "CompMS" => OracleComp (unifSpec + spMS)
local notation "CompMG" => OracleComp (unifSpec + spMG)
local notation "Sn1" => RAMSnapshot R₁.r
local notation "Sn2" => RAMSnapshot R₂.r
local notation "CliCtx" => FlatCliCtx G₀ G₁ r_A R₁.r R₂.r
local notation "ShMP" => ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
local notation "ShG1" => ShortAnsAt G₁ ansG1
local notation "ShG0" => ShortAnsAt G₀ ans_A
local notation:max "dec0(" rm ", " q ")" => Function.update rm (kindOf0 q) (rm (kindOf0 q) - 1)
local notation:max "dec1(" rm ", " q ")" => Function.update rm (kindOf1 q) (rm (kindOf1 q) - 1)
set_option quotPrecheck false in
local notation:max "encInl(" pq ", " a ")" =>
  BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (spMG).Range q')
set_option quotPrecheck false in
local notation:max "encInr(" g1q ", " a ")" =>
  BitCodec.encode (⟨.inr g1q, a⟩ : Σ q', (spMG).Range q')
set_option quotPrecheck false in
local notation:max "encG0(" g0q ", " a ")" =>
  BitCodec.encode (⟨g0q, a⟩ : Σ q', G₀.Range q')
local notation:max "r1QCont(" T1 ", " p1 ")" => r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w T1 p1
set_option quotPrecheck false in
local notation:max "r1OK(" KP ")" =>
  PR1OK (KP).T₁ (flatCliR1Sz w slotWords r1InHi3) (KP).p₁ ansG1 n_1 kindOf1 (KP).g1KindOK
    (KP).qG_max
set_option quotPrecheck false in
local notation:max "r2Halts(" p2 ", " T2 ", " post2 ")" =>
  RAMPhaseHaltsFlat spMS w p2 T2 T2 (bankSz w) (bMS ansSess)
    (fun s => ∀ x ∈ s, x < bankSz w) post2
local notation:max "r2Canon(" p2 ", " T2 ")" =>
  RAMPhaseCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess true) p2 T2 (bMS ansSess)
private theorem cli_r1Run_ind (K : CliR1Pkg R₁ K₁)
    (P : ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMCfg R₁.r → Prop)
    (hInl : ∀ f qP qG wP rem₁ c ptr len outR outLen pq rem,
      r1QAt(K.p₁, K.T₁, c, ptr, len, outR, outLen, .inl pq, rem) → qP < K.qP1_0 →
      (∀ a, ShMP pq a →
        let bits := encInl(pq, a)
        r1Fits(K.T₁, c, ptr, len, outR, outLen, bits) ∧
        P f (qP + 1) qG (wP + wordsFor w (c.data.regs len) + (packBits w bits).length) rem₁
          (relocQNextCfg w c ptr len outR outLen bits)) →
      P (f + 1) qP qG wP rem₁ c)
    (hInr : ∀ f qP qG wP rem₁ c ptr len outR outLen g1q rem,
      r1QAt(K.p₁, K.T₁, c, ptr, len, outR, outLen, .inr g1q, rem) →
      K.g1KindOK (kindOf1 g1q) → (BitCodec.encode g1q).length ≤ n_1 →
      c.time ≤ K.tR1_0 → qP ≤ K.qP1_0 → qG + 1 ≤ K.qG1_0 → wP ≤ K.wP1_0 → qG < K.qG_max →
      0 < rem₁ (kindOf1 g1q) → RemDecN K.g1KindOK (qG + 1) K.rem₁_0 dec1(rem₁, g1q) →
      r1OK(K) g1q c f ptr len outR outLen qP qG wP K.rem₁_0 dec1(rem₁, g1q) K.post₁ →
      (∀ a, ShG1 g1q a →
        let bits := encInr(g1q, a)
        r1Fits(K.T₁, c, ptr, len, outR, outLen, bits) ∧
        P f qP (qG + 1) wP dec1(rem₁, g1q) (relocQNextCfg w c ptr len outR outLen bits)) →
      P (f + 1) qP qG wP rem₁ c)
    (hNonQ : ∀ f qP qG wP rem₁ c instr, K.p₁[c.pc]? = some instr →
      (∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) →
      RAMStep.fault ∉ stepSup(spMG, bMG ansG1, K.T₁, K.p₁, c) →
      (∀ c', RAMStep.next c' ∈ stepSup(spMG, bMG ansG1, K.T₁, K.p₁, c) →
        P f qP qG wP rem₁ c') →
      (∀ out c', RAMStep.halt out c' ∈ stepSup(spMG, bMG ansG1, K.T₁, K.p₁, c) →
        K.post₁ out ⟨c'.data, c'.touched⟩ c'.time qP qG wP ∧
        RemDecN K.g1KindOK qG K.rem₁_0 rem₁) →
      P (f + 1) qP qG wP rem₁ c) :
    ∀ fuel qP qG wP rem₁ c,
      ramRunHaltsFlat spMG w K.p₁ K.T₁ K.T₁ (flatCliR1Sz w slotWords r1InHi3) (bMG ansG1)
        (fun s => ∀ x ∈ s, x < flatCliR1Sz w slotWords r1InHi3) K.post₁ fuel qP qG wP c →
      ramCanonQueriesWhere spMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 K.g1KindOK)
        K.p₁ K.T₁ (bMG ansG1) fuel c →
      RemDecN K.g1KindOK qG K.rem₁_0 rem₁ → P fuel qP qG wP rem₁ c := by
  have hNE := shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
  have hB4 : ∀ o sn tU qP qG wP, K.post₁ o sn tU qP qG wP →
      tU ≤ K.tR1_0 ∧ qP ≤ K.qP1_0 ∧ qG ≤ K.qG1_0 ∧ wP ≤ K.wP1_0 := fun o sn tU qP qG wP h =>
    let hb := K.hPostB o sn tU qP qG wP h; ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2⟩
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP rem₁ c hH hC hDecN
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault spMG (hH.2.2.2.2.2 .fault)
      by_cases hQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
        obtain ⟨hPre, hFit, q, rem, hDec, hQBuf, hNext⟩ := r1_query_step_next hp hH hC
        have hBuf := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
        cases q with
        | inl pq =>
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr)
                (c.data.regs len)).head? = some false := by rw [hBuf]; rfl
            obtain ⟨a0, ha0⟩ := S.hShortNEMPrim pq
            obtain ⟨_, _, _, _, hH0, _⟩ := hNext a0 ((shortAnsAt_sum_inl_iff _ _ _ _).2 ha0)
            simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte] at hH0
            have hQPLt : qP < K.qP1_0 := by
              have := (ramRunHaltsFlat_counters_le hNE hB4 hH0).2.1; omega
            refine hInl f qP qG wP rem₁ c ptr len outR outLen pq rem
              ⟨hp, hPre, hFit, hDec⟩ hQPLt fun a hSh => ?_
            obtain ⟨hF1, hF2, hT', _, hHN, hCN⟩ := hNext a ((shortAnsAt_sum_inl_iff _ _ _ _).2 hSh)
            simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte] at hHN
            rw [show wP + (c.time + 1 + wordsFor w (c.data.regs len) +
                (packBits w encInl(pq, a)).length - c.time - 1) =
                wP + wordsFor w (c.data.regs len) + (packBits w encInl(pq, a)).length by omega] at hHN
            exact ⟨⟨hF1, hF2, hT'⟩, ih _ _ _ _ _ hHN hCN hDecN⟩
        | inr g1q =>
            obtain ⟨hK1, hG1Len, _, hBs⟩ := hBuf
            have hHead : (unpackWords w c.data.mem (c.data.regs ptr)
                (c.data.regs len)).head? = some true := by rw [hBs]; rfl
            have hB : (some true == some false) = false := rfl
            obtain ⟨a0, ha0⟩ := S.hShortNEG1 g1q
            obtain ⟨_, _, _, _, hH0, _⟩ := hNext a0 ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha0)
            simp only [hHead, hB, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hH0
            obtain ⟨htLe, hqPLe, hqGLe, hwPLe⟩ := ramRunHaltsFlat_counters_le hNE hB4 hH0
            obtain ⟨_, _, hqGMaxLe, _⟩ := ramRunHaltsFlat_counters_le hNE
              (fun o sn tU qP qG wP h =>
                let hb := K.hPostB o sn tU qP qG wP h; ⟨hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2⟩) hH0
            have hQGLt : qG < K.qG_max := by omega
            have hPos := remDecN_pos K.hKB hDecN hQGLt hK1
            have hDecNext := remDecN_step K.hKB hDecN hQGLt hK1
            have hStep1 := fun a hSh => by
              obtain ⟨hF1, hF2, hT', hIco, hHN, hCN⟩ :=
                hNext a ((shortAnsAt_sum_inr_iff _ _ _ _).2 hSh)
              simp only [hHead, hB, Bool.not_false, Bool.true_and,
                Bool.false_eq_true, ↓reduceIte] at hHN
              exact And.intro hF1 (And.intro hF2 (And.intro hT' (And.intro hIco (And.intro hHN hCN))))
            exact hInr f qP qG wP rem₁ c ptr len outR outLen g1q rem ⟨hp, hPre, hFit, hDec⟩ hK1
              hG1Len (by dsimp only at htLe; omega) hqPLe hqGLe hwPLe hQGLt hPos hDecNext
              ⟨K.hKB, hDecNext, hStep1⟩ fun a hSh =>
                let ⟨hF1, hF2, hT', _, hHN, hCN⟩ := hStep1 a hSh
                ⟨⟨hF1, hF2, hT'⟩, ih _ _ _ _ _ hHN hCN hDecNext⟩
      · have hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun a b c d h => hQ ⟨a, b, c, d, h⟩
        refine hNonQ f qP qG wP rem₁ c instr hp hNQ (hH.2.2.2.2.2 .fault)
          (fun c' hInS => by
            have hHN := hH.2.2.2.2.2 (.next c') hInS; simp only [hp] at hHN
            exact ih qP qG wP rem₁ c'
              (by cases instr <;> first | exact absurd rfl (hNQ _ _ _ _) | exact hHN)
              (hC.2 (.next c') hInS) hDecN)
          fun out c' hInS => ⟨(hH.2.2.2.2.2 (.halt out c') hInS).2.2.2.2, hDecN⟩
private abbrev cli_r1PkgInit : CliR1Pkg R₁ K₁ :=
  { p₁ := R₁.initP, T₁ := R₁.tInit, tR1_0 := T_R1_tot, qP1_0 := Q_P1_tot, qG1_0 := Q_G1_tot,
    wP1_0 := W_P1_tot, qG_max := qG_init, g1KindOK := g1KindInit, rem₁_0 := counts1,
    post₁ := fun _ sn tU qP qG wP =>
      tU ≤ T_R1_tot ∧ qP ≤ Q_P1_tot ∧ qG ≤ Q_G1_tot ∧ qG ≤ qG_init ∧ wP ≤ W_P1_tot ∧
      ∀ rem₁', RemDecN g1KindInit qG counts1 rem₁' →
        InvR1 qFuelA counts0 (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP) rem₁' sn,
    hPostB := fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, hKB := S.hR1InitKindBound }
omit S in
private abbrev cli_r1PkgPausedHandle (g0q : G₀.Domain) (qFA : ℕ) (rem₀ : Fin K₀ → ℕ)
    (tR1_0 qP1_0 qG1_0 wP1_0 : ℕ) (rem₁_0 : Fin K₁ → ℕ)
    (hKB : ∀ k₁, g1KindStep g0q k₁ → qG_step g0q ≤ rem₁_0 k₁) : CliR1Pkg R₁ K₁ :=
  { p₁ := R₁.handleP, T₁ := fStep1 g0q, tR1_0 := tR1_0, qP1_0 := qP1_0, qG1_0 := qG1_0,
    wP1_0 := wP1_0, qG_max := qG_step g0q, g1KindOK := g1KindStep g0q, rem₁_0 := rem₁_0,
    post₁ := fun out sn tU qP qG wP =>
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_step g0q ∧ wP ≤ wP1_0 ∧ out.length ≤ ans_A g0q ∧
      BitCodec.encode (⟨g0q, ws₁.game.decR g0q out⟩ : Σ q', G₀.Range q') = BitCodec.encode g0q ++ out ∧
      ∀ rem₁', RemDecN (g1KindStep g0q) qG rem₁_0 rem₁' →
        InvR1 qFA rem₀ (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) rem₁' sn,
    hPostB := fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, hKB := hKB }
omit S in
private abbrev cli_r1PkgPausedFin (tR1_0 qP1_0 qG1_0 wP1_0 : ℕ) (rem₁_0 : Fin K₁ → ℕ)
    (hKB : ∀ k₁, g1KindFin k₁ → qG_fin ≤ rem₁_0 k₁) : CliR1Pkg R₁ K₁ :=
  { p₁ := R₁.finishP, T₁ := R₁.tFin, tR1_0 := tR1_0, qP1_0 := qP1_0, qG1_0 := qG1_0,
    wP1_0 := wP1_0, qG_max := qG_fin, g1KindOK := g1KindFin, rem₁_0 := rem₁_0,
    post₁ := fun out _ tU qP qG wP =>
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_fin ∧ wP ≤ wP1_0 ∧
      ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem),
    hPostB := fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, hKB := hKB }
private abbrev cli_r1PkgFin {fuelA tR1 qP1 qG1 wP1 : ℕ} {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ}
    {snap₁ : RAMSnapshot R₁.r} (hIR1 : InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁) : CliR1Pkg R₁ K₁ :=
  cli_r1PkgPausedFin tR1 qP1 qG1 wP1 rem₁ (S.hR1FinKindBound _ _ _ _ _ _ _ _ hIR1)
private abbrev cli_r1PkgHandle {qFA' tR1 qP1 qG1 wP1 : ℕ} {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ}
    {snap₁ : RAMSnapshot R₁.r} {g0q : G₀.Domain} (hIR1 : InvR1 (qFA' + 1) rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hPos : 0 < rem₀ (kindOf0 g0q)) (hLen : (BitCodec.encode g0q).length ≤ n_A) : CliR1Pkg R₁ K₁ :=
  cli_r1PkgPausedHandle (G₁ := G₁) (T₁ := T₁) (Pt := Pt) (ℓ := ℓ) (w := w) (ans_A := ans_A)
    (ws₁ := ws₁) (InvR1 := InvR1) g0q qFA' (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1))
    tR1 qP1 qG1 wP1 rem₁ (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hIR1 hPos hLen)

omit S in
@[expose] def FlatCliMidValid (HPau : G₁.Domain → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop)
    (allowAbort : Bool) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (qP1 qP2 : ℕ) : Prop :=
  match o.2 with
  | .aborted => allowAbort = true
  | .done _ snap₂ => ∃ tR2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2
  | .pausedInit g1q snap₂ c f ptr len outR outLen _ =>
      ∃ rem₁ tR1 qG1 wP1 tR2 wP2,
        FlatCliPausedInitValidAt (Pt := Pt) (ℓ := ℓ) w (flatCliR1Sz w slotWords r1InHi3) counts0
          R₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init
          g1KindInit R₂ Q_P2_tot InvR1 InvPaused g1q snap₂ c f ptr len outR outLen rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧ HPau g1q rem₁ snap₂
  | .pausedHandle g1q snap₂ c f ptr len outR outLen _ g0q c_A fA qFA ptr0 len0 outR0 outLen0 _ =>
      ∃ rem₀ rem₁ tR1 qG1 wP1 tR2 wP2,
        FlatCliPausedHandleValidAt (Pt := Pt) (ℓ := ℓ) w (flatCliAdvLim w r1InHi3)
          (flatCliR1Sz w slotWords r1InHi3) T_A Q_A Sp_A n_A ans_A p_A kindOf0
          R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
          g1q snap₂ c f ptr len outR outLen g0q c_A fA qFA ptr0 len0 outR0 outLen0
          rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧ HPau g1q rem₁ snap₂
  | .pausedFin g1q snap₂ c f ptr len outR outLen _ _ =>
      ∃ rem₁ tR1 qG1 wP1 tR2 wP2,
        FlatCliPausedFinValidAt (Pt := Pt) (ℓ := ℓ) w (flatCliR1Sz w slotWords r1InHi3) R₁
          Q_P1_tot n_1 ansG1 kindOf1 qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c f ptr len
          outR outLen rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧ HPau g1q rem₁ snap₂

local notation "midValid(" H ", " a ")" =>
  FlatCliMidValid (Pt := Pt) (ℓ := ℓ) (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
    (Sp_A := Sp_A) (n_A := n_A) (ans_A := ans_A) (p_A := p_A) (kindOf0 := kindOf0)
    (counts0 := counts0) (ws₁ := ws₁) (qFuelA := qFuelA) (T_R1_tot := T_R1_tot)
    (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot) (n_1 := n_1)
    (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1) (qG_init := qG_init)
    (g1KindInit := g1KindInit) (qG_step := qG_step) (g1KindStep := g1KindStep)
    (qG_fin := qG_fin) (g1KindFin := g1KindFin) (Q_P2_tot := Q_P2_tot) (InvR1 := InvR1)
    (InvPaused := InvPaused) (InvDone := InvDone) (r1InHi3 := r1InHi3) H a

omit S in
private structure CliStageOps {γ PArg : Type}
    (R2Inv : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → Sn2 → Prop)
    (r1Run : PArg → (p₁ : RAMProgram R₁.r) → ℕ →
      (List Bool → RAMCfg R₁.r → ℕ → Sn2 → CompMS γ) →
      ℕ → RAMCfg R₁.r → ℕ → Sn2 → CompMS γ)
    (finRun : Bool → Sn1 → ℕ → Sn2 → CompMS γ)
    (advLoop : ℕ → RAMCfg r_A → ℕ → Sn1 → ℕ → Sn2 → CompMS γ) where
  Goal : ℕ → ℕ → CompMS γ → CompMG Bool → ℕ → Sn2 → Prop
  hMPrim : ∀ (KP : CliR1Pkg R₁ K₁) pa onHalt tail f qP (_qG _wP : ℕ) rem₁
    c ptr len outR outLen pq rem qF tR2 qP2 wP2 sn2,
    r1QAt(KP.p₁, KP.T₁, c, ptr, len, outR, outLen, .inl pq, rem) → qP < KP.qP1_0 →
    R2Inv qF rem₁ tR2 qP2 wP2 sn2 →
    (∀ a, ShMP pq a →
      let bits := encInl(pq, a)
      let c' := relocQNextCfg w c ptr len outR outLen bits
      r1Fits(KP.T₁, c, ptr, len, outR, outLen, bits) ∧
      Goal (KP.qP1_0 - (qP + 1)) qP2 (r1Run pa KP.p₁ KP.T₁ onHalt f c' qF sn2)
        (r1Cont(KP.T₁, KP.p₁) f c' >>= tail) qF sn2) →
    Goal (KP.qP1_0 - qP) qP2 (r1Run pa KP.p₁ KP.T₁ onHalt (f + 1) c qF sn2)
      (r1Cont(KP.T₁, KP.p₁) (f + 1) c >>= tail) qF sn2
  hNonQ_R1 : ∀ (KP : CliR1Pkg R₁ K₁) pa onHalt tail f qP (_qG _wP : ℕ) (_rem₁ : Fin K₁ → ℕ)
    c instr qF (_tR2 : ℕ) qP2 (_wP2 : ℕ) sn2,
    KP.p₁[c.pc]? = some instr → (∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) →
    RAMStep.fault ∉ stepSup(spMG, bMG ansG1, KP.T₁, KP.p₁, c) →
    (∀ c', RAMStep.next c' ∈ stepSup(spMG, bMG ansG1, KP.T₁, KP.p₁, c) →
      Goal (KP.qP1_0 - qP) qP2 (r1Run pa KP.p₁ KP.T₁ onHalt f c' qF sn2)
        (r1Cont(KP.T₁, KP.p₁) f c' >>= tail) qF sn2) →
    (∀ out c', RAMStep.halt out c' ∈ stepSup(spMG, bMG ansG1, KP.T₁, KP.p₁, c) →
      Goal (KP.qP1_0 - qP) qP2 (onHalt out c' qF sn2) (tail (out, ⟨c'.data, c'.touched⟩)) qF sn2) →
    Goal (KP.qP1_0 - qP) qP2 (r1Run pa KP.p₁ KP.T₁ onHalt (f + 1) c qF sn2)
      (r1Cont(KP.T₁, KP.p₁) (f + 1) c >>= tail) qF sn2
  hNonQ_Adv : ∀ fA (_rem₀ : Fin K₀ → ℕ) c_A instr qFA (_tR1 : ℕ) qP1 (_qG1 _wP1 : ℕ)
    (_rem₁ : Fin K₁ → ℕ) qF (_tR2 : ℕ) qP2 (_wP2 : ℕ) sn1 sn2,
    p_A[c_A.pc]? = some instr → (∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) →
    RAMStep.fault ∉ stepSup(G₀, ans_A, T_A, p_A, c_A) →
    (∀ c_A', RAMStep.next c_A' ∈ stepSup(G₀, ans_A, T_A, p_A, c_A) →
      Goal qP1 qP2 (advLoop fA c_A' qFA sn1 qF sn2) (r1Tail (advCont fA c_A') qFA sn1) qF sn2) →
    (∀ out c_A', RAMStep.halt out c_A' ∈ stepSup(G₀, ans_A, T_A, p_A, c_A) →
      (∃ y r, BitCodec.decode (α := Bool) out = some (y, r)) ∧
      Goal qP1 qP2 (finRun (decodeOrDefault false out) sn1 qF sn2)
        (evMG R₁.finishP R₁.tFin sn1 (ws₁.cAOut.encode (decodeOrDefault false out)) >>=
          fun p => pure (ws₁.cOut.decodeOut p.1)) qF sn2) →
    Goal qP1 qP2 (advLoop (fA + 1) c_A qFA sn1 qF sn2)
      (r1Tail (advCont (fA + 1) c_A) qFA sn1) qF sn2

set_option quotPrecheck false in
local notation "StageOps" => CliStageOps (Pt := Pt) (ℓ := ℓ) (w := w) (K₀ := K₀)
  (T_A := T_A) (ans_A := ans_A) (p_A := p_A) (dOut := dOut) (R₁ := R₁) (ws₁ := ws₁)
  (ansG1 := ansG1) (R₂ := R₂)

private theorem CliStageOps.execR1 {γ PArg : Type} {R2Inv r1Run finRun advLoop}
    (O : StageOps R2Inv r1Run finRun advLoop)
    (KP : CliR1Pkg R₁ K₁) (pa : PArg)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → Sn2 → CompMS γ)
    (tail : List Bool × Sn1 → CompMG Bool)
    (hG1 : ∀ f qP qG wP rem₁ c ptr len outR outLen g1q rem qF tR2 qP2 wP2 sn2,
      r1QAt(KP.p₁, KP.T₁, c, ptr, len, outR, outLen, .inr g1q, rem) →
      (BitCodec.encode g1q).length ≤ n_1 →
      c.time ≤ KP.tR1_0 → qP ≤ KP.qP1_0 → qG + 1 ≤ KP.qG1_0 → wP ≤ KP.wP1_0 →
      0 < rem₁ (kindOf1 g1q) → R2Inv qF rem₁ tR2 qP2 wP2 sn2 →
      r1OK(KP) g1q c f ptr len outR outLen qP qG wP KP.rem₁_0 dec1(rem₁, g1q) KP.post₁ →
      (∀ a, ShG1 g1q a →
        let bits := encInr(g1q, a)
        let c' := relocQNextCfg w c ptr len outR outLen bits
        r1Fits(KP.T₁, c, ptr, len, outR, outLen, bits) ∧
        ∀ qF' tR2' qP2' wP2' sn2', R2Inv qF' dec1(rem₁, g1q) tR2' qP2' wP2' sn2' →
          O.Goal (KP.qP1_0 - qP) qP2' (r1Run pa KP.p₁ KP.T₁ onHalt f c' qF' sn2')
            (r1Cont(KP.T₁, KP.p₁) f c' >>= tail) qF' sn2') →
      O.Goal (KP.qP1_0 - qP) qP2 (r1Run pa KP.p₁ KP.T₁ onHalt (f + 1) c qF sn2)
        (r1Cont(KP.T₁, KP.p₁) (f + 1) c >>= tail) qF sn2)
    (hOH : ∀ out c' t qP qG wP qF' rem₁' tR2' qP2' wP2' sn2',
      KP.post₁ out ⟨c'.data, c'.touched⟩ t qP qG wP → RemDecN KP.g1KindOK qG KP.rem₁_0 rem₁' →
      R2Inv qF' rem₁' tR2' qP2' wP2' sn2' →
      O.Goal (KP.qP1_0 - qP) qP2' (onHalt out c' qF' sn2')
        (tail (out, ⟨c'.data, c'.touched⟩)) qF' sn2') :
    ∀ fuel qP qG wP qF tR2 qP2 wP2 rem₁ c sn2,
      ramRunHaltsFlat spMG w KP.p₁ KP.T₁ KP.T₁ (flatCliR1Sz w slotWords r1InHi3) (bMG ansG1)
        (fun s => ∀ x ∈ s, x < flatCliR1Sz w slotWords r1InHi3) KP.post₁ fuel qP qG wP c →
      ramCanonQueriesWhere spMG w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 KP.g1KindOK)
        KP.p₁ KP.T₁ (bMG ansG1) fuel c →
      RemDecN KP.g1KindOK qG KP.rem₁_0 rem₁ → R2Inv qF rem₁ tR2 qP2 wP2 sn2 →
      O.Goal (KP.qP1_0 - qP) qP2 (r1Run pa KP.p₁ KP.T₁ onHalt fuel c qF sn2)
        (r1Cont(KP.T₁, KP.p₁) fuel c >>= tail) qF sn2 :=
  fun fuel qP qG wP qF tR2 qP2 wP2 rem₁ c sn2 hH hC hDec hR2 =>
    cli_r1Run_ind S KP (fun f qP' _ _ rm c => ∀ qF tR2 qP2 wP2 sn2, R2Inv qF rm tR2 qP2 wP2 sn2 →
        O.Goal (KP.qP1_0 - qP') qP2 (r1Run pa KP.p₁ KP.T₁ onHalt f c qF sn2)
          (r1Cont(KP.T₁, KP.p₁) f c >>= tail) qF sn2)
      (fun f qP qG wP rm c p l o ol pq rem hQA hLt hSt qF t q wp sn hI =>
        O.hMPrim KP pa onHalt tail f qP qG wP rm c p l o ol pq rem qF t q wp sn hQA hLt hI
          fun a hSh => let ⟨hF, hIH⟩ := hSt a hSh; ⟨hF, hIH qF t q wp sn hI⟩)
      (fun f qP qG wP rm c p l o ol g1q rem hQA _ hLen hT hqP hqG hwP _ hPos _ hOK hSt
          qF t q wp sn hI =>
        hG1 f qP qG wP rm c p l o ol g1q rem qF t q wp sn hQA hLen hT hqP hqG hwP hPos hI hOK hSt)
      (fun f qP qG wP rm c instr hp hNQ hNF hNx hHl qF t q wp sn hI =>
        O.hNonQ_R1 KP pa onHalt tail f qP qG wP rm c instr qF t q wp sn hp hNQ hNF
          (fun c' hIn => hNx c' hIn qF t q wp sn hI)
          fun out c' hIn =>
            hOH out c' c'.time qP qG wP qF rm t q wp sn (hHl out c' hIn).1 (hHl out c' hIn).2 hI)
      fuel qP qG wP rem₁ c hH hC hDec qF tR2 qP2 wP2 sn2 hR2

private theorem CliStageOps.execAdv {γ PArg : Type}
    {R2Inv : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → Sn2 → Prop}
    {r1Run : PArg → (p₁ : RAMProgram R₁.r) → ℕ →
      (List Bool → RAMCfg R₁.r → ℕ → Sn2 → CompMS γ) →
      ℕ → RAMCfg R₁.r → ℕ → Sn2 → CompMS γ}
    {finRun : Bool → Sn1 → ℕ → Sn2 → CompMS γ}
    {advLoop : ℕ → RAMCfg r_A → ℕ → Sn1 → ℕ → Sn2 → CompMS γ}
    (O : StageOps R2Inv r1Run finRun advLoop)
    (hFin : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 b₁,
      qP1 ≤ Q_P1_tot → InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 → R2Inv qF rem₁ tR2 qP2 wP2 sn2 →
      O.Goal qP1 qP2 (finRun b₁ sn1 qF sn2)
        (evMG R₁.finishP R₁.tFin sn1 (ws₁.cAOut.encode b₁) >>=
          fun p => pure (ws₁.cOut.decodeOut p.1)) qF sn2)
    (hAdvZero : ∀ fA c_A ptr len outR outLen g0q rem sn1 qF sn2,
      p_A[c_A.pc]? = some (.query ptr len outR outLen) →
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A →
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) →
      BitCodec.decode (α := G₀.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (g0q, rem) →
      advLoop (fA + 1) c_A 0 sn1 qF sn2 = finRun false sn1 qF sn2)
    (hAdvSucc : ∀ fA rem₀ c_A ptr len outR outLen g0q rem qFA' tR1 qP1 qG1 wP1 rem₁
      qF tR2 qP2 wP2 sn1 sn2,
      p_A[c_A.pc]? = some (.query ptr len outR outLen) →
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A →
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) →
      BitCodec.decode (α := G₀.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (g0q, rem) →
      (BitCodec.encode g0q).length ≤ n_A → 0 < rem₀ (kindOf0 g0q) → qP1 ≤ Q_P1_tot →
      InvR1 (qFA' + 1) rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 → R2Inv qF rem₁ tR2 qP2 wP2 sn2 →
      FlatSessionPrologueModel.FlatModelPausedAdvOKAt G₀ w T_A Q_A Sp_A n_A ans_A
        (flatCliAdvLim w r1InHi3) p_A kindOf0 g0q c_A fA ptr len outR outLen dec0(rem₀, g0q) →
      (∀ a, ShG0 g0q a →
        let bits := encG0(g0q, a)
        let c_A' := relocQNextCfg w c_A ptr len outR outLen bits
        r1Fits(T_A, c_A, ptr, len, outR, outLen, bits) ∧
        ∀ qFA tR1' qP1' qG1' wP1' rem₁' qF' tR2' qP2' wP2' sn1' sn2',
          qP1' ≤ Q_P1_tot → InvR1 qFA dec0(rem₀, g0q) tR1' qP1' qG1' wP1' rem₁' sn1' →
          R2Inv qF' rem₁' tR2' qP2' wP2' sn2' →
          O.Goal qP1' qP2' (advLoop fA c_A' qFA sn1' qF' sn2')
            (r1Tail (advCont fA c_A') qFA sn1') qF' sn2') →
      O.Goal qP1 qP2 (advLoop (fA + 1) c_A (qFA' + 1) sn1 qF sn2)
        (evMG R₁.handleP (fStep1 g0q) sn1 (BitCodec.encode g0q) >>= fun p =>
          r1Tail (advQueryCont w T_A p_A dOut fA c_A ptr len outR outLen g0q
            (ws₁.game.decR g0q p.1)) qFA' p.2) qF sn2) :
    ∀ fuelA rem₀ c_A, AdvOK fuelA rem₀ c_A →
      ∀ qFA tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2,
        qP1 ≤ Q_P1_tot → InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 → R2Inv qF rem₁ tR2 qP2 wP2 sn2 →
        O.Goal qP1 qP2 (advLoop fuelA c_A qFA sn1 qF sn2)
          (r1Tail (advCont fuelA c_A) qFA sn1) qF sn2 := by
  refine flatAdvLoop_ind (by have := G_geom.hw_lo; omega) S.hLawG0 _ ?_ ?_
  · intro fA rem₀ c_A ptr len outR outLen g0q hp hPre hFit hDec hLen hPos hAdvOK hStep
      qFA tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 hq1 hIR1 hR2
    rw [advContOfCfg_at_query hp hPre hFit hDec]
    cases qFA with
    | zero =>
        rw [hAdvZero fA c_A ptr len outR outLen g0q _ sn1 qF sn2 hp hPre hFit hDec]
        unfold r1TailFromLoop; rw [runRAMHandleLoop_query_zero]
        simp only [pure_bind, S.hWire1.hAOutDef]
        exact hFin 0 rem₀ tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 false hq1 hIR1 hR2
    | succ qFA' =>
        unfold r1TailFromLoop; rw [runRAMHandleLoop_query_succ]
        simp only [S.hWire1.hGameEnc, bind_assoc]
        exact hAdvSucc fA rem₀ c_A ptr len outR outLen g0q _ qFA' tR1 qP1 qG1 wP1 rem₁
          qF tR2 qP2 wP2 sn1 sn2 hp hPre hFit hDec hLen hPos hq1 hIR1 hR2 hAdvOK
          fun a ha => let ⟨h1, h2, h3, hK⟩ := hStep a ha; ⟨⟨h1, h2, h3⟩, hK⟩
  · intro fA rem₀ c_A instr hp hNQ hNF hNx hHl
      qFA tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 hq1 hIR1 hR2
    exact O.hNonQ_Adv fA rem₀ c_A instr qFA tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 hp hNQ hNF
      (fun c_A' hIn => hNx c_A' hIn qFA tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 hq1 hIR1 hR2)
      fun out c_A' hIn => ⟨hHl out c_A' hIn,
        hFin qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2
          (decodeOrDefault false out) hq1 hIR1 hR2⟩

private theorem cli_stage1_raw (HPre : ℕ → (Fin K₁ → ℕ) → Sn2 → Prop)
    (HPau : G₁.Domain → (Fin K₁ → ℕ) → Sn2 → Prop) (allowAbort : Bool)
    (O : StageOps (fun qF rm t q w sn => q ≤ Q_P2_tot ∧ InvPre qF rm t q w sn ∧ HPre qF rm sn)
      (fun onPause p1 T1 => s1R1Std(p1, T1, onPause)) s1Fin s1Adv)
    (GoalTop : CompMS CliCtx → Prop)
    (hCD : ∀ qF1 rem₁ tR2 qP2 wP2 sn2 b₂ qP1, qP2 ≤ Q_P2_tot → InvPre qF1 rem₁ tR2 qP2 wP2 sn2 →
      O.Goal qP1 qP2 (evMS R₂.chDoneP R₂.tCD sn2 [b₂] >>=
        fun (chBits, sn2') => pure (decodeOrDefault dfltCtx chBits, .done b₂ sn2'))
        (pure b₂) qF1 sn2)
    (hR2Pre : ∀ (KP : CliR1Pkg R₁ K₁) onPause onHalt tail f qP (_qG _wP : ℕ) rem₁
      c ptr len outR outLen g1q rem qF1 tR2 qP2 wP2 sn2,
      r1QAt(KP.p₁, KP.T₁, c, ptr, len, outR, outLen, .inr g1q, rem) →
      (BitCodec.encode g1q).length ≤ n_1 → 0 < rem₁ (kindOf1 g1q) →
      qP2 ≤ Q_P2_tot → InvPre qF1 rem₁ tR2 qP2 wP2 sn2 → HPre qF1 rem₁ sn2 →
      (∀ ch sn2' tR2' qP2' wP2' k1, qP2' ≤ Q_P2_tot →
        InvPaused g1q dec1(rem₁, g1q) tR2' qP2' wP2' sn2' → HPau g1q dec1(rem₁, g1q) sn2' →
        ∃ mid, onPause g1q ch sn2' c f ptr len outR outLen k1 =
            pure (decodeOrDefault dfltCtx ch, mid) ∧
          midValid(HPau, allowAbort) (decodeOrDefault dfltCtx ch, mid) (KP.qP1_0 - qP) qP2' ∧
          ∀ mI, mid.toRAMMid mI w T_A qFuelA p_A dOut R₁ ws₁ = .paused g1q sn2' fun ans₁ =>
            simulateQ mI (r1QCont(KP.T₁, KP.p₁) f c ptr len outR outLen g1q ans₁ >>= tail)) →
      (∀ a, ShG1 g1q a →
        let bits := encInr(g1q, a)
        let c' := relocQNextCfg w c ptr len outR outLen bits
        r1Fits(KP.T₁, c, ptr, len, outR, outLen, bits) ∧
        ∀ qF1' tR2' qP2' wP2' sn2', qP2' ≤ Q_P2_tot →
          InvPre qF1' dec1(rem₁, g1q) tR2' qP2' wP2' sn2' → HPre qF1' dec1(rem₁, g1q) sn2' →
          O.Goal (KP.qP1_0 - qP) qP2' (s1R1Std(KP.p₁, KP.T₁, onPause) onHalt f c' qF1' sn2')
            (r1Cont(KP.T₁, KP.p₁) f c' >>= tail) qF1' sn2') →
      O.Goal (KP.qP1_0 - qP) qP2 (s1R1Std(KP.p₁, KP.T₁, onPause) onHalt (f + 1) c qF1 sn2)
        (r1Cont(KP.T₁, KP.p₁) (f + 1) c >>= tail) qF1 sn2)
    (hInitBind : ∀ c_R1_0 c_A0 (_hLoad1 : ramLoad w (RAMSnapshot.empty R₁.r) [] = some c_R1_0)
      (_hLA : ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0) (onPause onHalt : _),
      (∀ tU2 qP2' wP2' sn2_0, qP2' ≤ Q_P2_tot →
        InvPre qFuel₁ counts1 (T_R2_tot - tU2) (Q_P2_tot - qP2') (W_P2_tot - wP2') sn2_0 →
        HPre qFuel₁ counts1 sn2_0 →
        O.Goal Q_P1_tot (Q_P2_tot - qP2')
          (s1R1Std(R₁.initP, R₁.tInit, onPause) onHalt R₁.tInit c_R1_0 qFuel₁ sn2_0)
          (r1Cont(R₁.tInit, R₁.initP) R₁.tInit c_R1_0 >>= fun q =>
            r1Tail (evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) qFuelA q.2)
          qFuel₁ sn2_0) →
      GoalTop (evMS R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) [] >>= fun (_, sn2_0) =>
        s1R1Std(R₁.initP, R₁.tInit, onPause) onHalt R₁.tInit c_R1_0 qFuel₁ sn2_0)) :
    GoalTop s1Raw := by
  let PA_OK (KP : CliR1Pkg R₁ K₁)
      (onPause : G₁.Domain → List Bool → Sn2 → RAMCfg R₁.r → ℕ →
        Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ → CompMS CliCtx)
      (tail : List Bool × Sn1 → CompMG Bool) : Prop :=
    ∀ g1q ch sn2' c f ptr len outR outLen k1 qP qG wP rem₁' tR2' qP2' wP2',
      c.time ≤ KP.tR1_0 → qP ≤ KP.qP1_0 → qG + 1 ≤ KP.qG1_0 → wP ≤ KP.wP1_0 → qP2' ≤ Q_P2_tot →
      InvPaused g1q rem₁' tR2' qP2' wP2' sn2' → HPau g1q rem₁' sn2' →
      r1OK(KP) g1q c f ptr len outR outLen qP qG wP KP.rem₁_0 rem₁' KP.post₁ →
      ∃ mid, onPause g1q ch sn2' c f ptr len outR outLen k1 =
          pure (decodeOrDefault dfltCtx ch, mid) ∧
        midValid(HPau, allowAbort) (decodeOrDefault dfltCtx ch, mid) (KP.qP1_0 - qP) qP2' ∧
        ∀ mI, mid.toRAMMid mI w T_A qFuelA p_A dOut R₁ ws₁ = .paused g1q sn2' fun ans₁ =>
          simulateQ mI (r1QCont(KP.T₁, KP.p₁) f c ptr len outR outLen g1q ans₁ >>= tail)
  have hR1Run := fun (KP : CliR1Pkg R₁ K₁) onPause onHalt tail (hAct : PA_OK KP onPause tail) hOH =>
    O.execR1 S KP onPause onHalt tail
      (fun f qP qG wP rm c p l o ol g1q rem qF t q wp sn hQA hLen hT hqP hqG hwP hPos hI hOK hSt =>
        hR2Pre KP onPause onHalt tail f qP qG wP rm c p l o ol g1q rem qF t q wp sn hQA hLen hPos
          hI.1 hI.2.1 hI.2.2
          (fun ch sn' t' q' wp' k1 hq' hIP' hHP' =>
            hAct g1q ch sn' c f p l o ol k1 qP qG wP _ t' q' wp' hT hqP hqG hwP hq' hIP' hHP' hOK)
          fun a hSh => let ⟨hF, hK⟩ := hSt a hSh
            ⟨hF, fun qF' t' q' wp' sn' hq' hIP' hHP' => hK qF' t' q' wp' sn' ⟨hq', hIP', hHP'⟩⟩) hOH
  have hFin : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 b₁,
      qP1 ≤ Q_P1_tot → InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 →
      (qP2 ≤ Q_P2_tot ∧ InvPre qF rem₁ tR2 qP2 wP2 sn2 ∧ HPre qF rem₁ sn2) →
      O.Goal qP1 qP2 (s1Fin b₁ sn1 qF sn2)
        (evMG R₁.finishP R₁.tFin sn1 (ws₁.cAOut.encode b₁) >>=
          fun p => pure (ws₁.cOut.decodeOut p.1)) qF sn2 :=
    fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 b₁ hq1 hIR1 hI => by
      obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 b₁ hIR1
      rw [S.hWire1.hAOutEnc b₁, evalRAMPhase_eq_r1Cont hLoad, ← Nat.sub_zero qP1]
      unfold flatCliStage1FinRun; rw [hLoad]
      exact hR1Run (cli_r1PkgFin S hIR1)
        (fun g1q ch sn2' c f ptr len outR outLen k1 =>
          pure (decodeOrDefault dfltCtx ch, .pausedFin g1q sn2' c f ptr len outR outLen k1 b₁))
        (fun outFin _ _ sn2' => evMS R₂.chDoneP R₂.tCD sn2' [decodeOrDefault false outFin] >>=
          fun p => pure (decodeOrDefault dfltCtx p.1, .done (decodeOrDefault false outFin) p.2)) _
        (fun g1q ch sn2' c f ptr len outR outLen k1 qP qG wP rem₁' tR2' qP2' wP2'
            ht hqP hqG hwP hq2' hIPau hHPau hOK => by
          dsimp only [cli_r1PkgFin, cli_r1PkgPausedFin] at hqP hqG hwP ⊢
          exact ⟨_, rfl, ⟨rem₁', tR1 - c.time, qG1 - (qG + 1), wP1 - wP, tR2', wP2',
            ⟨by omega, hq2', hIPau, tR1, qP1, qG1, wP1, qP, qG, wP, rem₁, ht, rfl,
              by omega, hq1, by omega, by omega, hOK⟩, hHPau⟩, fun _ => rfl⟩)
        (fun out _ _ _ _ _ qF' rem₁' tR2' qP2' wP2' sn2' _ _ hI' => by
          dsimp only; rw [S.hWire1.hOutDec]
          exact hCD qF' rem₁' tR2' qP2' wP2' sn2' _ _ hI'.1 hI'.2.1)
        R₁.tFin 0 0 0 qF tR2 qP2 wP2 rem₁ c₀ sn2 hHFin (hCFin c₀ hLoad) (.zero rem₁) hI
  have hAdv := O.execAdv S hFin
    (fun _ _ _ _ _ _ _ _ _ _ _ hp hPre hFit hDec => by
      unfold flatCliStage1AdvLoop; simp only [hp, hPre, hFit, hDec, ↓reduceIte])
    fun fA rem₀ c_A ptr len outR outLen g0q _ qFA' tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2
        hp hPre hFit hDec hLen hPos hq1 hIR1 hI hAdvOK hStep => by
      obtain ⟨⟨c₀_h, hLoadH, hHH⟩, hCH⟩ :=
        S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 g0q hIR1 hPos hLen
      rw [evalRAMPhase_eq_r1Cont hLoadH, ← Nat.sub_zero qP1]
      unfold flatCliStage1AdvLoop; simp only [hp, hPre, hFit, hDec, hLoadH, ↓reduceIte]
      refine hR1Run (cli_r1PkgHandle S hIR1 hPos hLen)
        (fun g1q ch sn2' c f ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx ch, .pausedHandle g1q sn2' c f ptr1 len1 outR1 outLen1 k1
            g0q c_A fA qFA' ptr len outR outLen
            ((advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc)))) _ _
        (fun g1q ch sn2' c f ptr1 len1 outR1 outLen1 k1 qP qG wP rem₁' tR2' qP2' wP2'
            ht hqP hqG hwP hq2' hIPau hHPau hOK => by
          dsimp only [cli_r1PkgHandle, cli_r1PkgPausedHandle] at hqP hqG hwP ⊢
          exact ⟨_, rfl, ⟨_, rem₁', tR1 - c.time, qG1 - (qG + 1), wP1 - wP, tR2', wP2',
            ⟨by omega, hq2', hIPau, hAdvOK, tR1, qP1, qG1, wP1, qP, qG, wP, rem₁, ht, rfl,
              by omega, hq1, by omega, by omega, hOK⟩, hHPau⟩, fun _ => rfl⟩)
        (fun outR1 c_R1' tU qP' qG' wP' qF' rem₁' tR2' qP2' wP2' sn2' hP hDec' hI' => ?_)
        (fStep1 g0q) 0 0 0 qF tR2 qP2 wP2 rem₁ c₀_h sn2 hHH (hCH c₀_h hLoadH) (.zero rem₁) hI
      obtain ⟨_, hqP', _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hP
      obtain ⟨⟨hFb, hFo, hT'⟩, hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append hOutLen hPairEnc)
      dsimp only [advQueryCont]; simp only [hFb, hFo, and_self, hT', ↓reduceIte]
      exact hIH qFA' (tR1 - tU) (qP1 - qP') (qG1 - qG') (wP1 - wP') rem₁'
        qF' tR2' qP2' wP2' ⟨c_R1'.data, c_R1'.touched⟩ sn2' (by omega) (hIR1Next rem₁' hDec') hI'
  obtain ⟨c_R1_0, hLoad1, hHR1⟩ := S.hR1Init.1; obtain ⟨c_A0, hLA, hHA0⟩ := S.hAdvHalts
  have hRawEq : s1Raw = (evMS R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) [] >>= fun (_, sn2_0) =>
      s1R1Std(R₁.initP, R₁.tInit, fun g1q ch sn2' c f ptr len outR outLen k1 =>
          pure (decodeOrDefault dfltCtx ch, .pausedInit g1q sn2' c f ptr len outR outLen k1))
        (fun _ c' qF1' sn2' => s1Adv T_A c_A0 qFuelA ⟨c'.data, c'.touched⟩ qF1' sn2')
        R₁.tInit c_R1_0 qFuel₁ sn2_0) := by unfold flatCliStage1Raw; simp only [hLoad1, hLA]
  rw [hRawEq]
  refine hInitBind c_R1_0 c_A0 hLoad1 hLA _ _ fun tU2 qP2' wP2' sn2_0 hq2' hInv0 hH0 => ?_
  rw [← Nat.sub_zero Q_P1_tot]
  exact hR1Run (cli_r1PkgInit S) _ _ _
    (fun g1q ch sn2' c f ptr len outR outLen k1 qP qG wP rem₁' tR2' qP2'' wP2''
        ht hqP hqG hwP hq2'' hIPau hHPau hOK => by
      dsimp only [cli_r1PkgInit] at hqP hqG hwP ⊢
      exact ⟨.pausedInit g1q sn2' c f ptr len outR outLen k1, rfl,
        ⟨rem₁', T_R1_tot - c.time, Q_G1_tot - (qG + 1), W_P1_tot - wP, tR2', wP2'',
        ⟨ht, by omega, by omega, by omega, hq2'', rfl, hIPau, qP, qG, wP,
          by omega, by omega, by omega, hOK⟩, hHPau⟩, fun _ => rfl⟩)
    (fun _ c_R1' tU qP' qG' wP' qF1' rem₁' tR2' qP2'' wP2'' sn2' hPost0 hDec' hI' => by
      rw [← advContOfCfg_eq_evalOracleRAM p_A dOut hLA]
      exact hAdv T_A counts0 c_A0 ⟨hHA0, S.hAdvCanon c_A0 hLA, S.hAdvKind c_A0 hLA⟩
        qFuelA (T_R1_tot - tU) (Q_P1_tot - qP') (Q_G1_tot - qG') (W_P1_tot - wP') rem₁'
        qF1' tR2' qP2'' wP2'' ⟨c_R1'.data, c_R1'.touched⟩ sn2' (by omega)
        (hPost0.2.2.2.2.2 rem₁' hDec') hI')
    R₁.tInit 0 0 0 qFuel₁ (T_R2_tot - tU2) (Q_P2_tot - qP2') (W_P2_tot - wP2') counts1 c_R1_0 sn2_0
    hHR1 (S.hR1Init.2 c_R1_0 hLoad1) (.zero counts1) ⟨by omega, hInv0, hH0⟩

private theorem cli_stage2_raw (HPau : G₁.Domain → (Fin K₁ → ℕ) → Sn2 → Prop)
    (HPost : ℕ → (Fin K₁ → ℕ) → Sn2 → Prop) (allowAbort : Bool)
    (O : StageOps (fun qF rm t q w sn => InvPost qF rm t q w sn ∧ HPost qF rm sn)
      (fun (_ : Unit) p1 T1 => s2R1(p1, T1)) s2Fin s2Adv)
    (GoalTop : ℕ → ℕ → CompMS Bool → FlatCliMid G₀ G₁ r_A R₁.r R₂.r → Prop)
    (hR2Fin : ∀ qP1 tR2 qP2 wP2 qF2 sn2 b₂, InvFin tR2 qP2 wP2 sn2 →
      O.Goal qP1 qP2 (flatCliStage2R2Fin w R₂ flip b₂ sn2) (pure b₂) qF2 sn2)
    (hR2Post : ∀ (KP : CliR1Pkg R₁ K₁) onHalt tail f qP (_qG _wP : ℕ) rem₁
      c ptr len outR outLen g1q rem qF2 tR2 qP2 wP2 sn2,
      r1QAt(KP.p₁, KP.T₁, c, ptr, len, outR, outLen, .inr g1q, rem) →
      (BitCodec.encode g1q).length ≤ n_1 → 0 < rem₁ (kindOf1 g1q) →
      InvPost qF2 rem₁ tR2 qP2 wP2 sn2 → HPost qF2 rem₁ sn2 →
      (∀ a, ShG1 g1q a →
        let bits := encInr(g1q, a)
        let c' := relocQNextCfg w c ptr len outR outLen bits
        r1Fits(KP.T₁, c, ptr, len, outR, outLen, bits) ∧
        ∀ qF2' tR2' qP2' wP2' sn2',
          InvPost qF2' dec1(rem₁, g1q) tR2' qP2' wP2' sn2' → HPost qF2' dec1(rem₁, g1q) sn2' →
          O.Goal (KP.qP1_0 - qP) qP2' (s2R1(KP.p₁, KP.T₁) onHalt f c' qF2' sn2')
            (r1Cont(KP.T₁, KP.p₁) f c' >>= tail) qF2' sn2') →
      O.Goal (KP.qP1_0 - qP) qP2 (s2R1(KP.p₁, KP.T₁) onHalt (f + 1) c qF2 sn2)
        (r1Cont(KP.T₁, KP.p₁) (f + 1) c >>= tail) qF2 sn2)
    (hR2Res : ∀ (KP : CliR1Pkg R₁ K₁) g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1
      qP1 qP_u qG_u wP_u tR2 qP2 wP2 rem₁ onHalt tail (mid : FlatCliMid G₀ G₁ r_A R₁.r R₂.r),
      (∀ mI, mid.toRAMMid mI w T_A qFuelA p_A dOut R₁ ws₁ = .paused g1q sn2 fun ans₁ =>
        simulateQ mI (r1QCont(KP.T₁, KP.p₁) fuelR1 c_R1 ptr1 len1 outR1 outLen1 g1q ans₁ >>= tail)) →
      qP_u + qP1 = KP.qP1_0 → InvPaused g1q rem₁ tR2 qP2 wP2 sn2 → HPau g1q rem₁ sn2 →
      r1OK(KP) g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u KP.rem₁_0 rem₁ KP.post₁ →
      (∀ ans₁, ShG1 g1q ans₁ →
        let bits := encInr(g1q, ans₁)
        let c' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
        r1Fits(KP.T₁, c_R1, ptr1, len1, outR1, outLen1, bits) ∧
        ∀ tR2' qP2' wP2' sn2', InvPost qFuel₂ rem₁ tR2' qP2' wP2' sn2' → HPost qFuel₂ rem₁ sn2' →
          O.Goal (KP.qP1_0 - qP_u) qP2' (s2R1(KP.p₁, KP.T₁) onHalt fuelR1 c' qFuel₂ sn2')
            (r1Cont(KP.T₁, KP.p₁) fuelR1 c' >>= tail) qFuel₂ sn2') →
      GoalTop qP1 qP2 (flatCliStage2Res w R₂ ws₂ flip qFuel₂ KP.p₁ KP.T₁
        g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1 onHalt) mid)
    (hDone : ∀ qP1 b₂ sn2 tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone sn2 tR2 qP2 wP2 →
      GoalTop qP1 qP2 (flatCliStage2R2Fin w R₂ flip b₂ sn2) (.done b₂ sn2))
    (hAborted : ∀ qP1 qP2, allowAbort = true → GoalTop qP1 qP2 (pure false) .aborted)
    (o : CliCtx) {qP1 qP2 : ℕ} (hValid : midValid(HPau, allowAbort) o qP1 qP2) :
    GoalTop qP1 qP2 (s2Raw o) o.2 := by
  have hR1Run := fun (KP : CliR1Pkg R₁ K₁) onHalt tail hOH =>
    O.execR1 S KP () onHalt tail
      (fun f qP qG wP rm c p l o ol g1q rem qF t q wp sn hQA hLen _ _ _ _ hPos hI _ hSt =>
        hR2Post KP onHalt tail f qP qG wP rm c p l o ol g1q rem qF t q wp sn hQA hLen hPos
          hI.1 hI.2 fun a hSh =>
            let ⟨hF, hK⟩ := hSt a hSh
            ⟨hF, fun qF' t' q' wp' sn' hIP' hHP' => hK qF' t' q' wp' sn' ⟨hIP', hHP'⟩⟩) hOH
  have hFin : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 b₁,
      qP1 ≤ Q_P1_tot → InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 →
      (InvPost qF rem₁ tR2 qP2 wP2 sn2 ∧ HPost qF rem₁ sn2) →
      O.Goal qP1 qP2 (s2Fin b₁ sn1 qF sn2)
        (evMG R₁.finishP R₁.tFin sn1 (ws₁.cAOut.encode b₁) >>=
          fun p => pure (ws₁.cOut.decodeOut p.1)) qF sn2 :=
    fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2 b₁ _ hIR1 hI => by
      obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 b₁ hIR1
      rw [S.hWire1.hAOutEnc b₁, evalRAMPhase_eq_r1Cont hLoad, ← Nat.sub_zero qP1]
      unfold flatCliStage2FinRun; rw [hLoad]
      exact hR1Run (cli_r1PkgFin S hIR1)
        (fun outFin _ _ sn2' => flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outFin) sn2') _
        (fun out _ _ _ _ _ qF2' _ tR2' qP2' wP2' sn2' _ _ hI' => by
          rw [S.hWire1.hOutDec]
          exact hR2Fin _ tR2' qP2' wP2' qF2' sn2' _ (S.hR2PostToFin _ _ _ _ _ _ hI'.1))
        R₁.tFin 0 0 0 qF tR2 qP2 wP2 rem₁ c₀ sn2 hHFin (hCFin c₀ hLoad) (.zero rem₁) hI
  have hAdvLoop := O.execAdv S hFin
    (fun _ _ _ _ _ _ _ _ _ _ _ hp hPre hFit hDec => by
      unfold flatCliStage2AdvLoop; simp only [hp, hPre, hFit, hDec, ↓reduceIte])
    fun fA rem₀ c_A ptr len outR outLen g0q _ qFA' tR1 qP1 qG1 wP1 rem₁ qF tR2 qP2 wP2 sn1 sn2
        hp hPre hFit hDec hLen hPos _ hIR1 hI _ hStep => by
      obtain ⟨⟨c₀_h, hLoadH, hHH⟩, hCH⟩ :=
        S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ sn1 g0q hIR1 hPos hLen
      rw [evalRAMPhase_eq_r1Cont hLoadH, ← Nat.sub_zero qP1]
      unfold flatCliStage2AdvLoop; simp only [hp, hPre, hFit, hDec, hLoadH, ↓reduceIte]
      exact hR1Run (cli_r1PkgHandle S hIR1 hPos hLen) _ _
        (fun outR1 c_R1' tU qP' qG' wP' qF' rem₁' tR2' qP2' wP2' sn2' hP hDec' hI' => by
          obtain ⟨_, hqP', _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hP
          obtain ⟨⟨hFb, hFo, hT'⟩, hIH⟩ := hStep _ (shortAnsAt_of_pair_encode_append hOutLen hPairEnc)
          dsimp only [advQueryCont, cli2QNextCfg, relocQNextCfg] at hT' ⊢; simp only [hFb, hFo, and_self, hT', ↓reduceIte]
          exact hIH qFA' (tR1 - tU) (qP1 - qP') (qG1 - qG') (wP1 - wP') rem₁'
            qF' tR2' qP2' wP2' ⟨c_R1'.data, c_R1'.touched⟩ sn2' (by omega) (hIR1Next rem₁' hDec') hI')
        (fStep1 g0q) 0 0 0 qF tR2 qP2 wP2 rem₁ c₀_h sn2 hHH (hCH c₀_h hLoadH) (.zero rem₁) hI
  have hResUse := fun (KP : CliR1Pkg R₁ K₁) g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1
      qP1 qP_u qG_u wP_u tR2 qP2 wP2 rem₁ onHalt tail mid hMid hqEq hIPau hHPau hPR1 hOnHalt =>
    hR2Res KP g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP1 qP_u qG_u wP_u
      tR2 qP2 wP2 rem₁ onHalt tail mid hMid hqEq hIPau hHPau hPR1 fun ans₁ hSh =>
        let ⟨h1, h2, h3, _, hHR1, hCR1⟩ := hPR1.2.2 ans₁ hSh
        ⟨⟨h1, h2, h3⟩, fun tR2' qP2' wP2' sn2' hIP hHP =>
          hR1Run KP onHalt tail hOnHalt fuelR1 qP_u (qG_u + 1) wP_u qFuel₂
            tR2' qP2' wP2' rem₁ _ sn2' hHR1 hCR1 hPR1.2.1 ⟨hIP, hHP⟩⟩
  rcases o with ⟨ctx, mid⟩; unfold flatCliStage2RawAt
  cases mid with
  | aborted => exact hAborted qP1 qP2 hValid
  | done b₂ sn2 =>
      dsimp only; obtain ⟨tR2, wP2, hDV⟩ := hValid
      split_ifs with h'; swap; · exact absurd ⟨tR2, qP2, wP2, hDV⟩ h'
      exact hDone qP1 b₂ sn2 tR2 qP2 wP2 hDV
  | pausedInit g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      dsimp only; obtain ⟨rem₁, tR1, qG1, wP1, tR2, wP2, hPV, hHPau⟩ := hValid
      split_ifs with h'; swap; · exact absurd ⟨_, _, _, _, _, _, _, _, hPV⟩ h'
      rcases hPV with ⟨_, _, _, _, _, _, hIPau, qP_u, qG_u, wP_u, hqEq, _, _, hPR1⟩
      exact hResUse (cli_r1PkgInit S) g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1
        qP1 qP_u qG_u wP_u tR2 qP2 wP2 rem₁ _ _ _ (fun _ => rfl) hqEq hIPau hHPau hPR1
        fun _ c_R1' tU qP' qG' wP' qF2' rem₁' tR2' qP2' wP2' sn2'' hP hDec' hI' => by
          obtain ⟨c_A0, hLoadA0, hHA0⟩ := S.hAdvHalts
          rw [hLoadA0, ← advContOfCfg_eq_evalOracleRAM p_A dOut hLoadA0]
          exact hAdvLoop T_A counts0 c_A0 ⟨hHA0, S.hAdvCanon c_A0 hLoadA0, S.hAdvKind c_A0 hLoadA0⟩
            qFuelA (T_R1_tot - tU) (Q_P1_tot - qP') (Q_G1_tot - qG') (W_P1_tot - wP') rem₁'
            qF2' tR2' qP2' wP2' ⟨c_R1'.data, c_R1'.touched⟩ sn2'' (by omega)
            (hP.2.2.2.2.2 rem₁' hDec') hI'
  | pausedHandle g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1 _
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 _ =>
      dsimp only; obtain ⟨rem₀, rem₁, tR1, qG1, wP1, tR2, wP2, hPV, hHPau⟩ := hValid
      split_ifs with h'; swap; · exact absurd ⟨_, _, _, _, _, _, _, _, _, hPV⟩ h'
      rcases hPV with ⟨_, _, hIPau, hAdvOK, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u,
        rem₁_0, _, _, hqEq, hq1Le, _, _, hPR1⟩
      exact hResUse (cli_r1PkgPausedHandle g0q qFuelA_rem rem₀ tR1_0 qP1_0 qG1_0 wP1_0 rem₁_0 hPR1.1)
        g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP1 qP_u qG_u wP_u tR2 qP2 wP2 rem₁ _ _ _
        (fun _ => rfl) hqEq hIPau hHPau hPR1
        fun outR1 c_R1' tU qP' qG' wP' qF2' rem₁' tR2' qP2' wP2' sn2'' hP hDec' hI' => by
          obtain ⟨_, _, _, _, _, hOutLen, hPairEnc0, hIR1Next⟩ := hP
          obtain ⟨hFb0, hFo0, hT0', _, hHA', hCA', hKA'⟩ :=
            hAdvOK _ (shortAnsAt_of_pair_encode_append hOutLen hPairEnc0)
          dsimp only [advQueryCont, cli2QNextCfg, relocQNextCfg] at hT0' ⊢; simp only [hFb0, hFo0, and_self, hT0', ↓reduceIte]
          exact hAdvLoop fuelA rem₀ _ ⟨hHA', hCA', hKA'⟩ qFuelA_rem
            (tR1_0 - tU) (qP1_0 - qP') (qG1_0 - qG') (wP1_0 - wP') rem₁'
            qF2' tR2' qP2' wP2' ⟨c_R1'.data, c_R1'.touched⟩ sn2'' (by omega)
            (hIR1Next rem₁' hDec') hI'
  | pausedFin g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      dsimp only; obtain ⟨rem₁, tR1, qG1, wP1, tR2, wP2, hPV, hHPau⟩ := hValid
      split_ifs with h'; swap; · exact absurd ⟨_, _, _, _, _, _, _, _, hPV⟩ h'
      rcases hPV with ⟨_, _, hIPau, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u,
        rem₁_0, _, _, hqEq, _, _, _, hPR1⟩
      exact hResUse (cli_r1PkgPausedFin tR1_0 qP1_0 qG1_0 wP1_0 rem₁_0 hPR1.1)
        g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP1 qP_u qG_u wP_u tR2 qP2 wP2 rem₁ _ _ _
        (fun _ => rfl) hqEq hIPau hHPau hPR1
        fun outFin _ _ _ _ _ qF2' _ tR2' qP2' wP2' sn2'' _ _ hI' => by
          dsimp only; rw [S.hWire1.hOutDec]
          exact hR2Fin _ tR2' qP2' wP2' qF2' sn2'' _ (S.hR2PostToFin _ _ _ _ _ _ hI'.1)

private theorem cli_stage2_prop (P : ℕ → CompMS Bool → Prop)
    (hPure : ∀ B b, P B (pure b))
    (hBindR2 : ∀ {p₂ : RAMProgram R₂.r} {T₂ qP1_rem qP2 : ℕ} {sn2 : Sn2} {inp : List Bool}
      {post₂ : List Bool → Sn2 → ℕ → ℕ → ℕ → ℕ → Prop} {k : List Bool × Sn2 → CompMS Bool},
      r2Halts(p₂, T₂, post₂) sn2 inp → r2Canon(p₂, T₂) sn2 inp →
      (∀ o sn' tU qP' qG' wP', post₂ o sn' tU qP' qG' wP' →
        qP' ≤ qP2 ∧ P (qP1_rem + (qP2 - qP')) (k (o, sn'))) →
      P (qP1_rem + qP2) (evMS p₂ T₂ sn2 inp >>= k))
    (hStepMP : ∀ {qP qP1_0 qP2 : ℕ} {pq : (MPrimGA ℓ Pt).Domain}
      {k : (MPrimGA ℓ Pt).Range pq → CompMS Bool}, qP < qP1_0 →
      (∀ a, ShMP pq a → P (qP1_0 - (qP + 1) + qP2) (k a)) →
      P (qP1_0 - qP + qP2) (liftM (OracleSpec.query (spec := spMS) (.inl pq)) >>= k))
    (hStepNQ : ∀ {ιS : Type} (S₁ : OracleSpec ιS)
      [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
      {r₀ T₀ B : ℕ} {ans₁ : S₁.Domain → ℕ} {p₀ : RAMProgram r₀} {c₀ : RAMCfg r₀}
      {instr : RAMInstr r₀} {k : RAMStep r₀ → CompMS Bool},
      p₀[c₀.pc]? = some instr → (∀ p l o ol, instr ≠ .query p l o ol) →
      RAMStep.fault ∉ stepSup(S₁, ans₁, T₀, p₀, c₀) →
      (∀ c', RAMStep.next c' ∈ stepSup(S₁, ans₁, T₀, p₀, c₀) → P B (k (.next c'))) →
      (∀ out c', RAMStep.halt out c' ∈ stepSup(S₁, ans₁, T₀, p₀, c₀) → P B (k (.halt out c'))) →
      P B (ramStepWithin (spec := spMS) w RAMMacros.none T₀ p₀ c₀ >>= k))
    (o : CliCtx) {qP1 qP2 : ℕ} (hValid : midValid(fun _ _ _ => True, true) o qP1 qP2) :
    P (qP1 + qP2) (s2Raw o) := by
  have hR2FinP : ∀ qP1' tR2 qP2 wP2 sn2 b₂, InvFin tR2 qP2 wP2 sn2 →
      P (qP1' + qP2) (flatCliStage2R2Fin w R₂ flip b₂ sn2) :=
    fun qP1' tR2 qP2 wP2 sn2 b₂ hIF => let ⟨hH, hC⟩ := S.hR2Fin tR2 qP2 wP2 sn2 b₂ hIF
      hBindR2 (qP1_rem := qP1') hH hC fun _ _ _ _ _ _ hP => ⟨hP.2.1, hPure _ _⟩
  have hR2RespP : ∀ {p₂ : RAMProgram R₂.r} {T₂ qF' qP1_rem : ℕ} {rem' : Fin K₁ → ℕ} {sn2 : Sn2}
      {inp : List Bool} {g1q : G₁.Domain} {tR2 qP2 wP2 : ℕ} {k : List Bool × Sn2 → CompMS Bool},
      r2Halts(p₂, T₂, R2PostP g1q qF' rem' tR2 qP2 wP2) sn2 inp → r2Canon(p₂, T₂) sn2 inp →
      (∀ b rb sn2' tR2' qP2' wP2', ShG1 g1q (ws₂.game.decR g1q (b :: rb)) →
        InvPost qF' rem' tR2' qP2' wP2' sn2' → P (qP1_rem + qP2') (k (b :: rb, sn2'))) →
      P (qP1_rem + qP2) (evMS p₂ T₂ sn2 inp >>= fun p =>
        match p.1 with | [] => pure false | _ :: _ => k p) :=
    fun hH hC hK => hBindR2 hH hC fun respBits sn2' _ _ _ _ hP => ⟨hP.2.1, by
      cases respBits with
      | nil => exact hPure _ _
      | cons b rb =>
          rcases hP.2.2.2 with hNil | ⟨hRLen, hPairEnc, hIPNext⟩
          · cases hNil
          · exact hK b rb sn2' _ _ _ (shortAnsAt_of_pair_encode_append hRLen hPairEnc) hIPNext⟩
  exact cli_stage2_raw S (fun _ _ _ => True) (fun _ _ _ => True) true
    ⟨fun qP1 qP2 mx _ _ _ => P (qP1 + qP2) mx,
     fun KP _ _ _ _ qP _ _ _ c ptr len outR outLen pq _ _ _ qP2 _ _
         ⟨hp, hPre, hFit, hDec⟩ hQPLt _ hStep => by
       unfold flatCliStage2R1Run; simp only [hp, hPre, hFit, hDec, ↓reduceIte]
       exact hStepMP hQPLt fun a hSh => let ⟨⟨hF1, hF2, hT'⟩, hIH⟩ := hStep a hSh
         by dsimp only [cli2QNextCfg, relocQNextCfg] at hT' ⊢
            simpa only [relocQNextCfg, hF1, hF2, and_self, hT', ↓reduceIte] using hIH,
     fun KP _ _ _ _ _ _ _ _ c instr _ _ _ _ _ hp hNQ hNF hNext hHalt => by
       rw [flatCliStage2R1Run_nonquery hp hNQ]; exact hStepNQ spMG hp hNQ hNF hNext hHalt,
     fun _ _ c_A instr _ _ _ _ _ _ _ _ _ _ _ _ hp hNQ hNF hNext hHalt => by
       rw [flatCliStage2AdvLoop_nonquery hp hNQ]
       exact hStepNQ G₀ hp hNQ hNF hNext fun out c' h => (hHalt out c' h).2⟩
    (fun qP1 qP2 mx _ => P (qP1 + qP2) mx)
    (fun qP1 tR2 qP2 wP2 _ sn2 b₂ hIF => hR2FinP qP1 tR2 qP2 wP2 sn2 b₂ hIF)
    (fun KP _ _ _ qP _ _ rem₁ c ptr len outR outLen g1q _ qF2 tR2 qP2 wP2 sn2
        ⟨hp, hPre, hFit, hDec⟩ hLen hPos hIP _ hStep => by
      unfold flatCliStage2R1Run; simp only [hp, hPre, hFit, hDec, ↓reduceIte]
      cases qF2 with
      | zero => exact hR2FinP _ _ _ _ sn2 false (S.hR2PostToFin _ _ _ _ _ _ hIP)
      | succ qF2' =>
          dsimp only; obtain ⟨hH, hC⟩ := S.hR2Post qF2' rem₁ tR2 qP2 wP2 sn2 g1q hIP hPos hLen
          refine hR2RespP hH hC fun _ _ sn2' _ _ _ hSh hIP' => ?_
          obtain ⟨⟨hF1, hF2, hT'⟩, hIH⟩ := hStep _ hSh
          dsimp only [cli2QNextCfg, relocQNextCfg] at hT' ⊢; simp only [hF1, hF2, and_self, hT', ↓reduceIte]
          exact hIH qF2' _ _ _ sn2' hIP' trivial)
    (fun KP g1q sn2 _ _ _ _ _ _ qP1 qP_u _ _ tR2 qP2 wP2 rem₁ _ _ _ _ hqEq hIPau _ _ hStep => by
      dsimp only [flatCliStage2Res]; obtain ⟨hH, hC⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 sn2 hIPau
      rw [show qP1 + qP2 = (KP.qP1_0 - qP_u) + qP2 by omega]
      refine hR2RespP hH hC fun _ _ sn2' _ _ _ hSh hIP' => ?_
      obtain ⟨⟨hF1, hF2, hT'⟩, hIH⟩ := hStep _ hSh
      simp only [hF1, hF2, and_self, hT', ↓reduceIte]; exact hIH _ _ _ sn2' hIP' trivial)
    (fun qP1 b₂ sn2 tR2 qP2 wP2 hDV => hR2FinP qP1 tR2 qP2 wP2 sn2 b₂ (S.hR2DoneToFin _ _ _ _ hDV.2))
    (fun _ _ _ => hPure _ _) o hValid

theorem flatCliStage2CompAt_short (o : CliCtx) :
    AllGameQueriesShortWhere (HybS0 w ℓ Pt) (SessGA ℓ) (hybS0CapBudget (Pt := Pt) w ℓ) ansSess
      n_sess qPredSess (s2Comp o) := by
  refine allGameQueriesShortWhere_capInrChal (allGameQueriesShortWhere_liftMPrimToHybS0 ?_)
  by_cases hV : ∃ qP1 qP2, midValid(fun _ _ _ => True, true) o qP1 qP2
  · obtain ⟨qP1, qP2, hValid⟩ := hV
    exact cli_stage2_prop S
      (fun _ mx => AllGameQueriesShortWhere (α := Bool) (MPrimGA ℓ Pt) (SessGA ℓ)
        (mprimAnsBudget ℓ) ansSess n_sess qPredSess mx)
      (fun _ _ => trivial)
      (fun hH hC hK => allGameQueriesShortWhere_bind
        (allGameQueriesShortWhere_evalRAMPhase_true_c2 S.hLawMPrim S.hLawSess hC) fun p hRes =>
          let ⟨tU, qP', qG', wP', hP⟩ := support_evalRAMPhase_of_haltsFlat hH p hRes
          (hK p.1 p.2 tU qP' qG' wP' hP).2)
      (fun {qP _ _ pq _} _ hK => allGameQueriesShortWhere_bind (fun _ _ => trivial) fun ans hAns => by
        change ans ∈ support (resMS (OracleSpec.query (spec := unifSpec + spMS) (.inr (.inl pq)))) at hAns
        simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image] at hAns
        rcases hAns with ⟨⟨_, ha'⟩, _, rfl⟩; exact hK _ ((shortAnsAt_sum_inl_iff _ _ _ _).1 ha'))
      (fun {_} S₁ _ _ {_ _ _ _ p₀ c₀ _ _} hp hNQ hNF hNx hHl => by
        have hNoQ : ∀ p l o ol, p₀[c₀.pc]? ≠ some (.query p l o ol) :=
          fun _ _ _ _ h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
        refine allGameQueriesShortWhere_bind (allGameQueriesShortWhere_ramStepWithin_nonquery hNoQ)
          fun st hSt => ?_
        obtain ⟨_, hSt1⟩ := ramStepWithin_nonquery_support (S₁ := S₁) hNoQ st hSt
        cases st with
        | fault => exact False.elim (hNF hSt1)
        | next c' => exact hNx c' hSt1
        | halt out c' => exact hHl out c' hSt1) o hValid
  · rcases o with ⟨_, mid⟩; unfold flatCliStage2RawAt; dsimp only
    cases mid with
    | aborted => exact False.elim (hV ⟨0, 0, rfl⟩)
    | done _ _ =>
        dsimp only; split_ifs with h
        · obtain ⟨t, q, wp, h⟩ := h; exact False.elim (hV ⟨0, q, t, wp, h⟩)
        · trivial
    | pausedInit _ _ _ _ _ _ _ _ _ | pausedFin _ _ _ _ _ _ _ _ _ _ =>
        dsimp only; split_ifs with h
        · obtain ⟨r1, t1, qp1, qg1, wp1, t2, qp2, wp2, h⟩ := h
          exact False.elim (hV ⟨qp1, qp2, r1, t1, qg1, wp1, t2, wp2, h, trivial⟩)
        · trivial
    | pausedHandle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        dsimp only; split_ifs with h
        · obtain ⟨r0, r1, t1, qp1, qg1, wp1, t2, qp2, wp2, h⟩ := h
          exact False.elim (hV ⟨qp1, qp2, r0, r1, t1, qg1, wp1, t2, wp2, h, trivial⟩)
        · trivial

omit S in
private theorem cli_qb_mprim_step {γ : Type} {isM : Bool} {qP qP1_0 qP2 : ℕ}
    {pq : (MPrimGA ℓ Pt).Domain} {k : (MPrimGA ℓ Pt).Range pq → CompMS γ} (hQPLt : qP < qP1_0)
    (hK : ∀ a, ShMP pq a →
      IsQueryBoundP (resMS (k a)) (flatQBPred isM) (if isM then qP1_0 - (qP + 1) + qP2 else 0)) :
    IsQueryBoundP (resMS (liftM (OracleSpec.query (spec := spMS) (.inl pq)) >>= k))
      (flatQBPred isM) (if isM then qP1_0 - qP + qP2 else 0) := by
  change IsQueryBoundP
    (resMS ((OracleSpec.query (spec := unifSpec + spMS) (.inr (.inl pq)) : CompMS _) >>= k)) _ _
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
    bind_assoc, Function.comp_apply, pure_bind]
  cases isM with
  | false =>
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun a => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hK a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).1 a.2)⟩
  | true =>
      refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (by simp; omega), fun a => ?_⟩
      simp only [↓reduceIte, show qP1_0 - qP + qP2 - 1 = qP1_0 - (qP + 1) + qP2 by omega]
      exact hK a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).1 a.2)

omit S in
private theorem cli_qb_nonq {ιS : Type} (S₁ : OracleSpec ιS)
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r₀ T₀ B : ℕ} {γ : Type} {ans₁ : S₁.Domain → ℕ} {p₀ : RAMProgram r₀} {c₀ : RAMCfg r₀}
    {instr : RAMInstr r₀} {isM : Bool} {k : RAMStep r₀ → CompMS γ}
    (hp : p₀[c₀.pc]? = some instr) (hNQ : ∀ p l o ol, instr ≠ .query p l o ol)
    (hNF : RAMStep.fault ∉ stepSup(S₁, ans₁, T₀, p₀, c₀))
    (hNx : ∀ c', RAMStep.next c' ∈ stepSup(S₁, ans₁, T₀, p₀, c₀) →
      IsQueryBoundP (resMS (k (.next c'))) (flatQBPred isM) B)
    (hHl : ∀ out c', RAMStep.halt out c' ∈ stepSup(S₁, ans₁, T₀, p₀, c₀) →
      IsQueryBoundP (resMS (k (.halt out c'))) (flatQBPred isM) B) :
    IsQueryBoundP (resMS (ramStepWithin (spec := spMS) w RAMMacros.none T₀ p₀ c₀ >>= k))
      (flatQBPred isM) B :=
  isQueryBoundP_ramStepWithin_nonquery_transfer S₁ (ans₁ := ans₁)
    (by intro u h; cases isM <;> simp [flatQBPred] at h) (by intro _ _ _ _; rw [hp]; simp [hNQ])
    fun
      | .fault, hSt => absurd hSt hNF
      | .next c', hSt => hNx c' hSt
      | .halt out c', hSt => hHl out c' hSt

private theorem flatCliStage1Raw_qb (isM : Bool) {γ : Type} (K : CliCtx → CompMS γ)
    (hAbort : ∀ B, IsQueryBoundP (resMS (K (zeroPrefixCtx, .aborted))) (flatQBPred isM) B)
    (hK : ∀ o qP1 qP2, midValid(fun _ _ _ => True, true) o qP1 qP2 →
      IsQueryBoundP (resMS (K o)) (flatQBPred isM) (if isM then qP1 + qP2 else 0)) :
    IsQueryBoundP (resMS (s1Raw >>= K)) (flatQBPred isM)
      (if isM then Q_P1_tot + Q_P2_tot else 0) := by
  have hBindR2 : ∀ {p₂ : RAMProgram R₂.r} {T₂ qP1_rem qP2 : ℕ} {sn₂ : Sn2} {inp : List Bool}
      {post₂ : List Bool → Sn2 → ℕ → ℕ → ℕ → ℕ → Prop} (k : List Bool × Sn2 → CompMS γ),
      r2Halts(p₂, T₂, post₂) sn₂ inp →
      RAMPhaseCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess false) p₂ T₂ (bMS ansSess) sn₂ inp →
      (∀ o sn' tU qP' qG' wP', post₂ o sn' tU qP' qG' wP' →
        (isM = true → qP' ≤ qP2) ∧
        IsQueryBoundP (resMS (k (o, sn'))) (flatQBPred isM)
          (if isM then qP1_rem + (qP2 - qP') else 0)) →
      IsQueryBoundP (resMS (evMS p₂ T₂ sn₂ inp >>= k)) (flatQBPred isM)
        (if isM then qP1_rem + qP2 else 0) := fun k hH hC hk =>
    isQueryBoundP_r2_bind_flat (Pt := Pt) (ℓ := ℓ) (w := w) (n_sess := n_sess)
      (ansSess := ansSess) (qPredSess := qPredSess) isM S.hLawMPrim S.hLawSess
      S.hShortNEMPrim S.hShortNESess hH hC k hk
  have hCD : ∀ qF1 rem₁ tR2 qP2 wP2 sn2 b₂ qP1, qP2 ≤ Q_P2_tot → InvPre qF1 rem₁ tR2 qP2 wP2 sn2 →
      IsQueryBoundP (resMS ((evMS R₂.chDoneP R₂.tCD sn2 [b₂] >>=
        fun (chBits, sn2') => pure (decodeOrDefault dfltCtx chBits, FlatCliMid.done b₂ sn2')) >>= K))
        (flatQBPred isM) (if isM then qP1 + qP2 else 0) := fun qF1 rem₁ tR2 qP2 wP2 sn2 b₂ qP1 _ hIP => by
    obtain ⟨hH, hC⟩ := S.hR2CD qF1 rem₁ tR2 qP2 wP2 sn2 b₂ hIP; rw [bind_assoc]
    refine hBindR2 _ hH hC fun _ sn2' tU2 qP2' _ wP2' hP => ⟨fun _ => hP.2.2.1, ?_⟩
    simp only [pure_bind]
    exact hK _ qP1 (qP2 - qP2') ⟨tR2 - tU2, wP2 - wP2', by omega, hP.2.2.2.2.2⟩
  refine cli_stage1_raw S (fun _ _ _ => True) (fun _ _ _ => True) true
    ⟨fun qP1 qP2 mx _ _ _ =>
        IsQueryBoundP (resMS (mx >>= K)) (flatQBPred isM) (if isM then qP1 + qP2 else 0),
     fun KP _ _ _ _ qP _ _ _ c ptr len outR outLen pq _ _ _ qP2 _ _
         ⟨hp, hPre, hFit, hDec⟩ hQPLt _ hStep => by
       unfold flatCliStage1R1Run; simp only [hp, hPre, hFit, hDec, ↓reduceIte, bind_assoc]
       exact cli_qb_mprim_step hQPLt fun a hSh => let ⟨⟨hF1, hF2, hT'⟩, hIH⟩ := hStep a hSh
         by simpa only [hF1, hF2, and_self, hT', ↓reduceIte] using hIH,
     fun KP _ _ _ _ _ _ _ _ c instr _ _ _ _ _ hp hNQ hNF hNext hHalt => by
       rw [flatCliStage1R1Run_nonquery hp hNQ, bind_assoc]
       exact cli_qb_nonq spMG hp hNQ hNF hNext hHalt,
     fun _ _ c_A instr _ _ _ _ _ _ _ _ _ _ _ _ hp hNQ hNF hNext hHalt => by
       rw [flatCliStage1AdvLoop_nonquery hp hNQ, bind_assoc]
       exact cli_qb_nonq G₀ hp hNQ hNF hNext fun out c' h => (hHalt out c' h).2⟩
    (fun mx => IsQueryBoundP (resMS (mx >>= K)) (flatQBPred isM)
      (if isM then Q_P1_tot + Q_P2_tot else 0)) hCD
    (fun KP _ _ _ _ qP _ _ rem₁ c ptr len outR outLen g1q _ qF1 tR2 qP2 wP2 sn2
        ⟨hp, hPre, hFit, hDec⟩ hLen hPos hq2 hIP _ hPause hStep => by
      unfold flatCliStage1R1Run; simp only [hp, hPre, hFit, hDec, ↓reduceIte]
      cases qF1 with
      | zero => exact hCD 0 rem₁ tR2 qP2 wP2 sn2 false (KP.qP1_0 - qP) hq2 hIP
      | succ qF1' =>
          obtain ⟨hH, hC⟩ := S.hR2Pre qF1' rem₁ tR2 qP2 wP2 sn2 g1q hIP hPos hLen; rw [bind_assoc]
          refine hBindR2 _ hH hC fun outBits sn2' tU2 qP2' _ wP2' hP => ⟨fun _ => hP.2.2.1, ?_⟩
          cases outBits with
          | nil => simp only [pure_bind]; exact hAbort _
          | cons b0 tl =>
              cases b0 with
              | true =>
                  obtain ⟨mid, hEq, hMV, _⟩ := hPause tl sn2' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2')
                    ((advQuerySitesAux 0 KP.p₁).findIdx (fun s => s.1 == c.pc))
                    (by omega) hP.2.2.2.2.2.2 trivial
                  dsimp only; rw [hEq, pure_bind]; exact hK _ _ _ hMV
              | false =>
                  obtain ⟨hRLen, hPairEnc, hIPNext⟩ := hP.2.2.2.2
                  obtain ⟨⟨hF1, hF2, hT'⟩, hIH⟩ :=
                    hStep _ (shortAnsAt_of_pair_encode_append hRLen hPairEnc)
                  simp only [hF1, hF2, and_self, hT', ↓reduceIte]
                  exact hIH qF1' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') sn2' (by omega) hIPNext trivial)
    fun _ _ _ _ _ _ hCont => by
      rw [bind_assoc]
      exact hBindR2 _ S.hR2Init.1 S.hR2Init.2 fun _ sn2_0 tU2 qP2' _ wP2' hP =>
        ⟨fun _ => hP.2.2.1, hCont tU2 qP2' wP2' sn2_0 (by omega) hP.2.2.2.2 trivial⟩

/-- Stage-1 raw computation `flatCliStage1Raw` makes `0` `SessGA` queries under `restrictAnsAt`. -/
theorem flatCliStage1Raw_zero_inr : IsQueryBoundP (resMS s1Raw) flatSessPred 0 := by
  simpa only [bind_pure, flatQBPred, Bool.false_eq_true, ↓reduceIte] using
    flatCliStage1Raw_qb S false pure (fun _ => by simp [simulateQ_pure])
      (fun _ _ _ _ => by simp [simulateQ_pure])

/-- Combined Stage-1 + Stage-2 `MPrimGA` query bound (`Q_P1_tot + Q_P2_tot`). -/
theorem flatCliStage12_mprimQB :
    IsQueryBoundP (resMS (s1Raw >>= s2Raw)) flatMPrimPred (Q_P1_tot + Q_P2_tot) :=
  flatCliStage1Raw_qb S true _ (fun _ => by simp [flatCliStage2RawAt, simulateQ_pure]) fun o _ _ hV =>
    cli_stage2_prop S (fun B mx => IsQueryBoundP (resMS mx) flatMPrimPred B)
      (fun _ _ => by simp [simulateQ_pure])
      (fun {p₂ T₂ qP1_rem qP2 sn2 inp post₂ k} hH hC hK => by
        rw [simulateQ_bind]
        refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat S.hLawMPrim S.hLawSess
          S.hShortNEMPrim S.hShortNESess hH hC _ fun o sn' tU qP' qG' wP' hP =>
            let ⟨hle, hk⟩ := hK o sn' tU qP' qG' wP' hP
            ⟨by omega, by rwa [show qP1_rem + qP2 - qP' = qP1_rem + (qP2 - qP') by omega]⟩)
      (fun hQPLt hK => cli_qb_mprim_step (isM := true) hQPLt hK)
      (fun {_} S₁ _ _ {_ _ _ _ _ _ _ _} hp hNQ hNF hNx hHl =>
        cli_qb_nonq (isM := true) S₁ hp hNQ hNF hNx hHl) o hV

/-! ### Honest-Semantics Bridges (Unified Stage-1 Eq+Support & Stage-2) -/

section Honest

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {HPre : ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
  {HPaused : G₁.Domain → (Fin K₁ → ℕ) → RAMSnapshot R₂.r → Prop}
  (MP : ModelPrimBundle ℓ Pt)
  (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)

include MP hPtLe hP hSpqr HPre HPaused

local notation "simSess" => simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
local notation "simG1" => simulateQ (simMPrimAdv ℓ Pt MP G₁)
local notation "resSess" => simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
local notation "eqAns" => eqOnAnsAt (spec := SessGA ℓ) ansSess
local notation:max "supS(" m ")" => support (resSess (simSess m))
local notation "toMid" =>
  Prod.map id (FlatCliMid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁)
local notation "validH" => fun o => ∃ qP1 qP2, midValid(HPaused, false) o qP1 qP2
local notation "runS1" => runRAMStage1Loop (W_chal₁ := spMS) w RAMMacros.none
  R₂.handlePreP fPre2 R₂.chDoneP R₂.tCD ws₂.game ws₂.cCh ws₂.cAOut

/-- Unified Stage-1 honest correspondence AND support invariant (`probComp_eq` ∧ `support_inv`). -/
theorem flatCli_honest_stage1_both
    (hInitH : ∀ p ∈ supS(evMS R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) []), HPre qFuel₁ counts1 p.2)
    (hPreNoAb : ∀ fuel rem tRem qPRem wPRem snap gq, InvPre (fuel + 1) rem tRem qPRem wPRem snap →
      HPre (fuel + 1) rem snap → 0 < rem (kindOf1 gq) → (BitCodec.encode gq).length ≤ n_1 →
      ∀ p ∈ supS(evMS R₂.handlePreP (fPre2 gq) snap (BitCodec.encode gq)),
        match p.1 with
        | [] => False
        | true :: _ => HPaused gq dec1(rem, gq) p.2
        | false :: _ => HPre fuel dec1(rem, gq) p.2) :
    (toMid <$> stageOneAsProbComp (simSess s1Raw) =
      stageOneAsProbComp (simSess (R₂.eval1Kernel w RAMMacros.none ws₂
        (fun _ => simG1 (R₁.evalKernel w RAMMacros.none ws₁
          (fun _ => evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) () qFuelA))
        () qFuel₁))) ∧
    (∀ o ∈ supS(s1Raw), validH o) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  let rhs1 := simSess (R₂.eval1Kernel w RAMMacros.none ws₂
    (fun _ => simG1 (R₁.evalKernel w RAMMacros.none ws₁
      (fun _ => evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) () qFuelA)) () qFuel₁)
  have hBothBind : ∀ {α : Type} {m : CompMS α} {k₁ : α → CompMS CliCtx}
      {k₂ : α → CompMS (PrefixCtx × MainSecurity.RAMTransducerMid G₁ Bool R₂.r)},
      (∀ x ∈ supS(m), eqAns (toMid <$> simSess (k₁ x)) (simSess (k₂ x)) ∧
        ∀ o ∈ supS(k₁ x), validH o) →
      eqAns (toMid <$> simSess (m >>= k₁)) (simSess (m >>= k₂)) ∧
      ∀ o ∈ supS(m >>= k₁), validH o := fun hK =>
    ⟨by unfold eqOnAnsAt; simp only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc]
        exact oracleComp_bind_congr_support _ _ _ fun x hx => by
          simpa only [eqOnAnsAt, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using (hK x hx).1,
     fun o ho => by
       simp only [simulateQ_bind] at ho
       rcases (mem_support_bind_iff _ _ _).1 ho with ⟨x, hx, ho'⟩; exact (hK x hx).2 o ho'⟩
  have hCD : ∀ qF1 rem₁ tR2 qP2 wP2 sn2 b₂, qP2 ≤ Q_P2_tot → InvPre qF1 rem₁ tR2 qP2 wP2 sn2 →
      eqAns (toMid <$> simSess (flatCliStage1ChDone w R₂ dfltCtx b₂ sn2))
        (simSess (runS1 (simG1 (pure b₂)) qF1 sn2)) ∧
      ∀ o ∈ supS(flatCliStage1ChDone w R₂ dfltCtx b₂ sn2), validH o :=
    fun qF1 rem₁ tR2 qP2 wP2 sn2 b₂ hq2 hIP =>
      ⟨by unfold eqOnAnsAt
          simp only [simulateQ_pure, runRAMStage1Loop, OracleComp.construct_pure,
            S.hWire2.hAOutEnc, S.hWire2.hChDec, map_eq_bind_pure_comp,
            simulateQ_bind, bind_assoc, pure_bind]; rfl,
       fun o ho => by
        simp only [simulateQ_bind] at ho
        rcases (mem_support_bind_iff _ _ _).1 ho with ⟨⟨chBits, sn2'⟩, hres, ho'⟩
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'; subst ho'
        obtain ⟨tU, qP', _, wP', _, _, hqP', _, _, hDone⟩ := support_evalRAMPhase_of_haltsFlat
          (S.hR2CD qF1 rem₁ tR2 qP2 wP2 sn2 b₂ hIP).1 (chBits, sn2')
          (mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres)
        exact ⟨0, qP2 - qP', tR2 - tU, wP2 - wP', by omega, hDone⟩⟩
  have hNonQSup : ∀ {ιS : Type} {S₁ : OracleSpec ιS}
      [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
      {r₀ T₀ : ℕ} {ans₁ : S₁.Domain → ℕ} {p₀ : RAMProgram r₀} {c₀ : RAMCfg r₀}
      {instr : RAMInstr r₀} {k : RAMStep r₀ → CompMS CliCtx},
      p₀[c₀.pc]? = some instr → (∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) →
      RAMStep.fault ∉ stepSup(S₁, ans₁, T₀, p₀, c₀) →
      (∀ c', RAMStep.next c' ∈ stepSup(S₁, ans₁, T₀, p₀, c₀) → ∀ o ∈ supS(k (.next c')), validH o) →
      (∀ out c', RAMStep.halt out c' ∈ stepSup(S₁, ans₁, T₀, p₀, c₀) →
        ∀ o ∈ supS(k (.halt out c')), validH o) →
      ∀ o ∈ supS(ramStepWithin (spec := spMS) w RAMMacros.none T₀ p₀ c₀ >>= k), validH o :=
    fun {ιS S₁} _ _ {r₀ T₀ ans₁ p₀ c₀ instr k} hp hNQ hNF hNx hHl o ho => by
      have hNoQ : ∀ p l o ol, p₀[c₀.pc]? ≠ some (.query p l o ol) :=
        fun _ _ _ _ h => by rw [hp] at h; cases h; exact hNQ _ _ _ _ rfl
      rw [simulateQ_bind, simulateQ_bind] at ho; obtain ⟨st, hst, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho
      have hIn : st ∈ supportAnsAt (spec := S₁) ans₁
          (ramStepWithin (spec := S₁) w RAMMacros.none T₀ p₀ c₀) := by
        rw [← supportAnsAt_ramStepWithin_nonquery_eq spMS S₁ _ _ hNoQ]
        exact mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hst
      cases st with
      | fault => exact absurd hIn hNF
      | next c' => exact hNx c' hIn o ho'
      | halt out c' => exact hHl out c' hIn o ho'
  have hRunS1_inl : ∀ (pq : (MPrimGA ℓ Pt).Domain) (k : (MPrimGA ℓ Pt).Range pq → CompMG Bool)
      (qF1 : ℕ) (sn2 : Sn2),
      simSess (runS1 (simG1 ((OracleSpec.query (spec := unifSpec + spMG) (.inr (.inl pq)) : CompMG _) >>= k)) qF1 sn2) =
      simSess ((OracleSpec.query (spec := unifSpec + spMS) (.inr (.inl pq)) : CompMS _) >>=
        fun a => runS1 (simG1 (k a)) qF1 sn2) := fun pq k qF1 sn2 => by
    simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv_inl_eq_liftComp,
      runRAMStage1Loop_liftComp_bind, simulateQ_simMPrimAdv_liftComp_unif]; rfl
  have hBothRaw : eqAns (toMid <$> simSess s1Raw) rhs1 ∧ ∀ o ∈ supS(s1Raw), validH o :=
    cli_stage1_raw S HPre HPaused false
      ⟨fun _ _ run oa qF1 sn2 =>
         eqAns (toMid <$> simSess run) (simSess (runS1 (simG1 oa) qF1 sn2)) ∧
         ∀ o ∈ supS(run), validH o,
       fun KP onPause onHalt tail f _ _ _ _ c ptr len outR outLen pq _ qF1 _ _ _ sn2
           ⟨hp, hPre, hFit, hDec⟩ _ _ hStep => by
         unfold flatCliStage1R1Run; simp only [hp, hPre, hFit, hDec, ↓reduceIte]
         rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, hRunS1_inl]
         refine hBothBind fun a ha => ?_
         simp only [simulateQ_spec_query, simMPrimAdv_inl_eq_liftComp,
           simulateQ_restrictAnsAt_liftComp_unif, support_liftComp] at ha
         obtain ⟨⟨hF1, hF2, hT1⟩, hIH⟩ := hStep a (hMp pq a ha)
         simpa only [hF1, hF2, and_self, hT1, ↓reduceIte] using hIH,
       fun KP _ _ tail _ _ _ _ _ c instr qF1 _ _ _ sn2 hp hNQ hNF hNext hHalt => by
         rw [flatCliStage1R1Run_nonquery hp hNQ]
         refine ⟨?_, hNonQSup hp hNQ hNF (fun c' h => (hNext c' h).2)
           (fun out c' h => (hHalt out c' h).2)⟩
         rw [r1PhaseContOfCfg_at_nonquery]
         exact ramStepWithin_nonquery_bind_congr spMG spMS (ans₁ := bMG ansG1)
           (fun X => resSess (toMid <$> simSess X))
           (fun Y => resSess (simSess (runS1 (simG1 (Y >>= tail)) qF1 sn2))) _ _ hp hNQ hNF
           (fun n k₂ k₁ hk => by
             rw [bind_assoc, simMPrimAdv_inl_bind, simMPrimAdv_inl_bind, runRAMStage1Loop_rand]
             simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_spec_query, bind_assoc]
             exact bind_congr fun v => by
               simpa only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc] using hk v)
           (fun c' hIn => (hNext c' hIn).1)
           fun out c' hIn => by simp only [pure_bind]; exact (hHalt out c' hIn).1,
       fun _ _ c_A instr qFA _ _ _ _ _ qF1 _ _ _ sn1 sn2 hp hNQ hNF hNext hHalt => by
         rw [flatCliStage1AdvLoop_nonquery hp hNQ]
         refine ⟨?_, hNonQSup hp hNQ hNF (fun c' h => (hNext c' h).2)
           (fun out c' h => (hHalt out c' h).2.2)⟩
         rw [advContOfCfg_at_nonquery]
         exact ramStepWithin_nonquery_bind_congr G₀ spMS (ans₁ := ans_A)
           (fun X => resSess (toMid <$> simSess X))
           (fun Y => resSess (simSess (runS1 (simG1 (r1Tail Y qFA sn1)) qF1 sn2))) _ _ hp hNQ hNF
           (fun n k₂ k₁ hk => by
             unfold r1TailFromLoop
             rw [runRAMHandleLoop_rand, bind_assoc, simMPrimAdv_inl_bind,
               simMPrimAdv_inl_bind, runRAMStage1Loop_rand]
             simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_spec_query, bind_assoc]
             exact bind_congr fun v => by
               simpa only [r1TailFromLoop, map_eq_bind_pure_comp,
                 simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
           (fun c_A' hInG => (hNext c_A' hInG).1)
           fun outBits c_A' hInG => by
             obtain ⟨⟨y, _, hDecY⟩, hFinEq, _⟩ := hHalt outBits c_A' hInG
             have hDecEq : decodeOrDefault false outBits = y := by unfold decodeOrDefault; rw [hDecY]
             dsimp only; rw [hDecY, hDecEq]; unfold r1TailFromLoop
             simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
             unfold eqOnAnsAt at hFinEq; simpa only [hDecEq] using hFinEq⟩
      (fun run => eqAns (toMid <$> simSess run) rhs1 ∧ ∀ o ∈ supS(run), validH o)
      (fun qF1 rem₁ tR2 qP2 wP2 sn2 b₂ _ hq2 hIP => hCD qF1 rem₁ tR2 qP2 wP2 sn2 b₂ hq2 hIP)
      (fun KP onPause onHalt tail f _ _ _ rem₁ c ptr len outR outLen g1q _ qF1 tR2 qP2 wP2 sn2
          ⟨hp, hPre, hFit, hDec⟩ hLen hPos hq2 hIP hHP hPause hStep => by
        dsimp only; rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc, simMPrimAdv_inr_bind]
        change eqAns _ (simSess (runS1 (liftM (OracleSpec.query (spec := unifSpec + G₁) (.inr g1q)) >>= _) _ _)) ∧ _
        cases qF1 with
        | zero =>
            unfold flatCliStage1R1Run; rw [runRAMStage1Loop_query_zero]
            simp only [hp, hPre, hFit, hDec, ↓reduceIte, S.hWire2.hAOutDef]
            exact hCD 0 rem₁ tR2 qP2 wP2 sn2 false hq2 hIP
        | succ qF1' =>
            unfold flatCliStage1R1Run; rw [runRAMStage1Loop_query_succ, S.hWire2.hGameEnc]
            simp only [hp, hPre, hFit, hDec, ↓reduceIte]
            refine hBothBind fun ⟨outBits, sn2'⟩ hres => ?_
            obtain ⟨tU, qP', _, wP', _, _, hqP', _, hMatch⟩ := support_evalRAMPhase_of_haltsFlat
              (S.hR2Pre qF1' rem₁ tR2 qP2 wP2 sn2 g1q hIP hPos hLen).1 (outBits, sn2')
              (mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres)
            have hNA := hPreNoAb qF1' rem₁ tR2 qP2 wP2 sn2 g1q hIP hHP hPos hLen _ hres
            cases outBits with
            | nil => exact False.elim hNA
            | cons b rest =>
                cases b with
                | true =>
                    obtain ⟨mid, hEq, hMV, hTo⟩ := hPause rest sn2' (tR2 - tU) (qP2 - qP') (wP2 - wP')
                      ((advQuerySitesAux 0 KP.p₁).findIdx (fun s => s.1 == c.pc))
                      (by omega) hMatch.2.2 hNA
                    dsimp only; rw [hEq]
                    refine ⟨by unfold eqOnAnsAt; simp only [simulateQ_pure, map_pure,
                        Prod.map_apply, id_eq, hTo, S.hWire2.hChDec]; rfl,
                      fun o ho => by
                        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
                        subst ho; exact ⟨_, _, hMV⟩⟩
                | false =>
                    obtain ⟨hRLen, hPairEnc, hInvNext⟩ := hMatch
                    obtain ⟨⟨hF1, hF2, hT1⟩, hIH⟩ :=
                      hStep _ (shortAnsAt_of_pair_encode_append hRLen hPairEnc)
                    simpa only [r1PhaseQueryCont, hF1, hF2, and_self, hT1, ↓reduceIte] using
                      hIH qF1' (tR2 - tU) (qP2 - qP') (wP2 - wP') sn2' (by omega) hInvNext hNA)
      fun _ _ hLoad1 _ _ _ hCont => by
        dsimp only [rhs1]
        unfold MainSecurity.TwoStageRAMTransducer.eval1Kernel MainSecurity.OracleRAMTransducer.evalKernel
        simp only [S.hWire2.hIn1Enc, S.hWire1.hInEnc, evalRAMPhase_eq_r1Cont hLoad1]
        refine hBothBind (m := evMS R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) []) fun ⟨_, sn2_0⟩ hres => ?_
        obtain ⟨tU2, qP2, _, wP2, _, _, hqP2, _, hInv0⟩ := support_evalRAMPhase_of_haltsFlat
          S.hR2Init.1 (_, sn2_0) (mem_supportAnsAt_of_mem_support_simMPrimAdv MP hPtLe hP hSpqr hres)
        exact hCont tU2 qP2 wP2 sn2_0 (by omega) hInv0 (hInitH (_, sn2_0) hres)
  exact ⟨stageOneAsProbComp_map_eq_of_eqOnAnsAt MP hPtLe hP hSpqr
    (dfltCtx, .done false (RAMSnapshot.empty R₂.r)) _ _ _ (flatCliStage1Raw_zero_inr S) hBothRaw.1,
    hBothRaw.2⟩

theorem flatCli_honest_stage2_comp_eq_pred {HPost : ℕ → (Fin K₁ → ℕ) → Sn2 → Prop}
    (ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop)
    (hPredShort : ∀ q a, ansPred q a → ShortAnsAt (SessGA ℓ) ansSess q a)
    (hNoAb : FlatModelNoAbortPred MP w n_1 kindOf1 counts1 R₂ ws₂ flip qFuel₁ qFuel₂
      ansSess ansPred InvPre InvPaused InvPost HPre HPaused HPost)
    (o : CliCtx) (hValid : validH o)
    (hSessQB : IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
        (simSess (R₂.eval2Kernel w RAMMacros.none ws₂
          (o.2.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) flip qFuel₂)))
      (fun q => q.isRight = true) Q_G2_tot) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ)) (s2Comp o))
      (simSess (R₂.eval2Kernel w RAMMacros.none ws₂
        (o.2.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) flip qFuel₂)) := by
  refine eqOnAnsPred_cap_lift_of_raw MP ?_ hSessQB
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  let r2Exec (oa : CompMG Bool) (qF : ℕ) (sn : Sn2) :=
    simSess (runRAMHandleLoop (W_chal := spMS) w RAMMacros.none R₂.handlePostP fPost2
        ws₂.game ws₂.cAOut (simG1 oa) qF sn >>= fun p =>
      evMS R₂.finishP R₂.tFin p.2 (ws₂.cAOut.encode p.1 ++ ws₂.cIn₂.encode flip) >>=
        fun q => pure (ws₂.cOut.decodeOut q.1))
  have hResp : ∀ {p₂ : RAMProgram R₂.r} {T₂ qF' tR2 qP2 wP2 : ℕ} {rem' : Fin K₁ → ℕ} {sn2 : Sn2}
      {inp : List Bool} {g1q : G₁.Domain} {k₁ k₂ : List Bool × Sn2 → CompMS Bool},
      r2Halts(p₂, T₂, R2PostP g1q qF' rem' tR2 qP2 wP2) sn2 inp →
      (∀ p ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
          (simSess (evMS p₂ T₂ sn2 inp))), p.1 ≠ [] ∧ HPost qF' rem' p.2) →
      (∀ rb sn2' tR2' qP2' wP2', rb ≠ [] → ShG1 g1q (ws₂.game.decR g1q rb) →
        InvPost qF' rem' tR2' qP2' wP2' sn2' → HPost qF' rem' sn2' →
        eqOnAnsPred (spec := SessGA ℓ) ansPred (simSess (k₁ (rb, sn2'))) (simSess (k₂ (rb, sn2')))) →
      eqOnAnsPred (spec := SessGA ℓ) ansPred
        (simSess (evMS p₂ T₂ sn2 inp >>= fun p => match p.1 with | [] => pure false | _ :: _ => k₁ p))
        (simSess (evMS p₂ T₂ sn2 inp >>= k₂)) :=
    fun hH hNA hK => by
      unfold eqOnAnsPred; simp only [simulateQ_bind]
      refine oracleComp_bind_congr_support _ _ _ fun ⟨respBits, sn2'⟩ hres => ?_
      obtain ⟨hNE, hHP⟩ := hNA _ hres
      obtain ⟨_, _, _, _, _, _, _, hMatch⟩ := support_evalRAMPhase_of_haltsFlat hH (respBits, sn2')
        (mem_supportAnsAt_of_mem_support_simMPrimAdv_pred MP hPtLe hP hSpqr hPredShort hres)
      cases respBits with
      | nil => exact absurd rfl hNE
      | cons _ _ =>
          rcases hMatch with hNil | ⟨hRLen, hPairEnc, hInv⟩
          · cases hNil
          · exact hK _ sn2' _ _ _ hNE (shortAnsAt_of_pair_encode_append hRLen hPairEnc) hInv hHP
  obtain ⟨qP1, qP2, hV⟩ := hValid
  exact cli_stage2_raw S HPaused HPost false
    ⟨fun _ _ mx oa qF sn => eqOnAnsPred (spec := SessGA ℓ) ansPred (simSess mx) (r2Exec oa qF sn),
     fun KP _ _ _ _ _ _ _ _ c ptr len outR outLen pq _ _ _ _ _ _ ⟨hp, hPre, hFit, hDec⟩ _ _ hStep => by
       rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc]
       unfold flatCliStage2R1Run eqOnAnsPred; dsimp only [r2Exec]
       simp only [hp, hPre, hFit, hDec, ↓reduceIte, simulateQ_bind, simulateQ_spec_query,
         simMPrimAdv_liftM_inl, simMPrimAdv_inl_eq_liftComp, runRAMHandleLoop_liftComp_bind,
         simulateQ_simMPrimAdv_liftComp_unif, simulateQ_restrictAnsPred_liftComp_unif, bind_assoc]
       refine oracleComp_bind_congr_support _ _ _ fun a ha => ?_
       obtain ⟨⟨hF1, hF2, hT1⟩, hL⟩ := hStep a (hMp pq a (by simpa only [support_liftComp] using ha))
       dsimp only [cli2QNextCfg, relocQNextCfg] at hT1 ⊢; simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
       unfold eqOnAnsPred at hL; simpa only [relocQNextCfg, r2Exec, simulateQ_bind, bind_assoc] using hL,
     fun KP _ _ tail _ _ _ _ _ c instr qF2 _ _ _ sn2 hp hNQ hNF hNext hHalt => by
       rw [flatCliStage2R1Run_nonquery hp hNQ, r1PhaseContOfCfg_at_nonquery]
       exact ramStepWithin_nonquery_bind_congr spMG spMS (ans₁ := bMG ansG1)
         (fun X => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred) (simSess X))
         (fun Y => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred) (r2Exec (Y >>= tail) qF2 sn2))
         _ _ hp hNQ hNF
         (fun n k₂ k₁ hk => by
           dsimp only [r2Exec]
           simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query]
           exact bind_congr fun v => by
             simpa only [r2Exec, simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
         hNext fun out c' hIn => by simp only [pure_bind]; exact hHalt out c' hIn,
     fun _ _ c_A instr qFA _ _ _ _ _ qF2 _ _ _ sn1 sn2 hp hNQ hNF hNext hHalt => by
       rw [flatCliStage2AdvLoop_nonquery hp hNQ, advContOfCfg_at_nonquery]
       exact ramStepWithin_nonquery_bind_congr G₀ spMS (ans₁ := ans_A)
         (fun X => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred) (simSess X))
         (fun Y => simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
           (r2Exec (r1Tail Y qFA sn1) qF2 sn2)) _ _ hp hNQ hNF
         (fun n k₂ k₁ hk => by
           dsimp only [r2Exec]; unfold r1TailFromLoop
           simp only [bind_assoc, runRAMHandleLoop_rand,
             simulateQ_bind, simulateQ_spec_query]
           exact bind_congr fun v => by
             simpa only [r2Exec, r1TailFromLoop, simulateQ_bind, simulateQ_pure, bind_assoc] using hk v)
         hNext fun outBits c_A' hIn => by
           obtain ⟨⟨y, _, hDecY⟩, hFinEq⟩ := hHalt outBits c_A' hIn
           have hDecEq : decodeOrDefault false outBits = y := by unfold decodeOrDefault; rw [hDecY]
           dsimp only [r2Exec]; rw [hDecY, hDecEq]; unfold r1TailFromLoop
           rw [show runRAMHandleLoop (W_chal := spMG) w RAMMacros.none R₁.handleP fStep1
             ws₁.game ws₁.cAOut (pure y) qFA sn1 = pure (y, sn1) from rfl, pure_bind]
           unfold eqOnAnsPred at hFinEq; simpa only [r2Exec, hDecEq] using hFinEq⟩
    (fun _ _ mx mid => eqOnAnsPred (spec := SessGA ℓ) ansPred (simSess mx)
      (simSess (R₂.eval2Kernel w RAMMacros.none ws₂
        (mid.toRAMMid (simMPrimAdv ℓ Pt MP G₁) w T_A qFuelA p_A dOut R₁ ws₁) flip qFuel₂)))
    (fun _ _ _ _ _ _ _ _ => by
      unfold flatCliStage2R2Fin eqOnAnsPred; dsimp only [r2Exec]
      simp only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind,
        S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec, List.cons_append, List.nil_append])
    (fun KP _ _ _ _ _ _ rem₁ c ptr len outR outLen g1q _ qF2 tR2 qP2 wP2 sn2
        ⟨hp, hPre, hFit, hDec⟩ hLen hPos hIP hHP hStep => by
      rw [r1PhaseContOfCfg_at_query hp hPre hFit hDec, bind_assoc]; dsimp only [r2Exec]
      rw [simMPrimAdv_inr_bind]
      change eqOnAnsPred _ _ (simSess (runRAMHandleLoop _ _ _ _ _ _
        (liftM (OracleSpec.query (spec := unifSpec + G₁) (.inr g1q)) >>= _) _ _ >>= _))
      cases qF2 with
      | zero =>
          unfold flatCliStage2R1Run flatCliStage2R2Fin; rw [runRAMHandleLoop_query_zero]
          simp only [hp, hPre, hFit, hDec, ↓reduceIte, pure_bind, S.hWire2.hAOutDef,
            S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec, List.cons_append, List.nil_append]
          rfl
      | succ qF2' =>
          unfold flatCliStage2R1Run; rw [runRAMHandleLoop_query_succ]
          simp only [hp, hPre, hFit, hDec, ↓reduceIte, S.hWire2.hGameEnc, bind_assoc]
          refine hResp (S.hR2Post qF2' rem₁ tR2 qP2 wP2 sn2 g1q hIP hPos hLen).1
            (hNoAb.hPostNoAbort qF2' rem₁ tR2 qP2 wP2 sn2 g1q hIP hHP hPos hLen)
            fun _ sn2' _ _ _ _ hSh hInv hHP' => ?_
          obtain ⟨⟨hF1, hF2, hT1⟩, hIH⟩ := hStep _ hSh
          dsimp only [cli2QNextCfg, relocQNextCfg] at hT1 ⊢; simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
          simpa only [relocQNextCfg, r2Exec, bind_assoc] using hIH qF2' _ _ _ sn2' hInv hHP')
    (fun KP g1q sn2 c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ _ _ tR2 qP2 wP2 rem₁
        _ tail mid hMid _ hIPau hHPau _ hStep => by
      rw [hMid]; unfold MainSecurity.TwoStageRAMTransducer.eval2Kernel; simp only [S.hWire2.hIn2Enc]
      refine hResp (S.hR2Res g1q rem₁ tR2 qP2 wP2 sn2 hIPau).1
        (hNoAb.hResNoAbort g1q rem₁ tR2 qP2 wP2 sn2 hIPau hHPau)
        fun _ sn2' _ _ _ _ hSh hInv hHP0 => ?_
      obtain ⟨⟨hF1, hF2, hT1⟩, hIH⟩ := hStep _ hSh
      dsimp only [r1PhaseQueryCont]; simp only [hF1, hF2, and_self, hT1, ↓reduceIte]
      simpa only [r2Exec, bind_assoc, S.hWire2.hIn2Enc] using hIH _ _ _ sn2' hInv hHP0)
    (fun _ _ _ _ _ _ _ => by
      unfold flatCliStage2R2Fin MainSecurity.TwoStageRAMTransducer.eval2Kernel
      dsimp only [FlatCliMid.toRAMMid]
      simp only [S.hWire2.hAOutEnc, S.hWire2.hIn2Enc, S.hWire2.hOutDec,
        List.cons_append, List.nil_append]; rfl)
    (fun _ _ h => Bool.noConfusion h) o hV

end Honest

end SharedTraversals

end Stage2Comp

/-! ## §2. Stage-2 Machine Code (`flatCliSubCodeAt`), `ProgAllowed`, Tight Bit Bound, & `flatCliSkelAt` -/

section CliStage2Code

/-- Offset from `basePC` to the `SessGA` answer return bridge `qRetPC` inside `flatCliSubCodeAt`. -/
@[expose] def flatCliSubQRetOff {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  relocCallUnit2ALen R₂.finishP + relocCallUnit2ALen R₂.resumeP +
    relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP +
    relocCallUnit2ALen R₂.handlePostP + 365

/-- Exact PC-independent instruction count of `flatCliSubCodeAt`. -/
@[expose] def flatCliSubLen {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  flatCliSubQRetOff p_A R₁ R₂ + 140

/-- Single `PrimHub` return target of `flatCliSubCodeAt` (caller slot `0`, shared via `fcHybOwner`). -/
@[expose] def flatCliSubRetTargets {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC : ℕ) : List ℕ :=
  [basePC + flatCliSubQRetOff p_A R₁ R₂ + 56 + 1 + 34]

/-- Stage-2 flat Bank-`0..3` CLI coroutine code parameterized by `r1InHi3 : Bool`. -/
@[expose] def flatCliSubCodeAt {r_A : ℕ}
    (isCoin r1InHi3 : Bool) (w slotWords Q_G2_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  let afterDPC := midPrimPC - if isCoin then 325 else 81
  let pausedEntryPC := basePC + 12 + relocCallUnit2ALen R₂.finishP
  let resAbortChkPC := pausedEntryPC + 6 + relocCallUnit2ALen R₂.resumeP
  let loadAdvPC := resAbortChkPC + 60 + relocCallUnit2ALen R₁.initP
  let advQBridgePC := loadAdvPC + 2 + advUnitLenF p_A
  let advQRetPC := advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP
  let r1HaltPC := resAbortChkPC + 60 + flatCliR1AdvLen p_A R₁
  let postAbortChkPC := r1HaltPC + 98 + relocCallUnit2ALen R₂.handlePostP
  List.flatten [
    [ .const fcSessCap Q_G2_tot,
      .branch (.eq fcPaused regZero) (basePC + 4),
      .branch (.eq fcPaused regOne) pausedEntryPC,
      .jump (r1HaltPC + 8) ],
    flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip,
    [ .const fcR2SavePh 2 ],
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (basePC + 12) (postAbortChkPC + 2) hDonePC faultPC R₂.finishP,
    flatLoadFlipCode (2 * bankSz w) flip,
    [ .const fcR2SavePh 0 ],
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (pausedEntryPC + 6) (postAbortChkPC + 2) resAbortChkPC faultPC R₂.resumeP,
    [ .branch (.eq regALen regZero) (r1HaltPC + 8) ],
    flatR1GameRetCode w slotWords (resAbortChkPC + 1)
      (relocCallDispPC2 (resAbortChkPC + 60) R₁.initP)
      (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (advQRetPC + 64) R₁.finishP) faultPC,
    flatCliR1AdvBlock w slotWords r1InHi3 p_A R₁ hr₁ (resAbortChkPC + 60) (r1HaltPC + 11) faultPC,
    extractBoolBitCode fcBit2 r1HaltPC,
    [ .jump (basePC + 4), .const fcBit2 0, .jump (basePC + 4),
      .const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC ],
    flatR1GameQCode w slotWords 1 (r1HaltPC + 11) (postAbortChkPC + 120) (r1HaltPC + 6) fcFuel2P,
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (r1HaltPC + 98) (postAbortChkPC + 2) postAbortChkPC faultPC R₂.handlePostP,
    [ .branch (.eq regALen regZero) (r1HaltPC + 8), .jump (resAbortChkPC + 1),
      .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
      .branch (.eq regTmp1 regZero) (postAbortChkPC + 7),
      .branch (.eq fcSessCap regZero) (r1HaltPC + 8),
      .bin .sub fcSessCap fcSessCap regOne ],
    flatR2SessBridgeCode w slotWords (postAbortChkPC + 7) (postAbortChkPC + 122) qUpPC,
    flatR2SessRetCode w slotWords (postAbortChkPC + 67),
    [ .copy regRetIdx fcR2SaveRet, .jump (postAbortChkPC + 193) ],
    flatCliHybDispatchBlock isCoin w 0 afterDPC
      (relocCallDispPC2 (pausedEntryPC + 6) R₂.resumeP)
      (relocCallDispPC2 (r1HaltPC + 98) R₂.handlePostP)
      (relocCallDispPC2 (basePC + 12) R₂.finishP)
      (relocCallDispPC2 (resAbortChkPC + 60) R₁.initP)
      (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (advQRetPC + 64) R₁.finishP) (postAbortChkPC + 120) faultPC ]

@[simp] theorem flatCliSubCodeAt_length {r_A : ℕ}
    (isCoin r1InHi3 : Bool) (w slotWords Q_G2_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    (flatCliSubCodeAt isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
      basePC qUpPC hDonePC midPrimPC faultPC).length = flatCliSubLen p_A R₁ R₂ := by
  unfold flatCliSubCodeAt flatCliSubLen flatCliSubQRetOff flatCliR1AdvLen
  simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, flatLoadBoolPairCode_length, relocCallUnit2A_length,
    flatLoadFlipCode_length, flatR1GameRetCode_length, flatCliR1AdvBlock_length, flatCliR1AdvLen,
    extractBoolBitCode_length, flatR1GameQCode_length, flatR2SessBridgeCode_length,
    flatR2SessRetCode_length, flatCliHybDispatchBlock_length]
  omega

theorem flatCliSubRetTargets_bounds {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC t : ℕ)
    (ht : t ∈ flatCliSubRetTargets p_A R₁ R₂ basePC) :
    basePC ≤ t ∧ t ≤ basePC + flatCliSubLen p_A R₁ R₂ := by
  simp only [flatCliSubRetTargets, List.mem_singleton] at ht
  subst ht; unfold flatCliSubLen flatCliSubQRetOff; omega

theorem flatCliSubCodeAt_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (isCoin r1InHi3 : Bool) (w slotWords Q_G2_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) (hGe21 : ∀ t, 21 ≤ t → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatCliSubCodeAt isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
        basePC qUpPC hDonePC midPrimPC faultPC) := by
  have pC : ∀ (ci : ℕ) (hci : ci < 32), (!isProtectedCapReg (flatCtrl (r_A := r_A) ci hci)) = true :=
    fun ci hci => by rw [not_isProtectedCapReg_flatCtrl ci hci]; rfl
  unfold flatCliSubCodeAt
  extract_lets afterDPC pausedEntryPC resAbortChkPC loadAdvPC advQBridgePC advQRetPC r1HaltPC postAbortChkPC
  have hS : ∀ a b, basePC ≤ a → ∀ t, a ≤ t → t ≤ b → tgtOK t := fun _ _ h1 t ht _ => hGe t (by omega)
  have hD : ∀ {r₀} uPC (p₀ : RAMProgram r₀), basePC ≤ uPC → tgtOK (relocCallDispPC2 uPC p₀) :=
    fun uPC p₀ h1 => hGe _ (le_trans h1 (flatCli_dispPC_bounds uPC p₀).1)
  refine progAllowed_flatten _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, flatLoadBoolPairCode_progAllowed _ _ _, ?_,
    flatCli_pa_r2 hr₂ _ (hGe _ (by omega)) hHD hFault (hS _ _ (by omega)),
    flatLoadFlipCode_progAllowed _ _, ?_,
    flatCli_pa_r2 hr₂ _ (hGe _ (by omega)) (hGe _ (by omega)) hFault (hS _ _ (by omega)), ?_,
    flatR1GameRetCode_progAllowed _ _ _ _ _ _ _ (hD _ _ (by omega)) (hD _ _ (by omega))
      (hD _ _ (by omega)) hFault (hS _ _ (by omega)),
    flatCliR1AdvBlock_progAllowed _ _ _ _ _ _ _ _ _ (hGe _ (by omega)) hFault (hS _ _ (by omega)),
    extractBoolBitCode_progAllowed _ _ (pC 3 (by decide)) (hGe _ (by omega)), ?_,
    flatR1GameQCode_progAllowed _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (hGe _ (by omega)) (hGe _ (by omega)) (hS _ _ (by omega)),
    flatCli_pa_r2 hr₂ _ (hGe _ (by omega)) (hGe _ (by omega)) hFault (hS _ _ (by omega)), ?_,
    flatR2SessBridgeCode_progAllowed _ _ _ _ _ (hGe _ (by omega)) hQUp (hS _ _ (by omega)),
    flatR2SessRetCode_progAllowed _ _ _ (hS _ _ (by omega)), ?_,
    flatCliHybDispatchBlock_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (hGe21 _ (by omega)) hFault
      (hD _ _ (by omega)) (hD _ _ (by omega)) (hD _ _ (by omega))
      (hD _ _ (by omega)) (hD _ _ (by omega)) (hD _ _ (by omega)) (hS _ _ (by omega))⟩
  all_goals
    simp only [ProgAllowed, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      InstrAllowed, fcSessCap, fcR2SavePh, fcBit2, pC, hHD, true_and, and_true]
    repeat' apply And.intro
    all_goals first | rfl | exact hGe _ (by omega)

private theorem flatCli_sub_add_lt_of {a k m cap : ℕ} (h : a + m < cap) (hkm : k ≤ m) :
    a + k < cap :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hkm a) h

private theorem flatCli_sub_lt_of_add {a m cap : ℕ} (h : a + m < cap) : a < cap :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a m) h

private theorem flatCli_sub_postAbort_lt {base l2f l2r l1i lAdv l1h l1f l2hp cap : ℕ}
    (h : base + (l2f + l2r + l1i + lAdv + l1h + l1f + l2hp + 365 + 140) + 10 < cap) :
    (base + 12 + l2f + 6 + l2r + 60 + (l1i + lAdv + l1h + l1f + 122) + 98 + l2hp) + 217 < cap := by
  omega

private theorem flatCli_sub_advRet_eq (u1 l1i lAdv l1h l1f : ℕ) :
    u1 + l1i + 2 + lAdv + 56 + l1h + 64 + l1f = u1 + (l1i + lAdv + l1h + l1f + 122) := by
  omega

private theorem flatCli_sub_afterD_lt (isCoin : Bool) {mid cap : ℕ}
    (hMid : mid < cap) (h45 : 45 < cap) :
    (mid - if isCoin then 325 else 81) + 45 < cap := by
  cases isCoin <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem list_sum19_le
    {x1 x2 x3 bf x5 x6 br x8 x9 a c k10 x11 x12 x13 bhp x15 x16 x17 x18 x19 cap : ℕ}
    (h : x1 + x2 + x3 + x5 + x6 + x8 + x9 + k10 + x11 + x12 + x13 + x15 + x16 + x17 + x18 + x19 ≤ cap) :
    ([x1, x2, x3, bf, x5, x6, br, x8, x9, 512 * a + c + k10, x11, x12, x13, bhp,
      x15, x16, x17, x18, x19]).sum ≤ 512 * a + c + br + bhp + bf + cap := by
  simp only [List.sum_cons, List.sum_nil]
  omega

private theorem flatCli_sub_sum_le (a c br bhp bf : ℕ) :
    ([500 * 4, 500 * 7, 500 * 1, bf, 500 * 5, 500 * 1, br, 500 * 1, 500 * 59,
      512 * a + c + 61456, 500 * 5, 500 * 6, 500 * 87, bhp, 500 * 7, 500 * 60, 500 * 51,
      500 * 2, 500 * 87]).sum ≤
      512 * a + c + br + bhp + bf + 255000 :=
  list_sum19_le (by decide)

/-- Tight `< immCapC` description-bit bound for `flatCliSubCodeAt`. -/
theorem flatCliSubCodeAt_instrBits_le {r_A w slotWords Q_G2_tot : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin r1InHi3 flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (hQGS : Q_G2_tot < immCapC)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + flatCliSubLen p_A R₁ R₂ + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFault : faultPC < immCapC) :
    ((flatCliSubCodeAt isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
        basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
        relocPhaseBitsTight R₂.finishP + 255000 := by
  have hB : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (k := 2) (by decide)
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have c2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have c45 : (45 : ℕ) < immCapC := by unfold immCapC; decide
  unfold flatCliSubLen flatCliSubQRetOff at hEnd
  let afterDPC := midPrimPC - if isCoin then 325 else 81
  let pausedEntryPC := basePC + 12 + relocCallUnit2ALen R₂.finishP
  let resAbortChkPC := pausedEntryPC + 6 + relocCallUnit2ALen R₂.resumeP
  let loadAdvPC := resAbortChkPC + 60 + relocCallUnit2ALen R₁.initP
  let advQBridgePC := loadAdvPC + 2 + advUnitLenF p_A
  let advQRetPC := advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP
  let r1HaltPC := resAbortChkPC + 60 + flatCliR1AdvLen p_A R₁
  let postAbortChkPC := r1HaltPC + 98 + relocCallUnit2ALen R₂.handlePostP
  have hPostLt : postAbortChkPC + 217 < immCapC := flatCli_sub_postAbort_lt hEnd
  have hPost0 : postAbortChkPC < immCapC := flatCli_sub_lt_of_add hPostLt
  have hR1H98 : r1HaltPC + 98 + relocCallUnit2ALen R₂.handlePostP < immCapC := hPost0
  have hR1HLt : r1HaltPC + 98 < immCapC := flatCli_sub_lt_of_add hR1H98
  have hRes60Adv : resAbortChkPC + 60 + flatCliR1AdvLen p_A R₁ + 10 < immCapC :=
    flatCli_sub_add_lt_of hR1HLt (by decide)
  have hAdvRet64 : advQRetPC + 64 + relocCallUnit2ALen R₁.finishP < immCapC := by
    have hEq : advQRetPC + 64 + relocCallUnit2ALen R₁.finishP = r1HaltPC :=
      flatCli_sub_advRet_eq (resAbortChkPC + 60) (relocCallUnit2ALen R₁.initP) (advUnitLenF p_A)
        (relocCallUnit2ALen R₁.handleP) (relocCallUnit2ALen R₁.finishP)
    rw [hEq]; exact flatCli_sub_lt_of_add hR1HLt
  have hAdvBr56 : advQBridgePC + 56 + relocCallUnit2ALen R₁.handleP < immCapC :=
    flatCli_sub_lt_of_add (flatCli_sub_lt_of_add hAdvRet64)
  have hRes60Init : resAbortChkPC + 60 + relocCallUnit2ALen R₁.initP < immCapC :=
    flatCli_sub_lt_of_add (flatCli_sub_lt_of_add (flatCli_sub_lt_of_add (flatCli_sub_lt_of_add hAdvBr56)))
  have hResLt : resAbortChkPC + 60 < immCapC := flatCli_sub_lt_of_add hRes60Init
  have hRes0 : resAbortChkPC < immCapC := flatCli_sub_lt_of_add hResLt
  have hPaused6 : pausedEntryPC + 6 + relocCallUnit2ALen R₂.resumeP < immCapC := hRes0
  have hPaused0 : pausedEntryPC < immCapC := flatCli_sub_lt_of_add (flatCli_sub_lt_of_add hPaused6)
  have hBase12 : basePC + 12 + relocCallUnit2ALen R₂.finishP < immCapC := hPaused0
  have hBase4 : basePC + 4 < immCapC := flatCli_sub_add_lt_of (flatCli_sub_lt_of_add hBase12) (by decide)
  have hRes1 : resAbortChkPC + 1 < immCapC := flatCli_sub_add_lt_of hResLt (by decide)
  have hRes1_59 : resAbortChkPC + 1 + 59 < immCapC := by rw [Nat.add_assoc]; exact hResLt
  have hR1H6 : r1HaltPC + 6 < immCapC := flatCli_sub_add_lt_of hR1HLt (by decide)
  have hR1H8 : r1HaltPC + 8 < immCapC := flatCli_sub_add_lt_of hR1HLt (by decide)
  have hR1H11 : r1HaltPC + 11 < immCapC := flatCli_sub_add_lt_of hR1HLt (by decide)
  have hR1H11_87 : r1HaltPC + 11 + 87 < immCapC := by rw [Nat.add_assoc]; exact hR1HLt
  have hPost2 : postAbortChkPC + 2 < immCapC := flatCli_sub_add_lt_of hPostLt (by decide)
  have hPost7 : postAbortChkPC + 7 < immCapC := flatCli_sub_add_lt_of hPostLt (by decide)
  have hPost7_60 : postAbortChkPC + 7 + 60 < immCapC := by
    rw [Nat.add_assoc]; exact flatCli_sub_add_lt_of hPostLt (by decide)
  have hPost67_51 : postAbortChkPC + 67 + 51 < immCapC := by
    rw [Nat.add_assoc]; exact flatCli_sub_add_lt_of hPostLt (by decide)
  have hPost120 : postAbortChkPC + 120 < immCapC := flatCli_sub_add_lt_of hPostLt (by decide)
  have hPost120_90 : postAbortChkPC + 120 + 90 < immCapC := by
    rw [Nat.add_assoc]; exact flatCli_sub_add_lt_of hPostLt (by decide)
  have hPost122 : postAbortChkPC + 122 < immCapC := flatCli_sub_add_lt_of hPostLt (by decide)
  have hPost193 : postAbortChkPC + 193 < immCapC := flatCli_sub_add_lt_of hPostLt (by decide)
  have hAfter45 : afterDPC + 45 < immCapC := flatCli_sub_afterD_lt isCoin hMid c45
  have hDLt : ∀ {r₀} uPC (p₀ : RAMProgram r₀),
      uPC + relocCallUnit2ALen p₀ < immCapC → relocCallDispPC2 uPC p₀ < immCapC :=
    fun uPC p₀ hu => lt_of_le_of_lt (flatCli_dispPC_bounds uPC p₀).2 hu
  have hD_u1i := hDLt _ _ hRes60Init
  have hD_u1h := hDLt _ _ hAdvBr56
  have hD_u1f := hDLt _ _ hAdvRet64
  have hD_u2r := hDLt _ _ hPaused6
  have hD_u2p := hDLt _ _ hR1H98
  have hD_u2f := hDLt _ _ hBase12
  let segs : List (RAMProgram (linkRegs rChain (flatRShift + r_A))) := [
    [ .const fcSessCap Q_G2_tot,
      .branch (.eq fcPaused regZero) (basePC + 4),
      .branch (.eq fcPaused regOne) pausedEntryPC,
      .jump (r1HaltPC + 8) ],
    flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip,
    [ .const fcR2SavePh 2 ],
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (basePC + 12) (postAbortChkPC + 2) hDonePC faultPC R₂.finishP,
    flatLoadFlipCode (2 * bankSz w) flip,
    [ .const fcR2SavePh 0 ],
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (pausedEntryPC + 6) (postAbortChkPC + 2) resAbortChkPC faultPC R₂.resumeP,
    [ .branch (.eq regALen regZero) (r1HaltPC + 8) ],
    flatR1GameRetCode w slotWords (resAbortChkPC + 1)
      (relocCallDispPC2 (resAbortChkPC + 60) R₁.initP)
      (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (advQRetPC + 64) R₁.finishP) faultPC,
    flatCliR1AdvBlock w slotWords r1InHi3 p_A R₁ hr₁ (resAbortChkPC + 60) (r1HaltPC + 11) faultPC,
    extractBoolBitCode fcBit2 r1HaltPC,
    [ .jump (basePC + 4), .const fcBit2 0, .jump (basePC + 4),
      .const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC ],
    flatR1GameQCode w slotWords 1 (r1HaltPC + 11) (postAbortChkPC + 120) (r1HaltPC + 6) fcFuel2P,
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      (r1HaltPC + 98) (postAbortChkPC + 2) postAbortChkPC faultPC R₂.handlePostP,
    [ .branch (.eq regALen regZero) (r1HaltPC + 8), .jump (resAbortChkPC + 1),
      .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
      .branch (.eq regTmp1 regZero) (postAbortChkPC + 7),
      .branch (.eq fcSessCap regZero) (r1HaltPC + 8),
      .bin .sub fcSessCap fcSessCap regOne ],
    flatR2SessBridgeCode w slotWords (postAbortChkPC + 7) (postAbortChkPC + 122) qUpPC,
    flatR2SessRetCode w slotWords (postAbortChkPC + 67),
    [ .copy regRetIdx fcR2SaveRet, .jump (postAbortChkPC + 193) ],
    flatCliHybDispatchBlock isCoin w 0 afterDPC
      (relocCallDispPC2 (pausedEntryPC + 6) R₂.resumeP)
      (relocCallDispPC2 (r1HaltPC + 98) R₂.handlePostP)
      (relocCallDispPC2 (basePC + 12) R₂.finishP)
      (relocCallDispPC2 (resAbortChkPC + 60) R₁.initP)
      (relocCallDispPC2 (advQBridgePC + 56) R₁.handleP)
      (relocCallDispPC2 (advQRetPC + 64) R₁.finishP) (postAbortChkPC + 120) faultPC ]
  have hSegs : flatCliSubCodeAt isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
      basePC qUpPC hDonePC midPrimPC faultPC = segs.flatten := rfl
  rw [hSegs]
  refine le_trans (instrBits_flatten_le (segs := segs) (bs := [500 * 4, 500 * 7, 500 * 1,
    relocPhaseBitsTight R₂.finishP, 500 * 5, 500 * 1, relocPhaseBitsTight R₂.resumeP, 500 * 1,
    500 * 59, 512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ + 61456,
    500 * 5, 500 * 6, 500 * 87, relocPhaseBitsTight R₂.handlePostP, 500 * 7, 500 * 60, 500 * 51,
    500 * 2, 500 * 87]) ?_)
    (flatCli_sub_sum_le _ _ _ _ _)
  dsimp only [segs]
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_,
    flatCli_bits_sm (flatLoadBoolPairCode_progSmallC fcBit2 (regSmall_flatCtrl 3 (by decide)) flip hB)
      (flatLoadBoolPairCode_length _ _ _).le, ?_,
    flatCli_bits_r2 hr₂ _ hB hBase12 hPost2 hHD hFault,
    flatCli_bits_sm (flatLoadFlipCode_progSmallC flip hB) (flatLoadFlipCode_length _ _).le, ?_,
    flatCli_bits_r2 hr₂ _ hB hPaused6 hPost2 hRes0 hFault, ?_,
    flatCli_bits_sm (flatR1GameRetCode_progSmallC G_geom hD_u1i hD_u1h hD_u1f hFault hRes1_59)
      (flatR1GameRetCode_length _ _ _ _ _ _ _).le,
    flatCliR1AdvBlock_instrBits_le G_geom r1InHi3 p_A R₁ hr₁ _ _ _ hRes60Adv hR1H11 hFault,
    flatCli_bits_sm (extractBoolBitCode_progSmallC fcBit2 _ (regSmall_flatCtrl 3 (by decide)) hR1H6)
      (extractBoolBitCode_length _ _).le, ?_,
    flatCli_bits_sm (flatR1GameQCode_progSmallC G_geom fcFuel2P (regSmall_flatCtrl 9 (by decide))
      c1 hPost120 hR1H6 hR1H11_87) (flatR1GameQCode_length _ _ _ _ _ _ _).le,
    flatCli_bits_r2 hr₂ _ hB hR1H98 hPost2 hPost0 hFault, ?_,
    flatCli_bits_sm (flatR2SessBridgeCode_progSmallC G_geom hPost122 hQUp hPost7_60)
      (flatR2SessBridgeCode_length _ _ _ _ _).le,
    flatCli_bits_sm (flatR2SessRetCode_progSmallC G_geom hPost67_51)
      (flatR2SessRetCode_length _ _ _).le, ?_,
    flatCliHybDispatchBlock_instrBits_le G_geom isCoin _ _ _ _ _ _ _ _ c0 hAfter45
      hPost120_90 hFault hD_u2r hD_u2p hD_u2f hD_u1i hD_u1h hD_u1f⟩
  all_goals
    refine flatCli_bits_sm ?_ le_rfl
    simp only [ProgSmallC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcSessCap, fcPaused, fcR2SavePh, fcBit2,
      fcR2SaveRet, hQGS, hB, hHD, c0, c2, hBase4, hPaused0, hR1H8, hRes1, hPost7, hPost193,
      and_self]

/-- Static `SubSkel` for `flatCliSubCodeAt`. -/
@[expose] def flatCliSkelAt {r_A w slotWords Q_G2_tot : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin r1InHi3 flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (hQGS : Q_G2_tot < immCapC) (timeBudget Q_P_tot : ℕ) :
    SubSkel (flatRShift + r_A) where
  numCallers := 1
  mkRetTargets := flatCliSubRetTargets p_A R₁ R₂
  hRetLen _ := rfl
  codeLen := flatCliSubLen p_A R₁ R₂
  entryOff := 0
  qRetOff := flatCliSubQRetOff p_A R₁ R₂
  hEntryOff := Nat.zero_le _
  hQRetOff := by unfold flatCliSubLen flatCliSubQRetOff; omega
  mkCode := flatCliSubCodeAt isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
  hCodeLen := flatCliSubCodeAt_length isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
  hRetBounds := flatCliSubRetTargets_bounds p_A R₁ R₂
  hProgAllowed := fun basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD _ hFlt hGe hGe21 =>
    flatCliSubCodeAt_progAllowed isCoin r1InHi3 w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
      basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hFlt hGe hGe21
  instrBitsBound := 512 * (p_A.map ramInstrBits).sum +
    relocTransducer1BitsTight R₁ +
    relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
    relocPhaseBitsTight R₂.finishP + 255000
  hInstrBits := fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
    flatCliSubCodeAt_instrBits_le G_geom isCoin r1InHi3 flip p_A R₁ hr₁ R₂ hr₂ hQGS
      basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt
  timeBudget := timeBudget
  queryBudget := Q_P_tot

/-- Fixed Bank-`0..3` CLI 2-stage prologue + Stage-2 glue bits. -/
abbrev flatCliProlSubGlue : ℕ := 506000

/-- Combined CLI 2-Stage (`A → R₁ → R₂`) tight description-bit bound. -/
theorem flatCli_combined_bits_le {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) :
    natFieldBits (flatRShift + r_A) +
      (512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
        relocPhaseBitsTight R₂.chDoneP + 250000) +
      (512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
        relocPhaseBitsTight R₂.finishP + 255000) ≤
      ramLinkFactor * ramProgramBits p_A +
        2 * relocTransducer1BitsTight R₁ +
        relocTransducer2BitsTight R₂ + flatCliProlSubGlue := by
  have hShift : natFieldBits (flatRShift + r_A) ≤ natFieldBits r_A + 26 := by
    have h1 := natFieldBits_add_le_small (c := flatRShift) (by unfold flatRShift; decide) r_A; omega
  have hProg : natFieldBits r_A + (p_A.map ramInstrBits).sum ≤ ramProgramBits p_A := by
    unfold ramProgramBits; omega
  have hLF : ramLinkFactor = 1024 := by decide
  unfold relocTransducer2BitsTight flatCliProlSubGlue; rw [hLF]; omega

end CliStage2Code

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A
