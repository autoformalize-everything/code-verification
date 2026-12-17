/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlBhAnsBudget appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile -- proof-setup: allow-public-import HndlPrefixCompiledPack and hndlPrefixTransducer appear in public defs/theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard -- proof-setup: allow-public-import wrapSessFsGuardProg, hndlPrefixPrePrologue, RAMDataFits appear in public defs/theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec -- proof-setup: allow-public-import trackCorrFlag, SmFsGuardedShort, isSessDomain, isNonCorrSessDomain appear in public theorem signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh -- proof-setup: allow-public-import revDhPreProg, revDhPostProg, extractDhSecretsResp appear in public defs/theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets -- proof-setup: allow-public-import proj8, shiftLift8, liftRegs8, s7 appear in public defs/theorems
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessHonestAns appears in public FlatModelNoAbortPred signature
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap -- proof-setup: allow-public-import wrapHaltCap2, liftRegs4, proj4 appear in public defs
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import RAMPhaseHaltsFlat appears in public spec_parts signature
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import flatModelDispR, flatR2QBufOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst -- proof-setup: allow-public-import MPrimSessHonestBoth appears in public honest evalRAMPhase transport
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import FlatModelNoAbortPred appears in public theorem signature
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appears in public static bounds
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Ring

/-!
# HNDL Two-Stage Prefix Wrapper Program, `FlatCliSpec` Phase Pack & `FlatModelNoAbortPred` (`HndlPrefixWrapProg`)

Wraps `wrapHaltCap2 ℓ (hndlPrefixTransducer ...)` (`r = 20`) into `hndlPrefixWrapTransducer`
(`r = 28 ≤ 256`) using 8 fresh scratch registers `s0..s7`:
* `initP`, `chDoneP`, `resumeP`, `finishP`: pure `liftRegs8` (0 extra steps, preserving `RAMDataFits w` & `s7`).
* `handlePreP`: 12-instr `hndlPrefixPrePrologue` + `shiftLift8 12 Rw0.handlePreP` + `liftRegs4 revDhPreProg`.
* `handlePostP`: `wrapSessFsGuardProg w Rw0.handlePostP (liftRegs4 revDhPostProg)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec
  RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep RAMWordWindow ShortAnsAt TwoStageRAMTransducer ansBudgetSum
  evalRAMPhase packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits
  ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  runnerIOK stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (RAMWidthOK ramKindIO)
open _root_.ReductionDsl (Comp Env TwoStageCostedReduction Ty atomicE2EOps atomicPureOps
  atomicSig e2eSessionTargetIface)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoVerification.E2E (bhKindCounts bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA modelStepCostMin
  mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG modelCls
  modelRAMTime modelRAMTimeByKind prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted_queries_le)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (bhAnsBudgetTight_le_hndlBhAnsBudget
  hndlBhAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile (HndlPrefixCompiledPack
  hndlPrefixDelta hndlPrefixInv1 hndlPrefixInv2 hndlPrefixInvP hndlPrefixRC2
  hndlPrefixReach1 hndlPrefixReach2 hndlPrefixReachP hndlPrefixTransducer
  hndlPrefixReach1_step_down hndlPrefixReach2_step_down hndlPrefixXF hndlPrefixXPO)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds (hndlPrefixRedGuarded
  hndlPrefixRedGuarded_guardedCompile_15_eq hndlPrefixRedGuarded_handlePost_congr)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard (RAMDataFits
  hndlPrefixPostPrologue hndlPrefixPrePrologue hndlPrefixPrePrologue_length qCountAux
  qCountAux_eq_advQuerySitesAux ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin
  relocPhaseBitsTight_wrapPre_le relocPhaseBitsTight_wrapSessFsGuardProg_le wrapSessFsGuardProg
  wrapSessFsGuardProg_length)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec (NonQueryStepBase
  SmFsGuardedShort hndlPrefixPostPrologue_dispatch hndlPrefixPrePrologue_dispatch
  isNonCorrSessDomain isRevDhBh isRevDhBh_eq_true_iff isSessDomain nonQueryStep_shiftLift8_classify
  pureExec_ramRunHaltsFlat_fg smFsGuardedShort_pure trackCorrFlag trackCorrFlag_map
  wrapSessFsGuardProg_getElem?_prol wrapSessFsGuardProg_getElem?_rev
  wrapSessFsGuard_evalRAMPhase_haltsFlat_and_canon wrapSessFsGuard_evalRAMPhase_honest_exact
  wrapSessFsGuard_evalRAMPhase_honest_support wrapSessFsGuard_evalRAMPhase_smFsGuardedShort)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh (extractDhSecretsResp
  revDhPostProg revDhPostProg_spec revDhPostProg_static revDhPreProg revDhPreProg_spec
  revDhPreProg_static)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftRel emb8 liftRegs8
  liftRegs8_relocPhaseBitsTight_le proj8 proj8Data proj8_empty s7
  shiftLift8 shiftLift8_length shiftLiftInstr8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval TEmbed liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.Compiled (gsupp_of_simulateQ)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight isBhDlOrIj restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
  (haltedPrefixGuarded_raw_len_and_descBits)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (isQueryInstr prefPhaseQuerySum
  progQueryCount)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt
  mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
  (guardPurePrefixRed2 haltedPurePrefixRed2Guarded qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose (flatPrefixQBufOK1
  flatPrefixQBufOK2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR fwdU_e2eSessionTargetIfaceR_wQ liftPureRed2 prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  SessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_bhRange_pos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl_eval)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (evalRAMPhase_liftRegs4
  liftRegs4 liftRegs4_haltSites_len liftRegs4_instrSum liftRegs4_length liftRegs4_querySites_len
  liftRegs4_phaseHaltsFlat_and_canon proj4 proj4Data wrapHaltCap2 wrapHaltCapByTag
  wrapHaltCapByTag_phaseHaltsFlat_and_honest wrapHaltCapByTag_querySites_len
  wrapHaltCapConst_phaseHaltsFlat_and_honest)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat ramRunHaltsFlat_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (flatModelDispR
  flatR2QBufOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (MPrimSessHonestBoth
  advDispFuel_le_of_len_le bhGA_encode_cons bhGA_encode_sigma_eq
  evalRAMPhase_noInr_support_subset_honest flatPrefixQBufOK2_imp_r2
  mprimSessHonestBoth_imp_honest mprimSessHonestBoth_imp_short post_of_stepAt_evalRAMPhase
  ramPhaseCanonQueriesWhere_mono ramPhaseHaltsStepAt_mono_S_mem ramRunHaltsFlat_mono_Q
  stepFuel_le_kindMax stepFuel_wrapHaltCap2_post stepFuel_wrapHaltCap2_pre
  support_restrictAnsPred_mono support_simMPrimAdv_restrictAnsPred_subset_supportHonest)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (FlatModelNoAbortPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOrig wOrig)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length
  wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport)

private abbrev WrapW (Pt : Type) (ℓ : ℕ) := MPrimGA ℓ Pt + SessGA ℓ
private abbrev WrapAns (Pt : Type) [BitCodec Pt] (ℓ qep n : ℕ) :=
  ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)

/-! ## §1. Wrapper Program Definitions & Tight Static Relocation / Fuel Bounds -/

section ProgramDefs

/-- Per-query extra amortized time slack `Δp` added by the FS-guard trampoline (`≤ nIO + 120`,
with `16 + Δp = nIO + 136` dominating both Stage-1's `+32` and Stage-2's `+16 + nIO + 83`). -/
@[expose] def hndlPrefixWrapDelta (ℓ qep n : ℕ) : ℕ :=
  sessionIOBound ℓ qep n + 120

/-- Per-phase `stepFuel` padding for `handlePostP` so `10 * stepFuel Rw0.tPost + nIO + 120 ≤ stepFuel Rw.tPost`
holds uniformly for every query `gq` with `(BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n`. -/
@[expose] def hndlPrefixPostFuelPad (ℓ qep w n : ℕ) : ℕ :=
  10 * runnerIOK * (sessionIOBound ℓ qep n / w + 1) + sessionIOBound ℓ qep n + 120

/-- Wrapped HNDL 2-stage prefix transducer `Rw_hndl` (`r = numRegs + 4 + 8 = 28 ≤ 256`). -/
@[expose] def hndlPrefixWrapTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : TwoStageRAMTransducer :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nIO := sessionIOBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let postPad := hndlPrefixPostFuelPad ℓ qep w n
  let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
  let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
  { r := Rw0.r + 8
    initP := liftRegs8 Rw0.initP
    handlePreP :=
      hndlPrefixPrePrologue (12 + Rw0.handlePreP.length) ++
      shiftLift8 12 Rw0.handlePreP ++
      shiftLift8 (12 + Rw0.handlePreP.length) preRev
    chDoneP := liftRegs8 Rw0.chDoneP
    resumeP := liftRegs8 Rw0.resumeP
    handlePostP := wrapSessFsGuardProg w Rw0.handlePostP postRev
    finishP := liftRegs8 Rw0.finishP
    tInit := Rw0.tInit
    tPre := Rw0.tPre + 16
    tPreK := Rw0.tPreK.map (· + 16)
    tCD := Rw0.tCD
    tRes := Rw0.tRes
    tPost := 10 * Rw0.tPost + postPad
    tPostK := Rw0.tPostK.map (fun t => 10 * t + postPad)
    tFin := Rw0.tFin }

/-- Combined snapshot projection from `Rw_hndl.r = r + 4 + 8` to inner `r`. -/
@[expose] def proj12 {r : ℕ} (s : RAMSnapshot (r + 4 + 8)) : RAMSnapshot r :=
  proj4 (proj8 s)

@[simp] theorem proj12_touched {r : ℕ} (s : RAMSnapshot (r + 4 + 8)) :
    (proj12 s).touched = s.touched := rfl

theorem flatPrefixQBufOK1_imp_r2 {Pt : Type} [BitCodec Pt] (ℓ nIO : ℕ)
    (allowSess : Bool) {rl : ℕ} {bs : List Bool}
    (h : flatPrefixQBufOK1 Pt ℓ rl bs) :
    flatR2QBufOK Pt ℓ nIO (fun _ => True) allowSess rl bs :=
  Or.inl h

private theorem map_proj12_eq {ι ι' : Type} {W : OracleSpec ι} {W' : OracleSpec ι'} {r : ℕ}
    (impl : QueryImpl (unifSpec + W) (OracleComp (unifSpec + W')))
    (X : OracleComp (unifSpec + W) (List Bool × RAMSnapshot (r + 4 + 8)))
    (Y : OracleComp (unifSpec + W) (List Bool × RAMSnapshot (r + 4)))
    (Z : OracleComp (unifSpec + W) (List Bool × RAMSnapshot r))
    (h8 : simulateQ impl (Prod.map id proj8 <$> X) = simulateQ impl Y)
    (h4 : simulateQ impl (Prod.map id proj4 <$> Y) = simulateQ impl Z) :
    simulateQ impl (Prod.map id proj12 <$> X) = simulateQ impl Z := by
  have hComp : Prod.map id (proj12 (r := r)) <$> X =
      Prod.map id (proj4 (r := r)) <$> (Prod.map id (proj8 (r := r + 4)) <$> X) := by
    rw [Functor.map_map]; rfl
  rw [hComp, simulateQ_map, h8, ← simulateQ_map, h4]

private theorem list_getElem?_append3_left {α : Type} (a b c : List α) (j : ℕ) (hj : j < a.length) :
    (a ++ b ++ c)[j]? = a[j]? := by
  rw [List.append_assoc, List.getElem?_append_left hj]

private theorem list_getElem?_append3_mid {α : Type} (a b c : List α) (j : ℕ) (hj : j < b.length) :
    (a ++ b ++ c)[j + a.length]? = b[j]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_right,
    List.getElem?_append_left hj]

private theorem list_getElem?_append3_right {α : Type} (a b c : List α) (j : ℕ) :
    (a ++ b ++ c)[j + (a.length + b.length)]? = c[j]? := by
  rw [List.getElem?_append_right (by simp [List.length_append]),
    List.length_append, Nat.add_sub_cancel_right]

private theorem map_simulateQ_restrictAnsPred_eq_pure {ι : Type} {W : OracleSpec ι}
    {P : (q : W.Domain) → W.Range q → Prop} {α β : Type} (f : α → β)
    (X : OracleComp (unifSpec + W) α) (b : β)
    (h : simulateQ (restrictAnsPred (spec := W) P) (f <$> X) = pure b) :
    ∃ a, X = pure a ∧ f a = b := by
  induction X using OracleComp.inductionOn with
  | pure a => rw [map_pure, simulateQ_pure] at h; cases h; exact ⟨a, rfl, rfl⟩
  | query_bind q _ _ =>
      exfalso; rw [map_bind, simulateQ_bind, simulateQ_query] at h
      rcases q with u | wq <;>
        simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc] at h <;> cases h

private theorem list_getD_map (f : ℕ → ℕ) : ∀ (l : List ℕ) (i df : ℕ),
    (l.map f).getD i (f df) = f (l.getD i df)
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | _ :: xs, i + 1, df => by simp only [List.map_cons, List.getD_cons_succ]; exact list_getD_map f xs i df

/-- Exact `stepFuel` shift for `handlePreP` and 10×+padding ceiling for `handlePostP`. -/
private theorem hndlPrefixWrap_stepFuel {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (game : GameWireCodec (BhGA S ℓ)) (gq : (BhGA S ℓ).Domain) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let Rw0 := wrapHaltCap2 ℓ R
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let nIO := sessionIOBound ℓ qep n
    stepFuel w Rw.tPre Rw.tPreK game gq = stepFuel w R.tPre R.tPreK game gq + 32 ∧
    stepFuel w R.tPost R.tPostK game gq + 16 ≤ stepFuel w Rw.tPost Rw.tPostK game gq ∧
    ((game.encQ gq).length ≤ nIO →
      10 * stepFuel w Rw0.tPost Rw0.tPostK game gq + nIO + 120 ≤ stepFuel w Rw.tPost Rw.tPostK game gq) := by
  intro R Rw0 Rw nIO
  let postPad := hndlPrefixPostFuelPad ℓ qep w n
  refine ⟨?_, ?_, ?_⟩
  · have h1 : stepFuel w (Rw0.tPre + 16) (Rw0.tPreK.map (· + 16)) game gq =
        stepFuel w Rw0.tPre Rw0.tPreK game gq + 16 := by
      unfold stepFuel
      cases hK : Rw0.tPreK with
      | nil => rfl
      | cons hd tl =>
          have hG := list_getD_map (· + 16) (hd :: tl) (game.kind gq) Rw0.tPre
          simp only [List.map_cons] at hG ⊢; rw [hG]; omega
    have h2 := stepFuel_wrapHaltCap2_pre ℓ w R game gq
    change stepFuel w (Rw0.tPre + 16) (Rw0.tPreK.map (· + 16)) game gq = _
    rw [h1, h2]
  · rw [← stepFuel_wrapHaltCap2_post ℓ w R game gq]
    change stepFuel w Rw0.tPost Rw0.tPostK game gq ≤
      stepFuel w (10 * Rw0.tPost + postPad) (Rw0.tPostK.map (fun t => 10 * t + postPad)) game gq
    unfold stepFuel
    cases hK : Rw0.tPostK with
    | nil => simp only [List.map_nil]; omega
    | cons hd tl =>
        have hG := list_getD_map (fun t => 10 * t + postPad) (hd :: tl) (game.kind gq) Rw0.tPost
        simp only [List.map_cons] at hG ⊢; rw [hG]; omega
  · intro hLen
    let io := runnerIOK * ((game.encQ gq).length / w + 1)
    have hIO : io ≤ runnerIOK * (nIO / w + 1) :=
      Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hLen) 1)
    have hPadGe : 10 * io + nIO + 120 ≤ postPad := by
      have h10 := Nat.mul_le_mul_left 10 hIO
      have hA : 10 * (runnerIOK * (nIO / w + 1)) = 10 * runnerIOK * (nIO / w + 1) := by ring
      change 10 * io + nIO + 120 ≤ 10 * runnerIOK * (nIO / w + 1) + nIO + 120; omega
    change 10 * stepFuel w Rw0.tPost Rw0.tPostK game gq + nIO + 120 ≤
      stepFuel w (10 * Rw0.tPost + postPad) (Rw0.tPostK.map (fun t => 10 * t + postPad)) game gq
    unfold stepFuel
    cases hK : Rw0.tPostK with
    | nil => simp only [List.map_nil]; clear * - hPadGe; omega
    | cons hd tl =>
        have hG := list_getD_map (fun t => 10 * t + postPad) (hd :: tl) (game.kind gq) Rw0.tPost
        simp only [List.map_cons] at hG ⊢; rw [hG]
        change 10 * min Rw0.tPost ((hd :: tl).getD (game.kind gq) Rw0.tPost + io) + nIO + 120 ≤
          min (10 * Rw0.tPost + postPad) (10 * (hd :: tl).getD (game.kind gq) Rw0.tPost + postPad + io)
        clear * - hPadGe; omega

/-- Bound `qCountAux (wrapHaltCap2 ℓ (hndlPrefixTransducer ...)).handlePostP ≤ 2012`. -/
private theorem hndlPrefixWrap0_handlePost_qCount_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (CryptoVerification.E2E.RAM.modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        CryptoVerification.E2E.RAM.modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    qCountAux (wrapHaltCap2 ℓ R).handlePostP ≤ 2012 := by
  rcases MP with ⟨P, ⟨C, K, Dh, encPt, encT, decT, lam⟩⟩
  dsimp only at hLam; subst hLam
  let MP : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  intro R
  have hQS : ∀ {r : ℕ} (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length = progQueryCount xs := by
    intro r pc xs; induction xs generalizing pc with
    | nil => rfl
    | cons i tl ih => cases i <;> simp [progQueryCount, advQuerySitesAux, List.countP_cons, isQueryInstr, ih]
  rw [qCountAux_eq_advQuerySitesAux 0]
  change (advQuerySitesAux 0 (wrapHaltCapByTag (2 ^ 17) (18 * ℓ + 2 ^ 26) R.handlePostP)).length ≤ 2012
  rw [wrapHaltCapByTag_querySites_len, hQS]
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let xPO := hndlPrefixXPO S ℓ MP qep n b qStart qs k
  let xF := hndlPrefixXF S ℓ qep b qStart qs
  let nIO := sessionIOBound ℓ qep n
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let rc := hndlPrefixRC2 S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let a₁ := phaseFuel 35 rc.pre Rp'.handlePre
  let a₂ := phaseFuel 35 rc.post Rp'.handlePost
  let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
  let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
  obtain ⟨_, _, _, _, ⟨_, _, _, hQSumC, _, _⟩⟩ := haltedPrefixGuarded_raw_len_and_descBits S ℓ P C K qep
    decT encT Dh encPt hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xPO xPO xF a₁ b₁ a₂ b₂
  obtain ⟨_, _, _, _, hP5Eq⟩ :=
    hndlPrefixRedGuarded_guardedCompile_15_eq S ℓ MP qep w n hWin b qStart qDR qInst k twoOps qcs xPO xPO xF
  unfold prefPhaseQuerySum at hQSumC
  dsimp only [withKindFuels2, compileRed2B, mkTwoStage] at hQSumC
  dsimp only [R, hndlPrefixTransducer, hndlPrefixRC2, withKindFuels2, compileRed2B, mkTwoStage]
  rw [hP5Eq]; dsimp only [MP, twoOps, qcs, qDR, qInst, xPO, xF] at hQSumC ⊢; omega

/-- Static relocation, register-count, code-length, and dispatch-depth bounds for
`hndlPrefixWrapTransducer`. -/
theorem hndlPrefixWrap_static_bounds {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (CryptoVerification.E2E.RAM.modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        CryptoVerification.E2E.RAM.modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    Rw.r ≤ 256 ∧
    relocTransducer2BitsTight Rw ≤ 1600000000 ∧
    Rw.initP.length + Rw.handlePreP.length + Rw.chDoneP.length +
      Rw.resumeP.length + Rw.handlePostP.length + Rw.finishP.length ≤ 2470000 ∧
    flatModelDispR Rw ≤ 22 := by
  intro Rw
  obtain ⟨_, _, _, hReloc0, hLen0⟩ := pack.hStatic
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nIO := sessionIOBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  change relocTransducer2BitsTight Rw0 ≤ 1400000000 at hReloc0
  change Rw0.initP.length + Rw0.handlePreP.length + Rw0.chDoneP.length +
    Rw0.resumeP.length + Rw0.handlePostP.length + Rw0.finishP.length ≤ 2320000 at hLen0
  have hw192 : w ≤ 192 := hWin.2
  have hSR_192 : pack.S_R < 2 ^ 192 :=
    lt_of_lt_of_le pack.hFitsSR (Nat.pow_le_pow_right (by decide) hw192)
  have hHB := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at hHB
  have hFB_193 : compNatFB nIO < 2 ^ 193 := by change nIO + 8 < 2 ^ 193; omega
  have hnDh_193 : nDh < 2 ^ 193 := by dsimp [nDh, nIO] at hnDhIO ⊢; omega
  have hPreRevSt := revDhPreProg_static S ℓ w Pt (compNatFB nIO) nDh hw192 hFB_193 hnDh_193
  have hPostRevSt := revDhPostProg_static S ℓ w Pt (compNatFB nIO) nDh hw192 hFB_193 hnDh_193
  have hRw0r20 : Rw0.r ≤ 248 := by change numRegs + 4 ≤ 248; decide
  let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
  let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
  have hRevStats : ∀ {p : RAMProgram numRegs}
      (_ : p.length ≤ 2000 ∧ True ∧ (advQuerySitesAux 0 p).length = 0 ∧
        (advHaltSitesAux 0 p).length = 1 ∧ ramProgramBits p ≤ 1300000),
      (liftRegs4 p).length ≤ 2000 ∧ (advQuerySitesAux 0 (liftRegs4 p)).length = 0 ∧
      (advHaltSitesAux 0 (liftRegs4 p)).length = 1 ∧ ((liftRegs4 p).map ramInstrBits).sum ≤ 1300000 := by
    intro p ⟨hL, _, hQ, hH, hB⟩
    refine ⟨(liftRegs4_length p).trans_le hL, (liftRegs4_querySites_len 0 p).trans hQ,
      (liftRegs4_haltSites_len 0 p).trans hH, ?_⟩
    rw [liftRegs4_instrSum]; unfold ramProgramBits at hB; omega
  obtain ⟨hPreRevLen, hPreRevQ, hPreRevH, hPreBitsLe⟩ :=
    hRevStats ⟨hPreRevSt.1, trivial, hPreRevSt.2.2.1, hPreRevSt.2.2.2.1, hPreRevSt.2.2.2.2.1⟩
  obtain ⟨hPostRevLen, hPostRevQ, hPostRevH, hPostBitsLe⟩ :=
    hRevStats ⟨hPostRevSt.1, trivial, hPostRevSt.2.2.1, hPostRevSt.2.2.2.1, hPostRevSt.2.2.2.2.1⟩
  have hQPostCap : qCountAux Rw0.handlePostP ≤ 2012 :=
    hndlPrefixWrap0_handlePost_qCount_le S ℓ MP hLam qep w n hWin hLaw hPtW hP hSpqr b qStart qs hW hk
  have hSumLen : Rw.initP.length + Rw.handlePreP.length + Rw.chDoneP.length +
      Rw.resumeP.length + Rw.handlePostP.length + Rw.finishP.length ≤ 2470000 := by
    have hIL := shiftLift8_length 0 Rw0.initP
    have hCDL := shiftLift8_length 0 Rw0.chDoneP
    have hResL := shiftLift8_length 0 Rw0.resumeP
    have hFinL := shiftLift8_length 0 Rw0.finishP
    have hPreL : Rw.handlePreP.length = 12 + Rw0.handlePreP.length + preRev.length := by
      change (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length) ++
        shiftLift8 12 Rw0.handlePreP ++ shiftLift8 (12 + Rw0.handlePreP.length) preRev).length = _
      rw [List.length_append, List.length_append, hndlPrefixPrePrologue_length, shiftLift8_length, shiftLift8_length]
    have hPostL : Rw.handlePostP.length =
        15 + Rw0.handlePostP.length + postRev.length + 70 * qCountAux Rw0.handlePostP :=
      wrapSessFsGuardProg_length w Rw0.handlePostP postRev
    change preRev.length ≤ 2000 at hPreRevLen
    change postRev.length ≤ 2000 at hPostRevLen
    change (shiftLift8 0 Rw0.initP).length + Rw.handlePreP.length + (shiftLift8 0 Rw0.chDoneP).length +
      (shiftLift8 0 Rw0.resumeP).length + Rw.handlePostP.length + (shiftLift8 0 Rw0.finishP).length ≤ 2470000
    clear * - hIL hCDL hResL hFinL hPreL hPostL hLen0 hPreRevLen hPostRevLen hQPostCap; omega
  have hDisp : flatModelDispR Rw ≤ 22 := by
    have hPow22 : 2470000 < 2 ^ 22 := by decide
    have hk22 : 1 ≤ 22 := by decide
    unfold flatModelDispR
    refine max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
      (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
        (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
          (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
            (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
              (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)))))
  have hReloc : relocTransducer2BitsTight Rw ≤ 1600000000 := by
    have hI := liftRegs8_relocPhaseBitsTight_le hRw0r20 Rw0.initP
    have hC := liftRegs8_relocPhaseBitsTight_le hRw0r20 Rw0.chDoneP
    have hRes := liftRegs8_relocPhaseBitsTight_le hRw0r20 Rw0.resumeP
    have hF := liftRegs8_relocPhaseBitsTight_le hRw0r20 Rw0.finishP
    have hP := relocPhaseBitsTight_wrapPre_le hRw0r20
      Rw0.handlePreP preRev (by omega) hPreRevLen hPreRevQ hPreRevH hPreBitsLe
    have hO := relocPhaseBitsTight_wrapSessFsGuardProg_le hRw0r20 hw192
      Rw0.handlePostP postRev (by omega) hQPostCap hPostRevLen hPostRevQ hPostRevH hPostBitsLe
    unfold relocTransducer2BitsTight at hReloc0 ⊢
    change relocPhaseBitsTight (liftRegs8 Rw0.initP) +
      relocPhaseBitsTight (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length) ++
        shiftLift8 12 Rw0.handlePreP ++ shiftLift8 (12 + Rw0.handlePreP.length) preRev) +
      relocPhaseBitsTight (liftRegs8 Rw0.resumeP) +
      relocPhaseBitsTight (wrapSessFsGuardProg w Rw0.handlePostP postRev) +
      relocPhaseBitsTight (liftRegs8 Rw0.chDoneP) +
      relocPhaseBitsTight (liftRegs8 Rw0.finishP) ≤ 1600000000
    clear * - hI hC hRes hF hP hO hReloc0 hLen0 hQPostCap; omega
  exact ⟨by change Rw0.r + 8 ≤ 256; omega, hReloc, hSumLen, hDisp⟩

end ProgramDefs

/-! ## §2. Unified `shiftLift8` Step Classifier & Phase Transfer Pack -/

section ExecHelpers

private theorem emb8_ne_s7 {r : ℕ} (j : Fin r) : emb8 j ≠ s7 := by
  intro h; have hv := congrArg Fin.val h; dsimp [emb8, s7] at hv; omega

/-- Unified 4-way exact step classifier for any `shiftLift8 off p₀` slice embedded inside `p`:
given `hNoFault₀` on `p₀`, classifies both `ramStepWithin ... p c` and `ramStepWithin ... p₀ c₀`
together with `CfgLiftRel off Δt` and `regs s7` preservation. -/
private theorem ramStepWithin_shiftLift8_classify {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r} (hRel : CfgLiftRel off Δt c c₀)
    (hLt : c₀.pc < p₀.length)
    (hNoFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀)) :
    let StepRel (c' : RAMCfg (r + 8)) (c₀' : RAMCfg r) : Prop :=
      CfgLiftRel off Δt c' c₀' ∧ c'.data.regs s7 = c.data.regs s7
    (∃ c' c₀',
      ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') ∧
      ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') ∧
      StepRel c' c₀') ∨
    (∃ out c' c₀',
      ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.halt out c') ∧
      ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.halt out c₀') ∧
      StepRel c' c₀') ∨
    (∃ (m : ℕ) (f : Fin (m + 1) → RAMCfg (r + 8)) (f₀ : Fin (m + 1) → RAMCfg r),
      ramStepWithin (spec := W) w RAMMacros.none T p c =
        ((OracleSpec.query (spec := unifSpec + W) (.inl m) : OracleComp (unifSpec + W) (Fin (m + 1))) >>=
          fun v => pure (.next (f v))) ∧
      ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ =
        ((OracleSpec.query (spec := unifSpec + W) (.inl m) : OracleComp (unifSpec + W) (Fin (m + 1))) >>=
          fun v => pure (.next (f₀ v))) ∧
      ∀ v, StepRel (f v) (f₀ v)) ∨
    (∃ (ptr len out outLen : Fin r) (q0 : W.Domain)
        (g : W.Range q0 → OracleComp (unifSpec + W) (RAMStep (r + 8)))
        (g₀ : W.Range q0 → OracleComp (unifSpec + W) (RAMStep r)),
      p₀[c₀.pc]? = some (.query ptr len out outLen) ∧
      ramStepWithin (spec := W) w RAMMacros.none T p c =
        ((OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0)) >>= g) ∧
      ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ =
        ((OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0)) >>= g₀) ∧
      ∀ ans, ShortAnsAt W ansW q0 ans →
        ∃ c' c₀', g ans = pure (.next c') ∧ g₀ ans = pure (.next c₀') ∧ StepRel c' c₀') := by
  intro StepRel
  obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
  have hpc0 : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
  have hMatch : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc]; exact hSlice c₀.pc hLt
  have hpc1 : p[c.pc]? = some (shiftLiftInstr8 off p₀[c₀.pc]) := by rw [hMatch, hpc0]; rfl
  have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
  have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
  have hPre₀ : c₀.time + ramInstrPreCost w RAMMacros.none p₀[c₀.pc] c₀.data.regs ≤ T₀ := by
    by_contra hOver; exact hNoFault₀ (by simp [ramStepWithin, hpc0, hOver, supportAnsAt])
  have hPreEq : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off p₀[c₀.pc]) c.data.regs =
      ramInstrPreCost w RAMMacros.none p₀[c₀.pc] c₀.data.regs := by
    cases p₀[c₀.pc] <;> simp [shiftLiftInstr8, ramInstrPreCost, hRegEq]
  have hPre1 : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off p₀[c₀.pc]) c.data.regs ≤ T := by
    rw [hPreEq]; omega
  by_cases hIsQ : ∃ ptr len out outLen, p₀[c₀.pc]? = some (.query ptr len out outLen)
  · obtain ⟨ptr, len, out, outLen, hQ0⟩ := hIsQ
    have hIns : p₀[c₀.pc] = .query ptr len out outLen := Option.some.inj (hpc0.symm.trans hQ0)
    rw [hIns] at hpc0 hpc1 hPre₀ hPre1
    have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
      by_contra hnf; exact hNoFault₀ (by simp [ramStepWithin, hpc0, hPre₀, ramStep, hnf, supportAnsAt])
    cases hDec : BitCodec.decode (α := W.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
    | none => exact absurd (by simp [ramStepWithin, hpc0, hPre₀, ramStep, hfA, hDec, supportAnsAt]) hNoFault₀
    | some qp =>
        let q0 := qp.1
        let nw := wordsFor w (c₀.data.regs len)
        let mkQ {r' : ℕ} (c_ : RAMCfg r') (ol : Fin r') (bits : List Bool) : RAMCfg r' :=
          let ws := packBits w bits
          ⟨c_.pc + 1, ⟨Function.update c_.data.regs ol bits.length, writeWords c_.data.mem (c₀.data.regs out) ws⟩,
            c_.time + 1 + nw + ws.length, c_.queries + 1,
            c_.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + nw) ∪
              Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length)⟩
        let qBody {r' : ℕ} (T_ : ℕ) (c_ : RAMCfg r') (ol : Fin r') (ans : W.Range q0) : OracleComp (unifSpec + W) (RAMStep r') :=
          let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q', W.Range q')
          if Fits w bits.length ∧ Fits w (c₀.data.regs out + (packBits w bits).length) then
            if (mkQ c_ ol bits).time ≤ T_ then pure (.next (mkQ c_ ol bits)) else pure .fault
          else pure .fault
        have hSt1 : ramStepWithin (spec := W) w RAMMacros.none T p c =
            (OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0)) >>=
              qBody T c (emb8 outLen) := by
          simp only [shiftLiftInstr8] at hPre1
          unfold ramStepWithin ramStep
          simp only [hpc1, shiftLiftInstr8, hPre1, hRegEq, hMemEq, hfA, ↓reduceIte, hDec, bind_assoc]
          congr 1; funext ans; dsimp only [qBody, mkQ, q0, nw]
          split_ifs <;> simp_all
        have hSt0 : ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ =
            (OracleSpec.query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0)) >>=
              qBody T₀ c₀ outLen := by
          unfold ramStepWithin ramStep; simp only [hpc0, hPre₀, ↓reduceIte, hfA, hDec, bind_assoc]
          congr 1; funext ans; dsimp only [qBody, mkQ, q0, nw]
          split_ifs <;> simp_all
        refine Or.inr (Or.inr (Or.inr ⟨ptr, len, out, outLen, q0, qBody T c (emb8 outLen), qBody T₀ c₀ outLen,
          hpc0, hSt1, hSt0, fun ans hSh => ?_⟩))
        let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q', W.Range q')
        have hNoF_ans : RAMStep.fault ∉ supportAnsAt (spec := W) ansW (qBody T₀ c₀ outLen ans) := fun hf => by
          apply hNoFault₀; rw [hSt0, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
          exact ⟨ans, by simp only [restrictAnsAt, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, support_map, Set.mem_image]; exact ⟨⟨ans, hSh⟩, by simp, rfl⟩, hf⟩
        have hfB : Fits w bits.length ∧ Fits w (c₀.data.regs out + (packBits w bits).length) := by
          by_contra hnf; apply hNoF_ans; dsimp only [qBody]; dsimp only [bits] at hnf
          simp only [hnf, ↓reduceIte, supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        have hT0' : (mkQ c₀ outLen bits).time ≤ T₀ := by
          by_contra hOver; apply hNoF_ans; dsimp only [qBody]; dsimp only [bits] at hfB hOver
          simp only [hfB.1, hfB.2, and_self, hOver, ↓reduceIte, supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        have hT1' : (mkQ c (emb8 outLen) bits).time ≤ T := by dsimp only [mkQ] at hT0' ⊢; omega
        refine ⟨mkQ c (emb8 outLen) bits, mkQ c₀ outLen bits,
          by dsimp only [qBody]; dsimp only [bits] at hfB hT1' ⊢; simp only [hfB.1, hfB.2, and_self, hT1', ↓reduceIte],
          by dsimp only [qBody]; dsimp only [bits] at hfB hT0' ⊢; simp only [hfB.1, hfB.2, and_self, hT0', ↓reduceIte],
          ⟨⟨by dsimp [mkQ]; omega, ?_, by dsimp [mkQ]; omega, by dsimp [mkQ]; omega, by dsimp [mkQ]; rw [htch]⟩,
            by dsimp [mkQ]; exact Function.update_of_ne (emb8_ne_s7 outLen).symm _ _⟩⟩
        dsimp only [proj8Data, mkQ]; congr 1
        · funext j; by_cases hj : j = outLen
          · subst hj; simp
          · simp [hj, show emb8 j ≠ emb8 outLen from fun h => hj (RamGadgets.emb8_injective h), hRegEq j]
        · rw [hMemEq]
  · have hNoQ : ∀ a b d e, p₀[c₀.pc]? ≠ some (.query a b d e) := fun a b d e h => hIsQ ⟨a, b, d, e, h⟩
    have hTimeStep : ∀ ins, p₀[c₀.pc]? = some ins → c.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T := by
      intro ins hins; have hE := Option.some.inj (hpc0.symm.trans hins); subst hE; rw [← hPreEq]; exact hPre1
    have hToRel : ∀ {c' : RAMCfg (r + 8)} {c₀' : RAMCfg r},
        c'.pc = c₀'.pc + off → NonQueryStepBase w c c₀ c' c₀' → StepRel c' c₀' :=
      fun hpc' ⟨hdata', _, hq1', hq0', ht1', ht0', _, hTchEq', _, hs7'⟩ =>
        ⟨⟨hpc', hdata', by omega, by omega, hTchEq' htch⟩, hs7'⟩
    rcases nonQueryStep_shiftLift8_classify (ansW := ansW) hpc hdata (htch ▸ Finset.Subset.refl _) hLt hNoQ hMatch hNoFault₀ hTimeStep with
      ⟨c', c₀', h1, h0, hpc', hB⟩ | ⟨out, c', c₀', h1, h0, hpc', hB⟩ | ⟨m, f, f₀, h1, h0, hV⟩
    · exact Or.inl ⟨c', c₀', h1, h0, hToRel hpc' hB⟩
    · exact Or.inr (Or.inl ⟨out, c', c₀', h1, h0, hToRel hpc' hB⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨m, f, f₀, h1, h0, fun v => hToRel (hV v).1 (hV v).2⟩))

/-- Combined `ramRunHaltsFlat` (with `RAMDataFits w` & `regs s7`) + `ramCanonQueriesWhere` transfer
across an embedded `shiftLift8 off p₀` slice. -/
private theorem ramRunHaltsFlat_and_canon_shiftLift8 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ (fuel₀ fuel qP qG wP : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel₀ ≤ fuel → CfgLiftRel off Δt c c₀ → RAMDataFits w c.data →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel₀ qP qG wP c₀ →
      ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel₀ c₀ →
      ramRunHaltsFlat W w p T Q S ansW memOK
        (fun out snap tU qP' qG' wP' =>
          tU ≤ T₀ + Δt ∧ post out (proj8 snap) (tU - Δt) qP' qG' wP' ∧
          RAMDataFits w snap.data ∧ snap.data.regs s7 = c.data.regs s7)
        fuel qP qG wP c ∧
      ramCanonQueriesWhere W w qBufOK p T ansW fuel c
  | 0, _, _, _, _, _, _, _, _, _, h, _ => False.elim h
  | _ + 1, 0, _, _, _, _, _, hFuel, _, _, _, _ => by omega
  | fuel₀ + 1, fuel + 1, qP, qG, wP, c, c₀, hFuel, hRel, hDF,
      ⟨ht0, hq0, hs0, hm0, hPre0, hNext0⟩, ⟨hCan₀, hNextC₀⟩ => by
      have hNoFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNext0 .fault hf
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe; exact hNoFault₀ (by simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt])
      have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hRel.1]; exact hSlice c₀.pc hLt
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hRel.2.1]; rfl
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hRel.2.1]; rfl
      have hPre : ramQueryPreOK w p Q S memOK c := by
        unfold ramQueryPreOK at hPre0 ⊢; rw [hpc']
        cases hIns : p₀[c₀.pc]? with
        | none => trivial
        | some ins =>
            rw [hIns] at hPre0
            cases ins with
            | query _ _ _ _ => simpa [shiftLiftInstr8, hRegEq, hRel.2.2.2.1, hRel.2.2.2.2] using hPre0
            | _ => trivial
      let post8 : List Bool → RAMSnapshot (r + 8) → ℕ → ℕ → ℕ → ℕ → Prop := fun out snap tU qP' qG' wP' =>
        tU ≤ T₀ + Δt ∧ post out (proj8 snap) (tU - Δt) qP' qG' wP' ∧
        RAMDataFits w snap.data ∧ snap.data.regs s7 = c.data.regs s7
      let stepRun (c' : RAMCfg (r + 8)) : Prop :=
        have isP := match p[c.pc]? with
          | some (.query ptr len _ _) => (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? == some false
          | _ => false
        have isQ := match p[c.pc]? with | some (.query _ _ _ _) => true | _ => false
        ramRunHaltsFlat W w p T Q S ansW memOK post8 fuel
          (if isP then qP + 1 else qP) (if isQ && !isP then qG + 1 else qG)
          (if isP then wP + (c'.time - c.time - 1) else wP) c'
      have hStepNext : ∀ (c' : RAMCfg (r + 8)) (c₀' : RAMCfg r),
          RAMStep.next c' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) →
          RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) →
          CfgLiftRel off Δt c' c₀' → c'.data.regs s7 = c.data.regs s7 →
          stepRun c' ∧ ramCanonQueriesWhere W w qBufOK p T ansW fuel c' := by
        intro c' c₀' hst1 hst0 hRel' hs7'
        have hDF' := ramDataFits_ramStepWithin (W := W) (ansW := ansW) hDF hst1
        have hN₀ := hNext0 (.next c₀') hst0; have hNC₀ := hNextC₀ (.next c₀') hst0
        have hDiff : c'.time - c.time - 1 = c₀'.time - c₀.time - 1 := by have := hRel.2.2.1; have := hRel'.2.2.1; omega
        dsimp only [stepRun] at hN₀ ⊢; rw [hpc', hDiff]
        have hRec : ∀ {qP' qG' wP' : ℕ},
            ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel₀ qP' qG' wP' c₀' →
            ramRunHaltsFlat W w p T Q S ansW memOK post8 fuel qP' qG' wP' c' ∧
            ramCanonQueriesWhere W w qBufOK p T ansW fuel c' := fun hN =>
          let hB := ramRunHaltsFlat_and_canon_shiftLift8 hSlice hT fuel₀ fuel _ _ _ (by omega) hRel' hDF' hN hNC₀
          ⟨ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hs7'⟩) hB.1, hB.2⟩
        cases hIns : p₀[c₀.pc]? with
        | none => rw [hIns] at hN₀; exact hRec hN₀
        | some ins =>
            rw [hIns] at hN₀
            cases ins with
            | query ptr len _ _ => simp only [Option.map_some, shiftLiftInstr8, hRegEq ptr, hRegEq len, hMemEq]; exact hRec hN₀
            | _ => simp only [Option.map_some, shiftLiftInstr8]; exact hRec hN₀
      have hBothSt : ∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c),
          (match st with
          | .fault => False
          | .next c' => stepRun c'
          | .halt out c' => c'.time ≤ T ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧ memOK c'.touched ∧
              post8 out ⟨c'.data, c'.touched⟩ c'.time qP qG wP) ∧
          (match st with
          | .fault | .halt _ _ => True
          | .next c' => ramCanonQueriesWhere W w qBufOK p T ansW fuel c') := by
        intro st hst
        rcases ramStepWithin_shiftLift8_classify hSlice hT hRel hLt hNoFault₀ with
          ⟨c', c₀', hSt1, hSt0, hRel', hs7'⟩ | ⟨out, c', c₀', hSt1, hSt0, hRel', hs7'⟩ |
          ⟨m, f, f₀, hSt1, hSt0, hRelV⟩ | ⟨ptr, len, out, outLen, q0, g, g₀, _, hSt1, hSt0, hRelQ⟩
        · have hst' := hst; rw [hSt1] at hst'
          simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst'; subst hst'
          exact hStepNext c' c₀' hst (by rw [hSt0]; simp [supportAnsAt]) hRel' hs7'
        · have hst' := hst; rw [hSt1] at hst'
          simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst'; subst hst'
          have hN₀ := hNext0 (.halt out c₀') (by rw [hSt0]; simp [supportAnsAt])
          have hDF' := ramDataFits_ramStepWithin (W := W) (ansW := ansW) hDF hst
          have hProj : proj8 ⟨c'.data, c'.touched⟩ = ⟨c₀'.data, c₀'.touched⟩ := by
            simp only [proj8, hRel'.2.1, hRel'.2.2.2.2]
          exact ⟨⟨by have := hRel'.2.2.1; have := hN₀.1; omega, hRel'.2.2.2.1 ▸ hN₀.2.1,
            hRel'.2.2.2.2 ▸ hN₀.2.2.1, hRel'.2.2.2.2 ▸ hN₀.2.2.2.1,
            by have := hRel'.2.2.1; have := hN₀.1; omega,
            by rw [hProj, show c'.time - Δt = c₀'.time by have := hRel'.2.2.1; omega]; exact hN₀.2.2.2.2,
            hDF', hs7'⟩, trivial⟩
        · have hst' := hst; rw [hSt1] at hst'
          simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hst'
          obtain ⟨v, _, rfl⟩ := hst'
          have hst0 : RAMStep.next (f₀ v) ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hSt0]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], by simp⟩
          exact hStepNext (f v) (f₀ v) hst hst0 (hRelV v).1 (hRelV v).2
        · have hst' := hst; rw [hSt1] at hst'
          simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst'
          obtain ⟨ans, hansMem, hstA⟩ := hst'
          have hSh : ShortAnsAt W ansW q0 ans := by
            simp only [restrictAnsAt, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, support_map, Set.mem_image] at hansMem
            obtain ⟨⟨a, ha⟩, _, rfl⟩ := hansMem; exact ha
          obtain ⟨c', c₀', hG1, hG0, hRel', hs7'⟩ := hRelQ ans hSh
          rw [hG1] at hstA; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hstA; subst hstA
          have hst0 : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hSt0, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
            exact ⟨ans, hansMem, by rw [hG0]; simp⟩
          exact hStepNext c' c₀' hst hst0 hRel' hs7'
      refine ⟨⟨by have := hRel.2.2.1; omega, hRel.2.2.2.1 ▸ hq0, hRel.2.2.2.2 ▸ hs0,
          hRel.2.2.2.2 ▸ hm0, hPre, fun st hst => by
            have h := (hBothSt st hst).1
            cases st with
            | fault | halt _ _ => exact h
            | next _ =>
                dsimp only [stepRun, post8] at h ⊢; rw [hpc'] at h ⊢
                revert h; cases p₀[c₀.pc]? with
                | none => exact id
                | some ins => intro h; cases ins <;> simp only [Option.map_some, shiftLiftInstr8] at h ⊢ <;> exact h⟩,
        ⟨?_, fun st hst => by cases st with | fault | halt _ _ => trivial | next _ => exact (hBothSt _ hst).2⟩⟩
      rw [hpc']
      cases hIns : p₀[c₀.pc]? with
      | none => trivial
      | some ins =>
          rw [hIns] at hCan₀
          cases ins with
          | query ptr len out outLen =>
              intro _
              have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
                by_contra hOver; apply hNoFault₀; unfold ramStepWithin; rw [hIns]
                have hNL : ¬ c₀.time + ramInstrPreCost w RAMMacros.none (.query ptr len out outLen) c₀.data.regs ≤ T₀ := by
                  dsimp only [ramInstrPreCost]; omega
                simp [hNL, supportAnsAt]
              rw [hRegEq ptr, hRegEq len, hMemEq]; exact hCan₀ hPreT
          | _ => trivial

/-- Exact `restrictAnsPred P` transfer of `ramRunWithin` across an embedded `shiftLift8 off p₀`. -/
private theorem ramRunWithin_shiftLift8_restrictAnsPred {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ (fuel fuel' qP qG wP : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel ≤ fuel' → CfgLiftRel off Δt c c₀ →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG wP c₀ →
      (fun o => o.map fun (out, c') => (out, proj8 ⟨c'.data, c'.touched⟩)) <$>
          simulateQ (restrictAnsPred (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c) =
        (fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot r))) <$>
          simulateQ (restrictAnsPred (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)
  | 0, _, _, _, _, _, _, _, _, hH => False.elim hH
  | _ + 1, 0, _, _, _, _, _, hle, _, _ => by omega
  | fuel + 1, fuel' + 1, qP, qG, wP, c, c₀, hle, hRel, hH => by
      have hNextH := hH.2.2.2.2.2
      have hNoFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH .fault hf
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe; exact hNoFault₀ (by simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt])
      rcases ramStepWithin_shiftLift8_classify hSlice hT hRel hLt hNoFault₀ with
        ⟨c', c₀', hSt1, hSt0, hRel', _⟩ | ⟨out, c', c₀', hSt1, hSt0, hRel', _⟩ |
        ⟨m, f, f₀, hSt1, hSt0, hRelV⟩ | ⟨_, _, _, _, q0, g, g₀, _, hSt1, hSt0, hRelQ⟩
      · simp only [ramRunWithin, hSt1, hSt0, pure_bind]
        exact ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega) hRel'
          (hNextH (.next c₀') (by rw [hSt0]; simp [supportAnsAt]))
      · simp only [ramRunWithin, hSt1, hSt0, pure_bind, simulateQ_pure, map_pure, Option.map_some,
          proj8, hRel'.2.1, hRel'.2.2.2.2]
      · simp only [ramRunWithin, hSt1, hSt0, bind_assoc, pure_bind, simulateQ_bind, map_bind]
        refine bind_congr fun v => ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _
          (by omega) (hRelV v).1 (hNextH (.next (f₀ v)) (by
            rw [hSt0]; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, by simp [restrictAnsAt], by simp⟩))
      · simp only [ramRunWithin, hSt1, hSt0, bind_assoc, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsPred, bind_map_left, map_bind]
        refine bind_congr fun ⟨ans, hPans⟩ => ?_
        have hSh := hP q0 ans hPans
        obtain ⟨c', c₀', hG1, hG0, hRel', _⟩ := hRelQ ans hSh
        simp only [hG1, hG0]
        have hst0 : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
            (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
          rw [hSt0, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
          refine ⟨ans, ?_, by rw [hG0]; simp⟩
          simp only [restrictAnsAt, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, support_map, Set.mem_image]
          exact ⟨⟨ans, hSh⟩, by simp, rfl⟩
        exact ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega) hRel' (hNextH _ hst0)

/-- Exact `evalRAMPhase` transfer under `restrictAnsPred P` across `PureExec` + `shiftLift8`. -/
private theorem evalRAMPhase_shiftLift8_restrictAnsPred {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off steps T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + steps ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    {c₀ c : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) (hLoad₁ : ramLoad w (proj8 snap) bs = some c₁)
    (hProl : PureExec w T S memOK p steps c₀ c) (hRel : CfgLiftRel off steps c c₁)
    (hHalt : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post T₀ 0 0 0 c₁) :
    simulateQ (restrictAnsPred (spec := W) P)
        (Prod.map id proj8 <$> evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      simulateQ (restrictAnsPred (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) bs) := by
  have hBase := ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP T₀ (T - steps) 0 0 0 (by omega) hRel hHalt
  have hFuelEq : steps + (T - steps) = T := Nat.add_sub_cancel' (by omega)
  unfold evalRAMPhase ramRunPhase; rw [hLoad, hLoad₁]; dsimp only
  have hR := hProl.ramRunWithin (W := W) (fuel := T - steps); rw [hFuelEq] at hR
  rw [hR, map_bind, simulateQ_bind, simulateQ_bind]
  refine Eq.trans
    (b := (fun o => match o with | some pr => pr | none => ([], RAMSnapshot.empty r)) <$>
      ((fun o => o.map fun (out, c') => (out, proj8 ⟨c'.data, c'.touched⟩)) <$>
        simulateQ (restrictAnsPred (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T (T - steps) c))) ?_ ?_
  · rw [Functor.map_map, map_eq_bind_pure_comp]
    exact bind_congr fun o => by cases o <;> simp [simulateQ_pure, proj8_empty]
  · rw [hBase, Functor.map_map, map_eq_bind_pure_comp]
    exact bind_congr fun o => by cases o <;> simp [simulateQ_pure]

private theorem ramLoad_proj8 {r : ℕ} (w : ℕ) (snap : RAMSnapshot (r + 8)) (bs : List Bool) :
    ∀ c₀, ramLoad w (proj8 snap) bs = some c₀ →
      ∃ c, ramLoad w snap bs = some c ∧ CfgLiftRel 0 0 c c₀ := by
  intro c₀ hc₀; unfold ramLoad at hc₀ ⊢; dsimp only at hc₀ ⊢
  split_ifs at hc₀ with hFit; cases hc₀
  exact ⟨⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w bs).length + 1)⟩,
    by simp [hFit], rfl, rfl, rfl, rfl, rfl⟩

/-- Unified `PureExec` prologue + `shiftLift8` phase pack: produces `RAMPhaseHaltsFlat` (with
`RAMDataFits w` & `s7`), `RAMPhaseCanonQueriesWhere`, AND exact `restrictAnsPred P` `evalRAMPhase`
transport in a single call! -/
private theorem pureExec_shiftLift8_phase_pack {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off steps T₀ T Q₀ Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + steps ≤ T) (hQLe : Q₀ ≤ Q) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool} {c₀ cP : RAMCfg (r + 8)}
    (hLoad : ramLoad w snap bs = some c₀) (hProl : PureExec w T S memOK p steps c₀ cP)
    (hDF : RAMDataFits w cP.data)
    (hpcP : cP.pc = off) (htP : cP.time = steps) (hqP : cP.queries = 0)
    (hTchP : cP.touched = c₀.touched) (hProjP : proj8Data cP.data = proj8Data c₀.data)
    (hFlat4 : RAMPhaseHaltsFlat W w p₀ T₀ Q₀ S ansW memOK post (proj8 snap) bs)
    (hCan4 : RAMPhaseCanonQueriesWhere W w qBufOK p₀ T₀ ansW (proj8 snap) bs) :
    RAMPhaseHaltsFlat W w p T Q S ansW memOK
      (fun out sn tU qP qG wP =>
        tU ≤ T₀ + steps ∧ post out (proj8 sn) (tU - steps) qP qG wP ∧
        RAMDataFits w sn.data ∧ sn.data.regs s7 = cP.data.regs s7) snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBufOK p T ansW snap bs ∧
    ∀ (P : (q : W.Domain) → W.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt W ansW q a) →
      simulateQ (restrictAnsPred (spec := W) P)
        (Prod.map id proj8 <$> evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      simulateQ (restrictAnsPred (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) bs) := by
  obtain ⟨cSub, hLoadSub, hRunSub⟩ := hFlat4
  obtain ⟨c0', hLoad0', hRel0⟩ := ramLoad_proj8 w snap bs cSub hLoadSub
  have hEq : c0' = c₀ := Option.some.inj (hLoad0'.symm.trans hLoad); subst c0'
  have hC0F : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; exact ⟨rfl, rfl, rfl⟩
  have hRelP : CfgLiftRel off steps cP cSub :=
    ⟨by have := hRel0.1; omega, hProjP.trans hRel0.2.1,
      by have := hRel0.2.2.1; omega, by rw [hqP, ← hC0F.2.2]; exact hRel0.2.2.2.1,
      hTchP.trans hRel0.2.2.2.2⟩
  have hfEq : steps + (T - steps) = T := Nat.add_sub_cancel' (by omega)
  have hRunQ := ramRunHaltsFlat_mono_Q hQLe hRunSub
  have ⟨hRun8, hCan8⟩ := ramRunHaltsFlat_and_canon_shiftLift8 hSlice hT T₀ (T - steps) 0 0 0 (by omega)
    hRelP hDF hRunQ (hCan4 cSub hLoadSub)
  have hRFull := pureExec_ramRunHaltsFlat_fg hProl (by omega) hRun8
  rw [hfEq] at hRFull
  have hCFull := hProl.ramCanonQueriesWhere hCan8
  rw [hfEq] at hCFull
  refine ⟨⟨c₀, hLoad, hRFull⟩, fun c' hL' => by rw [hLoad] at hL'; cases hL'; exact hCFull,
    fun P hP => evalRAMPhase_shiftLift8_restrictAnsPred hSlice hT hP hLoad hLoadSub hProl hRelP hRunSub⟩

/-- Pure `liftRegs8` transfer preserving `RAMDataFits w` and `regs s7`. -/
theorem liftRegs8_phaseHaltsFlat_s7_ramDataFits {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p₀ : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    (hDF : RAMDataFits w snap.data)
    (hFlat : RAMPhaseHaltsFlat W w p₀ T Q S ansW memOK post (proj8 snap) bs)
    (hCan : RAMPhaseCanonQueriesWhere W w qBufOK p₀ T ansW (proj8 snap) bs) :
    RAMPhaseHaltsFlat W w (liftRegs8 p₀) T Q S ansW memOK
      (fun out snap' tU qP qG wP =>
        post out (proj8 snap') tU qP qG wP ∧ RAMDataFits w snap'.data ∧
        snap'.data.regs s7 = snap.data.regs s7) snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBufOK (liftRegs8 p₀) T ansW snap bs ∧
    ∀ (P : (q : W.Domain) → W.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt W ansW q a) →
      simulateQ (restrictAnsPred (spec := W) P)
        (Prod.map id proj8 <$>
          evalRAMPhase (spec := W) w RAMMacros.none (liftRegs8 p₀) T snap bs) =
      simulateQ (restrictAnsPred (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p₀ T (proj8 snap) bs) := by
  obtain ⟨c₁, hLoad₁, hRun₁⟩ := hFlat
  obtain ⟨c₀, hLoad₀, _⟩ := ramLoad_proj8 w snap bs c₁ hLoad₁
  have hC0 : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs s7 = snap.data.regs s7 := by
    unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; exact ⟨rfl, rfl, rfl, rfl⟩
  have hSlice : ∀ k < p₀.length, (liftRegs8 p₀)[k + 0]? = (p₀[k]?).map (shiftLiftInstr8 0) :=
    fun k hk => by simp [liftRegs8, shiftLift8, hk]
  obtain ⟨⟨c', hL', hR'⟩, hC', hE'⟩ := pureExec_shiftLift8_phase_pack (T := T) (Q := Q) hSlice (by omega) le_rfl hLoad₀
    (PureExec.refl c₀) (ramDataFits_ramLoad hDF hLoad₀) hC0.1 hC0.2.1 hC0.2.2.1 rfl rfl ⟨c₁, hLoad₁, hRun₁⟩ hCan
  exact ⟨⟨c', hL', ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨by simpa using h.2.1, h.2.2.1, h.2.2.2.trans hC0.2.2.2⟩) hR'⟩,
    hC', hE'⟩

private theorem evalRAMPhase_liftRegs8_restrictAnsPred {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p₀ : RAMProgram r} {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop} (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    (hFlat : RAMPhaseHaltsFlat W w p₀ T Q S ansW memOK post (proj8 snap) bs) :
    simulateQ (restrictAnsPred (spec := W) P)
      (Prod.map id proj8 <$> evalRAMPhase (spec := W) w RAMMacros.none (liftRegs8 p₀) T snap bs) =
    simulateQ (restrictAnsPred (spec := W) P)
      (evalRAMPhase (spec := W) w RAMMacros.none p₀ T (proj8 snap) bs) := by
  obtain ⟨c₁, hLoad₁, hRun₁⟩ := hFlat
  obtain ⟨c₀, hLoad₀, hRel⟩ := ramLoad_proj8 w snap bs c₁ hLoad₁
  exact evalRAMPhase_shiftLift8_restrictAnsPred (fun k hk => by simp [liftRegs8, shiftLift8, hk])
    (by omega) hP hLoad₀ hLoad₁ (PureExec.refl c₀) hRel hRun₁

/-- Strengthen `RAMPhaseHaltsStepAt` postcondition with its own `memOK`. -/
theorem ramPhaseHaltsStepAt_with_memOK {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt W w p T Q S ansW memOK post snap bs) :
    RAMPhaseHaltsStepAt W w p T Q S ansW memOK (fun out sn => post out sn ∧ memOK sn.touched) snap bs := by
  have go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt W w p T Q S ansW memOK post fuel c →
      ramRunHaltsAt W w p T Q S ansW memOK (fun out sn => post out sn ∧ memOK sn.touched) fuel c := by
    intro fuel; induction fuel with
    | zero => intro _ hf; exact False.elim hf
    | succ fuel ih =>
        intro c ⟨ht, hq, hs, hm, hPre, hNext⟩
        refine ⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩
        have hN := hNext st hst
        cases st with
        | fault => exact hN
        | next c' => exact ih c' hN
        | halt out c' => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2, hN.2.2.2.1⟩
  obtain ⟨c₀, hL, hR⟩ := h; exact ⟨c₀, hL, go T c₀ hR⟩

private theorem post_of_haltsFlat_evalRAMPhase {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop} (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hFlat : RAMPhaseHaltsFlat W w p T Q S ansW memOK post snap bs)
    {pr : List Bool × RAMSnapshot r}
    (hpr : pr ∈ support (simulateQ (restrictAnsPred (spec := W) P)
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs))) :
    ∃ tU qP qG wP, post pr.1 pr.2 tU qP qG wP := by
  have go : ∀ (fuel qP qG wP : ℕ) (c : RAMCfg r),
      ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c →
      ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunWithin (spec := W) w RAMMacros.none p T fuel c),
        ∃ out c' tU qP' qG' wP', o = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩ tU qP' qG' wP' := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ h; exact False.elim h
    | succ fuel ih =>
        intro qP qG wP c ⟨_, _, _, _, _, hNext⟩ o ho
        rw [ramRunWithin.eq_def] at ho; simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hst, hRest⟩ := ho; have hN := hNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
            exact ⟨out, c', c'.time, qP, qG, wP, hRest, hN.2.2.2.2⟩
        | next c' => exact ih _ _ _ c' hN o hRest
  obtain ⟨c₀, hLoad, hRun⟩ := hFlat
  have hprA := support_restrictAnsPred_mono hP _ pr hpr
  unfold evalRAMPhase ramRunPhase at hprA; rw [hLoad] at hprA
  simp only [simulateQ_bind, mem_support_bind_iff] at hprA
  obtain ⟨o, ho, hEq⟩ := hprA
  obtain ⟨out, c', tU, qP', qG', wP', rfl, hPost⟩ := go T 0 0 0 c₀ hRun o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hEq; subst hEq
  exact ⟨tU, qP', qG', wP', hPost⟩

end ExecHelpers

/-! ## §3. Amortized 5-Invariant `FlatCliSpec` Phase Pack (`hndlPrefixWrap_spec_parts`) -/

section SpecParts

private theorem invN_of_data_eq {S₀ : _root_.ReductionDsl.Sig}
    {w HB Δ Q k : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {σ : _root_.ReductionDsl.Ty S₀}
    {snap snap' : RAMSnapshot numRegs} {s : σ.denote}
    (hData : snap'.data = snap.data) (hInv : InvN w enc HB Δ Q σ k snap s) :
    InvN w enc HB Δ Q σ k snap' s :=
  ⟨hData ▸ hInv.1, hData ▸ hInv.2.1, hData ▸ hInv.2.2⟩

private theorem fin2_update_weighted_eq (rem w : Fin 2 → ℕ) (k : Fin 2) (hPos : 0 < rem k) :
    let rem' := Function.update rem k (rem k - 1)
    rem' 0 * w 0 + rem' 1 * w 1 + w k = rem 0 * w 0 + rem 1 * w 1 := by
  intro rem'
  fin_cases k
  · dsimp only [rem']; simp only [Fin.zero_eta, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hp : 0 < rem 0 := hPos; cases h : rem 0 with | zero => omega | succ m' => rw [h] at hp; simp [Nat.add_one_mul]; omega
  · dsimp only [rem']; simp only [Fin.mk_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hp : 0 < rem 1 := hPos; cases h : rem 1 with | zero => omega | succ m' => rw [h] at hp; simp [Nat.add_one_mul]; omega

private theorem fin2_update_weighted_le (rem w : Fin 2 → ℕ) (k : Fin 2) (hPos : 0 < rem k)
    {v : ℕ} (hv : v ≤ w k) :
    let rem' := Function.update rem k (rem k - 1)
    rem' 0 * w 0 + rem' 1 * w 1 + v ≤ rem 0 * w 0 + rem 1 * w 1 := by
  have := fin2_update_weighted_eq rem w k hPos; omega

private theorem fin2_le_max (f : Fin 2 → ℕ) (k : Fin 2) : f k ≤ max (f 0) (f 1) := by
  fin_cases k; exact le_max_left _ _; exact le_max_right _ _

section WrapInvs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
  {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
  {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
  {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}

/-- Remaining `MPrimGA` query-count obligation for `hndlWrapInvPre`. -/
@[expose] def hndlWrapQPreNeed
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  (fuel * max (pack.qPreM 0) (pack.qPreM 1) +
      max pack.qC (pack.qR + qTot * max (pack.qPostM 0) (pack.qPostM 1)) + pack.qF ≤ qPRem) ∨
  (rem 0 * max (pack.qPreM 0) (pack.qPostM 0) + rem 1 * max (pack.qPreM 1) (pack.qPostM 1) +
      max pack.qC pack.qR + pack.qF ≤ qPRem)

/-- Remaining `MPrimGA` query-count obligation for `hndlWrapInvPaused`. -/
@[expose] def hndlWrapQPauNeed
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  (pack.qR + qTot * max (pack.qPostM 0) (pack.qPostM 1) + pack.qF ≤ qPRem) ∨
  (rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 + pack.qR + pack.qF ≤ qPRem)

/-- Remaining `MPrimGA` query-count obligation for `hndlWrapInvPost`. -/
@[expose] def hndlWrapQPostNeed
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  (fuel * max (pack.qPostM 0) (pack.qPostM 1) + pack.qF ≤ qPRem) ∨
  (rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 + pack.qF ≤ qPRem)

/-- Per-kind wrapped step time ceiling for `hndlPrefixWrapTransducer`. -/
@[expose] def hndlWrapTKMax (ℓ qep w n : ℕ) (R : TwoStageRAMTransducer) (k : Fin 2) : ℕ :=
  max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w (sessionIOBound ℓ qep n) +
    (16 + hndlPrefixWrapDelta ℓ qep n)

/-- Honest/reachable snapshot state predicates (reused directly in `FlatModelNoAbortPred`!). -/
@[expose] def hndlWrapHPre
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (_rem : Fin 2 → ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧ RAMDataFits w snap_w.data ∧ snap_w.data.regs s7 = 0 ∧
  ∃ s, hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k fuel (proj12 snap_w) s ∧
    hndlPrefixReach1 S ℓ qep n b qStart qs k fuel s

@[expose] def hndlWrapHPaused
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (gq : (BhGA S ℓ).Domain) (_rem : Fin 2 → ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  (∃ sid, gq = .inl (.inr (.startDR sid))) ∧
  (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n ∧
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧ RAMDataFits w snap_w.data ∧ snap_w.data.regs s7 = 0 ∧
  ∃ pv s, hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq (proj12 snap_w) pv s ∧
    hndlPrefixReachP S ℓ qep n b qStart qs gq pv s

@[expose] def hndlWrapHPost
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (_rem : Fin 2 → ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧ RAMDataFits w snap_w.data ∧ snap_w.data.regs s7 ≤ 1 ∧
  ∃ s, hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k fuel (proj12 snap_w) s ∧
    hndlPrefixReach2 S ℓ qep n b qStart qs fuel s

/-- 5 amortized invariants `(InvPre, InvPaused, InvDone, InvPost, InvFin)` for `hndlPrefixWrapTransducer`. -/
@[expose] def hndlWrapInvPre
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  fuel ≤ qTot ∧ hndlWrapHPre pack fuel rem snap_w ∧
  rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
    R.tCD + (R.tRes + 16) + R.tFin + 9 * qPRem ≤ tRem ∧
  hndlWrapQPreNeed pack fuel rem qPRem ∧
  rem 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem 1 * max (pack.wPreM 1) (pack.wPostM 1) +
    max pack.wC pack.wR + pack.wF ≤ wPRem ∧ wPRem ≤ pack.W_R_exec

@[expose] def hndlWrapInvPaused
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (gq : (BhGA S ℓ).Domain) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  hndlWrapHPaused pack gq rem snap_w ∧
  rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
    (R.tRes + 16) + R.tFin + 9 * qPRem ≤ tRem ∧
  hndlWrapQPauNeed pack rem qPRem ∧
  rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 + pack.wR + pack.wF ≤ wPRem ∧
  wPRem ≤ pack.W_R_exec

@[expose] def hndlWrapInvDone
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧ RAMDataFits w snap_w.data ∧ snap_w.data.regs s7 = 0 ∧
  (∃ s, hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot (proj12 snap_w) s ∧
    hndlPrefixReach2 S ℓ qep n b qStart qs qTot s) ∧
  R.tFin ≤ tRem ∧ pack.qF ≤ qPRem ∧ pack.wF ≤ wPRem ∧ wPRem ≤ pack.W_R_exec

@[expose] def hndlWrapInvPost
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  fuel ≤ qTot ∧ hndlWrapHPost pack fuel rem snap_w ∧
  rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
    R.tFin + 9 * qPRem ≤ tRem ∧
  hndlWrapQPostNeed pack fuel rem qPRem ∧
  rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 + pack.wF ≤ wPRem ∧
  wPRem ≤ pack.W_R_exec

@[expose] def hndlWrapInvFin
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧ RAMDataFits w snap_w.data ∧ snap_w.data.regs s7 ≤ 1 ∧
  (∃ m ≤ qTot, ∃ s, hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap_w) s ∧
    hndlPrefixReach2 S ℓ qep n b qStart qs m s) ∧
  R.tFin ≤ tRem ∧ pack.qF ≤ qPRem ∧ pack.wF ≤ wPRem ∧ wPRem ≤ pack.W_R_exec

end WrapInvs

/-- Shared `.revealDhSecrets` core lift for both Stage-1 (`handlePreP`) and Stage-2 (`handlePostP`),
combining `liftRegs4`, `pureExec_shiftLift8_phase_pack`, and deterministic `evalRAMPhase` transport. -/
private theorem hndlPrefixWrap_revDh_finish {Pt : Type} [BitCodec Pt]
    {ℓ w off stepsP T0v Ts S_R : ℕ} {ansChal : (WrapW Pt ℓ).Domain → ℕ}
    {qBufOK : ℕ → List Bool → Prop} {invNext : RAMSnapshot numRegs → Prop}
    {prog : RAMProgram (numRegs + 4 + 8)} {revP : RAMProgram numRegs}
    {snap : RAMSnapshot (numRegs + 4 + 8)} {bs outBits : List Bool} {c₀ cP : RAMCfg (numRegs + 4 + 8)}
    (hSR_bank : S_R ≤ bankSz w)
    (hSlice : ∀ j < (liftRegs4 revP).length, prog[j + off]? = ((liftRegs4 revP)[j]?).map (shiftLiftInstr8 off))
    (hT : T0v + stepsP ≤ Ts)
    (hLoad0 : ramLoad w snap bs = some c₀)
    (eProl : PureExec w Ts (bankSz w) (fun s => ∀ x ∈ s, x < bankSz w) prog stepsP c₀ cP)
    (hDFP : RAMDataFits w cP.data)
    (hpcP : cP.pc = off) (htP : cP.time = stepsP) (hqP : cP.queries = 0)
    (hTchP : cP.touched = c₀.touched) (hProjP : proj8Data cP.data = proj8Data c₀.data)
    (hs7P : cP.data.regs s7 = snap.data.regs s7)
    (hEvalRev : ∃ snapRev,
      evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none revP T0v (proj12 snap) bs = pure (outBits, snapRev) ∧
      invNext snapRev ∧ ∀ a ∈ snapRev.touched, a < S_R)
    (hHaltRev : RAMPhaseHaltsStepAt (WrapW Pt ℓ) w revP T0v 0 S_R ansChal (fun t => ∀ a ∈ t, a < S_R)
      (fun o sn => o = outBits ∧ invNext sn ∧ ∀ a ∈ sn.touched, a < S_R) (proj12 snap) bs)
    (hCntRev : RAMPhaseMPrimCountAt (WrapW Pt ℓ) w revP T0v 0 ansChal (proj12 snap) bs)
    (hWdsRev : RAMPhaseMPrimWordsAt (WrapW Pt ℓ) w revP T0v 0 ansChal (proj12 snap) bs)
    (hCanRev : RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w qBufOK revP T0v ansChal (proj12 snap) bs) :
    RAMPhaseHaltsFlat (WrapW Pt ℓ) w prog Ts Ts (bankSz w) ansChal (fun s => ∀ x ∈ s, x < bankSz w)
      (fun out sn tU qP qG wP =>
        tU ≤ T0v + stepsP ∧ qP = 0 ∧ wP = 0 ∧
        ((∀ rl bs', qBufOK rl bs' → bs'.head? = some false) → qG = 0) ∧
        out = outBits ∧ invNext (proj12 sn) ∧ (∀ a ∈ sn.touched, a < S_R) ∧
        RAMDataFits w sn.data ∧ sn.data.regs s7 = snap.data.regs s7) snap bs ∧
    RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w qBufOK prog Ts ansChal snap bs ∧
    (∀ (P_hon : ∀ q : (WrapW Pt ℓ).Domain, (WrapW Pt ℓ).Range q → Prop),
      (∀ q a, P_hon q a → ShortAnsAt (WrapW Pt ℓ) ansChal q a) →
      ∃ snap',
        evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none prog Ts snap bs = pure (outBits, snap') ∧
        evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none revP T0v (proj12 snap) bs = pure (outBits, proj12 snap') ∧
        invNext (proj12 snap') ∧ (∀ a ∈ snap'.touched, a < S_R) ∧
        RAMDataFits w snap'.data ∧ snap'.data.regs s7 = snap.data.regs s7) := by
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := (proj8 snap : RAMSnapshot (numRegs + 4)))
    (ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hHaltRev) hCntRev hWdsRev hCanRev
  obtain ⟨⟨c', hL', hR'⟩, hCan8, hEq8⟩ := pureExec_shiftLift8_phase_pack hSlice hT (Nat.zero_le Ts)
    hLoad0 eProl hDFP hpcP htP hqP hTchP hProjP hFlat4 hCan4
  refine ⟨⟨c', hL', ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => by
      obtain ⟨htU, ⟨_, hqP0, hwP0, hqG0, hOutEq, hInvNext, hMemNext⟩, hDF', hs7'⟩ := h
      exact ⟨htU, Nat.le_zero.mp hqP0, Nat.le_zero.mp hwP0, hqG0, hOutEq, hInvNext, hMemNext, hDF', hs7'.trans hs7P⟩) hR'⟩,
    hCan8, fun P_hon hHonSub => ?_⟩
  obtain ⟨snapRev, hEvRev, hInvRev, hMemRev⟩ := hEvalRev
  have hEq12 : simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) (ShortAnsAt _ ansChal))
      (Prod.map id proj12 <$> evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none prog Ts snap bs) = pure (outBits, snapRev) := by
    have h12 := map_proj12_eq (r := numRegs) (restrictAnsPred (ShortAnsAt _ ansChal)) _ _
      (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none revP T0v (proj12 snap) bs)
      (hEq8 (ShortAnsAt _ ansChal) (fun _ _ h => h))
      (congrArg (simulateQ (restrictAnsPred (ShortAnsAt _ ansChal))) (evalRAMPhase_liftRegs4 w T0v revP (proj8 snap) bs))
    exact h12.trans (by rw [hEvRev, simulateQ_pure])
  obtain ⟨⟨out', snap'⟩, hEv', hProjEq⟩ := map_simulateQ_restrictAnsPred_eq_pure (Prod.map id proj12) _ _ hEq12
  simp only [Prod.map, id_eq] at hProjEq; rcases Prod.mk.inj hProjEq with ⟨rfl, hProjSnap⟩
  have hMem : (out', snap') ∈ support (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
      (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none prog Ts snap bs)) := by
    rw [hEv', simulateQ_pure, support_pure]; exact Set.mem_singleton _
  obtain ⟨_, _, _, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub ⟨c', hL', hR'⟩ hMem
  exact ⟨snap', hEv', hProjSnap.symm ▸ hEvRev, hProjSnap.symm ▸ hInvRev,
    fun a ha => hMemRev a (hProjSnap ▸ ha), hDF', hs7'.trans hs7P⟩

/-- Shared `liftRegs8 ∘ liftRegs4` honest-phase transport (`initP`, `chDoneP`, `finishP`). -/
private theorem liftRegs12_honest_pack {Pt : Type} [BitCodec Pt] {ℓ r w T Q qM wM S_R : ℕ} {p : RAMProgram r}
    {ansChal : (WrapW Pt ℓ).Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot (r + 4 + 8)} {bs : List Bool}
    {P_hon : ∀ q : (WrapW Pt ℓ).Domain, (WrapW Pt ℓ).Range q → Prop}
    (hSR_bank : S_R ≤ bankSz w) (hHonSub : ∀ q a, P_hon q a → ShortAnsAt (WrapW Pt ℓ) ansChal q a)
    (hH : RAMPhaseHaltsStepAt (WrapW Pt ℓ) w p T Q S_R ansChal (fun t => ∀ a ∈ t, a < S_R) post (proj12 snap) bs)
    (hCnt : RAMPhaseMPrimCountAt (WrapW Pt ℓ) w p T qM ansChal (proj12 snap) bs)
    (hWds : RAMPhaseMPrimWordsAt (WrapW Pt ℓ) w p T wM ansChal (proj12 snap) bs)
    (hCan : RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w qBufOK p T ansChal (proj12 snap) bs) :
    simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
      (Prod.map id proj12 <$> evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none (liftRegs8 (liftRegs4 p)) T snap bs) =
    simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
      (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none p T (proj12 snap) bs) ∧
    (RAMDataFits w snap.data →
      ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
        (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none (liftRegs8 (liftRegs4 p)) T snap bs)),
        RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = snap.data.regs s7) := by
  obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := proj8 snap)
    (ramPhaseHaltsStepAt_mono_S_mem hSR_bank (fun _ hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank) hH) hCnt hWds hCan
  exact ⟨map_proj12_eq (r := r) (restrictAnsPred P_hon) _ _ _ (evalRAMPhase_liftRegs8_restrictAnsPred hHonSub hFlat4)
      (congrArg (simulateQ (restrictAnsPred P_hon)) (evalRAMPhase_liftRegs4 w T p (proj8 snap) bs)),
    fun hDF pr hpr =>
      let ⟨hFlat8, _, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDF hFlat4 hCan4
      let ⟨_, _, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hpr; ⟨hDF', hs7'⟩⟩

/-- Shared `liftRegs8 ∘ liftRegs4` spec lift (`initP`, `chDoneP`, `finishP`). -/
private theorem liftRegs12_spec_pack {Pt : Type} [BitCodec Pt] {ℓ r w T Q qM wM S_R : ℕ} {p : RAMProgram r}
    {ansChal : (WrapW Pt ℓ).Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot (r + 4 + 8)} {bs : List Bool}
    (hSR_bank : S_R ≤ bankSz w) (hQLe : Q ≤ T) (hDF : RAMDataFits w snap.data)
    (hH : RAMPhaseHaltsStepAt (WrapW Pt ℓ) w p T Q S_R ansChal (fun t => ∀ a ∈ t, a < S_R) post (proj12 snap) bs)
    (hCnt : RAMPhaseMPrimCountAt (WrapW Pt ℓ) w p T qM ansChal (proj12 snap) bs)
    (hWds : RAMPhaseMPrimWordsAt (WrapW Pt ℓ) w p T wM ansChal (proj12 snap) bs)
    (hCan : RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w qBufOK p T ansChal (proj12 snap) bs) :
    RAMPhaseHaltsFlat (WrapW Pt ℓ) w (liftRegs8 (liftRegs4 p)) T T (bankSz w) ansChal (fun s => ∀ x ∈ s, x < bankSz w)
      (fun out sn tU qP qG wP =>
        (tU ≤ T ∧ qP ≤ qM ∧ wP ≤ wM ∧ ((∀ rl bs', qBufOK rl bs' → bs'.head? = some false) → qG = 0) ∧
          post out (proj12 sn) ∧ ∀ a ∈ sn.touched, a < S_R) ∧
        RAMDataFits w sn.data ∧ sn.data.regs s7 = snap.data.regs s7) snap bs ∧
    RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w qBufOK (liftRegs8 (liftRegs4 p)) T ansChal snap bs := by
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := proj8 snap)
    (ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)) hCnt hWds hCan
  obtain ⟨⟨c₀, hL, hRun⟩, hCan8, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDF hFlat4 hCan4
  exact ⟨⟨c₀, hL, ramRunHaltsFlat_mono_Q hQLe hRun⟩, hCan8⟩

/-- Shared input-loader witness for `handlePreP` and `handlePostP`. -/
private theorem hndlPrefixWrap_ramLoad_of_len {S : Setup} {ℓ qep w n S_R r : ℕ}
    (hWin : RAMWordWindow w) (hHB : sessionIOBound ℓ qep n + 756000016 ≤ S_R)
    (hFitsSR : Fits w S_R) (hSR_bank : S_R ≤ bankSz w)
    (snap : RAMSnapshot r) (gq : (BhGA S ℓ).Domain)
    (hMemSnap : ∀ a ∈ snap.touched, a < S_R)
    (hLen : (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n) :
    ∃ c₀ : RAMCfg r,
      ramLoad w snap (BitCodec.encode gq) = some c₀ ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      (∀ a ∈ c₀.touched, a < S_R) ∧ c₀.touched.card ≤ bankSz w ∧
      Fits w (sessionIOBound ℓ qep n) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hWfLe := wordsFor_le_self w (BitCodec.encode gq).length
  have hFitBs : Fits w (BitCodec.encode gq).length := lt_trans (by omega) hFitsSR
  have hLoadFit : Fits w (BitCodec.encode gq).length ∧ Fits w ((packBits w (BitCodec.encode gq)).length + 1) := by
    rw [packBits_length hw0]; exact ⟨hFitBs, lt_trans (by omega) hFitsSR⟩
  refine ⟨⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq))⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w (BitCodec.encode gq)).length + 1)⟩,
    by unfold ramLoad; dsimp only; simp only [hLoadFit, and_self, ↓reduceIte], rfl, rfl, rfl, ?_, ?_,
    lt_trans (by omega) hFitsSR⟩
  · intro a ha; simp only [Finset.mem_union, Finset.mem_range] at ha
    rcases ha with h1 | h2
    · exact hMemSnap a h1
    · rw [packBits_length hw0] at h2; omega
  · refine touched_card_le_of_lt (fun a ha => ?_) le_rfl
    simp only [Finset.mem_union, Finset.mem_range] at ha
    rcases ha with h1 | h2
    · exact lt_of_lt_of_le (hMemSnap a h1) hSR_bank
    · rw [packBits_length hw0] at h2; exact lt_of_lt_of_le (by omega) hSR_bank

/-- Shared non-`.revealDhSecrets` Stage-1 `handlePreP` wrapHaltCapByTag + prologue + `shiftLift8` pack. -/
private theorem hndlPrefixWrap_pre_nonRev_pack {Pt : Type} [BitCodec Pt] {S : Setup}
    {ℓ r qep w n T0v Ts Q qM wM S_R : ℕ} {p : RAMProgram r} {pW : RAMProgram (r + 4 + 8)}
    {post : List Bool → RAMSnapshot r → Prop}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hHB : sessionIOBound ℓ qep n + 756000016 ≤ S_R) (hFitsSR : Fits w S_R) (hSR_bank : S_R ≤ bankSz w)
    (hProlSlice : ∀ j < 12, pW[j]? = (hndlPrefixPrePrologue (r := r + 4) (12 + (wrapHaltCapByTag (2 ^ 17 + 1) (18 * ℓ + 2 ^ 26 + 1) p).length))[j]?)
    (hMidSlice : ∀ j < (wrapHaltCapByTag (2 ^ 17 + 1) (18 * ℓ + 2 ^ 26 + 1) p).length,
      pW[j + 12]? = ((wrapHaltCapByTag (2 ^ 17 + 1) (18 * ℓ + 2 ^ 26 + 1) p)[j]?).map (shiftLiftInstr8 12))
    (hStepEq : Ts = T0v + 32) (snap : RAMSnapshot (r + 4 + 8)) (gq : (BhGA S ℓ).Domain)
    (hMemSnap : ∀ a ∈ snap.touched, a < S_R)
    (hLen : (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n)
    (hDF : RAMDataFits w snap.data) (hNeRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hQLe : Q ≤ T0v)
    (hH : RAMPhaseHaltsStepAt (WrapW Pt ℓ) w p T0v Q S_R (WrapAns Pt ℓ qep n)
      (fun t => ∀ a ∈ t, a < S_R) post (proj12 snap) (BitCodec.encode gq))
    (hCnt : RAMPhaseMPrimCountAt (WrapW Pt ℓ) w p T0v qM (WrapAns Pt ℓ qep n) (proj12 snap) (BitCodec.encode gq))
    (hWds : RAMPhaseMPrimWordsAt (WrapW Pt ℓ) w p T0v wM (WrapAns Pt ℓ qep n) (proj12 snap) (BitCodec.encode gq))
    (hCan : RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w (flatPrefixQBufOK1 Pt ℓ)
      p T0v (WrapAns Pt ℓ qep n) (proj12 snap) (BitCodec.encode gq)) :
    let ansChal := WrapAns Pt ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    ∃ (bTag : Bool) (tl : List Bool),
      BitCodec.encode gq = bTag :: tl ∧
      bhAnsBudgetTight S ℓ gq ≤ (if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17) ∧
      RAMPhaseHaltsFlat (WrapW Pt ℓ) w pW Ts Ts (bankSz w) ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun out sn tU qP qG wP =>
          tU ≤ Ts ∧ qP ≤ qM ∧ wP ≤ wM ∧ qG = 0 ∧
          (out = [] ∨
            (out.length ≤ (if bTag then 18 * ℓ + 2 ^ 26 + 1 else 2 ^ 17 + 1) ∧
             post out (proj12 sn) ∧ (∀ a ∈ sn.touched, a < S_R))) ∧
          RAMDataFits w sn.data ∧ sn.data.regs s7 = snap.data.regs s7)
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        pW Ts ansChal snap (BitCodec.encode gq) ∧
      (∀ (P_hon : ∀ q : (WrapW Pt ℓ).Domain, (WrapW Pt ℓ).Range q → Prop),
        (∀ q a, P_hon q a → ShortAnsAt (WrapW Pt ℓ) ansChal q a) →
        (∀ pr ∈ support (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
            (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none p T0v (proj12 snap) (BitCodec.encode gq))),
          pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 + 1 else 2 ^ 17 + 1) →
        simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
          (Prod.map id proj12 <$> evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none pW Ts snap (BitCodec.encode gq)) =
        simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
          (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none p T0v (proj12 snap) (BitCodec.encode gq))) := by
  intro ansChal nIO
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  obtain ⟨c₀, hLoad0, _, _, _, hC0Mem, hCard0, _⟩ :=
    hndlPrefixWrap_ramLoad_of_len hWin hHB hFitsSR hSR_bank snap gq hMemSnap hLen
  obtain ⟨stepsP, cP, hStepsP, eProl, hpcP, hTimeP, hQP, hTchP, hProjP, hs7P, hDFP⟩ :=
    hndlPrefixPrePrologue_dispatch (S := S) (ℓ := ℓ) (T := Ts) (S_mem := bankSz w)
      (memOK := fun s => ∀ x ∈ s, x < bankSz w) hWin.1 hProlSlice hLoad0 hDF (by omega) hCard0 (hMemImp _ hC0Mem)
  have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)
  obtain ⟨bTag, tl, hEncEq, hTightLe, _⟩ := bhGA_encode_cons S ℓ gq
  obtain ⟨hFlat4, hCan4, hEq4⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
    (snap_w := (proj8 snap : RAMSnapshot (r + 4))) (cap0 := 2 ^ 17 + 1) (cap1 := 18 * ℓ + 2 ^ 26 + 1)
    (le_trans (by decide) hWin.1) (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by omega) hPow64)
    hQLe (hEncEq ▸ hH') (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
  rw [← hEncEq] at hFlat4 hCan4
  have hIsRevF : isRevDhBh gq = false := by
    cases hR : isRevDhBh gq with | false => rfl | true => exact absurd ((isRevDhBh_eq_true_iff gq).mp hR) hNeRev
  obtain ⟨⟨c', hL', hR'⟩, hCan8, hEq8⟩ := pureExec_shiftLift8_phase_pack (Q := Ts) hMidSlice (by omega)
    (by omega) hLoad0 eProl hDFP (by simpa [hIsRevF] using hpcP) hTimeP hQP hTchP hProjP hFlat4 hCan4
  refine ⟨bTag, tl, hEncEq, hTightLe,
    ⟨c', hL', ramRunHaltsFlat_mono (fun _ _ _ _ _ _ ⟨htU, ⟨_, hqP, hwP, hqG, hOut⟩, hDF', hs7'⟩ =>
      ⟨by omega, hqP, hwP, hqG (by rintro _ _ ⟨_, rfl⟩; rfl), hOut, hDF', hs7'.trans hs7P⟩) hR'⟩,
    ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO false) hCan8,
    fun P_hon hHonSub hLenOK => ?_⟩
  have hEq4' := hEq4 P_hon hHonSub (by rw [← hEncEq]; exact hLenOK); rw [← hEncEq] at hEq4'
  exact map_proj12_eq (r := r) (restrictAnsPred P_hon) _ _ _ (hEq8 P_hon hHonSub) hEq4'

/-- Shared non-`.revealDhSecrets` `Rw0.handlePostP` wrapHaltCapByTag + 10×-fuel setup. -/
private theorem hndlPrefixWrap_post_nonRev_pack {Pt : Type} [BitCodec Pt] {S : Setup}
    {ℓ r qep w n T0v Tstep Q qM wM S_R : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hSR_bank : S_R ≤ bankSz w)
    (hStepTenLe : 10 * (T0v + 16) + sessionIOBound ℓ qep n + 120 ≤ Tstep)
    (snap : RAMSnapshot (r + 4 + 8)) (gq : (BhGA S ℓ).Domain)
    (hQLe : Q ≤ T0v)
    (hH : RAMPhaseHaltsStepAt (WrapW Pt ℓ) w p T0v Q S_R (WrapAns Pt ℓ qep n)
      (fun t => ∀ a ∈ t, a < S_R) post (proj12 snap) (BitCodec.encode gq))
    (hCnt : RAMPhaseMPrimCountAt (WrapW Pt ℓ) w p T0v qM (WrapAns Pt ℓ qep n) (proj12 snap) (BitCodec.encode gq))
    (hWds : RAMPhaseMPrimWordsAt (WrapW Pt ℓ) w p T0v wM (WrapAns Pt ℓ qep n) (proj12 snap) (BitCodec.encode gq))
    (hCan : RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ (sessionIOBound ℓ qep n))
      p T0v (WrapAns Pt ℓ qep n) (proj12 snap) (BitCodec.encode gq)) :
    let ansChal := WrapAns Pt ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let p4 := wrapHaltCapByTag (2 ^ 17) (18 * ℓ + 2 ^ 26) p
    ∃ (bTag : Bool) (tl : List Bool),
      BitCodec.encode gq = bTag :: tl ∧
      bhAnsBudgetTight S ℓ gq ≤ (if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17) ∧
      (¬isBhDlOrIj gq → bhAnsBudgetTight S ℓ gq = if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17) ∧
      RAMPhaseHaltsFlat (WrapW Pt ℓ) w p4 (T0v + 16) Tstep (bankSz w) ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun out snap' tU qP _ wP =>
          tU ≤ T0v + 16 ∧ qP ≤ qM ∧ wP ≤ wM ∧
          (out = [] ∨
            (out.length ≤ (if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17) ∧
             post out (proj4 snap') ∧ (∀ a ∈ snap'.touched, a < S_R))))
        (proj8 snap) (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO) p4 (T0v + 16) ansChal
        (proj8 snap) (BitCodec.encode gq) ∧
      (∀ (P_hon : ∀ q : (WrapW Pt ℓ).Domain, (WrapW Pt ℓ).Range q → Prop),
        (∀ q a, P_hon q a → ShortAnsAt (WrapW Pt ℓ) ansChal q a) →
        (∀ pr ∈ support (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
            (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none p T0v (proj12 snap) (BitCodec.encode gq))),
          pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17) →
        simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
          (Prod.map id (proj4 (r := r)) <$>
            evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none p4 (T0v + 16) (proj8 snap) (BitCodec.encode gq)) =
        simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
          (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none p T0v (proj12 snap) (BitCodec.encode gq))) := by
  intro ansChal nIO p4
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)
  obtain ⟨bTag, tl, hEncEq, hTightLe, hTightEq_notDl⟩ := bhGA_encode_cons S ℓ gq
  obtain ⟨⟨c₀, hL₀, hR₀⟩, hCan4, hEq4⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
    (snap_w := (proj8 snap : RAMSnapshot (r + 4))) (cap0 := 2 ^ 17) (cap1 := 18 * ℓ + 2 ^ 26)
    (le_trans (by decide) hWin.1) (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by omega) hPow64)
    hQLe (hEncEq ▸ hH') (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
  rw [← hEncEq] at hL₀ hCan4
  refine ⟨bTag, tl, hEncEq, hTightLe, hTightEq_notDl,
    ⟨c₀, hL₀, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ ⟨htU, hqP, hwP, _, hOut⟩ => ⟨htU, hqP, hwP, hOut⟩)
      (ramRunHaltsFlat_mono_Q (Q₂ := Tstep) (by omega) hR₀)⟩,
    hCan4, fun P_hon hHonSub hLenOK => ?_⟩
  have hEq4' := hEq4 P_hon hHonSub (by rw [← hEncEq]; exact hLenOK); rwa [← hEncEq] at hEq4'

section WrapSharedPacks

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
  {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
  {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
  {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}

/-- Slice helpers for `hndlPrefixWrapTransducer.handlePreP` and `handlePostP`. -/
private theorem hndlPrefixWrap_slices
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let Rw0 := wrapHaltCap2 ℓ R
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let nIO := sessionIOBound ℓ qep n
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
    let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
    (∀ j < 12, Rw.handlePreP[j]? = (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))[j]?) ∧
    (∀ j < Rw0.handlePreP.length, Rw.handlePreP[j + 12]? = (Rw0.handlePreP[j]?).map (shiftLiftInstr8 12)) ∧
    (∀ j < preRev.length, Rw.handlePreP[j + (12 + Rw0.handlePreP.length)]? =
      (preRev[j]?).map (shiftLiftInstr8 (12 + Rw0.handlePreP.length))) ∧
    (∀ j < 13, Rw.handlePostP[j]? = (hndlPrefixPostPrologue (r := Rw0.r) (13 + Rw0.handlePostP.length))[j]?) ∧
    (∀ j < postRev.length, Rw.handlePostP[j + (13 + Rw0.handlePostP.length)]? =
      (postRev[j]?).map (shiftLiftInstr8 (13 + Rw0.handlePostP.length))) := by
  intro R Rw0 Rw nIO nDh preRev postRev
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j _ => ?_,
    fun j hj => wrapSessFsGuardProg_getElem?_prol Rw0.handlePostP postRev hj,
    fun j hj => (wrapSessFsGuardProg_getElem?_rev (w := w) Rw0.handlePostP postRev hj).trans List.getElem?_map⟩
  · exact list_getElem?_append3_left (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
      (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev)
      j (by rw [hndlPrefixPrePrologue_length]; exact hj)
  · have hG := list_getElem?_append3_mid (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
      (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev)
      j (by rw [shiftLift8_length]; exact hj)
    rw [hndlPrefixPrePrologue_length] at hG; exact hG.trans List.getElem?_map
  · have hG := list_getElem?_append3_right (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
      (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev) j
    rw [hndlPrefixPrePrologue_length, shiftLift8_length] at hG; exact hG.trans List.getElem?_map

/-- Unified `.revealDhSecrets` Stage-1/Stage-2 transfer pack (`isPost = false` for `handlePreP`,
`isPost = true` for `handlePostP`), parameterized generically over `prog`, `off`, `T0v`, `Ts`. -/
private theorem hndlPrefixWrap_revDh_pack (isPost : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    {prog : RAMProgram (numRegs + 4 + 8)} {off T0v Ts : ℕ}
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (WrapW Pt ℓ) (WrapAns Pt ℓ qep n))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (hProlSlice : if isPost then
        (∀ j < 13, prog[j]? = (hndlPrefixPostPrologue (r := numRegs + 4) off)[j]?)
      else (∀ j < 12, prog[j]? = (hndlPrefixPrePrologue (r := numRegs + 4) off)[j]?))
    (hRevSlice : ∀ j < (liftRegs4 (if isPost then
          revDhPostProg S ℓ w Pt (compNatFB (sessionIOBound ℓ qep n)) (min (min b.q_on b.q_total) S.N_dh)
        else revDhPreProg S ℓ w Pt (compNatFB (sessionIOBound ℓ qep n)) (min (min b.q_on b.q_total) S.N_dh))).length,
      prog[j + off]? = ((liftRegs4 (if isPost then
          revDhPostProg S ℓ w Pt (compNatFB (sessionIOBound ℓ qep n)) (min (min b.q_on b.q_total) S.N_dh)
        else revDhPreProg S ℓ w Pt (compNatFB (sessionIOBound ℓ qep n)) (min (min b.q_on b.q_total) S.N_dh)))[j]?).map
        (shiftLiftInstr8 off))
    (hFuel0_ge : 120 * sessionIOBound ℓ qep n + 10000000 ≤ T0v) (hStepLe : T0v + 13 ≤ Ts)
    (m : ℕ) (snap : RAMSnapshot (numRegs + 4 + 8)) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hInv : if isPost then hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) (proj12 snap) s
            else hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) (proj12 snap) s)
    (hReach : if isPost then hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s
              else hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s)
    (hMemSnap : ∀ a ∈ snap.touched, a < pack.S_R)
    (hLen : (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n)
    (hDF : RAMDataFits w snap.data) :
    let ws := prefixWire S ℓ Pt
    let nIO := sessionIOBound ℓ qep n
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let revP := if isPost then revDhPostProg S ℓ w Pt (compNatFB nIO) nDh
                else revDhPreProg S ℓ w Pt (compNatFB nIO) nDh
    let ansChal := WrapAns Pt ℓ qep n
    let respBits := @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
      (extractDhSecretsResp S ℓ Pt nDh s)
    let outBits := if isPost then respBits else false :: respBits
    let invNext (sn : RAMSnapshot numRegs) : Prop :=
      if isPost then hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m sn s
      else hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m sn s
    respBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) ∧
    BitCodec.encode (⟨.inl (.inl .revealDhSecrets), ws.game.decR (.inl (.inl .revealDhSecrets)) respBits⟩ :
        Σ q', (BhGA S ℓ).Range q') =
      BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) ++ respBits ∧
    RAMPhaseHaltsFlat (WrapW Pt ℓ) w prog Ts Ts (bankSz w) ansChal (fun s => ∀ x ∈ s, x < bankSz w)
      (fun out sn tU qP qG wP =>
        tU ≤ T0v + 13 ∧ qP = 0 ∧ wP = 0 ∧ (isPost = false → qG = 0) ∧ out = outBits ∧
        invNext (proj12 sn) ∧ (∀ a ∈ sn.touched, a < pack.S_R) ∧
        RAMDataFits w sn.data ∧ sn.data.regs s7 = snap.data.regs s7)
      snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) ∧
    RAMPhaseCanonQueriesWhere (WrapW Pt ℓ) w (flatR2QBufOK Pt ℓ nIO (fun _ => True) isPost)
      prog Ts ansChal snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) ∧
    (∀ (P_hon : ∀ q : (WrapW Pt ℓ).Domain, (WrapW Pt ℓ).Range q → Prop),
      (∀ q a, P_hon q a → ShortAnsAt (WrapW Pt ℓ) ansChal q a) →
      ∃ snap',
        evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none prog Ts snap
          (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) = pure (outBits, snap') ∧
        evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none revP T0v (proj12 snap)
          (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) = pure (outBits, proj12 snap') ∧
        invNext (proj12 snap') ∧ (∀ a ∈ snap'.touched, a < pack.S_R) ∧
        RAMDataFits w snap'.data ∧ snap'.data.regs s7 = snap.data.regs s7) := by
  intro ws nIO nDh revP ansChal respBits outBits invNext
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by unfold LayoutOK compNatFB compNatHB; omega
  obtain ⟨c₀, hLoad0, _, _, _, hC0Mem, hCard0, hFitNIO⟩ :=
    hndlPrefixWrap_ramLoad_of_len hWin pack.hHB_le pack.hFitsSR hSR_bank snap (.inl (.inl .revealDhSecrets)) hMemSnap hLen
  cases isPost
  · simp only [Bool.false_eq_true, ↓reduceIte] at hProlSlice hRevSlice hInv hReach
    dsimp only [revP, outBits, invNext, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨stepsP, cP, hStepsP, eProl, hpcP, hTimeP, hQP, hTchP, hProjP, hs7P, hDFP⟩ :=
      hndlPrefixPrePrologue_dispatch (S := S) (ℓ := ℓ) (T := Ts) (S_mem := bankSz w)
        (memOK := fun s => ∀ x ∈ s, x < bankSz w) hWin.1 hProlSlice hLoad0 hDF (by omega) hCard0 (hMemImp _ hC0Mem)
    have hInvN : InvN w (aEnc ℓ Pt) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
        (qTot + qTot + 1) (PrefixExecSigmaTy S ℓ Pt) ((m + qTot + 1) + 1) (proj12 snap) s :=
      (show (m + 1) + (qTot + 1) = (m + qTot + 1) + 1 by omega) ▸ hInv
    have hSpec := revDhPreProg_spec (WrapW Pt ℓ) hWin b qStart nIO (compNatFB nIO) (compNatHB nIO)
      (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k) (qTot + qTot + 1) pack.S_R T0v ansChal hNE (by omega)
      hInvN hReach.2 hMemSnap (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR hnDhIO pack.hDelta_ge pack.hHmax_le hFuel0_ge
    obtain ⟨⟨c', hL', hR'⟩, hCan, hEv⟩ := hndlPrefixWrap_revDh_finish (ansChal := ansChal) hSR_bank hRevSlice
      (by omega) hLoad0 eProl hDFP (by simpa [(isRevDhBh_eq_true_iff _).mpr rfl] using hpcP) hTimeP hQP hTchP hProjP hs7P
      hSpec.2.2.2.1 hSpec.2.2.2.2.1 hSpec.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.1
      (hSpec.2.2.2.2.2.2.2 (flatR2QBufOK Pt ℓ nIO (fun _ => True) false))
    exact ⟨hSpec.1, by rw [bhGA_encode_sigma_eq S ℓ _ _]; dsimp only [ws, prefixWire, nDh, respBits]; rw [hSpec.2.1],
      ⟨c', hL', ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨by omega, h.2.1, h.2.2.1,
        fun _ => h.2.2.2.1 (by rintro _ _ (⟨_, rfl⟩ | h2); rfl; cases h2.1), h.2.2.2.2⟩) hR'⟩, hCan, hEv⟩
  · simp only [↓reduceIte] at hProlSlice hRevSlice hInv hReach
    dsimp only [revP, outBits, invNext, ↓reduceIte]
    obtain ⟨stepsP, cP, hStepsP, eProl, hpcP, hTimeP, hQP, hTchP, hProjP, _, hs7P, hDFP⟩ :=
      hndlPrefixPostPrologue_dispatch (S := S) (ℓ := ℓ) (T := Ts) (S_mem := bankSz w)
        (memOK := fun s => ∀ x ∈ s, x < bankSz w) hWin.1 hProlSlice hLoad0 hDF (by omega) hCard0 (hMemImp _ hC0Mem)
    have hSpec := revDhPostProg_spec (WrapW Pt ℓ) hWin b qStart nIO (compNatFB nIO) (compNatHB nIO)
      (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k) (qTot + qTot + 1) pack.S_R T0v ansChal hNE (by omega)
      hInv hReach.2 hMemSnap (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR hnDhIO pack.hDelta_ge pack.hHmax_le hFuel0_ge
    obtain ⟨⟨c', hL', hR'⟩, hCan, hEv⟩ := hndlPrefixWrap_revDh_finish (ansChal := ansChal) hSR_bank hRevSlice
      (by omega) hLoad0 eProl hDFP (by simpa [(isRevDhBh_eq_true_iff _).mpr rfl] using hpcP) hTimeP hQP hTchP hProjP hs7P
      hSpec.2.2.2.1 hSpec.2.2.2.2.1 hSpec.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.1
      (hSpec.2.2.2.2.2.2.2 (flatR2QBufOK Pt ℓ nIO (fun _ => True) true))
    exact ⟨hSpec.1, by rw [bhGA_encode_sigma_eq S ℓ _ _]; dsimp only [ws, prefixWire, nDh, respBits]; rw [hSpec.2.1],
      ⟨c', hL', ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨by omega, h.2.1, h.2.2.1,
        fun hf => absurd hf (by decide), h.2.2.2.2⟩) hR'⟩, hCan, hEv⟩

end WrapSharedPacks

/-- **Unified 6-Phase `RAMPhaseHaltsFlat` + `RAMPhaseCanonQueriesWhere` Builder** for
`Rw_hndl := hndlPrefixWrapTransducer ...` at `ansG1 := hndlBhAnsBudget S ℓ b qStart` and
`qPredSess := fun _ => True`. -/
theorem hndlPrefixWrap_spec_parts {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let Q_R := 2 * CryptoVerification.E2E.Abstract.modelStepCostMin S ℓ qep b qStart qs
    let T_R_tot := pack.T_split + 9 * Q_R + (16 + hndlPrefixWrapDelta ℓ qep n) * (counts 0 + counts 1 + 1)
    let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let nChMax := 18 * ℓ + 2 ^ 26
    (RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.initP Rw.tInit Rw.tInit (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ snap₀ tU qP qG wP =>
          qG = 0 ∧ tU ≤ T_R_tot ∧ qP ≤ Q_R ∧ wP ≤ pack.W_R_exec ∧
          hndlWrapInvPre pack qTot counts (T_R_tot - tU) (Q_R - qP) (pack.W_R_exec - wP) snap₀)
        (RAMSnapshot.empty Rw.r) [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.initP Rw.tInit ansChal (RAMSnapshot.empty Rw.r) []) ∧
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (gq : (BhGA S ℓ).Domain),
      hndlWrapInvPre pack (fuel + 1) rem tRem qPRem wPRem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tStep := stepFuel w Rw.tPre Rw.tPreK ws.game gq
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePreP tStep tStep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun outBits snap' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          match outBits with
          | true :: chBits =>
              chBits.length ≤ nChMax ∧
              (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
              hndlWrapInvPaused pack gq rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | false :: respBits =>
              respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
                BitCodec.encode gq ++ respBits ∧
              hndlWrapInvPre pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | [] => True)
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.handlePreP tStep ansChal snap (BitCodec.encode gq)) ∧
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (bOut : Bool),
      hndlWrapInvPre pack fuel rem tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.chDoneP Rw.tCD Rw.tCD (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun chBits snap' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
          hndlWrapInvDone pack (tRem - tU) (qPRem - qP) (wPRem - wP) snap')
        snap [bOut] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.chDoneP Rw.tCD ansChal snap [bOut]) ∧
    (∀ (gq : (BhGA S ℓ).Domain) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r),
      hndlWrapInvPaused pack gq rem tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.resumeP Rw.tRes Rw.tRes (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' tU qP _ wP =>
          tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (respBits = [] ∨
            (respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
             BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
               BitCodec.encode gq ++ respBits ∧
             hndlWrapInvPost pack qTot rem (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
        snap [flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.resumeP Rw.tRes ansChal snap [flip]) ∧
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (gq : (BhGA S ℓ).Domain),
      hndlWrapInvPost pack (fuel + 1) rem tRem qPRem wPRem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tStep := stepFuel w Rw.tPost Rw.tPostK ws.game gq
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePostP tStep tStep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' tU qP _ wP =>
          tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (respBits = [] ∨
            (respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
             BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
               BitCodec.encode gq ++ respBits ∧
             hndlWrapInvPost pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.handlePostP tStep ansChal snap (BitCodec.encode gq)) ∧
    (∀ (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r) (bOut : Bool),
      hndlWrapInvFin pack tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.finishP Rw.tFin Rw.tFin (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
        snap [bOut, flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.finishP Rw.tFin ansChal snap [bOut, flip]) := by
  intro Rw ws qDR qTot counts nIO nAns Q_R T_R_tot ansChal nChMax
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nDh := min (min b.q_on b.q_total) S.N_dh
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hnAns1 : 1 ≤ nAns := by dsimp only [nAns]; unfold sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → (∀ x ∈ s₂, x < bankSz w) → (∀ x ∈ s₁, x < bankSz w) :=
    fun _ _ hsub hs x hx => hs x (hsub hx)
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by unfold LayoutOK compNatFB compNatHB; omega
  have hSlices := hndlPrefixWrap_slices S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Phase 1: `initP`
    let Δp := hndlPrefixWrapDelta ℓ qep n
    have hSumT : R.tInit + R.tCD + (R.tRes + 16) + R.tFin + 9 * Q_R +
        counts 0 * hndlWrapTKMax ℓ qep w n R 0 + counts 1 * hndlWrapTKMax ℓ qep w n R 1 ≤ T_R_tot := by
      have hKB' := pack.hKB2.2.2; rw [Fin.sum_univ_two] at hKB'
      dsimp only [hndlWrapTKMax, T_R_tot]; simp only [Fin.val_zero, Fin.val_one] at hKB' ⊢
      change R.tInit + R.tCD + R.tRes + R.tFin +
        (counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO) +
          counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO)) ≤ pack.T_split at hKB'
      change R.tInit + R.tCD + (R.tRes + 16) + R.tFin + 9 * Q_R +
        counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO + (16 + Δp)) +
        counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO + (16 + Δp)) ≤
        pack.T_split + 9 * Q_R + (16 + Δp) * (counts 0 + counts 1 + 1)
      have h0 : counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO + (16 + Δp)) =
          counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO) + (16 + Δp) * counts 0 := by ring
      have h1 : counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO + (16 + Δp)) =
          counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO) + (16 + Δp) * counts 1 := by ring
      have h2 : (16 + Δp) * (counts 0 + counts 1 + 1) = (16 + Δp) * counts 0 + (16 + Δp) * counts 1 + (16 + Δp) := by ring
      rw [h0, h1, h2]; clear * - hKB'; omega
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hInit
    obtain ⟨⟨c₀, hL, hRun⟩, hCan8⟩ := liftRegs12_spec_pack (r := R.r) (snap := RAMSnapshot.empty (R.r + 4 + 8)) hSR_bank hQLe ramDataFits_empty hH hCnt hWds hCan
    refine ⟨⟨c₀, hL, ramRunHaltsFlat_mono (fun _ _ tU qP qG wP h => ?_) hRun⟩,
      ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO false) hCan8⟩
    obtain ⟨⟨htU, hqP, hwP, hqG, ⟨s₀, hI1, hR1⟩, hMem'⟩, hDF', hs7'⟩ := h
    have hQPre : qP ≤ Q_R ∧ hndlWrapQPreNeed pack qTot counts (Q_R - qP) := by
      unfold hndlWrapQPreNeed; dsimp only [Q_R, qTot, qDR, counts]
      rcases pack.hQSum with hU | hK
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    have hWSum := pack.hWSum; dsimp only [counts, qDR] at hWSum
    dsimp only [R, counts, T_R_tot, qTot, qDR] at hSumT htU ⊢
    exact ⟨hqG (by rintro _ _ ⟨_, rfl⟩; rfl), by omega, hQPre.1, by omega, le_rfl,
      ⟨hMem', hDF', hs7', s₀, hI1, hR1⟩, by omega, hQPre.2, by omega, by omega⟩
  · -- Phase 2: `handlePreP`
    intro fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen rem' tStep
    obtain ⟨hFuelLe, ⟨hMemSnap, hDFSnap, hs7Snap, s, hI1, hR1⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    have hStepEq : tStep = stepFuel w R.tPre R.tPreK ws.game gq + 32 :=
      (hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq).1
    have hStepLe : tStep ≤ hndlWrapTKMax ℓ qep w n R (bhQueryKind gq) := by
      rw [hStepEq]
      have h1 := stepFuel_le_kindMax (w := w) (nIO := nIO) (tMax := R.tPre) (game := ws.game)
        pack.hKB2.1 (k := bhQueryKind gq) rfl hLen
      dsimp only [R, nIO, hndlWrapTKMax, hndlPrefixWrapDelta] at h1 ⊢; clear * - h1; omega
    have hRemUpd := fin2_update_weighted_eq rem (hndlWrapTKMax ℓ qep w n R) (bhQueryKind gq) hRemPos
    have hWUpd := fin2_update_weighted_le rem (fun i => max (pack.wPreM i) (pack.wPostM i))
      (bhQueryKind gq) hRemPos (le_max_left _ _)
    have hWPostLe : rem' 0 * pack.wPostM 0 + rem' 1 * pack.wPostM 1 ≤
        rem' 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem' 1 * max (pack.wPreM 1) (pack.wPostM 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _)) (Nat.mul_le_mul_left _ (le_max_right _ _))
    have hQPreUpd : ∀ qP ≤ pack.qPreM (bhQueryKind gq),
        qP ≤ qPRem ∧ hndlWrapQPreNeed pack fuel rem' (qPRem - qP) ∧ hndlWrapQPauNeed pack rem' (qPRem - qP) := by
      intro qP hqP; dsimp only [hndlWrapQPreNeed, hndlWrapQPauNeed, rem'] at hQRem ⊢
      rcases hQRem with hU | hK
      · have hStepQ := fin2_le_max pack.qPreM (bhQueryKind gq)
        generalize max (pack.qPreM 0) (pack.qPreM 1) = M at hU hStepQ ⊢
        have := Nat.add_one_mul fuel M; exact ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
      · have hRemQ := fin2_update_weighted_le rem (fun i => max (pack.qPreM i) (pack.qPostM i))
          (bhQueryKind gq) hRemPos (le_max_left _ _)
        have hPostLe : rem' 0 * pack.qPostM 0 + rem' 1 * pack.qPostM 1 ≤
            rem' 0 * max (pack.qPreM 0) (pack.qPostM 0) + rem' 1 * max (pack.qPreM 1) (pack.qPostM 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _)) (Nat.mul_le_mul_left _ (le_max_right _ _))
        dsimp only [rem'] at hPostLe; exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
    dsimp only [tStep] at hStepEq hStepLe ⊢
    generalize stepFuel w Rw.tPre Rw.tPreK ws.game gq = Tstep at hStepEq hStepLe ⊢
    by_cases hRev : gq = .inl (.inl .revealDhSecrets)
    · subst hRev
      have hFuel0 : 120 * nIO + 10000000 ≤ stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) := pack.hFuelA1_ge
      generalize stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) = T0 at hStepEq hFuel0
      obtain ⟨hLenR, hSig, ⟨c', hL', hR'⟩, hCan8, _⟩ :=
        hndlPrefixWrap_revDh_pack false pack (T0v := T0) (Ts := Tstep)
          hSR_bank hNE hnDhIO hSlices.1 hSlices.2.2.1 hFuel0 (by omega)
          fuel snap s (by omega) hI1 hR1 hMemSnap hLen hDFSnap
      refine ⟨⟨c', hL', ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hR'⟩, hCan8⟩
      obtain ⟨htU, hqP0, hwP0, hqG0, hOutEq, hInvNext, hMemNext, hDF', hs7'⟩ := h
      have hQU := hQPreUpd 0 (Nat.zero_le _); subst hOutEq
      dsimp only [R, rem'] at hStepEq hTRem hStepLe hRemUpd hWUpd hWPostLe htU ⊢
      exact ⟨hqG0 rfl, by omega, by omega, by omega, hLenR, hSig, by omega,
        ⟨hMemNext, hDF', hs7'.trans hs7Snap, s, hInvNext, hndlPrefixReach1_step_down hR1⟩,
        by omega, hqP0 ▸ hQU.2.1, by omega, by omega⟩
    · obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPre fuel (proj12 snap) s gq (by omega) hI1 hR1 hMemSnap hLen
      generalize stepFuel w R.tPre R.tPreK ws.game gq = T0 at hStepEq hQLe hH hCnt hWds hCan
      obtain ⟨bTag, _, _, _, ⟨c', hL', hR'⟩, hCan8, _⟩ :=
        hndlPrefixWrap_pre_nonRev_pack hWin hℓ pack.hHB_le pack.hFitsSR hSR_bank hSlices.1 hSlices.2.1 hStepEq
          snap gq hMemSnap hLen hDFSnap hRev hQLe hH hCnt hWds hCan
      refine ⟨⟨c', hL', ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hR'⟩, hCan8⟩
      obtain ⟨htU_step, hqP, hwP, hqG0, hOut, hDF', hs7'⟩ := h
      have hQU := hQPreUpd qP hqP
      dsimp only [R, rem'] at hTRem hStepLe hRemUpd hWUpd hWPostLe ⊢
      refine ⟨hqG0, by omega, hQU.1, by omega, ?_⟩
      rcases hOut with rfl | ⟨hOutLen, hPost, hMem'⟩
      · trivial
      · cases out with
        | nil => trivial
        | cons bOut tlOut =>
            cases bOut with
            | true =>
                simp only [List.length_cons] at hOutLen
                have hChLen : tlOut.length ≤ nChMax := by
                  cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hOutLen <;> dsimp only [nChMax] <;> omega
                exact ⟨hChLen, hPost.2.2.1, ⟨hPost.1, hLen, hMem', hDF', hs7'.trans hs7Snap, hPost.2.2.2⟩,
                  by omega, hQU.2.2, by omega, by omega⟩
            | false =>
                have hSig : BitCodec.encode (⟨gq, ws.game.decR gq tlOut⟩ : Σ q', (BhGA S ℓ).Range q') =
                    BitCodec.encode gq ++ tlOut := by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hPost.1]
                have hRespLen : tlOut.length ≤ hndlBhAnsBudget S ℓ b qStart gq := by
                  have hSh := hPost.2.1.1; unfold ShortAnsAt at hSh; rw [hSig, List.length_append] at hSh
                  have hTL := bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart gq; omega
                exact ⟨hRespLen, hSig, by omega, ⟨hMem', hDF', hs7'.trans hs7Snap, hPost.2.2⟩,
                  by omega, hQU.2.1, by omega, by omega⟩
  · -- Phase 3: `chDoneP`
    intro fuel rem tRem qPRem wPRem snap bOut hInv
    obtain ⟨hFuelLe, ⟨hMemSnap, hDFSnap, hs7Snap, s, hI1, hR1⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hCD fuel (proj12 snap) s bOut hFuelLe hI1 hR1 hMemSnap
    obtain ⟨⟨c₀, hL, hRun⟩, hCan8⟩ := liftRegs12_spec_pack hSR_bank hQLe hDFSnap hH hCnt hWds hCan
    refine ⟨⟨c₀, hL, ramRunHaltsFlat_mono (fun _ _ tU qP qG wP h => ?_) hRun⟩,
      ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO false) hCan8⟩
    obtain ⟨⟨htU, hqP, hwP, hqG, ⟨hDec, s₂, hI2, hR2⟩, hMem'⟩, hDF', hs7'⟩ := h
    have hQDone : qP ≤ qPRem ∧ pack.qF ≤ qPRem - qP := by rcases hQRem with hU | hK <;> exact ⟨by omega, by omega⟩
    exact ⟨hqG (by rintro _ _ ⟨_, rfl⟩; rfl), by omega, hQDone.1, by omega, hDec,
      hMem', hDF', hs7'.trans hs7Snap, ⟨s₂, hI2, hR2⟩, by omega, hQDone.2, by omega, by omega⟩
  · -- Phase 4: `resumeP`
    intro gq rem tRem qPRem wPRem snap hInv
    obtain ⟨⟨hPau, hLen, hMemSnap, hDFSnap, hs7Snap, pv, s, hIP, hRP⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj12 snap) pv s flip hPau hLen hIP hRP hMemSnap
    obtain ⟨hFlat4, hCan4, _⟩ := wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17)
      hw0 (lt_of_lt_of_le (by decide) hPow64)
      hQLe (ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)) hCnt hWds hCan
    obtain ⟨⟨c₀, hL, hRun⟩, hCan8, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDFSnap hFlat4 hCan4
    refine ⟨⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP _ wP h => ?_) hRun⟩,
      ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO true) hCan8⟩
    obtain ⟨⟨htU, hqP, hwP, _, hOut⟩, hDF', hs7'⟩ := h
    have hQRes : qP ≤ qPRem ∧ hndlWrapQPostNeed pack qTot rem (qPRem - qP) := by
      unfold hndlWrapQPauNeed at hQRem; unfold hndlWrapQPostNeed; dsimp only [qTot, qDR] at hQRem ⊢
      rcases hQRem with hU | hK
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    have h217Le : 2 ^ 17 ≤ hndlBhAnsBudget S ℓ b qStart gq := by
      rcases hPau with ⟨sid, rfl⟩
      exact (by dsimp [bhAnsBudgetTight]; omega : 2 ^ 17 ≤ bhAnsBudgetTight S ℓ (.inl (.inr (.startDR sid)))).trans
        (bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart _)
    refine ⟨by omega, hQRes.1, by omega, ?_⟩
    rcases hOut with rfl | ⟨hOutLen, ⟨hEnc, _, s₂, hI2, hR2⟩, hMem'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hOutLen.trans h217Le, by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hEnc],
        le_rfl, ⟨hMem', hDF', by omega, s₂, hI2, hR2⟩, by omega, hQRes.2, by omega, by omega⟩
  · -- Phase 5: `handlePostP`
    intro fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen rem' tStep
    obtain ⟨hFuelLe, ⟨hMemSnap, hDFSnap, hs7Snap, s, hI2, hR2⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    have hFuelInfo := hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq
    have hStepRevLe : stepFuel w R.tPost R.tPostK ws.game gq + 16 ≤ tStep := hFuelInfo.2.1
    have hStepTenLe : 10 * stepFuel w Rw0.tPost Rw0.tPostK ws.game gq + nIO + 120 ≤ tStep := hFuelInfo.2.2 hLen
    have hT0Max : stepFuel w R.tPost R.tPostK ws.game gq + 16 + nIO + 83 ≤
        hndlWrapTKMax ℓ qep w n R (bhQueryKind gq) := by
      have h1 := stepFuel_le_kindMax (w := w) (nIO := nIO) (tMax := R.tPost) (game := ws.game)
        pack.hKB2.2.1 (k := bhQueryKind gq) rfl hLen
      dsimp only [R, nIO, hndlWrapTKMax, hndlPrefixWrapDelta] at h1 ⊢; clear * - h1; omega
    have hRemUpd := fin2_update_weighted_eq rem (hndlWrapTKMax ℓ qep w n R) (bhQueryKind gq) hRemPos
    have hWUpd := fin2_update_weighted_eq rem pack.wPostM (bhQueryKind gq) hRemPos
    have hQPostUpd : ∀ qP ≤ pack.qPostM (bhQueryKind gq),
        qP ≤ qPRem ∧ hndlWrapQPostNeed pack fuel rem' (qPRem - qP) := by
      intro qP hqP; dsimp only [hndlWrapQPostNeed, rem'] at hQRem ⊢
      rcases hQRem with hU | hK
      · have hStepQ := fin2_le_max pack.qPostM (bhQueryKind gq)
        generalize max (pack.qPostM 0) (pack.qPostM 1) = M at hU hStepQ ⊢
        have := Nat.add_one_mul fuel M; exact ⟨by omega, Or.inl (by omega)⟩
      · have hRemQ := fin2_update_weighted_eq rem pack.qPostM (bhQueryKind gq) hRemPos
        exact ⟨by omega, Or.inr (by omega)⟩
    dsimp only [tStep] at hStepRevLe hStepTenLe ⊢
    generalize stepFuel w Rw.tPost Rw.tPostK ws.game gq = Tstep at hStepRevLe hStepTenLe ⊢
    by_cases hRev : gq = .inl (.inl .revealDhSecrets)
    · subst hRev
      have hFuel0 : 120 * nIO + 10000000 ≤ stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)) := pack.hFuelA2_ge
      generalize stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)) = T0 at hStepRevLe hT0Max hFuel0
      obtain ⟨hLenR, hSig, ⟨c', hL', hR'⟩, hCan8, _⟩ :=
        hndlPrefixWrap_revDh_pack true pack (T0v := T0) (Ts := Tstep)
          hSR_bank hNE hnDhIO hSlices.2.2.2.1 hSlices.2.2.2.2 hFuel0 (by omega)
          fuel snap s (by omega) hI2 hR2 hMemSnap hLen hDFSnap
      refine ⟨⟨c', hL', ramRunHaltsFlat_mono (fun out sn tU qP _ wP h => ?_) hR'⟩, hCan8⟩
      obtain ⟨htU, hqP0, hwP0, _, hOutEq, hInvNext, hMemNext, hDF', hs7'⟩ := h
      have hQU := hQPostUpd 0 (Nat.zero_le _); subst hOutEq
      dsimp only [R, rem'] at hTRem hT0Max hRemUpd hWUpd htU ⊢
      exact ⟨by omega, by omega, by omega, Or.inr ⟨hLenR, hSig, by omega,
        ⟨hMemNext, hDF', hs7'.le.trans hs7Snap, s, hInvNext, hndlPrefixReach2_step_down hR2⟩,
        by omega, hqP0 ▸ hQU.2, by omega, by omega⟩⟩
    · obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPost fuel (proj12 snap) s gq (by omega) hI2 hR2 hMemSnap hLen
      have hTen : 10 * (stepFuel w R.tPost R.tPostK ws.game gq + 16) + nIO + 120 ≤ Tstep := by
        rwa [stepFuel_wrapHaltCap2_post ℓ w R ws.game gq] at hStepTenLe
      generalize stepFuel w R.tPost R.tPostK ws.game gq = T0 at hTen hT0Max hQLe hH hCnt hWds hCan
      obtain ⟨bTag, tl, _, _, hTightEq_notDl, hFlat4, hCan4, _⟩ :=
        hndlPrefixWrap_post_nonRev_pack hWin hℓ hSR_bank hTen snap gq hQLe hH hCnt hWds hCan
      let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
      obtain ⟨⟨cW, hLW, hRW⟩, hCanW⟩ := wrapSessFsGuard_evalRAMPhase_haltsFlat_and_canon
        (S := S) (Pt := Pt) (ℓ := ℓ) (nIO := nIO) (nAns := nAns)
        (T₀ := T0 + 16) (T := Tstep)
        (Q := Tstep) (S_mem := bankSz w) (p₀ := Rw0.handlePostP) (postRev := postRev)
        hWin.1 hWin.2 hnAns1 (lawful_mPrimG_domain ℓ Pt hLaw) (lawful_sessG_domain ℓ) hNE (by omega)
        hMemSub hDFSnap hs7Snap hRev hFlat4 hCan4
      refine ⟨⟨cW, hLW, ramRunHaltsFlat_mono (fun out sn tU qP _ wP h => ?_) hRW⟩,
        ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK2_imp_r2 ℓ nIO) hCanW⟩
      dsimp only [rem', R] at hTRem hT0Max hRemUpd hWUpd ⊢
      rcases h.2 with ⟨rfl, _, _, tU₀, qP_e, _, wP_e, hqPLe, hwPLe, htULe, htU0Le, hqPe, hwPe, _⟩ |
          ⟨snap₀', tU₀, _, hDataEq, hTchSub, htULe, ⟨htU0Le, hqP, hwP, hOut⟩, hDF', hs7'⟩
      · have hQU := hQPostUpd qP (hqPLe.trans hqPe); exact ⟨by omega, hQU.1, by omega, Or.inl rfl⟩
      · have hQU := hQPostUpd qP hqP
        refine ⟨by omega, hQU.1, by omega, ?_⟩
        rcases hOut with rfl | ⟨hOutLen, rfl | ⟨hEnc, hDlLen, s', hI2', hR2'⟩, hMem'⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
        · have hRespLen : out.length ≤ hndlBhAnsBudget S ℓ b qStart gq := by
            have hTL := bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart gq
            by_cases hDl : isBhDlOrIj gq
            · have hLenDl := hDlLen hDl
              have hBDl : bhAnsBudgetTight S ℓ gq = 8 * ℓ + 1024 := by
                rcases gq with (_ | _) | ⟨i, (((_ | _) | _) | _) | _⟩ <;> simp [isBhDlOrIj, bhAnsBudgetTight] at hDl ⊢
              omega
            · rw [hTightEq_notDl hDl] at hTL; omega
          exact Or.inr ⟨hRespLen, by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hEnc], by omega,
            ⟨fun a ha => hMem' a (hTchSub ha), hDF', hs7', s',
              invN_of_data_eq (snap' := proj12 sn) (snap := proj4 snap₀')
                (congrArg (proj4Data (r := R.r)) hDataEq) hI2', hR2'⟩,
            by omega, hQU.2, by omega, by omega⟩
  · -- Phase 6: `finishP`
    intro tRem qPRem wPRem snap bOut hInv
    obtain ⟨hMemSnap, hDFSnap, _, ⟨m, hmLe, s, hI2, hR2⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hFin m (proj12 snap) s bOut flip hmLe hI2 hR2 hMemSnap
    obtain ⟨⟨c₀, hL, hRun⟩, hCan8⟩ := liftRegs12_spec_pack hSR_bank hQLe hDFSnap hH hCnt hWds hCan
    exact ⟨⟨c₀, hL, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ ⟨⟨htU, hqP, hwP, _, _⟩, _, _⟩ => ⟨by omega, by omega, by omega⟩) hRun⟩,
      ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO true) hCan8⟩

end SpecParts

/-! ## §4. Honest-Path `evalRAMPhase` Transport & `FlatModelNoAbortPred` -/

section HonestTransportAndNoAbort

private theorem exists_rel_of_coup_lift {ι : Type} {W : OracleSpec ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (hC : Coup Rel (OptionT.lift x) (OptionT.lift y)) :
    ∀ a ∈ support x, ∃ b ∈ support y, Rel a b := by
  obtain ⟨J, hJ1, hJ2, hRel⟩ := hC
  intro a ha
  have h1 : some a ∈ support (Prod.fst <$> J).run := by
    rw [hJ1, OptionT.run_lift, mem_support_bind_iff]; exact ⟨a, ha, by simp⟩
  rw [OptionT.run_map, support_map] at h1
  obtain ⟨o, ho, hEq⟩ := h1
  cases o with
  | none => cases hEq
  | some p =>
      cases hEq; refine ⟨p.2, ?_, hRel p ho⟩
      have h2 : some p.2 ∈ support (OptionT.lift y).run := by
        rw [← hJ2, OptionT.run_map, support_map]; exact ⟨some p, ho, rfl⟩
      rw [OptionT.run_lift, mem_support_bind_iff] at h2
      obtain ⟨b, hb, hEqb⟩ := h2
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hEqb; subst hEqb; exact hb

private theorem support_wireEval_mprimSessHonestBoth {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    let hw0 := hwPos hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    let impl := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
    AnswersIn impl qcs.A ∧
    ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec (prefixLiftIface ℓ Pt MP w hw0)) α)
      (v : α), v ∈ support (simulateQ impl oa) →
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A oa ∧
      v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ e.impl) oa) := by
  intro hw0 qcs e impl
  have hQPred : ∀ q, simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
      (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) q) =
      restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) q := fun _ => by simp [OracleSpec.query]
  have hQHon : ∀ q, simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
      (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) q) =
      restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) q := fun _ => by simp [OracleSpec.query]
  have hAnsIn : AnswersIn impl qcs.A := by
    intro g z y hy
    dsimp only [impl] at hy
    rw [QueryImpl.apply_compose, WireIso.impl_inr, simulateQ_map, hQPred] at hy
    simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
    exact qcs.honest_to_A_sessionIO hw0 g z a (mprimSessHonestBoth_imp_honest _ _ ha)
  refine ⟨hAnsIn, fun oa v hv => ⟨gsupp_of_simulateQ impl qcs.A hAnsIn oa hv, ?_⟩⟩
  revert v hv
  induction oa using OracleComp.inductionOn with
  | pure a => intro v hv; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv; subst hv; simp
  | query_bind q mx ih =>
      intro v hv
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, mem_support_bind_iff] at hv ⊢
      obtain ⟨y, hy, hv'⟩ := hv
      rcases q with u | q'
      · refine ⟨y, ?_, ih y v hv'⟩
        rw [QueryImpl.apply_compose, WireIso.impl_inl, hQHon]; simp [restrictHonest]
      · dsimp only [impl] at hy
        rw [QueryImpl.apply_compose, WireIso.impl_inr, simulateQ_map, hQPred] at hy
        simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
        refine ⟨e.ansBack q' a, ?_, ih _ v hv'⟩
        rw [QueryImpl.apply_compose, WireIso.impl_inr, simulateQ_map, hQHon]
        simp only [restrictHonest, Functor.map_map, support_map, Set.mem_image]
        exact ⟨⟨a, mprimSessHonestBoth_imp_honest _ _ ha⟩, by simp, rfl⟩

private theorem support_evalRAMPhase_of_phaseOKG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (_root_.ReductionDsl.Ty (atomicSig ℓ Pt))} {t : _root_.ReductionDsl.Ty (atomicSig ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t}
    {ρ : _root_.ReductionDsl.Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPhase : PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      p fuel snap bs cm ρ m Rel) :
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w (hwPos hWin))
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none p fuel snap bs)),
      ∃ v,
        v ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
          (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A (wireEval cm ρ) ∧
        v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ e.impl)
          (wireEval cm ρ)) ∧ Rel pr (m v) := by
  intro e pr hpr
  obtain ⟨hAnsIn, hSuppSub⟩ := support_wireEval_mprimSessHonestBoth (qep := qep) (n := n) (MP := MP)
    hWin hLaw hPtW hP hSpqr
  let impl := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
  have hCoup := phaseOKG_coup w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) _ p fuel snap bs cm ρ m Rel hPhase impl hAnsIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hCoup
  have hpr' : pr ∈ support (simulateQ impl
      (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w (hwPos hWin))) w RAMMacros.none p fuel snap bs)) := by
    rw [evalRAMPhase_transport e] at hpr; simpa [impl, QueryImpl.simulateQ_compose] using hpr
  obtain ⟨mv, hmv, hRel⟩ := exists_rel_of_coup_lift hCoup pr hpr'
  rw [simulateQ_map, support_map] at hmv; obtain ⟨v, hv, rfl⟩ := hmv
  obtain ⟨hG, hH⟩ := hSuppSub (wireEval cm ρ) v hv
  exact ⟨v, hG, hH, hRel⟩

private theorem wireIso_prefixWireBij_impl_eq_wireBridge {ℓ w : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) :
    @WireIso.impl _ _ (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (MPrimG ℓ Pt + SessG ℓ)
        (prefixWireBij ℓ Pt MP w hw0).domCodec (prefixWireBij ℓ Pt MP w hw0).pairCodec _ _
        (WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)) =
      wireBridge (prefixLiftIface ℓ Pt MP w hw0) := by
  funext q; rcases q with u | ⟨g, x⟩; rfl; exact ((prefixWireBij ℓ Pt MP w hw0).bridge g x).symm

private theorem isQueryBoundP_of_coup_lift {ι : Type} {W : OracleSpec ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    {P : ι → Prop} [DecidablePred P] {q : ℕ}
    (hC : Coup Rel (OptionT.lift x) (OptionT.lift y)) :
    x.IsQueryBoundP P q ↔ y.IsQueryBoundP P q := by
  obtain ⟨J, hJ1, hJ2, _⟩ := hC
  have h1 : Option.map Prod.fst <$> J.run = Option.some <$> x := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1
  have h2 : Option.map Prod.snd <$> J.run = Option.some <$> y := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2
  rw [← OracleComp.isQueryBoundP_map_iff x Option.some q, ← h1,
    OracleComp.isQueryBoundP_map_iff J.run (Option.map Prod.fst) q,
    ← OracleComp.isQueryBoundP_map_iff J.run (Option.map Prod.snd) q, h2,
    OracleComp.isQueryBoundP_map_iff y Option.some q]

private theorem isQueryBoundP_simulateQ_restrictAnsPred {Pt : Type} {ℓ : ℕ}
    {P_ans : ∀ q : (WrapW Pt ℓ).Domain, (WrapW Pt ℓ).Range q → Prop}
    {α : Type} {X : OracleComp (unifSpec + WrapW Pt ℓ) α} {n : ℕ}
    (hX : X.IsQueryBoundP (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) n) :
    (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_ans) X).IsQueryBoundP isSessDomain n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      have hq := (isQueryBoundP_query_bind_iff _ q mx n).mp hX
      rcases q with u | (mp | sq)
      · have hCont := hq.2; simp only [show ¬ (modelCls ℓ Pt (SessG ℓ).Domain 0 (.inl u) = true) by simp [modelCls]] at hCont
        change (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (WrapW Pt ℓ) P_ans) (.inl u)) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP isSessDomain n
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [isSessDomain]), fun r => by simpa [isSessDomain] using ih r (hCont r)⟩
      · have hCont := hq.2; simp only [show ¬ (modelCls ℓ Pt (SessG ℓ).Domain 0 (.inr (.inl mp)) = true) by simp [modelCls]] at hCont
        change ((Subtype.val <$> liftM (OracleSpec.query
            (spec := unifSpec + specAnsPred (WrapW Pt ℓ) P_ans) (.inr (.inl mp)))) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP isSessDomain n
        rw [bind_map_left, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [isSessDomain]), fun r => by simpa [isSessDomain] using ih r.1 (hCont r.1)⟩
      · have hT : modelCls ℓ Pt (SessG ℓ).Domain 0 (.inr (.inr sq)) = true := by simp [modelCls]
        have hCont := hq.2; simp only [hT, ↓reduceIte] at hCont
        change ((Subtype.val <$> liftM (OracleSpec.query
            (spec := unifSpec + specAnsPred (WrapW Pt ℓ) P_ans) (.inr (.inr sq)))) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP isSessDomain n
        rw [bind_map_left, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (hq.1.resolve_left (not_not.mpr hT)), fun r => by simpa [isSessDomain] using ih r.1 (hCont r.1)⟩

private theorem liftPureC_isQueryBoundP_of_queries {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ) {qW : ℕ} (hq : c.queries (fun _ => 1) (fun _ => 0) ≤ qW) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    let cR := reSampC (e2eSessionReSampFn ℓ Pt w hw0) c
    let cL := Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR)
    IsQueryBoundP (cL.eval ρ) (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) qW := by
  intro I cR cL
  let P : ℕ ⊕ ((_root_.SignalPqxdh.PrimQuery ⊕ _root_.SessionPrim.SessPrimQuery ℓ Pt) ⊕ (SessG ℓ).Domain) → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  rw [Comp.inlR_eval]
  have hU0 : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P ((modelE ℓ Pt (SessG ℓ)).emb i)) 0 := fun n =>
    IsQueryBoundP.of_imp (fun i hi => by rcases i with _ | _ <;> simp [P, modelE, TEmbed.mid, modelCls, wQ] at hi ⊢)
      (fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 n)
  have hwTag : ∀ g z, P ((withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc g z) →
      1 ≤ wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1) g := by
    rintro (⟨o, ho⟩ | (⟨_, hs⟩ | g)) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      simp only [withOpQ, hio, Option.get_some, P] at hp; rw [(htbl o io hio).2 z] at hp; cases hp
    · cases hs
    · simp [wOrig]
  refine (Comp.queryBound_eval P
    (wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1))
    (fun _ => 0) hwTag (fwdU_withOpQ_isQueryBoundP_zero P hU0)
    (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR) ρ).mono ?_
  exact ((liftC_queries_wOrig (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I) (fun _ => 1) cR).trans
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c)).le.trans hq

private theorem guardPurePrefixRed2_handlePost_isQueryBoundP {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (_root_.ReductionDsl.prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    {qW : ℕ} (hq : R_orig.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ qW)
    (s₀ : (guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))).σ.denote)
    (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) :
    ((guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))).handlePost.eval
        (.cons s₀ (.cons qv .nil))).IsQueryBoundP
      (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) qW := by
  let R_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let Rp := liftPureRed2 (W := SessG ℓ) MP R_sat
  change (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s₀ (.cons qv .nil)) = true
      then Rp.handlePost.eval (.cons s₀ (.cons qv .nil))
      else pure ((.inl (.inl (.inl ())), s₀))).IsQueryBoundP
    (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) qW
  by_cases hg : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s₀ (.cons qv .nil)) = true
  · simp only [hg, ↓reduceIte]
    have hUn : Rp.handlePost.eval (.cons s₀ (.cons qv .nil)) =
        (liftRestRed2 (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))
          (e2eRest ℓ Pt (SessG ℓ)) R_sat).handlePost.eval (.cons s₀ (.cons qv .nil)) :=
      (compUnInl_eval _ _ _).trans (compUnInl_eval _ _ _)
    rw [hUn]; exact liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.handlePost (.cons s₀ (.cons qv .nil)) hq
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le qW)

private theorem r_handlePost_isQueryBoundP_sess1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (m : ℕ) (gq : (BhGA S ℓ).Domain)
    (snap0 : RAMSnapshot (hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hLen : (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n)
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hI2 : hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap0 s)
    (hR2 : hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game gq) snap0 (BitCodec.encode gq))).IsQueryBoundP
      isSessDomain 1 := by
  intro R ws
  let hw0 := hwPos hWin
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let impl := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
  have hCoup := phaseOKG_coup w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) _ _ _ _ _ _ _ _ _
    (pack.hCoupPost m gq snap0 s hLen hm hI2 hR2) impl
    (support_wireEval_mprimSessHonestBoth (qep := qep) (n := n) (MP := MP) hWin hLaw hPtW hP hSpqr).1
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hCoup
  have hLHS : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game gq) snap0 (BitCodec.encode gq)) =
      simulateQ impl (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0))
        w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) snap0 (BitCodec.encode gq)) := by
    rw [evalRAMPhase_transport e]; simp [impl, QueryImpl.simulateQ_compose]
  rw [hLHS]; refine (isQueryBoundP_of_coup_lift (P := isSessDomain) (q := 1) hCoup).mpr ?_
  rw [simulateQ_map, OracleComp.isQueryBoundP_map_iff]
  have hRHS : simulateQ impl (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil))) =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (Rp'.handlePost.eval (.cons s (.cons (Cd.qenc gq) .nil))) := by
    simp only [impl, QueryImpl.simulateQ_compose]
    rw [wireIso_prefixWireBij_impl_eq_wireBridge MP hw0, wireBridge_sound]
  rw [hRHS]; apply isQueryBoundP_simulateQ_restrictAnsPred
  let F : ∀ (σ : Ty (atomicSig ℓ Pt)),
      Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
        [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) → Prop :=
    fun σ c => ∀ (s₀ : σ.denote) (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote),
      (c.eval (.cons s₀ (.cons qv .nil))).IsQueryBoundP (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 1
  refine (hndlPrefixRedGuarded_handlePost_congr S ℓ MP qep w hw0 b qStart qDR qInst k F).mpr ?_ s (Cd.qenc gq)
  intro s₀ qv
  exact guardPurePrefixRed2_handlePost_isQueryBoundP MP hw0
    ((redsHalted S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    (prefixHandlePostHalted_queries_le _ _ _ _ _ _) s₀ qv

/-- **Per-phase honest `evalRAMPhase` transport equalities** (under `MPrimSessHonestBoth ℓ`)
between `Rw_hndl := hndlPrefixWrapTransducer ...` and `R := hndlPrefixTransducer ...`. -/
theorem hndlPrefixWrap_honest_phases {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let nIO := sessionIOBound ℓ qep n
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (Prod.map id proj12 <$>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
            (RAMSnapshot.empty Rw.r) []) =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) []) ∧
      ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
          (RAMSnapshot.empty Rw.r) [])),
        RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = 0) ∧
    (∀ (m : ℕ) (snap : RAMSnapshot Rw.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut : Bool),
      m ≤ qTot → hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap) s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k m s → (∀ a ∈ snap.touched, a < pack.S_R) →
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (Prod.map id proj12 <$>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD
              snap [bOut]) =
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD
            (proj12 snap) [bOut]) ∧
      (RAMDataFits w snap.data →
        ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD
            snap [bOut])),
          RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = snap.data.regs s7)) ∧
    (∀ (gq : (BhGA S ℓ).Domain) (snap : RAMSnapshot Rw.r) (pv : (ReductionDsl.Ty.opt (S := atomicSig ℓ Pt) .nat).denote)
        (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      (∃ sid, gq = .inl (.inr (.startDR sid))) → (BitCodec.encode gq).length ≤ nIO →
      hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq (proj12 snap) pv s →
      hndlPrefixReachP S ℓ qep n b qStart qs gq pv s → (∀ a ∈ snap.touched, a < pack.S_R) →
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (Prod.map id proj12 <$>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
              snap [flip]) =
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes
            (proj12 snap) [flip]) ∧
      (RAMDataFits w snap.data →
        ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
            snap [flip])),
          RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = snap.data.regs s7)) ∧
    (∀ (m : ℕ) (snap : RAMSnapshot Rw.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut : Bool),
      m ≤ qTot → hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap) s →
      hndlPrefixReach2 S ℓ qep n b qStart qs m s → (∀ a ∈ snap.touched, a < pack.S_R) →
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (Prod.map id proj12 <$>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
              snap [bOut, flip]) =
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin
            (proj12 snap) [bOut, flip])) ∧
    (∀ (m : ℕ) (snap : RAMSnapshot Rw.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (gq : (BhGA S ℓ).Domain),
      m < qTot → hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) (proj12 snap) s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s → (∀ a ∈ snap.touched, a < pack.S_R) →
      (BitCodec.encode gq).length ≤ nIO → RAMDataFits w snap.data →
      let tStep := stepFuel w Rw.tPre Rw.tPreK ws.game gq
      (gq = .inl (.inl .revealDhSecrets) →
        ∃ snap',
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP tStep snap
            (BitCodec.encode gq) =
            pure (false :: @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), snap') ∧
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
            (stepFuel w R.tPre R.tPreK ws.game gq) (proj12 snap) (BitCodec.encode gq) =
            pure (false :: @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), proj12 snap') ∧
          hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap') s ∧
          (∀ a ∈ snap'.touched, a < pack.S_R) ∧
          RAMDataFits w snap'.data ∧ snap'.data.regs s7 = snap.data.regs s7) ∧
      (gq ≠ .inl (.inl .revealDhSecrets) →
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (Prod.map id proj12 <$>
              evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP tStep snap
                (BitCodec.encode gq)) =
          simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK ws.game gq) (proj12 snap) (BitCodec.encode gq)) ∧
        ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP tStep snap
            (BitCodec.encode gq))),
          RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = snap.data.regs s7)) ∧
    (∀ (m : ℕ) (snap : RAMSnapshot Rw.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (gq : (BhGA S ℓ).Domain),
      m < qTot → hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) (proj12 snap) s →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s → (∀ a ∈ snap.touched, a < pack.S_R) →
      (BitCodec.encode gq).length ≤ nIO → RAMDataFits w snap.data → snap.data.regs s7 ≤ 1 →
      let tStep := stepFuel w Rw.tPost Rw.tPostK ws.game gq
      (gq = .inl (.inl .revealDhSecrets) →
        ∃ snap',
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP tStep snap
            (BitCodec.encode gq) =
            pure (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), snap') ∧
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
            (stepFuel w R.tPost R.tPostK ws.game gq) (proj12 snap) (BitCodec.encode gq) =
            pure (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), proj12 snap') ∧
          hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap') s ∧
          (∀ a ∈ snap'.touched, a < pack.S_R) ∧
          RAMDataFits w snap'.data ∧ snap'.data.regs s7 = snap.data.regs s7) ∧
      (gq ≠ .inl (.inl .revealDhSecrets) →
        (∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP tStep snap
              (BitCodec.encode gq))),
          ∃ snap₀',
            (pr.1, snap₀') ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK ws.game gq) (proj12 snap) (BitCodec.encode gq))) ∧
            (proj12 pr.2).data = snap₀'.data ∧ pr.2.touched ⊆ snap₀'.touched ∧
            RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 ≤ 1) ∧
        (∀ (initCorr : Bool), snap.data.regs s7 = (if initCorr then 1 else 0) →
          (initCorr = false ∨
            (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK ws.game gq) (proj12 snap) (BitCodec.encode gq))).IsQueryBoundP
              isNonCorrSessDomain 0) →
          simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              ((fun pr => ((pr.1, proj12 pr.2), decide (pr.2.data.regs s7 = 1))) <$>
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP tStep snap
                  (BitCodec.encode gq)) =
            trackCorrFlag initCorr
              (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK ws.game gq) (proj12 snap) (BitCodec.encode gq)))))) := by
  intro R Rw ws qTot nIO nDh P_hon
  let Rw0 := wrapHaltCap2 ℓ R
  let nAns := sessionGameAnsBound ℓ qep n
  let ansChal := WrapAns Pt ℓ qep n
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hnAns1 : 1 ≤ nAns := by unfold nAns sessionGameAnsBound sessionAnsSlack; omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → (∀ x ∈ s₂, x < bankSz w) → ∀ x ∈ s₁, x < bankSz w :=
    fun _ _ hsub h2 x hx => h2 x (hsub hx)
  have hHonSub : ∀ q a, P_hon q a → ShortAnsAt (WrapW Pt ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short (Pt := Pt) (ℓ := ℓ) (qep := qep) (n := n) S
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Phase 1: `initP`
    obtain ⟨⟨_, _, hH⟩, hCnt, hWds, hCan⟩ := pack.hInit
    have hP := liftRegs12_honest_pack (r := R.r) (snap := RAMSnapshot.empty (R.r + 4 + 8)) hSR_bank hHonSub hH hCnt hWds hCan
    exact ⟨hP.1, hP.2 ramDataFits_empty⟩
  · -- Phase 2: `chDoneP`
    intro m snap s bOut hm hI1 hR1 hMemSnap
    obtain ⟨⟨_, _, hH⟩, hCnt, hWds, hCan⟩ := pack.hCD m (proj12 snap) s bOut hm hI1 hR1 hMemSnap
    exact liftRegs12_honest_pack (snap := snap) hSR_bank hHonSub hH hCnt hWds hCan
  · -- Phase 3: `resumeP`
    intro gq snap pv s hPau hLen hIP hRP hMemSnap
    obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj12 snap) pv s flip hPau hLen hIP hRP hMemSnap
    obtain ⟨hFlat4, hCan4, hEq4⟩ := wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17)
      hw0 (lt_of_lt_of_le (by decide) hPow64)
      hQLe (ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH) hCnt hWds hCan
    have hLenOK : ∀ pr ∈ support (simulateQ (restrictAnsPred P_hon)
        (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none R.resumeP R.tRes (proj12 snap) [flip])), pr.1.length ≤ 2 ^ 17 := by
      intro pr hpr
      obtain ⟨_, _, _, hEnc, hDec, ⟨hSh, _⟩, _⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr
        (pack.hCoupRes (proj12 snap) pv s gq flip hPau hLen hIP hRP) pr hpr
      rcases hPau with ⟨sid, rfl⟩
      unfold ShortAnsAt at hSh; rw [bhGA_encode_sigma_eq S ℓ _ _, List.length_append, ← hDec, ← hEnc] at hSh
      dsimp [bhAnsBudgetTight] at hSh; omega
    refine ⟨map_proj12_eq (r := R.r) (restrictAnsPred P_hon) _ _ _
      (evalRAMPhase_liftRegs8_restrictAnsPred hHonSub hFlat4) (hEq4 P_hon hHonSub hLenOK),
      fun hDF pr hpr =>
        let ⟨hFlat8, _, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDF hFlat4 hCan4
        let ⟨_, _, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hpr; ⟨hDF', hs7'⟩⟩
  · -- Phase 4: `finishP`
    intro m snap s bOut hm hI2 hR2 hMemSnap
    obtain ⟨⟨_, _, hH⟩, hCnt, hWds, hCan⟩ := pack.hFin m (proj12 snap) s bOut flip hm hI2 hR2 hMemSnap
    exact (liftRegs12_honest_pack (snap := snap) hSR_bank hHonSub hH hCnt hWds hCan).1
  · -- Phase 5: `handlePreP`
    intro m snap s gq hm hI1 hR1 hMemSnap hLen hDF tStep
    have hSlices := hndlPrefixWrap_slices S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    have hStepEq : tStep = stepFuel w R.tPre R.tPreK ws.game gq + 32 :=
      (hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq).1
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact (hndlPrefixWrap_revDh_pack false pack (T0v := stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)))
        (Ts := tStep) hSR_bank hNE hnDhIO hSlices.1 hSlices.2.2.1 pack.hFuelA1_ge (by omega)
        m snap s hm hI1 hR1 hMemSnap hLen hDF).2.2.2.2 P_hon hHonSub
    · intro hNeRev
      obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPre m (proj12 snap) s gq hm hI1 hR1 hMemSnap hLen
      have hCoupPre := pack.hCoupPre m gq (proj12 snap) s hLen hm hI1 hR1
      dsimp only [tStep] at hStepEq ⊢
      generalize stepFuel w Rw.tPre Rw.tPreK ws.game gq = Tstep at hStepEq ⊢
      generalize hT0_eq : stepFuel w R.tPre R.tPreK ws.game gq = T0 at hStepEq hQLe hH hCnt hWds hCan ⊢
      obtain ⟨bTag, tl, _, hTightLe, hFlat8, _, hEq12⟩ :=
        hndlPrefixWrap_pre_nonRev_pack hWin hℓ pack.hHB_le pack.hFitsSR hSR_bank hSlices.1 hSlices.2.1 hStepEq
          snap gq hMemSnap hLen hDF hNeRev hQLe hH hCnt hWds hCan
      have hLenOK : ∀ pr ∈ support (simulateQ (restrictAnsPred P_hon)
          (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none R.handlePreP T0 (proj12 snap) (BitCodec.encode gq))),
          pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 + 1 else 2 ^ 17 + 1 := by
        intro pr hpr
        obtain ⟨v, _, _, hRel⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr hCoupPre pr (hT0_eq ▸ hpr)
        rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
        · obtain ⟨resp, hp1, hEnc, hDec, ⟨hSh, _⟩, _⟩ := hRel
          unfold ShortAnsAt at hSh; rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hDec, ← hEnc] at hSh
          rw [hp1, List.length_cons]; cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hTightLe ⊢ <;> omega
        · obtain ⟨_, chBits, hp1, _, _, _⟩ := hRel
          have hP := (post_of_stepAt_evalRAMPhase hH (support_restrictAnsPred_mono hHonSub _ pr hpr)).2
          rw [hp1] at hP ⊢; simp only [List.length_cons, hP.2.1]; cases bTag <;> simp
      exact ⟨hEq12 P_hon hHonSub hLenOK, fun pr hpr =>
        let ⟨_, _, _, _, _, _, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hpr; ⟨hDF', hs7'⟩⟩
  · -- Phase 6: `handlePostP`
    intro m snap s gq hm hI2 hR2 hMemSnap hLen hDF hs7Le tStep
    have hSlices := hndlPrefixWrap_slices S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    have hFuelInfo := hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq
    let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact (hndlPrefixWrap_revDh_pack true pack (T0v := stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)))
        (Ts := tStep) hSR_bank hNE hnDhIO hSlices.2.2.2.1 hSlices.2.2.2.2 pack.hFuelA2_ge
        (by have := hFuelInfo.2.1; dsimp only [tStep, R, Rw] at this ⊢; omega)
        m snap s hm hI2 hR2 hMemSnap hLen hDF).2.2.2.2 P_hon hHonSub
    · intro hNeRev
      obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPost m (proj12 snap) s gq hm hI2 hR2 hMemSnap hLen
      have hTen : 10 * (stepFuel w R.tPost R.tPostK ws.game gq + 16) + nIO + 120 ≤ tStep := by
        have h := hFuelInfo.2.2 hLen; rwa [stepFuel_wrapHaltCap2_post ℓ w R ws.game gq] at h
      have hCoupPost := pack.hCoupPost m gq (proj12 snap) s hLen hm hI2 hR2
      have hQBR := r_handlePost_isQueryBoundP_sess1 S ℓ MP qep w n hWin hLaw hPtW hP hSpqr
        b qStart qs k pack m gq (proj12 snap) s hLen hm hI2 hR2
      dsimp only at hQBR
      dsimp only [tStep] at hTen ⊢
      generalize stepFuel w Rw.tPost Rw.tPostK ws.game gq = Tstep at hTen ⊢
      generalize hT0_eq : stepFuel w R.tPost R.tPostK ws.game gq = T0 at hTen hQLe hH hCnt hWds hCan hQBR ⊢
      obtain ⟨bTag, tl, _, hTightLe, _, hFlat4, hCan4, hEq4⟩ :=
        hndlPrefixWrap_post_nonRev_pack hWin hℓ hSR_bank hTen snap gq hQLe hH hCnt hWds hCan
      let snapW8 : RAMSnapshot (Rw0.r + 8) := snap
      let snapW4 : RAMSnapshot Rw0.r := proj8 snapW8
      let p4 : RAMSnapshot Rw0.r → RAMSnapshot R.r := proj4
      have hLenOK : ∀ pr ∈ support (simulateQ (restrictAnsPred P_hon)
          (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none R.handlePostP T0 (proj12 snap) (BitCodec.encode gq))),
          pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17 := by
        intro pr hpr
        obtain ⟨v, _, hvH, hEnc, hDec, _⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr hCoupPost pr (hT0_eq ▸ hpr)
        dsimp only at hDec
        have hSh := (pack.hPostHonAns m gq s hLen hm hR2 v hvH).1
        unfold ShortAnsAt at hSh; rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hDec, ← hEnc] at hSh
        cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hTightLe ⊢ <;> omega
      have hEq4'' : simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
            (Prod.map id p4 <$> evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none Rw0.handlePostP (T0 + 16) snapW4 (BitCodec.encode gq)) =
          simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
            (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none R.handlePostP T0 (proj12 snap) (BitCodec.encode gq)) :=
        hEq4 P_hon hHonSub hLenOK
      have hQBRw0 : (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
          (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none Rw0.handlePostP (T0 + 16) snapW4 (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1 := by
        have hQBR' : (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
            (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none R.handlePostP T0 (proj12 snap) (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1 := hQBR
        rw [← hEq4'', simulateQ_map, OracleComp.isQueryBoundP_map_iff] at hQBR'; exact hQBR'
      refine ⟨fun pr hpr => ?_, fun initCorr hs7Eq hNoNC => ?_⟩
      · let prW : List Bool × RAMSnapshot (Rw0.r + 8) := pr
        obtain ⟨snap8', hMem8, hData8, hTch8, hDF', hs7'⟩ :=
          wrapSessFsGuard_evalRAMPhase_honest_support (S := S) (Pt := Pt) (ℓ := ℓ) (nIO := nIO) (nAns := nAns)
            (T₀ := T0 + 16) (T := Tstep) (Q := Tstep) (S_mem := bankSz w) (p₀ := Rw0.handlePostP) (postRev := postRev)
            hWin.1 hWin.2 hnAns1 (lawful_mPrimG_domain ℓ Pt hLaw) (lawful_sessG_domain ℓ) hNE hHonSub (by omega)
            hMemSub hDF hs7Le hNeRev hFlat4 hCan4 hQBRw0 prW hpr
        exact ⟨p4 snap8', by rw [← hEq4'', simulateQ_map, support_map]; exact ⟨(prW.1, snap8'), hMem8, rfl⟩,
          congrArg (proj4Data (r := R.r)) hData8, hTch8, hDF', hs7'⟩
      · have hNoNCRw0 : initCorr = false ∨
            (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) P_hon)
              (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none Rw0.handlePostP (T0 + 16) snapW4 (BitCodec.encode gq))).IsQueryBoundP isNonCorrSessDomain 0 :=
          hNoNC.imp id fun hNC => by rw [← hEq4'', simulateQ_map, OracleComp.isQueryBoundP_map_iff] at hNC; exact hNC
        have hExact8 := wrapSessFsGuard_evalRAMPhase_honest_exact (S := S) (Pt := Pt) (ℓ := ℓ)
          (nIO := nIO) (nAns := nAns) (T₀ := T0 + 16) (T := Tstep) (Q := Tstep) (S_mem := bankSz w)
          (p₀ := Rw0.handlePostP) (postRev := postRev) hWin.1 hWin.2 hnAns1
          (lawful_mPrimG_domain ℓ Pt hLaw) (lawful_sessG_domain ℓ) hNE hHonSub (by omega) hMemSub initCorr
          hDF hs7Eq hNeRev hFlat4 hCan4 hQBRw0 hNoNCRw0
        have hMap8 := congrArg (Prod.map (Prod.map id p4) id <$> ·) hExact8
        rw [← simulateQ_map (restrictAnsPred (spec := WrapW Pt ℓ) P_hon), Functor.map_map,
          ← trackCorrFlag_map, ← simulateQ_map (restrictAnsPred (spec := WrapW Pt ℓ) P_hon), hEq4''] at hMap8
        exact hMap8

/-- Construct `FlatModelNoAbortPred` for `Rw_hndl := hndlPrefixWrapTransducer ...` at
`ansPred := SessHonestAns ℓ`. -/
theorem hndlPrefixWrap_noAbortPred {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_b : ModelPrimBundle ℓ Pt)
    (MP : ModelPrimArgs ℓ Pt) (hMP_eq : MP = Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.mpArgsOfBundle MP_b)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    FlatModelNoAbortPred MP_b w nIO bhQueryKind counts Rw ws flip qTot qTot
      (fun _ => nAns) (SessHonestAns ℓ)
      (hndlWrapInvPre pack) (hndlWrapInvPaused pack) (hndlWrapInvPost pack)
      (hndlWrapHPre pack) (hndlWrapHPaused pack) (hndlWrapHPost pack) := by
  subst hMP_eq
  intro Rw ws qDR qTot counts nIO nAns
  let R := hndlPrefixTransducer S ℓ _ qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := let ⟨kw, hkw, hEq⟩ := hPtW; fun p => (hEq p).le.trans hkw
  have hHonSub : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a → ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short S
  have hParts := hndlPrefixWrap_spec_parts S ℓ _ qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k flip pack hSR_bank hNE hnDhIO
  have hHonPh := hndlPrefixWrap_honest_phases S ℓ _ qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k flip pack hSR_bank hNE hnDhIO
  have hR2Head : ∀ rl bs, flatR2QBufOK Pt ℓ nIO (fun _ => True) false rl bs → bs.head? = some false := by
    rintro rl bs (⟨_, rfl⟩ | ⟨hF, _⟩); rfl; cases hF
  have hNeOfEnc : ∀ (gq : (BhGA S ℓ).Domain) (bs : List Bool),
      bs = @BitCodec.encode ((BhG S ℓ).Range gq) (@OracleRangeCodec.codec _ (BhG S ℓ) _ gq) (ws.game.decR gq bs) → bs ≠ [] :=
    fun gq bs hEnc hNil => by
      rw [hNil] at hEnc; have hPos := encode_bhRange_pos S ℓ gq (ws.game.decR gq [])
      rw [← hEnc] at hPos; exact Nat.not_lt_zero 0 hPos
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  refine
    { hInitH := fun p hp => ?_
      hPreNoAbort := fun fuel rem tRem qPRem wPRem snap gq hInv hHPre hRemPos hLen p hp => ?_
      hResNoAbort := fun gq rem tRem qPRem wPRem snap _ hHPau p hp => ?_
      hPostNoAbort := fun fuel rem tRem qPRem wPRem snap gq hInv hHPost _ hLen p hp => ?_ }
  · have hpHon := evalRAMPhase_noInr_support_subset_honest MP_b hPtLe hP hSpqr hR2Head
      hParts.1.1 hParts.1.2 (lawful_mPrimG_domain ℓ Pt hLaw) (lawful_sessG_domain ℓ) p hp
    obtain ⟨hDF', hs7'⟩ := hHonPh.1.2 p hpHon
    have hpR : (p.1, proj12 p.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) [])) := by
      rw [← hHonPh.1.1, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpHon
    obtain ⟨⟨_, _, hHInit⟩, _⟩ := pack.hInit
    obtain ⟨hMem', hEx⟩ := post_of_stepAt_evalRAMPhase hHInit (support_restrictAnsPred_mono hHonSub _ _ hpR)
    exact ⟨hMem', hDF', hs7', hEx⟩
  · have hFuelLe := hInv.1; obtain ⟨hMemSnap, hDFSnap, hs7Snap, s, hI1, hR1⟩ := hHPre
    by_cases hRev : gq = .inl (.inl .revealDhSecrets)
    · obtain ⟨snap', hEv, _, hInv', hMem', hDF', hs7'⟩ :=
        (hHonPh.2.2.2.2.1 fuel snap s gq (by omega) hI1 hR1 hMemSnap hLen hDFSnap).1 hRev
      rw [hEv, simulateQ_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp
      exact ⟨hMem', hDF', hs7'.trans hs7Snap, s, hInv', hndlPrefixReach1_step_down hR1⟩
    · have hPreP := hParts.2.1 fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen
      have hpHon : p ∈ support (simulateQ (restrictAnsPred (spec := WrapW Pt ℓ) (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none Rw.handlePreP
            (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq))) := by
        generalize stepFuel w Rw.tPre Rw.tPreK ws.game gq = Tstep at hPreP hp ⊢
        exact evalRAMPhase_noInr_support_subset_honest MP_b hPtLe hP hSpqr hR2Head
          hPreP.1 hPreP.2 (lawful_mPrimG_domain ℓ Pt hLaw) (lawful_sessG_domain ℓ) p hp
      obtain ⟨hEqPre, hDFs7Pre⟩ := (hHonPh.2.2.2.2.1 fuel snap s gq (by omega) hI1 hR1 hMemSnap hLen hDFSnap).2 hRev
      obtain ⟨hDF', hs7'⟩ := hDFs7Pre p hpHon
      have hpR : (p.1, proj12 p.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game gq) (proj12 snap) (BitCodec.encode gq))) := by
        rw [← hEqPre, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpHon
      obtain ⟨v, hvG, _, hRel⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr
        (pack.hCoupPre fuel gq (proj12 snap) s hLen (by omega) hI1 hR1) _ hpR
      obtain ⟨⟨_, _, hHPre0⟩, _⟩ := pack.hPre fuel (proj12 snap) s gq (by omega) hI1 hR1 hMemSnap hLen
      have hMem' := (post_of_stepAt_evalRAMPhase hHPre0 (support_restrictAnsPred_mono hHonSub _ _ hpR)).1
      rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
      · obtain ⟨_, hp1, _, _, _, hI1'⟩ := hRel; dsimp only at hp1 hI1'; rw [hp1]
        exact ⟨hMem', hDF', hs7'.trans hs7Snap, s', hI1', (pack.hReach.2.1 fuel gq s hLen (by omega) hR1).1 r s' hvG⟩
      · obtain ⟨hPau, _, hp1, _, hIP'⟩ := hRel; dsimp only at hp1 hIP'; rw [hp1]
        exact ⟨hPau, hLen, hMem', hDF', hs7'.trans hs7Snap, pv, s', hIP',
          (pack.hReach.2.1 fuel gq s hLen (by omega) hR1).2 ch pv s' hvG⟩
  · obtain ⟨hPau, hLen, hMemSnap, hDFSnap, hs7Snap, pv, s, hIP, hRP⟩ := hHPau
    have hpHon := support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP_b hPtLe hP hSpqr _ p hp
    obtain ⟨hEqRes, hDFs7Res⟩ := hHonPh.2.2.1 gq snap pv s hPau hLen hIP hRP hMemSnap
    obtain ⟨hDF', hs7'⟩ := hDFs7Res hDFSnap p hpHon
    have hpR : (p.1, proj12 p.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := WrapW Pt ℓ) w RAMMacros.none R.resumeP R.tRes (proj12 snap) [flip])) := by
      rw [← hEqRes, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpHon
    obtain ⟨⟨_, _, hHRes0⟩, _⟩ := pack.hRes gq (proj12 snap) pv s flip hPau hLen hIP hRP hMemSnap
    obtain ⟨hMem', hEnc, _, s₂, hI2', hR2'⟩ := post_of_stepAt_evalRAMPhase hHRes0
      (support_restrictAnsPred_mono hHonSub _ _ hpR)
    exact ⟨hNeOfEnc gq p.1 hEnc, hMem', hDF', by omega, s₂, hI2', hR2'⟩
  · have hFuelLe := hInv.1; obtain ⟨hMemSnap, hDFSnap, hs7Snap, s, hI2, hR2⟩ := hHPost
    by_cases hRev : gq = .inl (.inl .revealDhSecrets)
    · obtain ⟨snap', hEv, _, hInv', hMem', hDF', hs7'⟩ :=
        (hHonPh.2.2.2.2.2 fuel snap s gq (by omega) hI2 hR2 hMemSnap hLen hDFSnap hs7Snap).1 hRev
      rw [hEv, simulateQ_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp
      have hNe : (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
          (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
          (extractDhSecretsResp S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) s)) ≠ [] := fun hNil => by
        have hPos := encode_bhRange_pos S ℓ (.inl (.inl .revealDhSecrets))
          (extractDhSecretsResp S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) s)
        rw [hNil] at hPos; exact Nat.not_lt_zero 0 hPos
      exact ⟨hNe, hMem', hDF', hs7'.symm ▸ hs7Snap, s, hInv', hndlPrefixReach2_step_down hR2⟩
    · have hpHon := support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP_b hPtLe hP hSpqr _ p hp
      obtain ⟨snap₀', hpR, hDataEq, hTchSub, hDF', hs7'⟩ :=
        ((hHonPh.2.2.2.2.2 fuel snap s gq (by omega) hI2 hR2 hMemSnap hLen hDFSnap hs7Snap).2 hRev).1 p hpHon
      obtain ⟨v, hvG, _, hEnc, _, hI2'⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr
        (pack.hCoupPost fuel gq (proj12 snap) s hLen (by omega) hI2 hR2) _ hpR
      obtain ⟨⟨_, _, hHPost0⟩, _⟩ := pack.hPost fuel (proj12 snap) s gq (by omega) hI2 hR2 hMemSnap hLen
      have hMem0 := (post_of_stepAt_evalRAMPhase hHPost0 (support_restrictAnsPred_mono hHonSub _ _ hpR)).1
      exact ⟨hNeOfEnc gq p.1 hEnc, fun a ha => hMem0 a (hTchSub ha), hDF', hs7', v.2,
        invN_of_data_eq hDataEq hI2', pack.hReach.2.2.2.2 fuel gq s hLen (by omega) hR2 v hvG⟩

/-- Unconditional `SmFsGuardedShort` guarantee for `Rw.handlePostP` on EVERY query `gq`. -/
theorem hndlPrefixWrap_handlePost_smFsGuardedShort {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (m : ℕ) (snap : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (gq : (BhGA S ℓ).Domain) (corr : Bool)
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hI2 : hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) (proj12 snap) s)
    (hR2 : hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s)
    (hMemSnap : ∀ a ∈ snap.touched, a < pack.S_R)
    (hLen : (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n)
    (hDF : RAMDataFits w snap.data)
    (hs7Eq : snap.data.regs s7 = if corr then 1 else 0) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let nAns := sessionGameAnsBound ℓ qep n
    SmFsGuardedShort (mprimAnsBudget (Pt := Pt) ℓ) nAns
      (fun pr corr' => pr.1 = [] ∨ (RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = if corr' then 1 else 0))
      corr
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
        (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq)) := by
  intro Rw ws nAns
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nIO := sessionIOBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hs7Le : snap.data.regs s7 ≤ 1 := by cases corr <;> simp at hs7Eq <;> omega
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · obtain ⟨snap', hEv, _, _, _, hDF', hs7'⟩ :=
      ((hndlPrefixWrap_honest_phases S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ
        b qStart qs k false pack hSR_bank hNE hnDhIO).2.2.2.2.2 m snap s gq hm hI2 hR2 hMemSnap hLen hDF hs7Le).1 hRev
    rw [hEv]; exact smFsGuardedShort_pure (Or.inr ⟨hDF', hs7'.trans hs7Eq⟩)
  · have hnAns1 : 1 ≤ nAns := by unfold nAns sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
    have hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → (∀ x ∈ s₂, x < bankSz w) → ∀ x ∈ s₁, x < bankSz w :=
      fun _ _ hsub h2 x hx => h2 x (hsub hx)
    obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPost m (proj12 snap) s gq hm hI2 hR2 hMemSnap hLen
    have hTen : 10 * (stepFuel w R.tPost R.tPostK ws.game gq + 16) + nIO + 120 ≤
        stepFuel w Rw.tPost Rw.tPostK ws.game gq := by
      have h := (hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq).2.2 hLen
      rwa [stepFuel_wrapHaltCap2_post ℓ w R ws.game gq] at h
    generalize stepFuel w Rw.tPost Rw.tPostK ws.game gq = Tstep at hTen ⊢
    generalize stepFuel w R.tPost R.tPostK ws.game gq = T0 at hTen hQLe hH hCnt hWds hCan
    obtain ⟨_, _, _, _, _, hFlat4, hCan4, _⟩ :=
      hndlPrefixWrap_post_nonRev_pack hWin hℓ hSR_bank hTen snap gq hQLe hH hCnt hWds hCan
    let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
    exact wrapSessFsGuard_evalRAMPhase_smFsGuardedShort (S := S) (Pt := Pt) (ℓ := ℓ)
      (nIO := nIO) (nAns := nAns) (T₀ := T0 + 16)
      (T := Tstep) (Q := Tstep)
      (S_mem := bankSz w) (p₀ := Rw0.handlePostP) (postRev := postRev) hWin.1 hWin.2 hnAns1
      (lawful_mPrimG_domain ℓ Pt hLaw) (lawful_sessG_domain ℓ) hNE (by omega) hMemSub corr hDF hs7Eq hRev
      hFlat4 hCan4

end HonestTransportAndNoAbort

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg
