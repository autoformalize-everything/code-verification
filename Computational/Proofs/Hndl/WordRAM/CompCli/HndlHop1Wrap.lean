/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base -- proof-setup: allow-public-import hndlHop1BaseResidual appears in public definitions
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec -- proof-setup: allow-public-import wrapper gadgets and PureExec specs appear in public statements
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile -- proof-setup: allow-public-import hop1KindMatchQBufOK appears in public definitions
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import cliHop1Transducer, hop1KFuel0/1, hop1OnlyBhQBufOK appear in public definitions
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal -- proof-setup: allow-public-import cliHop1QueryCodecSpecTotal appears in public hndlHop1Transducer definition
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in public coupling statement
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, bhAnsBudgetTight, deqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public static bounds
public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Specifications.Assumptions.HndlAssumptions
import ProofLib.Solvers
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Native Word-RAM HNDL Hop-1 CLI Adapter Transducer (`HndlHop1Wrap`)

Wraps the existing compiled classical Hop-1 CLI adapter `cliHop1Transducer` **read-only** with
`hndlHop1FsPrologue` (112 instructions) and `corrEpilogueCode` (12 instructions) over 8 scratch
registers `s0..s7` and a `qStart`-word high-memory corruption-flag array `[corrBase, ramTime)` to
produce `hndlHop1Transducer`.
-/

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMStep RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum bitsToNat evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramKindIO ramLoad ramRunHaltsAt ramRunWithin
  ramStep ramStepWithin ramTime ramTime0 ramTimeK ramQueryIOK restrictAnsAt runnerIOK specAnsAt
  stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery KeyIndResponse QueryBudget Setup
  SetupFits32 keyIndSpec)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhCtlUnStart bhKindCounts bhQueryKind bhSmDefaultWithSpqr
  cliGameAdversaryReassoc keyIndReductionBudget modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliModelPrimsA mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG adapterWire)
open CryptoVerification.SignalSession (realPEParams)
open _root_.ReductionDsl (Env Iface)
open Computational.Proofs.Hndl.CompCli.Defs (guardPostCorrCli guardPostCorrCliStep)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base (hndlHop1BaseResidual
  hndlHop1Base_corrBase_gt_HB hndlHop1Base_finish_halts_canon_lt
  hndlHop1Base_handle_halts_canon_flat_lt hndlHop1Base_handle_last_eq
  hndlHop1Base_init_halts_canon_lt hndlHop1Base_invN_preserved_of_lowMem
  hndlHop1Base_relocBitsTight_le hndlHop1Base_sMem_eq lt13_numRegs lt14_numRegs)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftLtRel corrEpilogueCode
  corrEpilogueCode_haltSites corrEpilogueCode_length corrEpilogueCode_querySites corrHandlerCode
  emb8 encInRevDhBits encInRevDhBits_len encInRevDhBits_nat encOutRevDhBhBits encOutRevDhBhBits_len
  encOutRevDhBhBits_nat hndlHop1FsPrologue hndlHop1FsPrologue_haltSites hndlHop1FsPrologue_length
  hndlHop1FsPrologue_querySites liftRegs8 liftRegs8_relocPhaseBitsTight_le
  prepend_dropLast_append_relocPhaseBitsTight_le proj8Data proj8Data_set_hi proj8Lt proj8LtData
  proj8Lt_empty proj8Lt_touched proj8Lt_touched_lt revDhHandlerCode revDh_iff_len_word s0 s1 s2 s3
  s4 s5 s6 s7 scanSmGuardCode shiftLift8 shiftLiftInstr8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec corrEpilogueMem
  corrEpilogueRegs corrEpilogueSnap corrEpilogueTouched corrHandlerCode_exec
  eqOnAnsAt_to_restrictHonest evalRAMPhase_of_ramRunWithin_lt_restrictHonest isBadSum
  proj8Lt_corrEpilogueSnap proj8Lt_unproj8Lt pureExec_branch_eq pureExec_const pureExec_jump
  pureExec_runPureSeq_eq pureSeqOK pureSeqStep pureSeqStepOK ramLoad_proj8Lt
  ramRunHaltsAt_congr_ansBudget_oneQuery ramRunHaltsAt_zeroRemQueries_congr
  ramRun_dropLast_epilogue_lt ramRun_shiftLift8_lt revDhHandlerCode_exec runPureSeq
  scanSmGuardCode_exec unproj8Lt)
open SessionPrim (sessPrimImpl)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_sum)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded
  mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (SimpleComp)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInOpt DesSerOKG PhaseOKG
  answersInOpt_liftImpl compQFit phaseOKG_coup phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr runRAMHandleLoop_pure simulateQ_liftImpl
  simulateQ_wireRedR wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (SimplePipeline)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open _root_.MainSecurity.RAMBound (unifBridge)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (lawful_x25519Pt x25519Pt_encode_le_512)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1Reach IsPureLeftOp hop1SatStateTy
  ofAtomicVal pSat_σ_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual
  CliHop1PhaseResidualOKOf CliHop1PhaseWitness Hop1StepRelCanon adapterCompileIfaceR
  adapterSampCodeR adapterWireIsoR cliAdapterHop1PureSat cliAdapterHop1PureSat_queriesIn_active
  cliAdapterHop1PureSat_static_bounds cliHop1Transducer e2eBhAdapterCodecSat hop1ActiveTag hop1EMF
  hop1EMF_extOKOn hop1KFuel0 hop1KFuel1 hop1OnlyBhQBufOK hop1PureOpOK hop1StepMax
  hop1_split_cost_le_two_stepCostMin lawful_bhGADomain noSamples_cliAdapterHop1Atomic
  pureAdapterRedOf_handle_eval_eq redOps_isInl_cliAdapterHop1Atomic
  redOps_isLeft_cliAdapterHop1Prog simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhAnsBudgetTight_le_sessionGameAnsBound
  bhGoodAns hop1HonestW isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Atomic
  cliAdapterHop1Handle cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch
  cliDslBA_hop1 stepBaseMirrorHop1Expr)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  bhAnsBudgetTight deqOnAnsPred eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (concreteCompileComp_okAtOn_on
  gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp phaseOKG_mono_rel ramPhaseHaltsAt_of_stepAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhDfltWF_short_and_wf)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
  (shortAnsNonemptyAt_bh)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery
  lawful_keyIndResponse)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length
  wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt hp2Kind hp2Kind_mono)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (adapterCodecHom adapterIfaceHom adapterOpsHom
  castCompCtx castDen cast_toVal_ιSort mapComp mapComp_eval mapCostedReduction mapEnv mapTy
  mapTy_ιSort_denote toAtomicVal toDen toVal ιPureOp ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm cliAdapterIjArm
  cliAdapterStateTy cliAdapterTrArm)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (cliAdapterChArmTbl cliAdapterDlArmTbl
  cliAdapterIjArmTbl cliAdapterTrArmTbl cliQuery)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterNoneSmRespExpr)

local instance instBitCodecWRevDh (S : Setup) (ℓ : ℕ) :
    BitCodec ((MPrimGA ℓ X25519Pt + BhGA S ℓ).Range (.inr (.inl (.inl .revealDhSecrets)))) :=
  inferInstanceAs (BitCodec KeyIndResponse)

/-! ## §1. HNDL Wire & Answer Budgets and `simMPrimAdv` Transport -/

private theorem simulateQ_restrictAnsPred_liftM_probComp_h {ι α : Type} {W : OracleSpec ι}
    (P : (q : W.Domain) → W.Range q → Prop) (c : ProbComp α) :
    simulateQ (restrictAnsPred (spec := W) P) (liftM c : OracleComp (unifSpec + W) α) =
      (liftM c : OracleComp (unifSpec + specAnsPred W P) α) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      simp only [liftM_bind, simulateQ_bind]
      change (query (spec := unifSpec + specAnsPred W P) (.inl u) >>= fun r =>
          simulateQ (restrictAnsPred (spec := W) P) (liftM (mx r))) =
        (query (spec := unifSpec + specAnsPred W P) (.inl u) >>= fun r => liftM (mx r))
      exact bind_congr fun r => ih r

public section

section HndlBudgets

/-- Unified HNDL CLI wire length bound: lifts `n` by the exact `.dhSecretsResp` payload slack
`290 * min (min bK.q_on bK.q_total) S.N_dh` so `hndlKeyIndAnsBound S bK n ≤
sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)`. -/
@[expose] def hndlCliWireBound (S : Setup) (b : QueryBudget) (qStart n : ℕ) : ℕ :=
  let bK := keyIndReductionBudget S qStart b
  n + 290 * min (min bK.q_on bK.q_total) S.N_dh

/-- Per-query answer-bit budget on `keyIndSpec S` for HNDL: `290 * n_dh + 2 ^ 17` on
`.revealDhSecrets` and `2 ^ 17` on all other `KeyIndQuery` constructors. -/
@[expose] def hndlKeyIndAnsBudget (S : Setup) (bK : QueryBudget) : KeyIndQuery S → ℕ
  | .revealDhSecrets => 290 * min (min bK.q_on bK.q_total) S.N_dh + 2 ^ 17
  | _ => 2 ^ 17

/-- Per-query answer-bit budget on `BhG S ℓ` for HNDL: equals `bhAnsBudgetTight S ℓ` everywhere
except `.inl (.inl .revealDhSecrets)`, where it permits `290 * n_dh + 2 ^ 17` bits. -/
@[expose] def hndlBhAnsBudget (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (BhG S ℓ).Domain → ℕ
  | .inl (.inl .revealDhSecrets) =>
      let bK := keyIndReductionBudget S qStart b
      290 * min (min bK.q_on bK.q_total) S.N_dh + 2 ^ 17
  | gq => bhAnsBudgetTight S ℓ gq

/-- HNDL good-answer predicate on `BhG S ℓ`: `ShortAnsAt` under `hndlBhAnsBudget` plus
`BhAnsWordWFSat w S ℓ`. -/
@[expose] def hndlBhGoodAns (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (q : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range q) : Prop :=
  ShortAnsAt (BhG S ℓ) (hndlBhAnsBudget S ℓ b qStart) q a ∧ BhAnsWordWFSat w S ℓ q a

/-- Honest answer predicate on `MPrimGA ℓ X25519Pt + BhGA S ℓ` for HNDL Hop-1. -/
abbrev hndlHop1HonestW (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop
  | .inl mq, a => ShortAnsAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) mq a
  | .inr bq, a => hndlBhGoodAns w S ℓ b qStart bq a

theorem hndlBhAnsBudget_eq_tight_of_ne (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    {bq : (BhG S ℓ).Domain} (hne : bq ≠ .inl (.inl .revealDhSecrets)) :
    hndlBhAnsBudget S ℓ b qStart bq = bhAnsBudgetTight S ℓ bq := by
  rcases bq with (kq | cq) | sm
  · cases kq with | revealDhSecrets => exact absurd rfl hne | _ => rfl
  · rfl
  · rfl

theorem bhAnsBudgetTight_le_hndlBhAnsBudget (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (bq : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ bq ≤ hndlBhAnsBudget S ℓ b qStart bq := by
  by_cases h : bq = .inl (.inl .revealDhSecrets)
  · subst h; bound_solve [hndlBhAnsBudget, bhAnsBudgetTight]
  · rw [hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart h]

theorem hndlBhAnsBudget_le_sessionGameAnsBound (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart n : ℕ) (bq : (BhG S ℓ).Domain) :
    hndlBhAnsBudget S ℓ b qStart bq ≤
      sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n) := by
  by_cases h : bq = .inl (.inl .revealDhSecrets)
  · subst h; bound_solve [hndlBhAnsBudget, hndlCliWireBound, sessionGameAnsBound, sessionAnsSlack]
  · rw [hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart h]
    exact bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep (hndlCliWireBound S b qStart n) bq

theorem hndlKeyIndAnsBudget_le_hndlKeyIndAnsBound (S : Setup) (bK : QueryBudget) {n : ℕ}
    (hn : 2 ^ 16 ≤ n) (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudget S bK kq ≤ hndlKeyIndAnsBound S bK n := by
  cases kq <;> bound_solve [hndlKeyIndAnsBudget, hndlKeyIndAnsBound]

theorem hndlKeyIndAnsBound_le_sessionGameAnsBound (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart n : ℕ) :
    hndlKeyIndAnsBound S (keyIndReductionBudget S qStart b) n ≤
      sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n) := by
  bound_solve [hndlKeyIndAnsBound, hndlCliWireBound, sessionGameAnsBound, sessionAnsSlack]

theorem hndlCliWireBound_ge_self (S : Setup) (b : QueryBudget) (qStart n : ℕ) :
    n ≤ hndlCliWireBound S b qStart n := by
  bound_solve [hndlCliWireBound]

theorem shortAnsNonemptyAt_hndlBh (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    ShortAnsNonemptyAt (BhGA S ℓ) (hndlBhAnsBudget S ℓ b qStart) :=
  shortAnsNonemptyAt_bh (bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart)

theorem shortAnsNonemptyAt_hndlKeyInd (S : Setup) (bK : QueryBudget) :
    ShortAnsNonemptyAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) := by
  intro kq
  refine ⟨.noneResp, ?_⟩
  change (BitCodec.encode kq ++ BitCodec.encode KeyIndResponse.noneResp).length ≤
    (BitCodec.encode kq).length + hndlKeyIndAnsBudget S bK kq
  have h0 := (bhDfltWF_short_and_wf 64 S 0 (.inl (.inl kq))).1
  have hNone : (BitCodec.encode KeyIndResponse.noneResp).length ≤ 2 ^ 17 := by
    change (BitCodec.encode (.inl (.inl kq) : (BhG S 0).Domain) ++
        BitCodec.encode KeyIndResponse.noneResp).length ≤
      (BitCodec.encode (.inl (.inl kq) : (BhG S 0).Domain)).length + 2 ^ 17 at h0
    rw [List.length_append] at h0; omega
  rw [List.length_append]
  cases kq <;> bound_solve [hndlKeyIndAnsBudget]

/-- Transport `simulateQ (restrictHonest (hndlHop1HonestW ...))` equality on
`MPrimGA ℓ X25519Pt + BhGA S ℓ` directly to `eqOnAnsPred (hndlBhGoodAns w S ℓ b qStart)` after
`simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))`. -/
theorem eqOnAnsPred_simMPrimAdv_of_restrictHonest_hndl {w : ℕ} (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart : ℕ) (P₀ : _root_.SignalPqxdh.Primitives)
    (hP : CryptoWellFormedPrimitivesδ P₀) (hSpqr : SpqrOutBounded P₀)
    {α : Type} {Y₁ Y₂ : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α}
    (hEqH :
      simulateQ (restrictHonest (hndlHop1HonestW w S ℓ b qStart)) Y₁ =
      simulateQ (restrictHonest (hndlHop1HonestW w S ℓ b qStart)) Y₂) :
    let MP := cliModelPrimsA ℓ P₀
    eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₁)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y₂) := by
  let MP := cliModelPrimsA ℓ P₀
  let honestW := hndlHop1HonestW w S ℓ b qStart
  have hFit := mprim_shortAnsAt ℓ X25519Pt x25519Pt_encode_le_512 MP hP hSpqr
  let TgtSpec := unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart)
  let evalHonestMPrim :
      QueryImpl (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestW)
        (OracleComp TgtSpec)
    | .inl u => (query (spec := TgtSpec) (.inl u) : OracleComp TgtSpec (unifSpec.Range u))
    | .inr (.inl (.inl p)) =>
        (fun x : { a // MonadAttach.CanReturn (_root_.SignalPqxdh.primImpl MP.P p) a } =>
          (⟨x.1, hFit (.inl p) x.1 x.2⟩ : { a // honestW (.inl (.inl p)) a })) <$>
        (liftM (MonadAttach.attach (_root_.SignalPqxdh.primImpl MP.P p)) : OracleComp TgtSpec _)
    | .inr (.inl (.inr p)) =>
        (fun x : { a // MonadAttach.CanReturn
            (sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh
              MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p) a } =>
          (⟨x.1, hFit (.inr p) x.1 x.2⟩ : { a // honestW (.inl (.inr p)) a })) <$>
        (liftM (MonadAttach.attach
          (sessPrimImpl ℓ X25519Pt MP.sP.C MP.sP.K MP.sP.Dh
            MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)) : OracleComp TgtSpec _)
    | .inr (.inr bq) =>
        (query (spec := TgtSpec) (.inr bq) : OracleComp TgtSpec { a // honestW (.inr bq) a })
  have hFactor : ∀ (Y : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α),
      simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) Y) =
      simulateQ evalHonestMPrim (simulateQ (restrictHonest honestW) Y) := fun Y => by
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
    congr 1; funext q
    rcases q with u | ((p | p) | bq)
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsPred, restrictHonest, evalHonestMPrim]
    · simp only [QueryImpl.compose, simMPrimAdv, restrictHonest, simulateQ_map,
        simulateQ_spec_query, evalHonestMPrim, Functor.map_map]
      rw [simulateQ_restrictAnsPred_liftM_probComp_h, ← liftM_map]
      change liftM _ = liftM (Subtype.val <$> MonadAttach.attach _)
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp only [QueryImpl.compose, simMPrimAdv, restrictHonest, simulateQ_map,
        simulateQ_spec_query, evalHonestMPrim, Functor.map_map]
      rw [simulateQ_restrictAnsPred_liftM_probComp_h, ← liftM_map]
      change liftM _ = liftM (Subtype.val <$> MonadAttach.attach _)
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsPred, restrictHonest, evalHonestMPrim,
        Functor.map_map]; rfl
  dsimp only; unfold eqOnAnsPred; rw [hFactor Y₁, hFactor Y₂, hEqH]

end HndlBudgets

/-! ## §2. `hndlHop1Transducer` Definition, Static Lengths, Tight Relocation & Time Bounds -/

section TransducerDefs

/-- Base address of the `qStart`-word high-memory FS corruption-flag array `[corrBase, ramTime)`
reserved at the top of the RAM address space, strictly above all addresses touched by `R₁`. -/
@[expose] def hndlHop1CorrBase (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (n : ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) (b.q_total + qStart + qDR)
    (sessionIOBound ℓ qep n) - qStart

/-- Concrete native Word-RAM HNDL Hop-1 CLI adapter transducer wrapping `cliHop1Transducer`
read-only with `hndlHop1FsPrologue` (112 instructions) and `corrEpilogueCode` (12 instructions)
over 8 scratch registers `s0..s7` and the `qStart`-word corruption-flag array `[corrBase, ramTime)`. -/
@[expose] noncomputable def hndlHop1Transducer (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) : OracleRAMTransducer :=
  let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
  let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
    (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
  let nIO := sessionIOBound ℓ qep n
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n
  { r := numRegs + 8
    initP := liftRegs8 (r := numRegs) R₁.initP
    handleP :=
      hndlHop1FsPrologue (r := numRegs) w qStart corrBase ++
        shiftLift8 (r := numRegs) 112 R₁.handleP.dropLast ++
        corrEpilogueCode (r := numRegs) qStart corrBase (112 + (R₁.handleP.length - 1))
          ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩
    finishP := liftRegs8 (r := numRegs) R₁.finishP
    tInit := R₁.tInit
    tStep := R₁.tStep + 5 * (nIO + 1)
    tFin := R₁.tFin
    tStepK := [hop1KFuel0 S ℓ b qStart nIO + 5 * (nIO + 1), hop1KFuel1 nIO + (nIO + 1)] }

/-- Per-kind `stepMax` vector (`Fin 2 → ℕ`) for `hndlHop1Transducer`: uses `605` (online) and
`381` (`.roQuery`) of the `1024` `(nIO + 1)` budget (`1 + 605 + 381 + 36 = 1023 ≤ 1024`). -/
@[expose] def hndlHop1StepMax (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ) :
    Fin 2 → ℕ :=
  ![hop1KFuel0 S ℓ b qStart nIO + 5 * (nIO + 1) + ramKindIO w nIO,
    hop1KFuel1 nIO + (nIO + 1) + ramKindIO w nIO]

end TransducerDefs

end

section TransducerStaticAux

private def SmallInstr192 {r : ℕ} (i : RAMInstr (r + 8)) : Prop :=
  match i with
  | .const _ v => v < 2 ^ 192
  | .branch _ tgt => tgt < 2 ^ 18
  | .jump tgt => tgt < 2 ^ 18
  | .macro _ _ _ _ _ => False
  | _ => True

private theorem ramInstrBits_small192_le {r : ℕ} (hr : r ≤ 248) (i : RAMInstr (r + 8))
    (hi : SmallInstr192 i) : ramInstrBits i ≤ 425 := by
  have hReg : ∀ j : Fin (r + 8), _root_.MainSecurity.natFieldBits j.val ≤ 30 := fun j =>
    (natFieldBits_le_of_lt_pow (k := 12) (by omega)).trans (by decide)
  have hTgt : ∀ x < 2 ^ 18, _root_.MainSecurity.natFieldBits x ≤ 38 := fun x hx =>
    (natFieldBits_le_of_lt_pow (k := 18) hx).trans (by decide)
  cases i with
  | const d v =>
      dsimp only [ramInstrBits]
      have := hReg d
      have : _root_.MainSecurity.natFieldBits v ≤ 386 :=
        (natFieldBits_le_of_lt_pow (k := 192) hi).trans (by decide)
      omega
  | branch cond tgt =>
      cases cond with
      | eq a b | lt a b =>
          dsimp only [ramInstrBits]; have := hReg a; have := hReg b; have := hTgt tgt hi; omega
  | jump tgt => dsimp only [ramInstrBits]; have := hTgt tgt hi; omega
  | copy d s | load d s | store d s | halt d s | rand d s =>
      dsimp only [ramInstrBits]; have := hReg d; have := hReg s; omega
  | bin _ d a b =>
      dsimp only [ramInstrBits]; have := hReg d; have := hReg a; have := hReg b; omega
  | query p l o ol =>
      dsimp only [ramInstrBits]; have := hReg p; have := hReg l; have := hReg o; have := hReg ol; omega
  | «macro» _ _ _ _ _ => exact False.elim hi

private theorem ramInstrBits_small192_sum_le {r : ℕ} (hr : r ≤ 248)
    (xs : List (RAMInstr (r + 8))) (hAll : xs.Forall SmallInstr192) :
    (xs.map ramInstrBits).sum ≤ xs.length * 425 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.forall_cons, List.map_cons, List.sum_cons, List.length_cons] at hAll ⊢
      have := ramInstrBits_small192_le hr a hAll.1
      have := ih hAll.2
      omega

private theorem ramInstrBits_hndlHop1FsPrologue_le {r w qStart corrBase : ℕ}
    (hr : r ≤ 248) (hw192 : w ≤ 192) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192) :
    ((hndlHop1FsPrologue (r := r) w qStart corrBase).map ramInstrBits).sum ≤ 50000 := by
  have hSum := ramInstrBits_small192_sum_le hr (hndlHop1FsPrologue (r := r) w qStart corrBase) (by
    have h192 : 8192 < (2 : ℕ) ^ 192 := by bound_solve
    have h18 : 2048 < (2 : ℕ) ^ 18 := by bound_solve
    unfold hndlHop1FsPrologue scanSmGuardCode corrHandlerCode revDhHandlerCode
      RamGadgets.shiftPrefixCode
    simp only [List.cons_append, List.nil_append, List.Forall, SmallInstr192, true_and, and_true]
    repeat (apply And.intro; · omega)
    omega)
  rw [hndlHop1FsPrologue_length] at hSum; omega

private theorem ramInstrBits_corrEpilogueCode_le {r qStart corrBase epPC : ℕ} {ptr len : Fin r}
    (hr : r ≤ 248) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192)
    (hep : epPC + 11 < 2 ^ 18) :
    ((corrEpilogueCode (r := r) qStart corrBase epPC ptr len).map ramInstrBits).sum ≤ 6000 := by
  have hSum := ramInstrBits_small192_sum_le hr
    (corrEpilogueCode (r := r) qStart corrBase epPC ptr len) (by
      have h192 : 8192 < (2 : ℕ) ^ 192 := by bound_solve
      unfold corrEpilogueCode
      simp only [List.Forall, SmallInstr192, true_and, and_true]
      repeat (apply And.intro; · omega)
      omega)
  rw [corrEpilogueCode_length] at hSum; omega

private theorem getD_two_zero (a b d : ℕ) : [a, b].getD 0 d = a := rfl
private theorem getD_two_one (a b d : ℕ) : [a, b].getD 1 d = b := rfl

private theorem width_ramTime_bounds {w T_ram nIO : ℕ} (qStart : ℕ)
    (hwWin : RAMWordWindow w) (hW : RAMWidthOK w (16 * T_ram) nIO) (hqLe : qStart ≤ T_ram) :
    (16 * T_ram + nIO + 1) * (w + 1) < 2 ^ w ∧
    T_ram < 2 ^ 192 ∧ qStart ≤ 2 ^ (w - 2) ∧ qStart < 2 ^ 192 := by
  have hW_lt : (16 * T_ram + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hwWin.2
  have hMul : 16 * T_ram + nIO + 1 ≤ (16 * T_ram + nIO + 1) * (w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hPowEq : 4 * 2 ^ (w - 2) = 2 ^ w := by
    have hw2 : 2 ≤ w := le_trans (by decide) hwWin.1
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_sub_of_le hw2]
  exact ⟨hW_lt, by omega, by omega, by omega⟩

private theorem stepFuel_two_le {ι : Type} {G : OracleSpec ι} (w tS k0 k1 : ℕ)
    (gc : _root_.MainSecurity.GameWireCodec G) (gq : G.Domain) (bound : Fin 2 → ℕ)
    (k : Fin 2) (hk : gc.kind gq = k.val)
    (h0 : k = 0 → k0 + runnerIOK * ((gc.encQ gq).length / w + 1) ≤ bound 0)
    (h1 : k = 1 → k1 + runnerIOK * ((gc.encQ gq).length / w + 1) ≤ bound 1) :
    stepFuel w tS [k0, k1] gc gq ≤ bound k := by
  unfold stepFuel; rw [hk]
  rcases k with ⟨kval, hklt⟩
  match kval, hklt with
  | 0, _ => exact (Nat.min_le_right _ _).trans (by rw [getD_two_zero]; exact h0 rfl)
  | 1, _ => exact (Nat.min_le_right _ _).trans (by rw [getD_two_one]; exact h1 rfl)

private theorem hndlHop1Wrap_reloc_aux {r w qStart corrBase : ℕ} {ptr len : Fin r}
    (hr : r ≤ 248) (hw192 : w ≤ 192) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192)
    (pI pH pF : RAMProgram r)
    (hReloc1 : relocPhaseBitsTight pI + relocPhaseBitsTight pH + relocPhaseBitsTight pF ≤ 126500000)
    (hLH1 : pH.length ≤ 91267) :
    relocPhaseBitsTight (liftRegs8 pI) +
      relocPhaseBitsTight
        (hndlHop1FsPrologue w qStart corrBase ++
          shiftLift8 112 pH.dropLast ++
          corrEpilogueCode qStart corrBase (112 + (pH.length - 1)) ptr len) +
      relocPhaseBitsTight (liftRegs8 pF) ≤ 129000000 := by
  have hI := liftRegs8_relocPhaseBitsTight_le hr pI
  have hH := prepend_dropLast_append_relocPhaseBitsTight_le hr
    (pre := hndlHop1FsPrologue (r := r) w qStart corrBase)
    (post := corrEpilogueCode (r := r) qStart corrBase (112 + (pH.length - 1)) ptr len)
    (by rw [hndlHop1FsPrologue_length, corrEpilogueCode_length]; decide) pH
  have hF := liftRegs8_relocPhaseBitsTight_le hr pF
  have hPreBits := ramInstrBits_hndlHop1FsPrologue_le hr hw192 hq192 hcb192
  have hPostBits := ramInstrBits_corrEpilogueCode_le (epPC := 112 + (pH.length - 1))
    (ptr := ptr) (len := len) hr hq192 hcb192 (by bound_solve)
  rw [hndlHop1FsPrologue_length, corrEpilogueCode_length,
    hndlHop1FsPrologue_querySites w qStart corrBase 0,
    hndlHop1FsPrologue_haltSites w qStart corrBase 0,
    corrEpilogueCode_querySites qStart corrBase (112 + (pH.length - 1)) ptr len 0,
    corrEpilogueCode_haltSites qStart corrBase (112 + (pH.length - 1)) ptr len 0] at hH
  omega

private theorem hndlHop1Wrap_time_aux (w nIO qTot c1_exec cI cH cF tInit tFin k0 k1 : ℕ)
    (counts : Fin 2 → ℕ) (hw64 : 64 ≤ w) (hnIO512 : 512 ≤ nIO)
    (hc0 : counts 0 ≤ qTot) (hc1 : counts 1 ≤ qTot)
    (hCost2 : (cI + cF) + counts 0 * cH + counts 1 * 200 ≤ 2 * c1_exec)
    (hFixFuel : tInit + tFin ≤ 16384 * (cI + cF) + ((qTot + 1) * (nIO + 1) + 1024))
    (hk0 : k0 = 16384 * cH + 600 * (nIO + 1))
    (hk1 : k1 = 16384 * 200 + 380 * (nIO + 1)) :
    let stepMax : Fin 2 → ℕ :=
      ![k0 + 5 * (nIO + 1) + ramKindIO w nIO, k1 + (nIO + 1) + ramKindIO w nIO]
    tInit + (∑ k : Fin 2, counts k * stepMax k) + tFin ≤ ramTime c1_exec qTot nIO := by
  intro stepMax
  have hVec : (∑ k : Fin 2, counts k * stepMax k) =
      counts 0 * (k0 + 5 * (nIO + 1) + ramKindIO w nIO) +
      counts 1 * (k1 + (nIO + 1) + ramKindIO w nIO) := by simp [Fin.sum_univ_two, stepMax]
  have hio := hio_of_scaled w nIO qTot counts hw64 hnIO512 hc0 hc1
    (XF := (qTot + 1) * (nIO + 1) + 1024)
    (Xa := 605 * (nIO + 1)) (Xb := 381 * (nIO + 1))
    (kF := 1) (kF0 := 1024) (kA := 605) (kB := 381)
    (by simp) le_rfl le_rfl (by decide) le_rfl
  have eRam : ramTime c1_exec qTot nIO = 65536 * c1_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hmul0 : ∀ a b c d : ℕ, a * (16384 * b + 600 * c + 5 * c + d) =
      16384 * (a * b) + a * (605 * c + d) := fun a b c d => by nat_ring
  have hmul1 : ∀ a c d : ℕ, a * (16384 * 200 + 380 * c + c + d) =
      16384 * (a * 200) + a * (381 * c + d) := fun a c d => by nat_ring
  rw [hVec, eRam, hk0, hk1, hmul0, hmul1]
  have hC := Nat.mul_le_mul_left 16384 hCost2
  omega

private theorem adapterWire_game_kind (S : Setup) (ℓ : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl

private theorem adapterWire_game_encQ_len (S : Setup) (ℓ : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    ((adapterWire S ℓ).game.encQ gq).length = (BitCodec.encode gq).length := rfl

private theorem hndlHop1Wrap_stepLe_aux {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (gc : _root_.MainSecurity.GameWireCodec G) (kindFn : G.Domain → Fin 2)
    (hKind : ∀ gq, gc.kind gq = (kindFn gq).val)
    (hEnc : ∀ gq, (gc.encQ gq).length = (BitCodec.encode gq).length)
    (w n nIO tStep k0 k1 : ℕ) (hn : n ≤ nIO) :
    let stepMax : Fin 2 → ℕ := ![k0 + 5 * (nIO + 1) + ramKindIO w nIO, k1 + (nIO + 1) + ramKindIO w nIO]
    ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w (tStep + 5 * (nIO + 1)) [k0 + 5 * (nIO + 1), k1 + (nIO + 1)]
        gc gq ≤ stepMax (kindFn gq) := by
  intro stepMax gq hlen
  have hnLe : (BitCodec.encode gq).length ≤ nIO := le_trans hlen hn
  have hioGq : runnerIOK * ((gc.encQ gq).length / w + 1) ≤ ramKindIO w nIO := by
    rw [hEnc]; dsimp only [ramKindIO]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hnLe) 1)
  exact stepFuel_two_le w (tStep + 5 * (nIO + 1)) (k0 + 5 * (nIO + 1)) (k1 + (nIO + 1))
    gc gq stepMax (kindFn gq) (hKind gq)
    (fun _ => Nat.add_le_add_left hioGq _) (fun _ => Nat.add_le_add_left hioGq _)

private theorem hndlHop1Wrap_static_of_opaque (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hq192 : qStart < 2 ^ 192) (hcb192 : hndlHop1CorrBase S ℓ qep b qStart qs n < 2 ^ 192)
    (R₁ : OracleRAMTransducer) (hr1 : R₁.r = numRegs)
    (hReloc1 : relocTransducer1BitsTight R₁ ≤ 126500000)
    (hLI1 : R₁.initP.length ≤ 340) (hLH1 : R₁.handleP.length ≤ 91267) (hLF1 : R₁.finishP.length ≤ 114)
    (cI cH cF : ℕ)
    (hCost2 : (cI + cF) +
      bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 0 * cH +
      bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFixFuel : R₁.tInit + R₁.tFin ≤
      16384 * (cI + cF) +
        ((b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1) * (sessionIOBound ℓ qep n + 1) + 1024))
    (k0 k1 : ℕ)
    (hk0 : k0 = 16384 * cH + 600 * (sessionIOBound ℓ qep n + 1))
    (hk1 : k1 = 16384 * 200 + 380 * (sessionIOBound ℓ qep n + 1)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n
    let stepMax : Fin 2 → ℕ :=
      ![k0 + 5 * (nIO + 1) + ramKindIO w nIO, k1 + (nIO + 1) + ramKindIO w nIO]
    let R_h : OracleRAMTransducer :=
      { r := R₁.r + 8
        initP := liftRegs8 R₁.initP
        handleP :=
          hndlHop1FsPrologue w qStart corrBase ++
            shiftLift8 112 R₁.handleP.dropLast ++
            corrEpilogueCode qStart corrBase (112 + (R₁.handleP.length - 1))
              ⟨13, hr1.symm ▸ lt13_numRegs⟩ ⟨14, hr1.symm ▸ lt14_numRegs⟩
        finishP := liftRegs8 R₁.finishP
        tInit := R₁.tInit
        tStep := R₁.tStep + 5 * (nIO + 1)
        tFin := R₁.tFin
        tStepK := [k0 + 5 * (nIO + 1), k1 + (nIO + 1)] }
    R_h.r ≤ 256 ∧ relocTransducer1BitsTight R_h ≤ 129000000 ∧
    R_h.initP.length ≤ 340 ∧ R_h.handleP.length ≤ 91390 ∧ R_h.finishP.length ≤ 114 ∧
    R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R_h.tStep R_h.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  intro qDR qTot nIO c1_exec counts corrBase stepMax R_h
  have hr1_248 : R₁.r ≤ 248 := by rw [hr1]; unfold numRegs; decide
  have hLH : R_h.handleP.length ≤ 91390 := by
    dsimp only [R_h]
    rw [List.length_append, List.length_append, hndlHop1FsPrologue_length,
      RamGadgets.shiftLift8_length, List.length_dropLast, corrEpilogueCode_length]
    omega
  have hnIO512 : 512 ≤ nIO := by
    dsimp only [nIO, sessionIOBound, sessionGameAnsBound, sessionAnsSlack]
    omega
  have hnLeIO : n ≤ nIO := Nat.le_trans (Nat.le_add_right n _) (Nat.le_add_right _ _)
  have hStepLe := hndlHop1Wrap_stepLe_aux (adapterWire S ℓ).game bhQueryKind
    (adapterWire_game_kind S ℓ) (adapterWire_game_encQ_len S ℓ) w n nIO R₁.tStep k0 k1 hnLeIO
  exact ⟨by dsimp only [R_h]; omega,
    hndlHop1Wrap_reloc_aux hr1_248 hwWin.2 hq192 hcb192 R₁.initP R₁.handleP R₁.finishP hReloc1 hLH1,
    by dsimp only [R_h, liftRegs8]; rw [RamGadgets.shiftLift8_length]; exact hLI1,
    hLH,
    by dsimp only [R_h, liftRegs8]; rw [RamGadgets.shiftLift8_length]; exact hLF1,
    hndlHop1Wrap_time_aux w nIO qTot c1_exec cI cH cF R₁.tInit R₁.tFin k0 k1 counts
      hwWin.1 hnIO512 (by dsimp [counts, bhKindCounts, qTot]; omega)
      (by dsimp [counts, bhKindCounts, qTot]; omega) hCost2 hFixFuel hk0 hk1,
    hStepLe⟩

end TransducerStaticAux

public section

theorem hndlHop1Transducer_static_bounds (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let stepMax := hndlHop1StepMax w S ℓ b qStart nIO
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n hwWin hS hℓ hW
    R_h.r ≤ 256 ∧
    relocTransducer1BitsTight R_h ≤ 129000000 ∧
    R_h.initP.length ≤ 340 ∧
    R_h.handleP.length ≤ 91390 ∧
    R_h.finishP.length ≤ 114 ∧
    R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R_h.tStep R_h.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  have hB := hndlHop1Base_relocBitsTight_le S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hqLe := hndlHop1Base_corrBase_gt_HB S ℓ qep b qStart qs n
  obtain ⟨_, hRamLt192, _, hq192⟩ := width_ramTime_bounds qStart hwWin hW (by omega)
  have hcb192 : hndlHop1CorrBase S ℓ qep b qStart qs n < 2 ^ 192 := by
    dsimp only [hndlHop1CorrBase]; omega
  exact hndlHop1Wrap_static_of_opaque S ℓ qep b qStart qs w n hwWin hq192 hcb192
    (cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ)
      (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW))
    rfl hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle.cost
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost
    (hop1_split_cost_le_two_stepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
    (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).ok.2.2.2.2.2.2.1
    (hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (hop1KFuel1 (sessionIOBound ℓ qep n)) rfl rfl

end

/-! ## §3. `hndlHop1FsPrologue` 4-Way Dispatch & Invariant Preservation -/

private theorem prologue_setS7_jump112 {r w qStart T S : ℕ} {memOK : Finset ℕ → Prop}
    {p : RAMProgram (r + 8)} {c : RAMCfg (r + 8)}
    (hp0 : p[c.pc]? = some (.const s7 qStart)) (hp1 : p[c.pc + 1]? = some (.jump 112))
    (hFit : Fits w qStart) (ht : c.time + 2 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    let cEnd := { c with pc := 112, data := c.data.set s7 qStart, time := c.time + 2 }
    PureExec w T S memOK p 2 c cEnd ∧ cEnd.pc = 112 ∧ qStart ≤ cEnd.data.regs s7 ∧
    cEnd.data.mem = c.data.mem ∧ cEnd.touched = c.touched ∧ cEnd.queries = c.queries ∧
    (∀ j : Fin r, cEnd.data.regs (emb8 j) = c.data.regs (emb8 j)) := by
  intro cEnd
  have eA := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) hp0 hFit (by omega) hs hm
  set c1 := { c with pc := c.pc + 1, data := c.data.set s7 qStart, time := c.time + 1 }
  have eB := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c1) hp1 (by dsimp [c1]; omega) hs hm
  exact ⟨eA.trans eB, rfl, by simp [cEnd, RAMData.set], rfl, rfl, rfl, fun j => by
    simp [cEnd, RAMData.set, show emb8 j ≠ s7 from Fin.ne_of_val_ne (by dsimp [emb8, s7]; omega)]⟩

public section

/-- Deterministic step upper bound for `hndlHop1FsPrologue` dispatch on `gq`. -/
@[expose] def hndlHop1FsPrologueSteps {S : Setup} {ℓ : ℕ} : (BhCliGA S ℓ).Domain → ℕ
  | .inl _ => 14
  | .inr gInr => 4 * (BitCodec.encode (Sum.inr gInr : (BhCliGA S ℓ).Domain)).length + 4506

/-- **4-way deterministic dispatch of `hndlHop1FsPrologue w qStart corrBase`:**
executes pure read-only prologue instructions (zero memory writes, preserving all `emb8` registers
and all `< corrBase` touched addresses) and lands at:
* `pc = 78` (`revDhHandlerCode`) in `≤ 14` steps when `gq = .inl (.inl .revealDhSecrets)`;
* `pc = 73` (`corrHandlerCode`) in `≤ 4 * bs.length + 4506` steps when `gq = .inr ⟨i, .inl _⟩`
  with `i < qStart` and `mem[corrBase + i] ≠ 0`;
* `pc = 112` (`shiftLift8 112 R₁.handleP.dropLast`) with `s7 = i` (if `i < qStart`) or
  `qStart ≤ s7` (if `qStart ≤ i`) when `gq = .inr ⟨i, .inr _⟩` (`SM.corr`);
* `pc = 112` with `qStart ≤ s7` on all other queries! -/
theorem hndlHop1FsPrologue_dispatch {S : Setup} {ℓ r w qStart corrBase T S_mem : ℕ}
    {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hPre : ∀ j < 112, p[j]? = (hndlHop1FsPrologue (r := r) w qStart corrBase)[j]?)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hQStartPow : qStart ≤ 2 ^ (w - 2))
    (hFitCorrEnd : Fits w (corrBase + qStart))
    (gq : (BhCliGA S ℓ).Domain)
    (hFitLen : Fits w (BitCodec.encode gq).length)
    (c : RAMCfg (r + 8)) (hpc : c.pc = 0)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S_mem) (hBaseMem : memOK touchedBase)
    (hSub : c.touched ⊆ touchedBase)
    (hCorrTch : ∀ k < qStart, corrBase + k ∈ touchedBase)
    (hInTch : Finset.range (wordsFor w (BitCodec.encode gq).length + 1) ⊆ c.touched)
    (hMem0 : c.data.mem 0 = (BitCodec.encode gq).length)
    (hMemW : ∀ j < wordsFor w (BitCodec.encode gq).length,
      c.data.mem (1 + j) = (packBits w (BitCodec.encode gq)).getD j 0)
    (hTime : c.time + hndlHop1FsPrologueSteps gq ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ hndlHop1FsPrologueSteps gq ∧
      PureExec w T S_mem memOK p steps c c' ∧
      c'.data.mem = c.data.mem ∧
      c'.touched ⊆ touchedBase ∧
      (∀ a < corrBase, a ∈ c'.touched ↔ a ∈ c.touched) ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧
      c'.queries = c.queries ∧
      (match gq with
      | .inl (.inl .revealDhSecrets) => c'.pc = 78
      | .inr ⟨i, .inl _⟩ =>
          if i < qStart ∧ c.data.mem (corrBase + i) ≠ 0 then
            c'.pc = 73
          else
            c'.pc = 112 ∧ qStart ≤ c'.data.regs s7
      | .inr ⟨i, .inr _⟩ =>
          c'.pc = 112 ∧
          (i < qStart → c'.data.regs s7 = i) ∧
          (qStart ≤ i → qStart ≤ c'.data.regs s7)
      | _ => c'.pc = 112 ∧ qStart ≤ c'.data.regs s7) := by
  let bs := BitCodec.encode gq
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFitW : Fits w w := Nat.lt_two_pow_self
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide) hPow64
  have hFit12 : Fits w 12 := lt_of_lt_of_le (by decide) hPow64
  have hFit884 : Fits w 884 := lt_of_lt_of_le (by decide) hPow64
  have hFitQStart : Fits w qStart := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hCard : c.touched.card ≤ S_mem := le_trans (Finset.card_le_card hSub) hBaseCard
  have hMemOK : memOK c.touched := hMemMono _ _ hSub hBaseMem
  have hBsPos : 0 < bs.length := by rcases gq with _ | _ <;> (change 0 < (_ :: _).length; simp)
  have hWfPos : 0 < wordsFor w bs.length := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
  have h0Tch : 0 ∈ c.touched := hInTch (Finset.mem_range.mpr (by omega))
  have h1Tch : 1 ∈ c.touched := hInTch (Finset.mem_range.mpr (by dsimp only [bs] at hWfPos; omega))
  have hT6 : c.time + 6 ≤ T := by
    rcases gq with _ | _ <;> dsimp only [hndlHop1FsPrologueSteps] at hTime <;> omega
  let code0 : List (RAMInstr (r + 8)) :=
    [.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2]
  have hFetch0 : ∀ j < code0.length, p[c.pc + j]? = code0[j]? := fun j hj => by
    rw [hpc, Nat.zero_add, hPre j (by dsimp [code0] at hj; omega)]
    have : j < 5 := hj
    interval_cases j <;> rfl
  have hOK0 : pureSeqOK w c.touched code0 c := by
    dsimp only [code0, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, _root_.MainSecurity.RAMBinOp.eval]
    refine ⟨hFit0, by simpa using h0Tch, hFit1, by simpa using h1Tch, ?_, trivial⟩
    have hNe23 : (s2 (r := r)) ≠ s3 := Fin.ne_of_val_ne (by dsimp [s2, s3]; omega)
    simp only [Function.update_self, Function.update_of_ne hNe23, Nat.and_one_is_mod]
    exact lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hFit1
  have e05 : PureExec w T S_mem memOK p 5 c (runPureSeq code0 c) :=
    pureExec_runPureSeq_eq hCard hMemOK code0 c hFetch0 rfl (by dsimp [code0]; omega) hOK0
  set c5 := runPureSeq code0 c
  have hc5pc : c5.pc = 5 := by dsimp [c5, code0, runPureSeq, pureSeqStep]; omega
  have hc5t : c5.time = c.time + 5 := rfl
  have hc5mem : c5.data.mem = c.data.mem := rfl
  have hc5tch : c5.touched = c.touched := RamGadgetsExec.runPureSeq_touched_eq code0 c hOK0 rfl
  have hc5q : c5.queries = c.queries := rfl
  have hs1_5 : c5.data.regs s1 = bs.length := by
    have h14 : (s1 (r := r)) ≠ s4 := Fin.ne_of_val_ne (by simp [s1, s4])
    have h13 : (s1 (r := r)) ≠ s3 := Fin.ne_of_val_ne (by simp [s1, s3])
    have h12 : (s1 (r := r)) ≠ s2 := Fin.ne_of_val_ne (by simp [s1, s2])
    dsimp only [c5, code0, runPureSeq, pureSeqStep, RAMData.set]
    simp only [Function.update_of_ne h14, Function.update_of_ne h13, Function.update_of_ne h12,
      Function.update_self, hMem0, bs]
  have hs2_5 : c5.data.regs s2 = 1 := by
    have h24 : (s2 (r := r)) ≠ s4 := Fin.ne_of_val_ne (by simp [s2, s4])
    have h23 : (s2 (r := r)) ≠ s3 := Fin.ne_of_val_ne (by simp [s2, s3])
    dsimp only [c5, code0, runPureSeq, pureSeqStep, RAMData.set]
    simp only [Function.update_of_ne h24, Function.update_of_ne h23, Function.update_self]
  have hs3_5 : c5.data.regs s3 = (packBits w bs).getD 0 0 := by
    have h34 : (s3 (r := r)) ≠ s4 := Fin.ne_of_val_ne (by simp [s3, s4])
    dsimp only [c5, code0, runPureSeq, pureSeqStep, RAMData.set]
    simp only [Function.update_of_ne h34, Function.update_self, hMemW 0 hWfPos, bs]
  have hs4_5 : c5.data.regs s4 = (packBits w bs).getD 0 0 &&& 1 := by
    have h23 : (s2 (r := r)) ≠ s3 := Fin.ne_of_val_ne (by simp [s2, s3])
    dsimp only [c5, code0, runPureSeq, pureSeqStep, RAMData.set, _root_.MainSecurity.RAMBinOp.eval]
    simp only [Function.update_self, Function.update_of_ne h23, hMemW 0 hWfPos, bs]
  have hemb5 : ∀ j : Fin r, c5.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
    have hj := j.isLt
    have he4 : emb8 j ≠ s4 := Fin.ne_of_val_ne (by dsimp [emb8, s4]; omega)
    have he3 : emb8 j ≠ s3 := Fin.ne_of_val_ne (by dsimp [emb8, s3]; omega)
    have he2 : emb8 j ≠ s2 := Fin.ne_of_val_ne (by dsimp [emb8, s2]; omega)
    have he1 : emb8 j ≠ s1 := Fin.ne_of_val_ne (by dsimp [emb8, s1]; omega)
    have he0 : emb8 j ≠ s0 := Fin.ne_of_val_ne (by dsimp [emb8, s0]; omega)
    dsimp only [c5, code0, runPureSeq, pureSeqStep, RAMData.set]
    simp only [Function.update_of_ne he4, Function.update_of_ne he3, Function.update_of_ne he2,
      Function.update_of_ne he1, Function.update_of_ne he0]
  have e5 := pureExec_branch_eq (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c5)
    (by rw [hc5pc]; exact hPre 5 (by decide)) (by omega) (hc5tch ▸ hCard) (hc5tch ▸ hMemOK)
  set c6 := { c5 with pc := if c5.data.regs s4 = c5.data.regs s2 then 14 else c5.pc + 1, time := c5.time + 1 }
  have e06 : PureExec w T S_mem memOK p 6 c c6 := e05.trans e5
  have hBit0 : c5.data.regs s4 = if bs.headD false then 1 else 0 := by
    rw [hs4_5, Nat.and_one_is_mod]
    have htb := RamGadgets.testBit_packBits_getD hw0 bs 0
    simp only [Nat.zero_div, Nat.zero_mod, Nat.testBit_zero] at htb
    have hHead : bs.getD 0 false = bs.headD false := by cases bs <;> rfl
    rw [hHead] at htb
    rcases Nat.mod_two_eq_zero_or_one ((packBits w bs).getD 0 0) with h0 | h1
    · rw [h0] at htb ⊢; rw [show bs.headD false = false by simpa using htb.symm]; rfl
    · rw [h1] at htb ⊢; rw [show bs.headD false = true by simpa using htb.symm]; rfl
  rcases gq with gInl | ⟨i, sq⟩
  · dsimp only [hndlHop1FsPrologueSteps] at hTime ⊢
    have hpc6 : c6.pc = 6 := by
      dsimp [c6]; rw [hBit0, show bs.headD false = false from rfl, hs2_5]; simp [hc5pc]
    have e6 := pureExec_const (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c6)
      (by rw [hpc6]; exact hPre 6 (by decide)) hFit12 (by dsimp [c6]; omega) (hc5tch ▸ hCard) (hc5tch ▸ hMemOK)
    set c7 := { c6 with pc := c6.pc + 1, data := c6.data.set s4 12, time := c6.time + 1 }
    have e7 := pureExec_branch_eq (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c7)
      (by have : c7.pc = 7 := by dsimp [c7]; omega
          rw [this]; exact hPre 7 (by decide)) (by dsimp [c7, c6]; omega) (hc5tch ▸ hCard) (hc5tch ▸ hMemOK)
    set c8 := { c7 with pc := if c7.data.regs s1 = c7.data.regs s4 then 10 else c7.pc + 1, time := c7.time + 1 }
    have e08 : PureExec w T S_mem memOK p 8 c c8 := (e06.trans e6).trans e7
    have hs1_7 : c7.data.regs s1 = bs.length := by
      have h14 : (s1 (r := r)) ≠ s4 := Fin.ne_of_val_ne (by simp [s1, s4])
      dsimp only [c7, c6, RAMData.set]; rw [Function.update_of_ne h14]; exact hs1_5
    have hs4_7 : c7.data.regs s4 = 12 := by simp [c7, RAMData.set]
    have hRevIff : (bs.length = 12 ∧ (packBits w bs).getD 0 0 = 884) ↔ gInl = .inl .revealDhSecrets := by
      simpa [bs] using revDh_iff_len_word (S := S) (w := w) (by omega) (.inl gInl : (BhCliGA S ℓ).Domain)
    have hemb8 : ∀ j : Fin r, c8.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
      have hj := j.isLt; have he4 : emb8 j ≠ s4 := Fin.ne_of_val_ne (by dsimp [emb8, s4]; omega)
      dsimp only [c8, c7, c6, RAMData.set]; rw [Function.update_of_ne he4]; exact hemb5 j
    by_cases hLen12 : bs.length = 12
    · have hpc8 : c8.pc = 10 := by dsimp [c8]; rw [hs1_7, hs4_7, hLen12]; simp
      have e10 := pureExec_const (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c8)
        (by rw [hpc8]; exact hPre 10 (by decide)) hFit884 (by dsimp [c8, c7, c6]; omega) (hc5tch ▸ hCard) (hc5tch ▸ hMemOK)
      set c11 := { c8 with pc := c8.pc + 1, data := c8.data.set s4 884, time := c8.time + 1 }
      have e11 := pureExec_branch_eq (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c11)
        (by have : c11.pc = 11 := by dsimp [c11]; omega
            rw [this]; exact hPre 11 (by decide)) (by dsimp [c11, c8, c7, c6]; omega) (hc5tch ▸ hCard) (hc5tch ▸ hMemOK)
      set c12 := { c11 with pc := if c11.data.regs s3 = c11.data.regs s4 then 78 else c11.pc + 1, time := c11.time + 1 }
      have e012 : PureExec w T S_mem memOK p 10 c c12 := (e08.trans e10).trans e11
      have hs3_11 : c11.data.regs s3 = (packBits w bs).getD 0 0 := by
        have h34 : (s3 (r := r)) ≠ s4 := Fin.ne_of_val_ne (by simp [s3, s4])
        dsimp only [c11, c8, c7, c6, RAMData.set]; simp only [Function.update_of_ne h34]; exact hs3_5
      have hs4_11 : c11.data.regs s4 = 884 := by simp [c11, RAMData.set]
      have hemb12 : ∀ j : Fin r, c12.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
        have hj := j.isLt; have he4 : emb8 j ≠ s4 := Fin.ne_of_val_ne (by dsimp [emb8, s4]; omega)
        dsimp only [c12, c11, RAMData.set]; rw [Function.update_of_ne he4]; exact hemb8 j
      by_cases hW884 : (packBits w bs).getD 0 0 = 884
      · have hRev : gInl = .inl .revealDhSecrets := hRevIff.mp ⟨hLen12, hW884⟩
        subst hRev
        refine ⟨10, c12, by omega, e012, hc5mem, hc5tch ▸ hSub, fun _ _ => by simp [c12, c11, c8, c7, c6, hc5tch],
          hemb12, by dsimp [c12, c11, c8, c7, c6]; omega, hc5q, ?_⟩
        dsimp [c12]; rw [hs3_11, hs4_11, hW884]; simp
      · have hNotRev : gInl ≠ .inl .revealDhSecrets := fun h => hW884 (hRevIff.mpr h).2
        have hpc12 : c12.pc = 12 := by
          dsimp [c12]; rw [hs3_11, hs4_11]; simp only [hW884, ↓reduceIte]; dsimp [c11]; omega
        obtain ⟨eEnd, hPcE, hS7E, _, _, _, hEmbE⟩ := prologue_setS7_jump112 (w := w) (T := T) (S := S_mem)
          (memOK := memOK) (c := c12) (by rw [hpc12]; exact hPre 12 (by decide))
          (by rw [hpc12]; exact hPre 13 (by decide)) hFitQStart
          (by dsimp [c12, c11, c8, c7, c6]; omega) (hc5tch ▸ hCard) (hc5tch ▸ hMemOK)
        refine ⟨12, _, by omega, e012.trans eEnd, hc5mem, hc5tch ▸ hSub,
          fun _ _ => by simp [c12, c11, c8, c7, c6, hc5tch],
          fun j => (hEmbE j).trans (hemb12 j), by dsimp [c12, c11, c8, c7, c6]; omega, hc5q, ?_⟩
        rcases gInl with kq | _
        · cases kq with | revealDhSecrets => exact absurd rfl hNotRev | _ => exact ⟨hPcE, hS7E⟩
        · exact ⟨hPcE, hS7E⟩
    · have hNotRev : gInl ≠ .inl .revealDhSecrets := fun h => hLen12 (hRevIff.mpr h).1
      have hpc8 : c8.pc = 8 := by
        dsimp [c8]; rw [hs1_7, hs4_7]; simp only [hLen12, ↓reduceIte]; dsimp [c7]; omega
      obtain ⟨eEnd, hPcE, hS7E, _, _, _, hEmbE⟩ := prologue_setS7_jump112 (w := w) (T := T) (S := S_mem)
        (memOK := memOK) (c := c8) (by rw [hpc8]; exact hPre 8 (by decide))
        (by rw [hpc8]; exact hPre 9 (by decide)) hFitQStart
        (by dsimp [c8, c7, c6]; omega) (hc5tch ▸ hCard) (hc5tch ▸ hMemOK)
      refine ⟨10, _, by omega, e08.trans eEnd, hc5mem, hc5tch ▸ hSub,
        fun _ _ => by simp [c8, c7, c6, hc5tch],
        fun j => (hEmbE j).trans (hemb8 j), by dsimp [c8, c7, c6]; omega, hc5q, ?_⟩
      rcases gInl with kq | _
      · cases kq with | revealDhSecrets => exact absurd rfl hNotRev | _ => exact ⟨hPcE, hS7E⟩
      · exact ⟨hPcE, hS7E⟩
  · dsimp only [hndlHop1FsPrologueSteps] at hTime ⊢
    have hpc6 : c6.pc = 14 := by dsimp [c6]; rw [hBit0, show bs.headD false = true from rfl, hs2_5]; simp
    have hTailPos : 0 < (BitCodec.encode sq).length := by rcases sq with _ | _ <;> (change 0 < (_ :: _).length; simp)
    have hSliceScan : ∀ j < 59, p[14 + j]? = (scanSmGuardCode (r := r) w qStart corrBase 14 73 112)[j]? := by
      intro j hj; rw [hPre (14 + j) (by omega)]; unfold hndlHop1FsPrologue
      have hL0 : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
          .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 qStart, .jump 112,
          .const s4 884, .branch (.eq s3 s4) 78, .const s7 qStart, .jump 112] : RAMProgram (r + 8)).length = 14 := rfl
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), hL0,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hj])]
    have hc6t : c6.time = c.time + 6 := by dsimp [c6]; omega
    have hAdd6 : c6.time + 4 * bs.length + 4500 = c.time + (4 * bs.length + 4506) := by omega
    have hScanTime : c6.time + 4 * bs.length + 4500 ≤ T := hAdd6.symm ▸ hTime
    have hc6memW : ∀ j < wordsFor w bs.length, c6.data.mem (1 + j) = (packBits w bs).getD j 0 :=
      fun j hj => by change c5.data.mem (1 + j) = _; rw [hc5mem]; exact hMemW j hj
    obtain ⟨stepsS, cEnd, hStepsS, eScan, hmemEnd, htchSubEnd, htchLtEnd, hembEnd, htimeEnd, hqEnd, hDispEnd⟩ :=
      scanSmGuardCode_exec (T := T) (S := S_mem) (memOK := memOK) hMemMono p hSliceScan
        hw64 hw192 hQStartPow hFitCorrEnd i (BitCodec.encode sq) bs rfl hTailPos hFitLen hFitW
        c6 hpc6 touchedBase hBaseCard hBaseMem (hc5tch ▸ hSub) (hc5tch ▸ hInTch) (hCorrTch i) hc6memW hScanTime
    refine ⟨6 + stepsS, cEnd, by dsimp only [bs] at hStepsS; omega, e06.trans eScan,
      hmemEnd, htchSubEnd, fun a ha => (htchLtEnd a ha).trans (by simp [c6, hc5tch]),
      fun j => (hembEnd j).trans (hemb5 j), by rw [htimeEnd, hc6t]; omega, hqEnd, ?_⟩
    rw [hc5mem] at hDispEnd
    rcases sq with sqL | sqR
    · simpa [show (BitCodec.encode (Sum.inl sqL : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)).headD false = false from rfl] using hDispEnd
    · simpa [show (BitCodec.encode (Sum.inr sqR : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)).headD false = true from rfl] using hDispEnd

end

/-! ## §4. Pipeline Transport, Query-Bound Transfer & `hndlHop1_flatStage1_bundle` -/

section Stage1Aux

open CryptoVerification.E2E.Costed (E2EAdapterTag e2eAdapterCodec e2eAdapterIface e2eAdapterOps
  e2eComposedGameSpec e2eSig keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc)
open _root_.ReductionDsl (Comp CostedReduction Expr Sig Ty Var atomicCurveCheckOps atomicPureOps
  atomicSig)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (adapterTbl curveTbl noStbl)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (TblPostOps compOps_inlR compOps_liftC_of_untabled
  tblPostOps_of_opFree)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.Phase (writeWords_input_ge)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)

private def isBadInnerHop1Q {S : Setup} {ℓ : ℕ} :
    (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → Bool
  | .inr (.inl (.inl .revealDhSecrets)) => true
  | _ => false

private theorem cast_inj_eq_h {α β : Type} (h : α = β) {u v : α} (huv : cast h u = cast h v) : u = v := by
  cases h; exact huv

private theorem toAtomicVal_ofAtomicVal_h (ℓ : ℕ) (t : Ty (e2eSig ℓ))
    (y : (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t).denote) :
    toAtomicVal ℓ X25519Pt t (ofAtomicVal ℓ X25519Pt t y) = y :=
  cast_inj_eq_h (mapTy_ιSort_denote ℓ X25519Pt t) (cast_toVal_ιSort ℓ X25519Pt t (ofAtomicVal ℓ X25519Pt t y))

private theorem hndl_fLeftOp_h (ℓ : ℕ) :
    ∀ (o : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op) (ho : IsPureLeftOp ℓ o),
      (adapterOpsHom ℓ x25519DecT x25519EncT).fOp o =
        Sum.inl (match o, ho with | .inl p, _ => ιPureOp p | .inr _, ho => False.elim ho) := fun o ho => by
  rcases o with p | _
  · cases p <;> first | exact False.elim ho | rfl
  · exact False.elim ho

private theorem hndl_modelAdapterTbl_post_isInl (S : Setup) (ℓ : ℕ) :
    TblPostOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) :=
  tblPostOps_of_opFree fun o _ he => by
    rcases o with _ | o₂
    · simp [modelAdapterTbl, adapterTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at he
    · cases o₂ <;> cases he <;> rfl

private noncomputable def hndlHop1Pipeline (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) : SimplePipeline where
  S₁ := e2eSig ℓ
  S₂ := atomicSig ℓ X25519Pt
  O₁ := e2eAdapterOps ℓ x25519DecT x25519EncT
  O₂ := atomicPureOps ℓ X25519Pt
  O₃ := atomicCurveCheckOps ℓ x25519DecT x25519EncT
  ι := _
  T := unifSpec + BhG S ℓ
  ι' := _
  To := unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)
  I₁ := e2eAdapterIface S ℓ CryptoVerification.E2E.BHDRCtlQuery.startDR
  I₂ := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt
  H := adapterOpsHom ℓ x25519DecT x25519EncT
  HI := adapterIfaceHom S ℓ X25519Pt
  PLeft := IsPureLeftOp ℓ
  fLeftOp := fun o ho => match o, ho with | .inl p, _ => ιPureOp p | .inr _, ho => False.elim ho
  hLeftOp := hndl_fLeftOp_h ℓ
  ofDen := fun b y => cast (mapTy_ιSort_denote ℓ X25519Pt (.base b)) y
  ofDen_toDen := fun b x => cast_toVal_ιSort ℓ X25519Pt (.base b) x
  toDen_ofDen := fun b y => toAtomicVal_ofAtomicVal_h ℓ (.base b) y
  fS := Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn ℓ X25519Pt w hw0
  Emb := modelE ℓ X25519Pt (BhG S ℓ)
  tbl := modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)
  stbl := noStbl (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
  Rt := Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterRest ℓ X25519Pt (BhG S ℓ)
  hTblNone := fun o ho => by rcases o with _ | _ <;> [rfl; exact nomatch ho]
  hPostInl := fun _ =>
    (compOps_inlR _ _ _).2 (compOps_liftC_of_untabled (hndl_modelAdapterTbl_post_isInl S ℓ) (fun o hNone => by
      rcases o with _ | o₂
      · trivial
      · cases o₂ <;> simp [modelAdapterTbl, adapterTbl, curveTbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] at hNone) _)

private theorem pSat_init_heq_lift_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    HEq (cliAdapterHop1PureSat S ℓ b qStart w hw0).init
      ((hndlHop1Pipeline S ℓ w hw0).liftComp (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init) :=
  HEq.rfl

private theorem cliAdapterHop1Atomic_handle_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle := by
  dsimp only [cliAdapterHop1Atomic, mapCostedReduction]
  exact Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.castCompCtx_eq_self _ _ _

private theorem pSat_handle_heq_lift_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    HEq (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle
      ((hndlHop1Pipeline S ℓ w hw0).liftComp (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle) :=
  heq_of_eq (by
    change (hndlHop1Pipeline S ℓ w hw0).liftMidComp
      (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle = _
    rw [cliAdapterHop1Atomic_handle_eq]; rfl)

private theorem pSat_finish_heq_lift_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    HEq (cliAdapterHop1PureSat S ℓ b qStart w hw0).finish
      ((hndlHop1Pipeline S ℓ w hw0).liftComp (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish) :=
  HEq.rfl

private theorem simpleComp_cliAdapterHop1Prog_h (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    let R := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
    SimpleComp R.init ∧ SimpleComp R.handle ∧ SimpleComp R.finish := by
  refine ⟨trivial, ?_, trivial⟩
  simp only [cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1, cliAdapterSmDispatch,
    cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm, cliAdapterIjArm, adapterCrArm, cliQuery,
    SimpleComp, and_self]

private def clampSatGq_h {S : Setup} {ℓ : ℕ} (w : ℕ) : (BhCliGA S ℓ).Domain → (BhCliGA S ℓ).Domain
  | .inl q => .inl q
  | .inr ⟨i, sq⟩ => .inr ⟨min i (2 ^ (w - 2)), sq⟩

private theorem qenc_sat_eq_toAtomicVal_h (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq =
      toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).Q
        ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq_h w gq)) := by
  have hsat : (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq =
      (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (clampSatGq_h w gq) := by cases gq <;> rfl
  have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq (clampSatGq_h w gq)
  rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).Q_eq rfl] at h0
  exact hsat.trans h0

private theorem rdec_sat_toAtomicVal_h (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain)
    (r : (e2eAdapterCodec S ℓ bhCtlUnStart).R.denote) :
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq
      (toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).R r) =
    (e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq r := by
  have h0 := (adapterCodecHom S ℓ X25519Pt).rdec_eq gq r
  rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).R_eq rfl] at h0; exact h0

private theorem rho_handle_state_eq_mapEnv_h (S : Setup) (ℓ w : ℕ)
    (s : (hop1SatStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain) :
    (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) :
        Env [hop1SatStateTy S ℓ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]) =
      mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt)
        (Γ := [cliAdapterStateTy S ℓ, (e2eAdapterCodec S ℓ bhCtlUnStart).Q])
        ιSort (toDen ℓ X25519Pt)
        (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterStateTy S ℓ) s)
          (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq_h w gq)) .nil)) := by
  dsimp only [mapEnv]; congr 1
  · exact (toAtomicVal_ofAtomicVal_h ℓ _ s).symm
  · congr 1; exact qenc_sat_eq_toAtomicVal_h S ℓ w gq

private def atCodRank_h {ℓ : ℕ} : Ty (atomicSig ℓ X25519Pt) → ℕ | .sum _ _ => 0 | _ => 1

private theorem adapterIfaceHom_fTag_ki_iff (S : Setup) (ℓ : ℕ) (g : E2EAdapterTag) :
    (adapterIfaceHom S ℓ X25519Pt).fTag g = .ki ↔ g = .ki := by
  have hc := congrArg atCodRank_h ((adapterIfaceHom S ℓ X25519Pt).qCod_eq g)
  generalize (adapterIfaceHom S ℓ X25519Pt).fTag g = t at hc ⊢
  cases g <;> cases t <;> first
    | (constructor <;> intro h <;> cases h <;> rfl)
    | (dsimp only [atCodRank_h, e2eAdapterIface, CryptoVerification.E2E.e2eBhAdapterIface,
        _root_.ReductionDsl.e2eAdapterIface, keyIndRT, _root_.ReductionDsl.keyIndRT, mapTy] at hc; cases hc)

private theorem compQFit_of_queriesIn_simple {S₀ : Sig} {O : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} (A : AnsPred I)
    {P : I.Tag → Prop} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} (hPQ : ∀ g x, P g → Q g x) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t),
      SimpleComp cm → QueriesIn P cm → ∀ ρ : Env Γ, compQFit A Q cm ρ
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .query g e, _, hU, ρ => hPQ g (e.eval ρ) hU
  | _, _, .bind c k, hs, hU, ρ =>
      ⟨compQFit_of_queriesIn_simple A hPQ c hs.1 hU.1 ρ,
       fun x _ => compQFit_of_queriesIn_simple A hPQ k hs.2 hU.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, hs, hU, ρ => by
      dsimp only [compQFit]; split_ifs
      · exact compQFit_of_queriesIn_simple A hPQ c hs.1 hU.1 ρ
      · exact compQFit_of_queriesIn_simple A hPQ d hs.2 hU.2 ρ
  | _, _, .caseOpt e n s, hs, hU, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_of_queriesIn_simple A hPQ n hs.1 hU.1 ρ
      · exact compQFit_of_queriesIn_simple A hPQ s hs.2 hU.2 _
  | _, _, .caseSum e l r, hs, hU, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_of_queriesIn_simple A hPQ l hs.1 hU.1 _
      · exact compQFit_of_queriesIn_simple A hPQ r hs.2 hU.2 _
  | _, _, .sample _ _, hs, _, _ | _, _, .iter _ _ _, hs, _, _
  | _, _, .findM _ _ _, hs, _, _ | _, _, .anyM _ _ _, hs, _, _
  | _, _, .mapM _ _ _, hs, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _
  | _, _, .foldM _ _ _ _, hs, _, _ => nomatch hs

private theorem pSat_handle_noBad_wireQDom_full (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (s : (hop1SatStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain)
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    WireQDom (adapterCompileIfaceR S ℓ w hw0) A
      (fun g x => isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
      (wireEval ((hndlHop1Pipeline S ℓ w hw0).liftComp
          (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle)
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  let P := hndlHop1Pipeline S ℓ w hw0
  change WireQDom P.IComp A _ (wireEval _ (Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) :
    Env [hop1SatStateTy S ℓ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]))
  rw [rho_handle_state_eq_mapEnv_h S ℓ w s gq]
  refine P.wireQDom_liftComp_of_compQFit A
    (fun g x => isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleComp_cliAdapterHop1Prog_h S ℓ b qStart).2.1
    (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart).2.1 _ ?_
  let Q := P.pullQDom (fun g x => isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
  let eA := P.pullAns A
  let safeTag : E2EAdapterTag → Prop | .ki => False | _ => True
  have hSafe : ∀ g x, safeTag g → Q g x := by
    intro g x hg
    have hNeKi : (adapterIfaceHom S ℓ X25519Pt).fTag g ≠ .ki := fun hEq => by
      have := (adapterIfaceHom_fTag_ki_iff S ℓ g).1 hEq; subst this; exact hg
    dsimp only [Q, SimplePipeline.pullQDom]
    have hT : P.toCompTag g = .inl (.inr (.inr ((adapterIfaceHom S ℓ X25519Pt).fTag g))) := rfl
    generalize P.toCompTag_dom_eq g = hd; revert hd; rw [hT]
    cases hTag : (adapterIfaceHom S ℓ X25519Pt).fTag g
    · exact absurd hTag hNeKi
    all_goals (intro _; rfl)
  have hGet0 : ∀ {S₀ : Sig} {t : Ty S₀} {Γ} (v : t.denote) (ρ : Env Γ), (Env.cons v ρ).get .zero = v := fun _ _ => rfl
  have hGetS : ∀ {S₀ : Sig} {t u : Ty S₀} {Γ} (v : u.denote) (ρ : Env Γ) (x : Var Γ t),
      (Env.cons v ρ).get (.succ x) = ρ.get x := fun _ _ _ => rfl
  rcases gq with (kq | cq) | ⟨i, sq⟩
  · have hKiQ : Q .ki (keyIndQenc (S := S) (ℓ := ℓ) kq) := by
      have hT : P.toCompTag .ki = .inl (.inr (.inr .ki)) :=
        congrArg (fun t => (Sum.inl (Sum.inr (Sum.inr t)) : (adapterCompileIfaceR S ℓ w hw0).Tag))
          ((adapterIfaceHom_fTag_ki_iff S ℓ .ki).2 rfl)
      dsimp only [Q, SimplePipeline.pullQDom]
      generalize P.toCompTag_dom_eq .ki = hd; revert hd; rw [hT]; intro hd
      have hCast : castDen hd (toVal P.H.fSort P.H.toDen _ (keyIndQenc (S := S) (ℓ := ℓ) kq)) =
          _root_.ReductionDsl.keyIndQenc (S := S) (ℓ := ℓ) (Pt := X25519Pt) kq := by
        cases hd
        refine (cast_toVal_ιSort ℓ X25519Pt (keyIndQT (ℓ := ℓ) S) _).trans ?_
        cases kq <;> rfl
      rw [hCast]
      cases kq with
      | revealDhSecrets => exact absurd rfl hneRev
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
      | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
      | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ => rfl
    dsimp only [P, hndlHop1Pipeline, cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
      clampSatGq_h, e2eAdapterCodec, compQFit, Expr.eval, Expr.v0, Expr.v1]
    simp only [hGet0, hGetS]; split_ifs <;> exact ⟨hKiQ, fun _ _ => trivial⟩
  · cases cq with
    | startDR _ =>
        dsimp only [P, hndlHop1Pipeline, cliAdapterHop1Prog, cliAdapterHop1Handle, clampSatGq_h,
          e2eAdapterCodec, compQFit, Expr.eval]
        simp only [hGet0, hGetS]
        dsimp only [cliAdapterKiOrCtlArmHop1, compQFit, Expr.eval, Expr.v0]
        simp only [hGet0]
        refine ⟨hSafe .ctl _ trivial, fun x _ => ?_⟩
        cases x with | none => exact trivial | some _ => dsimp only [compQFit]; split <;> exact trivial
  · dsimp only [P, hndlHop1Pipeline, cliAdapterHop1Prog, cliAdapterHop1Handle, clampSatGq_h,
      e2eAdapterCodec, compQFit, Expr.eval, Expr.v0, Expr.v1]
    simp only [hGet0, hGetS]
    split_ifs
    exact compQFit_of_queriesIn_simple eA hSafe _
      (by dsimp only [P, hndlHop1Pipeline, cliAdapterSmDispatch, cliAdapterTrArm,
            cliAdapterTrArmTbl, cliAdapterChArm, cliAdapterChArmTbl, cliAdapterDlArm,
            cliAdapterDlArmTbl, cliAdapterIjArm, cliAdapterIjArmTbl, adapterCrArm,
            cliQuery, SimpleComp]; repeat constructor)
      (by dsimp only [cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterTrArmTbl, cliAdapterChArm,
            cliAdapterChArmTbl, cliAdapterDlArm, cliAdapterDlArmTbl, cliAdapterIjArm,
            cliAdapterIjArmTbl, adapterCrArm, cliQuery, QueriesIn, safeTag]
          repeat constructor) _

private theorem isQueryBoundP_zero_of_wireQDom {ιW ιT : Type} {W : OracleSpec ιW}
    {S : Sig} {T : OracleSpec ιT} {J : Iface S T} {A : AnsPred J}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    {eW : WireIso (wireSpec J) W} {P : (q : W.Domain) → W.Range q → Prop}
    (hAns : ∀ g x a, P (eW.toQ ⟨g, x⟩) a → A g x (eW.ansBack ⟨g, x⟩ a))
    {bad : W.Domain → Prop} [DecidablePred bad] {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J) α)
    (hWD : WireQDom J A (fun g x => ¬ bad (eW.toQ ⟨g, x⟩)) oa) :
    IsQueryBoundP (simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) oa) (isBadSum (W := W) bad) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ 0
  | query_bind q mx ih =>
      rcases q with u | ⟨g, x⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, QueryImpl.compose, eW.impl_inl]
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specHonest W P) (.inl u)) >>=
            fun r => simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) (mx r)) (isBadSum (W := W) bad) 0
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl id, fun r => ih r (hWD r)⟩
      · obtain ⟨hNotBad, hCont⟩ := hWD
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, QueryImpl.compose, eW.impl_inr,
          map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specHonest W P) (.inr (eW.toQ ⟨g, x⟩))) >>=
            fun r => simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) (mx (eW.ansBack ⟨g, x⟩ r.1)))
          (isBadSum (W := W) bad) 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl hNotBad, fun ⟨a, ha⟩ => by
          simp only [isBadSum, hNotBad, ↓reduceIte]; exact ih _ (hCont _ (hAns g x a ha))⟩

private theorem isQueryBoundP_zero_evalRAMPhase_of_phaseOKG
    {S : Sig} {O : _root_.ReductionDsl.Ops S} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface S (unifSpec + W)} [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W) {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {p : RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S)} {τ : Ty S} {c : Comp O J Γ τ} {ρ : Env Γ} {β : Type} {m : τ.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w RAMMacros.none enc A p t snap bs c ρ m Rel)
    {P : (q : W.Domain) → W.Range q → Prop}
    (hAns : ∀ g x a, P (eW.toQ ⟨g, x⟩) a → A g x (eW.ansBack ⟨g, x⟩ a))
    {bad : W.Domain → Prop} [DecidablePred bad]
    (hWD : WireQDom J A (fun g x => ¬ bad (eW.toQ ⟨g, x⟩)) (wireEval c ρ)) :
    IsQueryBoundP (simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs)) (isBadSum (W := W) bad) 0 := by
  have hCoup := phaseOKG_coup w RAMMacros.none enc A p t snap bs c ρ m Rel hOK
    (restrictHonest (spec := W) P ∘ₛ eW.impl) (answersIn_restrictHonest_comp eW P A hAns)
  rw [simulateQ_liftImpl, simulateQ_liftImpl, QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport eW w RAMMacros.none p t snap bs] at hCoup
  have hQ0 := isQueryBoundP_zero_of_wireQDom (eW := eW) (P := P) hAns (wireEval c ρ) hWD
  have hTrans :
      (fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P)
          (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs) =
        (fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) (wireEval c ρ) := by
    obtain ⟨joint, hFst, hSnd, _⟩ := hCoup
    have hLift : ∀ {α' : Type} (X : OracleComp (unifSpec + specHonest W P) α'),
        (fun _ => ()) <$> (OptionT.lift X).run = (fun _ => ()) <$> X := fun X => by
      simp [OptionT.run_lift, map_eq_bind_pure_comp, bind_assoc]
    rw [← hLift, ← hFst, OptionT.run_map, Functor.map_map]
    have hS : (fun _ => ()) <$> (OptionT.lift (simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl)
        (m <$> wireEval c ρ))).run = (fun _ => ()) <$> joint.run := by
      rw [← hSnd, OptionT.run_map, Functor.map_map]
    rw [← hS, hLift, simulateQ_map, Functor.map_map]
  exact (isQueryBoundP_map_iff _ _ _).1 (hTrans ▸ (isQueryBoundP_map_iff _ _ _).2 hQ0)

private theorem ramRunHaltsAt_mono_post_h {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, memOK snap.touched → post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansW memOK post₁ fuel c →
      ramRunHaltsAt W w p T Q S ansW memOK post₂ fuel c
  | 0, _, h => False.elim h
  | _ + 1, _, ⟨h1, h2, h3, h4, h5, hNext⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hN := hNext st hst
        cases st with
        | fault => exact hN
        | halt out _ => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hImp out _ hN.2.2.2.1 hN.2.2.2.2⟩
        | next _ => exact ramRunHaltsAt_mono_post_h hImp hN⟩

private theorem ramLoad_eq_some_props {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (hL : ramLoad w snap bs = some c) :
    Fits w bs.length ∧ Fits w ((packBits w bs).length + 1) ∧
    c.pc = 0 ∧ c.time = 0 ∧ c.queries = 0 ∧ c.data.regs = snap.data.regs ∧
    c.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) ∧
    c.touched = snap.touched ∪ Finset.range ((packBits w bs).length + 1) := by
  dsimp only [ramLoad] at hL; split_ifs at hL with hF; cases hL
  exact ⟨hF.1, hF.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_supportAnsAt_pure_eq {ι α : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {a b : α} (h : a ∈ supportAnsAt (spec := W) ansW (pure b)) : a = b := by
  simpa [supportAnsAt] using h

private theorem ramRunHaltsAt_preserves_mem_ge {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      (∀ a, B ≤ a → c.data.mem a = 0) →
      ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < B) post fuel c →
      ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < B)
        (fun out snap => post out snap ∧ ∀ a, B ≤ a → snap.data.mem a = 0) fuel c
  | 0, _, _, h => False.elim h
  | fuel + 1, c, hMem0, ⟨ht, hq, hs, hm, hPre, hNext⟩ => by
      have hNotFault : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := fun hf => hNext .fault hf
      have hStepMem : ∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c),
          match st with | .fault => False | .halt _ c' | .next c' => ∀ a, B ≤ a → c'.data.mem a = 0 := by
        intro st hst
        have hN := hNext st hst
        have hMemT : ∀ c', st = .next c' → ∀ x ∈ c'.touched, x < B := fun c' heq => by
          subst heq; cases fuel with | zero => exact False.elim hN | succ _ => exact hN.2.2.2.1
        cases hp : p[c.pc]? with
        | none => exfalso; apply hNotFault; simp [ramStepWithin, hp, supportAnsAt]
        | some ins =>
            have hPreT : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T := by
              by_contra hOver; apply hNotFault; simp [ramStepWithin, hp, hOver, supportAnsAt]
            have hStepB : ∀ s ∈ supportAnsAt (spec := W) ansW (ramStep w RAMMacros.none p c),
                match s with
                | .fault => True
                | .halt _ c' => ∀ a, B ≤ a → c'.data.mem a = 0
                | .next c' => (∀ x ∈ c'.touched, x < B) → ∀ a, B ≤ a → c'.data.mem a = 0 := by
              intro s hs
              cases ins with
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | jump _ | branch _ _ | halt _ _ =>
                  simp only [ramStep, hp] at hs
                  try split_ifs at hs
                  all_goals (
                    have hEq := mem_supportAnsAt_pure_eq hs
                    subst hEq
                    first | exact trivial | exact hMem0 | exact fun _ => hMem0)
              | store addr src =>
                  simp only [ramStep, hp] at hs
                  have hEq := mem_supportAnsAt_pure_eq hs; subst hEq
                  intro hT a ha
                  have hAddrLt : c.data.regs addr < B := hT _ (Finset.mem_insert_self _ _)
                  simp only [Function.update_of_ne (show a ≠ c.data.regs addr by omega)]; exact hMem0 a ha
              | rand d hi =>
                  simp only [ramStep, hp, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hs
                  obtain ⟨_, _, hs⟩ := hs; split_ifs at hs <;>
                    (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs; subst hs)
                  · exact fun _ => hMem0
                  · exact trivial
              | query ptr len out outLen =>
                  simp only [ramStep, hp] at hs; split_ifs at hs
                  · cases hDec : BitCodec.decode (α := W.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                    | none =>
                        rw [hDec] at hs; have hEq := mem_supportAnsAt_pure_eq hs; subst hEq; exact trivial
                    | some qPair =>
                        rcases qPair with ⟨q0, rest⟩
                        simp only [hDec, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hs
                        obtain ⟨ans, _, hs⟩ := hs; split_ifs at hs <;>
                          (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs; subst hs)
                        · intro hT a ha
                          have hNotIn : ¬ (c.data.regs out ≤ a ∧
                              a < c.data.regs out + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length) :=
                            fun ⟨h1, h2⟩ => absurd (hT a (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h1, h2⟩))) (by omega)
                          dsimp only [RAMData.set]; simp only [writeWords, hNotIn, ↓reduceIte]; exact hMem0 a ha
                        · exact trivial
                  · have hEq := mem_supportAnsAt_pure_eq hs; subst hEq; exact trivial
              | «macro» _ _ _ _ _ =>
                  exfalso; apply hNotFault; simp [ramStepWithin, hp, ramStep, RAMMacros.none, supportAnsAt]
            unfold ramStepWithin at hst; rw [hp] at hst; dsimp only at hst
            simp only [hPreT, ↓reduceIte, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
            obtain ⟨s, hs, hchk⟩ := hst; have hSB := hStepB s hs
            cases s with
            | fault => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk; subst hchk; exact False.elim hN
            | next c' =>
                dsimp only at hchk; split_ifs at hchk <;>
                  (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk; subst hchk)
                · exact hSB (hMemT c' rfl)
                · exact False.elim hN
            | halt _ _ =>
                dsimp only at hchk; split_ifs at hchk <;>
                  (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk; subst hchk)
                · exact hSB
                · exact False.elim hN
      refine ⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩
      have hN := hNext st hst; have hM := hStepMem st hst
      cases st with
      | fault => exact hN
      | halt _ _ => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2, hM⟩
      | next _ => exact ramRunHaltsAt_preserves_mem_ge hM hN

private theorem ramRunWithin_supportAnsAt_subset_of_canon {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (hLaw : LawfulBitCodec W.Domain)
    {r w T Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hEq : ∀ rawLen bs, qBufOK rawLen bs → ∀ q : W.Domain, BitCodec.decode bs = some (q, []) → ans₁ q = ans₂ q)
    (hCanQ : ∀ rawLen bs, qBufOK rawLen bs → ∃ q : W.Domain, bs = BitCodec.encode q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere W w qBufOK p T ans₂ fuel c →
      ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c →
      ∀ o, o ∈ supportAnsAt (spec := W) ans₂ (ramRunWithin (spec := W) w RAMMacros.none p T fuel c) →
        o ∈ supportAnsAt (spec := W) ans₁ (ramRunWithin (spec := W) w RAMMacros.none p T fuel c)
  | 0, _, _, hH, _, _ => False.elim hH
  | _ + 1, c, ⟨hCan, hCanN⟩, ⟨_, _, _, _, _, hNext⟩, o, ho => by
      have hStepSub : ∀ st, st ∈ supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none T p c) →
          st ∈ supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
        intro st hst; unfold ramStepWithin at hst ⊢
        cases hpc : p[c.pc]? with
        | none => simpa [hpc, supportAnsAt] using hst
        | some ins =>
            simp only [hpc] at hst ⊢; split_ifs at hst ⊢ with hLe
            · simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst ⊢
              obtain ⟨s, hs, hchk⟩ := hst
              refine ⟨s, ?_, ?_⟩
              · cases ins with
                | query ptr len out outLen =>
                    rw [hpc] at hCan; dsimp only [ramStep] at hs ⊢; rw [hpc] at hs ⊢; dsimp only at hs ⊢
                    split_ifs at hs ⊢
                    · have hQBuf := hCan (by dsimp only [ramInstrPreCost] at hLe; omega)
                      obtain ⟨q0, hBs⟩ := hCanQ _ _ hQBuf
                      have hDec : BitCodec.decode (α := W.Domain)
                          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q0, []) := by
                        rw [hBs]; simpa using hLaw q0 []
                      rw [hDec] at hs ⊢
                      have hAEq := hEq _ _ hQBuf q0 hDec
                      simp only [simulateQ_bind, mem_support_bind_iff] at hs ⊢
                      obtain ⟨ans, hMem, hRest⟩ := hs
                      refine ⟨ans, ?_, by split_ifs at hRest ⊢ <;> simpa using hRest⟩
                      have hQ : ∀ b, simulateQ (restrictAnsAt (spec := W) b) (query (spec := unifSpec + W) (.inr q0)) =
                          restrictAnsAt (spec := W) b (.inr q0) := fun _ => by simp [OracleSpec.query]
                      rw [hQ] at hMem ⊢; simp only [restrictAnsAt, support_map, Set.mem_image] at hMem ⊢
                      obtain ⟨⟨a, ha⟩, _, rfl⟩ := hMem
                      exact ⟨⟨a, by unfold ShortAnsAt at ha ⊢; omega⟩, by simp, rfl⟩
                    · simpa using hs
                | rand _ _ =>
                    simp only [ramStep, hpc, simulateQ_bind, mem_support_bind_iff] at hs ⊢
                    obtain ⟨v, _, hv⟩ := hs
                    exact ⟨v, by erw [simulateQ_query]; simp [restrictAnsAt], by split_ifs at hv ⊢ <;> simpa using hv⟩
                | «macro» _ _ _ _ _ => simp only [ramStep, hpc, RAMMacros.none] at hs ⊢; simpa using hs
                | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ =>
                    simp only [ramStep, hpc] at hs ⊢; try split_ifs at hs ⊢
                    all_goals simpa using hs
              · cases s with
                | fault => simpa using hchk
                | next _ | halt _ _ => dsimp only at hchk ⊢; split_ifs at hchk ⊢ <;> simpa using hchk
            · simpa [supportAnsAt] using hst
      rw [_root_.MainSecurity.ramRunWithin.eq_def] at ho ⊢; dsimp only at ho ⊢
      simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at ho ⊢
      obtain ⟨st, hst, hRest⟩ := ho
      refine ⟨st, hStepSub st hst, ?_⟩
      have hN := hNext st hst
      cases st with
      | fault => exact False.elim hN
      | halt _ _ => exact hRest
      | next _ => exact ramRunWithin_supportAnsAt_subset_of_canon hLaw hEq hCanQ (hCanN _ hst) hN o hRest

private theorem out_head_eq_isSome_of_encEq {S : Setup} {ℓ : ℕ} (i : ℕ)
    (P : _root_.CryptoGames.Party) (out : List Bool)
    (hEnc : BitCodec.encode (Sum.inr ⟨i, .inr P⟩ : (BhCliGA S ℓ).Domain) ++ out =
      BitCodec.encode (⟨.inr ⟨i, .inr P⟩,
        (adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out⟩ : Σ q', (BhCliGA S ℓ).Range q')) :
    0 < out.length ∧ out.getD 0 false = ((adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out).isSome := by
  let r : Option CryptoVerification.E2E.BinState := (adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out
  change (true :: (BitCodec.encode i ++ (true :: BitCodec.encode P))) ++ out =
    true :: (BitCodec.encode i ++ (true :: (BitCodec.encode P ++ BitCodec.encode r))) at hEnc
  rw [List.cons_append, List.append_assoc, List.cons_append] at hEnc
  have hOut : out = BitCodec.encode r :=
    List.append_cancel_left (List.cons.inj (List.append_cancel_left (List.cons.inj hEnc).2)).2
  change 0 < out.length ∧ out.getD 0 false = r.isSome; rw [hOut]
  cases r with | none => exact ⟨by decide, rfl⟩ | some _ => exact ⟨by change 0 < (true :: _).length; simp, rfl⟩

private theorem sm_nonCorr_decR_false {S : Setup} {ℓ : ℕ} (i : ℕ)
    (sq : ((_root_.CryptoGames.Party × _root_.CryptoGames.CBC.Plain ℓ × Option (BitVec 512) ⊕
            _root_.CryptoGames.Party × _root_.CryptoGames.CBC.Plain ℓ × _root_.CryptoGames.CBC.Plain ℓ × Option (BitVec 512)) ⊕
          _root_.CryptoGames.Party × CryptoVerification.E2E.Bytes) ⊕
        _root_.CryptoGames.Party × CryptoVerification.E2E.Bytes) :
    (adapterWire S ℓ).game.decR (.inr ⟨i, .inl sq⟩) [false] = bhSmDefaultWithSpqr (.inl sq) ∧
    BitCodec.encode (Sum.inr ⟨i, .inl sq⟩ : (BhCliGA S ℓ).Domain) ++ [false] =
      BitCodec.encode (⟨.inr ⟨i, .inl sq⟩,
        (adapterWire S ℓ).game.decR (.inr ⟨i, .inl sq⟩) [false]⟩ : Σ q', (BhCliGA S ℓ).Range q') := by
  rcases sq with ((tr | ch) | dl) | ij
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (false :: (false :: BitCodec.encode tr)))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (false :: (false :: (BitCodec.encode tr ++ [false]))))))
    list_solve
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (false :: (true :: BitCodec.encode ch)))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (false :: (true :: (BitCodec.encode ch ++ [false]))))))
    list_solve
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (true :: BitCodec.encode dl))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (true :: (BitCodec.encode dl ++ [false])))))
    list_solve
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (true :: BitCodec.encode ij)))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (true :: (BitCodec.encode ij ++ [false]))))
    list_solve

private theorem stepFuel_add_k_le {w : ℕ} {S : Setup} {ℓ : ℕ} (tS k0 k1 d0 d1 : ℕ)
    (hd : d1 ≤ d0) (gq : (BhCliGA S ℓ).Domain) :
    stepFuel w tS [k0, k1] (adapterWire S ℓ).game gq + (if bhQueryKind gq = 0 then d0 else d1) ≤
      stepFuel w (tS + d0) [k0 + d0, k1 + d1] (adapterWire S ℓ).game gq := by
  unfold stepFuel; rw [show (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val from rfl]
  generalize bhQueryKind gq = k; fin_cases k
  · change min tS ([k0, k1].getD 0 tS + _) + (if (0 : Fin 2) = 0 then d0 else d1) ≤
      min (tS + d0) ([k0 + d0, k1 + d1].getD 0 (tS + d0) + _)
    rw [getD_two_zero, getD_two_zero]; cond_solve
  · change min tS ([k0, k1].getD 1 tS + _) + (if (1 : Fin 2) = 0 then d0 else d1) ≤
      min (tS + d0) ([k0 + d0, k1 + d1].getD 1 (tS + d0) + _)
    rw [getD_two_one, getD_two_one]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; omega

private theorem isQueryBoundP_zero_ramRunWithin_of_evalRAMPhase {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) {P : (q : W.Domain) → W.Range q → Prop}
    {bad : W.Domain → Prop} [DecidablePred bad]
    (hQ : IsQueryBoundP (simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs)) (isBadSum (W := W) bad) 0) :
    IsQueryBoundP (simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T T c₀)) (isBadSum (W := W) bad) 0 := by
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase at hQ; rw [hLoad, simulateQ_bind] at hQ
  have hLeft : ∀ {ι' : Type} {T' : OracleSpec ι'} {α β : Type}
      (M : OracleComp T' α) (N : α → OracleComp T' β) (q : ι' → Prop) [DecidablePred q] {b : ℕ},
      IsQueryBoundP (M >>= N) q b → IsQueryBoundP M q b := by
    intro _ _ _ _ M N q _
    induction M using OracleComp.inductionOn with
    | pure _ => intro _ _; exact isQueryBoundP_pure _ _ _
    | query_bind _ _ ih =>
        intro _ h; rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun u => ih u (h.2 u)⟩
  exact hLeft _ _ _ hQ

private theorem ramStepWithin_nonQuery_eq {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {ins : RAMInstr r}
    (hp : p[c.pc]? = some ins) (hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T)
    (hNotQ : ∀ a b d e, ins ≠ .query a b d e) (hNotR : ∀ d s, ins ≠ .rand d s)
    (hNotM : ∀ a b d e f, ins ≠ .macro a b d e f) :
    ∃ st, ramStepWithin (spec := W) w RAMMacros.none T p c = pure st ∧
      (∀ c', st = .next c' → c'.queries = c.queries) := by
  cases ins with
  | query _ _ _ _ => exact absurd rfl (hNotQ _ _ _ _)
  | rand _ _ => exact absurd rfl (hNotR _ _)
  | «macro» _ _ _ _ _ => exact absurd rfl (hNotM _ _ _ _ _)
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ =>
      simp only [ramStepWithin, hp, hPre, ↓reduceIte, ramStep, pure_bind]
      split_ifs
      all_goals (try simp only [pure_bind])
      all_goals (try split_ifs)
      all_goals exact ⟨_, rfl, by simp⟩

private theorem simulateQ_spec_q {ι ι' : Type} {W : OracleSpec ι} {W' : OracleSpec ι'}
    (impl : QueryImpl W (OracleComp W')) (q : W.Domain) :
    simulateQ impl (query (spec := W) q) = impl q := by simp [simulateQ_query]

private theorem simulateQ_stateT_query {ι : Type} {W : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl W m) (q : W.Domain) :
    simulateQ impl (query (spec := W) q) = impl q := by simp [simulateQ_query]

private theorem ramRunWithin_zeroRemQueries_impl_eq {ι ι' : Type} {W : OracleSpec ι}
    {Tgt : OracleSpec ι'} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {impl₁ impl₂ : QueryImpl (unifSpec + W) (OracleComp Tgt)}
    (hInl : ∀ u, impl₁ (.inl u) = impl₂ (.inl u))
    {r' w T' Q' S' : ℕ} {p' : RAMProgram r'} {ansW : W.Domain → ℕ}
    {memOK' : Finset ℕ → Prop} {post' : List Bool → RAMSnapshot r' → Prop} :
    ∀ (fuel : ℕ) (c' : RAMCfg r'), c'.queries = Q' →
      ramRunHaltsAt W w p' T' Q' S' ansW memOK' post' fuel c' →
      simulateQ impl₁ (ramRunWithin (spec := W) w RAMMacros.none p' T' fuel c') =
        simulateQ impl₂ (ramRunWithin (spec := W) w RAMMacros.none p' T' fuel c')
  | 0, _, _, h => False.elim h
  | fuel + 1, c', hqEq, ⟨_, _, _, _, hPre, hNext⟩ => by
      have hNF : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T' p' c') := fun hf => hNext .fault hf
      cases hp : p'[c'.pc]? with
      | none => exfalso; apply hNF; simp [ramStepWithin, hp, supportAnsAt]
      | some ins =>
          have hPreT : c'.time + ramInstrPreCost w RAMMacros.none ins c'.data.regs ≤ T' := by
            by_contra hOver; apply hNF; simp [ramStepWithin, hp, hOver, supportAnsAt]
          cases ins with
          | query _ _ _ _ => unfold _root_.MainSecurity.ramQueryPreOK at hPre; rw [hp] at hPre; omega
          | «macro» _ _ _ _ _ => exfalso; apply hNF; simp [ramStepWithin, hp, ramStep, RAMMacros.none, supportAnsAt]
          | rand _ _ =>
              simp only [ramRunWithin, ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, bind_assoc,
                pure_bind, simulateQ_bind, simulateQ_spec_q, hInl]
              refine bind_congr fun v => ?_
              split_ifs with hF
              · dsimp only; split_ifs with hT'
                · refine ramRunWithin_zeroRemQueries_impl_eq hInl fuel _ hqEq (hNext (.next _) ?_)
                  simp only [supportAnsAt, ramStepWithin, hp, hPreT, ↓reduceIte, ramStep,
                    bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_q, restrictAnsAt, mem_support_bind_iff]
                  exact ⟨v, by simp, by simp [hF, hT']⟩
                · simp
              · simp
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ =>
              obtain ⟨st, hSt, hQSt⟩ := ramStepWithin_nonQuery_eq (W := W) hp hPreT
                (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ _ _ _ h; cases h)
              rw [ramRunWithin, hSt, pure_bind]
              have hMem : st ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T' p' c') := by rw [hSt]; simp [supportAnsAt]
              cases st with
              | fault => exact False.elim (hNext .fault hMem)
              | halt _ _ => simp
              | next c'' => exact ramRunWithin_zeroRemQueries_impl_eq hInl fuel c'' ((hQSt c'' rfl).trans hqEq) (hNext _ hMem)

private theorem optionT_map_lift {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (f : α → β) (x : m α) :
    f <$> (OptionT.lift x : OptionT m α) = OptionT.lift (f <$> x) := by
  apply OptionT.ext
  simp only [map_eq_bind_pure_comp, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
    Option.elimM, Option.elim, Function.comp, bind_assoc, pure_bind]

private theorem coup_with_both_supp {ι : Type} {T : OracleSpec ι} {α β : Type}
    {R : α → β → Prop} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {X : OracleComp T α} {Y : OracleComp T β}
    (hC : Coup R (OptionT.lift X) (OptionT.lift Y))
    (hQ₁ : ∀ a ∈ support X, Q₁ a) (hQ₂ : ∀ b ∈ support Y, Q₂ b) :
    Coup (fun a b => R a b ∧ Q₁ a ∧ Q₂ b) (OptionT.lift X) (OptionT.lift Y) := by
  obtain ⟨J', h1, h2, hR⟩ := hC
  refine ⟨J', h1, h2, fun p hp => ⟨hR p hp, ?_, ?_⟩⟩
  · have hm : some p.1 ∈ support (OptionT.lift X).run := by
      rw [← h1, OptionT.run_map, support_map]; exact Set.mem_image_of_mem _ hp
    rw [OptionT.run_lift, mem_support_bind_iff] at hm
    obtain ⟨a, ha, hEq⟩ := hm
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hEq
    exact hEq ▸ hQ₁ a ha
  · have hm : some p.2 ∈ support (OptionT.lift Y).run := by
      rw [← h2, OptionT.run_map, support_map]; exact Set.mem_image_of_mem _ hp
    rw [OptionT.run_lift, mem_support_bind_iff] at hm
    obtain ⟨b, hb, hEq⟩ := hm
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hEq
    exact hEq ▸ hQ₂ b hb

private theorem ramPhaseHaltsStepAt_support_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestH : (q : W.Domain) → W.Range q → Prop}
    (hHonSub : ∀ q a, honestH q a → ShortAnsAt W ansW q a)
    {r' w T' Q' S' : ℕ} {p' : RAMProgram r'} {memOK' : Finset ℕ → Prop}
    {post' : List Bool → RAMSnapshot r' → Prop} {snap' : RAMSnapshot r'} {bs' : List Bool}
    (hPhase : RAMPhaseHaltsStepAt W w p' T' Q' S' ansW memOK' post' snap' bs') :
    ∀ z ∈ support (simulateQ (restrictHonest honestH)
      (evalRAMPhase (spec := W) w RAMMacros.none p' T' snap' bs')),
      memOK' z.2.touched ∧ post' z.1 z.2 := by
  obtain ⟨c0, hLoad0, hRun0⟩ := hPhase
  have hSub : ∀ {α : Type} (oa : OracleComp (unifSpec + W) α) (x : α),
      x ∈ support (simulateQ (restrictHonest honestH) oa) → x ∈ supportAnsAt (spec := W) ansW oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro x hx; simpa [supportAnsAt] using hx
    | query_bind q _ ih =>
        intro x hx; rcases q with u | q'
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, restrictHonest, mem_support_bind_iff] at hx
          obtain ⟨a, _, hx⟩ := hx
          simp only [supportAnsAt, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, restrictAnsAt, mem_support_bind_iff]
          exact ⟨a, by simp, ih a x hx⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, restrictHonest, map_eq_bind_pure_comp, Function.comp,
            bind_assoc, pure_bind, mem_support_bind_iff] at hx
          obtain ⟨⟨a, ha⟩, _, hx⟩ := hx
          simp only [supportAnsAt, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp, Function.comp,
            bind_assoc, pure_bind, mem_support_bind_iff]
          exact ⟨⟨a, hHonSub q' a ha⟩, by simp, ih a x hx⟩
  have hAux : ∀ (fuel : ℕ) {c' : RAMCfg r'},
      ramRunHaltsAt W w p' T' Q' S' ansW memOK' post' fuel c' →
      ∀ o ∈ support (simulateQ (restrictHonest honestH)
        (ramRunWithin (spec := W) w RAMMacros.none p' T' fuel c')),
        ∃ out cEnd, o = some (out, cEnd) ∧ memOK' cEnd.touched ∧ post' out ⟨cEnd.data, cEnd.touched⟩ := by
    intro fuel
    induction fuel with
    | zero => intro _ h; exact False.elim h
    | succ _ ih =>
        intro c' hH o ho
        have hNext := hH.2.2.2.2.2
        rw [ramRunWithin, simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hst, ho⟩ := ho; have hIn := hSub _ st hst
        cases st with
        | fault => exact False.elim (hNext .fault hIn)
        | halt out cEnd =>
            obtain ⟨_, _, _, hm, hp⟩ := hNext (.halt out cEnd) hIn
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
            exact ⟨out, cEnd, ho, hm, hp⟩
        | next _ => exact ih (hNext (.next _) hIn) o ho
  intro z hz
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase at hz
  rw [hLoad0, simulateQ_bind, mem_support_bind_iff] at hz
  obtain ⟨o, ho, hz⟩ := hz
  obtain ⟨out, cEnd, rfl, hm, hp⟩ := hAux T' hRun0 o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz; exact ⟨hm, hp⟩

private def guardPostCorrBhStep (S : Setup) (ℓ : ℕ) :
    QueryImpl (unifSpec + BhCliG S ℓ) (StateT (ℕ → Bool) (OracleComp (unifSpec + BhCliG S ℓ)))
  | .inr (.inr ⟨i, .inr P⟩) => do
      let r ← StateT.lift (query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr ⟨i, .inr P⟩)))
      if r.isSome then modify (fun c => Function.update c i true)
      return r
  | .inr (.inr ⟨i, .inl sq⟩) => do
      let c ← get
      if c i then return bhSmDefaultWithSpqr (.inl sq)
      else StateT.lift (query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr ⟨i, .inl sq⟩)))
  | q => StateT.lift (query (spec := unifSpec + BhCliG S ℓ) q)

private def guardPostCorrBh (S : Setup) (ℓ : ℕ)
    (oa : OracleComp (unifSpec + BhCliG S ℓ) Bool) : OracleComp (unifSpec + BhCliG S ℓ) Bool :=
  (simulateQ (guardPostCorrBhStep S ℓ) oa).run' (fun _ => false)

private theorem cliGameAdversaryReassoc_guardPostCorrCli (S : Setup) (ℓ : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    cliGameAdversaryReassoc (guardPostCorrCli A) = guardPostCorrBh S ℓ (cliGameAdversaryReassoc A) := by
  let reassocImpl : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliG S ℓ))
    | .inl (.inl (.inl u)) => query (spec := unifSpec + BhCliG S ℓ) (.inl u)
    | .inl (.inl (.inr kq)) => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl kq)))
    | .inl (.inr cq) => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inr cq)))
    | .inr smq => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr smq))
  have hAux : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α)
      (corr : ℕ → Bool),
      simulateQ reassocImpl ((simulateQ guardPostCorrCliStep oa).run corr) =
        (simulateQ (guardPostCorrBhStep S ℓ) (simulateQ reassocImpl oa)).run corr := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind q _ ih =>
        intro corr
        rcases q with qL | ⟨i, sqL | P⟩
        · rcases qL with (u | kq) | cq <;>
          · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, StateT.run_bind, guardPostCorrCliStep, reassocImpl, StateT.run_lift, bind_assoc,
              pure_bind, simulateQ_stateT_query, guardPostCorrBhStep]
            exact bind_congr fun a => ih a corr
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, guardPostCorrCliStep, reassocImpl, StateT.run_get, bind_assoc,
            pure_bind, simulateQ_stateT_query, guardPostCorrBhStep]
          split_ifs
          · simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact ih (bhSmDefaultWithSpqr (.inl sqL)) corr
          · simp only [StateT.run_lift, simulateQ_bind, simulateQ_spec_q, simulateQ_pure, bind_assoc, pure_bind]
            exact bind_congr fun a => ih a corr
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, guardPostCorrCliStep, reassocImpl, StateT.run_lift, bind_assoc,
            pure_bind, simulateQ_stateT_query, guardPostCorrBhStep]
          refine bind_congr fun r => ?_
          split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, pure_bind]
          · exact ih r (Function.update corr i true)
          · exact ih r corr
  have h1 := congrArg (Prod.fst <$> ·) (hAux A.run (fun _ => false))
  have hCongr : ∀ {α : Type} (f g : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliG S ℓ))) (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α),
      (∀ q, f q = g q) → simulateQ f oa = simulateQ g oa := fun _ _ oa h => congrArg (simulateQ · oa) (funext h)
  dsimp only [cliGameAdversaryReassoc, guardPostCorrCli, guardPostCorrBh, StateT.run']; rw [simulateQ_map]
  exact Eq.trans (congrArg (Prod.fst <$> ·) (hCongr _ reassocImpl _ fun q => by rcases q with (((_ | _) | _) | _) <;> rfl))
    (h1.trans (congrArg (Prod.fst <$> ·) (congrArg (StateT.run · _)
      (congrArg (simulateQ _) (hCongr reassocImpl _ A.run fun q => by rcases q with (((_ | _) | _) | _) <;> rfl)))))

private def wImplFsGuardOf {S : Setup} {ℓ : ℕ} {S_dsl : Sig} {O : _root_.ReductionDsl.Ops S_dsl}
    {ιW : Type} {W : OracleSpec ιW} {J : Iface S_dsl (unifSpec + W)}
    {C : _root_.ReductionDsl.GameCodec S_dsl (BhCliG S ℓ)} {σ : Ty S_dsl}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W) (hComp : Comp O J [σ, C.Q] (.prod C.R σ)) :
    QueryImpl (unifSpec + BhCliG S ℓ) (StateT (σ.denote × (ℕ → Bool)) (OracleComp (unifSpec + W)))
  | .inl u => StateT.lift (query (spec := unifSpec + W) (.inl u))
  | .inr (.inr ⟨i, .inr P⟩) => StateT.mk fun (s, corr) => do
      let (r, s') ← simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inr (.inr ⟨i, .inr P⟩))).run s)
      pure (r, (s', if r.isSome then Function.update corr i true else corr))
  | .inr (.inr ⟨i, .inl sq⟩) => StateT.mk fun (s, corr) =>
      if corr i then pure (bhSmDefaultWithSpqr (.inl sq), (s, corr))
      else do
        let (r, s') ← simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inr (.inr ⟨i, .inl sq⟩))).run s)
        pure (r, (s', corr))
  | .inr (.inl t) => StateT.mk fun (s, corr) => do
      let (r, s') ← simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inr (.inl t))).run s)
      pure (r, (s', corr))

private theorem simulateQ_wireHandler_guardPostCorrBh_eq {S : Setup} {ℓ : ℕ}
    {S_dsl : Sig} {O : _root_.ReductionDsl.Ops S_dsl}
    {ιW : Type} {W : OracleSpec ιW} {J : Iface S_dsl (unifSpec + W)}
    {C : _root_.ReductionDsl.GameCodec S_dsl (BhCliG S ℓ)} {σ : Ty S_dsl}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W) (hComp : Comp O J [σ, C.Q] (.prod C.R σ))
    (oa : OracleComp (unifSpec + BhCliG S ℓ) Bool) (s : σ.denote) (corr : ℕ → Bool) :
    simulateQ eW.impl ((simulateQ (wireHandlerImpl (C := C) hComp)
          ((simulateQ (guardPostCorrBhStep S ℓ) oa).run' corr)).run s) =
      (fun p => (p.1, p.2.1)) <$> (simulateQ (wImplFsGuardOf (S := S) (ℓ := ℓ) eW hComp) oa).run (s, corr) := by
  have hAux : ∀ {α : Type} (ob : OracleComp (unifSpec + BhCliG S ℓ) α) (s : σ.denote) (corr : ℕ → Bool),
      simulateQ eW.impl ((simulateQ (wireHandlerImpl (C := C) hComp)
          ((simulateQ (guardPostCorrBhStep S ℓ) ob).run corr)).run s) =
        (fun p => ((p.1, p.2.2), p.2.1)) <$>
          (simulateQ (wImplFsGuardOf (S := S) (ℓ := ℓ) eW hComp) ob).run (s, corr) := by
    intro α ob
    induction ob using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind q mx ih =>
        intro s corr
        rcases q with u | (tL | ⟨i, sqL | P⟩)
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, guardPostCorrBhStep, StateT.run_lift, bind_assoc, pure_bind]
          change simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inl u)).run s >>= fun p =>
              (simulateQ (wireHandlerImpl (C := C) hComp)
                ((simulateQ (guardPostCorrBhStep S ℓ) (mx p.1)).run corr)).run p.2) =
            (fun z => ((z.1, z.2.2), z.2.1)) <$> ((wImplFsGuardOf (S := S) (ℓ := ℓ) eW hComp (.inl u)).run (s, corr) >>=
              fun p => (simulateQ (wImplFsGuardOf (S := S) (ℓ := ℓ) eW hComp) (mx p.1)).run p.2)
          simp only [wireHandlerImpl, wImplFsGuardOf, StateT.run_lift, map_bind, bind_assoc,
            pure_bind, simulateQ_bind, simulateQ_spec_q, eW.impl_inl]
          exact bind_congr fun a => ih a s corr
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, guardPostCorrBhStep, StateT.run_lift, simulateQ_stateT_query,
            wImplFsGuardOf, StateT.run_mk, map_bind, bind_assoc, pure_bind]
          exact bind_congr fun p => ih p.1 p.2 corr
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, guardPostCorrBhStep, StateT.run_get, wImplFsGuardOf,
            StateT.run_mk, map_bind, bind_assoc, pure_bind]
          split_ifs
          · simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact ih (bhSmDefaultWithSpqr (.inl sqL)) s corr
          · simp only [StateT.run_lift, simulateQ_bind, simulateQ_stateT_query, StateT.run_bind, bind_assoc, pure_bind]
            exact bind_congr fun p => ih p.1 p.2 corr
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, guardPostCorrBhStep, StateT.run_lift, simulateQ_stateT_query,
            wImplFsGuardOf, StateT.run_mk, map_bind, bind_assoc, pure_bind]
          refine bind_congr fun p => ?_
          split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, pure_bind]
          · exact ih p.1 p.2 (Function.update corr i true)
          · exact ih p.1 p.2 corr
  have h1 := congrArg ((fun p : (Bool × (ℕ → Bool)) × σ.denote => (p.1.1, p.2)) <$> ·) (hAux oa s corr)
  have hL : (fun p : (Bool × (ℕ → Bool)) × σ.denote => (p.1.1, p.2)) <$>
        simulateQ eW.impl ((simulateQ (wireHandlerImpl (C := C) hComp)
            ((simulateQ (guardPostCorrBhStep S ℓ) oa).run corr)).run s) =
      simulateQ eW.impl ((simulateQ (wireHandlerImpl (C := C) hComp)
          ((simulateQ (guardPostCorrBhStep S ℓ) oa).run' corr)).run s) := by
    rw [StateT.run', simulateQ_map, StateT.run_map, simulateQ_map]; rfl
  rw [hL, Functor.map_map] at h1; exact h1

private theorem adapterWireIsoR_impl_eq_wireBridge (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    (adapterWireIsoR S ℓ w hw0).impl = wireBridge (adapterCompileIfaceR S ℓ w hw0) := by
  funext q
  have h1 := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.adapterBridgeCompatJR S ℓ w hw0 q
  have hSimId : ∀ {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α),
      simulateQ (adapterWire S ℓ).bridge.toQueryImpl oa = oa := by
    intro _ oa
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q' _ ih =>
        rcases q' with _ | _ <;>
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, adapterWire, _root_.MainSecurity.TargetWireBridge.toQueryImpl, unifBridge] <;>
          exact bind_congr ih
  rwa [hSimId] at h1

/-- Shared evaluation transport for `cliAdapterHop1PureSat.handle` from `wireHandlerImpl` to
`cliAdapterHop1Prog.handle.eval` (reused by `pSat_handle_revDh_eq` and `pSat_handle_smGe_eq`). -/
private theorem pSat_handle_eval_of_prog (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s : (cliAdapterHop1PureSat S ℓ b qStart w hw0).σ.denote) (gq : (BhCliGA S ℓ).Domain)
    (rhs : OracleComp (unifSpec + BhG S ℓ)
      ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).R.prod
        (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).σ).denote)
    (hEval : toVal (adapterOpsHom ℓ x25519DecT x25519EncT).fSort
        (adapterOpsHom ℓ x25519DecT x25519EncT).toDen _ <$>
        (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle.eval
          (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterStateTy S ℓ) s)
            (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq_h w gq)) .nil)) = rhs) :
    simulateQ (adapterWireIsoR S ℓ w hw0).impl
      ((wireHandlerImpl (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle (.inr gq)).run s) =
      (fun p => ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq p.1, p.2)) <$>
        simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl rhs := by
  let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  obtain ⟨_, nsH, _⟩ := noSamples_cliAdapterHop1Atomic S ℓ b qStart
  obtain ⟨_, opH, _⟩ := redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart
  let sE2e := ofAtomicVal ℓ X25519Pt (cliAdapterStateTy S ℓ) s
  let qE2e := (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq_h w gq)
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
  have hEval1 : simulateQ eW.impl (wireEval P_sat.handle ρ) = P_sat.handle.eval ρ := by
    rw [adapterWireIsoR_impl_eq_wireBridge, Computational.Proofs.WordRAM.Compile.WireBridge.wireBridge_sound]
  have hEval2 : P_sat.handle.eval ρ = simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
      ((cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle.eval ρ) :=
    pureAdapterRedOf_handle_eval_eq S ℓ (adapterBaseMP ℓ) w hw0
      (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT) nsH opH ρ
  have hMapEv := mapComp_eval (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle (.cons sE2e (.cons qE2e .nil))
  have hEnv : mapEnv (Γ := [(cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).σ,
      (e2eAdapterCodec S ℓ bhCtlUnStart).Q])
      (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
      (.cons sE2e (.cons qE2e .nil)) = ρ := (rho_handle_state_eq_mapEnv_h S ℓ w s gq).symm
  rw [hEnv] at hMapEv
  have hEval3 : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle.eval ρ = rhs := by
    rw [cliAdapterHop1Atomic_handle_eq]; exact hMapEv.trans hEval
  dsimp only [wireHandlerImpl, StateT.run_mk]
  rw [simulateQ_map, hEval1, hEval2, hEval3]
  rfl

private theorem cliAdapterHop1Prog_handle_revDh (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (sE2e : (cliAdapterStateTy S ℓ).denote) :
    let qRev := (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (.inl (.inl .revealDhSecrets))
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle.eval (.cons sE2e (.cons qRev .nil)) =
      (fun kr : KeyIndResponse => ((Sum.inl (Sum.inl (keyIndRenc (ℓ := ℓ) kr)), sE2e) :
        ((e2eAdapterCodec S ℓ bhCtlUnStart).R.prod
          (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).σ).denote)) <$>
        (query (spec := unifSpec + e2eComposedGameSpec S (CryptoVerification.E2E.BHDRCtlQuery S)
          (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) ℓ)
          (.inr (.inl (.inl .revealDhSecrets)))) := by
  intro qRev
  have hGet0 : ∀ {S₀ : Sig} {t : Ty S₀} {Γ} (v : t.denote) (ρ : Env Γ), (Env.cons v ρ).get .zero = v := fun _ _ => rfl
  have hGetS : ∀ {S₀ : Sig} {t u : Ty S₀} {Γ} (v : u.denote) (ρ : Env Γ) (x : Var Γ t),
      (Env.cons v ρ).get (.succ x) = ρ.get x := fun _ _ _ => rfl
  let Γ_rev : List (Ty (e2eSig ℓ)) :=
    [keyIndRT (ℓ := ℓ), keyIndQT S, Ty.sum (keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
     cliAdapterStateTy S ℓ, (e2eAdapterCodec S ℓ bhCtlUnStart).Q]
  have hStepRev : ∀ kr,
      (stepBaseMirrorHop1Expr S b (decT := x25519DecT) (encT := x25519EncT) (Γ := Γ_rev) (.snd (.snd .v3)) .v1 .v0).eval
        (Env.cons kr (Env.cons (keyIndQenc (S := S) .revealDhSecrets)
          (Env.cons (Sum.inl (keyIndQenc (S := S) .revealDhSecrets))
            (Env.cons sE2e (Env.cons qRev Env.nil))))) = sE2e.2.2 := fun _ => by
    unfold stepBaseMirrorHop1Expr keyIndQenc
    simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v6, hGet0, hGetS]
  have hIsRo : (Computational.Proofs.E2E.Dsl.CliAdapterTblByKind.isRoQueryExpr
      (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
      (Γ := [keyIndQT S, Ty.sum (keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
             cliAdapterStateTy S ℓ, (e2eAdapterCodec S ℓ bhCtlUnStart).Q])
      (.var .zero)).eval
      (Env.cons (keyIndQenc (S := S) .revealDhSecrets)
        (Env.cons (Sum.inl (keyIndQenc (S := S) .revealDhSecrets))
          (Env.cons sE2e (Env.cons qRev Env.nil)))) = false := by
    unfold Computational.Proofs.E2E.Dsl.CliAdapterTblByKind.isRoQueryExpr keyIndQenc
    simp only [Expr.eval, Expr.v0, hGet0]
  dsimp only [cliAdapterHop1Prog, cliAdapterHop1Handle]
  rw [Comp.eval.eq_def]; simp only [Expr.eval, hGet0, hGetS, qRev]
  dsimp only [cliAdapterKiOrCtlArmHop1]
  rw [Comp.eval.eq_def]; simp only [Expr.eval, Expr.v0, hGet0]
  rw [Comp.eval.eq_def]; dsimp only; dsimp only [qRev] at hIsRo hStepRev
  rw [hIsRo]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Comp.eval.eq_def]; dsimp only [cliQuery]; rw [Comp.eval.eq_def]; dsimp only
  simp only [Expr.eval, Expr.v3, hGet0, hGetS, Comp.eval, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
  refine bind_congr fun kr => ?_
  have hS := hStepRev (keyIndRenc (ℓ := ℓ) kr)
  dsimp only [Expr.v0, Expr.v3] at hS; rw [hS]; rfl

private theorem pSat_handle_revDh_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s : (cliAdapterHop1PureSat S ℓ b qStart w hw0).σ.denote) :
    simulateQ (adapterWireIsoR S ℓ w hw0).impl
      ((wireHandlerImpl (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle
          (.inr (.inl (.inl .revealDhSecrets)))).run s) =
      (fun kr => (kr, s)) <$>
        query (spec := unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
          (.inr (.inr (.inl (.inl .revealDhSecrets)))) := by
  have hEval := pSat_handle_eval_of_prog S ℓ b qStart w hw0 s (.inl (.inl .revealDhSecrets))
    ((fun kr : KeyIndResponse =>
        (toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).R (Sum.inl (Sum.inl (keyIndRenc (ℓ := ℓ) kr))), s)) <$>
      query (spec := unifSpec + BhG S ℓ) (.inr (.inl (.inl .revealDhSecrets)))) (by
      rw [show clampSatGq_h w (Sum.inl (Sum.inl KeyIndQuery.revealDhSecrets) : (BhCliGA S ℓ).Domain) =
        .inl (.inl .revealDhSecrets) from rfl,
        cliAdapterHop1Prog_handle_revDh S ℓ b qStart (ofAtomicVal ℓ X25519Pt (cliAdapterStateTy S ℓ) s),
        Functor.map_map]
      exact congrArg (· <$> _) (funext fun kr => Prod.ext rfl (toAtomicVal_ofAtomicVal_h ℓ _ s)))
  rw [hEval, simulateQ_map, Functor.map_map]
  simp only [modelE, Computational.Proofs.ReductionDsl.OpQuery.TEmbed.impl,
    Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid, simulateQ_spec_q, id_map]
  refine congrArg (· <$> _) (funext fun kr => Prod.ext ?_ rfl)
  rw [rdec_sat_toAtomicVal_h]
  cases kr <;> simp [keyIndRdec, keyIndRenc, CryptoVerification.E2E.Costed.bundleOfV,
    CryptoVerification.E2E.Costed.bundleV, CryptoVerification.E2E.Costed.hdrOfV,
    CryptoVerification.E2E.Costed.hdrV, CryptoVerification.E2E.Costed.drKeyOfV,
    CryptoVerification.E2E.Costed.drKeyV]

private theorem pSat_handle_smGe_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (hqSub2 : qStart ≤ 2 ^ (w - 2))
    (s : (cliAdapterHop1PureSat S ℓ b qStart w hw0).σ.denote) (i : ℕ) (hiGe : qStart ≤ i)
    (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain) :
    simulateQ (adapterWireIsoR S ℓ w hw0).impl
      ((wireHandlerImpl (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle (.inr (.inr ⟨i, sq⟩))).run s) =
      pure (bhSmDefaultWithSpqr sq, s) := by
  have hNotLt : ¬ (min i (2 ^ (w - 2)) < qStart) := by omega
  let rNone : (e2eAdapterCodec S ℓ bhCtlUnStart).R.denote :=
    (adapterNoneSmRespExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT) (Γ := [])).eval .nil
  let sE2e : (cliAdapterStateTy S ℓ).denote := ofAtomicVal ℓ X25519Pt (cliAdapterStateTy S ℓ) s
  have hProg : (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle.eval
        (.cons sE2e (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq_h w (.inr ⟨i, sq⟩))) .nil)) =
      pure (rNone, sE2e) := by
    have hGet0 : ∀ {S₀ : Sig} {t : Ty S₀} {Γ} (v : t.denote) (ρ : Env Γ), (Env.cons v ρ).get .zero = v := fun _ _ => rfl
    have hGetS : ∀ {S₀ : Sig} {t u : Ty S₀} {Γ} (v : u.denote) (ρ : Env Γ) (x : Var Γ t),
        (Env.cons v ρ).get (.succ x) = ρ.get x := fun _ _ _ => rfl
    dsimp only [cliAdapterHop1Prog, cliAdapterHop1Handle, clampSatGq_h, e2eAdapterCodec]
    rw [Comp.eval.eq_def]; simp only [Expr.eval, hGet0, hGetS]
    rw [Comp.eval.eq_def]
    simp only [Expr.eval, Expr.v0, Expr.v1, hGet0, hGetS,
      show decide (min i (2 ^ (w - 2)) < qStart) = false from decide_eq_false hNotLt,
      Bool.false_eq_true, ↓reduceIte, Comp.eval]; rfl
  have hEval := pSat_handle_eval_of_prog S ℓ b qStart w hw0 s (.inr ⟨i, sq⟩)
    (pure (toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).R rNone, s)) (by
      rw [hProg]
      exact (map_pure _ (rNone, sE2e)).trans (congrArg pure (Prod.ext rfl (toAtomicVal_ofAtomicVal_h ℓ _ s))))
  rw [hEval, simulateQ_pure, map_pure]
  refine congrArg pure (Prod.ext ?_ rfl)
  rw [rdec_sat_toAtomicVal_h]
  rcases sq with (((_ | _) | _) | _) | _ <;> rfl

private theorem mk_ramPhaseHaltsStepAt_of_pureExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S steps fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) (e : PureExec w T S memOK p steps c₀ c₁)
    (hq : c₀.queries ≤ Q) (hRest : ramRunHaltsAt W w p T Q S ansW memOK post fuel c₁)
    (hf : steps + fuel = T) : RAMPhaseHaltsStepAt W w p T Q S ansW memOK post snap bs :=
  ⟨c₀, hLoad, hf ▸ e.ramRunHaltsAt hq hRest⟩

private theorem evalRAMPhase_eq_of_ramLoad_pureExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S steps fuel : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) (e : PureExec w T S memOK p steps c₀ c₁)
    (hf : steps + fuel = T) :
    evalRAMPhase (spec := W) w RAMMacros.none p T snap bs =
      (fun o => match o with | some p => p | none => ([], RAMSnapshot.empty r)) <$>
        ((fun o => o.map fun (out, c) => (out, (⟨c.data, c.touched⟩ : RAMSnapshot r))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T fuel c₁) := by
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase; rw [hLoad]; dsimp only
  have hRun := e.ramRunWithin (W := W) (fuel := fuel)
  rw [hf] at hRun; rw [hRun]
  simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
  exact bind_congr fun o => by cases o <;> rfl

private theorem mk_ramPhaseCanonQueriesWhere_of_pureExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S steps fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) (e : PureExec w T S memOK p steps c₀ c₁)
    (hRest : ramCanonQueriesWhere W w qBufOK p T ansW fuel c₁) (hf : steps + fuel = T) :
    RAMPhaseCanonQueriesWhere W w qBufOK p T ansW snap bs := fun _ hL' => by
  cases Option.some.inj (hLoad.symm.trans hL'); exact hf ▸ e.ramCanonQueriesWhere hRest

private theorem ramCanonQueriesWhere_mono_h {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {qBuf₁ qBuf₂ : ℕ → List Bool → Prop}
    (hImp : ∀ rawLen bs, qBuf₁ rawLen bs → qBuf₂ rawLen bs) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere W w qBuf₁ p T ansW fuel c →
      ramCanonQueriesWhere W w qBuf₂ p T ansW fuel c
  | 0, _, _ => trivial
  | _ + 1, c, h =>
      ⟨by cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query _ _ _ _ => intro hT; have h1 := h.1; rw [hp] at h1; exact hImp _ _ (h1 hT)
            | _ => trivial,
       fun st hst => match st with
        | .next _ => ramCanonQueriesWhere_mono_h hImp (h.2 _ hst)
        | .fault | .halt _ _ => trivial⟩

private theorem simulateQ_wireComp_eq_of_wireQDom
    {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface S (unifSpec + W)} {A : AnsPred J}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W) {honestH : (q : W.Domain) → W.Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + W) (OracleComp (unifSpec + specHonest W honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u)) (Q : W.Domain → Prop)
    (hInr : ∀ q, Q q → impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a, Q (eW.toQ ⟨g, x⟩) → honestH (eW.toQ ⟨g, x⟩) a → A g x (eW.ansBack ⟨g, x⟩ a))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec J) α)
    (hWD : WireQDom J A (fun g x => Q (eW.toQ ⟨g, x⟩)) oa) :
    simulateQ (impl₁ ∘ₛ eW.impl) oa = simulateQ (restrictHonest honestH ∘ₛ eW.impl) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with u | ⟨g, x⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, QueryImpl.compose, eW.impl_inl, simulateQ_spec_q, hInl]
        exact bind_congr fun v => ih v (hWD v)
      · obtain ⟨hQ, hCont⟩ := hWD
        have hEqQ : (impl₁ ∘ₛ eW.impl) (.inr ⟨g, x⟩) = (restrictHonest honestH ∘ₛ eW.impl) (.inr ⟨g, x⟩) := by
          simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q, hInr _ hQ]
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rw [hEqQ]
        simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q, restrictHonest]
        simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
        exact bind_congr fun ⟨a, ha⟩ => ih _ (hCont _ (hHonA g x a hQ ha))

private theorem pSat_handle_noBad_evalRAMPhase (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) {A : AnsPred (adapterCompileIfaceR S ℓ w hw0)}
    {p : RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {σ : Ty (atomicSig ℓ X25519Pt)} (hσ : σ = hop1SatStateTy S ℓ)
    {c : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod σ)}
    (hc : HEq c ((hndlHop1Pipeline S ℓ w hw0).liftComp (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle))
    {s : σ.denote} {gq : (BhCliGA S ℓ).Domain}
    {β : Type} {m : ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) A p t snap bs c
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) m Rel)
    {P : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) → (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
    (hAns : ∀ g x a, P ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a → A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a))
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    IsQueryBoundP (simulateQ (restrictHonest (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) P)
        (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none p t snap bs))
      (isBadSum (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (fun q => isBadInnerHop1Q q = true)) 0 := by
  cases hσ; cases hc
  have hWD := wireQDom_mono (adapterCompileIfaceR S ℓ w hw0)
    (Q₂ := fun g x => ¬ (isBadInnerHop1Q ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = true))
    (fun _ _ hF hT => by rw [hF] at hT; cases hT)
    (pSat_handle_noBad_wireQDom_full S ℓ b qStart w hw0 A s gq hneRev)
  exact isQueryBoundP_zero_evalRAMPhase_of_phaseOKG (adapterWireIsoR S ℓ w hw0) hOK hAns
    (bad := fun q => isBadInnerHop1Q q = true) hWD

section CastImplEq
variable (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w)
  (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
  {honestH : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) → (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
  {impl₁ : QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
    (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestH))}
  (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u))
  (hInr : ∀ q, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
    impl₁ (.inr q) = restrictHonest honestH (.inr q))
  (hHonA : ∀ g x a, (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
      (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
    honestH ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a →
    A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a))
  {σ : Ty (atomicSig ℓ X25519Pt)} (hσ : σ = hop1SatStateTy S ℓ)

include hInl hInr hHonA hσ in
private theorem pSat_handle_castImpl_eq
    {c : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod σ)}
    (hc : HEq c ((hndlHop1Pipeline S ℓ w hw0).liftComp (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle))
    (s : σ.denote) (gq : (BhCliGA S ℓ).Domain) (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval c (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval c (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  cases hσ; cases hc
  have hWD := wireQDom_mono (adapterCompileIfaceR S ℓ w hw0)
    (Q₂ := fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
      (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
    (fun _ _ hF hEq => by rw [hEq] at hF; simp [isBadInnerHop1Q] at hF)
    (pSat_handle_noBad_wireQDom_full S ℓ b qStart w hw0 A s gq hneRev)
  exact simulateQ_wireComp_eq_of_wireQDom (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _ hWD

include hInl hInr hHonA hσ in
private theorem pSat_init_castImpl_eq
    {c : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [.unit] (.prod .unit σ)}
    (hc : HEq c ((hndlHop1Pipeline S ℓ w hw0).liftComp (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init)) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) (wireEval c (.cons () .nil)) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) (wireEval c (.cons () .nil)) := by
  cases hσ; cases hc
  exact simulateQ_wireComp_eq_of_wireQDom (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _
    ((hndlHop1Pipeline S ℓ w hw0).wireQDom_liftComp_of_compQFit A _
      (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init
      (simpleComp_cliAdapterHop1Prog_h S ℓ b qStart).1 (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart).1
      (.cons () .nil) trivial)

include hInl hInr hHonA hσ in
private theorem pSat_finish_castImpl_eq
    {c : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [σ, .bool] .bool}
    (hc : HEq c ((hndlHop1Pipeline S ℓ w hw0).liftComp (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish))
    (s : σ.denote) (bOut : Bool) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) (wireEval c (.cons s (.cons bOut .nil))) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) (wireEval c (.cons s (.cons bOut .nil))) := by
  cases hσ; cases hc
  have h1 := (hndlHop1Pipeline S ℓ w hw0).wireQDom_liftComp_of_compQFit A
    (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
      (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish
    (simpleComp_cliAdapterHop1Prog_h S ℓ b qStart).2.2 (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart).2.2
    (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterStateTy S ℓ) s) (.cons bOut .nil)) trivial
  have hEnv : mapEnv (hndlHop1Pipeline S ℓ w hw0).H.fSort (hndlHop1Pipeline S ℓ w hw0).H.toDen
      (Γ := [cliAdapterStateTy S ℓ, .bool])
      (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterStateTy S ℓ) s) (.cons bOut .nil)) =
      .cons s (.cons bOut .nil) := by dsimp only [mapEnv]; congr 1; exact toAtomicVal_ofAtomicVal_h ℓ _ s
  exact simulateQ_wireComp_eq_of_wireQDom (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _ (hEnv ▸ h1)

end CastImplEq

private theorem ramLoad_of_proj8Lt {r w B : ℕ} (snap : RAMSnapshot (r + 8)) (bs : List Bool)
    (hInB : 1 + wordsFor w bs.length ≤ B) (hw0 : 0 < w) {c₀ : RAMCfg r}
    (hLoad₀ : ramLoad w (proj8Lt B snap) bs = some c₀) :
    ∃ c : RAMCfg (r + 8), ramLoad w snap bs = some c ∧
      CfgLiftLtRel B 0 0 snap.data.regs snap.data.mem (snap.touched.filter (B ≤ ·)) c c₀ := by
  obtain ⟨hFit1, hFit2, _⟩ := ramLoad_eq_some_props hLoad₀
  obtain ⟨c, hc⟩ : ∃ c, ramLoad w snap bs = some c := by
    unfold ramLoad; simp only [hFit1, hFit2, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨c₀', hLoad₀', hRel⟩ := ramLoad_proj8Lt snap bs hInB hw0 hc
  cases Option.some.inj (hLoad₀'.symm.trans hLoad₀)
  have hF : snap.touched.filter (fun a => ¬ a < B) = snap.touched.filter (B ≤ ·) := by
    ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
  exact ⟨c, hc, hF ▸ hRel⟩

private theorem shortAnsNonemptyAt_mprim_h (ℓ : ℕ) :
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) := fun q =>
  let ⟨a, ha⟩ := Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch.shortAnsNonemptyAt_mprimAllCapBudget
    (ℓ := ℓ) (Pt := X25519Pt) x25519Pt_encode_le_512 q
  ⟨a, le_trans ha (Nat.add_le_add_left
    (Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch.mprimAllCapBudget_le_mprimAnsBudget ℓ q) _)⟩

/-- Abstract `PhaseOK`/`PhaseOKG` extraction over opaque `P_sat` and `W0` (zero `whnf` blowup). -/
private theorem phaseOKs_of_residualOK (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n_h : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hOps : RedOps (hop1PureOpOK ℓ) P_sat)
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (W0 : CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q)
    (hOK : CliHop1PhaseResidualOKOf S ℓ qep b qStart qs w n_h hwWin (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) P_sat W0) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n_h
    let counts := bhKindCounts b qStart qDR
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let ws := adapterWire S ℓ
    PhaseOK w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A (compilePhase w E EC W0.rc.init P_sat.init)
      (phaseFuel 35 W0.rc.init P_sat.init) (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) P_sat.init
      (.cons () .nil) id (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) ∧
    (∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (BitCodec.encode gq).length ≤ n_h → W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A (compilePhase w E EC W0.rc.step P_sat.handle)
        (W0.fS gq) snap (ws.game.encQ gq) P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
          (W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1))))) ∧
    (∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) → W0.InvN m rem snap s → W0.Reach m s →
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A (compilePhase w E EC W0.rc.fin P_sat.finish)
        (phaseFuel 35 W0.rc.fin P_sat.finish) snap (ws.cAOut.encode bOut) P_sat.finish
        (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o)) ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n_h →
      W0.fS gq ≤ stepFuel w (phaseFuel 35 W0.rc.step P_sat.handle)
        [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n_h), hop1KFuel1 (sessionIOBound ℓ qep n_h)] ws.game gq) := by
  intro qDR qTot nAns counts hw0 qcSpec E EC ws
  let sc := adapterSampCodeR S ℓ w hw0
  obtain ⟨_, _, _, hReqI, hReqS, hReqF, _, _, _, hXbI, hXbILe, hXbS, hXbF, hXbFLe,
      hFitsI, hFitsS, hFitsF, hFsLe, hDsI, hDsS, hDsF, _, _, _⟩ := hOK
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hwWin.2; omega
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt)
    (I := adapterCompileIfaceR S ℓ w hw0) (qc := inferInstance) (ac := inferInstance)
    (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hGen := gen_of_concreteOn_ops E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0) P_sat
    hExtOn hSampOK qcSpec.qc_ok hOps hU (le_refl 35) hwB
  have genStep := concreteCompileComp_okAtOn_on E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0)
    hExtOn hSampOK qcSpec.qc_ok (le_refl 35) hwB hXbS hOps.2.1 hU.handle
  refine ⟨phaseOK_of_genOKC (hGen.init hXbI) W0.rc.init (le_trans (Nat.le_add_left _ _) hReqI.1)
      _ _ _ hXbILe _ _ hDsI hFitsI,
    fun m rem gq snap s hm hpos hrem hgq hI hR => by
      obtain ⟨hfle, hds⟩ := hDsS m rem gq snap s hm hpos hrem hgq hI hR
      exact phaseOKG_mono w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A _ hfle _ _ _ _ _ _
        (phaseOKG_of_genOKCF genStep W0.rc.step (le_trans (Nat.le_add_left _ _) hReqS.1)
          snap (ws.game.encQ gq) _ _ le_rfl id _ hds (hFitsS m rem gq snap s hm hpos hrem hgq hI hR)),
    fun m rem snap s bOut hm hrem hI hR =>
      phaseOKG_of_genOKC (hGen.finish hXbF) W0.rc.fin (le_trans (Nat.le_add_left _ _) hReqF.1)
        _ _ _ (hXbFLe m rem snap s bOut hm hrem hI hR) _ _
        (hDsF m rem snap s bOut hm hrem hI hR) (hFitsF m rem snap s bOut hm hrem hI hR),
    hFsLe⟩

private theorem hndlHop1_handle_noBad_evalRAMPhase (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    ∀ {p : RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
      {s : P_sat.σ.denote} {gq : (BhCliGA S ℓ).Domain}
      {β : Type} {m : ((e2eBhAdapterCodecSat S ℓ X25519Pt w).R.prod P_sat.σ).denote → β}
      {Rel : List Bool × RAMSnapshot numRegs → β → Prop},
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A p t snap bs P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) m Rel →
      gq ≠ .inl (.inl .revealDhSecrets) →
      (simulateQ (restrictHonest (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) (hop1HonestW w S ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none p t snap bs)).IsQueryBoundP
        (isBadSum (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (fun q => isBadInnerHop1Q q = true)) 0 := by
  intro hw0 qcSpec P_sat p t snap bs s gq β m Rel hOK hRev
  exact pSat_handle_noBad_evalRAMPhase S ℓ b qStart w hw0
    (pSat_σ_eq S ℓ b qStart w hw0) (pSat_handle_heq_lift_h S ℓ b qStart w hw0)
    hOK qcSpec.honest_to_A hRev

private theorem nat_4517_le_2p28 : 4517 ≤ 2 ^ 28 :=
  le_trans (show 4517 ≤ 2 ^ 13 by decide) (Nat.pow_le_pow_right (by decide) (by decide))

private theorem nat_fsProl_sub_le (ct L N : ℕ) (h1 : ct = 0) (h2 : L ≤ N) (h3 : 2 ^ 28 ≤ N) :
    ct + (4 * L + 4506) + 11 ≤ 5 * (N + 1) := by
  subst h1
  have h4517 : 4517 ≤ N := le_trans nat_4517_le_2p28 h3
  have h4 : 4 * L ≤ 4 * N := Nat.mul_le_mul_left 4 h2
  calc 0 + (4 * L + 4506) + 11 = 4 * L + 4517 := by omega
    _ ≤ 4 * N + N := Nat.add_le_add h4 h4517
    _ = 5 * N := (Nat.succ_mul 4 N).symm
    _ ≤ 5 * (N + 1) := Nat.mul_le_mul_left 5 (Nat.le_succ N)

private theorem nat_sub_of_add3 {a b c d : ℕ} (h : a + b + c ≤ d) :
    a + c ≤ d - b ∧ b ≤ d ∧ b + (d - b) = d :=
  ⟨by omega, by omega, by omega⟩

private def hndlHop1CastImpl (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) (hndlHop1HonestW w S ℓ b qStart)))
  | .inl u => query (spec := unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (hndlHop1HonestW w S ℓ b qStart)) (.inl u)
  | .inr (.inr (.inl (.inl .revealDhSecrets))) => pure KeyIndResponse.noneResp
  | .inr q' => Subtype.val <$> query (spec := unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (hndlHop1HonestW w S ℓ b qStart)) (.inr q')

private theorem hndlHop1CastImpl_props (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let eW := adapterWireIsoR S ℓ w hw0
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let castImpl := hndlHop1CastImpl w S ℓ b qStart
    (∀ q a, honestH q a → ShortAnsAt W ansW q a) ∧
    AnswersIn (castImpl ∘ₛ eW.impl) qcSpec.A ∧
    (∀ q : W.Domain, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) →
      castImpl (.inr q) = restrictHonest honestH (.inr q)) ∧
    (∀ g x a, eW.toQ ⟨g, x⟩ ≠ (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) →
      honestH (eW.toQ ⟨g, x⟩) a → qcSpec.A g x (eW.ansBack ⟨g, x⟩ a)) := by
  intro W ansW hw0 qcSpec eW honestH castImpl
  have hSubQ : ∀ (q : W.Domain) (a : W.Range q),
      a ∈ support (Subtype.val <$> (query (spec := unifSpec + specHonest W honestH) (.inr q) :
        OracleComp (unifSpec + specHonest W honestH) _)) → honestH q a := by
    intro q a ha; rw [support_map, Set.mem_image] at ha
    obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha; exact ha'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (mp | bq) a ha
    · exact (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) mp a).2 ha
    · exact (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) bq a).2 ha.1
  · intro g x y hy
    have h1 : (castImpl ∘ₛ eW.impl) (.inr ⟨g, x⟩) = eW.ansBack ⟨g, x⟩ <$> castImpl (.inr (eW.toQ ⟨g, x⟩)) := by
      simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q]
    rw [h1, support_map, Set.mem_image] at hy; obtain ⟨a, ha, rfl⟩ := hy
    apply qcSpec.honest_to_A g x a; revert a ha
    rcases hq : eW.toQ ⟨g, x⟩ with mp | ((kq | cq) | sm)
    · exact fun a ha => hSubQ (.inl mp) a ha
    · cases kq with
      | revealDhSecrets =>
          intro a ha
          simp only [castImpl, hndlHop1CastImpl, support_pure, Set.mem_singleton_iff] at ha
          subst ha; exact bhDfltWF_short_and_wf w S ℓ (.inl (.inl .revealDhSecrets))
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
      | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
      | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
          exact fun a ha => hSubQ _ a ha
    · exact fun a ha => hSubQ _ a ha
    · exact fun a ha => hSubQ _ a ha
  · intro q hNe; rcases q with _ | ((kq | _) | _)
    · rfl
    · cases kq with | revealDhSecrets => exact absurd rfl hNe | _ => rfl
    · rfl
    · rfl
  · intro g x a hNe ha; apply qcSpec.honest_to_A g x a; revert a ha
    rcases hq : eW.toQ ⟨g, x⟩ with _ | bq
    · exact fun _ ha => ha
    · intro _ ha
      have hEq := hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart (fun hb => hNe (hq.trans (congrArg Sum.inr hb)))
      exact ⟨by simpa [ShortAnsAt, hEq] using ha.1, ha.2⟩

private theorem gsupp_reach_of_simEq {S_dsl : Sig} {ιW ιW' : Type}
    {W : OracleSpec ιW} {W' : OracleSpec ιW'} {J : Iface S_dsl (unifSpec + W)} {A : AnsPred J}
    {impl₁ impl₂ : QueryImpl (unifSpec + wireSpec J) (OracleComp (unifSpec + W'))}
    {α : Type} {P : α → Prop} {oa : OracleComp (unifSpec + wireSpec J) α}
    (hCA : AnswersIn impl₁ A) (hEq : simulateQ impl₁ oa = simulateQ impl₂ oa)
    (hRS : ∀ v ∈ gsupp J A oa, P v) : ∀ v ∈ support (simulateQ impl₂ oa), P v := fun v hv =>
  hRS v (Computational.Proofs.WordRAM.Compile.Compiled.gsupp_of_simulateQ impl₁ A hCA oa (hEq.symm ▸ hv))

private theorem mem_support_map_eq_fst_of_pure {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {α β γ : Type} (impl : QueryImpl W₁ (OracleComp W₂)) (f : α → β × γ)
    (oa : OracleComp W₁ α) (b₀ : β) (c₀ : γ) (h : f <$> oa = pure (b₀, c₀))
    {z : α} (hz : z ∈ support (simulateQ impl oa)) : (f z).1 = b₀ := by
  have h1 : f z ∈ support (f <$> simulateQ impl oa) := by rw [support_map]; exact Set.mem_image_of_mem f hz
  rw [← simulateQ_map, h, simulateQ_pure, support_pure, Set.mem_singleton_iff] at h1
  exact (Prod.mk.inj h1).1

private theorem hndlHop1_castImpl_eq_restrictHonest (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α)
    (hQ : IsQueryBoundP (simulateQ (restrictHonest (hop1HonestW w S ℓ)) oa)
      (isBadSum (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (fun q => isBadInnerHop1Q q = true)) 0) :
    simulateQ (hndlHop1CastImpl w S ℓ b qStart) oa =
      simulateQ (restrictHonest (hndlHop1HonestW w S ℓ b qStart)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with _ | q'
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, restrictHonest, hndlHop1CastImpl] at hQ ⊢
        rw [isQueryBoundP_query_bind_iff] at hQ; exact bind_congr fun a => ih a (hQ.2 a)
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind] at hQ
        rw [isQueryBoundP_query_bind_iff] at hQ
        have hNotBad : isBadInnerHop1Q q' ≠ true := hQ.1.resolve_right (by omega)
        have hCastQ : hndlHop1CastImpl w S ℓ b qStart (.inr q') =
            restrictHonest (hndlHop1HonestW w S ℓ b qStart) (.inr q') := by
          rcases q' with _ | ((kq | _) | _)
          · rfl
          · cases kq with | revealDhSecrets => exact absurd rfl hNotBad | _ => rfl
          · rfl
          · rfl
        have hHonEq : ∀ a, hndlHop1HonestW w S ℓ b qStart q' a → hop1HonestW w S ℓ q' a := by
          intro a ha
          rcases q' with _ | bq
          · exact ha
          · have hne' : bq ≠ .inl (.inl .revealDhSecrets) := fun h => hNotBad (by subst h; rfl)
            have hEq := hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart hne'
            exact ⟨by simpa [ShortAnsAt, hEq] using ha.1, ha.2⟩
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          hCastQ, restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
        exact bind_congr fun ⟨a, ha⟩ => by
          have hNext := hQ.2 ⟨a, hHonEq a ha⟩
          simp only [isBadSum, hNotBad] at hNext; exact ih a hNext

end Stage1Aux

/-! ### §4b. Shared Wrapper Engine (`WrapEnv`, `WrapFacts`, Phase & Coupling Drivers) -/

section WrapEngine

open Computational.Proofs.WordRAM.Compile.Phase (writeWords_input_ge)

private structure WrapEnv where
  S : Setup
  ℓ : ℕ
  qep : ℕ
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  w : ℕ
  n : ℕ
  hwWin : RAMWordWindow w
  hS : SetupFits32 S
  hℓ : ℓ < 10 ^ 6
  hW : RAMWidthOK w
    (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))

namespace WrapEnv

abbrev hw0 (E : WrapEnv) : 0 < E.w := hwPos E.hwWin
abbrev nH (E : WrapEnv) : ℕ := hndlCliWireBound E.S E.b E.qStart E.n
abbrev qDR (E : WrapEnv) : ℕ := ∑ k ∈ Finset.range E.qStart, E.qs k
abbrev qTot (E : WrapEnv) : ℕ := E.b.q_total + E.qStart + E.qDR
abbrev nAns (E : WrapEnv) : ℕ := sessionGameAnsBound E.ℓ E.qep E.nH
abbrev nIO (E : WrapEnv) : ℕ := sessionIOBound E.ℓ E.qep E.nH
abbrev c1 (E : WrapEnv) : ℕ := cliAdapterStepCostMin E.S E.ℓ E.b E.qStart E.qDR
abbrev counts (E : WrapEnv) : Fin 2 → ℕ := bhKindCounts E.b E.qStart E.qDR
abbrev cBase (E : WrapEnv) : ℕ := hndlHop1CorrBase E.S E.ℓ E.qep E.b E.qStart E.qs E.nH
abbrev ramT (E : WrapEnv) : ℕ := ramTime E.c1 E.qTot E.nIO
abbrev W (E : WrapEnv) := MPrimGA E.ℓ X25519Pt + BhGA E.S E.ℓ
abbrev ws (E : WrapEnv) := adapterWire E.S E.ℓ
noncomputable abbrev qcSpec (E : WrapEnv) := cliHop1QueryCodecSpecTotal E.S E.ℓ E.w E.hwWin E.hℓ
noncomputable abbrev eW (E : WrapEnv) := adapterWireIsoR E.S E.ℓ E.w E.hw0
abbrev ansW (E : WrapEnv) : E.W.Domain → ℕ :=
  ansBudgetSum (W₁ := MPrimGA E.ℓ X25519Pt) (W₂ := BhGA E.S E.ℓ)
    (mprimAnsBudget E.ℓ) (hndlBhAnsBudget E.S E.ℓ E.b E.qStart)
abbrev ansT (E : WrapEnv) : E.W.Domain → ℕ :=
  ansBudgetSum (W₁ := MPrimGA E.ℓ X25519Pt) (W₂ := BhGA E.S E.ℓ)
    (mprimAnsBudget E.ℓ) (bhAnsBudgetTight E.S E.ℓ)
abbrev honestH (E : WrapEnv) := hndlHop1HonestW E.w E.S E.ℓ E.b E.qStart
abbrev castImpl (E : WrapEnv) := hndlHop1CastImpl E.w E.S E.ℓ E.b E.qStart
abbrev memOK (E : WrapEnv) : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < E.ramT
noncomputable abbrev pSat (E : WrapEnv) := cliAdapterHop1PureSat E.S E.ℓ E.b E.qStart E.w E.hw0
noncomputable abbrev H (E : WrapEnv) :=
  hndlHop1BaseResidual E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ E.hW
noncomputable abbrev R1 (E : WrapEnv) :=
  cliHop1Transducer E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.qcSpec E.H
noncomputable abbrev pI1 (E : WrapEnv) : RAMProgram numRegs := E.R1.initP
noncomputable abbrev pH1 (E : WrapEnv) : RAMProgram numRegs := E.R1.handleP
noncomputable abbrev pF1 (E : WrapEnv) : RAMProgram numRegs := E.R1.finishP
noncomputable abbrev Rh (E : WrapEnv) :=
  hndlHop1Transducer E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ E.hW
noncomputable abbrev pI (E : WrapEnv) : RAMProgram (numRegs + 8) := E.Rh.initP
noncomputable abbrev pH (E : WrapEnv) : RAMProgram (numRegs + 8) := E.Rh.handleP
noncomputable abbrev pF (E : WrapEnv) : RAMProgram (numRegs + 8) := E.Rh.finishP
noncomputable abbrev wGuard (E : WrapEnv) := wImplFsGuardOf (S := E.S) (ℓ := E.ℓ) E.eW E.pSat.handle
noncomputable abbrev tH1 (E : WrapEnv) (gq : (BhCliGA E.S E.ℓ).Domain) : ℕ :=
  stepFuel E.w E.R1.tStep E.R1.tStepK E.ws.game gq
noncomputable abbrev tH (E : WrapEnv) (gq : (BhCliGA E.S E.ℓ).Domain) : ℕ :=
  stepFuel E.w E.Rh.tStep E.Rh.tStepK E.ws.game gq
abbrev rem' (E : WrapEnv) (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain) : Fin 2 → ℕ :=
  Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
abbrev invL (E : WrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot E.Rh.r) : Prop :=
  m ≤ E.qTot ∧ (∀ k, rem k ≤ E.counts k) ∧ E.memOK snap.touched ∧
  ∃ s, E.H.w0.InvN m rem (proj8Lt E.cBase snap) s ∧ E.H.w0.Reach m s
abbrev invC (E : WrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot (numRegs + 8))
    (st : E.pSat.σ.denote × (ℕ → Bool)) : Prop :=
  m ≤ E.qTot ∧ (∀ k, rem k ≤ E.counts k) ∧ E.memOK snap.touched ∧
  E.H.w0.InvN m rem (proj8Lt E.cBase snap) st.1 ∧ E.H.w0.Reach m st.1 ∧
  (∀ k < E.qStart, (snap.data.mem (E.cBase + k) ≠ 0) ↔ st.2 k = true) ∧
  (∀ k, E.qStart ≤ k → st.2 k = false)

attribute [local irreducible] cliAdapterHop1PureSat

/-- Shared arithmetic, slicing, cast, and base-residual facts constructed once for all §4b proofs. -/
structure WrapFacts (E : WrapEnv) : Prop where
  hW_lt : (16 * E.ramT + E.nIO + 1) * (E.w + 1) < 2 ^ E.w
  hPow64 : 2 ^ 64 ≤ 2 ^ E.w
  hnIO_ge_28 : 2 ^ 28 ≤ E.nIO
  hnHLeIO : E.nH ≤ E.nIO
  hnAnsLeIO : E.nAns ≤ E.nIO
  hRamGe : 1024 * (E.nIO + 1) ≤ E.ramT
  hCorrAdd : E.cBase + E.qStart = E.ramT
  hCorrBaseGeHB : compNatHB E.nIO ≤ E.cBase
  hFitCorrEnd : Fits E.w (E.cBase + E.qStart)
  hqSub2 : E.qStart ≤ 2 ^ (E.w - 2)
  hq192 : E.qStart < 2 ^ 192
  hLawW : LawfulBitCodec E.W.Domain
  hSMemEq : E.H.w0.S_mem = E.ramT
  hNE : ShortAnsNonemptyAt E.W E.ansW
  hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → E.memOK s₂ → E.memOK s₁
  hBaseCard : (Finset.range E.ramT).card ≤ E.H.w0.S_mem
  hBaseMem : E.memOK (Finset.range E.ramT)
  hCorrTch : ∀ k < E.qStart, E.cBase + k ∈ Finset.range E.ramT
  hRemUpd : ∀ (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain),
    (∀ k, rem k ≤ E.counts k) → ∀ k, E.rem' rem gq k ≤ E.counts k
  hSliceI : ∀ k, E.pI[k + 0]? = (E.pI1[k]?).map (shiftLiftInstr8 0)
  hSliceF : ∀ k, E.pF[k + 0]? = (E.pF1[k]?).map (shiftLiftInstr8 0)
  hSliceH_pre : ∀ j < 112, E.pH[j]? = (hndlHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase)[j]?
  hSliceH_body : ∀ k < E.pH1.length - 1, E.pH[k + 112]? = (E.pH1[k]?).map (shiftLiftInstr8 112)
  hSliceH_ep : ∀ j < 12,
    E.pH[(E.pH1.length - 1 + 112) + j]? =
    (corrEpilogueCode (r := numRegs) E.qStart E.cBase (E.pH1.length - 1 + 112)
      ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]?
  hSliceRev : ∀ j < 34, E.pH[78 + j]? = (revDhHandlerCode (r := numRegs) E.w 1769 13 78)[j]?
  hSliceCorr : ∀ j < 5, E.pH[73 + j]? = (corrHandlerCode (r := numRegs))[j]?
  hFuelDeltaAll : ∀ gq : (BhCliGA E.S E.ℓ).Domain,
    E.tH1 gq + (if bhQueryKind gq = 0 then 5 * (E.nIO + 1) else E.nIO + 1) ≤ E.tH gq
  hHonSub : ∀ q a, E.honestH q a → ShortAnsAt E.W E.ansW q a
  hCastAns : AnswersIn (E.castImpl ∘ₛ E.eW.impl) E.qcSpec.A
  hCastInr : ∀ q : E.W.Domain, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : E.W.Domain) →
    E.castImpl (.inr q) = restrictHonest E.honestH (.inr q)
  hHonA : ∀ g x a, E.eW.toQ ⟨g, x⟩ ≠ (.inr (.inl (.inl .revealDhSecrets)) : E.W.Domain) →
    E.honestH (E.eW.toQ ⟨g, x⟩) a → E.qcSpec.A g x (E.eW.ansBack ⟨g, x⟩ a)

theorem facts (E : WrapEnv) : E.WrapFacts := by
  have hCorrGt := hndlHop1Base_corrBase_gt_HB E.S E.ℓ E.qep E.b E.qStart E.qs E.nH
  have hCorrLe : E.qStart ≤ E.ramT := by
    dsimp only [ramT, c1, qTot, qDR, nIO] at hCorrGt ⊢; omega
  obtain ⟨hW_lt, _, hqSub2, hq192⟩ := width_ramTime_bounds E.qStart E.hwWin E.hW hCorrLe
  have hSMemEq := hndlHop1Base_sMem_eq E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ E.hW
  have hCorrAdd : E.cBase + E.qStart = E.ramT := by
    dsimp only [cBase, hndlHop1CorrBase, ramT, c1, qTot, qDR, nIO] at hCorrGt ⊢; omega
  have hMulW : 16 * E.ramT + E.nIO + 1 ≤ (16 * E.ramT + E.nIO + 1) * (E.w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hSliceH_pre : ∀ j < 112, E.pH[j]? = (hndlHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase)[j]? := fun j hj => by
    change (hndlHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase ++
      shiftLift8 (r := numRegs) 112 E.R1.handleP.dropLast ++
      corrEpilogueCode (r := numRegs) E.qStart E.cBase (112 + (E.R1.handleP.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]? = _
    rw [List.getElem?_append_left (by simp [hndlHop1FsPrologue_length]; omega),
      List.getElem?_append_left (by rw [hndlHop1FsPrologue_length]; exact hj)]
  obtain ⟨hHonSub, hCastAns, hCastInr, hHonA⟩ := hndlHop1CastImpl_props E.S E.ℓ E.b E.qStart E.w E.hwWin E.hℓ
  refine ⟨hW_lt, Nat.pow_le_pow_right (by decide) E.hwWin.1,
    by dsimp only [nIO, sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega,
    by dsimp only [nIO, sessionIOBound, sessionGameAnsBound]; omega,
    by dsimp only [nAns, nIO, sessionIOBound]; omega,
    by unfold ramT ramTime ramTimeK ramQueryIOK ramTime0
       have : 1 * (E.nIO + 1) ≤ (E.qTot + 1) * (E.nIO + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
       omega,
    hCorrAdd,
    by dsimp only [cBase, hndlHop1CorrBase, ramT, c1, qTot, qDR, nIO] at hCorrGt ⊢; omega,
    by rw [hCorrAdd]; dsimp only [ramT, c1, qTot, qDR, nIO, nH] at hMulW ⊢; exact lt_of_le_of_lt (by omega) hW_lt,
    hqSub2, hq192,
    lawfulBitCodec_sum (lawful_mPrimG_domain E.ℓ X25519Pt lawful_x25519Pt) (lawful_bhGADomain E.S E.ℓ),
    hSMemEq,
    Computational.Proofs.WordRAM.Link.BankedChainLinkers.shortAnsNonemptyAt_sum
      (shortAnsNonemptyAt_mprim_h E.ℓ) (shortAnsNonemptyAt_hndlBh E.S E.ℓ E.b E.qStart),
    fun _ _ hSub hm a ha => hm a (hSub ha),
    by rw [hSMemEq]; simp, fun _ ha => Finset.mem_range.mp ha,
    fun k hk => Finset.mem_range.mpr (by omega),
    fun rem gq hrem k => by
      dsimp only [rem']
      by_cases heq : bhQueryKind gq = k
      · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hrem _)
      · rw [Function.update_of_ne (Ne.symm heq)]; exact hrem k,
    fun k => by change (liftRegs8 (r := numRegs) E.pI1)[k + 0]? = _; simp [liftRegs8, shiftLift8],
    fun k => by change (liftRegs8 (r := numRegs) E.pF1)[k + 0]? = _; simp [liftRegs8, shiftLift8],
    hSliceH_pre, ?_, ?_, ?_, ?_,
    fun gq => stepFuel_add_k_le _ (hop1KFuel0 E.S E.ℓ E.b E.qStart E.nIO) (hop1KFuel1 E.nIO)
      (5 * (E.nIO + 1)) (E.nIO + 1) (by omega) gq,
    hHonSub, hCastAns, hCastInr, hHonA⟩
  · intro k hk
    change (hndlHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase ++
      shiftLift8 (r := numRegs) 112 E.pH1.dropLast ++
      corrEpilogueCode (r := numRegs) E.qStart E.cBase (112 + (E.pH1.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[k + 112]? = (E.pH1[k]?).map (shiftLiftInstr8 112)
    have hL1 : (hndlHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase ++
        shiftLift8 (r := numRegs) 112 E.pH1.dropLast).length = 112 + (E.pH1.length - 1) := by
      simp [hndlHop1FsPrologue_length, shiftLift8]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by rw [hndlHop1FsPrologue_length]; omega),
      hndlHop1FsPrologue_length, Nat.add_sub_cancel]
    unfold shiftLift8; rw [List.getElem?_map]
    congr 1; rw [List.dropLast_eq_take, List.getElem?_take_of_lt hk]
  · intro j hj
    change (hndlHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase ++
      shiftLift8 (r := numRegs) 112 E.pH1.dropLast ++
      corrEpilogueCode (r := numRegs) E.qStart E.cBase (112 + (E.pH1.length - 1))
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[(E.pH1.length - 1 + 112) + j]? =
      (corrEpilogueCode (r := numRegs) E.qStart E.cBase (E.pH1.length - 1 + 112)
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]?
    have hL1 : (hndlHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase ++
        shiftLift8 (r := numRegs) 112 E.pH1.dropLast).length = E.pH1.length - 1 + 112 := by
      simp [hndlHop1FsPrologue_length, shiftLift8]; omega
    rw [List.getElem?_append_right (by omega), hL1, Nat.add_sub_cancel_left, Nat.add_comm 112 (E.pH1.length - 1)]
  · intro j hj; rw [hSliceH_pre (78 + j) (by omega)]; unfold hndlHop1FsPrologue
    have hL : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 E.qStart, .jump 112,
        .const s4 884, .branch (.eq s3 s4) 78, .const s7 E.qStart, .jump 112] ++
        scanSmGuardCode E.w E.qStart E.cBase 14 73 112 ++ corrHandlerCode : RAMProgram (numRegs + 8)).length = 78 := rfl
    rw [List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
  · intro j hj; rw [hSliceH_pre (73 + j) (by omega)]; unfold hndlHop1FsPrologue
    have hL : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 E.qStart, .jump 112,
        .const s4 884, .branch (.eq s3 s4) 78, .const s7 E.qStart, .jump 112] ++
        scanSmGuardCode E.w E.qStart E.cBase 14 73 112 : RAMProgram (numRegs + 8)).length = 73 := rfl
    rw [List.getElem?_append_left (by simp [RamGadgets.corrHandlerCode_length]; omega),
      List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]

theorem phaseOKs_and_fsLe (E : WrapEnv) :
    PhaseOK E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A E.pI1
      E.R1.tInit (RAMSnapshot.empty numRegs) (E.ws.cIn.encode ()) E.pSat.init
      (.cons () .nil) id (fun p q => E.ws.cAIn.decodeOut p.1 = q.1 ∧ E.H.w0.InvN E.qTot E.counts p.2 q.2) ∧
    (∀ m rem gq snap s, m < E.qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ E.counts k) →
      (BitCodec.encode gq).length ≤ E.nH → E.H.w0.InvN (m + 1) rem snap s → E.H.w0.Reach (m + 1) s →
      PhaseOKG E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A E.pH1
        (E.H.w0.fS gq) snap (E.ws.game.encQ gq) E.pSat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil)) id
        (Hop1StepRelCanon E.S E.ℓ E.w E.nAns E.hw0 E.pSat gq (E.H.w0.InvN m (E.rem' rem gq)))) ∧
    (∀ m rem snap s bOut, m ≤ E.qTot → (∀ k, rem k ≤ E.counts k) → E.H.w0.InvN m rem snap s → E.H.w0.Reach m s →
      PhaseOKG E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A E.pF1
        E.R1.tFin snap (E.ws.cAOut.encode bOut) E.pSat.finish
        (.cons s (.cons bOut .nil)) id (fun p o => E.ws.cOut.decodeOut p.1 = o)) ∧
    (∀ gq : (BhCliGA E.S E.ℓ).Domain, (BitCodec.encode gq).length ≤ E.nH →
      E.H.w0.fS gq ≤ E.tH1 gq) := by
  obtain ⟨hOps, _, _⟩ := cliAdapterHop1PureSat_static_bounds E.hS E.ℓ E.b E.hw0 E.facts.hq192
  exact phaseOKs_of_residualOK E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hℓ _ hOps
    (cliAdapterHop1PureSat_queriesIn_active E.S E.ℓ E.b E.qStart E.w E.hw0) E.H.w0 E.H.ok

/-- Shared shifted `init` execution data used by both `phases_closed` and `initCoup`. -/
theorem wrap_init_shift (E : WrapEnv) (F : E.WrapFacts) :
    let snapFnI := unproj8Lt E.cBase (RAMSnapshot.empty (numRegs + 8)).data.regs
      (RAMSnapshot.empty (numRegs + 8)).data.mem
      ((RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·))
    (RAMPhaseHaltsStepAt E.W E.w E.pI E.Rh.tInit 0 E.H.w0.S_mem E.ansW E.memOK
        (fun _ snap₀ => E.invL E.qTot E.counts snap₀) (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.pI E.Rh.tInit E.ansW
        (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())) ∧
    RAMPhaseHaltsStepAt E.W E.w E.pI1 E.R1.tInit 0 E.H.w0.S_mem E.ansW
      (fun t => ∀ a ∈ t, a < E.cBase)
      (fun _ snap₀ => (∃ s, E.H.w0.InvN E.qTot E.counts snap₀ s ∧ E.H.w0.Reach E.qTot s) ∧
        ∀ a, E.cBase ≤ a → snap₀.data.mem a = 0)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    (simulateQ E.castImpl (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI1 E.R1.tInit
        (RAMSnapshot.empty numRegs) (BitCodec.encode ())) =
      simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI1 E.R1.tInit
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()))) ∧
    (simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.Rh.tInit
        (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())) =
      (fun p => (p.1, snapFnI p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI1 E.R1.tInit
          (RAMSnapshot.empty numRegs) (BitCodec.encode ()))) := by
  intro snapFnI
  obtain ⟨cI₀, hLoadI₀, hRunI₀⟩ := (hndlHop1Base_init_halts_canon_lt E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ E.hW).1
  change ramLoad E.w (RAMSnapshot.empty numRegs) (BitCodec.encode ()) = some cI₀ at hLoadI₀
  have hqI0 : cI₀.queries = 0 := (ramLoad_eq_some_props hLoadI₀).2.2.2.2.1
  have hI_ans := ramRunHaltsAt_zeroRemQueries_congr (ans₁ := E.ansT) (ans₂ := E.ansW)
    (qBufOK' := hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.R1.tInit hqI0 hRunI₀
  have hWfI : wordsFor E.w (BitCodec.encode ()).length ≤ 1 := by
    have hw0 := E.hw0
    change wordsFor E.w 0 ≤ 1; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; omega
  have hInLtI : 1 + wordsFor E.w (BitCodec.encode ()).length ≤ E.cBase := by
    have := F.hCorrBaseGeHB; dsimp only [compNatHB] at this; omega
  have hI_mem0 : ∀ a, E.cBase ≤ a → cI₀.data.mem a = 0 := fun a ha => by
    rw [(ramLoad_eq_some_props hLoadI₀).2.2.2.2.2.2.1]
    exact (writeWords_input_ge _ _ _ _ (by rw [packBits_length E.hw0]; omega)).trans rfl
  have hI_runM := ramRunHaltsAt_preserves_mem_ge hI_mem0 hI_ans.1
  have hLoadI_p : ramLoad E.w (proj8Lt E.cBase (RAMSnapshot.empty (numRegs + 8))) (BitCodec.encode ()) = some cI₀ := by
    simpa [proj8Lt_empty] using hLoadI₀
  obtain ⟨cI_h, hLI_h, hRelI⟩ := ramLoad_of_proj8Lt (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ()) hInLtI E.hw0 hLoadI_p
  have hBS_I : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < E.cBase) →
      (t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·)).card ≤ E.H.w0.S_mem ∧
      E.memOK (t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·)) := fun t₀ ht₀ => by
    have hAll : ∀ a ∈ t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·), a < E.ramT := fun a ha => by
      simp [RAMSnapshot.empty] at ha; have := ht₀ a ha; have := F.hCorrAdd; omega
    exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx)) (by rw [Finset.card_range, F.hSMemEq]), hAll⟩
  have hShiftI_all := ramRun_shiftLift8_lt (P := E.honestH) E.hw0 F.hSliceI
    (le_of_eq (Nat.add_zero E.R1.tInit)) F.hNE F.hHonSub hBS_I le_rfl hRelI hI_runM hI_ans.2
  have hShiftI : simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.Rh.tInit
        (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())) =
      (fun p => (p.1, snapFnI p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI1 E.R1.tInit
          (RAMSnapshot.empty numRegs) (BitCodec.encode ())) := by
    change simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.R1.tInit
        (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())) = _
    have hEq := evalRAMPhase_of_ramRunWithin_lt_restrictHonest F.hHonSub hLI_h hLoadI_p
      (Nat.zero_le E.R1.tInit) (PureExec.refl (memOK := E.memOK) cI_h) hI_runM (fun _ => snapFnI) hShiftI_all.2.2
    rw [proj8Lt_empty] at hEq; exact hEq
  refine ⟨⟨⟨cI_h, hLI_h, ramRunHaltsAt_mono_post_h (fun _ _ hm ⟨snap₀, ⟨hp₀, hM0⟩, hT0, hEq⟩ => by
      refine ⟨le_rfl, fun _ => le_rfl, hm, ?_⟩
      rw [hEq, proj8Lt_unproj8Lt _ _ _ (fun a ha => (Finset.mem_filter.mp ha).2) snap₀ hM0 hT0]; exact hp₀) hShiftI_all.1⟩,
    fun _ hL' => by cases Option.some.inj (hLI_h.symm.trans hL'); exact hShiftI_all.2.1⟩,
    ⟨cI₀, hLoadI₀, hI_runM⟩, ?_, hShiftI⟩
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase
  rw [show ramLoad E.w (RAMSnapshot.empty numRegs) (BitCodec.encode ()) = some cI₀ from hLoadI₀]; dsimp only
  rw [simulateQ_bind, simulateQ_bind]
  have hRunEq : simulateQ E.castImpl (ramRunWithin E.w RAMMacros.none E.pI1 E.R1.tInit E.R1.tInit cI₀) =
      simulateQ (restrictHonest E.honestH) (ramRunWithin E.w RAMMacros.none E.pI1 E.R1.tInit E.R1.tInit cI₀) :=
    ramRunWithin_zeroRemQueries_impl_eq (impl₁ := E.castImpl) (impl₂ := restrictHonest E.honestH) (fun _ => rfl) E.R1.tInit cI₀ hqI0 hI_ans.1
  exact (congrArg (· >>= _) hRunEq).trans (bind_congr fun o => by cases o <;> simp)

/-- Shared shifted `finish` execution data used by both `phases_closed` and `finCoup`. -/
theorem wrap_fin_shift (E : WrapEnv) (F : E.WrapFacts) (m : ℕ) (rem : Fin 2 → ℕ)
    (snap : RAMSnapshot (numRegs + 8)) (s : E.pSat.σ.denote) (bOut : Bool)
    (hqLe : m ≤ E.qTot) (hrem : ∀ k, rem k ≤ E.counts k) (hTch : E.memOK snap.touched)
    (hI : E.H.w0.InvN m rem (proj8Lt E.cBase snap) s) (hR : E.H.w0.Reach m s) :
    let snapFnF := unproj8Lt E.cBase snap.data.regs snap.data.mem (snap.touched.filter (E.cBase ≤ ·))
    (RAMPhaseHaltsStepAt E.W E.w E.pF E.Rh.tFin 0 E.H.w0.S_mem E.ansW E.memOK
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail)) snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.pF E.Rh.tFin E.ansW snap (BitCodec.encode bOut)) ∧
    (simulateQ E.castImpl (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF1 E.R1.tFin
        (proj8Lt E.cBase snap) (BitCodec.encode bOut)) =
      simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF1 E.R1.tFin
        (proj8Lt E.cBase snap) (BitCodec.encode bOut))) ∧
    (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.Rh.tFin snap (BitCodec.encode bOut)) =
      (fun p => (p.1, snapFnF p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF1 E.R1.tFin (proj8Lt E.cBase snap) (BitCodec.encode bOut))) := by
  intro snapFnF
  obtain ⟨⟨cF₀, hLoadF₀, hRunF₀⟩, _⟩ := hndlHop1Base_finish_halts_canon_lt E.S E.ℓ E.qep E.b E.qStart E.qs E.w
    E.nH E.hwWin E.hS E.hℓ E.hW m rem (proj8Lt E.cBase snap) s bOut hqLe hrem (proj8Lt_touched_lt _ snap) hI hR
  have hqF0 : cF₀.queries = 0 := (ramLoad_eq_some_props hLoadF₀).2.2.2.2.1
  have hF_ans := ramRunHaltsAt_zeroRemQueries_congr (ans₁ := E.ansT) (ans₂ := E.ansW)
    (qBufOK' := hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.R1.tFin hqF0 hRunF₀
  have hInLtF : 1 + wordsFor E.w (BitCodec.encode bOut).length ≤ E.cBase := by
    have : wordsFor E.w (BitCodec.encode bOut).length ≤ 1 := by
      rw [show (BitCodec.encode bOut).length = 1 by cases bOut <;> rfl]
      unfold wordsFor; simp only [Nat.ne_of_gt E.hw0, ↓reduceIte]
      rw [show 1 + E.w - 1 = E.w by omega, Nat.div_self E.hw0]
    have := F.hCorrBaseGeHB; dsimp only [compNatHB] at this; omega
  obtain ⟨cF_h, hLF_h, hRelF⟩ := ramLoad_of_proj8Lt snap (BitCodec.encode bOut) hInLtF E.hw0 hLoadF₀
  have hBS_F : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < E.cBase) →
      (t₀ ∪ snap.touched.filter (E.cBase ≤ ·)).card ≤ E.H.w0.S_mem ∧
      E.memOK (t₀ ∪ snap.touched.filter (E.cBase ≤ ·)) := fun t₀ ht₀ => by
    have hAll : ∀ a ∈ t₀ ∪ snap.touched.filter (E.cBase ≤ ·), a < E.ramT := fun a ha => by
      rw [Finset.mem_union] at ha; rcases ha with ha | ha
      · have := ht₀ a ha; have := F.hCorrAdd; omega
      · exact hTch a (Finset.mem_filter.mp ha).1
    exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx)) (by rw [Finset.card_range, F.hSMemEq]), hAll⟩
  have hF_run1 : ramRunHaltsAt E.W E.w E.pF1 E.R1.tFin 0 E.H.w0.S_mem E.ansW _ _ E.R1.tFin cF₀ := hF_ans.1
  have hShiftF_all := ramRun_shiftLift8_lt (P := E.honestH) E.hw0 F.hSliceF
    (le_of_eq (Nat.add_zero E.R1.tFin)) F.hNE F.hHonSub hBS_F le_rfl hRelF hF_run1 hF_ans.2
  have hShiftF : simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.Rh.tFin snap (BitCodec.encode bOut)) =
      (fun p => (p.1, snapFnF p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF1 E.R1.tFin (proj8Lt E.cBase snap) (BitCodec.encode bOut)) := by
    change simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.R1.tFin snap (BitCodec.encode bOut)) = _
    exact evalRAMPhase_of_ramRunWithin_lt_restrictHonest F.hHonSub hLF_h hLoadF₀
      (Nat.zero_le E.R1.tFin) (PureExec.refl (memOK := fun _ => True) cF_h) hF_run1 (fun _ => snapFnF) hShiftF_all.2.2
  refine ⟨⟨⟨cF_h, hLF_h, ramRunHaltsAt_mono_post_h (fun _ _ _ h => h.choose_spec.1) hShiftF_all.1⟩,
    fun _ hL' => by cases Option.some.inj (hLF_h.symm.trans hL'); exact hShiftF_all.2.1⟩, ?_, hShiftF⟩
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase
  rw [show ramLoad E.w (proj8Lt E.cBase snap) (BitCodec.encode bOut) = some cF₀ from hLoadF₀]; dsimp only
  rw [simulateQ_bind, simulateQ_bind]
  have hRunEq : simulateQ E.castImpl (ramRunWithin E.w RAMMacros.none E.pF1 E.R1.tFin E.R1.tFin cF₀) =
      simulateQ (restrictHonest E.honestH) (ramRunWithin E.w RAMMacros.none E.pF1 E.R1.tFin E.R1.tFin cF₀) :=
    ramRunWithin_zeroRemQueries_impl_eq (impl₁ := E.castImpl) (impl₂ := restrictHonest E.honestH) (fun _ => rfl) E.R1.tFin cF₀ hqF0 hF_ans.1
  exact (congrArg (· >>= _) hRunEq).trans (bind_congr fun o => by cases o <;> simp)

private def handleProlDispP {S : Setup} {ℓ : ℕ} (qStart cBase : ℕ)
    (c_h0 cP : RAMCfg (numRegs + 8)) : (BhCliGA S ℓ).Domain → Prop
  | .inl (.inl .revealDhSecrets) => cP.pc = 78
  | .inr ⟨i, .inl _⟩ =>
      if i < qStart ∧ c_h0.data.mem (cBase + i) ≠ 0 then cP.pc = 73
      else cP.pc = 112 ∧ qStart ≤ cP.data.regs s7
  | .inr ⟨i, .inr _⟩ =>
      cP.pc = 112 ∧ (i < qStart → cP.data.regs s7 = i) ∧ (qStart ≤ i → qStart ≤ cP.data.regs s7)
  | _ => cP.pc = 112 ∧ qStart ≤ cP.data.regs s7

/-- Shared `handleP` prologue dispatch result (reused across `phases_closed` and `stepCoup`). -/
structure HandleProlRes (E : WrapEnv) (pH1 : RAMProgram numRegs) (tH1 : ℕ)
    (pH : RAMProgram (numRegs + 8)) (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot (numRegs + 8))
    (s : E.pSat.σ.denote) (gq : (BhCliGA E.S E.ℓ).Domain) (tH_v : ℕ) where
  c₁₀ : RAMCfg numRegs
  c_h0 : RAMCfg (numRegs + 8)
  stepsP : ℕ
  cP : RAMCfg (numRegs + 8)
  hLoad10 : ramLoad E.w (proj8Lt E.cBase snap) (BitCodec.encode gq) = some c₁₀
  hRun10 : ramRunHaltsAt E.W E.w pH1 tH1 1 E.H.w0.S_mem E.ansT (fun t => ∀ a ∈ t, a < E.cBase)
    (fun out snap' => out.length ≤ E.nAns ∧
      BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
      ∃ s', E.H.w0.InvN m (E.rem' rem gq) snap' s' ∧ E.H.w0.Reach m s') tH1 c₁₀
  hCan10 : RAMPhaseCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq))
    pH1 tH1 E.ansT (proj8Lt E.cBase snap) (BitCodec.encode gq)
  hHaltLast10 : ∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := E.W) E.ansT
    (_root_.MainSecurity.ramRunPhase E.w RAMMacros.none pH1 tH1 (proj8Lt E.cBase snap) (BitCodec.encode gq)) →
    c_end.pc = pH1.length - 1
  hLH0 : ramLoad E.w snap (BitCodec.encode gq) = some c_h0
  hRel0 : CfgLiftLtRel E.cBase 0 0 snap.data.regs snap.data.mem (snap.touched.filter (E.cBase ≤ ·)) c_h0 c₁₀
  hc0t : c_h0.time = 0
  hc0q : c_h0.queries = 0
  hc0regs : c_h0.data.regs = snap.data.regs
  hc0mem : c_h0.data.mem = writeWords snap.data.mem 0 ((BitCodec.encode gq).length :: packBits E.w (BitCodec.encode gq))
  hInLtPack : (packBits E.w (BitCodec.encode gq)).length + 1 ≤ E.cBase
  hInTch0 : Finset.range (wordsFor E.w (BitCodec.encode gq).length + 1) ⊆ c_h0.touched
  hMemCorr0 : ∀ k, c_h0.data.mem (E.cBase + k) = snap.data.mem (E.cBase + k)
  hFuelDelta : tH1 + (if bhQueryKind gq = 0 then 5 * (E.nIO + 1) else E.nIO + 1) ≤ tH_v
  hStepsP : stepsP ≤ hndlHop1FsPrologueSteps gq
  eProl : PureExec E.w tH_v E.H.w0.S_mem E.memOK pH stepsP c_h0 cP
  hMemP : cP.data.mem = c_h0.data.mem
  hTchPSub : cP.touched ⊆ Finset.range E.ramT
  hTchPLt : ∀ a < E.cBase, a ∈ cP.touched ↔ a ∈ c_h0.touched
  hEmbP : ∀ j : Fin numRegs, cP.data.regs (emb8 j) = c_h0.data.regs (emb8 j)
  hTimeP : cP.time = c_h0.time + stepsP
  hQP : cP.queries = c_h0.queries
  hDispP : handleProlDispP E.qStart E.cBase c_h0 cP gq

theorem HandleProlRes.corrSync_of_memHi {E : WrapEnv} {pH1 tH1 pH m rem snap s gq tH_v} (F : E.WrapFacts)
    (P : E.HandleProlRes pH1 tH1 pH m rem snap s gq tH_v) {corr : ℕ → Bool}
    (hCorrSync : ∀ k < E.qStart, (snap.data.mem (E.cBase + k) ≠ 0) ↔ corr k = true)
    {c' : RAMCfg (numRegs + 8)} (hMemHi : ∀ a ≥ compNatHB E.nIO, c'.data.mem a = P.cP.data.mem a) :
    ∀ k < E.qStart, (c'.data.mem (E.cBase + k) ≠ 0) ↔ corr k = true := fun k hk => by
  rw [hMemHi (E.cBase + k) (by have := F.hCorrBaseGeHB; omega), congrFun P.hMemP _, P.hMemCorr0 k]
  exact hCorrSync k hk

theorem mkHandleProl (E : WrapEnv) (F : E.WrapFacts) (m : ℕ) (rem : Fin 2 → ℕ)
    (snap : RAMSnapshot (numRegs + 8)) (s : E.pSat.σ.denote) (gq : (BhCliGA E.S E.ℓ).Domain)
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hrem : ∀ k, rem k ≤ E.counts k)
    (hTch : E.memOK snap.touched) (hI : E.H.w0.InvN (m + 1) rem (proj8Lt E.cBase snap) s)
    (hR : E.H.w0.Reach (m + 1) s) (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (tH_v : ℕ) (hFuelDelta : E.tH1 gq + (if bhQueryKind gq = 0 then 5 * (E.nIO + 1) else E.nIO + 1) ≤ tH_v) :
    Nonempty (E.HandleProlRes E.pH1 (E.tH1 gq) E.pH m rem snap s gq tH_v) := by
  obtain ⟨⟨c₁₀, hLoad10, hRun10⟩, hCan10, hHaltLast10⟩ :=
    hndlHop1Base_handle_halts_canon_flat_lt E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ E.hW
      m rem (proj8Lt E.cBase snap) s gq hm hpos hrem (proj8Lt_touched_lt _ snap) hI hR hlen
  have hInLtH : 1 + wordsFor E.w (BitCodec.encode gq).length ≤ E.cBase := by
    clear hFuelDelta
    have := wordsFor_le_self E.w (BitCodec.encode gq).length
    have hCG := F.hCorrBaseGeHB; have := F.hnHLeIO; dsimp only [compNatHB] at hCG; omega
  have hInLtPack : (packBits E.w (BitCodec.encode gq)).length + 1 ≤ E.cBase := by
    clear hFuelDelta; rw [packBits_length E.hw0]; omega
  obtain ⟨c_h0, hLH0, hRel0⟩ := ramLoad_of_proj8Lt snap (BitCodec.encode gq) hInLtH E.hw0 hLoad10
  obtain ⟨hFitLen, _, hc0pc, hc0t, hc0q, hc0regs, hc0mem, hTch0⟩ := ramLoad_eq_some_props hLH0
  have hInTch0 : Finset.range (wordsFor E.w (BitCodec.encode gq).length + 1) ⊆ c_h0.touched := by
    rw [hTch0, packBits_length E.hw0]; exact Finset.subset_union_right
  have hMemW_c : ∀ j < wordsFor E.w (BitCodec.encode gq).length,
      c_h0.data.mem (1 + j) = (packBits E.w (BitCodec.encode gq)).getD j 0 := fun j hj => by
    rw [hc0mem]; have hj' : j < (packBits E.w (BitCodec.encode gq)).length := by rw [packBits_length E.hw0]; exact hj
    simp [writeWords, Nat.add_comm 1 j, hj']
  have hMemCorr0 : ∀ k, c_h0.data.mem (E.cBase + k) = snap.data.mem (E.cBase + k) := fun k => by
    clear hFuelDelta; rw [hc0mem]; exact writeWords_input_ge _ _ _ _ (by omega)
  have hTch0Sub : c_h0.touched ⊆ Finset.range E.ramT := fun a ha => by
    clear hFuelDelta; rw [hTch0, Finset.mem_union] at ha; apply Finset.mem_range.mpr
    rcases ha with ha | ha
    · exact hTch a ha
    · rw [Finset.mem_range] at ha; have := F.hCorrAdd; omega
  have hDispTime : c_h0.time + hndlHop1FsPrologueSteps gq ≤ tH_v := by
    have hFD' := hFuelDelta; clear hFuelDelta
    generalize E.tH1 gq = t1 at hFD'
    cases gq with
    | inl gInl =>
        dsimp only [hndlHop1FsPrologueSteps]
        have h28 : 4517 ≤ E.nIO := le_trans nat_4517_le_2p28 F.hnIO_ge_28
        have h1 : E.nIO + 1 ≤ (if bhQueryKind (.inl gInl : (BhCliGA E.S E.ℓ).Domain) = 0
            then 5 * (E.nIO + 1) else E.nIO + 1) := by split_ifs <;> omega
        omega
    | inr gInr =>
        dsimp only [hndlHop1FsPrologueSteps]
        have hk0 : bhQueryKind (.inr gInr : (BhCliGA E.S E.ℓ).Domain) = 0 := rfl
        rw [hk0] at hFD'; simp only [↓reduceIte] at hFD'
        exact le_trans (le_trans (Nat.le_add_right _ 11) (nat_fsProl_sub_le _ _ _ hc0t (le_trans hlen F.hnHLeIO) F.hnIO_ge_28))
          (le_trans (Nat.le_add_left _ _) hFD')
  obtain ⟨stepsP, cP, hStepsP, eProl, hMemP, hTchPSub, hTchPLt, hEmbP, hTimeP, hQP, hDispP⟩ :=
    hndlHop1FsPrologue_dispatch F.hMemMono E.pH F.hSliceH_pre E.hwWin.1 E.hwWin.2 F.hqSub2 F.hFitCorrEnd
      gq hFitLen c_h0 hc0pc (Finset.range E.ramT) F.hBaseCard F.hBaseMem hTch0Sub F.hCorrTch hInTch0
      (by rw [hc0mem]; simp [writeWords]) hMemW_c hDispTime
  exact ⟨⟨c₁₀, c_h0, stepsP, cP, hLoad10, hRun10, hCan10, fun _ _ h => hHaltLast10 h, hLH0, hRel0, hc0t, hc0q,
    hc0regs, hc0mem, hInLtPack, hInTch0, hMemCorr0, hFuelDelta, hStepsP, eProl, hMemP, hTchPSub,
    hTchPLt, hEmbP, hTimeP, hQP, by
      rcases gq with (kq | _) | ⟨i, _ | _⟩
      · cases kq <;> exact hDispP
      · exact hDispP
      · exact hDispP
      · exact hDispP⟩⟩

/-- Shared low-memory preservation for `revDh` and `corr` handlers. -/
theorem lowMem_invN_preserved (E : WrapEnv) (F : E.WrapFacts) {pH1 tH1 pH m rem snap s gq tH_v}
    (P : E.HandleProlRes pH1 tH1 pH m rem snap s gq tH_v)
    (hrem : ∀ k, rem k ≤ E.counts k) (hpos : 0 < rem (bhQueryKind gq))
    (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (hI : E.H.w0.InvN (m + 1) rem (proj8Lt E.cBase snap) s) (hR : E.H.w0.Reach (m + 1) s)
    (c' : RAMCfg (numRegs + 8)) (hRegsC : ∀ j : Fin numRegs, c'.data.regs (emb8 j) = P.cP.data.regs (emb8 j))
    (hMemHi : ∀ a ≥ compNatHB E.nIO, c'.data.mem a = P.cP.data.mem a) :
    E.H.w0.InvN m (E.rem' rem gq) (proj8Lt E.cBase ⟨c'.data, c'.touched⟩) s ∧ E.H.w0.Reach m s := by
  have hRegsEq : (proj8Lt E.cBase ⟨c'.data, c'.touched⟩).data.regs = (proj8Lt E.cBase snap).data.regs := by
    funext j; exact (hRegsC j).trans ((P.hEmbP j).trans (congrFun P.hc0regs (emb8 j)))
  have hMemHiSnap : ∀ a ≥ compNatHB E.nIO,
      (proj8Lt E.cBase ⟨c'.data, c'.touched⟩).data.mem a = (proj8Lt E.cBase snap).data.mem a := fun a ha => by
    dsimp only [proj8Lt, proj8LtData]; split_ifs
    · have h3 : P.c_h0.data.mem a = snap.data.mem a := by
        rw [P.hc0mem]; apply writeWords_input_ge; rw [packBits_length E.hw0]
        have := wordsFor_le_self E.w (BitCodec.encode gq).length; have := F.hnHLeIO; dsimp [compNatHB] at ha; omega
      exact (hMemHi a ha).trans ((congrFun P.hMemP a).trans h3)
    · rfl
  exact hndlHop1Base_invN_preserved_of_lowMem E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ
    E.hW gq hrem hpos hI hR hRegsEq hMemHiSnap

/-- Shared `.revealDhSecrets` handler execution. -/
theorem wrap_revDh_exec (E : WrapEnv) (F : E.WrapFacts) {pH1 tH1 m rem snap s tH_v}
    (P : E.HandleProlRes pH1 tH1 E.pH m rem snap s (.inl (.inl .revealDhSecrets)) tH_v)
    {post : List Bool → RAMSnapshot (numRegs + 8) → Prop}
    (hPost : ∀ (ans : KeyIndResponse) (c' : RAMCfg (numRegs + 8)),
      (BitCodec.encode ans).length ≤ E.nAns →
      (∀ a ≥ compNatHB E.nIO, c'.data.mem a = P.cP.data.mem a) →
      (∀ j : Fin numRegs, c'.data.regs (emb8 j) = P.cP.data.regs (emb8 j)) →
      c'.touched ⊆ Finset.range E.ramT → post (BitCodec.encode ans) ⟨c'.data, c'.touched⟩) :
    let revQ : E.W.Domain := .inr (.inl (.inl .revealDhSecrets))
    P.stepsP + (tH_v - P.stepsP) = tH_v ∧
    ramRunHaltsAt E.W E.w E.pH tH_v 1 E.H.w0.S_mem E.ansW E.memOK post (tH_v - P.stepsP) P.cP ∧
    ramCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO 0) E.pH tH_v E.ansW (tH_v - P.stepsP) P.cP ∧
    (∃ snapOf : KeyIndResponse → RAMSnapshot (numRegs + 8),
      (∀ ans, ShortAnsAt E.W E.ansW revQ ans → post (BitCodec.encode ans) (snapOf ans)) ∧
      _root_.MainSecurity.eqOnAnsAt (spec := E.W) E.ansW
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (numRegs + 8)))) <$>
          ramRunWithin (spec := E.W) E.w RAMMacros.none E.pH tH_v (tH_v - P.stepsP) P.cP)
        ((fun ans => some (BitCodec.encode ans, snapOf ans)) <$> query (spec := unifSpec + E.W) (.inr revQ))) := by
  intro revQ
  have hk0 : bhQueryKind (.inl (.inl .revealDhSecrets) : (BhCliGA E.S E.ℓ).Domain) = 0 := rfl
  let mMax : ℕ := max 1 (wordsFor E.w (13 + E.ansW revQ))
  have hAnsQ0Le : E.ansW revQ ≤ E.nAns :=
    hndlBhAnsBudget_le_sessionGameAnsBound E.S E.ℓ E.qep E.b E.qStart E.n (.inl (.inl .revealDhSecrets))
  have hmMaxLe : mMax ≤ E.nIO / 64 + 3 := by
    dsimp only [mMax]; have := F.hnAnsLeIO
    have hwf : wordsFor E.w (13 + E.ansW revQ) ≤ (13 + E.nIO) / 64 + 2 := by
      unfold wordsFor; split_ifs
      · omega
      · have : (13 + E.ansW revQ + E.w - 1) / E.w ≤ (13 + E.nIO) / E.w + 1 := by
          rw [show 13 + E.ansW revQ + E.w - 1 = (13 + E.ansW revQ - 1) + 1 * E.w by omega,
            Nat.add_mul_div_right _ _ E.hw0]
          exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
        have : (13 + E.nIO) / E.w ≤ (13 + E.nIO) / 64 := Nat.div_le_div_left E.hwWin.1 (by decide)
        omega
    omega
  have hmMaxLtHB : mMax ≤ compNatHB E.nIO := by dsimp [compNatHB]; omega
  have hQ0Enc : BitCodec.encode revQ = encOutRevDhBhBits := rfl
  have hPairEnc : ∀ ans : KeyIndResponse,
      (BitCodec.encode (⟨revQ, ans⟩ : Σ q' : E.W.Domain, E.W.Range q')).drop 13 = BitCodec.encode ans ∧
      13 ≤ (BitCodec.encode (⟨revQ, ans⟩ : Σ q' : E.W.Domain, E.W.Range q')).length := fun ans => by
    change (BitCodec.encode revQ ++ BitCodec.encode ans).drop 13 = _ ∧ 13 ≤ (BitCodec.encode revQ ++ BitCodec.encode ans).length
    rw [hQ0Enc]; have hL := encOutRevDhBhBits_len; exact ⟨by list_solve, by list_solve⟩
  have hQBuf0 : hop1KindMatchQBufOK E.S E.ℓ E.nIO 0 13 (BitCodec.encode revQ) :=
    ⟨.inl (.inl .revealDhSecrets), rfl,
      by change encInRevDhBits.length ≤ _; rw [encInRevDhBits_len]; have := F.hnIO_ge_28; omega,
      by change (13 : ℕ) = encInRevDhBits.length + 1; rw [encInRevDhBits_len], rfl⟩
  have hFD := P.hFuelDelta; rw [hk0] at hFD; simp only [↓reduceIte] at hFD
  have hSP := P.hStepsP; dsimp only [hndlHop1FsPrologueSteps] at hSP
  have h28 : 4517 ≤ E.nIO := le_trans nat_4517_le_2p28 F.hnIO_ge_28
  have hMulW : 16 * E.ramT + E.nIO + 1 ≤ (16 * E.ramT + E.nIO + 1) * (E.w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨Nat.add_sub_cancel' (by omega), revDhHandlerCode_exec (W := E.W) (w := E.w) (qConst := 1769) (qLen := 13)
    (basePC := 78) (T := tH_v) (Q := 1) (S := E.H.w0.S_mem) (fuel := tH_v - P.stepsP)
    (memOK := E.memOK) F.hMemMono (ansW := E.ansW) (qBufOK := hop1KindMatchQBufOK E.S E.ℓ E.nIO 0)
    (post := post) E.pH F.hSliceRev (by decide) (by have := E.hwWin.1; omega) revQ
    (by rw [hQ0Enc]; exact encOutRevDhBhBits_len) (by rw [hQ0Enc]; exact encOutRevDhBhBits_nat)
    (by simpa using F.hLawW revQ []) hQBuf0 hPairEnc P.cP P.hDispP mMax le_rfl
    (Finset.range E.ramT) F.hBaseCard F.hBaseMem
    (Finset.range_mono (by have := F.hCorrBaseGeHB; have := F.hCorrAdd; omega)) P.hTchPSub
    (lt_of_lt_of_le (by decide) F.hPow64) (lt_of_lt_of_le (by have := E.hwWin.2; omega) F.hPow64)
    (lt_of_le_of_lt (by have := E.hwWin.2; have := F.hRamGe; have := F.hnAnsLeIO; omega) F.hW_lt)
    (lt_of_le_of_lt (by have := F.hRamGe; omega) F.hW_lt)
    (by rw [P.hQP, P.hc0q]) (by rw [P.hTimeP, P.hc0t]; dsimp only [mMax] at hmMaxLe ⊢; omega)
    (by dsimp only [mMax] at hmMaxLe ⊢; omega)
    (fun ans c' hSh hMemHi hRegsC hTchC _ => by
      have hLenOut : (BitCodec.encode ans).length ≤ E.nAns := by
        have hE : (BitCodec.encode (⟨revQ, ans⟩ : Σ q' : E.W.Domain, E.W.Range q')).length =
            13 + (BitCodec.encode ans).length := by
          change (BitCodec.encode revQ ++ BitCodec.encode ans).length = _
          rw [List.length_append, hQ0Enc, encOutRevDhBhBits_len]
        omega
      exact hPost ans c' hLenOut (fun a ha => hMemHi a (le_trans hmMaxLtHB ha)) hRegsC hTchC)⟩

/-- Shared post-corruption non-corr SM handler execution. -/
theorem wrap_corr_exec (E : WrapEnv) (F : E.WrapFacts) {pH1 tH1 m rem snap s i sqL tH_v}
    (P : E.HandleProlRes pH1 tH1 E.pH m rem snap s (.inr ⟨i, .inl sqL⟩) tH_v)
    (hlen : (BitCodec.encode (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA E.S E.ℓ).Domain)).length ≤ E.nH)
    (hiLt : i < E.qStart) (hNZ : P.c_h0.data.mem (E.cBase + i) ≠ 0)
    {post : List Bool → RAMSnapshot (numRegs + 8) → Prop}
    (hPost : ∀ c' : RAMCfg (numRegs + 8),
      c'.data.mem = Function.update P.cP.data.mem 0 0 →
      (∀ a ≥ compNatHB E.nIO, c'.data.mem a = P.cP.data.mem a) →
      (∀ j : Fin numRegs, c'.data.regs (emb8 j) = P.cP.data.regs (emb8 j)) →
      c'.touched = P.cP.touched → post [false] ⟨c'.data, c'.touched⟩) :
    P.stepsP + (tH_v - P.stepsP) = tH_v ∧
    ramRunHaltsAt E.W E.w E.pH tH_v 1 E.H.w0.S_mem E.ansW E.memOK post (tH_v - P.stepsP) P.cP ∧
    ramCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO 0) E.pH tH_v E.ansW (tH_v - P.stepsP) P.cP ∧
    ∃ c' : RAMCfg (numRegs + 8),
      c'.data.mem = Function.update P.cP.data.mem 0 0 ∧
      (∀ j : Fin numRegs, c'.data.regs (emb8 j) = P.cP.data.regs (emb8 j)) ∧
      c'.touched = P.cP.touched ∧
      ramRunWithin (spec := E.W) E.w RAMMacros.none E.pH tH_v (tH_v - P.stepsP) P.cP = pure (some ([false], c')) := by
  have hpc73 : P.cP.pc = 73 := by simpa [handleProlDispP, hiLt, hNZ] using P.hDispP
  have h0TchP : 0 ∈ P.cP.touched := (P.hTchPLt 0 (by have := F.hCorrBaseGeHB; dsimp [compNatHB] at this; omega)).2
    (P.hInTch0 (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hFD := P.hFuelDelta
  have hk0 : bhQueryKind (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA E.S E.ℓ).Domain) = 0 := rfl
  rw [hk0] at hFD; simp only [↓reduceIte] at hFD
  have hSP := P.hStepsP; dsimp only [hndlHop1FsPrologueSteps] at hSP
  have hTSub := nat_fsProl_sub_le 0 _ _ rfl (le_trans hlen F.hnHLeIO) F.hnIO_ge_28
  exact ⟨Nat.add_sub_cancel' (by omega), corrHandlerCode_exec (W := E.W) (w := E.w) (basePC := 73) (T := tH_v) (Q := 1)
    (S := E.H.w0.S_mem) (fuel := tH_v - P.stepsP) (memOK := E.memOK) (ansW := E.ansW)
    (qBufOK := hop1KindMatchQBufOK E.S E.ℓ E.nIO 0) (post := post) E.pH F.hSliceCorr E.hw0
    (lt_of_lt_of_le (by decide) F.hPow64) h0TchP hpc73 (by rw [P.hTimeP, P.hc0t]; omega) (by omega)
    (by rw [P.hQP, P.hc0q]; omega) (le_trans (Finset.card_le_card P.hTchPSub) F.hBaseCard)
    (F.hMemMono _ _ P.hTchPSub F.hBaseMem) (fun c' hMemC hRegsC hTchC _ _ =>
      hPost c' hMemC (fun a ha => by rw [hMemC, Function.update_of_ne (by dsimp [compNatHB] at ha; omega)]) hRegsC hTchC)⟩

/-- Shared fallthrough (`pc = 112`) shift+epilogue driver. -/
theorem wrap_fall_shift (E : WrapEnv) (F : E.WrapFacts) {m rem snap s gq tH_v}
    (P : E.HandleProlRes E.pH1 (E.tH1 gq) E.pH m rem snap s gq tH_v)
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hrem : ∀ k, rem k ≤ E.counts k)
    (hI : E.H.w0.InvN (m + 1) rem (proj8Lt E.cBase snap) s) (hR : E.H.w0.Reach (m + 1) s)
    (hlen : (BitCodec.encode gq).length ≤ E.nH) (hRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hPc112 : P.cP.pc = 112)
    (hS7Lt : P.cP.data.regs s7 < E.qStart → ∃ i P', gq = .inr ⟨i, .inr P'⟩ ∧ i < E.qStart ∧ P.cP.data.regs s7 = i) :
    let hiTchP := P.cP.touched.filter (E.cBase ≤ ·)
    let snapFnH := corrEpilogueSnap E.cBase E.qStart (P.cP.data.regs s7) P.cP.data.regs P.cP.data.mem hiTchP
    (∀ a ∈ hiTchP, E.cBase ≤ a ∧ a < E.cBase + E.qStart) ∧
    (RAMPhaseHaltsStepAt E.W E.w E.pH tH_v 1 E.H.w0.S_mem E.ansW E.memOK
        (fun out snap' => ∃ snap₀,
          ((out.length ≤ E.nAns ∧
            BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
            ∃ s', E.H.w0.InvN m (E.rem' rem gq) snap₀ s' ∧ E.H.w0.Reach m s') ∧
            ∀ a, E.cBase ≤ a → snap₀.data.mem a = 0) ∧
          (∀ a ∈ snap₀.touched, a < E.cBase) ∧ snap' = snapFnH out snap₀) snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq))
        E.pH tH_v E.ansW snap (BitCodec.encode gq)) ∧
    PhaseOKG E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A E.pH1 (E.tH1 gq)
      (proj8Lt E.cBase snap) (E.ws.game.encQ gq) E.pSat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil)) id
      (Hop1StepRelCanon E.S E.ℓ E.w E.nAns E.hw0 E.pSat gq (E.H.w0.InvN m (E.rem' rem gq))) ∧
    RAMPhaseHaltsStepAt E.W E.w E.pH1 (E.tH1 gq) 1 E.H.w0.S_mem E.ansW (fun t => ∀ a ∈ t, a < E.cBase)
      (fun out snap₀ => (out.length ≤ E.nAns ∧
        BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
        ∃ s', E.H.w0.InvN m (E.rem' rem gq) snap₀ s' ∧ E.H.w0.Reach m s') ∧
        ∀ a, E.cBase ≤ a → snap₀.data.mem a = 0) (proj8Lt E.cBase snap) (BitCodec.encode gq) ∧
    (simulateQ E.castImpl (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH1 (E.tH1 gq)
        (proj8Lt E.cBase snap) (E.ws.game.encQ gq)) =
      simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH1 (E.tH1 gq)
        (proj8Lt E.cBase snap) (E.ws.game.encQ gq))) ∧
    (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH tH_v snap (E.ws.game.encQ gq)) =
      (fun p => (p.1, snapFnH p.1 p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH1 (E.tH1 gq) (proj8Lt E.cBase snap) (E.ws.game.encQ gq))) := by
  intro hiTchP snapFnH
  obtain ⟨_, hStepOK_canon, _, hFsLe⟩ := E.phaseOKs_and_fsLe
  have hLastH := hndlHop1Base_handle_last_eq E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ E.hW
  have hT1Le_aux : ∀ t1 sp,
      t1 + (if bhQueryKind gq = 0 then 5 * (E.nIO + 1) else E.nIO + 1) ≤ tH_v →
      sp ≤ hndlHop1FsPrologueSteps gq → t1 + sp + 11 ≤ tH_v := fun t1 sp hFD hSP => by
    have h28 : 4517 ≤ E.nIO := le_trans nat_4517_le_2p28 F.hnIO_ge_28
    cases gq with
    | inl gInl =>
        dsimp only [hndlHop1FsPrologueSteps] at hSP
        have : E.nIO + 1 ≤ (if bhQueryKind (.inl gInl : (BhCliGA E.S E.ℓ).Domain) = 0
            then 5 * (E.nIO + 1) else E.nIO + 1) := by split_ifs <;> omega
        omega
    | inr gInr =>
        have hk0 : bhQueryKind (.inr gInr : (BhCliGA E.S E.ℓ).Domain) = 0 := rfl
        rw [hk0] at hFD; simp only [↓reduceIte] at hFD; dsimp only [hndlHop1FsPrologueSteps] at hSP
        have hSub := nat_fsProl_sub_le 0 _ _ rfl (le_trans hlen F.hnHLeIO) F.hnIO_ge_28; omega
  have hT1Le : E.tH1 gq + P.stepsP + 11 ≤ tH_v := hT1Le_aux (E.tH1 gq) P.stepsP P.hFuelDelta P.hStepsP
  obtain ⟨hT1Sub, hSpLe, hfEq⟩ := nat_sub_of_add3 hT1Le
  have hStepM : PhaseOKG E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A E.pH1 (E.tH1 gq)
      (proj8Lt E.cBase snap) (E.ws.game.encQ gq) E.pSat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil)) id
      (Hop1StepRelCanon E.S E.ℓ E.w E.nAns E.hw0 E.pSat gq (E.H.w0.InvN m (E.rem' rem gq))) :=
    phaseOKG_mono E.w RAMMacros.none (aEnc E.ℓ X25519Pt) _ _ (hFsLe gq hlen) _ _ _ _ _ _
      (hStepOK_canon m rem gq (proj8Lt E.cBase snap) s hm hpos hrem hlen hI hR)
  have hNoBadPhase := hndlHop1_handle_noBad_evalRAMPhase E.S E.ℓ E.b E.qStart E.w E.hwWin E.hℓ hStepM hRev
  have hCan10_c := P.hCan10 P.c₁₀ P.hLoad10
  have hRun10 := P.hRun10
  have hHaltLast10 := P.hHaltLast10
  have hSliceBody := F.hSliceH_body
  have hSliceEp := F.hSliceH_ep
  change 0 < E.pH1.length ∧ E.pH1[E.pH1.length - 1]? =
    some (.halt (⟨13, lt13_numRegs⟩ : Fin numRegs) (⟨14, lt14_numRegs⟩ : Fin numRegs)) at hLastH
  have hNoBadRun := isQueryBoundP_zero_ramRunWithin_of_evalRAMPhase P.hLoad10 hNoBadPhase
  have hq10 : P.c₁₀.queries = 0 := (ramLoad_eq_some_props P.hLoad10).2.2.2.2.1
  have hAnsEq : ∀ q : E.W.Domain, ¬ (isBadInnerHop1Q q = true) → E.ansT q = E.ansW q := by
    intro q hnb; rcases q with _ | bq
    · rfl
    · have hne' : bq ≠ .inl (.inl .revealDhSecrets) := fun h => hnb (by subst h; rfl)
      exact (hndlBhAnsBudget_eq_tight_of_ne E.S E.ℓ E.b E.qStart hne').symm
  have hCanQ : ∀ rawLen bs, hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq) rawLen bs →
      ∃ q : E.W.Domain, bs = BitCodec.encode q := fun _ _ ⟨bq, _, _, _, h⟩ => ⟨.inr bq, h⟩
  obtain ⟨hRun10_h, hCan10_h⟩ := ramRunHaltsAt_congr_ansBudget_oneQuery F.hLawW hAnsEq hCanQ
    (E.tH1 gq) hq10 hRun10 hCan10_c hNoBadRun
  have hHaltLast10_h : ∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := E.W) E.ansW
      (ramRunWithin (spec := E.W) E.w RAMMacros.none E.pH1 (E.tH1 gq) (E.tH1 gq) P.c₁₀) →
      c_end.pc = E.pH1.length - 1 := fun out c_end ho => by
    apply hHaltLast10; unfold _root_.MainSecurity.ramRunPhase
    rw [show ramLoad E.w (proj8Lt E.cBase snap) (BitCodec.encode gq) = some P.c₁₀ from P.hLoad10]
    exact ramRunWithin_supportAnsAt_subset_of_canon F.hLawW (ans₁ := E.ansT) (ans₂ := E.ansW)
      (fun _ _ ⟨_, hNb⟩ q hDec => hAnsEq q (hNb q hDec)) (fun _ _ ⟨hQ, _⟩ => hCanQ _ _ hQ)
      hCan10_h hRun10_h _ ho
  have hMem10_0 : ∀ a, E.cBase ≤ a → P.c₁₀.data.mem a = 0 := fun a ha => by
    clear hT1Le hT1Sub hSpLe hfEq
    rw [(ramLoad_eq_some_props P.hLoad10).2.2.2.2.2.2.1]
    exact (writeWords_input_ge _ _ _ _ (by have := P.hInLtPack; omega)).trans
      (by dsimp only [proj8Lt, proj8LtData]; simp [show ¬ a < E.cBase by omega])
  have hRun10_m := ramRunHaltsAt_preserves_mem_ge hMem10_0 hRun10_h
  have hHiTchP : ∀ a ∈ hiTchP, E.cBase ≤ a ∧ a < E.cBase + E.qStart :=
    fun a ha => ⟨(Finset.mem_filter.mp ha).2, F.hCorrAdd ▸ F.hMemMono _ _ P.hTchPSub F.hBaseMem a (Finset.mem_filter.mp ha).1⟩
  have hRel112 : CfgLiftLtRel E.cBase 112 P.stepsP P.cP.data.regs P.cP.data.mem hiTchP P.cP P.c₁₀ := by
    clear hT1Le hT1Sub hSpLe hfEq
    refine ⟨by have := (ramLoad_eq_some_props P.hLoad10).2.2.1; omega, fun j => (P.hEmbP j).trans (P.hRel0.2.1 j), fun _ _ => rfl,
      fun a ha => (congrFun P.hMemP a).trans (P.hRel0.2.2.2.1 a ha), fun _ _ => rfl,
      by rw [P.hTimeP, P.hRel0.2.2.2.2.2.1]; omega, P.hQP.trans P.hRel0.2.2.2.2.2.2.1, ?_⟩
    ext a; simp only [Finset.mem_union, hiTchP, Finset.mem_filter]
    by_cases hlt : a < E.cBase
    · have hNotGe : ¬ E.cBase ≤ a := by omega
      simp only [hNotGe, and_false, or_false]
      rw [P.hTchPLt a hlt, P.hRel0.2.2.2.2.2.2.2, Finset.mem_union, Finset.mem_filter]; simp [hNotGe]
    · have hNotIn10 : a ∉ P.c₁₀.touched := fun hmem => by
        rw [(ramLoad_eq_some_props P.hLoad10).2.2.2.2.2.2.2, Finset.mem_union] at hmem
        rcases hmem with hmem | hmem
        · exact absurd (proj8Lt_touched_lt _ snap a hmem) hlt
        · rw [Finset.mem_range] at hmem; have := P.hInLtPack; omega
      simp [Nat.le_of_not_lt hlt, hNotIn10]
  have hNonEmpty : P.cP.data.regs s7 < E.qStart → ∀ out snap₀,
      ((out.length ≤ E.nAns ∧
        BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
        ∃ s', E.H.w0.InvN m (E.rem' rem gq) snap₀ s' ∧ E.H.w0.Reach m s') ∧
        ∀ a, E.cBase ≤ a → snap₀.data.mem a = 0) → 0 < out.length := fun hlt out _ ⟨⟨_, hEnc, _⟩, _⟩ => by
    obtain ⟨i, P', rfl, _, _⟩ := hS7Lt hlt; exact (out_head_eq_isSome_of_encEq i P' out hEnc).1
  have hShiftH_all := ramRun_dropLast_epilogue_lt (P := E.honestH) (fuel' := tH_v - P.stepsP)
    E.hw0 (lt_of_lt_of_le (by decide) F.hPow64) F.hFitCorrEnd (by rw [F.hCorrAdd, F.hSMemEq])
    hLastH hSliceBody hSliceEp hT1Le F.hNE F.hHonSub hHiTchP hNonEmpty
    hT1Sub hRel112 hRun10_m hCan10_h hHaltLast10_h
  have hShiftH := evalRAMPhase_of_ramRunWithin_lt_restrictHonest F.hHonSub P.hLH0 P.hLoad10
    hSpLe P.eProl hRun10_m snapFnH hShiftH_all.2.2
  refine ⟨hHiTchP,
    ⟨mk_ramPhaseHaltsStepAt_of_pureExec P.hLH0 P.eProl (by rw [P.hc0q]; exact Nat.zero_le 1)
       (by change ramRunHaltsAt _ _ _ _ _ _ _ (fun t => ∀ a ∈ t, a < E.ramT) _ _ _; rw [← F.hCorrAdd]; exact hShiftH_all.1) hfEq,
     mk_ramPhaseCanonQueriesWhere_of_pureExec P.hLH0 P.eProl
       (ramCanonQueriesWhere_mono_h (fun _ _ h => h.1) hShiftH_all.2.1) hfEq⟩,
    hStepM, ⟨P.c₁₀, P.hLoad10, hRun10_m⟩,
    hndlHop1_castImpl_eq_restrictHonest E.S E.ℓ E.b E.qStart E.w _ hNoBadPhase, hShiftH⟩

/-- Phase halting & canonical-query obligations for `hndlHop1Transducer` under `E.invL`. -/
theorem phases_closed (E : WrapEnv) :
    (RAMPhaseHaltsStepAt E.W E.w E.pI E.Rh.tInit 0 E.H.w0.S_mem E.ansW E.memOK
      (fun _ snap₀ => E.invL E.qTot E.counts snap₀) (RAMSnapshot.empty E.Rh.r) (BitCodec.encode ()) ∧
     RAMPhaseCanonQueriesWhere E.W E.w (hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.pI E.Rh.tInit E.ansW
      (RAMSnapshot.empty E.Rh.r) (BitCodec.encode ())) ∧
    (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot E.Rh.r) (gq : (BhCliGA E.S E.ℓ).Domain),
      E.invL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ E.nH →
      RAMPhaseHaltsStepAt E.W E.w E.pH (E.tH gq) 1 E.H.w0.S_mem E.ansW E.memOK
        (fun out snap' => out.length ≤ E.nAns ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
          E.invL m (E.rem' rem gq) snap') snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq))
        E.pH (E.tH gq) E.ansW snap (BitCodec.encode gq)) ∧
    (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot E.Rh.r) (bOut : Bool),
      E.invL m rem snap →
      RAMPhaseHaltsStepAt E.W E.w E.pF E.Rh.tFin 0 E.H.w0.S_mem E.ansW E.memOK
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail)) snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.pF E.Rh.tFin E.ansW
        snap (BitCodec.encode bOut)) := by
  have F := E.facts
  refine ⟨(E.wrap_init_shift F).1, ?_,
    fun m rem snap bOut ⟨hqLe, hrem, hTch, s, hI, hR⟩ => (E.wrap_fin_shift F m rem snap s bOut hqLe hrem hTch hI hR).1⟩
  intro m rem snap gq ⟨hqLe, hrem, hTch, s, hI, hR⟩ hpos hlen
  have hFD0 := F.hFuelDeltaAll gq
  generalize E.tH gq = tH_v at hFD0 ⊢
  obtain ⟨P⟩ := E.mkHandleProl F m rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen tH_v hFD0
  clear hFD0
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · subst hRev
    have hExec := E.wrap_revDh_exec F P
      (post := fun out snap' => out.length ≤ E.nAns ∧
        BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhCliGA E.S E.ℓ).Domain) ++ out =
          BitCodec.encode (⟨.inl (.inl .revealDhSecrets),
            E.ws.game.decR (.inl (.inl .revealDhSecrets)) out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
          E.invL m (E.rem' rem _) snap')
      (fun ans c' hLenOut hMemHi hRegsC hTchC => by
        have hDecAns : E.ws.game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode ans) = ans := by
          change _root_.MainSecurity.decodeOrDefault _ (BitCodec.encode ans) = ans
          unfold _root_.MainSecurity.decodeOrDefault
          have hL := lawful_keyIndResponse ans []; simp only [List.append_nil] at hL; rw [hL]
        obtain ⟨hI', hR'⟩ := E.lowMem_invN_preserved F P hrem hpos hlen hI hR c' hRegsC hMemHi
        exact ⟨hLenOut, by rw [hDecAns]; rfl, Nat.le_of_succ_le hqLe, F.hRemUpd rem _ hrem,
          fun a ha => Finset.mem_range.mp (hTchC ha), s, hI', hR'⟩)
    exact ⟨mk_ramPhaseHaltsStepAt_of_pureExec P.hLH0 P.eProl (by rw [P.hc0q]; exact Nat.zero_le 1) hExec.2.1 hExec.1,
      mk_ramPhaseCanonQueriesWhere_of_pureExec P.hLH0 P.eProl hExec.2.2.1 hExec.1⟩
  · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ i < E.qStart ∧ P.c_h0.data.mem (E.cBase + i) ≠ 0
    · rcases hRef with ⟨i, sqL, rfl, hiLt, hNZ⟩
      have hExec := E.wrap_corr_exec F P hlen hiLt hNZ
        (post := fun out snap' => out.length ≤ E.nAns ∧
          BitCodec.encode (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA E.S E.ℓ).Domain) ++ out =
            BitCodec.encode (⟨.inr ⟨i, .inl sqL⟩, E.ws.game.decR (.inr ⟨i, .inl sqL⟩) out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
          E.invL m (E.rem' rem _) snap')
        (fun c' _ hMemHi hRegsC hTchC => by
          obtain ⟨hI', hR'⟩ := E.lowMem_invN_preserved F P hrem hpos hlen hI hR c' hRegsC hMemHi
          exact ⟨by dsimp only [nAns, sessionGameAnsBound, sessionAnsSlack]
                    have h1 : 1 ≤ 2 ^ 28 := le_trans (by decide) nat_4517_le_2p28
                    exact le_trans h1 (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))),
            (sm_nonCorr_decR_false i sqL).2, Nat.le_of_succ_le hqLe, F.hRemUpd rem _ hrem,
            hTchC ▸ F.hMemMono _ _ P.hTchPSub F.hBaseMem, s, hI', hR'⟩)
      exact ⟨mk_ramPhaseHaltsStepAt_of_pureExec P.hLH0 P.eProl (by rw [P.hc0q]; exact Nat.zero_le 1) hExec.2.1 hExec.1,
        mk_ramPhaseCanonQueriesWhere_of_pureExec P.hLH0 P.eProl hExec.2.2.1 hExec.1⟩
    · have hFallP : P.cP.pc = 112 ∧
          (P.cP.data.regs s7 < E.qStart → ∃ i P', gq = .inr ⟨i, .inr P'⟩ ∧ i < E.qStart ∧ P.cP.data.regs s7 = i) := by
        have hD := P.hDispP
        rcases gq with (kq | _) | ⟨i, sqL | P'⟩
        · cases kq with
          | revealDhSecrets => exact absurd rfl hRev
          | _ => dsimp only [handleProlDispP] at hD; exact ⟨hD.1, fun h => absurd hD.2 (by omega)⟩
        · dsimp only [handleProlDispP] at hD; exact ⟨hD.1, fun h => absurd hD.2 (by omega)⟩
        · dsimp only [handleProlDispP] at hD
          simp only [show ¬ (i < E.qStart ∧ P.c_h0.data.mem (E.cBase + i) ≠ 0) from
            fun ⟨h1, h2⟩ => hRef ⟨i, sqL, rfl, h1, h2⟩, ↓reduceIte] at hD
          exact ⟨hD.1, fun h => absurd hD.2 (by omega)⟩
        · dsimp only [handleProlDispP] at hD
          refine ⟨hD.1, fun h => ?_⟩
          by_cases hi : i < E.qStart
          · exact ⟨i, P', rfl, hi, hD.2.1 hi⟩
          · exact absurd (hD.2.2 (Nat.le_of_not_lt hi)) (by omega)
      obtain ⟨hHiTchP, ⟨⟨c0, hL0, hRun0⟩, hCanF⟩, _⟩ := E.wrap_fall_shift F P
        (Nat.lt_of_succ_le hqLe) hpos hrem hI hR hlen hRev hFallP.1 hFallP.2
      refine ⟨⟨c0, hL0, ramRunHaltsAt_mono_post_h (fun out _ hm ⟨snap₀, ⟨⟨hOutL, hEnc, s', hI', hR'⟩, hM0⟩, hT0, hEq⟩ => by
        refine ⟨hOutL, hEnc, Nat.le_of_succ_le hqLe, F.hRemUpd rem gq hrem, hm, s', ?_, hR'⟩
        rw [hEq, proj8Lt_corrEpilogueSnap _ _ _ (fun a ha => (hHiTchP a ha).1) out snap₀ hM0 hT0]; exact hI') hRun0⟩, hCanF⟩

section
attribute [local irreducible] wireEval gsupp

/-- Phase 1 (`init`) coupling for `hndlHop1Transducer`. -/
theorem initCoup (E : WrapEnv) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8)) (q : Unit × (E.pSat.σ.denote × (ℕ → Bool))) =>
        E.ws.cAIn.decodeOut p.1 = q.1 ∧ E.invC E.qTot E.counts p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.Rh.tInit
          (RAMSnapshot.empty (numRegs + 8)) (E.ws.cIn.encode ()))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        ((fun p => (p.1, (p.2, fun (_ : ℕ) => false))) <$>
          simulateQ E.eW.impl (wireEval E.pSat.init (.cons () .nil))))) := by
  have F := E.facts
  obtain ⟨_, hRun1I, hInitR1Eq, hShiftI⟩ := E.wrap_init_shift F
  obtain ⟨hInitOK, _, _, _⟩ := E.phaseOKs_and_fsLe
  have hReachI := E.H.ok.2.2.2.2.2.2.2.1
  have hInitCoup1 := phaseOK_coup E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A
    E.pI1 E.R1.tInit (RAMSnapshot.empty numRegs) (E.ws.cIn.encode ())
    E.pSat.init (.cons () .nil) id _ hInitOK (E.castImpl ∘ₛ E.eW.impl) F.hCastAns
  rw [simulateQ_liftImpl, simulateQ_liftImpl, QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport E.eW E.w RAMMacros.none E.pI1 _ (RAMSnapshot.empty numRegs) (E.ws.cIn.encode ())] at hInitCoup1
  have hInitWDEq := pSat_init_castImpl_eq E.S E.ℓ E.b E.qStart E.w E.hw0 E.qcSpec.A
    (honestH := E.honestH) (impl₁ := E.castImpl) (fun _ => rfl) F.hCastInr F.hHonA
    (pSat_σ_eq E.S E.ℓ E.b E.qStart E.w E.hw0) (pSat_init_heq_lift_h E.S E.ℓ E.b E.qStart E.w E.hw0)
  have hInEnc : E.ws.cIn.encode () = BitCodec.encode () := rfl
  rw [hInEnc] at hInitCoup1 ⊢
  rw [hInitR1Eq, id_map, hInitWDEq, QueryImpl.simulateQ_compose] at hInitCoup1
  have hSuppI0 := ramPhaseHaltsStepAt_support_restrictHonest F.hHonSub hRun1I
  generalize hoa_i : wireEval E.pSat.init (.cons () .nil) = oa_i at hInitCoup1 hInitWDEq hReachI ⊢
  have hInitReach : ∀ q ∈ support (simulateQ (restrictHonest E.honestH) (simulateQ E.eW.impl oa_i)),
      E.H.w0.Reach E.qTot q.2 := fun q hq =>
    gsupp_reach_of_simEq (impl₁ := E.castImpl ∘ₛ E.eW.impl) (impl₂ := restrictHonest E.honestH ∘ₛ E.eW.impl)
      (P := fun v => E.H.w0.Reach E.qTot v.2) F.hCastAns hInitWDEq hReachI q (by rwa [QueryImpl.simulateQ_compose])
  let snapFnI := unproj8Lt E.cBase (RAMSnapshot.empty (numRegs + 8)).data.regs
    (RAMSnapshot.empty (numRegs + 8)).data.mem
    ((RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·))
  have hMapped := (coup_with_both_supp hInitCoup1 hSuppI0 hInitReach).map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8)) (q : Unit × (E.pSat.σ.denote × (ℕ → Bool))) =>
      E.ws.cAIn.decodeOut p.1 = q.1 ∧ E.invC E.qTot E.counts p.2 q.2)
    (f := fun p => (p.1, snapFnI p.2)) (g := fun q => (q.1, (q.2, fun (_ : ℕ) => false)))
    (fun a q₀ ⟨⟨hDec, hInv⟩, ⟨hT0, ⟨_, hM0⟩⟩, hR0⟩ => by
      have hProjEq : proj8Lt E.cBase (snapFnI a.2) = a.2 :=
        proj8Lt_unproj8Lt _ _ _ (fun x hx => (Finset.mem_filter.mp hx).2) a.2 hM0 hT0
      refine ⟨hDec, le_rfl, fun _ => le_rfl, fun x hx => by
        simp [snapFnI, unproj8Lt, RAMSnapshot.empty] at hx; have := hT0 x hx; have := F.hCorrAdd; omega,
        by rw [hProjEq]; exact hInv, hR0, fun k _ => by
          dsimp only [snapFnI, unproj8Lt, RAMSnapshot.empty, RAMData.zero]
          simp only [show ¬ E.cBase + k < E.cBase by omega, ↓reduceIte]; decide,
        fun _ _ => rfl⟩)
  rw [optionT_map_lift, optionT_map_lift, ← hShiftI, ← simulateQ_map] at hMapped
  exact hMapped

end

/-- Phase 3 (`finish`) coupling for `hndlHop1Transducer`. -/
theorem finCoup (E : WrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot (numRegs + 8))
    (st : E.pSat.σ.denote × (ℕ → Bool)) (bOut : Bool) (hInv : E.invC m rem snap st) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8)) (o : Bool) => E.ws.cOut.decodeOut p.1 = o)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.Rh.tFin
          snap (E.ws.cAOut.encode bOut))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (simulateQ E.eW.impl (wireEval E.pSat.finish (.cons st.1 (.cons bOut .nil)))))) := by
  obtain ⟨hqLe, hrem, hTch, hI, hR, _, _⟩ := hInv
  have F := E.facts
  obtain ⟨_, hFinR1Eq, hShiftF⟩ := E.wrap_fin_shift F m rem snap st.1 bOut hqLe hrem hTch hI hR
  obtain ⟨_, _, hFinOK, _⟩ := E.phaseOKs_and_fsLe
  have hFinCoup1 := phaseOKG_coup E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A
    E.pF1 E.R1.tFin (proj8Lt E.cBase snap) (E.ws.cAOut.encode bOut)
    E.pSat.finish (.cons st.1 (.cons bOut .nil)) id (fun p o => E.ws.cOut.decodeOut p.1 = o)
    (hFinOK m rem (proj8Lt E.cBase snap) st.1 bOut hqLe hrem hI hR) (E.castImpl ∘ₛ E.eW.impl) F.hCastAns
  rw [simulateQ_liftImpl, simulateQ_liftImpl, QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport E.eW E.w RAMMacros.none E.pF1 _ _ (E.ws.cAOut.encode bOut)] at hFinCoup1
  have hFinWDEq := pSat_finish_castImpl_eq E.S E.ℓ E.b E.qStart E.w E.hw0 E.qcSpec.A
    (honestH := E.honestH) (impl₁ := E.castImpl) (fun _ => rfl) F.hCastInr F.hHonA
    (pSat_σ_eq E.S E.ℓ E.b E.qStart E.w E.hw0) (pSat_finish_heq_lift_h E.S E.ℓ E.b E.qStart E.w E.hw0) st.1 bOut
  have hOutEnc : E.ws.cAOut.encode bOut = BitCodec.encode bOut := rfl
  rw [hOutEnc] at hFinCoup1 ⊢
  rw [hFinR1Eq, id_map, hFinWDEq, QueryImpl.simulateQ_compose] at hFinCoup1
  let snapFnF := unproj8Lt E.cBase snap.data.regs snap.data.mem (snap.touched.filter (E.cBase ≤ ·))
  have hMapped := hFinCoup1.map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8)) (o : Bool) => E.ws.cOut.decodeOut p.1 = o)
    (f := fun p => (p.1, snapFnF p.2)) (g := id) (fun _ _ hab => hab)
  rw [optionT_map_lift, ← hShiftF, id_map] at hMapped
  exact hMapped

/-- Phase 2 (`handle`) coupling on `.revealDhSecrets` and post-corruption non-corr SM queries. -/
theorem stepCoup_special (E : WrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain)
    (snap : RAMSnapshot (numRegs + 8)) (st : E.pSat.σ.denote × (ℕ → Bool))
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (hInv : E.invC (m + 1) rem snap st)
    (hSpecial : gq = .inl (.inl .revealDhSecrets) ∨ ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
          (q : (BhCliGA E.S E.ℓ).Range gq × (E.pSat.σ.denote × (ℕ → Bool))) =>
        E.ws.game.decR gq p.1 = q.1 ∧ E.invC m (E.rem' rem gq) p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH (E.tH gq) snap (E.ws.game.encQ gq))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr gq)).run st))) := by
  obtain ⟨hqLe, hrem, hTch, hI, hR, hCorrSync, hCorrGe⟩ := hInv
  have F := E.facts
  have hFD0 := F.hFuelDeltaAll gq
  generalize E.tH gq = tH_v at hFD0 ⊢
  obtain ⟨P⟩ := E.mkHandleProl F m rem snap st.1 gq hm hpos hrem hTch hI hR hlen tH_v hFD0
  clear hFD0
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · subst hRev
    let revQ : E.W.Domain := .inr (.inl (.inl .revealDhSecrets))
    have hExec := E.wrap_revDh_exec F P
      (post := fun out snap' => (∀ ans : KeyIndResponse, out = BitCodec.encode ans →
          E.ws.game.decR (.inl (.inl .revealDhSecrets)) out = ans) ∧ E.invC m (E.rem' rem _) snap' st)
      (fun ans c' _ hMemHi hRegsC hTchC => by
        have hDecAns : ∀ ans' : KeyIndResponse, BitCodec.encode ans = BitCodec.encode ans' →
            E.ws.game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode ans) = ans' := fun ans' hEq => by
          have h1 : BitCodec.decode (α := KeyIndResponse) (BitCodec.encode ans) = some (ans, []) := by
            simpa using lawful_keyIndResponse ans []
          have h2 : BitCodec.decode (α := KeyIndResponse) (BitCodec.encode ans') = some (ans', []) := by
            simpa using lawful_keyIndResponse ans' []
          rw [hEq, h2] at h1; cases h1
          change _root_.MainSecurity.decodeOrDefault _ (BitCodec.encode ans) = ans
          unfold _root_.MainSecurity.decodeOrDefault; rw [h2]
        obtain ⟨hI', hR'⟩ := E.lowMem_invN_preserved F P hrem hpos hlen hI hR c' hRegsC hMemHi
        exact ⟨hDecAns, Nat.le_of_succ_le hqLe, F.hRemUpd rem _ hrem,
          fun a ha => Finset.mem_range.mp (hTchC ha), hI', hR', P.corrSync_of_memHi F hCorrSync hMemHi, hCorrGe⟩)
    obtain ⟨snapOf, hSnapPost, hEqOnAns⟩ := hExec.2.2.2
    have hEvalL : simulateQ (restrictHonest E.honestH)
          (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH tH_v snap (E.ws.game.encQ (.inl (.inl .revealDhSecrets)))) =
        (fun z => (BitCodec.encode z.val, snapOf z.val)) <$>
          query (spec := unifSpec + specHonest E.W E.honestH) (.inr revQ) := by
      have hLH0' : ramLoad E.w snap (E.ws.game.encQ (.inl (.inl .revealDhSecrets))) = some P.c_h0 := P.hLH0
      rw [evalRAMPhase_eq_of_ramLoad_pureExec hLH0' P.eProl hExec.1, simulateQ_map,
        eqOnAnsAt_to_restrictHonest F.hHonSub hEqOnAns]
      simp [restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind, revQ]; rfl
    have hEvalR : simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr (.inl (.inl .revealDhSecrets)))).run st) =
        (fun z => (z.val, st)) <$> query (spec := unifSpec + specHonest E.W E.honestH) (.inr revQ) := by
      dsimp only [wGuard, wImplFsGuardOf, StateT.run_mk]
      rw [simulateQ_bind, pSat_handle_revDh_eq E.S E.ℓ E.b E.qStart E.w E.hw0 st.1, simulateQ_map, simulateQ_spec_q]
      simp only [restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind, simulateQ_pure, revQ]; rfl
    rw [hEvalL, hEvalR]
    exact Coup.lift (query (spec := unifSpec + specHonest E.W E.honestH) (.inr revQ))
      (fun z => (BitCodec.encode z.val, snapOf z.val)) (fun z => (z.val, st)) fun z _ =>
      let ⟨hD, hI⟩ := hSnapPost z.val (F.hHonSub revQ z.val z.property); ⟨hD z.val rfl, hI⟩
  · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true
    · obtain ⟨i, sqL, rfl, hStTrue⟩ := hRef
      have hiLt : i < E.qStart := by
        by_contra hGe; exact Bool.noConfusion ((hCorrGe i (Nat.le_of_not_lt hGe)).symm.trans hStTrue)
      have hNZ : P.c_h0.data.mem (E.cBase + i) ≠ 0 := by rw [P.hMemCorr0 i]; exact (hCorrSync i hiLt).2 hStTrue
      have hExec := E.wrap_corr_exec F P hlen hiLt hNZ (post := fun _ snap' => E.invC m (E.rem' rem _) snap' st)
        (fun c' _ hMemHi hRegsC hTchC => by
          obtain ⟨hI', hR'⟩ := E.lowMem_invN_preserved F P hrem hpos hlen hI hR c' hRegsC hMemHi
          exact ⟨Nat.le_of_succ_le hqLe, F.hRemUpd rem _ hrem,
            hTchC ▸ F.hMemMono _ _ P.hTchPSub F.hBaseMem, hI', hR', P.corrSync_of_memHi F hCorrSync hMemHi, hCorrGe⟩)
      obtain ⟨cEnd, _, _, _, hRunCorr⟩ := hExec.2.2.2
      have hEvalL : simulateQ (restrictHonest E.honestH)
            (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH tH_v snap (E.ws.game.encQ (.inr ⟨i, .inl sqL⟩))) =
          pure ([false], (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (numRegs + 8))) := by
        have hLH0' : ramLoad E.w snap (E.ws.game.encQ (.inr ⟨i, .inl sqL⟩)) = some P.c_h0 := P.hLH0
        rw [evalRAMPhase_eq_of_ramLoad_pureExec hLH0' P.eProl hExec.1, hRunCorr]; simp
      have hEvalR : simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr (.inr ⟨i, .inl sqL⟩))).run st) =
          pure (bhSmDefaultWithSpqr (.inl sqL), st) := by simp [wGuard, wImplFsGuardOf, hStTrue]
      have hSuppC := ramPhaseHaltsStepAt_support_restrictHonest F.hHonSub
        (mk_ramPhaseHaltsStepAt_of_pureExec P.hLH0 P.eProl (by rw [P.hc0q]; exact Nat.zero_le 1) hExec.2.1 hExec.1)
      have hPostC : E.invC m (E.rem' rem (.inr ⟨i, .inl sqL⟩)) ⟨cEnd.data, cEnd.touched⟩ st :=
        (hSuppC ([false], ⟨cEnd.data, cEnd.touched⟩) (by
          change _ ∈ support (simulateQ (restrictHonest E.honestH)
            (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH tH_v snap (E.ws.game.encQ (.inr ⟨i, .inl sqL⟩))))
          rw [hEvalL]; simp)).2
      rw [hEvalL, hEvalR]; exact Coup.pure ⟨(sm_nonCorr_decR_false i sqL).1, hPostC⟩
    · exact False.elim (hSpecial.elim hRev hRef)

/-- Phase 2 (`handle`) coupling on all fallthrough queries (including `SM.corr`). -/
theorem stepCoup_else (E : WrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain)
    (snap : RAMSnapshot (numRegs + 8)) (st : E.pSat.σ.denote × (ℕ → Bool))
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (hInv : E.invC (m + 1) rem snap st) (hRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hNotRef : ∀ i sqL, gq = .inr ⟨i, .inl sqL⟩ → st.2 i = false) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
          (q : (BhCliGA E.S E.ℓ).Range gq × (E.pSat.σ.denote × (ℕ → Bool))) =>
        E.ws.game.decR gq p.1 = q.1 ∧ E.invC m (E.rem' rem gq) p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH (E.tH gq) snap (E.ws.game.encQ gq))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr gq)).run st))) := by
  obtain ⟨hqLe, hrem, hTch, hI, hR, hCorrSync, hCorrGe⟩ := hInv
  have F := E.facts
  have hFD0 := F.hFuelDeltaAll gq
  generalize E.tH gq = tH_v at hFD0 ⊢
  obtain ⟨P⟩ := E.mkHandleProl F m rem snap st.1 gq hm hpos hrem hTch hI hR hlen tH_v hFD0
  clear hFD0
  have hFallP : P.cP.pc = 112 ∧
      (∀ i P', gq = .inr ⟨i, .inr P'⟩ → (i < E.qStart → P.cP.data.regs s7 = i) ∧ (E.qStart ≤ i → E.qStart ≤ P.cP.data.regs s7)) ∧
      ((∀ i P', gq ≠ .inr ⟨i, .inr P'⟩) → E.qStart ≤ P.cP.data.regs s7) := by
    have hD := P.hDispP
    rcases gq with (kq | _) | ⟨i, sqL | P'⟩
    · cases kq with
      | revealDhSecrets => exact absurd rfl hRev
      | _ => dsimp only [handleProlDispP] at hD; exact ⟨hD.1, (fun _ _ h => nomatch h), fun _ => hD.2⟩
    · dsimp only [handleProlDispP] at hD; exact ⟨hD.1, (fun _ _ h => nomatch h), fun _ => hD.2⟩
    · dsimp only [handleProlDispP] at hD
      simp only [show ¬ (i < E.qStart ∧ P.c_h0.data.mem (E.cBase + i) ≠ 0) from
        fun ⟨hiLt, hNZ⟩ => Bool.noConfusion (((hCorrSync i hiLt).1 (P.hMemCorr0 i ▸ hNZ)).symm.trans (hNotRef i sqL rfl)),
        ↓reduceIte] at hD
      exact ⟨hD.1, (fun _ _ h => nomatch h), fun _ => hD.2⟩
    · dsimp only [handleProlDispP] at hD
      exact ⟨hD.1, fun _ _ hEq => by cases hEq; exact hD.2, fun hNe => absurd rfl (hNe i P')⟩
  have hS7Lt : P.cP.data.regs s7 < E.qStart → ∃ i P', gq = .inr ⟨i, .inr P'⟩ ∧ i < E.qStart ∧ P.cP.data.regs s7 = i := by
    intro hlt; rcases gq with (_ | _) | ⟨i, _ | P'⟩
    · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
    · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
    · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
    · by_cases hi : i < E.qStart
      · exact ⟨i, P', rfl, hi, (hFallP.2.1 i P' rfl).1 hi⟩
      · exact absurd ((hFallP.2.1 i P' rfl).2 (Nat.le_of_not_lt hi)) (by omega)
  obtain ⟨hHiTchP, _, hStepM, hRun10M, hPhaseCastEq, hShiftH⟩ :=
    E.wrap_fall_shift F P hm hpos hrem hI hR hlen hRev hFallP.1 hS7Lt
  let hiTchP := P.cP.touched.filter (E.cBase ≤ ·)
  let snapFnH := corrEpilogueSnap E.cBase E.qStart (P.cP.data.regs s7) P.cP.data.regs P.cP.data.mem hiTchP
  have hCoupR1 := phaseOKG_coup E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A
    E.pH1 (E.tH1 gq) (proj8Lt E.cBase snap) (E.ws.game.encQ gq) E.pSat.handle
    (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil)) id
    (Hop1StepRelCanon E.S E.ℓ E.w E.nAns E.hw0 E.pSat gq (E.H.w0.InvN m (E.rem' rem gq)))
    hStepM (E.castImpl ∘ₛ E.eW.impl) F.hCastAns
  rw [simulateQ_liftImpl, simulateQ_liftImpl, QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport E.eW E.w RAMMacros.none E.pH1 (E.tH1 gq) _ (E.ws.game.encQ gq)] at hCoupR1
  have hWireCastEq := pSat_handle_castImpl_eq E.S E.ℓ E.b E.qStart E.w E.hw0 E.qcSpec.A
    (honestH := E.honestH) (impl₁ := E.castImpl) (fun _ => rfl) F.hCastInr F.hHonA
    (pSat_σ_eq E.S E.ℓ E.b E.qStart E.w E.hw0) (pSat_handle_heq_lift_h E.S E.ℓ E.b E.qStart E.w E.hw0) st.1 gq hRev
  rw [hPhaseCastEq, id_map, hWireCastEq, QueryImpl.simulateQ_compose] at hCoupR1
  have hSupp10 := ramPhaseHaltsStepAt_support_restrictHonest F.hHonSub hRun10M
  let updCorr (r : (BhCliGA E.S E.ℓ).Range gq) : ℕ → Bool :=
    match gq, r with
    | .inr ⟨i, .inr _⟩, r => if r.isSome then Function.update st.2 i true else st.2
    | _, _ => st.2
  have hRS := E.H.ok.2.2.2.2.2.2.2.2.1 m st.1 hm hR gq hlen
  have hSmGe_opt : ∀ i P', gq = .inr ⟨i, .inr P'⟩ → E.qStart ≤ i →
      (fun (v : (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).R.denote × E.pSat.σ.denote) =>
        ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) v.1, v.2)) <$>
        simulateQ E.eW.impl (wireEval E.pSat.handle (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil))) =
      pure (none, st.1) := fun i P' hEqG hiGe => by
    subst hEqG
    have h := pSat_handle_smGe_eq E.S E.ℓ E.b E.qStart E.w E.hw0 F.hqSub2 st.1 i hiGe (.inr P')
    dsimp only [wireHandlerImpl, StateT.run_mk] at h; rwa [simulateQ_map] at h
  have hRHS_w : ((E.wGuard (.inr gq)).run st) =
      (fun (v : (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).R.denote × E.pSat.σ.denote) =>
        let r := (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq v.1; (r, (v.2, updCorr r))) <$>
        simulateQ E.eW.impl (wireEval E.pSat.handle (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil))) := by
    have h1 : ((E.wGuard (.inr gq)).run st) = (fun p => (p.1, (p.2, updCorr p.1))) <$>
        simulateQ E.eW.impl ((wireHandlerImpl E.pSat.handle (.inr gq)).run st.1) := by
      cases gq with
      | inl _ => dsimp only [wGuard, wImplFsGuardOf, updCorr, StateT.run_mk]; simp [map_eq_bind_pure_comp]
      | inr sm =>
          rcases sm with ⟨i, sqL | _⟩
          · dsimp only [wGuard, wImplFsGuardOf, updCorr, StateT.run_mk]; simp [hNotRef i sqL rfl, map_eq_bind_pure_comp]
          · dsimp only [wGuard, wImplFsGuardOf, updCorr, StateT.run_mk]; simp [map_eq_bind_pure_comp]
    rw [h1]; dsimp only [wireHandlerImpl, StateT.run_mk]; rw [simulateQ_map, Functor.map_map]
  let oa_w := wireEval E.pSat.handle (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil))
  have hStepReach : ∀ z ∈ support (simulateQ (restrictHonest E.honestH) (simulateQ E.eW.impl oa_w)), E.H.w0.Reach m z.2 :=
    fun z hz => gsupp_reach_of_simEq (impl₁ := E.castImpl ∘ₛ E.eW.impl) (impl₂ := restrictHonest E.honestH ∘ₛ E.eW.impl)
      (P := fun v => E.H.w0.Reach m v.2) F.hCastAns hWireCastEq hRS z (by rwa [QueryImpl.simulateQ_compose])
  have hMapped := (coup_with_both_supp
      (Q₂ := fun z => E.H.w0.Reach m z.2 ∧ z ∈ support (simulateQ (restrictHonest E.honestH) (simulateQ E.eW.impl oa_w)))
      hCoupR1 hSupp10 (fun z hz => ⟨hStepReach z hz, hz⟩)).map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8)) (q : (BhCliGA E.S E.ℓ).Range gq × (E.pSat.σ.denote × (ℕ → Bool))) =>
      E.ws.game.decR gq p.1 = q.1 ∧ E.invC m (E.rem' rem gq) p.2 q.2)
    (f := fun p => (p.1, snapFnH p.1 p.2))
    (g := fun v => let r := (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq v.1; (r, (v.2, updCorr r)))
    (fun a q₀ ⟨⟨_, hRdec, _, hInvM⟩, ⟨hT0, ⟨⟨_, hEnc, _⟩, hM0⟩⟩, ⟨hR0, hBSupp⟩⟩ => by
      have hProjEq : proj8Lt E.cBase (snapFnH a.1 a.2) = a.2 :=
        proj8Lt_corrEpilogueSnap _ _ _ (fun x hx => (hHiTchP x hx).1) a.1 a.2 hM0 hT0
      have hTchNew : E.memOK (snapFnH a.1 a.2).touched := fun x hx => by
        dsimp only [snapFnH, corrEpilogueSnap, corrEpilogueTouched] at hx; have := F.hCorrAdd
        split_ifs at hx with hcond
        · rw [Finset.mem_insert, Finset.mem_union] at hx
          rcases hx with rfl | hx | hx
          · omega
          · have := hT0 x hx; omega
          · have := (hHiTchP x hx).2; omega
        · rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · have := hT0 x hx; omega
          · have := (hHiTchP x hx).2; omega
      have hMemAt : ∀ k, (snapFnH a.1 a.2).data.mem (E.cBase + k) =
          if P.cP.data.regs s7 < E.qStart ∧ a.1.getD 0 false = true ∧ E.cBase + k = E.cBase + P.cP.data.regs s7
          then 1 else snap.data.mem (E.cBase + k) := fun k => by
        dsimp only [snapFnH, corrEpilogueSnap, corrEpilogueMem]
        simp only [show ¬ E.cBase + k < E.cBase by omega, ↓reduceIte]
        rw [congrFun P.hMemP _, P.hMemCorr0 k]
      have hNoWr : E.qStart ≤ P.cP.data.regs s7 → ∀ k < E.qStart,
          ((snapFnH a.1 a.2).data.mem (E.cBase + k) ≠ 0) ↔ st.2 k = true := fun hGeS7 k hk => by
        rw [hMemAt k]
        simp only [show ¬ (P.cP.data.regs s7 < E.qStart ∧ a.1.getD 0 false = true ∧
          E.cBase + k = E.cBase + P.cP.data.regs s7) by omega, ↓reduceIte]
        exact hCorrSync k hk
      have hCorrSyncAndGe :
          (∀ k < E.qStart, ((snapFnH a.1 a.2).data.mem (E.cBase + k) ≠ 0) ↔
            updCorr ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq q₀.1) k = true) ∧
          (∀ k, E.qStart ≤ k → updCorr ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq q₀.1) k = false) := by
        cases gq with
        | inl _ => exact ⟨hNoWr (hFallP.2.2 (fun _ _ h => nomatch h)), hCorrGe⟩
        | inr sm =>
            rcases sm with ⟨i, _ | P'⟩
            · exact ⟨hNoWr (hFallP.2.2 (fun _ _ h => nomatch h)), hCorrGe⟩
            · by_cases hi : i < E.qStart
              · have hs7Eq := (hFallP.2.1 i P' rfl).1 hi
                have hHead : a.1.getD 0 false =
                    ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) q₀.1).isSome := by
                  rw [(out_head_eq_isSome_of_encEq i P' a.1 hEnc).2, hRdec]
                dsimp only [updCorr]
                refine ⟨fun k hk => ?_, fun k hk => by
                  split_ifs
                  · rw [Function.update_of_ne (by omega)]; exact hCorrGe k hk
                  · exact hCorrGe k hk⟩
                rw [hMemAt k, hs7Eq, hHead]
                by_cases hIs : ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) q₀.1).isSome = true
                · simp only [hIs, ↓reduceIte]
                  by_cases hki : k = i
                  · subst hki; simp [hi]
                  · simp only [show ¬ (i < E.qStart ∧ True ∧ E.cBase + k = E.cBase + i) by omega,
                      ↓reduceIte, Function.update_of_ne hki]; exact hCorrSync k hk
                · simp only [hIs, Bool.false_eq_true, false_and, and_false, ↓reduceIte]; exact hCorrSync k hk
              · have hiGe : E.qStart ≤ i := Nat.le_of_not_lt hi
                have hNone : (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) q₀.1 = none :=
                  mem_support_map_eq_fst_of_pure (restrictHonest E.honestH)
                    (fun v => ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) v.1, v.2))
                    (simulateQ E.eW.impl oa_w) none st.1 (hSmGe_opt i P' rfl hiGe) hBSupp
                dsimp only [updCorr]; rw [hNone]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hNoWr ((hFallP.2.1 i P' rfl).2 hiGe), hCorrGe⟩
      exact ⟨hRdec, Nat.le_of_succ_le hqLe, F.hRemUpd rem gq hrem, hTchNew,
        by change E.H.w0.InvN m (E.rem' rem gq) (proj8Lt E.cBase (snapFnH a.1 a.2)) q₀.2; rw [hProjEq]; exact hInvM,
        hR0, hCorrSyncAndGe.1, hCorrSyncAndGe.2⟩)
  rw [optionT_map_lift, optionT_map_lift, ← hShiftH, ← simulateQ_map, ← hRHS_w] at hMapped
  exact hMapped

/-- Phase 2 (`handle`) coupling across all queries. -/
theorem stepCoup (E : WrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain)
    (snap : RAMSnapshot (numRegs + 8)) (st : E.pSat.σ.denote × (ℕ → Bool))
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (hInv : E.invC (m + 1) rem snap st) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
          (q : (BhCliGA E.S E.ℓ).Range gq × (E.pSat.σ.denote × (ℕ → Bool))) =>
        E.ws.game.decR gq p.1 = q.1 ∧ E.invC m (E.rem' rem gq) p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH (E.tH gq) snap (E.ws.game.encQ gq))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr gq)).run st))) := by
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · exact E.stepCoup_special m rem gq snap st hm hpos hlen hInv (Or.inl hRev)
  · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true
    · exact E.stepCoup_special m rem gq snap st hm hpos hlen hInv (Or.inr hRef)
    · refine E.stepCoup_else m rem gq snap st hm hpos hlen hInv hRev fun i sqL hEq => ?_
      cases hB : st.2 i
      · rfl
      · exact absurd ⟨i, sqL, hEq, hB⟩ hRef

/-- Honest `BhG` coupling (`eqOnAnsPred (hndlBhGoodAns ...)`) between
`cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)` and `hndlHop1Transducer.evalKernel A`. -/
theorem coupling_closed (E : WrapEnv) (A : CliGameAdversary E.S E.ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A E.b E.qStart E.qs)
    (hFitA : AllQueriesFit E.nH (cliGameAdversaryReassoc A)) :
    IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr _ => true) = true) E.qTot ∧
    (∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
      (E.counts k)) ∧
    ∀ (X : UnreachedPqxdhPrimitives),
      CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
      let MP := cliModelPrimsA E.ℓ (modelPrims X realPEParams)
      eqOnAnsPred (spec := BhG E.S E.ℓ) (hndlBhGoodAns E.w E.S E.ℓ E.b E.qStart)
        (cliDslBA_hop1 E.S E.ℓ E.b E.qStart (guardPostCorrCli A))
        (simulateQ (simMPrimAdv E.ℓ X25519Pt MP (BhGA E.S E.ℓ))
          (E.Rh.evalKernel E.w RAMMacros.none E.ws (fun _ => cliGameAdversaryReassoc A) () E.qTot)) := by
  obtain ⟨hQTotA_l, hKindA_l⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts E.S E.ℓ E.b E.qStart E.qs A hA
  have hQTotA : IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr _ => true) = true) E.qTot :=
    isQueryBoundP_mono_pred hQTotA_l (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl
  have hKindA : ∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true) (E.counts k) := fun k =>
    isQueryBoundP_mono_pred (hKindA_l k) (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl
  refine ⟨hQTotA, hKindA, fun X hP => ?_⟩
  intro MP
  have hHonestEq :
      simulateQ (restrictHonest E.honestH) (E.pSat.eval (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()) =
      simulateQ (restrictHonest E.honestH)
        (E.Rh.evalKernel E.w RAMMacros.none E.ws (fun _ => cliGameAdversaryReassoc A) () E.qTot) := by
    have hPSatAsWireRed :
        E.pSat.eval (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) () =
          wireRed ((fun p => (p.1, (p.2, fun _ => false))) <$> simulateQ E.eW.impl (wireEval E.pSat.init (.cons () .nil)))
            E.wGuard (fun st bOut => simulateQ E.eW.impl (wireEval E.pSat.finish (.cons st.1 (.cons bOut .nil))))
            (fun _ => cliGameAdversaryReassoc A) := by
      rw [← simulateQ_wireRedR E.pSat, cliGameAdversaryReassoc_guardPostCorrCli, ← adapterWireIsoR_impl_eq_wireBridge E.S E.ℓ E.w E.hw0]
      simp only [wireRedR, wireRed, simulateQ_bind, guardPostCorrBh, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
      refine bind_congr fun p => ?_
      rw [simulateQ_wireHandler_guardPostCorrBh_eq E.eW E.pSat.handle]
      simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
    have hLoopCoup : ∀ (oa : OracleComp (unifSpec + BhCliG E.S E.ℓ) Bool) (m : ℕ) (rem : Fin 2 → ℕ)
        (snap : RAMSnapshot (numRegs + 8)) (st : E.pSat.σ.denote × (ℕ → Bool)),
        IsQueryBoundP oa (fun t => (match t with | .inl _ => false | .inr _ => true) = true) m →
        (∀ k : Fin 2, IsQueryBoundP oa (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true) (rem k)) →
        AllQueriesFit E.nH oa → E.invC m rem snap st →
        Coup (fun (p : Bool × RAMSnapshot (numRegs + 8)) (q : Bool × (E.pSat.σ.denote × (ℕ → Bool))) =>
            p.1 = q.1 ∧ ∃ m' rem', E.invC m' rem' p.2 q.2)
          (OptionT.lift (simulateQ (restrictHonest E.honestH)
            (_root_.MainSecurity.runRAMHandleLoop (W_chal := E.W) E.w RAMMacros.none E.pH
              (stepFuel E.w E.Rh.tStep E.Rh.tStepK E.ws.game) E.ws.game E.ws.cAOut oa m snap)))
          (OptionT.lift (simulateQ (restrictHonest E.honestH) ((simulateQ E.wGuard oa).run st))) := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure _ =>
          intro m rem snap st _ _ _ hInv
          simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]; exact Coup.pure ⟨rfl, m, rem, hInv⟩
      | query_bind q mx ih =>
          intro m rem snap st hQ hK hF hInv
          rcases q with u | gq
          · rw [runRAMHandleLoop_inl]; rw [isQueryBoundP_query_bind_iff] at hQ
            rw [AllQueriesFit, OracleComp.construct_query_bind] at hF
            simp only [simulateQ_bind, simulateQ_spec_q, StateT.run_bind, wGuard, restrictHonest, OptionT.lift_bind]
            exact (Coup.refl _).bind fun a _ hab => by
              subst hab
              exact ih a m rem snap st (hQ.2 a) (fun k => ((isQueryBoundP_query_bind_iff ..).mp (hK k)).2 a) (hF a) hInv
          · rw [isQueryBoundP_query_bind_iff] at hQ
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hQ; omega⟩
            have hpos : 0 < rem (bhQueryKind gq) := by
              have hk := (isQueryBoundP_query_bind_iff ..).mp (hK (bhQueryKind gq)); simp at hk; omega
            rw [AllQueriesFit, OracleComp.construct_query_bind] at hF
            have hK' : ∀ a (k : Fin 2), IsQueryBoundP (mx a)
                (fun t => (match t with | .inl _ => false | .inr gq' => decide (bhQueryKind gq' = k)) = true)
                (E.rem' rem gq k) := fun a k => by
              have hk := ((isQueryBoundP_query_bind_iff ..).mp (hK k)).2 a
              by_cases heq : bhQueryKind gq = k
              · subst heq; rw [rem', Function.update_self]; simpa using hk
              · rw [rem', Function.update_of_ne (Ne.symm heq)]; simpa [heq] using hk
            rw [runRAMHandleLoop_inr]
            simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, OptionT.lift_bind]
            refine (E.stepCoup m' rem gq snap st (by have := hInv.1; omega) hpos hF.1 hInv).bind fun p q hpq => ?_
            rw [hpq.1]; exact ih q.1 m' _ p.2 q.2 (by simpa using hQ.2 q.1) (hK' q.1) (hF.2 q.1) hpq.2
    have hWholeCoup :
        Coup (· = ·)
          (OptionT.lift (simulateQ (restrictHonest E.honestH)
            (E.Rh.evalKernel E.w RAMMacros.none E.ws (fun _ => cliGameAdversaryReassoc A) () E.qTot)))
          (OptionT.lift (simulateQ (restrictHonest E.honestH)
            (E.pSat.eval (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()))) := by
      rw [hPSatAsWireRed]
      change Coup (· = ·) (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.Rh.tInit
            (RAMSnapshot.empty (numRegs + 8)) (E.ws.cIn.encode ()) >>= fun p₀ =>
          _root_.MainSecurity.runRAMHandleLoop (W_chal := E.W) E.w RAMMacros.none E.pH
            (stepFuel E.w E.Rh.tStep E.Rh.tStepK E.ws.game) E.ws.game E.ws.cAOut (cliGameAdversaryReassoc A) E.qTot p₀.2 >>= fun p₁ =>
          evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.Rh.tFin p₁.2
            (E.ws.cAOut.encode p₁.1) >>= fun p₂ => pure (E.ws.cOut.decodeOut p₂.1)))) _
      simp only [wireRed, simulateQ_bind, OptionT.lift_bind]
      refine E.initCoup.bind fun p₀ q₀ hp₀ => ?_
      refine (hLoopCoup (cliGameAdversaryReassoc A) E.qTot E.counts p₀.2 q₀.2 hQTotA hKindA hFitA hp₀.2).bind fun p₁ q₁ hp₁ => ?_
      rw [hp₁.1]; obtain ⟨m₁, rem₁, hInv₁⟩ := hp₁.2
      simp only [simulateQ_pure, OptionT.lift_pure]
      rw [← bind_pure (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (simulateQ E.eW.impl (wireEval E.pSat.finish (.cons q₁.2.1 (.cons q₁.1 .nil))))))]
      exact (E.finCoup m₁ rem₁ p₁.2 q₁.2 q₁.1 hInv₁).bind fun _ _ ho => Coup.pure ho
    exact (optionT_lift_inj false hWholeCoup.eq).symm
  have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest_hndl E.S E.ℓ E.b E.qStart
    (modelPrims X realPEParams) hP (modelPrims_spqrOutBounded X realPEParams) hHonestEq
  have hEval := simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq E.S E.ℓ E.b E.hw0 E.facts.hqSub2 MP (guardPostCorrCli A)
  exact (congrArg (simulateQ (restrictAnsPred (hndlBhGoodAns E.w E.S E.ℓ E.b E.qStart))) hEval).symm.trans hTreeEq

end WrapEnv

end WrapEngine

public section

/-- **Public Stage-1 HNDL Hop-1 Phase & Coupling Bundle (`hndlHop1_flatStage1_bundle`):**
direct HNDL companion to `FlatCliModelInstBank3.cliHop1_flatStage1_bundle` for `hndlHop1Transducer`,
exposing:
* `R_h.r ≤ 256`, `relocTransducer1BitsTight R_h ≤ 129_000_000`, phase length caps `340 / 91390 / 114`;
* `R_h.tInit + ∑ k, counts k * hndlHop1StepMax ... k + R_h.tFin ≤ ramTime c1_exec qTot nIO` and
  `stepFuel ≤ hndlHop1StepMax ... (bhQueryKind gq)`;
* Per-phase `RAMPhaseHaltsStepAt` (`qInit = 0, qStep = 1, qFin = 0`, `out.length ≤ nAns` on
  `handleP`!) + `RAMPhaseCanonQueriesWhere` (`hop1OnlyBhQBufOK` on `initP`/`finishP` and
  kind-preserving `hop1KindMatchQBufOK` on `handleP`) at `hndlBhAnsBudget`;
* Adversary per-kind query counts and honest `BhG` coupling `deqOnAnsPred (hndlBhGoodAns ...)`
  against `cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)`. -/
theorem hndlHop1_flatStage1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n_h
    let nIO := sessionIOBound ℓ qep n_h
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let stepMax := hndlHop1StepMax w S ℓ b qStart nIO
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let R_h := hndlHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
    R_h.r ≤ 256 ∧
    relocTransducer1BitsTight R_h ≤ 129000000 ∧
    R_h.initP.length ≤ 340 ∧
    R_h.handleP.length ≤ 91390 ∧
    R_h.finishP.length ≤ 114 ∧
    R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain,
      (BitCodec.encode gq).length ≤ n_h →
      stepFuel w R_h.tStep R_h.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) ∧
    (∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R_h.r → Prop),
      (RAMPhaseHaltsStepAt W w R_h.initP R_h.tInit 0 H.w0.S_mem ansW memOK
        (fun _ snap₀ => InvL qTot counts snap₀)
        (RAMSnapshot.empty R_h.r) (BitCodec.encode ()) ∧
       RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.initP R_h.tInit ansW
        (RAMSnapshot.empty R_h.r) (BitCodec.encode ())) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (gq : (BhCliGA S ℓ).Domain),
        InvL (m + 1) rem snap →
        0 < rem (bhQueryKind gq) →
        (BitCodec.encode gq).length ≤ n_h →
        let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
        let tH := stepFuel w R_h.tStep R_h.tStepK ws.game gq
        RAMPhaseHaltsStepAt W w R_h.handleP tH 1 H.w0.S_mem ansW memOK
          (fun out snap' =>
            out.length ≤ nAns ∧
            BitCodec.encode gq ++ out =
              BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
            InvL m rem' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
          R_h.handleP tH ansW snap (BitCodec.encode gq)) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (bOut : Bool),
        InvL m rem snap →
        RAMPhaseHaltsStepAt W w R_h.finishP R_h.tFin 0 H.w0.S_mem ansW memOK
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.finishP R_h.tFin ansW
          snap (BitCodec.encode bOut))) ∧
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      AllQueriesFit n_h (cliGameAdversaryReassoc A) →
      IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot ∧
      (∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
        (counts k)) ∧
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
          (cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A))
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (R_h.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  let E : WrapEnv := ⟨S, ℓ, qep, b, qStart, qs, w, n, hwWin, hS, hℓ, hW⟩
  obtain ⟨hrH, hRelocH, hLI, hLH, hLF, hTimeH, hStepLe⟩ :=
    hndlHop1Transducer_static_bounds S ℓ qep b qStart qs w E.nH hwWin hS hℓ hW
  exact ⟨hrH, hRelocH, hLI, hLH, hLF, hTimeH, hStepLe, ⟨E.invL, E.phases_closed⟩,
    fun A hA hFitA => by
      have hC := E.coupling_closed A hA hFitA
      dsimp only [WrapEnv.qTot, WrapEnv.qDR, WrapEnv.counts, E] at hC
      exact ⟨isQueryBoundP_mono_pred hC.1 (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl,
        fun k => isQueryBoundP_mono_pred (hC.2.1 k) (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl,
        fun X hP => hC.2.2 X hP⟩⟩

end

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap
