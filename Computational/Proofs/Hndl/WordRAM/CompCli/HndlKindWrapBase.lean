/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import HndlKindChainWithin, HndlKindObsChain, hndlWrapKindRed appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlKeyIndAnsBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import HaltedKindRedCodeResidualWide, compTwoOpsInst, haltedKindWideBaseTransducer appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import compKindQueryCodecSpec17 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public signatures
public import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness -- proof-setup: allow-public-import HaltedTargetAdvPerInstanceBounded appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import PhaseOKG, DesSerOKG appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Guard -- proof-setup: allow-public-import AnswersIn appears in public signatures
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import sEnc appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Transducer -- proof-setup: allow-public-import PhaseOK appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import KindStepRelCanon, RAMPhaseMPrimCountAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon -- proof-setup: allow-public-import compKindExactBuf appears in public signatures
public import Computational.Proofs.WordRAM.Form1.RestrictSupport -- proof-setup: allow-public-import supportWhere appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec -- proof-setup: allow-public-import PureExec appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst -- proof-setup: allow-public-import kindNatRC appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst -- proof-setup: allow-public-import kindInvN, kindReach appear in public signatures

import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# HNDL Stage-2 Kind Transducer Wrapper Base (`HndlKindWrapBase`)

Wraps the read-only classical Stage-2 handshake reduction transducer
`R_base := haltedKindWideBaseTransducer ... res` (`HaltedCompPureKit`) with the 44-instruction
`hndlKindPrologue w` (`RamGadgets`) to handle `.inl (.inl .revealDhSecrets)` natively under HNDL,
providing:
1. `hndlKindWrapTransducer`, `hndlKindStepSlack_bounds`, and `hndlKindWrapTransducer_relocBitsTight_le`.
2. `Q_noRevDh` and `rBase_noRevDh_canon` (no-`.revealDhSecrets` canonical query certificates).
3. `hndlKindPrologue_dispatch` (via `RamGadgetsExec.runPureSeq`), `kindInvN_preserved_of_lowMem`,
   `hndlKind_phaseOK_from_sim`, and shared `OracleComp` / `Coup` / `supportWhere` transport lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep OracleRAMTransducer Fits RAMWidthOK RAMWordWindow ShortAnsAt
  RAMPhaseHaltsStepAt RAMPhaseCanonQueriesWhere ramRunHaltsAt ramCanonQueriesWhere ramLoad
  ramStepWithin ramRunWithin ramRunPhase evalRAMPhase packBits writeWords wordsFor ramInstrBits
  stepFuel ramTime ansBudgetSum restrictAnsAt eqOnAnsAt supportAnsAt)
open _root_.MainSecurity.RAMBound (ramTimeK ramQueryIOK ramTime0 ramKindIO)
open _root_.ReductionDsl (Ty Sig Ops Expr Comp Env Var Iface CostedReduction atomicE2EOps
  atomicPureOps atomicSig e2eKeyIndTargetIface keyIndQdec liftRen GameCodec)
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery KeyIndResponse CryptoWellFormedPrimitivesδ
  keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget SpqrOutBounded)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhQueryKind keyIndReductionBudget)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv
  sessionIOBound sessionGameAnsBound sessionAnsSlack)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs bhGame modelRAMTime modelRAMTimeByKind kindWire)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlCliWireBound hndlKeyIndAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (hndlKeyIndAnsChal)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (emb8 s0 s1 s2 s3 liftRegs8 shiftLift8
  shiftLiftInstr8 proj8 CfgLiftRel shiftLift8_length liftRegs8_relocPhaseBitsTight_le
  prepend_shiftLift8_relocPhaseBitsTight_le hndlKindPrologue hndlKindPrologue_length
  hndlKindPrologue_querySites hndlKindPrologue_haltSites revDhHandlerCode revDh_iff_len_word
  packBits_getD)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec pureExec_branch_eq
  pureExec_jump runPureSeq pureSeqStep pureSeqOK pureSeqStepOK pureExec_runPureSeq_eq
  runPureSeq_pc runPureSeq_time runPureSeq_queries runPureSeq_touched_eq runPureSeq_mem_eq
  runPureSeq_regs_eq fetch_of_slice)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl liftE liftC guardQ qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl e2eRawTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff
  wireQDom_of_queriesIn QueryCodeCanonOn ramPhaseCanonQueriesWhere_of_desSerOK_wireIso
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq compLen CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase PhaseCode RedCode DesSerOK
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin WireQueriesWithin
  compQFit wireEval_queriesWithin compileRedB PhaseOKG DesSerOKG phaseOKG_of_genOKC
  run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode SampCodeOK
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireBridge wireEval
  wireSpec numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC SampFn queries_reSampC)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (compKindExactBuf
  concreteCompileComp_canonAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (gen_of_concreteOn_ops
  concreteCompileComp_okAtL_on compCostAtL compCostAtL_le_cost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle
  ramMPrimCountAt KindSimSpec KindStepRelCanon)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
  (HaltedKindRedCodeResidualWide compTwoOpsInst haltedKindWideBaseTransducer
  haltedKindWideTransducer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat
  haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active
  e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindInvN kindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC lowerKindE
  haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC_ret lowerKindC_bind lowerKindC_caseSum_pure
  lowerKindC_ite_pure lowerKindC_ite_nq lowerKindC_caseOpt_pure lowerKindC_caseOpt_nq
  lowerKindC_sample_pure lowerKindC_query_pure lowerKindE_pure pureifyComp pureifyExpr
  pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach
  KindReach.step_noop compKindQueryCodecSpec17 compKindQueryCode17_canonOn_exact)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps
  extraTblOfTwoOps_ok TwoUncoveredInlineOps CompKindQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindBij compKindIso
  compKindSampCode e2eActiveTag hwPos zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF
  compFullEMF_extOKOn_cap compUnInl_queries compUnInl_eval compOpSizeCap IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
  (haltedKindWideTransducer_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels phaseOKG_mono)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_pure
  mem_supportWhere_bind)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq
  liftVal liftVal_heq)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (HaltedTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT prepLocalSmE2EE
  prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (finishKindClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (HaltedKindSubprograms kindHandleHalted
  kindStartStepHaltedC drvKindHaltedTy mkAtomicTestSessionE mkAtomicRevealSpkSkE
  eval_mkAtomicTestSessionE eval_mkAtomicRevealSpkSkE keyIndQdec_keyIndQenc)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (env_get_zero env_get_succ)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)

private theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) : ∀ {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ), compQFit A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun v _ => compQFit_true A k (.cons v ρ)⟩
  | _, _, .ite _ _ _, ρ => by dsimp only [compQFit]; split_ifs <;> exact compQFit_true A _ ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_true A n ρ
      · exact compQFit_true A s (.cons _ ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_true A l (.cons _ ρ)
      · exact compQFit_true A r (.cons _ ρ)
  | _, _, .iter _ _ b, ρ => fun _ _ a _ => compQFit_true A b (.cons a ρ)
  | _, _, .anyM _ _ p, ρ | _, _, .findM _ _ p, ρ | _, _, .mapM _ _ p, ρ
  | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ => fun _ _ x _ acc _ => compQFit_true A f (.cons x (.cons acc ρ))

private def unliftValLoc {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftValLoc {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : liftVal (Pt := Pt) (unliftValLoc y) = y :=
  eq_of_heq ((liftVal_heq (unliftValLoc y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem unliftValLoc_liftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)} (x : t.denote) :
    unliftValLoc (Pt := Pt) (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq (liftTy_denote_eq t) (liftVal x)).trans (liftVal_heq x))

private theorem unliftValLoc_prod_fst {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftValLoc (Pt := Pt) (t := .prod a b) p).1 = unliftValLoc (Pt := Pt) (t := a) p.1 := by
  have h := congrArg Prod.fst (liftVal_unliftValLoc (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h
  have h2 := congrArg (unliftValLoc (Pt := Pt) (t := a)) h
  rwa [unliftValLoc_liftVal] at h2

private theorem unliftValLoc_prod_snd {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftValLoc (Pt := Pt) (t := .prod a b) p).2 = unliftValLoc (Pt := Pt) (t := b) p.2 := by
  have h := congrArg Prod.snd (liftVal_unliftValLoc (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h
  have h2 := congrArg (unliftValLoc (Pt := Pt) (t := b)) h
  rwa [unliftValLoc_liftVal] at h2

private theorem foldr_get_none_of_le_loc {α : Type} (L i : ℕ) (h : L ≤ i) :
    ∀ (ys : List α),
      (ys.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2)) (0, none)).2 =
        none
  | [] => rfl
  | _ :: ys => by
      dsimp only [List.foldr]; rw [decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]; exact foldr_get_none_of_le_loc L i h ys

theorem reSampC_haltedStepLocalSmGenC_eval_of_ge_loc {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (f : SampFn I₀) (b : SignalPqxdh.QueryBudget) (qSt qI qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ) (hle : (σHE.eval ρ).1.2.2.2.1.length ≤ idxE.eval ρ) :
    (reSampC f (haltedStepLocalSmGenC ops I₀ hsmp b qSt qI qep σHE idxE sqE)).eval ρ =
      pure ((none, (none, none)), σHE.eval ρ) := by
  unfold haltedStepLocalSmGenC; dsimp only
  have hBindRet : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ' a)
      (k : Comp (atomicE2EOps ℓ P C K decT encT) I₀ (a :: Γ') b) (ρ' : Env Γ'),
      (reSampC f (.bind (.ret e) k)).eval ρ' = (reSampC f k).eval (.cons (e.eval ρ') ρ') := fun _ _ _ => by
    simp [reSampC, Comp.eval]
  rw [hBindRet, hBindRet]
  let sH := σHE.eval ρ
  let i := idxE.eval ρ
  let sq := sqE.eval ρ
  let τIn : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt)))
      (.prod .nat (atomicSmQT ℓ Pt))
  let ρIn : Env (τIn :: Γ) := .cons (t := τIn) (sH, (i, sq)) ρ
  let xIn := unliftValLoc (Pt := Pt) (t := prepLocalSmInTy S ℓ) (sH.1, (i, sq))
  have hxLen : xIn.1.2.2.2.1.length = sH.1.2.2.2.1.length := by
    have h1 := unliftValLoc_prod_fst (Pt := Pt) (a := e2eDrvStateTy S ℓ)
      (b := .prod .nat CryptoVerification.E2E.Costed.smQT) (sH.1, (i, sq))
    have h2 := congrArg (fun z : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote => z.2.2.2.1.length)
      (liftVal_unliftValLoc (Pt := Pt) (t := e2eDrvStateTy S ℓ) sH.1)
    dsimp only [xIn, prepLocalSmInTy] at h1 ⊢
    rw [h1]; simpa only [liftVal, List.length_map] using h2
  have hxi : xIn.2.1 = i := by
    dsimp only [xIn, prepLocalSmInTy]
    rw [unliftValLoc_prod_snd, unliftValLoc_prod_fst]
    exact unliftValLoc_liftVal (ℓ := ℓ) (Pt := Pt) (t := (.nat : Ty (e2eSig ℓ))) i
  let prepAppE := ops.appLiftE
    (prepLocalSmE2EE (S := S) (min qSt (min b.q_total S.N_send_tot)) b.q_total b.q_total)
    (.pair (.fst (.fst .v0)) (.snd .v0) : Expr _ (τIn :: Γ) _)
  have happ := ops.appLiftE_eval
    (prepLocalSmE2EE (S := S) (min qSt (min b.q_total S.N_send_tot)) b.q_total b.q_total)
    (.pair (.fst (.fst .v0)) (.snd .v0)) ρIn xIn
    (liftVal_unliftValLoc (t := prepLocalSmInTy S ℓ) _).symm
  have hprep : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) (min qSt (min b.q_total S.N_send_tot)) b.q_total b.q_total).eval
      (.cons xIn .nil) = .inl ((none, (none, none)), xIn.1) := by
    have hIte : ∀ {α : Type} {c : Bool} {a b x : α}, a = x → b = x → (if c = true then a else b) = x :=
      fun {_ c _ _ _} h1 h2 => by cases c <;> assumption
    unfold prepLocalSmE2EE Computational.Proofs.E2E.Dsl.LocalSessionStepAux.emptySmRespE
    dsimp only [Expr.eval]
    refine hIte rfl ?_
    have hNone : (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
        (O := e2eOps ℓ P C K decT encT) (min qSt (min b.q_total S.N_send_tot))
        (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0))).eval (.cons xIn .nil) = none := by
      unfold Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
      exact foldr_get_none_of_le_loc _ _ (by rw [hxLen, hxi]; exact hle) _
    rw [hNone]; rfl
  rw [hprep] at happ
  change (reSampC f (.caseSum .v0 _ _)).eval (.cons (prepAppE.eval ρIn) ρIn) = _
  rw [happ, show liftVal (Pt := Pt) (t :=
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmOutTy S ℓ)
      (Sum.inl ((none, (none, none)), xIn.1)) =
      Sum.inl ((none, (none, none)), liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1) from rfl]
  dsimp only [reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get]
  have hx1 : liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1 = sH.1 := by
    dsimp only [xIn, prepLocalSmInTy]
    rw [unliftValLoc_prod_fst, liftVal_unliftValLoc]
  rw [hx1]
  exact congrArg (fun p => pure ((none, (none, none)), p)) (Prod.eta sH)

/-! ## §1. `hndlKindWrapTransducer` Definition, Step-Slack & Tight Relocation Bounds -/

section TransducerDef

/-- Exact per-step time slack added to `R_base.tStep` / `R_base.tStepK` for `hndlKindPrologue w`. -/
@[expose] def hndlKindStepSlack (S : Setup) (bK : QueryBudget) (w : ℕ) : ℕ :=
  22 * max 1 (wordsFor w (11 + hndlKeyIndAnsChal S bK .revealDhSecrets)) + 30

/-- Base HNDL-wrapped Stage-2 transducer (before `zeroStepAtZero qTot`). -/
@[expose] def hndlKindWrapBaseTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    OracleRAMTransducer :=
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
  let Δ := hndlKindStepSlack S (keyIndReductionBudget S qStart b) w
  { r := R_base.r + 8
    initP := liftRegs8 R_base.initP
    handleP := hndlKindPrologue w ++ shiftLift8 44 R_base.handleP
    finishP := liftRegs8 R_base.finishP
    tInit := R_base.tInit
    tStep := R_base.tStep + Δ
    tFin := R_base.tFin
    tStepK := R_base.tStepK.map (· + Δ) }

/-- Concrete HNDL-wrapped Stage-2 transducer with `zeroStepAtZero qTot`. -/
@[expose] def hndlKindWrapTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    OracleRAMTransducer :=
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  zeroStepAtZero qTot (hndlKindWrapBaseTransducer S ℓ MP qep w n hWin b qStart qs hLaw hPtW res)

/-- Arithmetic bounds for `hndlKindStepSlack`: under `w ≥ 64` and `n_h = hndlCliWireBound`,
`hndlKeyIndAnsChal S bK .revealDhSecrets ≤ nIO`, `mMax < compNatHB nIO`, and
`hndlKindStepSlack S bK w ≤ nIO + 1`. -/
theorem hndlKindStepSlack_bounds (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart n w : ℕ)
    (hw64 : 64 ≤ w) :
    let bK := keyIndReductionBudget S qStart b
    let n_h := hndlCliWireBound S b qStart n
    let nIO := sessionIOBound ℓ qep n_h
    let mMax := max 1 (wordsFor w (11 + hndlKeyIndAnsChal S bK .revealDhSecrets))
    hndlKeyIndAnsChal S bK .revealDhSecrets ≤ nIO ∧
    mMax < compNatHB nIO ∧
    hndlKindStepSlack S bK w ≤ nIO + 1 := by
  intro bK n_h nIO mMax
  have hw0 : 0 < w := by omega
  have hIO_ge : n_h + 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hChalLe : hndlKeyIndAnsChal S bK .revealDhSecrets ≤ nIO := by
    have hnh : 290 * min (min bK.q_on bK.q_total) S.N_dh ≤ n_h := by
      dsimp only [n_h, hndlCliWireBound, bK]; exact Nat.le_add_left _ _
    have hPow : (2 : ℕ) ^ 17 ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by decide)
    dsimp only [hndlKeyIndAnsChal, hndlKeyIndAnsBudget]; omega
  have hWords64 : ∀ x, 1 ≤ x → wordsFor w x ≤ (x + 63) / 64 := fun x hx => by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    rw [show x + w - 1 = (x - 1) + w by omega, show x + 63 = (x - 1) + 64 by omega,
      Nat.add_div_right _ hw0, Nat.add_div_right _ (by decide)]
    exact Nat.add_le_add_right (Nat.div_le_div_left hw64 (by decide)) 1
  have hmMaxLe : mMax ≤ (11 + nIO + 63) / 64 + 1 :=
    Nat.max_le.mpr ⟨Nat.le_add_left 1 _, ((wordsFor_mono w (Nat.add_le_add_left hChalLe 11)).trans
      (hWords64 _ (by omega))).trans (Nat.le_succ _)⟩
  have hIO_1000 : 1000 ≤ nIO :=
    ((by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by decide) (by decide))).trans
      ((Nat.le_add_left _ _).trans hIO_ge)
  exact ⟨hChalLe, by unfold compNatHB; omega, by unfold hndlKindStepSlack; dsimp only [mMax] at hmMaxLe; omega⟩

private theorem hndlKindPrologue_instrBits_le {r w : ℕ} (hr : r ≤ 248) (hw192 : w ≤ 192) :
    ((hndlKindPrologue (r := r) w).map ramInstrBits).sum ≤ 4000 := by
  have hReg : ∀ x : Fin (r + 8), _root_.MainSecurity.natFieldBits x.val ≤ 18 := fun x => by
    have h1 := natFieldBits_le_of_lt_pow (lt_of_lt_of_le x.isLt (show r + 8 ≤ 2 ^ 8 by omega)); omega
  have hTgt : ∀ t ≤ 64, _root_.MainSecurity.natFieldBits t ≤ 16 := fun t ht => by
    have := natFieldBits_le_of_lt_pow (k := 7) (by omega : t < 2 ^ 7); omega
  have hVal : ∀ v ≤ 2 ^ 11, _root_.MainSecurity.natFieldBits v ≤ 26 := fun v hv => by
    have := natFieldBits_le_of_lt_pow (k := 12) (by omega : v < 2 ^ 12); omega
  have hStep : ∀ ins : RAMInstr (r + 8),
      (match ins with
       | .const _ v => v ≤ 2 ^ 11 | .jump t | .branch _ t => t ≤ 64
       | .«macro» _ _ _ _ _ => False | _ => True) →
      ramInstrBits ins ≤ 80 := by
    intro ins h; cases ins with
    | const d v => dsimp [ramInstrBits]; have := hReg d; have := hVal v h; omega
    | copy d s => dsimp [ramInstrBits]; have := hReg d; have := hReg s; omega
    | bin _ d a b => dsimp [ramInstrBits]; have := hReg d; have := hReg a; have := hReg b; omega
    | load d a | store d a | rand d a | halt d a =>
        dsimp [ramInstrBits]; have := hReg d; have := hReg a; omega
    | jump t => dsimp [ramInstrBits]; have := hTgt t h; omega
    | branch c t =>
        cases c with
        | eq a b | lt a b => dsimp [ramInstrBits]; have := hReg a; have := hReg b; have := hTgt t h; omega
    | query a b c d =>
        dsimp [ramInstrBits]; have := hReg a; have := hReg b; have := hReg c; have := hReg d; omega
    | «macro» _ _ _ _ _ => exact h.elim
  have hAll : ∀ ins ∈ hndlKindPrologue (r := r) w, ramInstrBits ins ≤ 80 := by
    intro ins hins
    unfold hndlKindPrologue revDhHandlerCode
      Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.shiftPrefixCode at hins
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with h | ((h | h) | rfl)
    · repeat' rcases h with rfl | h
      all_goals exact hStep _ (by first | exact trivial | (clear * - hw192; omega))
    · repeat' rcases h with rfl | h
      all_goals exact hStep _ (by first | exact trivial | (clear * - hw192; omega))
    · repeat' rcases h with rfl | h
      all_goals exact hStep _ (by first | exact trivial | (clear * - hw192; omega))
    · exact hStep _ trivial
  have hSum : ∀ l : List (RAMInstr (r + 8)),
      (∀ x ∈ l, ramInstrBits x ≤ 80) → (l.map ramInstrBits).sum ≤ 80 * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
        intro hx; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hx x (by simp); have := ih (fun y hy => hx y (by simp [hy])); omega
  have h1 := hSum _ hAll; rw [hndlKindPrologue_length] at h1; omega

/-- Static register count (`24 ≤ 256`), phase-length sum (`≤ 600,300`), and tight relocation
bit-size (`≤ 341,000,000`) for `hndlKindWrapTransducer`. -/
theorem hndlKindWrapTransducer_relocBitsTight_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hrc : res.rc = kindNatRC S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let R_wrap := hndlKindWrapTransducer S ℓ MP qep w n hWin b qStart qs hLaw hPtW res
    R_wrap.r ≤ 256 ∧
    relocTransducer1BitsTight R_wrap ≤ 341000000 ∧
    R_wrap.initP.length + R_wrap.handleP.length + R_wrap.finishP.length ≤ 600300 := by
  intro R_wrap
  have hZero : ∀ q R, relocTransducer1BitsTight (zeroStepAtZero q R) = relocTransducer1BitsTight R ∧
      (zeroStepAtZero q R).initP.length = R.initP.length ∧
      (zeroStepAtZero q R).handleP.length = R.handleP.length ∧
      (zeroStepAtZero q R).finishP.length = R.finishP.length ∧
      (zeroStepAtZero q R).r = R.r := fun q R => by cases q <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs
    (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res
  let R_wrapBase := hndlKindWrapBaseTransducer S ℓ MP qep w n hWin b qStart qs hLaw hPtW res
  obtain ⟨hRelocBase, hLenBase, _, _, _, _, _, _⟩ :=
    haltedKindWideTransducer_relocBitsTight_le S ℓ MP qep w n hWin hLaw hPtW b qStart qs hW res hrc
  obtain ⟨hRelB, hLI, hLH, hLF, _⟩ := hZero qTot R_base
  obtain ⟨hRelW, hWI, hWH, hWF, hWR⟩ := hZero qTot R_wrapBase
  have hrLe248 : R_base.r ≤ 248 := by change numRegs ≤ 248; decide
  have hRelI := liftRegs8_relocPhaseBitsTight_le hrLe248 R_base.initP
  have hRelF := liftRegs8_relocPhaseBitsTight_le hrLe248 R_base.finishP
  have hRelH := prepend_shiftLift8_relocPhaseBitsTight_le hrLe248
    (hndlKindPrologue (r := R_base.r) w) (by rw [hndlKindPrologue_length]; decide) R_base.handleP
  rw [hndlKindPrologue_length, hndlKindPrologue_querySites, hndlKindPrologue_haltSites] at hRelH
  have hProlSum := hndlKindPrologue_instrBits_le (r := R_base.r) hrLe248 hWin.2
  have hLenWrap : R_wrap.initP.length + R_wrap.handleP.length + R_wrap.finishP.length =
      R_base.initP.length + (44 + R_base.handleP.length) + R_base.finishP.length := by
    change (zeroStepAtZero qTot R_wrapBase).initP.length +
      (zeroStepAtZero qTot R_wrapBase).handleP.length +
      (zeroStepAtZero qTot R_wrapBase).finishP.length = _
    rw [hWI, hWH, hWF]
    change (liftRegs8 R_base.initP).length +
      (hndlKindPrologue (r := R_base.r) w ++ shiftLift8 44 R_base.handleP).length +
      (liftRegs8 R_base.finishP).length = _
    rw [shiftLift8_length, shiftLift8_length, List.length_append, hndlKindPrologue_length,
      shiftLift8_length]
  have hLenBase' : R_base.initP.length + R_base.handleP.length + R_base.finishP.length ≤ 600203 := by
    change (zeroStepAtZero qTot R_base).initP.length +
      (zeroStepAtZero qTot R_base).handleP.length +
      (zeroStepAtZero qTot R_base).finishP.length ≤ _ at hLenBase
    rwa [hLI, hLH, hLF] at hLenBase
  refine ⟨by change (zeroStepAtZero qTot R_wrapBase).r ≤ 256; rw [hWR]; change numRegs + 8 ≤ 256; decide,
    ?_, by omega⟩
  change relocTransducer1BitsTight (zeroStepAtZero qTot R_base) ≤ _ at hRelocBase
  rw [hRelB] at hRelocBase; unfold relocTransducer1BitsTight at hRelocBase
  change relocTransducer1BitsTight (zeroStepAtZero qTot R_wrapBase) ≤ _
  rw [hRelW]; unfold relocTransducer1BitsTight
  change relocPhaseBitsTight (liftRegs8 R_base.initP) +
    relocPhaseBitsTight (hndlKindPrologue (r := R_base.r) w ++ shiftLift8 44 R_base.handleP) +
    relocPhaseBitsTight (liftRegs8 R_base.finishP) ≤ _
  omega

end TransducerDef

/-! ## §2. `WireQDom` No-`.revealDhSecrets` & `RAMPhaseCanonQueriesWhere` on `R_base` -/

section NoRevDhCanon

/-- Query predicate on `compKindIface` forbidding `.revealDhSecrets` on the `.keyInd` tag. -/
@[expose] def Q_noRevDh (S : Setup) (ℓ w : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) :
    ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop
  | .inl (.inr (.inr .keyInd)), x => keyIndQdec (S := S) (ℓ := ℓ) (Pt := Pt) x ≠ .revealDhSecrets
  | _, _ => True

private def wtKiTag (S : Setup) (ℓ w : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) : (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inr (.inr .keyInd)) => 1
  | _ => 0

private theorem wireQDom_of_guardedQueriesWithin_zero {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {wt : I.Tag → ℕ}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, wt g = 0 → Q g x) {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    (h : GuardedQueriesWithin I A (fun _ _ => True) wt 0 oa) : WireQDom I A Q oa := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind t mx ih =>
      unfold GuardedQueriesWithin at h
      rcases t with u | ⟨g, x⟩
      · simp only [WireQDom, construct_query_bind]; intro v
        rw [run_simulateQ_ansGuard_inl] at h; exact ih v (h v)
      · simp only [WireQDom, construct_query_bind]
        rw [run_simulateQ_ansGuard_inr] at h
        simp only [WireQueriesWithin, construct_query_bind] at h
        have hwt0 : wt g = 0 := Nat.eq_zero_of_le_zero h.1
        refine ⟨hQ g x hwt0, fun a ha => ih a ?_⟩
        have h2 := h.2.2 a; simp only [ha, ↓reduceIte, hwt0, Nat.sub_zero] at h2; exact h2

private theorem queries_renameM_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Γ' : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (cm : Comp O I Γ t),
      (cm.renameM ξ).queries wt ws = cm.queries wt ws
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .bind c k | _, _, _, ξ, .ite _ c k | _, _, _, ξ, .caseOpt _ c k
  | _, _, _, ξ, .caseSum _ c k => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws _ c, queries_renameM_loc wt ws _ k]
  | _, _, _, ξ, .iter _ _ b | _, _, _, ξ, .findM _ _ b | _, _, _, ξ, .anyM _ _ b
  | _, _, _, ξ, .mapM _ _ b | _, _, _, ξ, .consumeFirstM _ _ b _ | _, _, _, ξ, .foldM _ _ _ b => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws _ b]

private theorem queries_guardQ_zero {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S₀ T₀}
    (tbl : OpQTbl O T') (wt : I'.Tag → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (c : Comp O I' Γ t) (hc : c.queries wt (fun _ => 0) = 0) :
    (guardQ tbl e c).queries wt (fun _ => 0) = 0 := by
  unfold guardQ; split_ifs <;> [rfl; exact hc]

private theorem queries_liftE_zero_of_inl_zero {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T)
    (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I E tbl stbl).Tag → ℕ) (hInl : ∀ o, wt (.inl o) = 0) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      (liftE I E tbl stbl e).queries wt (fun _ => 0) = 0
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      queries_guardQ_zero tbl wt _ _ (by simp only [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a])
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, Comp.wk1, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl b, Nat.mul_zero])
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b =>
      queries_guardQ_zero tbl wt _ _ (by
        simp [Comp.queries, Comp.wk1, Comp.wk2,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl c,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl b])
  | _, _, .op o a => by
      dsimp only [liftE]; split_ifs with h
      · simp only [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a, hInl ⟨o, h⟩]
      · exact queries_guardQ_zero tbl wt _ _ (by
          simp only [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a])

private theorem queries_liftC_zero_of_zero {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T)
    (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I E tbl stbl).Tag → ℕ)
    (hInl : ∀ o, wt (.inl o) = 0) (hStbl : ∀ s, wt (.inr (.inl s)) = 0) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t),
      cm.queries (fun _ => 1) (fun _ => 0) = 0 →
      (liftC I E tbl stbl cm).queries wt (fun _ => 0) = 0
  | _, _, .ret e, _ => queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e
  | _, _, .bind c k, hq => by
      simp only [Comp.queries] at hq
      simp only [liftC, Comp.queries,
        queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl c (by omega),
        queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl k (by omega)]
  | _, _, .ite b c d, hq | _, _, .caseOpt b c d, hq | _, _, .caseSum b c d, hq => by
      simp only [Comp.queries] at hq
      dsimp only [liftC]; split_ifs <;>
        simp [Comp.queries, Comp.wk1,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl b,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl c (by omega),
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl d (by omega)]
  | _, _, .sample s e, _ => by
      dsimp only [liftC]
      by_cases h1 : (stbl s).isSome = true
      · simp only [h1, ↓reduceDIte]
        cases qFree tbl e <;>
          simp [Comp.queries, hStbl, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e]
      · simp only [h1]
        cases qFree tbl e <;>
          simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e]
  | _, _, .query _ _, hq => by simp [Comp.queries] at hq
  | _, _, .iter n e b, hq | _, _, .findM n e b, hq | _, _, .anyM n e b, hq | _, _, .mapM n e b, hq => by
      simp only [Comp.queries] at hq
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · dsimp only [liftC]; split_ifs <;>
          simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e]
      · have hb : b.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (Nat.mul_eq_zero.mp hq).resolve_left (Nat.ne_of_gt hn)
        dsimp only [liftC]; split_ifs <;>
          simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e,
            queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl b hb]
  | _, _, .consumeFirstM K l p mk, hq => by
      simp only [Comp.queries] at hq
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · dsimp only [liftC]; split_ifs <;>
          simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l]
      · have hp : p.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (Nat.mul_eq_zero.mp hq).resolve_left (Nat.ne_of_gt hK)
        dsimp only [liftC]; split_ifs <;>
          simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl mk,
            queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl p hp]
  | _, _, .foldM K l z f, hq => by
      simp only [Comp.queries] at hq
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · dsimp only [liftC]; split_ifs <;>
          simp [Comp.queries, Comp.wk1, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl z]
      · have hf : f.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (Nat.mul_eq_zero.mp hq).resolve_left (Nat.ne_of_gt hK)
        dsimp only [liftC]; split_ifs <;>
          simp [Comp.queries, Comp.wk1, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl z,
            queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl f hf]

private theorem wireQDom_of_wtKi_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (_root_.ReductionDsl.atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) Γ t)
    (hq0 : cm.queries (wtKiTag S ℓ w MP hw) (fun _ => 0) = 0) (ρ : Env Γ) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw) (wireEval cm ρ) := by
  have hg := wireEval_queriesWithin A (fun _ _ => True) (wtKiTag S ℓ w MP hw) (fun _ => 0)
    cm ρ (compQFit_true A _ ρ)
  rw [hq0] at hg
  exact wireQDom_of_guardedQueriesWithin_zero (fun g x hwt => by
    rcases g with (o | (s | ⟨⟩)) | r
    · trivial
    · trivial
    · cases hwt
    · trivial) hg

private theorem wireQDom_lowerKindE_noRevDh {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (ρ : Env Γ) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindE S ℓ MP w hw e) ρ) :=
  wireQDom_of_wtKi_zero S ℓ MP w hw A _ (by
    unfold lowerKindE pureifyComp; rw [compUnInl_queries, compUnInl_queries]
    exact (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_queries _ _ _).trans
      (queries_liftE_zero_of_inl_zero _ _ _ _ _ (fun _ => rfl) e)) ρ

private theorem wireQDom_lowerKindC_of_zero_queries {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) (ρ : Env Γ) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw c) ρ) :=
  wireQDom_of_wtKi_zero S ℓ MP w hw A _ (by
    unfold lowerKindC pureifyComp; rw [compUnInl_queries, compUnInl_queries]
    refine (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_queries _ _ _).trans ?_
    exact queries_liftC_zero_of_zero _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) _
      (show (reSampC (atomicSampFn ℓ Pt w hw) c).queries (fun _ => 1) (fun _ => 0) = 0 from
        (queries_reSampC (I := e2eKeyIndTargetIface S ℓ Pt) (f := atomicSampFn ℓ Pt w hw)
          (fun _ => 1) (fun _ => 0) c).trans hq)) ρ

private structure NoQueriesW {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) : Prop where
  run : QueriesIn (fun _ => False) cm

private structure WireQDomW {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) : Prop where
  run : WireQDom I A Q (wireEval cm ρ)

private theorem rk_init_noQueriesW_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    NoQueriesW (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).init := by
  refine ⟨?_⟩
  have hc := (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).1
  have horig : (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).kindRed.init =
      .bind (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT))
        (.ret (.pair .unit (.pair (.var .zero) .nil))) := rfl
  rw [hc, horig, lowerKindC_bind, lowerKindC_ret,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ MP w (hwPos hWin) _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure S ℓ MP w (hwPos hWin) _ (by simp [ExprOps,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.emptyDrvStateAtomicE]),
    lowerKindE_pure S ℓ MP w (hwPos hWin) _ (by simp [ExprOps])]
  exact ⟨⟨trivial, trivial⟩, trivial⟩

private structure RedNoQFin {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  run : QueriesIn (fun _ => False) R.finish

private theorem rk_finish_noQueriesW_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    RedNoQFin (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst) := by
  have hc := (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).2.2
  have h0 := Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.finishKindClampedE_noOps
    (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S (onlineClampedBudget b) qStart
  have hpure : ExprOps IsPureE2EOp _ :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) _ h0
  refine ⟨?_⟩; rw [hc]
  change QueriesIn (fun _ => False) (lowerKindC S ℓ MP w (hwPos hWin)
    (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
      (Γ := [.prod (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)
        (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1)))
  rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w (hwPos hWin) _ hpure]; trivial

private theorem exprOps_isPureE2EOp_of_qFree {ℓ : ℕ} {Pt : Type} {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      qFree (modelRawTbl ℓ Pt W MP) e = true → ExprOps IsPureE2EOp e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | op o a iha =>
      intro h; rcases o with (opPure | (_ | _)) | ((⟨⟩ | ⟨⟩) | o | (o | o))
      · dsimp only [qFree, modelRawTbl, e2eRawTbl, Option.isSome, Bool.not_false, Bool.true_and] at h
        exact ⟨trivial, iha h⟩
      all_goals
        dsimp only [qFree, modelRawTbl, e2eRawTbl, Option.isSome, Bool.not_true, Bool.false_and] at h
        exact nomatch h
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => exact fun h => iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; dsimp only [qFree] at h; rw [Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; dsimp only [qFree] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact ⟨iha h.1.1, ihb h.1.2, ihc h.2⟩

private theorem env_get_zero_loc {S₀ : Sig} {t : Ty S₀} {Γ : List (Ty S₀)} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ_loc {S₀ : Sig} {a t : Ty S₀} {Γ : List (Ty S₀)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get v.succ = ρ.get v := rfl

private theorem wireEval_bind_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind c k) ρ = wireEval c ρ >>= fun v => wireEval k (.cons v ρ) := rfl

private theorem wireQDom_lowerKindC_ite {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (t f : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ b) (ρ : Env Γ)
    (ht : WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw t) ρ))
    (hf : WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw f) ρ)) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw (.ite e t f)) ρ) := by
  cases hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e
  · rw [lowerKindC_ite_nq S ℓ MP w hw _ _ _ hqf, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨wireQDom_lowerKindE_noRevDh S ℓ MP w hw A _ _, fun bVal _ => ?_⟩
    cases bVal with
    | false =>
        have hwk := wireEval_renameM_eq (fun ⦃_⦄ v => .succ v) (lowerKindC S ℓ MP w hw f)
          (ρ₁ := ρ) (ρ₂ := .cons (t := .bool) false ρ) (fun _ _ => rfl)
        simpa [wireEval, Comp.wk1, Expr.eval, Env.get, hwk] using hf
    | true =>
        have hwk := wireEval_renameM_eq (fun ⦃_⦄ v => .succ v) (lowerKindC S ℓ MP w hw t)
          (ρ₁ := ρ) (ρ₂ := .cons (t := .bool) true ρ) (fun _ _ => rfl)
        simpa [wireEval, Comp.wk1, Expr.eval, Env.get, hwk] using ht
  · have hPure := exprOps_isPureE2EOp_of_qFree (keyIndSpec S) MP e hqf
    rw [lowerKindC_ite_pure S ℓ MP w hw _ _ _ hPure]; change WireQDom _ _ _ (if _ then _ else _)
    split_ifs <;> assumption

private theorem wireQDom_lowerKindC_caseOpt {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ b)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b) (ρ : Env Γ)
    (hn : WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw n) ρ))
    (hs : ∀ x, WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw s) (.cons x ρ))) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw (.caseOpt e n s)) ρ) := by
  cases hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e
  · rw [lowerKindC_caseOpt_nq S ℓ MP w hw _ _ _ hqf, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨wireQDom_lowerKindE_noRevDh S ℓ MP w hw A _ _, fun optVal _ => ?_⟩
    cases optVal with
    | none =>
        have hwk := wireEval_renameM_eq (fun ⦃_⦄ v => .succ v) (lowerKindC S ℓ MP w hw n)
          (ρ₁ := ρ) (ρ₂ := .cons (t := .opt a) none ρ) (fun _ _ => rfl)
        simpa [wireEval, Comp.wk1, Expr.eval, Env.get, hwk] using hn
    | some x =>
        have hwk := wireEval_renameM_eq (liftRen (fun ⦃_⦄ v => .succ v)) (lowerKindC S ℓ MP w hw s)
          (ρ₁ := .cons (t := a) x ρ) (ρ₂ := .cons (t := a) x (.cons (t := .opt a) (some x) ρ))
          (fun _ v => by cases v <;> rfl)
        simpa [wireEval, Expr.eval, Env.get, hwk] using hs x
  · have hPure := exprOps_isPureE2EOp_of_qFree (keyIndSpec S) MP e hqf
    rw [lowerKindC_caseOpt_pure S ℓ MP w hw _ _ _ hPure]; dsimp only [wireEval]
    cases (pureifyExpr e hPure).eval ρ with | none => exact hn | some x => exact hs x

private theorem mkAtomicTestSessionE_pure {ℓ : ℕ} {Pt : Type} {S : Setup}
    {O : Ops (atomicSig ℓ Pt)} {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    {sidE : Expr O Γ (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)}
    (h : ExprOps P sidE) : ExprOps P (mkAtomicTestSessionE sidE) := h

private theorem mkAtomicRevealSpkSkE_pure {ℓ : ℕ} {Pt : Type} {S : Setup}
    {O : Ops (atomicSig ℓ Pt)} {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    {ujE : Expr O Γ (.prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
      (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv))}
    (h : ExprOps P ujE) : ExprOps P (mkAtomicRevealSpkSkE ujE) := h

private theorem wireQDom_kindStartStep_noRevDh {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw0))
    {SessH : Type}
    (subs : HaltedKindSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (b0 : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvKindHaltedTy subs))
    (sidE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) :
    WireQDom (compKindIface S ℓ Pt MP w hw0) A (Q_noRevDh S ℓ w MP hw0)
      (wireEval (lowerKindC S ℓ MP w hw0 (kindStartStepHaltedC subs b0 qStart stE sidE)) ρ) := by
  dsimp only [kindStartStepHaltedC]
  rw [lowerKindC_bind, lowerKindC_ret, wireEval_bind_loc, wireQDom_bind_iff]
  refine ⟨wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _, fun ps _ => ?_⟩
  refine wireQDom_lowerKindC_caseOpt S ℓ MP w hw0 A _ _ _ _
    (by rw [lowerKindC_ret]; exact wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _) fun uj => ?_
  rw [lowerKindC_bind, wireEval_bind_loc, wireQDom_bind_iff]
  refine ⟨?_, fun r1 _ => ?_⟩
  · rw [lowerKindC_query_pure S ℓ MP w hw0 _ _ (mkAtomicTestSessionE_pure (by trivial))]
    refine ⟨?_, fun _ _ => trivial⟩
    change keyIndQdec ((pureifyExpr (mkAtomicTestSessionE (.snd .v1)) _).eval _) ≠ .revealDhSecrets
    rw [pureifyExpr_eval, eval_mkAtomicTestSessionE, keyIndQdec_keyIndQenc]; intro h; cases h
  · refine wireQDom_lowerKindC_ite S ℓ MP w hw0 A _ _ _ _ ?_
      (by rw [lowerKindC_ret]; exact wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _)
    rw [lowerKindC_bind, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨?_, fun r2 _ => ?_⟩
    · rw [lowerKindC_query_pure S ℓ MP w hw0 _ _ (mkAtomicRevealSpkSkE_pure (by trivial))]
      refine ⟨?_, fun _ _ => trivial⟩
      change keyIndQdec ((pureifyExpr (mkAtomicRevealSpkSkE .v1) _).eval _) ≠ .revealDhSecrets
      rw [pureifyExpr_eval, eval_mkAtomicRevealSpkSkE, keyIndQdec_keyIndQenc]; intro h; cases h
    · rw [lowerKindC_bind, wireEval_bind_loc, wireQDom_bind_iff]
      refine ⟨wireQDom_lowerKindC_of_zero_queries S ℓ MP w hw0 A _ rfl _, fun _ _ => ?_⟩
      exact wireQDom_lowerKindC_of_zero_queries S ℓ MP w hw0 A _
        (subs.finishStartSpkHaltedC_queries b0 qStart _ _ _ _ _ _ (fun _ => 1)) _

private theorem wireQDom_rk_handle_noRevDh {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (s : (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).σ.denote)
    (gq : (BhG S ℓ).Domain) (hne : gq ≠ .inl (.inl .revealDhSecrets)) :
    WireQDomW (compKindIface S ℓ Pt MP w (hwPos hWin)) A (Q_noRevDh S ℓ w MP (hwPos hWin))
      (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).handle
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) := by
  refine ⟨?_⟩
  let J := compKindIface S ℓ Pt MP w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let hw0 := hwPos hWin
  let b0 := onlineClampedBudget b
  have hH := (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).2.1
  have hH' : ∃ (SessH : Type) (subs : HaltedKindSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT SessH), (drvKindHaltedTy subs = Rk.σ) ∧
      ∀ (s' : (drvKindHaltedTy subs).denote), HEq s' s →
        WireQDom J A (Q_noRevDh S ℓ w MP hw0)
          (wireEval (lowerKindC S ℓ MP w hw0 (kindHandleHalted subs b0 qStart qInst qep))
            (.cons s' (.cons (Cd.qenc gq) .nil))) →
        WireQDom J A (Q_noRevDh S ℓ w MP hw0)
          (wireEval Rk.handle (.cons s (.cons (Cd.qenc gq) .nil))) :=
    ⟨_, _, rfl, fun s' hs hW' => by cases eq_of_heq hs; rwa [hH]⟩
  obtain ⟨SessH, subs, hTyEq, hClose⟩ := hH'
  refine hClose (cast (congrArg Ty.denote hTyEq.symm) s) (cast_heq _ _) ?_
  set s0 := cast (congrArg Ty.denote hTyEq.symm) s
  dsimp only [kindHandleHalted]
  rw [lowerKindC_caseSum_pure S ℓ MP w hw0 .v1 _ _ (by dsimp only [Expr.v1]; trivial)]
  dsimp only [wireEval]; rw [pureifyExpr_eval]
  dsimp only [Expr.eval, Expr.v1, Cd, e2eTargetGameCodecSat,
    Computational.Proofs.E2E.Dsl.M4ReductionsIface.e2eTargetGameCodec]
  rw [env_get_succ_loc, env_get_zero_loc]
  rcases gq with (kq | ⟨sid⟩) | ⟨i, sq⟩
  · have hkqNe : kq ≠ .revealDhSecrets := fun h => hne (by subst h; rfl)
    dsimp only; rw [lowerKindC_caseSum_pure S ℓ MP w hw0 .v0 _ _ (by dsimp only [Expr.v0]; trivial)]
    dsimp only [wireEval]; rw [pureifyExpr_eval]
    dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero_loc]; dsimp only
    refine wireQDom_lowerKindC_ite S ℓ MP w hw0 A _ _ _ _ ?_
      (by rw [lowerKindC_ret]; exact wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _)
    rw [lowerKindC_bind, lowerKindC_ret, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨?_, fun _ _ => wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _⟩
    rw [lowerKindC_query_pure S ℓ MP w hw0 _ (.var .zero) (by trivial)]
    refine ⟨?_, fun _ _ => trivial⟩
    change keyIndQdec ((Expr.var Var.zero).eval _) ≠ .revealDhSecrets
    dsimp only [Expr.eval]; rw [env_get_zero_loc, keyIndQdec_keyIndQenc]; exact hkqNe
  · dsimp only; rw [lowerKindC_caseSum_pure S ℓ MP w hw0 .v0 _ _ (by dsimp only [Expr.v0]; trivial)]
    dsimp only [wireEval]; rw [pureifyExpr_eval]
    dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero_loc]; dsimp only
    rw [lowerKindC_bind, lowerKindC_ret, wireEval_bind_loc, wireQDom_bind_iff]
    exact ⟨wireQDom_kindStartStep_noRevDh S ℓ MP w hw0 A subs b0 qStart _ _ _,
      fun _ _ => wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _⟩
  · dsimp only
    rw [lowerKindC_bind, lowerKindC_ret, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨?_, fun _ _ => wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _⟩
    exact wireQDom_lowerKindC_of_zero_queries S ℓ MP w hw0 A _
      (subs.haltedStepLocalSmC_queries b0 qStart qInst qep _ _ _ (fun _ => 1)) _

theorem compKindExactBuf_noRevDh_imp_ne {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    {rawLen : ℕ} {bs : List Bool}
    (h : compKindExactBuf S MP hw (Q_noRevDh S ℓ w MP hw) rawLen bs) :
    ∃ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      bs = BitCodec.encode q ∧ q ≠ .inr .revealDhSecrets := by
  obtain ⟨g, x, hAct, hQ, -, hbs⟩ := h
  refine ⟨(compKindBij S ℓ Pt MP w hw).toQ g x, hbs, ?_⟩
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | r
  · intro hEq; cases hEq
  · exact hAct.elim
  · intro hEq; exact hQ (Sum.inr.inj hEq)
  · exact hAct.elim

theorem compKindExactBuf_noRevDh_imp_kindQBufOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    {rawLen : ℕ} {bs : List Bool}
    (h : compKindExactBuf S MP hw (Q_noRevDh S ℓ w MP hw) rawLen bs) :
    match bs with
    | false :: _ => True
    | _ => ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq := by
  have hki := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.compKindExactBuf_imp_keyInd h
  cases bs with
  | nil => obtain ⟨kq, _, hk⟩ := hki; exact ⟨kq, hk⟩
  | cons b0 _ => cases b0 with | false => trivial | true => obtain ⟨kq, _, hk⟩ := hki; exact ⟨kq, hk⟩

private theorem mkExtOK {Pt : Type} [BitCodec Pt] (ℓ w : ℕ) (hWin : RAMWordWindow w)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w) :
    ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)) :=
  compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2

private theorem mkSampOK {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))) :
    SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) :=
  atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt)
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A hWin.1 rfl

section CanonHelpers

variable {Pt : Type} [BitCodec Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)

private theorem rBase_canon_phaseG
    (E : ExtCode (atomicPureOps ℓ Pt))
    (sc : SampCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 sc)
    (ansClassic : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    {U : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag → Prop}
    {Q : (g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag) →
      ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hCanonQ : QueryCodeCanonOn (O := atomicPureOps ℓ Pt)
      (ShortAnsAt (wireSpec (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
        (ansClassic ∘ (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ))
      Q qBufOK w (@sEnc _ _) A 35 U qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Γ a)
    (pc : PhaseCode) (X : Env Γ → ℕ) (hXB : CompXB A E (concreteExtCodeC sc qc) c X)
    (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) c)
    (hU : QueriesIn U c) (hReq : compReq E (concreteExtCodeC sc qc) c ≤ pc.room)
    (tRun tFuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htRun : 35 * compCostAtL c ρ + X ρ ≤ tRun)
    {β : Type} {m : a.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hFits : compFitsW w (@sEnc _ _) A c ρ)
    (hQDom : WireQDom (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) A Q (wireEval c ρ))
    (hds : DesSerOKG (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) w RAMMacros.none
      (@sEnc _ _) A pc (compilePhase w E (concreteExtCodeC sc qc) pc c)
      (compLen E (concreteExtCodeC sc qc) c) tRun snap bs c ρ m Rel) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK
      (compilePhase w E (concreteExtCodeC sc qc) pc c) tFuel ansClassic snap bs := by
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hGen := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt _ (ansClassic ∘ (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ))
    (Q := Q) (qBufOK := qBufOK) E sc qc hE_ok hsc_ok hCanonQ (by decide) hwB hXB hOps hU
  exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
    (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) ansClassic w (@sEnc _ _) A Q qBufOK
    pc c hGen hReq tRun tFuel snap bs ρ htRun m Rel hFits hQDom hds

private theorem rBase_canon_phase0
    (E : ExtCode (atomicPureOps ℓ Pt))
    (sc : SampCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 sc)
    (ansClassic : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Γ a)
    (pc : PhaseCode) (X : Env Γ → ℕ) (hXB : CompXB A E (concreteExtCodeC sc qc) c X)
    (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) c)
    (hNoQ : NoQueriesW c) (hReq : compReq E (concreteExtCodeC sc qc) c ≤ pc.room)
    (tRun tFuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htRun : 35 * compCostAtL c ρ + X ρ ≤ tRun)
    {β : Type} {m : a.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hFits : compFitsW w (@sEnc _ _) A c ρ)
    (hds : DesSerOK (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) w RAMMacros.none
      (@sEnc _ _) pc (compilePhase w E (concreteExtCodeC sc qc) pc c)
      (compLen E (concreteExtCodeC sc qc) c) tRun snap bs a ρ m Rel) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (fun _ _ => False)
      (compilePhase w E (concreteExtCodeC sc qc) pc c) tFuel ansClassic snap bs := by
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hGen := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt _ (ansClassic ∘ (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ))
    (Q := fun _ _ => False) (qBufOK := fun _ _ => False) E sc qc hE_ok hsc_ok (fun _ h => h.elim)
    (by decide) hwB hXB hOps hNoQ.run
  exact ramPhaseCanonQueriesWhere_of_desSerOK_wireIso
    (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) ansClassic w (@sEnc _ _) A
    (fun _ _ => False) (fun _ _ => False) pc c hGen hReq tRun tFuel snap bs ρ htRun m Rel hFits
    (wireQDom_of_queriesIn (A := A) (U := fun _ => False) _ c ρ hNoQ.run) hds

private theorem rBase_noRevDh_canon_init [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (fun _ _ => False) R_base.initP R_base.tInit
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)) (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  intro R_base
  let MP_args := mpArgsOfBundle MP; let hw0 := hwPos hWin
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  obtain ⟨⟨XI, hXI, bXI⟩, -, ⟨reqI, -⟩, ⟨fitsI, -⟩, _, dsInit, -⟩ := res.phases_sim
  exact rBase_canon_phase0 S ℓ MP w hWin (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (compKindSampCode S ℓ Pt MP_args w hw0) qcs.qc qcs.A (mkExtOK ℓ w hWin twoOps)
    (mkSampOK S ℓ MP w hWin qcs.A) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20))
    Rk.init res.rc.init XI hXI
    (haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w (sessionIOBound ℓ qep n) hWin b qStart qs hW).1
    (rk_init_noQueriesW_loc S ℓ MP_args qep w hWin b qStart qDR qInst) reqI
    (35 * Rk.init.cost + res.rc.init.xMax) R_base.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ())
    (.cons () .nil) (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rk.init _)) bXI)
    fitsI dsInit

private theorem rBase_noRevDh_canon_handle [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    ∀ m snap s (gq : (BhGA S ℓ).Domain),
      m < qTot → res.InvN (m + 1) snap s → res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → gq ≠ .inl (.inl .revealDhSecrets) →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
        (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin)
          (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)))
        R_base.handleP (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)) snap (BitCodec.encode gq) := by
  intro nIO qTot qcs R_base m snap s gq hm hI hR hgq hne
  let MP_args := mpArgsOfBundle MP; let hw0 := hwPos hWin
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  have hPtEq := (Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst.ptWidth_eq_and_le hPtW).1
  have hCanonQ : QueryCodeCanonOn (O := atomicPureOps ℓ Pt)
      (ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP_args w hw0))
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20) ∘ (compKindIso S ℓ Pt MP_args w hw0).toQ))
      (Q_noRevDh S ℓ w MP_args hw0) (compKindExactBuf S MP_args hw0 (Q_noRevDh S ℓ w MP_args hw0))
      w (@sEnc _ _) qcs.A 35 e2eActiveTag qcs.qc := by
    rw [sEnc_eq_aEnc ℓ Pt]
    exact compKindQueryCode17_canonOn_exact _ (Q_noRevDh S ℓ w MP_args hw0) hLaw hPtEq (hwFour hWin)
  obtain ⟨-, -, ⟨_, reqS, _⟩, ⟨_, fitsS, _⟩, _, _, dsStep, _⟩ := res.phases_sim
  exact rBase_canon_phaseG S ℓ MP w hWin (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (compKindSampCode S ℓ Pt MP_args w hw0) qcs.qc qcs.A (mkExtOK ℓ w hWin twoOps)
    (mkSampOK S ℓ MP w hWin qcs.A) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)) hCanonQ
    Rk.handle res.rc.step res.XS res.xb_step
    (haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW).2.1
    (haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst).handle reqS _ _
    snap (BitCodec.encode gq) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) le_rfl
    (fitsS m gq snap s hgq hm hI hR)
    (wireQDom_rk_handle_noRevDh S ℓ MP_args qep w hWin b qStart qDR qInst qcs.A s gq hne).run
    (dsStep m gq snap s hgq hm hI hR).2

private theorem rBase_noRevDh_canon_finish_gen [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (nIO qTot : ℕ) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 (compFullEMF ℓ Pt w extraTbl))
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (Rk : CostedReduction (atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (rc : RedCode) (f0 f1 : ℕ)
    (InvN : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop) (Reach : ℕ → Rk.σ.denote → Prop)
    (fS : (BhG S ℓ).Domain → ℕ) (XS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (hOps : RedOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk)
    (hNoQF : RedNoQFin Rk)
    (hSim : KindSimSpec S ℓ MP w nIO qTot (hwPos hWin) Rk extraTbl qc A rc f0 f1 InvN Reach fS XS) :
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    ∀ m snap s (b_out : Bool),
      m ≤ qTot → InvN m snap s → Reach m s →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (fun _ _ => False) R_base.finishP R_base.tFin
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)) snap (BitCodec.encode b_out) := by
  intro E EC R_base m snap s b_out hm hI hR
  obtain ⟨-, ⟨XF0, hXF0, bXF0⟩, ⟨_, _, reqF⟩, ⟨_, _, fitsF⟩, _, _, _, dsFin⟩ := hSim
  exact rBase_canon_phaseG S ℓ MP w hWin E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    qc A hE_ok hsc_ok (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)) (fun _ h => h.elim)
    Rk.finish rc.fin XF0 hXF0 hOps.2.2 hNoQF.run reqF (35 * Rk.finish.cost + rc.fin.xMax) R_base.tFin
    snap ((kindWire S ℓ Pt).cAOut.encode b_out) (.cons s (.cons b_out .nil))
    (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rk.finish _)) (bXF0 m snap s b_out hm hI hR))
    (fitsF m snap s b_out hm hI hR)
    (wireQDom_of_queriesIn (A := A) (U := fun _ => False) _ Rk.finish _ hNoQF.run)
    (dsFin m snap s b_out hm hI hR)

end CanonHelpers

theorem rBase_noRevDh_canon {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansClassic : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)
    RAMPhaseCanonQueriesWhere W_chal w (fun _ _ => False) R_base.initP R_base.tInit ansClassic
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    (∀ m snap s (gq : (BhGA S ℓ).Domain),
      m < qTot → res.InvN (m + 1) snap s → res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → gq ≠ .inl (.inl .revealDhSecrets) →
      RAMPhaseCanonQueriesWhere W_chal w
        (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin)
          (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)))
        R_base.handleP (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq) ansClassic
        snap (BitCodec.encode gq)) ∧
    (∀ m snap s (b_out : Bool),
      m ≤ qTot → res.InvN m snap s → res.Reach m s →
      RAMPhaseCanonQueriesWhere W_chal w (fun _ _ => False) R_base.finishP R_base.tFin ansClassic
        snap (BitCodec.encode b_out)) :=
  ⟨rBase_noRevDh_canon_init S ℓ MP w hWin qep n b qStart qs _ _ hW res,
   rBase_noRevDh_canon_handle S ℓ MP w hWin qep n b qStart qs hLaw hPtW _ hW res,
   rBase_noRevDh_canon_finish_gen S ℓ MP w hWin (sessionIOBound ℓ qep n) _
     (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)) _ _ (mkExtOK ℓ w hWin _) (mkSampOK S ℓ MP w hWin _)
     _ res.rc res.f0 res.f1 res.InvN res.Reach res.fS res.XS
     (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n) hWin b qStart qs hW)
     (rk_finish_noQueriesW_loc S ℓ (mpArgsOfBundle MP) qep w hWin b qStart _ _) res.phases_sim⟩

end NoRevDhCanon

/-! ## §3. `hndlKindPrologue` Execution & Shared Transport Helpers -/

section PrologueAndChain

@[local simp] private theorem s0_val {r : ℕ} : (s0 (r := r)).val = r := rfl
@[local simp] private theorem s1_val {r : ℕ} : (s1 (r := r)).val = r + 1 := rfl
@[local simp] private theorem s2_val {r : ℕ} : (s2 (r := r)).val = r + 2 := rfl
@[local simp] private theorem s3_val {r : ℕ} : (s3 (r := r)).val = r + 3 := rfl
@[local simp] private theorem emb8_val {r : ℕ} (j : Fin r) : (emb8 j).val = j.val := rfl
@[local simp] private theorem emb8_ne_add {r : ℕ} (j : Fin r) (k : ℕ) : (j.val = r + k) = False := eq_false (by omega)
@[local simp] private theorem add_ne_emb8 {r : ℕ} (j : Fin r) (k : ℕ) : (r + k = j.val) = False := eq_false (by omega)
@[local simp] private theorem emb8_ne_r {r : ℕ} (j : Fin r) : (j.val = r) = False := eq_false (by omega)
@[local simp] private theorem r_ne_emb8 {r : ℕ} (j : Fin r) : (r = j.val) = False := eq_false (by omega)
@[local simp] private theorem fin_eq_iff_val {r : ℕ} {a b : Fin (r + 8)} : (a = b) ↔ a.val = b.val := Fin.ext_iff

theorem kindInvN_preserved_of_lowMem {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {m : ℕ} {snap snap' : RAMSnapshot numRegs}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (hI : kindInvN S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) (m + 1) snap s)
    (hR : kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s)
    (hRegs : snap'.data.regs = snap.data.regs)
    (hMemHi : ∀ a ≥ compNatHB (sessionIOBound ℓ qep n), snap'.data.mem a = snap.data.mem a) :
    kindInvN S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) m snap' s ∧
    kindReach S ℓ MP qep w n hWin b qStart qs m s := by
  refine ⟨?_, ⟨KindReach.step_noop hR.1 (Nat.le_succ m), hR.2⟩⟩
  unfold kindInvN Computational.Proofs.WordRAM.Compile.Phase.InvN at hI ⊢
  obtain ⟨hLo, hHi, hRep⟩ := hI; rw [hRegs]
  exact ⟨hLo, le_trans hHi (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _),
    Repr_stable w (@sEnc _ _) (fun a ha _ => hMemHi a ha) _ _ _ hRep⟩

/-- Deterministic pure execution of the 10-instruction dispatch prefix of `hndlKindPrologue w`. -/
theorem hndlKindPrologue_dispatch {r w T S_mem : ℕ}
    {S : Setup} {ℓ : ℕ} (hw64 : 64 ≤ w) (p₀ : RAMProgram r)
    (memOK : Finset ℕ → Prop) (snap : RAMSnapshot (r + 8)) (gq : (BhGA S ℓ).Domain)
    {c₀ : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hLoad₁ : ramLoad w (proj8 snap) (BitCodec.encode gq) = some c₁)
    (hT : 10 ≤ T) (hS : c₀.touched.card ≤ S_mem) (hMem : memOK c₀.touched) :
    let p := hndlKindPrologue (r := r) w ++ shiftLift8 44 p₀
    (gq = .inl (.inl .revealDhSecrets) →
      ∃ cP : RAMCfg (r + 8),
        PureExec w T S_mem memOK p 8 c₀ cP ∧
        cP.pc = 10 ∧ cP.time = 8 ∧ cP.queries = 0 ∧
        cP.data.mem = c₀.data.mem ∧
        (∀ j : Fin r, cP.data.regs (emb8 j) = c₀.data.regs (emb8 j)) ∧
        cP.touched = c₀.touched) ∧
    (gq ≠ .inl (.inl .revealDhSecrets) →
      ∃ (steps : ℕ) (cP : RAMCfg (r + 8)),
        steps ≤ 9 ∧ PureExec w T S_mem memOK p steps c₀ cP ∧ CfgLiftRel 44 steps cP c₁) := by
  intro p
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hAt : ∀ j < 10, p[0 + j]? = (hndlKindPrologue (r := r) w)[j]? := fun j hj => by
    dsimp only [p]; rw [Nat.zero_add, List.getElem?_append_left (by rw [hndlKindPrologue_length]; omega)]
  unfold ramLoad at hLoad hLoad₁; dsimp only at hLoad hLoad₁
  split_ifs at hLoad hLoad₁ with hFitLen
  injection hLoad with hc0; subst hc0; injection hLoad₁ with hc1; subst hc1
  have hLenPos : 0 < (BitCodec.encode gq).length := by
    rcases gq with (kq | cq) | sm <;> [change 0 < (false :: false :: _).length;
      change 0 < (false :: true :: _).length; change 0 < (true :: _).length] <;> simp
  have hPackPos : 0 < (packBits w (BitCodec.encode gq)).length := by
    rw [packBits_length hw0]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    exact Nat.div_pos (by omega) hw0
  let c₀ : RAMCfg (r + 8) := ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0
    ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq))⟩,
    0, 0, snap.touched ∪ Finset.range ((packBits w (BitCodec.encode gq)).length + 1)⟩
  have h0In : (0 : ℕ) ∈ c₀.touched := Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have h1In : (1 : ℕ) ∈ c₀.touched := Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hMem0 : c₀.data.mem 0 = (BitCodec.encode gq).length := by simp [c₀, writeWords]
  have hMem1 : c₀.data.mem 1 = (packBits w (BitCodec.encode gq)).getD 0 0 := by
    dsimp only [c₀]; cases hp : packBits w (BitCodec.encode gq) with
    | nil => rw [hp] at hPackPos; simp at hPackPos | cons _ _ => simp [writeWords]
  let blk0 := ((hndlKindPrologue (r := r) w).drop 0).take 3
  have hBlk0 : blk0.length = 3 := rfl
  have hOK0 : pureSeqOK w c₀.touched blk0 c₀ := by
    simp [blk0, hndlKindPrologue, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set]
    exact ⟨Nat.two_pow_pos w, h0In, lt_of_lt_of_le (by decide) hPow64⟩
  have e0 := pureExec_runPureSeq_eq (T := T) hS hMem blk0 c₀
    (fetch_of_slice hAt (by decide) (by rw [hndlKindPrologue_length]; omega) rfl) rfl
    (by rw [hBlk0]; dsimp [c₀]; omega) hOK0
  rw [hBlk0] at e0
  set c3 := runPureSeq blk0 c₀
  have hpc3 : c3.pc = 3 := by rw [runPureSeq_pc blk0 c₀ hOK0, hBlk0]
  have ht3 : c3.time = 3 := by rw [runPureSeq_time blk0 c₀ hOK0, hBlk0]
  have htch3 : c3.touched = c₀.touched := runPureSeq_touched_eq blk0 c₀ hOK0 rfl
  have hmem3 : c3.data.mem = c₀.data.mem := runPureSeq_mem_eq blk0 c₀ (by simp [blk0, hndlKindPrologue])
  have hemb3 : ∀ j : Fin r, c3.data.regs (emb8 j) = c₀.data.regs (emb8 j) := fun j =>
    runPureSeq_regs_eq blk0 c₀ (emb8 j) (by simp [blk0, hndlKindPrologue])
  have hs1_3 : c3.data.regs s1 = (BitCodec.encode gq).length := by
    simp [c3, blk0, hndlKindPrologue, runPureSeq, pureSeqStep, RAMData.set, hMem0]
  have hs2_3 : c3.data.regs s2 = 12 := by
    simp [c3, blk0, hndlKindPrologue, runPureSeq, pureSeqStep, RAMData.set]
  have e3 := pureExec_branch_eq (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c3)
    (by rw [hpc3]; exact hAt 3 (by decide)) (by omega) (htch3 ▸ hS) (htch3 ▸ hMem)
  have mkLift : ∀ {k} {cP : RAMCfg (r + 8)}, cP.pc = 44 → cP.time = k → cP.queries = 0 →
      cP.touched = c₀.touched → cP.data.mem = c₀.data.mem →
      (∀ j : Fin r, cP.data.regs (emb8 j) = c₀.data.regs (emb8 j)) →
      CfgLiftRel 44 k cP ⟨0, ⟨(proj8 snap).data.regs, c₀.data.mem⟩, 0, 0, c₀.touched⟩ :=
    fun hpc ht hq htch hmem hemb =>
      ⟨hpc, congrArg₂ RAMData.mk (funext hemb) hmem, by dsimp only; omega, hq, htch⟩
  have hMid : (BitCodec.encode gq).length = 12 → ∃ c8 : RAMCfg (r + 8),
      PureExec w T S_mem memOK p 7 c₀ c8 ∧ c8.pc = 8 ∧ c8.time = 7 ∧ c8.queries = 0 ∧
      c8.touched = c₀.touched ∧ c8.data.mem = c₀.data.mem ∧
      c8.data.regs s3 = (packBits w (BitCodec.encode gq)).getD 0 0 ∧ c8.data.regs s2 = 884 ∧
      (∀ j : Fin r, c8.data.regs (emb8 j) = c₀.data.regs (emb8 j)) := by
    intro hlen12
    have hEq3 : c3.data.regs s1 = c3.data.regs s2 := by rw [hs1_3, hs2_3, hlen12]
    have e3' := e3; simp only [hEq3, ↓reduceIte] at e3'
    set c5 := { c3 with pc := 5, time := c3.time + 1 }
    let blk5 := ((hndlKindPrologue (r := r) w).drop 5).take 3
    have hBlk5 : blk5.length = 3 := rfl
    have hOK5 : pureSeqOK w c₀.touched blk5 c5 := by
      simp [blk5, hndlKindPrologue, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set]
      exact ⟨lt_of_lt_of_le (by decide) hPow64, h1In, lt_of_lt_of_le (by decide) hPow64⟩
    have e5 := pureExec_runPureSeq_eq (T := T) hS hMem blk5 c5
      (fetch_of_slice hAt (by decide) (by rw [hndlKindPrologue_length]; omega) rfl) htch3
      (by rw [hBlk5]; dsimp [c5]; omega) hOK5
    rw [hBlk5] at e5
    set c8 := runPureSeq blk5 c5
    refine ⟨c8, (e0.trans e3').trans e5, by rw [runPureSeq_pc blk5 c5 hOK5, hBlk5],
      by rw [runPureSeq_time blk5 c5 hOK5, hBlk5]; dsimp [c5]; omega,
      (runPureSeq_queries blk5 c5).trans (runPureSeq_queries blk0 c₀),
      runPureSeq_touched_eq blk5 c5 hOK5 htch3,
      (runPureSeq_mem_eq blk5 c5 (by simp [blk5, hndlKindPrologue])).trans hmem3,
      by simp [c8, blk5, hndlKindPrologue, runPureSeq, pureSeqStep, RAMData.set, c5, hmem3, hMem1],
      by simp [c8, blk5, hndlKindPrologue, runPureSeq, pureSeqStep, RAMData.set],
      fun j => (runPureSeq_regs_eq blk5 c5 (emb8 j) (by simp [blk5, hndlKindPrologue])).trans (hemb3 j)⟩
  have hIff := revDh_iff_len_word (w := w) (by omega) gq
  constructor
  · intro hRev; obtain ⟨hlen12, hword884⟩ := hIff.mpr hRev
    obtain ⟨c8, e07, hpc8, ht8, hq8, htch8, hmem8, hs3, hs2, hemb8⟩ := hMid hlen12
    have e8 := pureExec_branch_eq (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c8)
      (by rw [hpc8]; exact hAt 8 (by decide)) (by omega) (htch8 ▸ hS) (htch8 ▸ hMem)
    have hEq8 : c8.data.regs s3 = c8.data.regs s2 := by rw [hs3, hs2, hword884]
    simp only [hEq8, ↓reduceIte] at e8
    exact ⟨_, e07.trans e8, rfl, by dsimp only; omega, hq8, hmem8, hemb8, htch8⟩
  · intro hNe
    by_cases hlen12 : (BitCodec.encode gq).length = 12
    · have hwordNe : (packBits w (BitCodec.encode gq)).getD 0 0 ≠ 884 := fun hw => hNe (hIff.mp ⟨hlen12, hw⟩)
      obtain ⟨c8, e07, hpc8, ht8, hq8, htch8, hmem8, hs3, hs2, hemb8⟩ := hMid hlen12
      have e8 := pureExec_branch_eq (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c8)
        (by rw [hpc8]; exact hAt 8 (by decide)) (by omega) (htch8 ▸ hS) (htch8 ▸ hMem)
      have hNe8 : c8.data.regs s3 ≠ c8.data.regs s2 := by rw [hs3, hs2]; exact hwordNe
      simp only [hNe8, ↓reduceIte] at e8
      set c9 := { c8 with pc := c8.pc + 1, time := c8.time + 1 }
      have e9 := pureExec_jump (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c9)
        (by rw [show c9.pc = 9 by dsimp [c9]; omega]; exact hAt 9 (by decide))
        (by dsimp [c9]; omega) (htch8 ▸ hS) (htch8 ▸ hMem)
      exact ⟨9, _, le_rfl, (e07.trans e8).trans e9, mkLift rfl (by dsimp [c9]; omega) hq8 htch8 hmem8 hemb8⟩
    · have hNe3 : c3.data.regs s1 ≠ c3.data.regs s2 := by rw [hs1_3, hs2_3]; exact hlen12
      simp only [hNe3, ↓reduceIte] at e3
      set c4 := { c3 with pc := c3.pc + 1, time := c3.time + 1 }
      have e4 := pureExec_jump (w := w) (T := T) (S := S_mem) (memOK := memOK) (c := c4)
        (by rw [show c4.pc = 4 by dsimp [c4]; omega]; exact hAt 4 (by decide))
        (by dsimp [c4]; omega) (htch3 ▸ hS) (htch3 ▸ hMem)
      exact ⟨5, _, by decide, (e0.trans e3).trans e4,
        mkLift rfl (by dsimp [c4]; omega) (runPureSeq_queries blk0 c₀) htch3 hmem3 hemb3⟩

theorem stepFuel_hndlWrap_eq {S : Setup} {ℓ : ℕ} (w : ℕ) (R_base : OracleRAMTransducer)
    (Δ : ℕ) (gq : (BhGA S ℓ).Domain) :
    let R_w : OracleRAMTransducer :=
      { r := R_base.r + 8, initP := liftRegs8 R_base.initP
        handleP := hndlKindPrologue w ++ shiftLift8 44 R_base.handleP
        finishP := liftRegs8 R_base.finishP, tInit := R_base.tInit
        tStep := R_base.tStep + Δ, tFin := R_base.tFin, tStepK := R_base.tStepK.map (· + Δ) }
    stepFuel w R_w.tStep R_w.tStepK (bhGame S ℓ) gq =
      stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq + Δ := by
  intro R_w; unfold stepFuel; dsimp only [R_w]
  cases hL : R_base.tStepK with
  | nil => rfl
  | cons a tl =>
      change min (R_base.tStep + Δ) (((a :: tl).map (· + Δ))[_]?.getD _ + _) =
        min R_base.tStep ((a :: tl)[_]?.getD _ + _) + Δ
      rw [List.getElem?_map]
      cases (a :: tl)[(bhGame S ℓ).kind gq]? with
      | none => simp
      | some _ => simp; omega

theorem support_restrictAnsAt_eq_of_noBadQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ans₁ ans₂ : W.Domain → ℕ} {Bad : W.Domain → Prop} [DecidablePred Bad]
    (hEq : ∀ q, ¬ Bad q → ans₁ q = ans₂ q) {α : Type} (oa : OracleComp (unifSpec + W) α)
    (hNB : (simulateQ (restrictAnsAt (spec := W) ans₁) oa).IsQueryBoundP
      (HndlKindBase.badSumPred Bad) 0) :
    support (simulateQ (restrictAnsAt (spec := W) ans₂) oa) =
      support (simulateQ (restrictAnsAt (spec := W) ans₁) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
      rcases t with u | q
      · have hL : ∀ ans : W.Domain → ℕ, simulateQ (restrictAnsAt (spec := W) ans)
            (liftM ((unifSpec + W).query (.inl u)) >>= mx) =
            (liftM ((unifSpec + _root_.MainSecurity.specAnsAt W ans).query (.inl u)) : OracleComp _ _) >>=
              fun v => simulateQ (restrictAnsAt (spec := W) ans) (mx v) := fun _ => by rw [simulateQ_query_bind]; rfl
        rw [hL ans₂, hL ans₁]; rw [hL ans₁] at hNB
        ext y; simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
        exact exists_congr fun v => by
          have hq := (isQueryBoundP_query_bind_iff _ _ _ _).mp hNB
          rw [ih v (by simpa [HndlKindBase.badSumPred] using hq.2 v)]
      · have hR : ∀ ans : W.Domain → ℕ, simulateQ (restrictAnsAt (spec := W) ans)
            (liftM ((unifSpec + W).query (.inr q)) >>= mx) =
            (liftM ((unifSpec + _root_.MainSecurity.specAnsAt W ans).query (.inr q)) : OracleComp _ _) >>=
              fun a => simulateQ (restrictAnsAt (spec := W) ans) (mx a.1) := fun _ => by
          rw [simulateQ_query_bind]; simp [restrictAnsAt, bind_map_left]
        rw [hR ans₂, hR ans₁]; rw [hR ans₁] at hNB
        have hq1 := (isQueryBoundP_query_bind_iff _ _ _ _).mp hNB
        have hNotBad : ¬ Bad q := by
          rcases hq1.1 with hF | hPos
          · exact fun hb => hF (by simp [HndlKindBase.badSumPred, hb])
          · omega
        have hAnsEq : ans₁ q = ans₂ q := hEq q hNotBad
        ext y; simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
        constructor
        · rintro ⟨⟨a, ha⟩, hy⟩
          have ha1 : ShortAnsAt W ans₁ q a := by unfold ShortAnsAt at ha ⊢; rwa [hAnsEq]
          exact ⟨⟨a, ha1⟩, by rwa [← ih a (by simpa [HndlKindBase.badSumPred, hNotBad] using hq1.2 ⟨a, ha1⟩)]⟩
        · rintro ⟨⟨a, ha⟩, hy⟩
          have ha2 : ShortAnsAt W ans₂ q a := by unfold ShortAnsAt at ha ⊢; rwa [← hAnsEq]
          exact ⟨⟨a, ha2⟩, by rwa [ih a (by simpa [HndlKindBase.badSumPred, hNotBad] using hq1.2 ⟨a, ha⟩)]⟩

theorem simulateQ_restrictAnsAt_liftM_probComp_ki {S : Setup} {α : Type}
    (ansK : KeyIndQuery S → ℕ) (c : ProbComp α) :
    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (liftM c : OracleComp (unifSpec + keyIndSpec S) α) =
      (liftM c : OracleComp (unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ansK) α) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      simp only [liftM_bind, simulateQ_bind]
      exact bind_congr fun r => ih r

theorem eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α : Type} {Y₁ Y₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α}
    (hEqH :
      simulateQ (restrictHonest (ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansK))) Y₁ =
      simulateQ (restrictHonest (ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansK))) Y₂) :
    eqOnAnsAt (spec := keyIndSpec S) ansK
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y₁)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y₂) := by
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let honestW := ShortAnsAt W_chal (ansBudgetSum (mprimAnsBudget ℓ) ansK)
  have hFit := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  let TgtSpec := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ansK
  let evalHonestMPrim :
      QueryImpl (unifSpec + Computational.Proofs.WordRAM.Link.TransducerLink1.specHonest W_chal honestW)
        (OracleComp TgtSpec)
    | .inl u => (query (spec := TgtSpec) (.inl u) : OracleComp TgtSpec (unifSpec.Range u))
    | .inr (.inl (.inl p)) =>
        (fun x : { a // MonadAttach.CanReturn (_root_.SignalPqxdh.primImpl MP.P p) a } =>
          (⟨x.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inl_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK (.inl p) x.1).mpr
              (hFit (.inl p) x.1 x.2)⟩ : { a // honestW (.inl (.inl p)) a })) <$>
        (liftM (MonadAttach.attach (_root_.SignalPqxdh.primImpl MP.P p)) : OracleComp TgtSpec _)
    | .inr (.inl (.inr p)) =>
        (fun x : { a // MonadAttach.CanReturn (SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh
            MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p) a } =>
          (⟨x.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inl_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK (.inr p) x.1).mpr
              (hFit (.inr p) x.1 x.2)⟩ : { a // honestW (.inl (.inr p)) a })) <$>
        (liftM (MonadAttach.attach (SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh
            MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)) : OracleComp TgtSpec _)
    | .inr (.inr kq) =>
        (fun x : { a // ShortAnsAt (keyIndSpec S) ansK kq a } =>
          (⟨x.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK kq x.1).mpr x.2⟩ :
            { a // honestW (.inr kq) a })) <$>
        (query (spec := TgtSpec) (.inr kq) : OracleComp TgtSpec { a // ShortAnsAt (keyIndSpec S) ansK kq a })
  have hFactor : ∀ (Y : OracleComp (unifSpec + W_chal) α),
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y) =
      simulateQ evalHonestMPrim (simulateQ (restrictHonest honestW) Y) := fun Y => by
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]; congr 1; funext q
    rcases q with u | ((p | p) | kq)
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsAt, restrictHonest, evalHonestMPrim]
    · simp only [QueryImpl.compose, simMPrimAdv, restrictHonest, simulateQ_map,
        simulateQ_spec_query, evalHonestMPrim, Functor.map_map]
      rw [simulateQ_restrictAnsAt_liftM_probComp_ki, ← liftM_map]
      change liftM _ = liftM (Subtype.val <$> MonadAttach.attach _)
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp only [QueryImpl.compose, simMPrimAdv, restrictHonest, simulateQ_map,
        simulateQ_spec_query, evalHonestMPrim, Functor.map_map]
      rw [simulateQ_restrictAnsAt_liftM_probComp_ki, ← liftM_map]
      change liftM _ = liftM (Subtype.val <$> MonadAttach.attach _)
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsAt, restrictHonest, evalHonestMPrim,
        Functor.map_map]
  unfold eqOnAnsAt; rw [hFactor Y₁, hFactor Y₂, hEqH]

theorem eval_lowerKindC_sim {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) (ρ : Env Γ) :
    simulateQ (MP.sim (keyIndSpec S)) ((lowerKindC S ℓ MP w hw c).eval ρ) =
      (reSampC (atomicSampFn ℓ Pt w hw) c).eval ρ := by
  unfold lowerKindC pureifyComp
  rw [compUnInl_eval, compUnInl_eval, Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_eval]
  exact Computational.Proofs.ReductionDsl.OpQuery.simulateQ_liftC_eval
    (Computational.Proofs.ReductionDsl.OpQueryE2EBij.sim_ansOK_raw (keyIndSpec S) MP _)
    (reSampC (atomicSampFn ℓ Pt w hw) c) ρ

theorem wireEval_compKindIso_eq_eval {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw) Γ t) (ρ : Env Γ) :
    simulateQ ((simMPrimAdv ℓ Pt MP (keyIndSpec S)) ∘ₛ
        (compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw).impl) (wireEval cm ρ) =
      simulateQ ((mpArgsOfBundle MP).sim (keyIndSpec S)) (cm.eval ρ) := by
  have h1 : (simMPrimAdv ℓ Pt MP (keyIndSpec S)) ∘ₛ
      (compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw).impl =
      (mpArgsOfBundle MP).sim (keyIndSpec S) ∘ₛ wireBridge (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw) := by
    funext q; rcases q with u | ⟨g, x⟩
    · simp [QueryImpl.compose, WireIso.impl, wireBridge,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst.simMPrimAdv_eq_sim MP (keyIndSpec S)]; rfl
    · simp only [QueryImpl.compose, WireIso.impl, compKindIso, wireBridge,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst.simMPrimAdv_eq_sim MP (keyIndSpec S)]
      congr 1
      exact (Computational.Proofs.ReductionDsl.OpQuery.map_liftM_query_heq
        ((compKindBij S ℓ Pt (mpArgsOfBundle MP) w hw).enc_eq g x)
        ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw).dec g x)
        ((compKindBij S ℓ Pt (mpArgsOfBundle MP) w hw).ansBack g x)
        ((compKindBij S ℓ Pt (mpArgsOfBundle MP) w hw).dec_heq g x)).symm
  rw [h1, QueryImpl.simulateQ_compose,
    Computational.Proofs.WordRAM.Compile.WireBridge.wireBridge_sound]

theorem ramMPrimCountAt_mono_rem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ} :
    ∀ {fuel c₁ c₂ : ℕ} {c : RAMCfg r}, c₁ ≤ c₂ →
      ramMPrimCountAt spec w p T ansW fuel c₁ c → ramMPrimCountAt spec w p T ansW fuel c₂ c
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, _, _, c, hle, h => fun st hst => by
      have hs := h st hst; cases st with
      | fault | halt _ _ => trivial
      | next c' =>
          dsimp only at hs ⊢
          cases hpc : p[c.pc]? with
          | none => rw [hpc] at hs; exact ramMPrimCountAt_mono_rem hle hs
          | some ins =>
              rw [hpc] at hs; cases ins with
              | query ptr len _ _ =>
                  dsimp only at hs ⊢; split_ifs at hs ⊢
                  · exact ⟨by omega, ramMPrimCountAt_mono_rem (by omega) hs.2⟩
                  · exact ramMPrimCountAt_mono_rem hle hs
              | _ => exact ramMPrimCountAt_mono_rem hle hs

theorem ramMPrimWordsAt_mono_rem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ} :
    ∀ {fuel w₁ w₂ : ℕ} {c : RAMCfg r}, w₁ ≤ w₂ →
      ramMPrimWordsAt spec w p T ansW fuel w₁ c → ramMPrimWordsAt spec w p T ansW fuel w₂ c
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, _, _, c, hle, h => fun st hst => by
      have hs := h st hst; cases st with
      | fault | halt _ _ => trivial
      | next c' =>
          dsimp only at hs ⊢
          cases hpc : p[c.pc]? with
          | none => rw [hpc] at hs; exact ramMPrimWordsAt_mono_rem hle hs
          | some ins =>
              rw [hpc] at hs; cases ins with
              | query ptr len _ _ =>
                  dsimp only at hs ⊢; split_ifs at hs ⊢
                  · exact ⟨by omega, ramMPrimWordsAt_mono_rem (by omega) hs.2⟩
                  · exact ramMPrimWordsAt_mono_rem hle hs
              | _ => exact ramMPrimWordsAt_mono_rem hle hs

theorem hndlKind_liftProb_support {ι : Type} {W : OracleSpec ι} {α : Type}
    (pc : ProbComp α) (a : α)
    (ha : a ∈ support (liftM pc : OracleComp (unifSpec + W) α)) : a ∈ support pc := by
  induction pc using OracleComp.inductionOn with
  | pure x => simpa using ha
  | query_bind u mx ih =>
      simp only [liftM_bind, mem_support_bind_iff] at ha ⊢
      rcases ha with ⟨v, _, hv⟩; exact ⟨v, mem_support_query _ _, ih v hv⟩

theorem hndlKind_mprim_short {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (mq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mq)
    (ha : a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq)))) :
    ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a := by
  have hFitM := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  rcases mq with p | p <;>
    exact hFitM _ a (hndlKind_liftProb_support _ a (by simpa [simMPrimAdv] using ha))

theorem mem_supportWhere_evalRAMPhase_of_simMPrim {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt}
    {ansK : KeyIndQuery S → ℕ} {ansChal : KeyIndQuery S → ℕ}
    (hMpShort : ∀ (mq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mq),
      a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) →
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a)
    (hKiLe : ∀ kq, ansK kq ≤ ansChal kq)
    {α : Type} {oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α} {x : α}
    (hx : x ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa))) :
    x ∈ supportWhere (ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ) ansChal)) oa := by
  let P_sh := ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
    (ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ) ansChal)
  change x ∈ supportWhere P_sh oa
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff, supportWhere_pure] using hx
  | query_bind t mx ih =>
      rcases t with u | (mq | kq)
      · rw [simulateQ_query_bind, simulateQ_bind] at hx
        rcases (mem_support_bind_iff ..).mp hx with ⟨v, _, hv⟩
        exact Set.mem_iUnion.mpr ⟨v, ih v hv⟩
      · rw [simulateQ_query_bind, simulateQ_bind] at hx
        rcases (mem_support_bind_iff ..).mp hx with ⟨a, haSim, haRest⟩
        have hLiftIn : ∀ {γ : Type} (c : ProbComp γ) (y : γ), y ∈ support c →
            y ∈ support (liftM c : OracleComp (unifSpec + keyIndSpec S) γ) := by
          intro γ c y hy; induction c using OracleComp.inductionOn with
          | pure _ => simpa using hy
          | query_bind _ _ ihc =>
              simp only [mem_support_bind_iff] at hy; rcases hy with ⟨v', _, hv'⟩
              simp only [liftM_bind, mem_support_bind_iff]; exact ⟨v', mem_support_query _ _, ihc v' hv'⟩
        have haRaw : a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) := by
          rcases mq with p | p <;>
            exact hLiftIn _ a (hndlKind_liftProb_support _ a
              (by simpa [simMPrimAdv, simulateQ_restrictAnsAt_liftM_probComp_ki] using haSim))
        have hSh : P_sh (.inl mq) a :=
          (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansChal mq a).mpr (hMpShort mq a haRaw)
        exact Set.mem_iUnion₂.mpr ⟨a, hSh, ih a haRest⟩
      · have hL : simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inr (.inr kq))) >>= mx)) =
            restrictAnsAt (spec := keyIndSpec S) ansK (.inr kq) >>= fun a =>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) := by
          rw [simulateQ_query_bind, simulateQ_bind]; rfl
        rw [hL, mem_support_bind_iff] at hx; rcases hx with ⟨a, ha, haRest⟩
        have hShK : ShortAnsAt (keyIndSpec S) ansK kq a := by
          simp only [restrictAnsAt, support_map, Set.mem_image] at ha; rcases ha with ⟨⟨a', ha'⟩, _, rfl⟩; exact ha'
        have hSh : P_sh (.inr kq) a :=
          (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansChal kq a).mpr
            (le_trans hShK (Nat.add_le_add_left (hKiLe kq) _))
        exact Set.mem_iUnion₂.mpr ⟨a, hSh, ih a haRest⟩

private theorem ramRunWithin_post_of_haltsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r} {o : Option (List Bool × RAMCfg r)},
      ramRunHaltsAt W w p T Q S ansW memOK post fuel c →
      o ∈ supportWhere (ShortAnsAt W ansW) (ramRunWithin (spec := W) w RAMMacros.none p T fuel c) →
      ∃ out c', o = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩
  | 0, _, _, hH, _ => False.elim hH
  | fuel + 1, c, o, hH, ho => by
      simp only [ramRunWithin] at ho
      rcases (mem_supportWhere_bind _).mp ho with ⟨st, hst, hRest⟩
      have hstA : st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
        rwa [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge.supportAnsAt_eq_supportWhere]
      cases st with
      | fault => exact False.elim (hH.2.2.2.2.2 .fault hstA)
      | halt out c' =>
          simp only [supportWhere_pure, Set.mem_singleton_iff] at hRest; subst hRest
          exact ⟨out, c', rfl, (hH.2.2.2.2.2 (.halt out c') hstA).2.2.2.2⟩
      | next c' => exact ramRunWithin_post_of_haltsAt (hH.2.2.2.2.2 (.next c') hstA) hRest

theorem evalRAMPhase_post_of_haltsStepAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {res : List Bool × RAMSnapshot r}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansW memOK post snap bs)
    (hMem : res ∈ supportWhere (ShortAnsAt W ansW)
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs)) : post res.1 res.2 := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  unfold evalRAMPhase ramRunPhase at hMem; rw [hLoad] at hMem
  rcases (mem_supportWhere_bind _).mp hMem with ⟨o, ho, hRes⟩
  obtain ⟨out, c', rfl, hP⟩ := ramRunWithin_post_of_haltsAt hRun ho
  simp only [supportWhere_pure, Set.mem_singleton_iff] at hRes; subst hRes; exact hP

theorem stepFuel_bhGame_two_le_loc {S : Setup} {ℓ : ℕ} (w tStep f0 f1 nIO : ℕ)
    (gq : (BhGA S ℓ).Domain) (hlen : (BitCodec.encode gq).length ≤ nIO) :
    stepFuel w tStep [f0, f1] (bhGame S ℓ) gq ≤
      (if bhQueryKind gq = 1 then f1 else f0) + ramKindIO w nIO := by
  unfold stepFuel; refine (min_le_right _ _).trans ?_
  have hio : _root_.MainSecurity.runnerIOK * (((bhGame S ℓ).encQ gq).length / w + 1) ≤ ramKindIO w nIO :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hlen) 1)
  change ([f0, f1])[(bhQueryKind gq).val]?.getD tStep + _ ≤ _
  rcases hq : bhQueryKind gq with ⟨_ | ⟨_ | _⟩, hklt⟩
  · have hne : (⟨0, hklt⟩ : Fin 2) ≠ 1 := by intro h; cases h
    simpa [hne] using Nat.add_le_add_left hio f0
  · simpa using Nat.add_le_add_left hio f1
  · omega

theorem mem_gsupp_of_answersIn_loc {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp T'))
    (A : AnsPred I) (hA : AnswersIn impl A)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (v : α)
    (hv : v ∈ support (simulateQ impl oa)) : v ∈ gsupp I A oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv; subst hv; simp [gsupp]
  | query_bind q mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hv
      rcases hv with ⟨a, ha, hmx⟩; have hG := ih a hmx
      simp only [gsupp, Set.mem_ofPred_eq] at hG ⊢
      rcases q with u | ⟨g, x⟩
      · rw [run_simulateQ_ansGuard_inl]; exact (mem_support_bind_iff ..).mpr ⟨a, mem_support_query _ _, hG⟩
      · rw [run_simulateQ_ansGuard_inr]
        exact (mem_support_bind_iff ..).mpr ⟨a, mem_support_query _ _, by simpa [hA g x a ha] using hG⟩

theorem isRight_bound_of_bhTargetAdvPerInstanceBounded_loc {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hBh : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    B_A.IsQueryBoundP (fun q => q.isRight = true)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  have hSum : ∀ {P₁ P₂ : (unifSpec + BhG S ℓ).Domain → Prop} [DecidablePred P₁] [DecidablePred P₂]
      {n₁ n₂ : ℕ} (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      oa.IsQueryBoundP P₁ n₁ → oa.IsQueryBoundP P₂ n₂ →
      oa.IsQueryBoundP (fun q => P₁ q ∨ P₂ q) (n₁ + n₂) := by
    intro P₁ P₂ _ _ n₁ n₂ oa h1 h2
    induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
    | pure _ => simp
    | query_bind q mx ih =>
        rw [isQueryBoundP_query_bind_iff] at h1 h2 ⊢
        by_cases hp1 : P₁ q
        · have hn1 : 0 < n₁ := h1.1.resolve_left (not_not.mpr hp1)
          refine ⟨Or.inr (by omega), fun v => ?_⟩
          have h1v := h1.2 v; simp only [hp1, ↓reduceIte] at h1v
          have h2v := h2.2 v; simp only [Or.inl hp1, ↓reduceIte]
          by_cases hp2 : P₂ q <;> [simp only [hp2, ↓reduceIte] at h2v; simp only [hp2, ↓reduceIte] at h2v] <;>
            exact (ih v h1v h2v).mono (by omega)
        · by_cases hp2 : P₂ q
          · have hn2 : 0 < n₂ := h2.1.resolve_left (not_not.mpr hp2)
            refine ⟨Or.inr (by omega), fun v => ?_⟩
            have h1v := h1.2 v; simp only [hp1, ↓reduceIte] at h1v
            have h2v := h2.2 v; simp only [hp2, ↓reduceIte] at h2v
            simp only [Or.inr hp2, ↓reduceIte]; exact (ih v h1v h2v).mono (by omega)
          · refine ⟨Or.inl (fun h => h.elim hp1 hp2), fun v => ?_⟩
            have h1v := h1.2 v; simp only [hp1, ↓reduceIte] at h1v
            have h2v := h2.2 v; simp only [hp2, ↓reduceIte] at h2v
            simp only [show ¬ (P₁ q ∨ P₂ q) from fun h => h.elim hp1 hp2, ↓reduceIte]
            exact ih v h1v h2v
  have hMono : ∀ {P : (unifSpec + BhG S ℓ).Domain → Prop} [DecidablePred P]
      {n : ℕ} (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      (∀ q, q.isRight = true → P q) → oa.IsQueryBoundP P n →
      oa.IsQueryBoundP (fun q => q.isRight = true) n := by
    intro P _ n oa hImp h
    induction oa using OracleComp.inductionOn generalizing n with
    | pure _ => simp
    | query_bind q mx ih =>
        rw [isQueryBoundP_query_bind_iff] at h ⊢
        by_cases hr : q.isRight = true
        · have hp := hImp q hr
          refine ⟨Or.inr (h.1.resolve_left (not_not.mpr hp)), fun v => ?_⟩
          have hv := h.2 v; simp only [hp, ↓reduceIte] at hv; simp only [hr, ↓reduceIte]; exact ih v hv
        · refine ⟨Or.inl hr, fun v => ?_⟩
          have hv := h.2 v; simp only [hr]
          by_cases hp : P q <;> [simp only [hp, ↓reduceIte] at hv; simp only [hp, ↓reduceIte] at hv]
          · exact (ih v hv).mono (Nat.sub_le _ _)
          · exact ih v hv
  refine hMono B_A (fun q hq => ?_)
    (hSum B_A (hSum B_A hBh.2.2.2.1 hBh.2.2.2.2.2.2.1) hBh.2.2.2.2.2.2.2.1)
  rcases q with u | ((kq | cq) | sm)
  · simp at hq
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl

/-! ### Shared `HndlKindWrap` Load, Slice, PhaseOK, Arithmetic & `Coup` Helpers -/

theorem ramLoad_proj8_lift {r w : ℕ} (snap : RAMSnapshot (r + 8)) (bs : List Bool) (c₁ : RAMCfg r)
    (hL1 : ramLoad w (proj8 snap) bs = some c₁) :
    ∃ c₀ : RAMCfg (r + 8), ramLoad w snap bs = some c₀ ∧ CfgLiftRel 0 0 c₀ c₁ := by
  unfold ramLoad at hL1 ⊢; dsimp only at hL1 ⊢
  by_cases hFit : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1)
  · simp only [hFit] at hL1 ⊢; injection hL1 with hc1; subst hc1
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hFit] at hL1; cases hL1

theorem ramLoad_proj8_unlift {r w : ℕ} (snap : RAMSnapshot (r + 8)) (bs : List Bool)
    (c₀ : RAMCfg (r + 8)) (hL0 : ramLoad w snap bs = some c₀) :
    ∃ c₁ : RAMCfg r, ramLoad w (proj8 snap) bs = some c₁ ∧ CfgLiftRel 0 0 c₀ c₁ := by
  unfold ramLoad at hL0 ⊢; dsimp only at hL0 ⊢
  by_cases hFit : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1)
  · simp only [hFit] at hL0 ⊢; injection hL0 with hc0; subst hc0
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hFit] at hL0; cases hL0

theorem hndlKindWrap_slices {r w : ℕ} (p₀ : RAMProgram r) :
    (∀ k, (liftRegs8 p₀)[k + 0]? = (p₀[k]?).map (shiftLiftInstr8 0)) ∧
    (∀ k, (hndlKindPrologue (r := r) w ++ shiftLift8 44 p₀)[k + 44]? = (p₀[k]?).map (shiftLiftInstr8 44)) ∧
    (∀ j < 34, (hndlKindPrologue (r := r) w ++ shiftLift8 44 p₀)[10 + j]? =
      (revDhHandlerCode (r := r) w 443 11 10)[j]?) := by
  refine ⟨fun k => by simp [liftRegs8, shiftLift8], fun k => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_append_right (by rw [hndlKindPrologue_length]; omega),
      hndlKindPrologue_length, Nat.add_sub_cancel, shiftLift8, List.getElem?_map]
  · rw [List.getElem?_append_left (by rw [hndlKindPrologue_length]; omega)]
    unfold hndlKindPrologue
    have hL10 : ([RAMInstr.const s0 0, .load s1 s0, .const s2 12, .branch (.eq s1 s2) 5, .jump 44,
        .const s0 1, .load s3 s0, .const s2 884, .branch (.eq s3 s2) 10, .jump 44] :
        RAMProgram (r + 8)).length = 10 := rfl
    rw [List.getElem?_append_right (by rw [hL10]; omega), hL10, Nat.add_sub_cancel_left]

theorem hndlKind_nio_fits_and_mMax_lt (S : Setup) (ℓ qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let nIO := sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let mMax := max 1 (wordsFor w (11 + hndlKeyIndAnsChal S (keyIndReductionBudget S qStart b) .revealDhSecrets))
    Fits w (nIO + 2 ^ 20 + w) ∧ mMax < S_R := by
  intro nIO S_R mMax
  have hmt : 1024 * (nIO + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    have hmul : nIO + 1 ≤ (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1) * (nIO + 1) := by
      have := Nat.mul_le_mul_right (nIO + 1)
        (show 1 ≤ b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1 by omega)
      rwa [one_mul] at this
    have hrt : 1024 * ((b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1) * (nIO + 1)) ≤
        modelRAMTime S ℓ qep b qStart qs nIO := by
      dsimp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]; clear * -; omega
    clear * - hmul hrt; omega
  have hnIOGe : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; clear * -; omega
  have hW0 : 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1 < 2 ^ w := by
    have hLog := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1)
    have hW' := hW; unfold RAMWidthOK at hW'
    have hLogMono := Nat.log_mono_right (b := 2) (Nat.le_mul_of_pos_right
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1)
      (show 0 < w + 1 by omega))
    exact lt_of_lt_of_le hLog (Nat.pow_le_pow_right (by decide) (by dsimp only [nIO] at hLogMono ⊢; clear * - hW' hLogMono; omega))
  have hmMaxLtHB := (hndlKindStepSlack_bounds S ℓ qep b qStart n w hWin.1).2.1
  have hw192 := hWin.2
  refine ⟨lt_of_le_of_lt (by clear * - hmt hnIOGe hw192; omega) (lt_of_le_of_lt (Nat.le_succ _) hW0),
    lt_trans hmMaxLtHB (by dsimp only [S_R]; unfold compNatHB; clear * - hmt hnIOGe; omega)⟩

section PhaseOKHelpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)

private theorem hndlKind_phaseOK_init (qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    PhaseOK w RAMMacros.none (@sEnc _ _) qcs.A R_base.initP R_base.tInit
      (RAMSnapshot.empty numRegs) ((kindWire S ℓ Pt).cIn.encode ()) Rk.init (.cons () .nil) id
      (fun p q => (kindWire S ℓ Pt).cAIn.decodeOut p.1 = q.1 ∧ res.InvN qTot p.2 q.2) := by
  intro qDR qInst qTot Rk R_base
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hGen := gen_of_concreteOn_ops (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc e2eActiveTag Rk
    (mkExtOK ℓ w hWin twoOps) (mkSampOK S ℓ MP w hWin qcs.A) qcs.qc_ok
    (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n) hWin b qStart qs hW)
    (haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst) le_rfl hwB
  obtain ⟨⟨XI, hXI, bXI⟩, -, ⟨reqI, -⟩, ⟨fitsI, -⟩, _, dsInit, -⟩ := res.phases_sim
  exact phaseOK_of_genOKC (hGen.init hXI) res.rc.init reqI _ _ _ bXI _ _ dsInit fitsI

private theorem hndlKind_phaseOK_step (qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let MP_args := mpArgsOfBundle MP
    let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    ∀ m t snap s, m < qTot → (BitCodec.encode t).length ≤ nIO → res.InvN (m + 1) snap s →
      res.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc _ _) qcs.A R_base.handleP
        (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) t) snap ((kindWire S ℓ Pt).game.encQ t)
        Rk.handle (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (KindStepRelCanon S ℓ MP_args w (hwPos hWin) Rk t (res.InvN m)) := by
  intro nIO qDR qInst qTot MP_args Rk R_base m t snap s hm ht hI hR
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have genStepL := concreteCompileComp_okAtL_on (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (compKindSampCode S ℓ Pt MP_args w (hwPos hWin)) qcs.qc e2eActiveTag
    (mkExtOK ℓ w hWin twoOps) (mkSampOK S ℓ MP w hWin qcs.A) qcs.qc_ok le_rfl hwB res.xb_step
    (haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW).2.1
    (haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst).handle
  obtain ⟨-, -, ⟨_, reqS, _⟩, ⟨_, fitsS, _⟩, hfS, _, dsStep, _⟩ := res.phases_sim
  obtain ⟨hfle, hds⟩ := dsStep m t snap s ht hm hI hR
  exact phaseOKG_mono w RAMMacros.none (@sEnc _ _) qcs.A _ (hfle.trans (hfS t ht)) _ _ _ _ _ _
    (phaseOKG_of_genOKCF genStepL res.rc.step reqS snap ((kindWire S ℓ Pt).game.encQ t) _ _ le_rfl
      id _ hds (fitsS m t snap s ht hm hI hR))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem hndlKind_phaseOK_fin_gen (nIO qTot : ℕ) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 (compFullEMF ℓ Pt w extraTbl))
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hqc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 e2eActiveTag qc)
    (Rk : CostedReduction (atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (rc : RedCode) (f0 f1 : ℕ)
    (InvN : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop) (Reach : ℕ → Rk.σ.denote → Prop)
    (fS : (BhG S ℓ).Domain → ℕ) (XS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (hOps : RedOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk)
    (hU : RedQueriesIn e2eActiveTag Rk)
    (hSim : KindSimSpec S ℓ MP w nIO qTot (hwPos hWin) Rk extraTbl qc A rc f0 f1 InvN Reach fS XS) :
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc _ _) A R_base.finishP R_base.tFin snap
        ((kindWire S ℓ Pt).cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id
        (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o) := by
  intro E EC R_base m snap s bOut hm hI hR
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hGen := gen_of_concreteOn_ops E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    qc e2eActiveTag Rk hE_ok hsc_ok hqc_ok hOps hU le_rfl hwB
  obtain ⟨-, ⟨XF0, hXF0, bXF0⟩, ⟨_, _, reqF⟩, ⟨_, _, fitsF⟩, _, _, _, dsFin⟩ := hSim
  exact phaseOKG_of_genOKC (hGen.finish hXF0) rc.fin reqF snap ((kindWire S ℓ Pt).cAOut.encode bOut)
    (.cons s (.cons bOut .nil)) (bXF0 m snap s bOut hm hI hR) id
    (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o)
    (dsFin m snap s bOut hm hI hR) (fitsF m snap s bOut hm hI hR)

end PhaseOKHelpers

theorem hndlKind_phaseOK_from_sim {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let MP_args := mpArgsOfBundle MP
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MP_args hWin hLaw hPtW
    let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin) qcs res
    PhaseOK w RAMMacros.none (@sEnc _ _) qcs.A R_base.initP R_base.tInit
      (RAMSnapshot.empty numRegs) ((kindWire S ℓ Pt).cIn.encode ()) Rk.init (.cons () .nil) id
      (fun p q => (kindWire S ℓ Pt).cAIn.decodeOut p.1 = q.1 ∧ res.InvN qTot p.2 q.2) ∧
    (∀ m t snap s, m < qTot → (BitCodec.encode t).length ≤ nIO → res.InvN (m + 1) snap s →
      res.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc _ _) qcs.A R_base.handleP
        (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) t) snap ((kindWire S ℓ Pt).game.encQ t)
        Rk.handle (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (KindStepRelCanon S ℓ MP_args w (hwPos hWin) Rk t (res.InvN m))) ∧
    (∀ m snap s bOut, m ≤ qTot → res.InvN m snap s → res.Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc _ _) qcs.A R_base.finishP R_base.tFin snap
        ((kindWire S ℓ Pt).cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id
        (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o)) :=
  ⟨hndlKind_phaseOK_init S ℓ MP w hWin qep n b qStart qs _ _ hW res,
   hndlKind_phaseOK_step S ℓ MP w hWin qep n b qStart qs _ _ hW res,
   hndlKind_phaseOK_fin_gen S ℓ MP w hWin (sessionIOBound ℓ qep n) _
     (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)) _ _ (mkExtOK ℓ w hWin _) (mkSampOK S ℓ MP w hWin _)
     (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).qc_ok
     _ res.rc res.f0 res.f1 res.InvN res.Reach res.fS res.XS
     (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n) hWin b qStart qs hW)
     (haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart _ _) res.phases_sim⟩

theorem optionT_lift_bind {ι : Type} {sp : OracleSpec ι} {α β : Type}
    (m : OracleComp sp α) (f : α → OracleComp sp β) :
    (OptionT.lift m >>= fun a => OptionT.lift (f a)) = OptionT.lift (m >>= f) := by
  apply OptionT.ext; simp [OptionT.run_bind, OptionT.run_lift, Option.elimM, Option.elim]

theorem simulateQ_liftImpl {ι₁ ι₂ : Type} {sp₁ : OracleSpec ι₁} {sp₂ : OracleSpec ι₂} {α : Type}
    (impl : QueryImpl sp₁ (OracleComp sp₂)) (oa : OracleComp sp₁ α) :
    simulateQ (liftImpl impl) oa = OptionT.lift (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t mx ih =>
      apply OptionT.ext; rw [simulateQ_query_bind, simulateQ_query_bind]
      change (OptionT.lift (impl t) >>= fun a => simulateQ (liftImpl impl) (mx a)).run =
        (OptionT.lift (impl t >>= fun a => simulateQ impl (mx a))).run
      simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, Option.elim, bind_assoc, pure_bind]
      exact bind_congr fun a => by simpa [OptionT.run_lift] using congrArg OptionT.run (ih a)

theorem coup_lift_sim {ι₁ ι₂ : Type} {sp₁ : OracleSpec ι₁} {sp₂ : OracleSpec ι₂}
    (sim : QueryImpl sp₁ (OracleComp sp₂))
    {α β : Type} {R : α → β → Prop} {m₁ : OracleComp sp₁ α} {m₂ : OracleComp sp₁ β}
    (hC : Coup R (OptionT.lift m₁) (OptionT.lift m₂)) :
    Coup R (OptionT.lift (simulateQ sim m₁)) (OptionT.lift (simulateQ sim m₂)) := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  have hSupp : ∀ {γ : Type} (c : OracleComp sp₁ γ) (x : γ), x ∈ support (simulateQ sim c) → x ∈ support c := by
    intro γ c; induction c using OracleComp.inductionOn with
    | pure _ => intro _ hx; simpa using hx
    | query_bind _ _ ih =>
        intro x hx; simp only [simulateQ_query_bind, mem_support_bind_iff] at hx ⊢
        rcases hx with ⟨a, _, hx⟩; exact ⟨a, by rw [support_query]; trivial, ih a x hx⟩
  refine ⟨OptionT.mk (simulateQ sim J.run), ?_, ?_, fun p hp => hJR p (hSupp J.run (some p) hp)⟩
  · apply OptionT.ext; have h1 := congrArg OptionT.run hJ1
    simp only [OptionT.run_map, OptionT.run_lift] at h1 ⊢
    rw [map_eq_bind_pure_comp] at h1 ⊢
    simpa only [OptionT.run_mk, simulateQ_bind, simulateQ_pure, Function.comp_def] using congrArg (simulateQ sim) h1
  · apply OptionT.ext; have h2 := congrArg OptionT.run hJ2
    simp only [OptionT.run_map, OptionT.run_lift] at h2 ⊢
    rw [map_eq_bind_pure_comp] at h2 ⊢
    simpa only [OptionT.run_mk, simulateQ_bind, simulateQ_pure, Function.comp_def] using congrArg (simulateQ sim) h2

theorem coup_noBad {ι : Type} {sp : OracleSpec ι} (P : sp.Domain → Prop) [DecidablePred P]
    {α β : Type} {R : α → β → Prop} {m₁ : OracleComp sp α} {m₂ : OracleComp sp β}
    (hC : Coup R (OptionT.lift m₁) (OptionT.lift m₂)) (hNB1 : m₁.IsQueryBoundP P 0) :
    m₂.IsQueryBoundP P 0 := by
  obtain ⟨J, hJ1, hJ2, _⟩ := hC
  have h1 := congrArg OptionT.run hJ1; have h2 := congrArg OptionT.run hJ2
  simp only [OptionT.run_map, OptionT.run_lift] at h1 h2
  rw [map_eq_bind_pure_comp] at h1 h2
  have hIff : ∀ {γ δ : Type} (f : γ → δ) (oa : OracleComp sp γ),
      (oa >>= fun x => pure (f x)).IsQueryBoundP P 0 ↔ oa.IsQueryBoundP P 0 := fun f oa => by
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind t _ ih =>
        simp only [bind_assoc, isQueryBoundP_query_bind_iff,
          show (if P t then (0 : ℕ) - 1 else 0) = 0 by split <;> rfl]
        exact and_congr_right fun _ => forall_congr' fun a => ih a
  have hJ_nb : J.run.IsQueryBoundP P 0 := by
    rw [← hIff (Option.map Prod.fst) J.run]
    change (J.run >>= pure ∘ Option.map Prod.fst).IsQueryBoundP P 0
    rw [h1, hIff]; exact hNB1
  rw [← hIff some m₂, ← h2]
  change (J.run >>= fun x => pure (Option.map Prod.snd x)).IsQueryBoundP P 0
  rwa [hIff]

theorem coup_mapL {ι : Type} {sp : OracleSpec ι} {α α' β : Type} {R : α → β → Prop}
    {R' : α' → β → Prop} (f : α → α') {m₁ : OracleComp sp α} {m₂ : OracleComp sp β}
    (hC : Coup R (OptionT.lift m₁) (OptionT.lift m₂))
    (hImp : ∀ a b, R a b → a ∈ support m₁ → b ∈ support m₂ → R' (f a) b) :
    Coup R' (OptionT.lift (f <$> m₁)) (OptionT.lift m₂) := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  refine ⟨(fun q => (f q.1, q.2)) <$> J, ?_, ?_, ?_⟩
  · apply OptionT.ext; have h1 := congrArg OptionT.run hJ1
    simp only [OptionT.run_map, OptionT.run_lift] at h1 ⊢; rw [Functor.map_map]
    rw [show (fun a => Option.map Prod.fst (Option.map (fun q : α × β => (f q.1, q.2)) a)) =
      (fun a => Option.map f (Option.map Prod.fst a)) by funext o; cases o <;> rfl,
      ← Functor.map_map, h1]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Option.map_some]
  · apply OptionT.ext; have h2 := congrArg OptionT.run hJ2
    simp only [OptionT.run_map, OptionT.run_lift] at h2 ⊢; rw [Functor.map_map]
    rw [show (fun a => Option.map Prod.snd (Option.map (fun q : α × β => (f q.1, q.2)) a)) =
      Option.map Prod.snd by funext o; cases o <;> rfl, h2]
  · intro p hp; simp only [OptionT.run_map, support_map, Set.mem_image] at hp
    rcases hp with ⟨o, ho, hEq⟩; cases o with
    | none => cases hEq
    | some q =>
        injection hEq with hq; subst hq
        have hMem1 : q.1 ∈ support m₁ := by
          have h1 := congrArg OptionT.run hJ1; simp only [OptionT.run_map, OptionT.run_lift] at h1
          have hin : some q.1 ∈ support (Option.map Prod.fst <$> J.run) := by
            rw [support_map]; exact ⟨some q, ho, rfl⟩
          rw [h1, mem_support_bind_iff] at hin
          rcases hin with ⟨x, hx, hxEq⟩; simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hxEq
          rwa [hxEq]
        have hMem2 : q.2 ∈ support m₂ := by
          have h2 := congrArg OptionT.run hJ2; simp only [OptionT.run_map, OptionT.run_lift] at h2
          have hin : some q.2 ∈ support (Option.map Prod.snd <$> J.run) := by
            rw [support_map]; exact ⟨some q, ho, rfl⟩
          rw [h2, mem_support_bind_iff] at hin
          rcases hin with ⟨x, hx, hxEq⟩; simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hxEq
          rwa [hxEq]
        exact hImp q.1 q.2 (hJR q ho) hMem1 hMem2

theorem coup_eq_liftBool {ι : Type} {sp : OracleSpec ι} {m₁ m₂ : OracleComp sp Bool}
    (hC : Coup (· = ·) (OptionT.lift m₁) (OptionT.lift m₂)) : m₁ = m₂ := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  have h1 := congrArg OptionT.run hJ1; have h2 := congrArg OptionT.run hJ2
  simp only [OptionT.run_map, OptionT.run_lift] at h1 h2
  have hSame : Option.map Prod.fst <$> J.run = Option.map Prod.snd <$> J.run := by
    simp only [map_eq_bind_pure_comp]
    exact bind_congr_of_forall_mem_support _ fun o ho => by cases o with | none => rfl | some p => simp [hJR p ho]
  have hGet := congrArg (fun c => c >>= fun o : Option Bool => pure (o.getD false))
    (h1.symm.trans (hSame.trans h2))
  simpa only [bind_assoc, pure_bind, Option.getD_some, bind_pure] using hGet

theorem castKi_restrict {S : Setup} {ans₁ ans₂ : KeyIndQuery S → ℕ}
    (hEq : ∀ kq, kq ≠ .revealDhSecrets → ans₁ kq = ans₂ kq)
    (hNone : ShortAnsAt (keyIndSpec S) ans₁ .revealDhSecrets KeyIndResponse.noneResp) :
    let spec1 := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ans₁
    let spec2 := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ans₂
    ∃ castKi : QueryImpl spec1 (OracleComp spec2),
      ∀ {γ : Type} (c : OracleComp (unifSpec + keyIndSpec S) γ),
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ans₁) c).IsQueryBoundP
          (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 →
        simulateQ castKi (simulateQ (restrictAnsAt (spec := keyIndSpec S) ans₁) c) =
          simulateQ (restrictAnsAt (spec := keyIndSpec S) ans₂) c := by
  intro spec1 spec2
  let castKi : QueryImpl spec1 (OracleComp spec2)
    | .inl u => query (spec := spec2) (.inl u)
    | .inr kq =>
        if h : kq = .revealDhSecrets then
          pure ⟨KeyIndResponse.noneResp, h ▸ hNone⟩
        else
          query (spec := spec2) (.inr kq) >>= fun x =>
            pure ⟨x.1, by unfold ShortAnsAt at *; rw [hEq kq h]; exact x.2⟩
  refine ⟨castKi, fun {γ} c => ?_⟩
  induction c using OracleComp.inductionOn with
  | pure _ => intro _; simp
  | query_bind t mx ih =>
      intro hNB
      rcases t with u | kq
      · have hL : ∀ ans : KeyIndQuery S → ℕ,
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ans)
              (liftM ((unifSpec + keyIndSpec S).query (.inl u)) >>= mx) =
            (liftM ((unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ans).query (.inl u)) :
                OracleComp _ _) >>=
              fun v => simulateQ (restrictAnsAt (spec := keyIndSpec S) ans) (mx v) := fun _ => by
          rw [simulateQ_query_bind]; rfl
        rw [hL ans₁, hL ans₂]; rw [hL ans₁] at hNB
        rw [simulateQ_query_bind]
        change (liftM (spec2.query (.inl u)) : OracleComp spec2 _) >>= _ = _
        refine bind_congr fun v => ih v ?_
        have hq := (isQueryBoundP_query_bind_iff _ _ _ _).mp hNB
        simpa [HndlKindBase.badSumPred] using hq.2 v
      · have hR : ∀ ans : KeyIndQuery S → ℕ,
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ans)
              (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) >>= mx) =
            (liftM ((unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ans).query (.inr kq)) :
                OracleComp _ _) >>=
              fun a => simulateQ (restrictAnsAt (spec := keyIndSpec S) ans) (mx a.1) := fun _ => by
          rw [simulateQ_query_bind]; simp [restrictAnsAt, bind_map_left]
        rw [hR ans₁, hR ans₂]; rw [hR ans₁] at hNB
        have hq1 := (isQueryBoundP_query_bind_iff _ _ _ _).mp hNB
        have hNotRev : kq ≠ .revealDhSecrets := by
          rcases hq1.1 with hF | hPos
          · exact fun hb => hF (by simp [HndlKindBase.badSumPred, hb])
          · omega
        rw [simulateQ_query_bind]
        change (castKi (.inr kq)) >>=
          (fun u => simulateQ castKi (simulateQ (restrictAnsAt (spec := keyIndSpec S) ans₁) (mx u.1))) = _
        dsimp only [castKi]; simp only [hNotRev, ↓reduceDIte, bind_assoc, pure_bind]
        refine bind_congr fun a => ih a.1 ?_
        have ha1 : ShortAnsAt (keyIndSpec S) ans₁ kq a.1 := by
          unfold ShortAnsAt at *; rw [hEq kq hNotRev]; exact a.2
        simpa [HndlKindBase.badSumPred, hNotRev] using hq1.2 ⟨a.1, ha1⟩

end PrologueAndChain

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase
