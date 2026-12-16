/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import bhHndlPrefixRedWithSessionTracked, SmFsGuarded, guardPostCorrCli appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses -- proof-setup: allow-public-import SessHndlMultiWireRedsInClasses, sessHndlMPrimAdvClasses, evalSessHndlMPrimInSecs, sessionHndlScalarBoundMW appear in public signatures
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import kemFailCoreTracker appears in public signatures
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import gameRTrackHalted, sampledSessionPqrOf appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in public signatures
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.Hndl.CompCli.ZeroDdhSession
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlAdapterEq
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.BankedSessionChain
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Session.SessChainGuardBridge
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.TightAdviceAll
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256
import ProofLib.Solvers

/-!
# Unconditional Flat Bank-`0..3` HNDL Multi-Session Word-RAM Lifting (`MultiSessLift`)

Closes Seam 2 (`Computational/Proofs/Hndl/Glue/Headline.lean:89–95`) unconditionally for every
`(T_A, D_A)`-bounded native Word-RAM CLI adversary `A`, every session slot `k < qStart`, and
both challenge polarities `flip : Bool`, producing zero-DDH multi-wire session bounds at
`D_sessH = ramLinkFactor * D_A + 2 ^ 33` (`1 GiB`).
-/

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.MultiSessLift

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames.LibsignalSession (GhostState IdentityKey)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.LibsignalSpqrV1 (spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  SessAdv UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc
  configRefuseEarlyBobCorr keyIndReductionBudget modelPrims paramsIdsWithSpqr sessionSchemeFixedSpk
  stageOneAsProbComp v1SessionRedsHaltedRaw)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle SessGA
  cliAdapterStepCostMin cliAddrBudget cliModelPrimsA cliSessMPrimCap cliTimeAdapted cliTimeKi
  cliTimeSess cliWireMin modelAddrBudget modelAdvKMPrimCap modelSessMPrimCap modelStepCostMin
  modelTimeKi mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound sessionPrimCap
  sessionTimeH simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs PrefixCtx adapterWire
  modelRAMTime modelRAMTimeByKind prefixWire sessionWireMin)
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAns
  LawfulBitCodec OracleRAMTransducer RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow
  ShortAnsAt TwoStageRAMTransducer ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM
  evalRAMPhase linkOverhead packBits ramCanonQueriesWhere ramInstrPreCost ramLinkFactor ramLoad
  ramProgramBits ramQueryIOK ramQueryPreOK ramRunHaltsAt ramRunPhase ramStep ramStepWithin
  ramTime0 ramTimeK restrictAnsAt runRAMHandleLoop specAnsAt stepFuel supportAnsAt unpackWords
  wordsFor writeWords)
open _root_.MainSecurity.RAMBound (ramTime)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.Hndl.CompCli.Defs (SmFsGuarded bhHndlPrefixRedWithSessionTracked
  guardPostCorrCli guardPostCorrCliStep guardPostCorrSm guardPostCorrSmStep
  pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (
  cliGameAdversaryPerInstanceBounded_guardPostCorrCli)
open Computational.Proofs.Hndl.CompCli.ZeroDdhSession (makesAtMostQueries_guardPostCorrSm
  smFsGuarded_guardPostCorrSm)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlAdapterEq (
  targetFsGuarded_cliDslBA_hop1_guardPostCorrCli)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base (hndlHop1BaseResidual)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget
  hndlBhAnsBudget_le_sessionGameAnsBound hndlBhGoodAns hndlCliWireBound hndlCliWireBound_ge_self
  hndlHop1StepMax hndlHop1Transducer hndlHop1_flatStage1_bundle shortAnsNonemptyAt_hndlBh)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile (hndlPrefixCompiledPack_closed)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard (RAMDataFits)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec (SmFsGuardedShort
  eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort smFsGuardedShort_bind smFsGuardedShort_mono
  smFsGuardedShort_pure)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg (
  hndlPrefixWrapDelta hndlPrefixWrapTransducer hndlPrefixWrap_handlePost_smFsGuardedShort
  hndlPrefixWrap_noAbortPred hndlPrefixWrap_spec_parts hndlPrefixWrap_static_bounds
  hndlWrapInvDone hndlWrapInvFin hndlWrapInvPaused hndlWrapInvPost hndlWrapInvPre
  liftRegs8_phaseHaltsFlat_s7_ramDataFits proj12 ramPhaseHaltsStepAt_with_memOK)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup (
  hndlPrefixWrap_kernel_coupling_closed)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (proj8 s7)
open Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses (SessHndlMultiWireRedsInClasses
  boolBias_gameRTrackHalted_hndl_mw_le_scalar evalSessHndlMPrimInSecs sessHndlMPrimAdvClasses
  sessHndlMultiWirePrimitiveBounds_mprim sessHndlMultiWireRedsInClasses_of_sessMixMapsInPreds_clamped
  sessionHndlScalarBoundMW)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_base_fiber_prob_le x25519Dh_commutes x25519Dh_kerUniform x25519Dh_zero
  x25519EncT_ne_dummyKey x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses (
  encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded
  mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_comp_of_addrBudget
  cliRAMWidthOK_model_of_addrBudget cliRAMWidthOK_sess_of_addrBudget lawful_x25519Pt
  realSessionGroupAndKemOK x25519Pt_encode_le_512 x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (cliAddrBudget_lt_bank_and_ramWidthOK
  lawful_bhCliGA_domain)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsPred eqOnAnsPred
  modelTimeKi_le_comp_part restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (
  shortAnsNonemptyAt_mprim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose (flatPrefixQBufOK1)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessHonestAns
  deq_bind_of_joint sessMPrimLeafPredsEqOn_closedW sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (liftRegs4_phaseHaltsFlat_and_canon
  wrapHaltCapConst_phaseHaltsFlat_and_honest)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly (flatSessChainGlue
  flatSessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli (flatCliSessGlue
  flatCliSession_baseEnv_on flatCliSession_honest_coupling_pred)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK
  flatCliProlLen flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliProlSubGlue
  flatCliStage2AdvLoop flatCliStage2Comp flatCliStage2FinRun flatCliStage2R1Run flatCliStage2R2Fin
  flatCliStage2Raw flatCliSubLen flatCliSubQRetOff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  FlatCliR1WireOK FlatCliSpec RemDecN flatCliAdvQCost flatCliDispR1 flatCliDispR2
  flatCliPrimStepCost2 flatCliR1G1StepCost flatCliRemTime flatCliResumeOverhead flatCliSessStepCost
  flatCliStage1Fixed flatCliTotalTime flatR1QBufOK remDecN_pos remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  flatRShift ramRunHaltsFlat relocCallUnit2ALen_le_linear)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (RAMKindBudgetAt
  advUnitLenF_le flatR2QBufOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (
  allGameQueriesShortWhere_of_ramCanon_true allGameQueriesShortWhere_ramStepWithin_nonquery
  ramStepWithin_nonquery_support support_evalRAMPhase_of_haltsFlat)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (bhGA_encode_pos
  flatModelWireOK_prefixWire gameRTrackHalted_deq_of_bothHonest isQueryBoundP_restrictAnsAt_of_qb
  lawful_bhGA_domain mprimFit_of_wExec_and_widthOK post_of_stepAt_evalRAMPhase
  ramKindBudgetAt_of_evalOracleRAM_qb ramPhaseCanonQueriesWhere_mono ramPhaseHaltsStepAt_mono_S_mem
  ramProgramBits_ge_six_mul_len ramWidthOK_lt_two_pow ramWidthOK_mono
  sessHonestAns_imp_short sessMixMapsPurePreds_mono_D)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (
  eqOnAnsPred_of_eqOnAnsAt flatAbortLongQueries hybImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (capInrChal isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt supportAnsAt_nonempty
  unpackWords_length wordsFor_mono)
open Computational.Proofs.WordRAM.Link.TransducerCompose (advQuerySitesAux_len_le
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff simPrimAdv)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advQuerySitesAux ramCanonQueriesAt_at_query)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (sessionChainGeom_of_widthOK
  sessionChainSlotWords)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll (
  dynSessionRAMRedsTight_phaseSpecs_closed_ans)
open Computational.Proofs.WordRAM.Session.DynSessionLinkClosed (
  exists_tightSessionRAMLinkWAbs_slotProps)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (
  dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybImpl hybS0CapBudget
  liftMPrimToHybS0 shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (compressAdvProg_spec
  compressRAMProgram compressedRegs compressedRegs_le_four_mul
  sessionRedsPhaseSpecs_to_allCapBudget)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (shortAnsNonemptyAt_sessGA)
open Computational.Proofs.WordRAM.Session.TightAdviceAll (dynSessionFlatRelocCaps_tight33
  dynSessionFlatRelocCaps_tight33_maxPathReloc_le)

/-! ## §1. Stage-1 Flat Helpers & `guardPostCorrSm` / `SmFsGuardedShort` Preservation Lemmas -/

section Helpers

private theorem bhCliGA_encode_pos (S : Setup) (ℓ : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    0 < (BitCodec.encode gq).length := by
  rcases gq with a | b
  · change 0 < (false :: BitCodec.encode a).length; simp
  · change 0 < (true :: BitCodec.encode b).length; simp

private theorem flatCliR1WireOK_adapterWire (S : Setup) (ℓ : ℕ) :
    FlatCliR1WireOK (adapterWire S ℓ) where
  hInEnc := rfl; hAInDec _ := rfl; hAOutEnc _ := rfl
  hAOutDef := rfl; hOutDec _ := rfl; hGameEnc _ := rfl

private theorem bind_eq_of_mem_support {ι : Type} {W : OracleSpec.{0, 0} ι} {α β : Type}
    (c : OracleComp W α) (f₁ f₂ : α → OracleComp W β)
    (hEq : ∀ x ∈ support c, f₁ x = f₂ x) : (c >>= f₁) = (c >>= f₂) := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [hEq a (by simp)]
  | query_bind t k ih =>
      simp only [bind_assoc]; congr 1; funext u
      exact ih u fun x hx => hEq x ((mem_support_bind_iff _ _ _).2 ⟨u, by simp, hx⟩)

private theorem mem_support_restrictAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansW : spec.Domain → ℕ} {q : spec.Domain} {a : spec.Range q}
    (ha : ShortAnsAt spec ansW q a) :
    a ∈ support (restrictAnsAt (spec := spec) ansW (.inr q)) := by
  simp only [restrictAnsAt, support_map, Set.mem_image]
  exact ⟨⟨a, ha⟩, by simp, rfl⟩

private theorem mem_supportAnsAt_query_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansW : spec.Domain → ℕ} {α : Type} {q : spec.Domain}
    {k : spec.Range q → OracleComp (unifSpec + spec) α} {a : spec.Range q} {x : α}
    (ha : ShortAnsAt spec ansW q a) (hx : x ∈ supportAnsAt (spec := spec) ansW (k a)) :
    x ∈ supportAnsAt (spec := spec) ansW
      (liftM ((unifSpec + spec).query (.inr q)) >>= k) := by
  unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
  exact ⟨a, mem_support_restrictAnsAt ha, hx⟩

private theorem ramPhaseCanonQueriesWhere_of_zeroQ {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S_mem : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (qBufOK : ℕ → List Bool → Prop) {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt W w p T 0 S_mem ansW memOK post snap bs) :
    RAMPhaseCanonQueriesWhere W w qBufOK p T ansW snap bs := by
  suffices hRun : ∀ fuel c, ramRunHaltsAt W w p T 0 S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere W w qBufOK p T ansW fuel c by
    intro c₀ hLoad; obtain ⟨c₀', hLoad', hR⟩ := h
    rw [hLoad] at hLoad'; cases Option.some.inj hLoad'; exact hRun T c₀ hR
  intro fuel
  induction fuel with
  | zero => exact fun _ h => False.elim h
  | succ fuel ih =>
      rintro c ⟨_, _, _, _, hPre, hNext⟩
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some instr =>
            cases instr with
            | query _ _ _ _ => unfold ramQueryPreOK at hPre; rw [hpc] at hPre; omega
            | _ => trivial
      · have hN := hNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt _ _ => trivial
        | next c' => exact ih c' hN

private theorem ramStepWithin_next_info {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {c c' : RAMCfg r}
    (hst : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T p c)) :
    match p[c.pc]? with
    | none => False
    | some (.query _ len _ _) =>
        c.time + 1 + wordsFor w (c.data.regs len) ≤ T ∧ c'.queries = c.queries + 1
    | some _ => c'.queries = c.queries := by
  unfold ramStepWithin ramStep supportAnsAt at hst
  cases hpc : p[c.pc]? with
  | none => rw [hpc] at hst; simp at hst
  | some instr =>
      rw [hpc] at hst; dsimp only at hst
      by_cases hT : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
      · simp only [hT, ↓reduceIte, simulateQ_bind, mem_support_bind_iff] at hst
        obtain ⟨s0, hs0, hs1⟩ := hst
        have hEq : s0 = .next c' := by
          cases s0 <;> dsimp only at hs1 <;> (try split_ifs at hs1) <;>
            (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs1; try cases hs1; try rfl)
        subst hEq
        have hP : ∀ {x y : RAMStep r},
            x ∈ support (simulateQ (restrictAnsAt (spec := W) ansW) (pure y)) → x = y := fun h => by
          simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using h
        cases instr with
        | const _ _ | copy _ _ | jump _ | load _ _ | store _ _ | halt _ _ | bin _ _ _ _ =>
            dsimp only at hs0; try split_ifs at hs0
            all_goals (cases hP hs0; try rfl)
        | branch cnd _ =>
            cases cnd <;> dsimp only at hs0 <;> (try split_ifs at hs0) <;> (cases hP hs0; try rfl)
        | rand _ _ =>
            rw [simulateQ_bind, mem_support_bind_iff] at hs0
            obtain ⟨_, _, hy⟩ := hs0; split_ifs at hy <;> (cases hP hy; try rfl)
        | «macro» _ _ _ _ _ =>
            unfold RAMMacros.none at hs0; dsimp only at hs0
            split_ifs at hs0 <;> (try simp only [pure_bind] at hs0) <;> cases hP hs0
        | query ptr len outR outLen =>
            refine ⟨by unfold ramInstrPreCost at hT; dsimp only at hT; omega, ?_⟩
            by_cases hFitsQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
            · simp only [hFitsQ, ↓reduceIte] at hs0
              cases hDec : BitCodec.decode (α := W.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none => rw [hDec] at hs0; cases hP hs0
              | some _ =>
                  rw [hDec, simulateQ_bind, mem_support_bind_iff] at hs0
                  obtain ⟨_, _, hy⟩ := hs0; split_ifs at hy <;> (cases hP hy; try rfl)
            · simp only [hFitsQ, ↓reduceIte] at hs0; cases hP hs0
      · simp only [hT, ↓reduceIte] at hst; simp at hst

private theorem ramPhaseHaltsFlat_of_stepAt_inrOnly {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r w T Q S_mem : ℕ} {p : RAMProgram r}
    {ansW : (MPrimGA ℓ Pt + G₁).Domain → ℕ} {memOK : Finset ℕ → Prop}
    {qBufOK : ℕ → List Bool → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {postFlat : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hQLeT : Q ≤ T) (hMem : ∀ s, memOK s → ∀ a ∈ s, a < bankSz w)
    (hInrOnly : ∀ rawLen qbs, qBufOK rawLen qbs →
      ∃ g1q : G₁.Domain, qbs = BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain))
    (hPost : ∀ out snap' tU qG, tU ≤ T → qG ≤ Q → post out snap' →
      postFlat out snap' tU 0 qG 0)
    (hStep : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G₁) w p T Q S_mem ansW memOK post snap bs)
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p T ansW snap bs) :
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + G₁) w p T T (bankSz w) ansW
      (fun s => ∀ a ∈ s, a < bankSz w) postFlat snap bs := by
  suffices hRun : ∀ fuel qG c, qG = c.queries →
      ramRunHaltsAt (MPrimGA ℓ Pt + G₁) w p T Q S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p T ansW fuel c →
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p T T (bankSz w) ansW
        (fun s => ∀ a ∈ s, a < bankSz w) postFlat fuel 0 qG 0 c by
    obtain ⟨c₀, hLoad, hR⟩ := hStep
    have hQ0 : c₀.queries = 0 := by
      unfold ramLoad at hLoad; dsimp only at hLoad
      split_ifs at hLoad
      exact (congrArg RAMCfg.queries (Option.some.inj hLoad)).symm
    exact ⟨c₀, hLoad, hRun T 0 c₀ hQ0.symm hR (hCan c₀ hLoad)⟩
  have hCard : ∀ s : Finset ℕ, memOK s → s.card ≤ bankSz w := fun s hs =>
    (Finset.card_le_card (fun a ha => Finset.mem_range.mpr (hMem s hs a ha))).trans (by simp)
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ hStep _ => False.elim hStep
  | succ fuel ih =>
      rintro qG c hqG ⟨hT, hQ, _, hM, hPre, hNext⟩ ⟨hCanPre, hCanNext⟩
      refine ⟨hT, hQ.trans hQLeT, hCard _ hM, hMem _ hM, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK at hPre ⊢
        cases hpc : p[c.pc]? with
        | none => trivial
        | some instr =>
            rw [hpc] at hPre
            cases instr with
            | query _ _ _ _ => exact ⟨hPre.1.trans hQLeT, hCard _ hPre.2.2, hMem _ hPre.2.2⟩
            | _ => trivial
      · have hN := hNext st hst; have hCN := hCanNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt out c' =>
            exact ⟨hN.1, hN.2.1.trans hQLeT, hCard _ hN.2.2.2.1, hMem _ hN.2.2.2.1,
              hPost out ⟨c'.data, c'.touched⟩ c'.time qG hN.1 (hqG ▸ hQ) hN.2.2.2.2⟩
        | next c' =>
            have hInfo := ramStepWithin_next_info hst
            cases hpc : p[c.pc]? with
            | none => rw [hpc] at hInfo; exact False.elim hInfo
            | some instr =>
                rw [hpc] at hInfo
                cases instr with
                | query ptr len _ _ =>
                    rw [hpc] at hCanPre
                    obtain ⟨g1q, hQbs⟩ := hInrOnly _ _ (hCanPre hInfo.1)
                    have hIsP : ((unpackWords w c.data.mem (c.data.regs ptr)
                        (c.data.regs len)).head? == some false) = false := by rw [hQbs]; rfl
                    dsimp only; simp only [hIsP, Bool.not_false, Bool.and_true, ↓reduceIte]
                    exact ih (qG + 1) c' (by omega) hN hCN
                | _ =>
                    dsimp only; simp only [Bool.false_and]
                    exact ih qG c' (by omega) hN hCN

private theorem remDecN_zero_eq {K : ℕ} {P : Fin K → Prop} {r r' : Fin K → ℕ}
    (h : RemDecN P 0 r r') : r' = r := by cases h; rfl

private theorem remDecN_one_eq {K : ℕ} {P : Fin K → Prop} {k₀ : Fin K}
    (hP : ∀ k, P k → k = k₀) {r r' : Fin K → ℕ} (h : RemDecN P 1 r r') :
    r' = Function.update r k₀ (r k₀ - 1) := by
  cases h with | succ k hk _ h0 => cases remDecN_zero_eq h0; cases hP k hk; rfl

private noncomputable def runR1HandleRes {S : Setup} {ℓ nAns : ℕ} (w : ℕ)
    (MP : ModelPrimBundle ℓ X25519Pt) (R₁ : OracleRAMTransducer)
    (P_bh : (q : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range q → Prop)
    (oa_res : OracleComp (unifSpec + specAnsAt (BhCliGA S ℓ) (fun _ => nAns)) Bool)
    (fuel : ℕ) (snap : RAMSnapshot R₁.r) :
    OracleComp (unifSpec + specAnsPred (BhGA S ℓ) P_bh) (Bool × RAMSnapshot R₁.r) :=
  OracleComp.construct (fun b _ s => pure (b, s))
    (fun q _ r f s =>
      match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + specAnsPred (BhGA S ℓ) P_bh) (.inl u) :
          OracleComp (unifSpec + specAnsPred (BhGA S ℓ) P_bh) _) >>= fun v => r v f s
      | .inr gq =>
          match f with
          | 0 => pure (false, s)
          | f' + 1 =>
              simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
                (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
                  (evalRAMPhase w RAMMacros.none R₁.handleP
                    (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) s (BitCodec.encode gq))) >>= fun pr =>
                let ans := (adapterWire S ℓ).game.decR gq pr.1
                @dite _ (ShortAnsAt (BhCliGA S ℓ) (fun _ => nAns) gq ans) (Classical.propDecidable _)
                  (fun hSh => r ⟨ans, hSh⟩ f' pr.2) (fun _ => pure (false, pr.2)))
    oa_res fuel snap

private def AdvCliBoundedRes {S : Setup} {ℓ : ℕ} (n nAns : ℕ)
    (oa_res : OracleComp (unifSpec + specAnsAt (BhCliGA S ℓ) (fun _ => nAns)) Bool)
    (fuel : ℕ) (rem : Fin 2 → ℕ) : Prop :=
  OracleComp.construct (fun _ _ _ => True)
    (fun q _ r f rm =>
      match q with
      | .inl _ => ∀ u, r u f rm
      | .inr gq => 0 < f ∧ (BitCodec.encode gq).length ≤ n ∧ 0 < rm (bhQueryKind gq) ∧
          ∀ a, r a (f - 1) (Function.update rm (bhQueryKind gq) (rm (bhQueryKind gq) - 1)))
    oa_res fuel rem

private theorem advCliBoundedRes_of_counts {S : Setup} {ℓ : ℕ} (n nAns : ℕ)
    (oa : OracleComp (unifSpec + BhCliGA S ℓ) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ)
    (hTot : IsQueryBoundP oa (fun q => (match q with | .inl _ => false | .inr _ => true) = true) fuel)
    (hKind : ∀ k : Fin 2, IsQueryBoundP oa
      (fun q => (match q with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true) (rem k))
    (hFit : AllQueriesFit n oa) :
    AdvCliBoundedRes n nAns (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) (fun _ => nAns)) oa) fuel rem := by
  induction oa using OracleComp.inductionOn generalizing fuel rem with
  | pure _ => simp [AdvCliBoundedRes]
  | query_bind q mx ih =>
      rcases q with u | gq
      · rw [isQueryBoundP_query_bind_iff] at hTot
        simp only [Bool.false_eq_true, ↓reduceIte] at hTot
        simp only [AdvCliBoundedRes, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        intro v
        refine ih v fuel rem (hTot.2 v) (fun k => ?_) (hFit v)
        have hk := hKind k; rw [isQueryBoundP_query_bind_iff] at hk
        simp only [Bool.false_eq_true, ↓reduceIte] at hk; exact hk.2 v
      · rw [isQueryBoundP_query_bind_iff] at hTot
        have hPosF : 0 < fuel := by simpa using hTot.1
        have hK0 := hKind (bhQueryKind gq); rw [isQueryBoundP_query_bind_iff] at hK0
        have hPosK : 0 < rem (bhQueryKind gq) := by simpa using hK0.1
        simp only [AdvCliBoundedRes, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        refine ⟨hPosF, hFit.1, hPosK, fun a => ih a.1 (fuel - 1) _ (by simpa using hTot.2 a.1) (fun k => ?_) (hFit.2 a.1)⟩
        have hk := hKind k; rw [isQueryBoundP_query_bind_iff] at hk
        by_cases heq : bhQueryKind gq = k
        · subst heq; rw [Function.update_self]; simpa using hk.2 a.1
        · rw [Function.update_of_ne (Ne.symm heq)]; simpa [heq] using hk.2 a.1

private theorem runRAMHandleLoop_r1_factor {S : Setup} {ℓ w n nAns : ℕ}
    (MP : ModelPrimBundle ℓ X25519Pt) (R₁ : OracleRAMTransducer)
    (P_bh : (q : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range q → Prop)
    (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop)
    (hHandle : ∀ m rem snap (gq : (BhCliGA S ℓ).Domain),
      InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
      ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (evalRAMPhase w RAMMacros.none R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) snap (BitCodec.encode gq)))),
        ShortAnsAt (BhCliGA S ℓ) (fun _ => nAns) gq ((adapterWire S ℓ).game.decR gq pr.1) ∧
        InvL m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) pr.2)
    (oa : OracleComp (unifSpec + BhCliGA S ℓ) Bool) :
    ∀ fuel rem snap, InvL fuel rem snap →
      AdvCliBoundedRes n nAns (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) (fun _ => nAns)) oa) fuel rem →
      simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (runRAMHandleLoop (W_chal := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game)
            (adapterWire S ℓ).game (adapterWire S ℓ).cAOut oa fuel snap)) =
      runR1HandleRes w MP R₁ P_bh (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) (fun _ => nAns)) oa) fuel snap := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; simp [runRAMHandleLoop, runR1HandleRes]
  | query_bind q mx ih =>
      intro fuel rem snap hInv hAdv
      rcases q with u | gq
      · simp only [AdvCliBoundedRes, simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hAdv
        simp only [runRAMHandleLoop, runR1HandleRes, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt, OracleComp.construct_query_bind]
        congr 1; funext v; exact ih v fuel rem snap hInv (hAdv v)
      · simp only [AdvCliBoundedRes, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAdv
        obtain ⟨hFPos, hLen, hRemPos, hNextAdv⟩ := hAdv
        cases fuel with
        | zero => omega
        | succ f' =>
            simp only [runRAMHandleLoop, runR1HandleRes, simulateQ_bind, simulateQ_spec_query,
              restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
              OracleComp.construct_query_bind]
            refine bind_eq_of_mem_support _ _ _ fun pr hpr => ?_
            obtain ⟨hSh, hInv'⟩ := hHandle f' rem snap gq hInv hRemPos hLen pr hpr
            simp only [hSh, ↓reduceDIte]; exact ih _ f' _ pr.2 hInv' (hNextAdv ⟨_, hSh⟩)

private theorem support_restrictAnsPred_liftM {ι : Type} {W : OracleSpec ι}
    {P : (q : W.Domain) → W.Range q → Prop} {β : Type} (pc : ProbComp β) {b : β}
    (hb : b ∈ support (simulateQ (restrictAnsPred (spec := W) P)
      (liftM (m := OracleComp (unifSpec + W)) pc))) : b ∈ support pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simpa using hb
  | query_bind u f ih =>
      change b ∈ support (simulateQ (restrictAnsPred (spec := W) P)
        (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) >>= fun r => liftM (f r))) at hb
      simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred, mem_support_bind_iff] at hb
      obtain ⟨r, _, hr⟩ := hb
      exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp, ih r hr⟩

private theorem r1_evalKernel_post_of_stepAt_hndl (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) {r : ℕ} (w T Q S_mem : ℕ) (MP : ModelPrimBundle ℓ X25519Pt) (p : RAMProgram r)
    (P_bh : (q : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range q → Prop)
    (hP_short : ∀ q a, P_bh q a → ShortAnsAt (BhGA S ℓ) (hndlBhAnsBudget S ℓ b qStart) q a)
    (hPtLe : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hStep : RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w p T Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)) memOK post snap bs) :
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none p T snap bs))),
      post pr.1 pr.2 := by
  intro pr hpr; refine (post_of_stepAt_evalRAMPhase hStep ?_).2
  have hShort := mprim_shortAnsAt ℓ X25519Pt hPtLe MP hP hSpqr
  suffices hSimSub : ∀ {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α)
      {x : α},
      x ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) c)) →
      x ∈ supportAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)) c from hSimSub _ hpr
  intro α c
  induction c using OracleComp.inductionOn with
  | pure _ => intro x hx; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; simp [supportAnsAt, hx]
  | query_bind q k ih =>
      intro x hx
      rcases q with u | (pq | bq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, mem_support_bind_iff] at hx
        obtain ⟨v, _, hv⟩ := hx
        unfold supportAnsAt
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
        exact ⟨v, by simp, ih v hv⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, mem_support_bind_iff] at hx
        obtain ⟨y, hy, hx'⟩ := hx
        have hShY : ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)) (.inl pq) y :=
          (shortAnsAt_sum_inl_iff _ _ _ _).2 (by
            rcases pq with p0 | p0
            · exact hShort (.inl p0) y (support_restrictAnsPred_liftM _ hy)
            · exact hShort (.inr p0) y (support_restrictAnsPred_liftM _ hy))
        exact mem_supportAnsAt_query_bind hShY (ih y hx')
      · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, mem_support_bind_iff] at hx
        obtain ⟨y0, hy0, hx'⟩ := hx
        change y0 ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
          (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr bq))) at hy0
        have hQ : simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
            (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr bq)) =
            restrictAnsPred (spec := BhGA S ℓ) P_bh (.inr bq) := by simp [OracleSpec.query]
        rw [hQ] at hy0
        simp only [restrictAnsPred, map_eq_bind_pure_comp, mem_support_bind_iff, Function.comp,
          support_pure, Set.mem_singleton_iff] at hy0
        obtain ⟨y, _, rfl⟩ := hy0
        exact mem_supportAnsAt_query_bind ((shortAnsAt_sum_inr_iff _ _ _ _).2 (hP_short bq y.1 y.2)) (ih y.1 hx')

private theorem allQueriesFit_map {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain]
    {n : ℕ} {α β : Type} (f : α → β) (c : OracleComp (unifSpec + W) α)
    (hF : AllQueriesFit n c) : AllQueriesFit n (f <$> c) := by
  induction c using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rcases q with u | gq <;>
        simp only [map_bind, AllQueriesFit, OracleComp.construct_query_bind] at hF ⊢
      · exact fun v => ih v (hF v)
      · exact ⟨hF.1, fun a => ih a (hF.2 a)⟩

private theorem allQueriesFit_cliGameAdversaryReassoc_guardPostCorrCli
    {S : Setup} {ℓ : ℕ} (n : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hFit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit n (cliGameAdversaryReassoc (guardPostCorrCli A)) := by
  let reassocImpl : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliGA S ℓ))
    | .inl (.inl (.inl u)) => query (spec := unifSpec + BhCliGA S ℓ) (.inl u)
    | .inl (.inl (.inr kq)) => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inl (.inl kq)))
    | .inl (.inr cq) => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inl (.inr cq)))
    | .inr smq => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inr smq))
  have hAux : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α)
      (corr : ℕ → Bool), AllQueriesFit n (simulateQ reassocImpl oa) →
      AllQueriesFit n (simulateQ reassocImpl ((simulateQ guardPostCorrCliStep oa).run corr)) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; trivial
    | query_bind q mx ih =>
        intro corr hF
        rcases q with ((u | kq) | cq) | ⟨i, sqL | P⟩
        · simpa [simulateQ_bind, simulateQ_query, guardPostCorrCliStep, reassocImpl,
            StateT.run_bind, StateT.run_lift, AllQueriesFit, query] using fun v => ih v corr (hF v)
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, guardPostCorrCliStep, reassocImpl, StateT.run_bind, StateT.run_lift, bind_assoc,
            pure_bind, AllQueriesFit, query, OracleComp.construct_query_bind] at hF ⊢
          exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, guardPostCorrCliStep, reassocImpl, StateT.run_bind, StateT.run_lift, bind_assoc,
            pure_bind, AllQueriesFit, query, OracleComp.construct_query_bind] at hF ⊢
          exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, reassocImpl, AllQueriesFit, query, OracleComp.construct_query_bind] at hF
          rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
            guardPostCorrCliStep, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases hc : corr i = true
          · simp only [hc, ↓reduceIte, StateT.run_pure, pure_bind]
            exact ih _ corr (hF.2 _)
          · have hcf : corr i = false := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, StateT.run_lift, bind_assoc, pure_bind,
              simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, reassocImpl, AllQueriesFit, query, OracleComp.construct_query_bind]
            exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, reassocImpl, AllQueriesFit, query, OracleComp.construct_query_bind] at hF
          have hRun : (simulateQ guardPostCorrCliStep
              (liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P))) >>= mx)).run corr =
              liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P))) >>=
                fun r => (simulateQ guardPostCorrCliStep (mx r)).run
                  (if r.isSome then Function.update corr i true else corr) := by
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, guardPostCorrCliStep, StateT.run_bind, StateT.run_lift, bind_assoc]
            exact bind_congr fun r => by rw [pure_bind]; cases r <;> simp [StateT.run_modify]
          rw [hRun]
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, reassocImpl, AllQueriesFit, query, OracleComp.construct_query_bind]
          exact ⟨hF.1, fun a => ih a _ (hF.2 a)⟩
  have hSimEq : ∀ oa, cliGameAdversaryReassoc ⟨oa⟩ = simulateQ reassocImpl oa := fun oa =>
    congrArg (fun f => simulateQ f oa) (funext fun q => by rcases q with (((_ | _) | _) | _) <;> rfl)
  rw [hSimEq] at hFit ⊢
  change AllQueriesFit n (simulateQ reassocImpl (Prod.fst <$> (simulateQ guardPostCorrCliStep A.run).run (fun _ => false)))
  rw [simulateQ_map]; exact allQueriesFit_map Prod.fst _ (hAux A.run (fun _ => false) hFit)

private theorem allGameQueriesFit_guardPostCorrSm {ℓ : ℕ} (nIO : ℕ) (oa : SessAdv ℓ)
    (hFit : AllGameQueriesFit nIO oa) : AllGameQueriesFit nIO (guardPostCorrSm oa) := by
  have hAux : ∀ {α : Type} (c : OracleComp (unifSpec + SessGA ℓ) α) (corr : Bool),
      AllQueriesFit nIO c → AllQueriesFit nIO ((simulateQ guardPostCorrSmStep c).run corr) := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure _ => intro _ _; trivial
    | query_bind q mx ih =>
        intro corr hF
        rcases q with u | (sqL | P)
        · simpa [simulateQ_bind, simulateQ_query, guardPostCorrSmStep, StateT.run_bind,
            StateT.run_lift, AllQueriesFit, query] using fun v => ih v corr (hF v)
        · simp only [AllQueriesFit, OracleComp.construct_query_bind] at hF
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, guardPostCorrSmStep, StateT.run_bind, StateT.run_get, pure_bind]
          cases corr <;> simp [StateT.run_pure, StateT.run_lift, AllQueriesFit]
          · exact ⟨hF.1, fun a => ih a false (hF.2 a)⟩
          · exact ih _ true (hF.2 _)
        · have hRun : (simulateQ guardPostCorrSmStep
              (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr (.inr P))) >>= mx)).run corr =
              liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr (.inr P))) >>= fun r =>
                (simulateQ guardPostCorrSmStep (mx r)).run (if r.isSome then true else corr) := by
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, guardPostCorrSmStep, StateT.run_bind, StateT.run_lift, bind_assoc]
            exact bind_congr fun r => by rw [pure_bind]; cases r <;> simp [StateT.run_pure]
          rw [hRun]; simpa [AllQueriesFit] using ⟨hF.1, fun a => ih a _ (hF.2 a)⟩
  exact allQueriesFit_map Prod.fst _ (hAux oa false hFit)

private theorem smFsGuardedShort_of_allGameQueriesShortWhere_false
    {ιP : Type} {Prim : OracleSpec ιP} {ℓ nIO nAns : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {corr : Bool} {oa : OracleComp (unifSpec + (Prim + SessGA ℓ)) α}
    (h : AllGameQueriesShortWhere Prim (SessGA ℓ) ansP (fun _ => nAns) nIO (fun _ => False) oa) :
    SmFsGuardedShort ansP nAns (fun _ corr' => corr' = corr) corr oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact rfl
  | query_bind q _ ih =>
      rcases q with u | (pq | sq)
      · exact fun v => ih v (h v)
      · exact fun a ha => ih a (h a ha)
      · exact False.elim h.1

private theorem smFsGuardedShort_and_supportAnsAt
    {ιP : Type} {Prim : OracleSpec ιP} {ℓ nAns : ℕ} {α : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {ansP : Prim.Domain → ℕ} {post : α → Bool → Prop} :
    ∀ {corr : Bool} {oa : OracleComp (unifSpec + (Prim + SessGA ℓ)) α},
      SmFsGuardedShort ansP nAns post corr oa →
      SmFsGuardedShort ansP nAns
        (fun a corr' =>
          a ∈ supportAnsAt (spec := Prim + SessGA ℓ)
            (ansBudgetSum ansP (fun _ : (SessGA ℓ).Domain => nAns)) oa ∧ post a corr')
        corr oa := by
  intro corr oa
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure _ => intro h; exact ⟨by simp [supportAnsAt], h⟩
  | query_bind q _ ih =>
      intro h
      rcases q with u | (pq | (sqL | P))
      · intro v
        refine smFsGuardedShort_mono (fun _ _ ⟨hm, hp⟩ => ⟨?_, hp⟩) (ih v (h v))
        unfold supportAnsAt; rw [simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], hm⟩
      · exact fun a ha => smFsGuardedShort_mono
          (fun _ _ ⟨hm, hp⟩ => ⟨mem_supportAnsAt_query_bind ((shortAnsAt_sum_inl_iff _ _ _ _).2 ha) hm, hp⟩)
          (ih a (h a ha))
      · exact ⟨h.1, fun a ha => smFsGuardedShort_mono
          (fun _ _ ⟨hm, hp⟩ => ⟨mem_supportAnsAt_query_bind ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha) hm, hp⟩)
          (ih a (h.2 a ha))⟩
      · exact fun a ha => smFsGuardedShort_mono
          (fun _ _ ⟨hm, hp⟩ => ⟨mem_supportAnsAt_query_bind ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha) hm, hp⟩)
          (ih a (h a ha))

private theorem smFsGuardedShort_capInrChal {ιP : Type} {Prim : OracleSpec ιP} {ℓ nAns : ℕ}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)] {ansP : Prim.Domain → ℕ} :
    ∀ {rem : ℕ} {corr : Bool} {X : OracleComp (unifSpec + (Prim + SessGA ℓ)) Bool},
      SmFsGuardedShort ansP nAns (fun _ _ => True) corr X →
      SmFsGuardedShort ansP nAns (fun _ _ => True) corr (capInrChal rem X) := by
  intro rem corr X
  induction X using OracleComp.inductionOn generalizing rem corr with
  | pure _ => exact fun _ => trivial
  | query_bind q _ ih =>
      intro h; dsimp only [capInrChal]; rw [OracleComp.construct_query_bind]
      rcases q with u | (pq | (sqL | P))
      · exact smFsGuardedShort_bind (post₁ := fun _ c => c = corr) (fun _ => rfl) fun r _ hc => hc ▸ ih r (h r)
      · exact smFsGuardedShort_bind (post₁ := fun a c => ShortAnsAt Prim ansP pq a ∧ c = corr)
          (fun a ha => ⟨ha, rfl⟩) fun a _ ⟨ha, hc⟩ => hc ▸ ih a (h a ha)
      · cases rem with | zero => trivial | succ rem' =>
          exact smFsGuardedShort_bind (post₁ := fun a c => ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inl sqL) a ∧ c = false)
            ⟨h.1, fun a ha => ⟨ha, rfl⟩⟩ fun a _ ⟨ha, hc⟩ => by rw [hc]; exact ih (rem := rem') a (h.2 a ha)
      · cases rem with | zero => trivial | succ rem' =>
          exact smFsGuardedShort_bind (post₁ := fun a c => ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inr P) a ∧ c = (corr || a.isSome))
            (fun a ha => ⟨ha, rfl⟩) fun a _ ⟨ha, hc⟩ => by rw [hc]; exact ih (rem := rem') a (h a ha)

private theorem smFsGuardedShort_liftMPrimToHybS0 {Pt : Type} [BitCodec Pt] {w ℓ nAns : ℕ} {α : Type} :
    ∀ {corr : Bool} {X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α},
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns (fun _ _ => True) corr X →
      SmFsGuardedShort (hybS0CapBudget (Pt := Pt) w ℓ) nAns (fun _ _ => True) corr (liftMPrimToHybS0 w ℓ X) := by
  intro corr X
  induction X using OracleComp.inductionOn generalizing corr with
  | pure _ => exact fun _ => trivial
  | query_bind q _ ih =>
      intro h; dsimp only [liftMPrimToHybS0]; rw [OracleComp.construct_query_bind]
      rcases q with u | (pq | (sqL | P))
      · exact smFsGuardedShort_bind (post₁ := fun _ c => c = corr) (fun _ => rfl) fun r _ hc => by rw [hc]; exact ih r (h r)
      · exact smFsGuardedShort_bind (post₁ := fun a c => ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a ∧ c = corr)
          (fun a ha => ⟨ha, rfl⟩) fun a _ ⟨ha, hc⟩ => by rw [hc]; exact ih a (h a ((shortAnsAt_hybCoin_inl_iff (w := w) pq a).1 ha))
      · exact smFsGuardedShort_bind (post₁ := fun a c => ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inl sqL) a ∧ c = false)
          ⟨h.1, fun a ha => ⟨ha, rfl⟩⟩ fun a _ ⟨ha, hc⟩ => by rw [hc]; exact ih a (h.2 a ha)
      · exact smFsGuardedShort_bind (post₁ := fun a c => ShortAnsAt (SessGA ℓ) (fun _ => nAns) (.inr P) a ∧ c = (corr || a.isSome))
          (fun a ha => ⟨ha, rfl⟩) fun a _ ⟨ha, hc⟩ => by rw [hc]; exact ih a (h a ha)

private theorem qG_le_of_ramRunHaltsFlat_hndl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S Q_Gb : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hPostG : ∀ o sn tU qP' qG' wP', post o sn tU qP' qG' wP' → qG' ≤ Q_Gb) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c → qG ≤ Q_Gb
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, c, ⟨_, _, _, _, _, hst⟩ => by
      obtain ⟨st, hMem⟩ := supportAnsAt_nonempty hNE
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)
      have hNext := hst st hMem
      cases st with
      | fault => exact False.elim hNext
      | halt _ _ => exact hPostG _ _ _ _ _ _ hNext.2.2.2.2
      | next _ =>
          have hIH := qG_le_of_ramRunHaltsFlat_hndl hNE hPostG hNext
          split_ifs at hIH <;> omega

private theorem ramStepWithin_query_mem_supportAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {q : spec.Domain} {remQ : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, remQ))
    (ans : spec.Range q) (hSh : ShortAnsAt spec ansW q ans) :
    (let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
     let ws := packBits w bits
     let c' : RAMCfg r :=
       { pc := c.pc + 1
         data := ⟨Function.update c.data.regs outLen bits.length,
                  writeWords c.data.mem (c.data.regs outR) ws⟩
         time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
         queries := c.queries + 1
         touched := c.touched ∪
           Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
           Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
     if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
       if c'.time ≤ T then RAMStep.next c' else RAMStep.fault
     else RAMStep.fault) ∈
      supportAnsAt (spec := spec) ansW (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
  unfold supportAnsAt ramStepWithin ramStep
  have hPre' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
  simp only [hp, ramInstrPreCost, hPre', hFit, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
  refine (mem_support_bind_iff _ _ _).2 ⟨ans, mem_support_restrictAnsAt hSh, ?_⟩
  by_cases hF1 : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length)
  · simp only [hF1]
    by_cases hT1 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length ≤ T <;>
      simp [hT1, simulateQ_pure]
  · simp [hF1, pure_bind, simulateQ_pure]

section FlatCliStage2Guard

variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
    nAns_sess : ℕ}
  {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ}
  {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
  {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {ws₁ : _root_.MainSecurity.TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop} {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {ws₂ : _root_.MainSecurity.TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
    qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess
    (fun _ => nAns_sess) (fun _ => True) InvR1 InvPre InvPaused InvDone InvPost InvFin)
  (SnapSync : RAMSnapshot R₂.r → Bool → Prop)
  (hR2PostGuard : ∀ fuel rem tR2 qP2 wP2 snap₂ gq corr,
    InvPost (fuel + 1) rem tR2 qP2 wP2 snap₂ →
    0 < rem (kindOf1 gq) → (BitCodec.encode gq).length ≤ n_1 → SnapSync snap₂ corr →
    SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess
      (fun pr corr' => pr.1 = [] ∨ SnapSync pr.2 corr') corr
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePostP
        (stepFuel w R₂.tPost R₂.tPostK ws₂.game gq) snap₂ (BitCodec.encode gq)))
  (hR2FinGuard : ∀ tR2 qP2 wP2 snap₂ b₂ corr, InvFin tR2 qP2 wP2 snap₂ →
    SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess (fun _ _ => True) corr
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.finishP R₂.tFin snap₂ [b₂, flip]))

include S hR2PostGuard hR2FinGuard

private theorem flatCliStage2R1Run_smFsGuardedShort
    (p₁ : RAMProgram R₁.r) (T_1 qG_max : ℕ) (g1KindOK : Fin K₁ → Prop)
    (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
    (hPostG : ∀ out sn t qP qG wP, post₁ out sn t qP qG wP → qG ≤ qG_max)
    (rem₁_0 : Fin K₁ → ℕ) (hKindBound : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (hOnHalt : ∀ out c₁' t qP qG wP qF2' rem₁' tR2' qP2' wP2' snap₂' corr',
      post₁ out ⟨c₁'.data, c₁'.touched⟩ t qP qG wP → RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' → SnapSync snap₂' corr' →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess (fun _ _ => True) corr'
        (onHalt out c₁' qF2' snap₂'))
    (fuelR1 : ℕ) :
    ∀ qP qG wP qF2 tR2 qP2 wP2 (rem₁ : Fin K₁ → ℕ)
      (c_R1 : RAMCfg R₁.r) (snap₂ : RAMSnapshot R₂.r) (corr : Bool),
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_1 T_1 (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
        post₁ fuelR1 qP qG wP c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_1
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c_R1 →
      RemDecN g1KindOK qG rem₁_0 rem₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      SnapSync snap₂ corr →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess (fun _ _ => True) corr
        (flatCliStage2R1Run (G₁ := G₁) w p₁ T_1 R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
          ws₂.game.decR flip onHalt fuelR1 c_R1 qF2 snap₂) := by
  have hNE1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) := fun q => by
    rcases q with pq | g1q
    · obtain ⟨a, ha⟩ := S.hShortNEMPrim pq; exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _).2 ha⟩
    · obtain ⟨a, ha⟩ := S.hShortNEG1 g1q; exact ⟨a, (shortAnsAt_sum_inr_iff _ _ _ _).2 ha⟩
  have hR2FinG : ∀ tR2 qP2 wP2 snap₂ b₂ corr, InvFin tR2 qP2 wP2 snap₂ →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess (fun _ _ => True) corr
        (flatCliStage2R2Fin (Pt := Pt) w R₂ flip b₂ snap₂) := fun tR2 qP2 wP2 snap₂ b₂ corr hIF =>
    smFsGuardedShort_bind (hR2FinGuard tR2 qP2 wP2 snap₂ b₂ corr hIF) (fun _ _ _ => trivial)
  induction fuelR1 with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
  | succ fuelR1 ih =>
      intro qP qG wP qF2 tR2 qP2 wP2 rem₁ c_R1 snap₂ corr hH hC hDecN hIP hSync
      unfold flatCliStage2R1Run
      cases hp : p₁[c_R1.pc]? with
      | none =>
          have hStepEq : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_1 p₁ c_R1 = pure .fault := by
            unfold ramStepWithin ramStep; simp [hp]
          rw [hStepEq, pure_bind]; trivial
      | some instr =>
          cases instr with
          | query ptr len outR outLen =>
              dsimp only
              by_cases hPre : c_R1.time + 1 + wordsFor w (c_R1.data.regs len) ≤ T_1
              · simp only [hPre, ↓reduceIte]
                by_cases hFit : Fits w (c_R1.data.regs ptr + wordsFor w (c_R1.data.regs len))
                · simp only [hFit, ↓reduceIte]
                  cases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
                      (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) with
                  | none => trivial
                  | some qrem =>
                      rcases qrem with ⟨q, remQ⟩
                      have hQBuf : flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK (c_R1.data.regs len)
                          (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) := by
                        have h1 := hC.1; rw [hp] at h1; exact h1 (by omega)
                      have hDQ := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
                      have hQStep (ans : (MPrimGA ℓ Pt + G₁).Range q)
                          (hSh : ShortAnsAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) q ans) := by
                        have hStMem := ramStepWithin_query_mem_supportAnsAt hp hPre hFit hDec ans hSh
                        have h1 := hH.2.2.2.2.2 _ hStMem; have h2 := hC.2 _ hStMem
                        dsimp only at h1 h2
                        by_cases hF : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')).length ∧
                            Fits w (c_R1.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
                        · simp only [hF, and_self, ite_true] at h1 h2
                          by_cases hT' : c_R1.time + 1 + wordsFor w (c_R1.data.regs len) +
                              (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length ≤ T_1
                          · simp only [hT', ite_true] at h1 h2
                            exact And.intro hF.1 (And.intro hF.2 (And.intro hT' (And.intro h1 h2)))
                          · simp only [hT', ite_false] at h1
                        · simp only [hF, ite_false] at h1
                      rcases q with pq | g1q
                      · refine smFsGuardedShort_bind
                          (post₁ := fun ans c' => ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ans ∧ c' = corr)
                          (fun ans hShP => ⟨hShP, rfl⟩) (fun ans _ ⟨hShP, hcEq⟩ => ?_)
                        subst hcEq
                        obtain ⟨hF1, hF2, hT', hStH, hStC⟩ := hQStep ans ((shortAnsAt_sum_inl_iff _ _ _ _).2 hShP)
                        have hHd : ((BitCodec.encode (Sum.inl pq : (MPrimGA ℓ Pt + G₁).Domain)).head? == some false) = true := rfl
                        simp only [hp, hDQ, hHd, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hStH
                        have hWPEq : wP + (c_R1.time + 1 + wordsFor w (c_R1.data.regs len) +
                            (packBits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length -
                            c_R1.time - 1) =
                            wP + wordsFor w (c_R1.data.regs len) +
                            (packBits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length := by omega
                        rw [hWPEq] at hStH; simp only [hF1, hF2, and_self, hT', ↓reduceIte]
                        exact ih _ _ _ _ _ _ _ _ _ _ _ hStH hStC hDecN hIP hSync
                      · obtain ⟨hK1, hG1Len, _, hBs⟩ := hDQ
                        have hHd : ((BitCodec.encode (Sum.inr g1q : (MPrimGA ℓ Pt + G₁).Domain)).head? == some false) = false := rfl
                        cases qF2 with
                        | zero => exact hR2FinG _ _ _ snap₂ false corr (S.hR2PostToFin _ _ _ _ _ _ hIP)
                        | succ qF2' =>
                            obtain ⟨a0, ha0⟩ := S.hShortNEG1 g1q
                            obtain ⟨_, _, _, hH0, _⟩ := hQStep a0 ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha0)
                            simp only [hp, hBs, hHd, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hH0
                            have hQGLt : qG < qG_max := by
                              have := qG_le_of_ramRunHaltsFlat_hndl hNE1 hPostG hH0; omega
                            have hRemPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKindBound hDecN hQGLt hK1
                            have hDecNext := remDecN_step hKindBound hDecN hQGLt hK1
                            obtain ⟨hHPost, _⟩ := S.hR2Post qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hRemPos hG1Len
                            refine smFsGuardedShort_bind
                              (smFsGuardedShort_and_supportAnsAt
                                (hR2PostGuard qF2' rem₁ tR2 qP2 wP2 snap₂ g1q corr hIP hRemPos hG1Len hSync))
                              fun res corr' ⟨hRes, hSyncOrNil⟩ => ?_
                            obtain ⟨_, _, _, _, _, _, _, hOut⟩ := support_evalRAMPhase_of_haltsFlat hHPost res hRes
                            rcases res with ⟨respBits, snap₂'⟩; dsimp only at hSyncOrNil hOut
                            cases respBits with
                            | nil => trivial
                            | cons b0 tl =>
                                rcases hSyncOrNil with hNilS | hSync'
                                · cases hNilS
                                · rcases hOut with hNil | ⟨hRespLen, hPairEnc, hIPNext⟩
                                  · cases hNil
                                  · obtain ⟨hF1, hF2, hT', hHN, hCN⟩ := hQStep _
                                      ((shortAnsAt_sum_inr_iff _ _ _ _).2 (shortAnsAt_of_pair_encode_append hRespLen hPairEnc))
                                    simp only [hp, hBs, hHd, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hHN
                                    simp only [hF1, hF2, and_self, hT', ↓reduceIte]
                                    exact ih _ _ _ qF2' _ _ _ _ _ snap₂' corr' hHN hCN hDecNext hIPNext hSync'
                · simp only [hFit, ↓reduceIte]; trivial
              · simp only [hPre, ↓reduceIte]; trivial
          | rand _ _ | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              dsimp only
              have hNoQ : ∀ p l o ol, p₁[c_R1.pc]? ≠ some (.query p l o ol) := by simp [hp]
              refine smFsGuardedShort_bind
                (smFsGuardedShort_and_supportAnsAt
                  (smFsGuardedShort_of_allGameQueriesShortWhere_false (nIO := n_sess)
                    (allGameQueriesShortWhere_ramStepWithin_nonquery hNoQ)))
                fun st corr' ⟨hSt, hcEq⟩ => ?_
              subst hcEq
              obtain ⟨_, hStAns1⟩ := ramStepWithin_nonquery_support
                (S₁ := MPrimGA ℓ Pt + G₁) (ans₁ := ansBudgetSum (mprimAnsBudget ℓ) ansG1) hNoQ st hSt
              cases st with
              | fault => trivial
              | halt out c₁' =>
                  exact hOnHalt out c₁' _ _ _ _ qF2 rem₁ tR2 qP2 wP2 snap₂ corr'
                    (hH.2.2.2.2.2 (.halt out c₁') hStAns1).2.2.2.2 hDecN hIP hSync
              | next c_R1' =>
                  have hHN := hH.2.2.2.2.2 (.next c_R1') hStAns1
                  have hCN := hC.2 (.next c_R1') hStAns1
                  dsimp only at hHN
                  split at hHN
                  · rename_i p l o ol hpQ; exact absurd hpQ (hNoQ p l o ol)
                  · exact ih _ _ _ _ _ _ _ _ _ _ _ hHN hCN hDecN hIP hSync

private theorem flatCliStage2AdvLoop_smFsGuardedShort (fuelA : ℕ) :
    ∀ qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2
      (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r) (corr : Bool),
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      SnapSync snap₂ corr →
      SmFsGuardedShort (mprimAnsBudget (Pt := Pt) ℓ) nAns_sess (fun _ _ => True) corr
        (flatCliStage2AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
          R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip fuelA c_A qFA snap₁ qF2 snap₂) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hR1RunG := flatCliStage2R1Run_smFsGuardedShort S SnapSync hR2PostGuard hR2FinGuard
  have hFinRunG : ∀ {fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 snap₁ snap₂ corr} (b₁ : Bool),
      InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      SnapSync snap₂ corr →
      SmFsGuardedShort (mprimAnsBudget (Pt := Pt) ℓ) nAns_sess (fun _ _ => True) corr
        (flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
          ws₂.game.decR flip b₁ snap₁ qF2 snap₂) := by
    intro fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 snap₁ snap₂ corr b₁ hIR1 hIP hSync
    obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
    unfold flatCliStage2FinRun; rw [hLoad]
    refine hR1RunG R₁.finishP R₁.tFin qG_fin g1KindFin _ (fun _ _ _ _ _ _ h => h.2.2.2.1) rem₁
      (S.hR1FinKindBound _ _ _ _ _ _ _ _ hIR1)
      (fun out _ _ sn => flatCliStage2R2Fin (Pt := Pt) w R₂ flip (decodeOrDefault false out) sn)
      (fun out _ _ _ _ _ _ _ _ _ _ snap₂' corr' _ _ hIP' _ =>
        smFsGuardedShort_bind (hR2FinGuard _ _ _ snap₂' (decodeOrDefault false out) corr'
          (S.hR2PostToFin _ _ _ _ _ _ hIP')) (fun _ _ _ => trivial))
      R₁.tFin 0 0 0 qF2 tR2 qP2 wP2 rem₁ c₀ snap₂ corr hHFin (hCFin c₀ hLoad) (RemDecN.zero rem₁) hIP hSync
  induction fuelA with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hIR1 hIP hSync
      exact hFinRunG false hIR1 hIP hSync
  | succ fuelA ih =>
      intro qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 c_A snap₁ snap₂ corr hH hC hK hIR1 hIP hSync
      unfold flatCliStage2AdvLoop
      cases hp : p_A[c_A.pc]? with
      | none =>
          have hStepEq : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A = pure .fault := by
            unfold ramStepWithin ramStep; simp [hp]
          rw [hStepEq, pure_bind]; exact hFinRunG false hIR1 hIP hSync
      | some instr =>
          cases instr with
          | query ptr len outR outLen =>
              dsimp only
              by_cases hPre : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A
              · simp only [hPre, ↓reduceIte]
                by_cases hFit : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len))
                · simp only [hFit, ↓reduceIte]
                  cases hDec : BitCodec.decode (α := G₀.Domain)
                      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with
                  | none => exact hFinRunG false hIR1 hIP hSync
                  | some qrem =>
                      rcases qrem with ⟨g0q, remQ⟩
                      obtain ⟨hLenLe, hUnpEq, _, hCanonNext⟩ :=
                        ramCanonQueriesAt_at_query S.hLawG0 hC hp hPre hFit hDec
                      have hG0Len : (BitCodec.encode g0q).length ≤ n_A := by
                        have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
                        rw [hUnpEq] at this; omega
                      have hKindStep := hK
                      unfold RAMKindBudgetAt Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop.RAMKindBudgetAt at hKindStep
                      simp only [hp, hPre, hFit, hDec, ↓reduceIte] at hKindStep
                      cases qFA with
                      | zero => exact hFinRunG false hIR1 hIP hSync
                      | succ qFA' =>
                          obtain ⟨⟨c₀_h, hLoadH, hHH⟩, hCH⟩ :=
                            S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hKindStep.1 hG0Len
                          dsimp only; rw [hLoadH]
                          refine hR1RunG R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q)
                            (qG_step g0q) (g1KindStep g0q) _ (fun _ _ _ _ _ _ h => h.2.2.2.1) rem₁
                            (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hIR1 hKindStep.1 hG0Len) _
                            (fun outR1 _ _ _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂' corr' hP hDec' hIP' hSync' => ?_)
                            (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) 0 0 0 qF2 tR2 qP2 wP2 rem₁ c₀_h snap₂ corr
                            hHH (hCH c₀_h hLoadH) (RemDecN.zero rem₁) hIP hSync
                          obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hP
                          have hSh0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) :=
                            shortAnsAt_of_pair_encode_append hOutLen hPairEnc
                          have hStMem := ramStepWithin_query_mem_supportAnsAt hp hPre hFit hDec
                            (ws₁.game.decR g0q outR1) hSh0
                          have hStH := hH.2.2.2.2.2 _ hStMem
                          dsimp only at hStH
                          split_ifs at hStH with hFb hT'
                          · simp only [hFb.1, hFb.2, and_self, hT', ↓reduceIte]
                            exact ih qFA' _ _ _ _ _ rem₁' qF2' tR2' qP2' wP2' _ _ snap₂' corr'
                              hStH (hCanonNext _ hSh0 hFb.1 hFb.2 hT') (hKindStep.2 _ hSh0 hFb.1 hFb.2 hT')
                              (hIR1Next rem₁' hDec') hIP' hSync'
                          all_goals exact False.elim hStH
                · simp only [hFit, ↓reduceIte]; exact hFinRunG false hIR1 hIP hSync
              · simp only [hPre, ↓reduceIte]; exact hFinRunG false hIR1 hIP hSync
          | rand _ _ | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              dsimp only
              have hNoQ : ∀ p l o ol, p_A[c_A.pc]? ≠ some (.query p l o ol) := by simp [hp]
              refine smFsGuardedShort_bind
                (smFsGuardedShort_and_supportAnsAt
                  (smFsGuardedShort_of_allGameQueriesShortWhere_false (nIO := n_sess)
                    (allGameQueriesShortWhere_ramStepWithin_nonquery hNoQ)))
                fun st corr' ⟨hSt, hcEq⟩ => ?_
              subst hcEq
              obtain ⟨hStG, hStAnsG⟩ :=
                ramStepWithin_nonquery_support (S₁ := G₀) (ans₁ := ans_A) hNoQ st hSt
              cases st with
              | fault => exact hFinRunG false hIR1 hIP hSync
              | halt out _ => exact hFinRunG (decodeOrDefault false out) hIR1 hIP hSync
              | next c_A' =>
                  have hKN : RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A' := by
                    unfold RAMKindBudgetAt Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop.RAMKindBudgetAt at hK
                    split at hK
                    · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
                    · exact hK c_A' hStG
                  exact ih qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 c_A' snap₁ snap₂ corr'
                    (hH.2.2.2.2.2 (.next c_A') hStAnsG) (hC.2 (.next c_A') hStAnsG) hKN hIR1 hIP hSync

private theorem flatCliStage2Comp_smFsGuardedShort
    (hR2ResGuard : ∀ gq rem tR2 qP2 wP2 snap₂, InvPaused gq rem tR2 qP2 wP2 snap₂ →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess
        (fun pr corr' => pr.1 = [] ∨ SnapSync pr.2 corr') false
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ [flip]))
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    SmFsGuardedShort (hybS0CapBudget (Pt := Pt) w ℓ) nAns_sess (fun _ _ => True) false
      (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
        Q_P2_tot Q_G2_tot qFuel₂ InvR1 InvPaused InvDone o) := by
  refine smFsGuardedShort_capInrChal (smFsGuardedShort_liftMPrimToHybS0 ?_)
  have hR1RunG := flatCliStage2R1Run_smFsGuardedShort S SnapSync hR2PostGuard hR2FinGuard
  have hAdvLoopG := flatCliStage2AdvLoop_smFsGuardedShort S SnapSync hR2PostGuard hR2FinGuard
  have hPaused : ∀ (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 : ℕ),
      InvPaused g1q rem₁ tR2 qP2 wP2 snap₂ →
      ∀ (kCont : List Bool × RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool),
      (∀ snap₂' corr', SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess (fun _ _ => True) corr' (kCont ([], snap₂'))) →
      (∀ b0 tl snap₂' tU qP wP corr',
        ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) →
        InvPost qFuel₂ rem₁ tU qP wP snap₂' → SnapSync snap₂' corr' →
        SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess (fun _ _ => True) corr' (kCont (b0 :: tl, snap₂'))) →
      SmFsGuardedShort (mprimAnsBudget ℓ) nAns_sess (fun _ _ => True) false
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ [flip] >>= kCont) := by
    intro g1q snap₂ rem₁ tR2 qP2 wP2 hIPaused kCont hNil hCons
    refine smFsGuardedShort_bind
      (smFsGuardedShort_and_supportAnsAt (hR2ResGuard g1q rem₁ tR2 qP2 wP2 snap₂ hIPaused))
      fun res corr' ⟨hRes, hSyncOrNil⟩ => ?_
    obtain ⟨tU, qP, _, wP, _, _, _, hOut⟩ :=
      support_evalRAMPhase_of_haltsFlat (S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hIPaused).1 res hRes
    rcases res with ⟨respBits, snap₂'⟩; dsimp only at hSyncOrNil hOut
    cases respBits with
    | nil => exact hNil snap₂' corr'
    | cons b0 tl =>
        rcases hSyncOrNil with hNilS | hSync'
        · cases hNilS
        · rcases hOut with hNil | ⟨hRespLen, hPairEnc, hIPNext⟩
          · cases hNil
          · exact hCons b0 tl snap₂' (tR2 - tU) (qP2 - qP) (wP2 - wP) corr'
              (shortAnsAt_of_pair_encode_append hRespLen hPairEnc) hIPNext hSync'
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | aborted => unfold flatCliStage2Raw; trivial
  | done b₂ snap₂ =>
      unfold flatCliStage2Raw; dsimp only; split_ifs with hEx
      · obtain ⟨_, _, _, _, hID⟩ := hEx
        exact smFsGuardedShort_bind (hR2FinGuard _ _ _ snap₂ b₂ false (S.hR2DoneToFin _ _ _ _ hID)) (fun _ _ _ => trivial)
      · trivial
  | pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 =>
      unfold flatCliStage2Raw; dsimp only; split_ifs with hEx
      · obtain ⟨rem₁, _, _, _, _, tR2, qP2, wP2, _, _, _, _, _, _, hIPaused,
            qP_u, qG_u, wP_u, _, _, _, hKB, hDecN, hPausedR1⟩ := hEx
        refine hPaused g1q snap₂ rem₁ tR2 qP2 wP2 hIPaused _ (fun _ _ => trivial) fun b0 tl snap₂' _ _ _ corr' hSh1 hIPost hSync' => ?_
        obtain ⟨hF1, hF2, hT', _, hHR1, hCR1⟩ := hPausedR1 _ hSh1
        dsimp only; simp only [hF1, hF2, and_self, hT', ↓reduceIte]
        refine hR1RunG R₁.initP R₁.tInit qG_init g1KindInit _ (fun _ _ _ _ _ _ h => h.2.2.2.1) counts1 hKB _
          (fun _ c_R1' _ _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂'' corr'' hP hDec' hIP' hSync'' => ?_)
          fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ _ _ _ rem₁ _ snap₂' corr' hHR1 hCR1 hDecN hIPost hSync'
        obtain ⟨c_A0, hLoadA0, hHA0⟩ := S.hAdvHalts; rw [hLoadA0]
        exact hAdvLoopG T_A qFuelA counts0 _ _ _ _ rem₁' qF2' tR2' qP2' wP2'
          c_A0 ⟨c_R1'.data, c_R1'.touched⟩ snap₂'' corr'' hHA0 (S.hAdvCanon c_A0 hLoadA0)
          (S.hAdvKind c_A0 hLoadA0) (hP.2.2.2.2.2 rem₁' hDec') hIP' hSync''
      · trivial
  | pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0 =>
      unfold flatCliStage2Raw; dsimp only; split_ifs with hEx
      · obtain ⟨rem₀, rem₁, _, _, _, _, tR2, qP2, wP2, _, _, hIPaused, hAdvOK,
            _, _, _, _, qP_u, qG_u, wP_u, rem₁_0, _, _, _, _, _, _, hKB, hDecN, hPausedR1⟩ := hEx
        refine hPaused g1q snap₂ rem₁ tR2 qP2 wP2 hIPaused _ (fun _ _ => trivial) fun b0 tl snap₂' _ _ _ corr' hSh1 hIPost hSync' => ?_
        obtain ⟨hF1, hF2, hT', _, hHR1, hCR1⟩ := hPausedR1 _ hSh1
        dsimp only; simp only [hF1, hF2, and_self, hT', ↓reduceIte]
        refine hR1RunG R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) (qG_step g0q)
          (g1KindStep g0q) _ (fun _ _ _ _ _ _ h => h.2.2.2.1) rem₁_0 hKB _
          (fun outR1 c_R1' _ _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂'' corr'' hP hDec' hIP' hSync'' => ?_)
          fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ _ _ _ rem₁ _ snap₂' corr' hHR1 hCR1 hDecN hIPost hSync'
        obtain ⟨_, _, _, _, _, hOutLen, hPairEnc0, hIR1Next⟩ := hP
        obtain ⟨hFb0, hFo0, hT0', _, hHA', hCA', hKA'⟩ := hAdvOK _ (shortAnsAt_of_pair_encode_append hOutLen hPairEnc0)
        simp only [hFb0, hFo0, and_self, hT0', ↓reduceIte]
        exact hAdvLoopG fuelA qFuelA_rem rem₀ _ _ _ _ rem₁' qF2' tR2' qP2' wP2'
          _ ⟨c_R1'.data, c_R1'.touched⟩ snap₂'' corr'' hHA' hCA' hKA' (hIR1Next rem₁' hDec') hIP' hSync''
      · trivial
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁ =>
      unfold flatCliStage2Raw; dsimp only; split_ifs with hEx
      · obtain ⟨rem₁, _, _, _, _, tR2, qP2, wP2, _, _, hIPaused, _, _, _, _,
            qP_u, qG_u, wP_u, rem₁_0, _, _, _, _, _, _, hKB, hDecN, hPausedR1⟩ := hEx
        refine hPaused g1q snap₂ rem₁ tR2 qP2 wP2 hIPaused _ (fun _ _ => trivial) fun b0 tl snap₂' _ _ _ corr' hSh1 hIPost hSync' => ?_
        obtain ⟨hF1, hF2, hT', _, hHR1, hCR1⟩ := hPausedR1 _ hSh1
        dsimp only; simp only [hF1, hF2, and_self, hT', ↓reduceIte]
        refine hR1RunG R₁.finishP R₁.tFin qG_fin g1KindFin _ (fun _ _ _ _ _ _ h => h.2.2.2.1) rem₁_0 hKB
          (fun outFin _ _ sn => flatCliStage2R2Fin (Pt := Pt) w R₂ flip (decodeOrDefault false outFin) sn)
          (fun outFin _ _ _ _ _ _ _ _ _ _ snap₂'' corr'' _ _ hIP' _ =>
            smFsGuardedShort_bind (hR2FinGuard _ _ _ snap₂'' (decodeOrDefault false outFin) corr''
              (S.hR2PostToFin _ _ _ _ _ _ hIP')) (fun _ _ _ => trivial))
          fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ _ _ _ rem₁ _ snap₂' corr' hHR1 hCR1 hDecN hIPost hSync'
      · trivial

end FlatCliStage2Guard

private theorem fin2_update_weighted_add (rem₀ stepMax : Fin 2 → ℕ) (ki : Fin 2)
    (hPk : 0 < rem₀ ki) :
    Function.update rem₀ ki (rem₀ ki - 1) 0 * stepMax 0 +
      Function.update rem₀ ki (rem₀ ki - 1) 1 * stepMax 1 + stepMax ki =
    rem₀ 0 * stepMax 0 + rem₀ 1 * stepMax 1 := by
  have hSub : ∀ a b, 0 < a → (a - 1) * b + b = a * b := fun a b ha => by
    cases a with | zero => omega | succ m => simp [Nat.succ_mul]
  fin_cases ki <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · have := hSub (rem₀ 0) (stepMax 0) hPk; omega
  · have := hSub (rem₀ 1) (stepMax 1) hPk; omega

private theorem evalRAMPhase_smFsGuardedShort_of_flat1 {ℓ r w T nIO nAns : ℕ}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {corr : Bool}
    (hLawM : LawfulBitCodec (MPrimGA ℓ X25519Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + SessGA ℓ) w
      (flatPrefixQBufOK1 X25519Pt ℓ) p T
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) snap bs)
    {post : List Bool × RAMSnapshot r → Bool → Prop}
    (hNil : post ([], RAMSnapshot.empty r) corr)
    (hHalts : ∀ (out : List Bool) (c' : RAMCfg r),
      (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot r)) ∈
        supportAnsAt (spec := MPrimGA ℓ X25519Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
          (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + SessGA ℓ) w RAMMacros.none p T snap bs) →
        post (out, ⟨c'.data, c'.touched⟩) corr) :
    SmFsGuardedShort (mprimAnsBudget (Pt := X25519Pt) ℓ) nAns post corr
      (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + SessGA ℓ) w RAMMacros.none p T snap bs) := by
  have hCanF := ramPhaseCanonQueriesWhere_mono
    (qBufOK₂ := flatR2QBufOK X25519Pt ℓ nIO (fun _ => False) true) (fun _ _ h => Or.inl h) hCan
  unfold evalRAMPhase ramRunPhase
  cases hLoad : ramLoad w snap bs with
  | none => dsimp only; rw [pure_bind]; exact smFsGuardedShort_pure hNil
  | some c₀ =>
      dsimp only
      have hRunG := smFsGuardedShort_of_allGameQueriesShortWhere_false (nIO := nIO) (corr := corr)
        (allGameQueriesShortWhere_of_ramCanon_true hLawM hLawS T c₀ (hCanF c₀ hLoad))
      refine smFsGuardedShort_bind (smFsGuardedShort_and_supportAnsAt hRunG) fun r corr' ⟨hrSup, hcEq⟩ => ?_
      subst hcEq
      cases r with
      | none => exact smFsGuardedShort_pure hNil
      | some pr =>
          rcases pr with ⟨out, c'⟩
          refine smFsGuardedShort_pure (hHalts out c' ?_)
          unfold supportAnsAt evalRAMPhase ramRunPhase
          rw [hLoad, simulateQ_bind, mem_support_bind_iff]
          exact ⟨some (out, c'), hrSup, by simp⟩

end Helpers

/-! ## §2. Main Deliverables — Unconditional HNDL Flat CLI → Zero-DDH Session Word-RAM Lifting -/

public section MainHndlSessLift

/-- Unconditional flat CLI 2-stage → zero-DDH session Word-RAM lifting at `D_sessH = ramLinkFactor * D_A + 2 ^ 33`,
`cliTimeSess`, and `cliSessMPrimCap` with exact bias preservation and `SmFsGuarded false`. -/
theorem hndl_cli_sessLeafMPrimBoundFlat_tight33_closed
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ)
    (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hFitsDA : Fits w (ramLinkFactor * D_A))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
      (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A))
    (k : ℕ) (hk : k < qStart) (flip : Bool) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n_h
    let D_sessH := ramLinkFactor * D_A + 2 ^ 33
    let cSess := cliSessMPrimCap S ℓ qep b qStart qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
      realPEParams.C.F realPEParams.Q.K
    let R_sh := bhHndlPrefixRedWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P)
      realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT k
    let B_A := cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)
    let oa_sh := stageOneAsProbComp (R_sh.eval1 (fun _ => B_A) () qTot false)
    ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
      (A_sm_fs : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
      𝒟[oa_sh >>= fun o =>
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr realPEParams.C
                (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                o.1.idA o.1.idB) ℓ o.1.spkCoins)
            3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
            (R_sh.eval2 o.2 flip qTot false)].boolBias ≤
        𝒟[oa_ram >>= fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr realPEParams.C
                  (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                  o.1.1 o.1.2.1) ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) (A_sm_fs o)].boolBias ∧
      (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_fs o) (qs k)) ∧
      (∀ o ∈ support oa_ram, SmFsGuarded false (A_sm_fs o)) ∧
      SessHndlMultiWireRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
        realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
        (min qep (qs k + 4)) (qs k) oa_ram
        (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_fs
        (sessHndlMPrimAdvClasses ℓ X25519Pt MP w T_sess D_sessH (qs k) cSess) := by
  intro P MP n_h qDR qTot T_sess D_sessH cSess T R_sh B_A oa_sh
  have hLaw := lawful_x25519Pt
  have hPtF := x25519Pt_fixed_width
  obtain ⟨kPt, hkPt512, hPtEq⟩ := x25519Pt_fixed_width
  have hPtLe := x25519Pt_encode_le_512
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hSG := realSessionGroupAndKemOK hℓ
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  let qInst := Finset.sup (Finset.range qStart) qs
  let nAns := sessionGameAnsBound ℓ qep n_h
  let nIO := sessionIOBound ℓ qep n_h
  let counts := bhKindCounts b qStart qDR
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let c_min := modelStepCostMin S ℓ qep b qStart qs
  let T_adapt := cliTimeAdapted S ℓ qep b qStart qs T_A n_h
  let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
  let dfltCtx : PrefixCtx :=
    (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0)
  have hqk_le_qInst : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hqk_le_qDR : qs k ≤ qDR := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hqk_le_qTot : qs k ≤ qTot := by dsimp only [qTot]; omega
  have hnSessMin : sessionWireMin ≤ n_h := hnMin.trans (hndlCliWireBound_ge_self S b qStart n)
  have hnLeAns : n_h ≤ nAns := by dsimp only [nAns]; unfold sessionGameAnsBound; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hnLeIO : n_h ≤ nIO := hnLeAns.trans hnAnsLeIO
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hChMaxLeAns : 18 * ℓ + 2 ^ 26 ≤ nAns := by
    dsimp only [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega
  have hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ nIO :=
    le_trans (by dsimp only [n_h, hndlCliWireBound, keyIndReductionBudget]; omega) hnLeIO
  -- 1. Extract & register-compress external CLI adversary `p_A` (Bank `0`)
  obtain ⟨⟨Sp_A, r_A0, p_A0, dOut, hBitsA0, hRunA0⟩, hAllFitA⟩ := hA_ram
  obtain ⟨hHaltsA0, hCanonA0, hEqA0⟩ := hRunA0 () (by simp [BitCodec.encode])
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := by have := hWin.2; bound_solve
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := by have := hWin.1; bound_solve
  have hDA_lt192 : D_A < 2 ^ 192 := by unfold Fits ramLinkFactor at hFitsDA; omega
  obtain ⟨_, hBitsA', hHaltsA', hCanonA', hEvalEqA'⟩ :=
    compressAdvProg_spec p_A0 dOut () hDA_lt192 hBitsA0 hHaltsA0 hCanonA0
  let p_A := compressRAMProgram p_A0
  let r_A := compressedRegs p_A0
  have hBitsA_le : ramProgramBits p_A ≤ D_A := by dsimp only [p_A]; omega
  have hLenA_le : 6 * p_A.length ≤ D_A := (ramProgramBits_ge_six_mul_len p_A).trans hBitsA_le
  have hrA_le : r_A ≤ D_A := by
    have h4 := compressedRegs_le_four_mul p_A0; have h6 := ramProgramBits_ge_six_mul_len p_A0
    dsimp only [r_A]; omega
  have hrA_imm : flatRShift + r_A + 4096 < immCapC := by unfold flatRShift immCapC; omega
  have hEqA' : eqOnAnsAt (spec := BhCliGA S ℓ) (fun _ => nAns)
      (evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ())
      (cliGameAdversaryReassoc A) := by unfold eqOnAnsAt; rw [hEvalEqA']; exact hEqA0
  -- 2. Instantiate HNDL Hop-1 adapter `R₁` & Hop-2 prefix pack/wrapper `Rw`
  have hAddrB := cliAddrBudget_lt_bank_and_ramWidthOK S ℓ qep b qStart qs w n_h T_A hWin hW
  have hW_adapt : RAMWidthOK w (16 * ramTime c1_exec qTot nIO) nIO :=
    ramWidthOK_mono (Nat.mul_le_mul_left 16 hAddrB.2.2.1) le_rfl hW
  let H₁ := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hWin hS hℓ hW_adapt
  let R₁ := hndlHop1Transducer S ℓ qep b qStart qs w n_h hWin hS hℓ hW_adapt
  obtain ⟨hrR1, hRelocR1, hL1I, hL1H, hL1F, hTimeR1, hStepFuel1,
      ⟨InvL, ⟨hR1I_s, hR1I_c⟩, hR1H_sc, hR1F_sc⟩, hBundleA⟩ :=
    hndlHop1_flatStage1_bundle S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  obtain ⟨hQTotA, hKindA, hEqHop1⟩ := hBundleA A hA_inst hAllFitA
  have hAdvKind : ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
      RAMKindBudgetAt (BhCliGA S ℓ) w p_A T_A (fun _ => nAns) bhQueryKind T_A counts c_A0 := by
    refine ramKindBudgetAt_of_evalOracleRAM_qb (dOut := dOut) fun ki => ?_
    have hRes := isQueryBoundP_restrictAnsAt_of_qb (ansG := fun _ => nAns)
      (P' := fun q => (match q with | .inl _ => false | .inr gq => decide (bhQueryKind gq = ki)) = true)
      (fun q => by rcases q with u | gq <;> rfl) (cliGameAdversaryReassoc A) (hKindA ki)
    unfold eqOnAnsAt at hEqA'; rw [hEqA']
    exact isQueryBoundP_mono_pred hRes (fun q hq => by rcases q with u | gq <;> exact hq) le_rfl
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n_h hW
  have hW_comp := cliRAMWidthOK_comp_of_addrBudget S ℓ qep b qStart qs w T_A n_h hW
  have hW_sessIO := cliRAMWidthOK_sess_of_addrBudget S ℓ qep b qStart qs w T_A n_h hW hk
  let MP_args : ModelPrimArgs ℓ X25519Pt := mpArgsOfBundle MP
  obtain ⟨pack⟩ := hndlPrefixCompiledPack_closed S ℓ MP_args rfl qep w n_h hWin hLaw hPtF hP hSpqr
    hS hℓ hnSessMin b qStart qs hW_comp hk
  let Rw := hndlPrefixWrapTransducer S ℓ MP_args qep w n_h hWin hLaw hPtF hP hSpqr b qStart qs k
  obtain ⟨hRwr, hRwReloc, hRwLenSum, hDispRw⟩ :=
    hndlPrefixWrap_static_bounds S ℓ MP_args rfl qep w n_h hWin hLaw hPtF hP hSpqr b qStart qs hW_comp hk pack hnDhIO
  -- 3. Geometry & `RAMWidthOK` bounds
  have hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n_h) nIO := by
    have hTki := modelTimeKi_le_comp_part S ℓ qep b qStart qs T_adapt n_h
    refine ramWidthOK_mono ?_ le_rfl hW_model
    unfold modelAddrBudget sessionTimeH
    dsimp only [T_ki, T_adapt, cliTimeKi, qDR, qInst, qTot, nIO] at hTki ⊢; clear * - hTki; omega
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK hWin hℓ hqk_le_qInst hW_chain
  have hPowSub : ∀ j ≤ w, 2 ^ w = 2 ^ j * 2 ^ (w - j) := fun j hj => by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hj]
  have hPowEq : 2 ^ w = 16 * bankSz w := hPowSub 4 (le_trans (by decide) hWin.1)
  have hPow2Eq : 2 ^ w = 4 * 2 ^ (w - 2) := hPowSub 2 (le_trans (by decide) hWin.1)
  have hR1_mem_bank : ramTime c1_exec qTot nIO ≤ bankSz w := by
    have h1 := hAddrB.1; have h2 := hAddrB.2.2.1; unfold bankSz
    dsimp only [c1_exec, qTot, qDR, nIO] at h1 h2 ⊢; clear * - h1 h2; omega
  have hCompLt65 : (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * 65 < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by have := hWin.1; omega)) (ramWidthOK_lt_two_pow hW_comp)
  have hSR_bank : pack.S_R ≤ bankSz w := by
    have hSRle := pack.hSR_le; dsimp only [nIO] at hCompLt65 hSRle; clear * - hCompLt65 hSRle hPowEq; omega
  have hSlot768 : wordsFor w 768 ≤ sessionChainSlotWords w ℓ (qs k) nIO := (hBuf 768 (by omega)).1
  have hSlotQA := hBuf (n_h + nAns + 1) (by omega)
  have hBankQA : 1 + wordsFor w n_h ≤ bankSz w :=
    (Nat.add_le_add_left (wordsFor_mono w (by omega)) 1).trans (hBuf n_h (by omega)).2.2
  have hSlotG1 := hBuf (nIO + nAns + 2) (by omega)
  have hBankG1 : 1 + wordsFor w nIO ≤ bankSz w :=
    (Nat.add_le_add_left (wordsFor_mono w (by omega)) 1).trans (hBuf nIO (by omega)).2.2
  have hSlotCh := hBuf (18 * ℓ + 2 ^ 26) (by omega)
  have hSlotSess := hBuf (nIO + nAns + 1) (by omega)
  have hQTot_le_MR : qTot ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    unfold modelRAMTime ramTime ramTimeK ramQueryIOK ramTime0
    have hMul : qTot * 1 ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul (Nat.le_succ qTot) (Nat.succ_pos nIO)
    dsimp only [qTot, qDR] at hMul ⊢; clear * - hMul; omega
  have hQTot_lt_w : qTot < 2 ^ w := by clear * - hQTot_le_MR hCompLt65; omega
  have hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2) := by
    have hQ : qStart ≤ qTot := by dsimp only [qTot]; omega
    clear * - hQ hQTot_le_MR hCompLt65 hPow2Eq; omega
  have hQTot_imm : qTot < immCapC := lt_of_lt_of_le hQTot_lt_w (hPow192.trans (by unfold immCapC; decide))
  have hQK_lt_w : qs k < 2 ^ w := lt_of_le_of_lt hqk_le_qTot hQTot_lt_w
  have hQK_imm : qs k < immCapC := lt_of_le_of_lt hqk_le_qTot hQTot_imm
  have hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have hDA_lt_w : D_A < 2 ^ w := by unfold Fits ramLinkFactor at hFitsDA; clear * - hFitsDA; omega
    exact lt_of_le_of_lt ((advQuerySitesAux_len_le 0 p_A).trans (by omega)) hDA_lt_w
  have hPhaseSitesFit : ∀ {r0 : ℕ} (p0 : RAMProgram r0), p0.length ≤ 2510000 →
      (advQuerySitesAux 0 p0).length < 2 ^ w := fun p0 hp0 =>
    lt_of_le_of_lt ((advQuerySitesAux_len_le 0 p0).trans hp0) (lt_of_lt_of_le (by decide) hPow64)
  have hMPrimFit_raw := mprimFit_of_wExec_and_widthOK (Pt := X25519Pt) (ℓ := ℓ) (w := w) (nIO := nIO)
    (M := cliAddrBudget S ℓ qep b qStart qs T_A n_h) (W_exec := pack.W_R_exec) hWin hW
    (by
      have hSplitSlack := pack.hSplitSlack
      have h1 : 12 * pack.W_R_exec ≤ T_ki := by
        dsimp only [T_ki]; unfold cliTimeKi modelTimeKi
        dsimp only [c_min, qTot, qDR, nIO] at hSplitSlack ⊢; clear * - hSplitSlack; omega
      have h2 := modelTimeKi_le_comp_part S ℓ qep b qStart qs T_adapt n_h
      have hModMono : modelAddrBudget S ℓ qep b qStart qs T_adapt n_h ≤
          cliAddrBudget S ℓ qep b qStart qs T_A n_h := le_rfl
      unfold modelAddrBudget at hModMono
      dsimp only [T_ki, T_adapt, cliTimeKi, qDR, qInst, qTot, nIO] at h1 h2 hModMono ⊢
      clear * - h1 h2 hModMono; omega)
    (by dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega)
  -- 4. Build `FlatCliSpec` at `qPredSess := fun _ => True`
  let T_R1_tot := ramTime c1_exec qTot nIO
  let T_R2_tot := pack.T_split + 9 * (2 * c_min) + (16 + hndlPrefixWrapDelta ℓ qep n_h) * (counts 0 + counts 1 + 1)
  let stepMax := hndlHop1StepMax w S ℓ b qStart nIO
  let InvR1 : ℕ → (Fin 2 → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop :=
    fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ =>
      InvL fuelA rem₀ snap₁ ∧ (∀ ki : Fin 2, rem₀ ki ≤ rem₁ ki) ∧
      qP1 = 0 ∧ wP1 = 0 ∧ fuelA ≤ qG1 ∧ rem₀ 0 * stepMax 0 + rem₀ 1 * stepMax 1 + R₁.tFin ≤ tR1
  have hShortNEMPrim := shortAnsNonemptyAt_mprim hPtLe MP hP hSpqr
  have hShortNESess := shortAnsNonemptyAt_sessGA ℓ (nAns := nAns) (by
    dsimp only [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega)
  have hNEChal : ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) := fun q => by
    rcases q with pq | sq
    · obtain ⟨a, ha⟩ := hShortNEMPrim pq; exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _).2 ha⟩
    · obtain ⟨a, ha⟩ := hShortNESess sq; exact ⟨a, (shortAnsAt_sum_inr_iff _ _ _ _).2 ha⟩
  have hParts := hndlPrefixWrap_spec_parts S ℓ MP_args qep w n_h hWin hLaw hPtF hP hSpqr hℓ
    b qStart qs k flip pack hSR_bank hNEChal hnDhIO
  have hR1Mem : ∀ s : Finset ℕ, (∀ a ∈ s, a < T_R1_tot) → ∀ a ∈ s, a < bankSz w :=
    fun s hs a ha => lt_of_lt_of_le (hs a ha) hR1_mem_bank
  have hSumStep : counts 0 * stepMax 0 + counts 1 * stepMax 1 = ∑ ki : Fin 2, counts ki * stepMax ki := by
    simp [Fin.sum_univ_two]
  have hSpec_true : FlatCliSpec G_geom p_A dOut T_A qTot Sp_A n_h nAns (fun _ => nAns) bhQueryKind counts R₁ hrR1
      (adapterWire S ℓ) qTot T_R1_tot 0 qTot 0 nIO nAns (hndlBhAnsBudget S ℓ b qStart) bhQueryKind
      counts 0 (fun _ => False) (fun _ => 1) (fun g0q k₁ => k₁ = bhQueryKind g0q) 0 (fun _ => False)
      Rw hRwr (prefixWire S ℓ X25519Pt) dfltCtx flip qTot qTot T_R2_tot (2 * c_min) (qs k)
      pack.W_R_exec (18 * ℓ + 2 ^ 26) nIO nAns (fun _ => nAns) (fun _ => True)
      InvR1 (hndlWrapInvPre pack) (hndlWrapInvPaused pack) (hndlWrapInvDone pack)
      (hndlWrapInvPost pack) (hndlWrapInvFin pack) :=
    { hWire1 := flatCliR1WireOK_adapterWire S ℓ, hWire2 := flatModelWireOK_prefixWire S ℓ dfltCtx rfl
      hLawG0 := lawful_bhCliGA_domain S ℓ, hLawG1 := lawful_bhGA_domain S ℓ
      hGameQ0Pos := bhCliGA_encode_pos S ℓ, hGameQ1Pos := bhGA_encode_pos S ℓ
      hLawMPrim := lawful_mPrimG_domain ℓ X25519Pt hLaw, hLawSess := lawful_sessG_domain ℓ
      hShortNEMPrim := hShortNEMPrim, hShortNEG1 := shortAnsNonemptyAt_hndlBh S ℓ b qStart
      hShortNESess := hShortNESess, hAnsALe := fun _ => le_rfl
      hAdvHalts := hHaltsA', hAdvCanon := hCanonA', hAdvKind := hAdvKind
      hSlot768 := hSlot768, hSlotQA := hSlotQA.1
      hFitQA := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotQA.2.1), hBankQA := hBankQA
      hSlotG1 := hSlotG1.1, hFitG1 := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotG1.2.1)
      hBankG1 := hBankG1
      hAnsG1Le := fun g1q _ => hndlBhAnsBudget_le_sessionGameAnsBound S ℓ qep b qStart n g1q
      hSlotCh := hSlotCh.1, hFitCh := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotCh.2.1)
      hSlotSess := (wordsFor_mono w (by omega)).trans hSlotSess.1
      hFitSess := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotSess.2.1)
      hAnsSessLe := fun _ _ _ => le_rfl
      hFitFuelA := hQTot_lt_w, hFitFuel1 := hQTot_lt_w, hFitFuel2 := hQTot_lt_w, hFitQGSess := hQK_lt_w
      hFuelASmall := hQTot_imm, hFuel1Small := hQTot_imm, hFuel2Small := hQTot_imm, hQGSessSmall := hQK_imm
      hASitesFit := hASitesFit
      hR1InitSitesFit := hPhaseSitesFit R₁.initP (hL1I.trans (by decide))
      hR1HandleSitesFit := hPhaseSitesFit R₁.handleP (hL1H.trans (by decide))
      hR1FinSitesFit := hPhaseSitesFit R₁.finishP (hL1F.trans (by decide))
      hR2InitSitesFit := hPhaseSitesFit Rw.initP (by dsimp only [Rw]; omega)
      hR2PreSitesFit := hPhaseSitesFit Rw.handlePreP (by dsimp only [Rw]; omega)
      hR2CDSitesFit := hPhaseSitesFit Rw.chDoneP (by dsimp only [Rw]; omega)
      hR2ResSitesFit := hPhaseSitesFit Rw.resumeP (by dsimp only [Rw]; omega)
      hR2PostSitesFit := hPhaseSitesFit Rw.handlePostP (by dsimp only [Rw]; omega)
      hR2FinSitesFit := hPhaseSitesFit Rw.finishP (by dsimp only [Rw]; omega)
      hMPrimFit := fun pq hOr => hMPrimFit_raw pq (hOr.resolve_right (by omega))
      hInvW := ⟨fun _ _ _ _ _ _ _ _ h => h.2.2.1.le,
        fun _ _ _ _ _ _ h => h.2.2.2.2.2, fun _ _ _ _ _ _ h => h.2.2.2.2,
        fun _ _ _ _ h => h.2.2.2.2.2.2.2, fun _ _ _ _ _ _ h => h.2.2.2.2.2,
        fun _ _ _ _ h => h.2.2.2.2.2.2.2⟩
      hR1InitKindBound := fun _ hF => False.elim hF
      hR1Init :=
        ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly (Nat.zero_le _) hR1Mem
            (fun _ _ ⟨_, bq, hEq⟩ => ⟨bq, hEq⟩)
            (fun _ _ tU qG htU hqG hI => by
              have hqG0 : qG = 0 := by omega
              subst hqG0
              refine ⟨by dsimp only [R₁, n_h, T_R1_tot, c1_exec, qTot, qDR, nIO] at htU hTimeR1 ⊢
                         clear * - htU hTimeR1; omega,
                le_rfl, Nat.zero_le _, le_rfl, le_rfl, fun rem₁' hDec => ?_⟩
              rw [remDecN_zero_eq hDec]
              exact ⟨hI, fun _ => le_rfl, rfl, rfl, le_rfl,
                by dsimp only [R₁, n_h, T_R1_tot, c1_exec, qTot, qDR, nIO, counts, stepMax] at htU hTimeR1 hSumStep ⊢
                   clear * - htU hTimeR1 hSumStep; omega⟩)
            hR1I_s hR1I_c,
         ramPhaseCanonQueriesWhere_of_zeroQ _ hR1I_s⟩
      hR1HandleKindBound := fun _ rem₀ _ _ _ _ rem₁ _ g0q hInv hPos _ k₁ hk₁ => by
        subst hk₁; have := hInv.2.1 (bhQueryKind g0q); omega
      hR1Handle := fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hInv hPos hLen => by
        obtain ⟨hInvL, hRemLe, rfl, rfl, hQG1, hTR1⟩ := hInv
        obtain ⟨hSH, hCH⟩ := hR1H_sc fuelA rem₀ snap₁ g0q hInvL hPos hLen
        have hFuelLe := hStepFuel1 g0q hLen
        have hFuelPos : 1 ≤ stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game g0q := by
          by_contra h0; have ht0 : stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game g0q = 0 := by omega
          rw [ht0] at hSH; obtain ⟨_, _, hRun0⟩ := hSH; exact hRun0
        dsimp only; revert hSH hCH hFuelLe hFuelPos
        generalize stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game g0q = tH
        intro hSH hCH hFuelLe hFuelPos
        refine ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly hFuelPos hR1Mem
          (fun _ _ ⟨bq, _, _, _, hEq⟩ => ⟨bq, hEq⟩)
          (fun _ _ tU qG htU hqG hP => by
            obtain ⟨hOutLen, hEnc, hInvL'⟩ := hP
            have hStepLe := htU.trans hFuelLe
            have hUpdT := fin2_update_weighted_add rem₀ stepMax (bhQueryKind g0q) hPos
            dsimp only [stepMax, nIO, n_h] at hStepLe hUpdT hTR1 ⊢
            refine ⟨by clear * - hStepLe hUpdT hTR1; omega, le_rfl, by omega, hqG, le_rfl,
              hOutLen, hEnc.symm, fun rem₁' hDec => ⟨hInvL', ?_, rfl, rfl, by omega,
                by dsimp only [stepMax, nIO, n_h]; clear * - hStepLe hUpdT hTR1; omega⟩⟩
            have hqCases : qG = 0 ∨ qG = 1 := by omega
            intro ki
            by_cases heq : ki = bhQueryKind g0q
            · subst heq; rcases hqCases with rfl | rfl
              · rw [remDecN_zero_eq hDec, Function.update_self]; exact (Nat.sub_le _ _).trans (hRemLe _)
              · rw [remDecN_one_eq (fun _ h => h) hDec]; simp only [Function.update_self]
                exact Nat.sub_le_sub_right (hRemLe _) 1
            · rcases hqCases with rfl | rfl
              · rw [remDecN_zero_eq hDec, Function.update_of_ne heq]; exact hRemLe ki
              · rw [remDecN_one_eq (fun _ h => h) hDec]; simp only [Function.update_of_ne heq]; exact hRemLe ki)
          hSH hCH, ramPhaseCanonQueriesWhere_mono (fun _ _ ⟨bq, hK, hL, hRL, hEq⟩ => Or.inr ⟨bq, hK, hL, hRL, hEq⟩) hCH⟩
      hR1FinKindBound := fun _ _ _ _ _ _ _ _ _ _ hF => False.elim hF
      hR1Fin := fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hInv => by
        obtain ⟨hInvL, _, rfl, rfl, _, hTR1⟩ := hInv
        obtain ⟨hSF, hCF⟩ := hR1F_sc fuelA rem₀ snap₁ b₁ hInvL
        exact ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly (Nat.zero_le _) hR1Mem
            (fun _ _ ⟨_, bq, hEq⟩ => ⟨bq, hEq⟩)
            (fun _ _ tU qG htU hqG hDec => ⟨by clear * - htU hTR1; omega, le_rfl, by omega, hqG, le_rfl, hDec⟩)
            hSF hCF, ramPhaseCanonQueriesWhere_of_zeroQ _ hSF⟩
      hR2Init := hParts.1, hR2Pre := hParts.2.1, hR2CD := hParts.2.2.1
      hR2Res := hParts.2.2.2.1, hR2Post := hParts.2.2.2.2.1
      hR2DoneToFin := fun _ _ _ _ h =>
        ⟨h.1, h.2.1, by have := h.2.2.1; omega, ⟨qTot, le_rfl, h.2.2.2.1⟩, h.2.2.2.2⟩
      hR2PostToFin := fun fuel _ _ _ _ _ h =>
        ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, ⟨fuel, h.1, h.2.1.2.2.2⟩,
          by have := h.2.2.1; omega, by rcases h.2.2.2.1 with hU | hK <;> omega,
          by have := h.2.2.2.2.1; omega, h.2.2.2.2.2⟩
      hR2Fin := hParts.2.2.2.2.2 }
  -- 5. Code length, time budget, and FS-guarded `FlatSessBaseEnv` transplant
  have hCodeLen : flatCliProlLen true p_A R₁ Rw + flatCliSubLen p_A R₁ Rw < 3 * 2 ^ 193 := by
    unfold flatCliProlLen flatCliSubLen flatCliSubQRetOff
    have hL := fun {r0 : ℕ} (p0 : RAMProgram r0) => relocCallUnit2ALen_le_linear p0
    have hA1 := advUnitLenF_le p_A
    have hQ0 := hL R₁.initP; have hQ1 := hL R₁.handleP; have hQ2 := hL R₁.finishP
    have hP0 := hL Rw.initP; have hP1 := hL Rw.handlePreP; have hP2 := hL Rw.chDoneP
    have hP3 := hL Rw.resumeP; have hP4 := hL Rw.handlePostP; have hP5 := hL Rw.finishP
    have h1I : R₁.initP.length ≤ 100000 := hL1I.trans (by decide)
    have h1H : R₁.handleP.length ≤ 100000 := hL1H.trans (by decide)
    have h1F : R₁.finishP.length ≤ 100000 := hL1F.trans (by decide)
    simp only [↓reduceIte]
    dsimp only [Rw] at hP0 hP1 hP2 hP3 hP4 hP5 ⊢
    clear * - hA1 hQ0 hQ1 hQ2 hP0 hP1 hP2 hP3 hP4 hP5 hLenA_le h1I h1H h1F hRwLenSum hDA_lt192
    omega
  have hTimeBudget :
      flatCliTotalTime w 58 512 T_A qTot T_R1_tot 0 qTot 0 T_R2_tot (2 * c_min) (qs k) pack.W_R_exec
        n_h nAns nIO nAns (18 * ℓ + 2 ^ 26) nIO nAns true p_A R₁ Rw + 18 * (0 + 2 * c_min) + 16 ≤
      T_ki + qs k * (84 * (nIO + 1) + 1600) + 1000 := by
    have hCountsSum : counts 0 + counts 1 ≤ 2 * qTot := by
      dsimp only [counts, qTot]; unfold bhKindCounts; dsimp only; bound_solve
    have hDispA : advDispFuel (advQuerySitesAux 0 p_A).length ≤ 192 :=
      advDispFuel_le_of_lt_pow (by decide) (lt_of_lt_of_le hASitesFit hPow192)
    have hDispR1 : flatCliDispR1 R₁ ≤ 17 := by
      unfold flatCliDispR1
      have hMk : ∀ {r0} (p0 : RAMProgram r0), p0.length ≤ 100000 →
          advDispFuel (advQuerySitesAux 0 p0).length ≤ 17 := fun p0 hp0 =>
        advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt ((advQuerySitesAux_len_le 0 p0).trans hp0) (by decide))
      have h0 := hMk R₁.initP (hL1I.trans (by decide))
      have h1 := hMk R₁.handleP (hL1H.trans (by decide))
      have h2 := hMk R₁.finishP (hL1F.trans (by decide)); omega
    have hTR2_le : T_R2_tot ≤ pack.T_split + 9 * (2 * c_min) + (8 * nIO + 112) * qTot + (4 * nIO + 56) := by
      have hMul : (16 + hndlPrefixWrapDelta ℓ qep n_h) * (counts 0 + counts 1 + 1) ≤
          (4 * nIO + 56) * (2 * qTot + 1) := by
        unfold hndlPrefixWrapDelta; change (16 + (nIO + 120)) * (counts 0 + counts 1 + 1) ≤ _; bound_solve
      have hExp : (4 * nIO + 56) * (2 * qTot + 1) = (8 * nIO + 112) * qTot + (4 * nIO + 56) := by nat_ring
      dsimp only [T_R2_tot]; clear * - hMul hExp; omega
    have hWords512 : wordsFor w 512 ≤ 8 := by
      have hw64 := hWin.1; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      have := Nat.div_lt_of_lt_mul (m := 512 + w - 1) (n := w) (k := 9) (by omega); omega
    have hDivIO : nIO / w ≤ nIO := by bound_solve
    have hDivAns : nAns / w ≤ nIO := by bound_solve
    have hDivCh : (18 * ℓ + 2 ^ 26) / w ≤ nIO := by bound_solve
    have hG1Step : flatCliR1G1StepCost w nIO nAns R₁ ≤ 106 * nIO + 194 := by unfold flatCliR1G1StepCost; omega
    have hAdvStep : flatCliAdvQCost n_h nAns p_A ≤ 84 * nIO + 484 := by unfold flatCliAdvQCost; omega
    have hResOv : flatCliResumeOverhead nIO nAns R₁ ≤ 42 * nIO + 334 := by unfold flatCliResumeOverhead; omega
    have hSt1Fix : flatCliStage1Fixed w 512 n_h nIO (18 * ℓ + 2 ^ 26) true ≤ 106 * nIO + 17108 := by
      unfold flatCliStage1Fixed; simp only [↓reduceIte]; omega
    have hGlueSum :
        flatCliStage1Fixed w 512 n_h nIO (18 * ℓ + 2 ^ 26) true +
          flatCliR1G1StepCost w nIO nAns R₁ * qTot + flatCliAdvQCost n_h nAns p_A * qTot +
          2 * ((8 * nIO + 112) * qTot + (4 * nIO + 56)) +
          flatCliResumeOverhead nIO nAns R₁ + 200 + 16 ≤ linkOverhead qTot nIO := by
      have h1 := Nat.mul_le_mul_right qTot hG1Step; have h2 := Nat.mul_le_mul_right qTot hAdvStep
      have h3 : (106 * nIO + 194) * qTot + (84 * nIO + 484) * qTot + 2 * ((8 * nIO + 112) * qTot) =
          (206 * nIO + 902) * qTot := by nat_ring
      have h4 : (206 * nIO + 902) * qTot ≤ (1024 * (nIO + 1)) * qTot := by bound_solve
      have h5 : flatCliStage1Fixed w 512 n_h nIO (18 * ℓ + 2 ^ 26) true +
          2 * (4 * nIO + 56) + flatCliResumeOverhead nIO nAns R₁ + 200 + 16 ≤ 1024 * (nIO + 1) := by
        clear * - hSt1Fix hResOv hnIO_ge_28; bound_solve
      have h6 : 1024 * (nIO + 1) * qTot + 1024 * (nIO + 1) = linkOverhead qTot nIO := by unfold linkOverhead; nat_ring
      clear * - h1 h2 h3 h4 h5 h6; omega
    have hDispRw2 : flatCliDispR2 Rw ≤ 22 := hDispRw
    have hPrimMul : flatCliPrimStepCost2 58 Rw * (2 * c_min) + 18 * (2 * c_min) + 2 * (9 * (2 * c_min)) ≤
        600 * (2 * c_min + 2 * c_min) := by
      have hPrim2 : flatCliPrimStepCost2 58 Rw ≤ 275 := by unfold flatCliPrimStepCost2; clear * - hDispRw2; omega
      have h1 := Nat.mul_le_mul_right (2 * c_min) hPrim2; omega
    have hSessMul : flatCliSessStepCost nIO nAns Rw * qs k ≤ qs k * (84 * (nIO + 1) + 1600) := by
      have hSessStep : flatCliSessStepCost nIO nAns Rw ≤ 84 * (nIO + 1) + 1600 := by
        unfold flatCliSessStepCost; clear * - hDispRw2 hnAnsLeIO; omega
      rw [Nat.mul_comm (qs k)]; exact Nat.mul_le_mul_right (qs k) hSessStep
    have hSplitSlack := pack.hSplitSlack
    unfold flatCliTotalTime flatCliRemTime; dsimp only [T_ki]; unfold cliTimeKi modelTimeKi cliTimeAdapted
    dsimp only [T_R1_tot, c1_exec, c_min, qTot, qDR, nIO, n_h] at hSplitSlack hGlueSum hPrimMul hSessMul hTR2_le ⊢
    clear * - hSplitSlack hGlueSum hPrimMul hSessMul hTR2_le; omega
  have hQP_cPref : 0 + 2 * c_min ≤
      cliAdapterStepCostMin S ℓ b qStart qDR + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs := by
    have : c_min ≤ modelAdvKMPrimCap S ℓ qep b qStart qs := Nat.min_le_left _ _; omega
  have hQP_Tki : 0 + 2 * c_min ≤ T_ki := by
    dsimp only [T_ki, c_min]; unfold cliTimeKi modelTimeKi; dsimp only; omega
  let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ X25519Pt MP (SessGA ℓ))
    (flatCliStage1Raw w T_A qTot qTot p_A R₁ (adapterWire S ℓ) Rw (prefixWire S ℓ X25519Pt) dfltCtx))
  let A_sm_ram : FlatCliCtx (BhCliGA S ℓ) (BhGA S ℓ) r_A R₁.r Rw.r → SessAdv ℓ := fun o =>
    flatAbortLongQueries nIO false
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        (flatCliStage2Comp w T_A qTot Sp_A n_h (fun _ => nAns) p_A bhQueryKind counts R₁ (adapterWire S ℓ)
          qTot T_R1_tot 0 qTot 0 nIO (hndlBhAnsBudget S ℓ b qStart) bhQueryKind counts 0
          (fun _ => False) (fun _ => 1) (fun g0q k₁ => k₁ = bhQueryKind g0q) 0 (fun _ => False)
          Rw (prefixWire S ℓ X25519Pt) flip (2 * c_min) (qs k) qTot
          InvR1 (hndlWrapInvPaused pack) (hndlWrapInvDone pack) o))
  let A_sm_fs : FlatCliCtx (BhCliGA S ℓ) (BhGA S ℓ) r_A R₁.r Rw.r → SessAdv ℓ :=
    fun o => guardPostCorrSm (A_sm_ram o)
  let SnapSync : RAMSnapshot Rw.r → Bool → Prop := fun sn c =>
    RAMDataFits w sn.data ∧ sn.data.regs s7 = if c then 1 else 0
  have hLawM := lawful_mPrimG_domain ℓ X25519Pt hLaw
  have hLawS := lawful_sessG_domain ℓ
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hGuardEq : ∀ o, eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns) (A_sm_fs o) (A_sm_ram o) := fun o =>
    eqOnAnsAt_guardPostCorrSm_of_smFsGuardedShort (hybImpl (w := w) MP) (hybImpl_shortAnsAt MP hPtLe hP hSpqr) _
      (flatCliStage2Comp_smFsGuardedShort hSpec_true SnapSync
        (fun fuel _ _ _ _ snap₂ gq corr hIP _ hG1Len hSync => by
          obtain ⟨hFuelLe, ⟨hMemSnap, _, _, s, hI2, hR2⟩, _, _, _, _⟩ := hIP
          exact hndlPrefixWrap_handlePost_smFsGuardedShort S ℓ MP_args qep w n_h hWin hLaw hPtF hP hSpqr hℓ
            b qStart qs k pack hSR_bank hNEChal hnDhIO fuel snap₂ s gq corr (by omega) hI2 hR2 hMemSnap hG1Len hSync.1 hSync.2)
        (fun _ _ _ snap₂ b₂ corr hIF => by
          obtain ⟨hMemSnap, hDFSnap, _, ⟨m, hmLe, s, hI2, hR2⟩, _, _, _, _⟩ := hIF
          obtain ⟨⟨_, _, hH⟩, hCnt, hWds, hCan⟩ := pack.hFin m (proj12 snap₂) s b₂ flip hmLe hI2 hR2 hMemSnap
          obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := proj8 snap₂)
            (ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH) hCnt hWds hCan
          obtain ⟨_, hCan8, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDFSnap hFlat4 hCan4
          exact evalRAMPhase_smFsGuardedShort_of_flat1 (nIO := nIO) hLawM hLawS hCan8 trivial (fun _ _ _ => trivial))
        (fun gq _ _ _ _ snap₂ hIP => by
          obtain ⟨⟨hPau, hLen, hMemSnap, hDFSnap, hs7Snap, pv, s, hIP', hRP⟩, _, _, _, _⟩ := hIP
          obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj12 snap₂) pv s flip hPau hLen hIP' hRP hMemSnap
          obtain ⟨hFlat4, hCan4, _⟩ := wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17) hw0 hCap217 hQLe
            (ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)) hCnt hWds hCan
          obtain ⟨hFlat8, hCan8, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDFSnap hFlat4 hCan4
          exact evalRAMPhase_smFsGuardedShort_of_flat1 (nIO := nIO) hLawM hLawS hCan8 (Or.inl rfl)
            fun _ _ hEv => by
              obtain ⟨_, _, _, _, _, hDF', hs7'⟩ := support_evalRAMPhase_of_haltsFlat hFlat8 _ hEv
              exact Or.inr ⟨hDF', hs7'.trans hs7Snap⟩)
        o)
  let E := flatCliSession_baseEnv_on (c_adaptReloc := 129000000) (c_prefReloc := 1600000000)
    (c_pref := cliAdapterStepCostMin S ℓ b qStart qDR + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs)
    MP hLaw kPt hkPt512 hPtEq hP hSpqr hWin hℓ hqk_le_qInst (hq32 k hk) hnSessMin hW_chain
    G_geom p_A dOut bhQueryKind counts R₁ hrR1 (adapterWire S ℓ) bhQueryKind counts
    (fun _ => False) (fun _ => 1) (fun g0q k₁ => k₁ = bhQueryKind g0q) (fun _ => False)
    Rw hRwr (prefixWire S ℓ X25519Pt) dfltCtx flip hSpec_true hrA_imm hCodeLen hBitsA_le
    hRelocR1 hRwReloc hQP_cPref hQP_Tki hTimeBudget
  let E_fs : Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3.FlatSessBaseEnv
      MP (w := w) (n := n_h) (qep := qep) (q := qs k) (qInst := qInst) (T_ki := T_ki)
      (D_base := ramLinkFactor * D_A + 2 * 129000000 + 1600000000 + flatCliProlSubGlue)
      (c_pref := cliAdapterStepCostMin S ℓ b qStart qDR + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs) oa_ram A_sm_fs :=
    { E with
      hBaseAq := fun o ho => makesAtMostQueries_guardPostCorrSm (A_sm_ram o) (qs k) (E.hBaseAq o ho)
      hBaseFit := fun o ho => allGameQueriesFit_guardPostCorrSm nIO (A_sm_ram o) (E.hBaseFit o ho)
      hStage2Eq_adv := fun W_leaf _ _ bChal p hp => (E.hStage2Eq_adv W_leaf bChal p hp).trans (hGuardEq p.1).symm
      hStage2Eq_coin := fun p hp => (E.hStage2Eq_coin p hp).trans (hGuardEq p.1).symm }
  let C_caps := dynSessionFlatRelocCaps_tight33 (Pt := X25519Pt) hℓ hPtF
    realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT hWin hW_sessIO
  have hCMax := dynSessionFlatRelocCaps_tight33_maxPathReloc_le (Pt := X25519Pt) hℓ hPtF
    realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT hWin hW_sessIO
  have hSpecsAll := sessionRedsPhaseSpecs_to_allCapBudget (Pt := X25519Pt)
    (dynSessionRAMRedsTight_phaseSpecs_closed_ans (nAns_sess := nAns) hWin hLaw hPtF
      (hnSessMin.trans hnLeIO) hℓ (hq32 k hk) hW_sessIO
      (by dsimp only [nAns]; unfold sessionGameAnsBound; omega)
      realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT)
  have hPure_raw := flatSessMixMapsPurePreds E_fs C_caps hSpecsAll
  have hDEq : (ramLinkFactor * D_A + 2 * 129000000 + 1600000000 + flatCliProlSubGlue) +
        C_caps.maxPathReloc + flatSessChainGlue =
      ramLinkFactor * D_A + 2 * 129000000 + 1600000000 + C_caps.maxPathReloc + flatCliSessGlue := by
    unfold flatCliSessGlue; omega
  rw [hDEq] at hPure_raw
  have hDLe : ramLinkFactor * D_A + 2 * 129000000 + 1600000000 + C_caps.maxPathReloc +
      flatCliSessGlue ≤ D_sessH := by
    have hG : flatCliSessGlue ≤ 7000000 := by decide
    dsimp only [C_caps, D_sessH]; clear * - hCMax hG; omega
  have hcSessEq : (cliAdapterStepCostMin S ℓ b qStart qDR +
        2 * modelAdvKMPrimCap S ℓ qep b qStart qs) + sessionPrimCap ℓ qep qInst = cSess := by
    dsimp only [cSess, qDR, qInst]; unfold cliSessMPrimCap modelSessMPrimCap; dsimp only; omega
  have hPure_fs := sessMixMapsPurePreds_mono_D hDLe (by rwa [hcSessEq] at hPure_raw)
  obtain ⟨WF, Kc, hSessLink, hSlotWF, hKcSlot⟩ :=
    exists_tightSessionRAMLinkWAbs_slotProps (Pt := X25519Pt) (ℓ := ℓ) (w := w) (n := nIO)
      hSG.plain_bound hLaw hPtF hWin (hnSessMin.trans hnLeIO)
  have hInjEncT : Function.Injective x25519EncT := fun a b hab =>
    Option.some.inj ((hSG.dec_enc a).symm.trans (hab ▸ hSG.dec_enc b))
  have hMapEq := funext fun y : FlatCliCtx (BhCliGA S ℓ) (BhGA S ℓ) r_A R₁.r Rw.r =>
    dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt (ℓ := ℓ) (Pt := X25519Pt)
      hWin.1 nIO realPEParams.C realPEParams.Q.K y.1.1 y.1.2.1 x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k)
  have hHndlCls := sessHndlMultiWireRedsInClasses_of_sessMixMapsInPreds_clamped MP
    realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
    qep (qs k) w T_sess D_sessH cSess oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_fs
    (sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs hSessLink realPEParams.C realPEParams.Q.K
      x25519Dh x25519EncPt x25519EncT x25519DecT hInjEncT hSG.plain_bound (hq32 k hk) hW_sessIO
      (hSlotWF realPEParams.C qep (qs k)) (hKcSlot realPEParams.C qep (qs k))
      (sessMPrimLeafPredsEqOn_closedW ℓ X25519Pt MP w (sessionTimeH ℓ qep qInst T_ki n_h) D_sessH (qs k) cSess)
      oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_fs
      E_fs.hBaseAq E_fs.hBaseFit (hMapEq.symm ▸ hPure_fs))
  -- 6. Couple `(oa_sh, R_sh.eval2)` ↔ `(oa_ram, A_sm_fs)` under `gameRTrackHalted`
  let B_raw : OracleComp (unifSpec + BhGA S ℓ) Bool :=
    simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
      (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
        (fun _ => evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ()) () qTot)
  have hEqARaw : eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart) B_A B_raw := by
    refine (hEqHop1 X hP).trans ?_
    let P_bh := hndlBhGoodAns w S ℓ b qStart
    have hHandlePost : ∀ m rem snap gq, InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) →
        (BitCodec.encode gq).length ≤ n_h →
        ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
              (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) snap (BitCodec.encode gq)))),
          ShortAnsAt (BhCliGA S ℓ) (fun _ => nAns) gq ((adapterWire S ℓ).game.decR gq pr.1) ∧
          InvL m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) pr.2 := fun m rem snap gq hI hP0 hL pr hpr => by
      obtain ⟨hLenOut, hEnc, hI'⟩ := r1_evalKernel_post_of_stepAt_hndl S ℓ b qStart w _ 1 H₁.w0.S_mem
        MP R₁.handleP P_bh (fun _ _ h => h.1) hPtLe hP hSpqr (hR1H_sc m rem snap gq hI hP0 hL).1 pr hpr
      exact ⟨by unfold ShortAnsAt; rw [← hEnc, List.length_append]; exact Nat.add_le_add_left hLenOut _, hI'⟩
    have hAdvCliA := advCliBoundedRes_of_counts n_h nAns (cliGameAdversaryReassoc A) qTot counts hQTotA hKindA hAllFitA
    have hAdvCliP : AdvCliBoundedRes n_h nAns
        (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) (fun _ => nAns))
          (evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ())) qTot counts := by
      unfold eqOnAnsAt at hEqA'; rw [hEqA']; exact hAdvCliA
    dsimp only [B_raw]; unfold OracleRAMTransducer.evalKernel; simp only [simulateQ_bind]
    refine bind_eq_of_mem_support _ _ _ fun pr0 hpr0 => ?_
    have hInv0 : InvL qTot counts pr0.2 :=
      r1_evalKernel_post_of_stepAt_hndl S ℓ b qStart w R₁.tInit 0 H₁.w0.S_mem MP R₁.initP
        P_bh (fun _ _ h => h.1) hPtLe hP hSpqr hR1I_s pr0 hpr0
    rw [runRAMHandleLoop_r1_factor MP R₁ P_bh InvL hHandlePost _ qTot counts pr0.2 hInv0 hAdvCliA,
        runRAMHandleLoop_r1_factor MP R₁ P_bh InvL hHandlePost _ qTot counts pr0.2 hInv0 hAdvCliP]
    unfold eqOnAnsAt at hEqA'; rw [hEqA']
  obtain ⟨hSessQB, hDeq_sh_k⟩ :=
    hndlPrefixWrap_kernel_coupling_closed S ℓ MP qep w n_h hWin hLaw hPtF hP hSpqr hℓ
      b qStart qs k hk flip (hq32 k hk) pack hSR_bank hNEChal hnDhIO hwInst
      (cliDslBA_hop1_perInstanceQueryBounds S ℓ (guardPostCorrCli A) b qStart qs
        (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA_inst)).2
      (targetFsGuarded_cliDslBA_hop1_guardPostCorrCli S ℓ b qStart A)
      (cliDslBA_hop1_allQueriesFit S ℓ qep n_h b qStart (guardPostCorrCli A)
        (allQueriesFit_cliGameAdversaryReassoc_guardPostCorrCli n_h A hAllFitA)).1
      hEqARaw
  obtain ⟨J_flat, hJF1, hJF2, hJF_supp⟩ :=
    flatCliSession_honest_coupling_pred MP hPtLe hP hSpqr hSpec_true (SessHonestAns ℓ)
      (sessHonestAns_imp_short S)
      (hndlPrefixWrap_noAbortPred S ℓ MP MP_args rfl qep w n_h hWin hLaw hPtF hP hSpqr hℓ b qStart qs k flip pack hSR_bank hNEChal hnDhIO)
      hSessQB
  let mkG (idA idB : IdentityKey) (spk : BitVec 256) (adv : SessAdv ℓ) :=
    Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
      (sessionSchemeFixedSpk (paramsIdsWithSpqr realPEParams.C
        (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K) idA idB) ℓ spk)
      3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) adv
  have hDeq_k_fs := deq_bind_of_joint J_flat hJF1 hJF2
    (fun o => mkG o.1.1 o.1.2.1 o.1.2.2
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (SessGA ℓ))
        (Rw.eval2Kernel w RAMMacros.none (prefixWire S ℓ X25519Pt) o.2 flip qTot)))
    (fun o => mkG o.1.1 o.1.2.1 o.1.2.2 (A_sm_fs o))
    fun p hp => by
      obtain ⟨hCtx, hEqP⟩ := hJF_supp p hp
      rcases p with ⟨⟨⟨idA₁, idB₁, s₁⟩, m₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, o₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      dsimp only at hEqP ⊢
      have hp1 : ((idA₁, idB₁, s₁), m₁) ∈ support (stageOneAsProbComp
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (SessGA ℓ))
            (Rw.eval1Kernel w RAMMacros.none (prefixWire S ℓ X25519Pt) (fun _ => B_raw) () qTot))) := by
        rw [← OracleComp.support_eq_of_evalDistEq hJF1, support_map, Set.mem_image]
        exact ⟨(((idA₁, idB₁, s₁), m₁), ((idA₁, idB₁, s₁), o₂)), hp, rfl⟩
      have hEqFS := (eqOnAnsPred_of_eqOnAnsAt (sessHonestAns_imp_short S) (hGuardEq ((idA₁, idB₁, s₁), o₂))).trans hEqP
      have hHon1 : (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none (prefixWire S ℓ X25519Pt) m₁ flip qTot))).IsQueryBoundP
          (fun q => q matches .inr _) (qs k) :=
        isQueryBoundP_mono_pred (hSessQB _ hp1) (fun q hq => by cases q <;> simp at hq ⊢) le_rfl
      have hHon2 : (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (A_sm_fs ((idA₁, idB₁, s₁), o₂))).IsQueryBoundP (fun q => q matches .inr _) (qs k) := by
        rw [hEqFS]; exact hHon1
      exact (gameRTrackHalted_deq_of_bothHonest (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
        idA₁ idB₁ qep (qs k) (hq32 k hk) s₁ x25519DecT x25519EncT _ _ hHon1 hHon2
        (deqOnAnsPred.of_eqOnAnsPred hEqFS.symm)).map Prod.fst
  exact ⟨_, oa_ram, A_sm_fs,
    (congrArg (fun d => d.boolBias) (hDeq_sh_k.trans hDeq_k_fs).evalDist_eq).le,
    E_fs.hBaseAq, fun o _ => smFsGuarded_guardPostCorrSm _, hHndlCls⟩

/-- Closed zero-DDH single-session multi-wire scalar bound at native Word-RAM `evalSessHndlMPrimInSecs`. -/
theorem hndl_cli_sessScalarBound_closed
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ)
    (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hFitsDA : Fits w (ramLinkFactor * D_A))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
      (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A))
    (k : ℕ) (hk : k < qStart) (flip : Bool) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n_h
    let D_sessH := ramLinkFactor * D_A + 2 ^ 33
    let cSess := cliSessMPrimCap S ℓ qep b qStart qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
      realPEParams.C.F realPEParams.Q.K
    let R_sh := bhHndlPrefixRedWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P)
      realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT k
    let B_A := cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)
    let oa_sh := stageOneAsProbComp (R_sh.eval1 (fun _ => B_A) () qTot false)
    𝒟[oa_sh >>= fun o =>
        Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr realPEParams.C
              (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
              o.1.idA o.1.idB) ℓ o.1.spkCoins)
          3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
          (R_sh.eval2 o.2 flip qTot false)].boolBias ≤
      sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
        (min qep (qs k + 4)) (qs k) x25519Delta
        (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess) := by
  intro P MP n_h qDR qTot T_sess D_sessH cSess T R_sh B_A oa_sh
  obtain ⟨St, oa_ram, A_sm_fs, hBiasLe, hMQ, hFsG, hCls⟩ :=
    hndl_cli_sessLeafMPrimBoundFlat_tight33_closed S ℓ hS X hP qep hℓ b qStart qs hq32
      w n T_A D_A hWin hnMin hW hFitsDA A hA_inst hA_ram k hk flip
  have hK_tot := encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := realPEParams.Q.K) rfl
  exact hBiasLe.trans
    (boolBias_gameRTrackHalted_hndl_mw_le_scalar ℓ realPEParams.C realPEParams.Q.K
      x25519Dh x25519EncPt x25519EncT x25519DecT hK_tot.1 aes256Dec_aes256Enc hℓ
      x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT
      x25519EncT_ne_dummyKey x25519Dh_zero x25519Dh_kerUniform qep (qs k) (hq32 k hk)
      x25519Delta x25519Dh_base_fiber_prob_le oa_ram
      (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_fs hMQ hFsG
      (sessHndlMPrimAdvClasses ℓ X25519Pt MP w T_sess D_sessH (qs k) cSess)
      (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess)
      (sessHndlMultiWirePrimitiveBounds_mprim ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess) hCls)

end MainHndlSessLift

end Computational.Proofs.Hndl.WordRAM.CompCli.MultiSessLift
