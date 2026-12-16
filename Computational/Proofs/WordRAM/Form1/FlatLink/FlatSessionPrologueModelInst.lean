/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn, eqOnAnsPred, deqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose -- proof-setup: allow-public-import PrefixFlatPhasePack, CompiledHaltedPrefixFlatForNative appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessMixMapsPurePreds, MPrimSessHonest, SessHonestAns appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap -- proof-setup: allow-public-import wrapHaltCap2, proj4 appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly -- proof-setup: allow-public-import FlatSessBaseEnv appears in FlatPrefixBundle.close_sessMix
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import flatCliProlLen appears in flatCli_codeLen_and_stepBounds
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A -- proof-setup: allow-public-import flatCliSubLen appears in flatCli_codeLen_and_stepBounds
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import RemDecN, flatCli* appear in shared Stage-1 helpers
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import RAMPhaseHaltsFlat appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import FlatModelWireOK, RAMKindBudgetAt, flatR2QBufOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import FlatModelNoAbortPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, bankSz appear in public signatures
public import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse -- proof-setup: allow-public-import SessMixMapsInPreds appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import sessionChainSlotWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.DslMaps -- proof-setup: allow-public-import dslMaps appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn appears in public signatures
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appear in public signatures
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded appear in public signatures
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import gameRTrackHalted, sampledSessionPqrOf appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.SessChainGuardBridge
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.TightAdviceAll

/-! # Flat Bank-`0..3` Model → Session Concrete Instantiation (`FlatSessionPrologueModelInst`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAt
  GameWireCodec LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec TwoStageRAMTransducer
  WireCodec ansBudgetSum capDec capImpl capQ decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase
  linkOverhead natFieldBits packBits packBitsAux ramCanonQueriesWhere ramInstrBits ramInstrPreCost
  ramKindIO ramLinkFactor ramLoad ramProgramBits ramQueryIOK ramQueryPreOK ramRunHaltsAt ramRunPhase
  ramRunWithin ramStep ramStepWithin ramTime ramTime0 ramTimeK restrictAnsAt runRAMHandleLoop
  runRAMStage1Loop runnerIOK specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 nativeWire unifBridge)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes SessAdv SessionMaps bhE2ECostBudgetMin bhIdKeyOf
  bhKindCounts bhModelSmDefault bhQueryKind configRefuseEarlyBobCorr paramsIdsWithSpqr
  sessionSchemeFixedSpk stageOneAsProbComp v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA
  SessMPrimPrgAdvRAMWithin SessionGroupAndKemOK modelAddrBudget modelAdvKMPrimCap
  modelGameAnsBudget modelSessMPrimCap modelStepCostMin modelTimeKi modelTimeSess mprimAnsBudget
  sessionAnsSlack sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax
  sessionTimeH simMPrimAdv)
open CryptoVerification.E2E.Costed (e2eSessionTargetIface)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG SessPrimArgs
  modelCls modelDflt modelRAMTime modelRAMTimeByKind modelWireMin prefixStage1 prefixStage2
  prefixWire sessionRAMTimeMax sessionWireMin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_nat lawfulBitCodec_sum)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprimTightBudget mprim_shortAnsAt
  mprim_tightShortAnsAt)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt allGameQueriesFit_mono bhAnsBudgetTight
  bhAnsBudgetTight_le_modelGameAnsBudget deqOnAnsPred eqOnAnsPred isBhDlOrIj
  modelGameAnsBudget_le_sessionGameAnsBound modelRAMWidthOK_comp_nIO_of_addrBudget
  modelTimeKi_le_comp_part n_le_sessionIOBound restrictAnsAt_eq_restrictAnsPred restrictAnsPred
  sessMPrimLeafPredsEqOn sessionCostSum_mono specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (sessionTracked_bias_le_redsHalted targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (shortAnsNonemptyAt_mprim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
  (PrefixChainHonestPauseOK PrefixFlatPhasePack PrefixStage1LoopHonestPauseOK
  flatPrefixQBufOK1 flatPrefixQBufOK2)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  isQueryBoundP_eval2_reSampR2_iff support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  RAMStage1ChainHonestRespPred RAMStage1LoopHonestRespPred RAMStage2PausedHonestRespPred
  RAMStage2PostLoopHonestRespPred SessHonestAns SessMixMapsPurePreds deq_bind_of_joint
  modelSessChalPreds reSampR2_joint_prefixRed sessHonestAnsBudget
  sessHonestAnsBudget_eq_bhAnsBudgetTight sessMPrimLeafPredsEqOn_closedW
  sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
  (compiledHaltedPrefixFlatForNative_tight28_closed)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
  (bhAnsBudgetTight_le_sessionGameAnsBound bhDfltWF bhDfltWF_short_and_wf encode_bhRange_pos
  sessNoneDflt sessNoneDflt_honest)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHaltedHonestAns_holds gameRTrackHalted_deq_of_honestBound
  prefixStage_runTrack_deq_of_deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap (advGameBounded_of_bhTargetAdvPerInstanceBounded
  isQueryBoundP_restrictAnsPred_of_deqOnAnsPred mkBCap mkBCap_spec)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (evalRAMPhase_liftRegs4
  liftRegs4 liftRegs4_phaseHaltsFlat_and_canon proj4 proj4_empty wrapHaltCap2
  wrapHaltCap2_static_bounds wrapHaltCapByTag wrapHaltCapByTag_phaseHaltsFlat_and_honest
  wrapHaltCapConst_phaseHaltsFlat_and_honest)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly
  (FlatSessBaseEnv flatSessChainGlue flatSessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
  (flatCliSession_baseEnv_on_at flatCliSession_honest_coupling_pred_at)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (flatCliProlLen)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A
  (flatCliProlSubGlue flatCliSubLen flatCliSubQRetOff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec
  (FlatCliR1WireOK FlatCliSpecAt RemDecN flatCliAdvLim flatCliAdvQCost flatCliDispR1
  flatCliDispR2 flatCliPrimStepCost2 flatCliR1G1StepCost flatCliR1Sz flatCliRemTime
  flatCliResumeOverhead flatCliSessStepCost flatCliStage1Fixed flatCliTotalTime flatR1QBufOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore
  (RAMPhaseHaltsFlat flatRShift ramRunHaltsFlat ramRunHaltsFlat_mono
  relocCallUnit2ALen_le_linear)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
  (FlatModelWireOK RAMKindBudgetAt advUnitLenF_le flatModelDispR flatR2QBufOK
  ramKindBudgetAt_of_isQueryBoundP)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem
  (FlatModelNoAbortPred eqOnAnsPred_of_eqOnAnsAt isQueryBoundP_bind_zero_left_flat)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
  (relocPhaseBitsTight relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
  (lawful_identityKey lawful_party lawful_publicKey lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
  (ramExec_straight straightData straightOk straightTouched)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers
  (isQueryBoundP_mono_pred shortAnsNonemptyAt_sum targetRAMWithin_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc
  (ShortAnsNonemptyAt StreamAppendRegs bitCopyLoopCode bitCopyLoop_exec packBits_length
  packBits_nil ramInstrBits_ge_six ramRunHaltsAt_of_supportAnsAt wordsFor_le_self wordsFor_mono
  writeWords_cons writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred natFieldBits_le_of_lt_pow
  ramExec ramExec_step ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose
  (shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.TransducerLink2
  (advDispFuel advDispFuel_le_of_lt_pow advHaltSitesAux advQuerySitesAux
  np_ramRunHaltsAt_iff unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMixMapsInPreds)
open Computational.Proofs.WordRAM.Session.BankedSessionChain
  (sessionChainGeom_of_widthOK sessionChainSlotWords)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
  (dynSessionRAMRedsTight_phaseSpecs_closed_ans)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
  (exists_tightSessionRAMLinkWAbs_slotProps)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
  (dynSessionRAMFamilyTight dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt
  dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (compressAdvProg_spec
  compressRAMProgram compressedRegs compressedRegs_le_four_mul
  sessionRedsPhaseSpecs_to_allCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAnsBudget_le)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (shortAnsNonemptyAt_sessGA)
open Computational.Proofs.WordRAM.Session.TightAdviceAll
  (dynSessionFlatRelocCaps_tight33 dynSessionFlatRelocCaps_tight33_maxPathReloc_le)

/-! ## §1. Basic Shared Codec, Monotonicity, & Geometry Helpers -/

section SharedHelpers
theorem lawful_bhGA_domain (S : Setup) (ℓ : ℕ) : LawfulBitCodec (BhGA S ℓ).Domain := by
  refine lawfulBitCodec_sum
    (lawfulBitCodec_sum (NativeCodecsLawful.lawful_keyIndQuery S) ?_) ?_
  · rintro ⟨sid⟩ rest
    change Option.map (fun x => (CryptoVerification.E2E.BHDRCtlQuery.startDR x.1, x.2))
        (BitCodec.decode (BitCodec.encode sid ++ rest)) = _
    rw [NativeCodecsLawful.lawful_sessionId S sid rest]; rfl
  · rintro ⟨i, sq⟩ rest
    change (do let a ← BitCodec.decode (α := ℕ) ((BitCodec.encode i ++ BitCodec.encode sq) ++ rest)
               let b ← BitCodec.decode (α := (SessGA ℓ).Domain) a.2; some ((a.1, b.1), b.2)) = _
    rw [List.append_assoc, lawfulBitCodec_nat i (BitCodec.encode sq ++ rest)]
    dsimp only [bind, Option.bind]; rw [lawful_sessG_domain ℓ sq rest]
theorem bhGA_encode_pos (S : Setup) (ℓ : ℕ) (gq : (BhGA S ℓ).Domain) :
    0 < (BitCodec.encode gq).length := by
  rcases gq with a | b <;> (change 0 < (_ :: BitCodec.encode _).length; simp)
theorem bhGA_encode_cons (S : Setup) (ℓ : ℕ) (gq : (BhGA S ℓ).Domain) :
    ∃ (b : Bool) (tl : List Bool),
      BitCodec.encode gq = b :: tl ∧
      bhAnsBudgetTight S ℓ gq ≤ (if b then 18 * ℓ + 2 ^ 26 else 2 ^ 17) ∧
      (¬ isBhDlOrIj gq → bhAnsBudgetTight S ℓ gq = if b then 18 * ℓ + 2 ^ 26 else 2 ^ 17) := by
  rcases gq with (kq | sq) | ⟨i, smq⟩
  · exact ⟨false, BitCodec.encode (Sum.inl kq : _ ⊕ _), rfl, le_rfl, fun _ => rfl⟩
  · exact ⟨false, BitCodec.encode (Sum.inr sq : _ ⊕ _), rfl, le_rfl, fun _ => rfl⟩
  · refine ⟨true, BitCodec.encode (i, smq), rfl, ?_, ?_⟩
    · rcases smq with (((_ | _) | _) | _) | _ <;>
        (dsimp only [bhAnsBudgetTight]; simp only [↓reduceIte]; omega)
    · rcases smq with (((_ | _) | _) | _) | _ <;>
        first | exact fun _ => rfl | exact fun h => False.elim (h trivial)
theorem bhGA_encode_sigma_eq (S : Setup) (ℓ : ℕ) (gq : (BhGA S ℓ).Domain)
    (a : (BhGA S ℓ).Range gq) :
    letI : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
    BitCodec.encode (⟨gq, a⟩ : Σ q', (BhGA S ℓ).Range q') =
      BitCodec.encode gq ++ BitCodec.encode a := by
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    simp only [BitCodec.encode, List.cons_append, List.append_assoc]
theorem shortAnsNonemptyAt_bh {S : Setup} {ℓ : ℕ} {ansB : (BhGA S ℓ).Domain → ℕ}
    (hTight : ∀ q, bhAnsBudgetTight S ℓ q ≤ ansB q) : ShortAnsNonemptyAt (BhGA S ℓ) ansB := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  intro gq; refine ⟨bhDfltWF S ℓ gq, ?_⟩
  have h0 := (bhDfltWF_short_and_wf 64 S ℓ gq).1; have := hTight gq
  unfold Link.NativePhaseReloc.ShortAnsAt; unfold ShortAnsAt at h0; omega
theorem ramWidthOK_lt_two_pow {w M nIO : ℕ} (hW : RAMWidthOK w M nIO) :
    (M + nIO + 1) * (w + 1) < 2 ^ w :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
theorem ramWidthOK_mono {w M₁ M₂ n₁ n₂ : ℕ} (hM : M₁ ≤ M₂) (hn : n₁ ≤ n₂)
    (hW : RAMWidthOK w M₂ n₂) : RAMWidthOK w M₁ n₁ :=
  le_trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))) 1) hW
theorem post_of_stepAt_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hSt : RAMPhaseHaltsStepAt spec w p T Q S ansW memOK post snap bs)
    {pr : List Bool × RAMSnapshot r}
    (hpr : pr ∈ supportAnsAt (spec := spec) ansW
      (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)) :
    memOK pr.2.touched ∧ post pr.1 pr.2 := by
  let rec go : ∀ fuel c, ramRunHaltsAt spec w p T Q S ansW memOK post fuel c →
      ∀ o ∈ supportAnsAt (spec := spec) ansW
        (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c),
      ∃ out c', o = some (out, c') ∧ memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩
    | 0, _, hf, _, _ => False.elim hf
    | _ + 1, c, ⟨_, _, _, _, _, hst⟩, o, ho => by
        unfold ramRunWithin supportAnsAt at ho
        rw [simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hStMem, hCont⟩ := ho; have hStep := hst st hStMem
        cases st with
        | fault => exact False.elim hStep
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hCont
            exact ⟨out, c', hCont, hStep.2.2.2.1, hStep.2.2.2.2⟩
        | next c' => exact go _ c' hStep o hCont
  obtain ⟨c₀, hLoad, hRun⟩ := hSt
  unfold evalRAMPhase ramRunPhase supportAnsAt at hpr
  rw [hLoad, simulateQ_bind, mem_support_bind_iff] at hpr; obtain ⟨o, ho, hpr'⟩ := hpr
  obtain ⟨out, c', rfl, hm, hp⟩ := go T c₀ hRun o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr'; subst hpr'; exact ⟨hm, hp⟩
private theorem resPred_inl_bind {ι : Type} {W : OracleSpec ι} {α : Type}
    {P : (q : W.Domain) → W.Range q → Prop} (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsPred (spec := W) P)
      (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) >>= mx) =
    liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P) (.inl u)) >>=
      fun r => simulateQ (restrictAnsPred (spec := W) P) (mx r) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred]; rfl
private theorem resPred_inr_bind {ι : Type} {W : OracleSpec ι} {α : Type}
    {P : (q : W.Domain) → W.Range q → Prop} (q : W.Domain)
    (mx : W.Range q → OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsPred (spec := W) P)
      (liftM (OracleSpec.query (spec := unifSpec + W) (.inr q)) >>= mx) =
    liftM (OracleSpec.query (spec := unifSpec + specAnsPred W P) (.inr q)) >>=
      fun a => simulateQ (restrictAnsPred (spec := W) P) (mx a.1) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]; rfl
private theorem restrictAnsAt_eq_restrictAnsPred {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (ansB : W.Domain → ℕ) :
    restrictAnsAt (spec := W) ansB = restrictAnsPred (spec := W) (ShortAnsAt W ansB) := by
  funext q; cases q <;> rfl
private theorem simulateQ_unifBridge_loc {ι : Type} (W : OracleSpec.{0, 0} ι) {α : Type}
    (oa : OracleComp (unifSpec + W) α) :
    simulateQ (unifBridge W).toQueryImpl oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query]; rcases q with _ | _ <;> exact bind_congr ih
private def capSessQueries {ℓ : ℕ} {α : Type} (dflt : α) :
    ℕ → OracleComp (unifSpec + SessGA ℓ) α → OracleComp (unifSpec + SessGA ℓ) α
  | _, .pure a => pure a
  | n, .queryBind (.inl u) mx =>
      liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)) >>=
        fun r => capSessQueries dflt n (mx r)
  | 0, .queryBind (.inr _) _ => pure dflt
  | n + 1, .queryBind (.inr sq) mx =>
      liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>=
        fun r => capSessQueries dflt n (mx r)
private theorem capSessQueries_spec {ℓ : ℕ} (dflt : Bool)
    (P : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop) :
    ∀ (n : ℕ) (X : SessAdv ℓ),
      MakesAtMostQueries (capSessQueries dflt n X) n ∧
      (IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) P) X)
          (fun q => q matches .inr _) n →
        eqOnAnsPred (spec := SessGA ℓ) P (capSessQueries dflt n X) X) := fun n X => by
  induction X using OracleComp.inductionOn generalizing n with
  | pure _ => exact ⟨isQueryBoundP_pure _ _ _, fun _ => rfl⟩
  | query_bind q cont ih =>
      rcases q with u | sq
      · refine ⟨(isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun r => (ih r n).1⟩,
          fun hQB => ?_⟩
        rw [resPred_inl_bind, isQueryBoundP_query_bind_iff] at hQB
        unfold eqOnAnsPred
        rw [show capSessQueries dflt n _ = liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)) >>=
          fun r => capSessQueries dflt n (cont r) from rfl, resPred_inl_bind, resPred_inl_bind]
        exact bind_congr fun r => (ih r n).2 (by simpa using hQB.2 r)
      · cases n with
        | zero =>
            refine ⟨isQueryBoundP_pure _ _ _, fun hQB => ?_⟩
            rw [resPred_inr_bind, isQueryBoundP_query_bind_iff] at hQB
            exact absurd (hQB.1.resolve_left (by simp)) (Nat.lt_irrefl 0)
        | succ m =>
            refine ⟨(isQueryBoundP_query_bind_iff _ _ _ _).2
              ⟨Or.inr (Nat.succ_pos m), fun r => (ih r m).1⟩, fun hQB => ?_⟩
            rw [resPred_inr_bind, isQueryBoundP_query_bind_iff] at hQB
            unfold eqOnAnsPred
            rw [show capSessQueries dflt (m + 1) _ = liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>=
              fun r => capSessQueries dflt m (cont r) from rfl, resPred_inr_bind, resPred_inr_bind]
            exact bind_congr fun a => (ih a.1 m).2 (by simpa using hQB.2 a)
theorem gameRTrackHalted_deq_of_bothHonest {Pt : Type} (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (qep qMax : ℕ)
    (hq32 : 2 * (qMax + 1) + 25002 < 2 ^ 32)
    (s : BitVec 256) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A₁ A₂ : SessAdv ℓ)
    (hq₁ : (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)) A₁).IsQueryBoundP
      (fun q => q matches .inr _) qMax)
    (hq₂ : (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)) A₂).IsQueryBoundP
      (fun q => q matches .inr _) qMax)
    (hDeq : deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) A₁ A₂) :
    gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) A₁ =ᵈ
      gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) A₂ := by
  obtain ⟨hQB', hEqC⟩ := capSessQueries_spec false (SessHonestAns ℓ) qMax A₁
  have hEq1 := deqOnAnsPred.of_eqOnAnsPred (hEqC hq₁)
  exact (gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA idB qep qMax hq32 s
      decT encT _ A₁ hQB' hq₁ hEq1).symm.trans
    (gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA idB qep qMax hq32 s
      decT encT _ A₂ hQB' hq₂ (hEq1.trans hDeq))
private theorem mem_support_liftM_probComp {ι : Type} {W : OracleSpec ι} {α : Type}
    (c : ProbComp α) : ∀ y ∈ support (liftM c : OracleComp (unifSpec + W) α), y ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure _ => intro _ hy; simpa using hy
  | query_bind u my ih =>
      intro y hy
      change y ∈ support (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) >>=
        fun r => (liftM (my r) : OracleComp (unifSpec + W) α)) at hy
      rw [mem_support_bind_iff] at hy; obtain ⟨r, _, hr⟩ := hy
      change y ∈ support (liftM (OracleSpec.query (spec := unifSpec) u) >>= my)
      rw [mem_support_bind_iff]; exact ⟨r, by simp, ih r y hr⟩
theorem ramRunHaltsFlat_mono_Q {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q₁ Q₂ S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hQ : Q₁ ≤ Q₂) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q₁ S ansBudget memOK post fuel qP qG wP c →
      ramRunHaltsFlat spec w p maxTime Q₂ S ansBudget memOK post fuel qP qG wP c
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, c, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq.trans hQ, htc, hm, (by
          unfold ramQueryPreOK at hpre ⊢; cases hp : p[c.pc]? with
          | none => trivial
          | some i => cases i with | query => rw [hp] at hpre; exact ⟨hpre.1.trans hQ, hpre.2⟩ | _ => trivial),
       fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h | next _ => exact ramRunHaltsFlat_mono_Q hQ h
        | halt _ _ => exact ⟨h.1, h.2.1.trans hQ, h.2.2⟩⟩
theorem flatModelWireOK_prefixWire {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ)
    (dfltCtx : PrefixCtx) (hDflt : dfltCtx = (CryptoVerification.E2E.bhIdKeyOf [],
      CryptoVerification.E2E.bhIdKeyOf [], 0)) :
    FlatModelWireOK (prefixWire S ℓ Pt) dfltCtx := by
  subst hDflt; exact ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem ramPhaseCanonQueriesWhere_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {qBufOK₁ qBufOK₂ : ℕ → List Bool → Prop}
    (hImp : ∀ rl bs, qBufOK₁ rl bs → qBufOK₂ rl bs)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w qBufOK₁ p T ansBudget snap bs) :
    RAMPhaseCanonQueriesWhere spec w qBufOK₂ p T ansBudget snap bs := by
  let rec go : ∀ fuel c, ramCanonQueriesWhere spec w qBufOK₁ p T ansBudget fuel c →
      ramCanonQueriesWhere spec w qBufOK₂ p T ansBudget fuel c
    | 0, _, _ => trivial
    | _ + 1, c, ⟨hHd, hSt⟩ =>
        ⟨(by cases hp : p[c.pc]? with
            | none => trivial
            | some i => cases i with | query => rw [hp] at hHd; exact fun hPre => hImp _ _ (hHd hPre) | _ => trivial),
         fun st hst => by cases st with | next c' => exact go _ c' (hSt _ hst) | _ => trivial⟩
  exact fun c₀ hL => go T c₀ (h c₀ hL)
theorem ramPhaseHaltsStepAt_mono_S_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S₁ S₂ : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hS : S₁ ≤ S₂) (hMem : ∀ s, memOK₁ s → memOK₂ s)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt spec w p T Q S₁ ansBudget memOK₁ post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S₂ ansBudget memOK₂ post snap bs := by
  let rec go : ∀ fuel c, ramRunHaltsAt spec w p T Q S₁ ansBudget memOK₁ post fuel c →
      ramRunHaltsAt spec w p T Q S₂ ansBudget memOK₂ post fuel c
    | 0, _, hf => False.elim hf
    | _ + 1, c, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
        ⟨ht, hq, htc.trans hS, hMem _ hm, (by
            unfold ramQueryPreOK at hpre ⊢; cases hp : p[c.pc]? with
            | none => trivial
            | some i => cases i with | query => rw [hp] at hpre; exact ⟨hpre.1, hpre.2.1.trans hS, hMem _ hpre.2.2⟩ | _ => trivial),
         fun st hmem => by
          have h' := hst st hmem
          cases st with
          | fault => exact h' | next c' => exact go _ c' h'
          | halt _ _ => exact ⟨h'.1, h'.2.1, h'.2.2.1.trans hS, hMem _ h'.2.2.2.1, h'.2.2.2.2⟩⟩
  obtain ⟨c₀, hL, hR⟩ := h; exact ⟨c₀, hL, go T c₀ hR⟩
theorem flatPrefixQBufOK1_imp_r2 {Pt : Type} [BitCodec Pt] (ℓ n_sess : ℕ)
    {rl : ℕ} {bs : List Bool} (h : flatPrefixQBufOK1 Pt ℓ rl bs) :
    flatR2QBufOK Pt ℓ n_sess (fun _ => True) false rl bs := Or.inl h
theorem flatPrefixQBufOK2_imp_r2 {Pt : Type} [BitCodec Pt] (ℓ n_sess : ℕ)
    {rl : ℕ} {bs : List Bool} (h : flatPrefixQBufOK2 Pt ℓ n_sess rl bs) :
    flatR2QBufOK Pt ℓ n_sess (fun _ => True) true rl bs :=
  h.elim Or.inl fun ⟨sq, hLen, hRl, hBs⟩ => Or.inr ⟨rfl, sq, trivial, hLen, hRl, hBs⟩
private theorem stepFuel_add_const {ιG : Type} {G : OracleSpec ιG}
    (w c tMax : ℕ) (tK : List ℕ) (game : GameWireCodec G) (gq : G.Domain) :
    stepFuel w (tMax + c) (tK.map (· + c)) game gq = stepFuel w tMax tK game gq + c := by
  unfold stepFuel; cases tK with
  | nil => rfl
  | cons hd tl =>
      have hG : ((hd :: tl).map (· + c)).getD (game.kind gq) (tMax + c) =
          (hd :: tl).getD (game.kind gq) tMax + c := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (hd :: tl)[game.kind gq]? <;> rfl
      simp only [List.map_cons] at hG ⊢; rw [hG]; omega
theorem stepFuel_wrapHaltCap2_pre {ιG : Type} {G : OracleSpec ιG}
    (ℓ w : ℕ) (R : TwoStageRAMTransducer) (game : GameWireCodec G) (gq : G.Domain) :
    stepFuel w (wrapHaltCap2 ℓ R).tPre (wrapHaltCap2 ℓ R).tPreK game gq =
      stepFuel w R.tPre R.tPreK game gq + 16 :=
  stepFuel_add_const w 16 R.tPre R.tPreK game gq
theorem stepFuel_wrapHaltCap2_post {ιG : Type} {G : OracleSpec ιG}
    (ℓ w : ℕ) (R : TwoStageRAMTransducer) (game : GameWireCodec G) (gq : G.Domain) :
    stepFuel w (wrapHaltCap2 ℓ R).tPost (wrapHaltCap2 ℓ R).tPostK game gq =
      stepFuel w R.tPost R.tPostK game gq + 16 :=
  stepFuel_add_const w 16 R.tPost R.tPostK game gq
theorem stepFuel_le_kindMax {ιG : Type} {G : OracleSpec ιG}
    {w nIO tMax : ℕ} {tK : List ℕ} {game : GameWireCodec G}
    (hLen : tK.length = 2) {gq : G.Domain} {k : Fin 2}
    (hKind : game.kind gq = k.val) (hQ : (game.encQ gq).length ≤ nIO) :
    stepFuel w tMax tK game gq ≤ tK.getD k.val 0 + ramKindIO w nIO := by
  unfold stepFuel ramKindIO; cases tK with
  | nil => simp at hLen
  | cons hd tl =>
      have hKlt : k.val < (hd :: tl).length := by omega
      have hGetEq : (hd :: tl).getD k.val tMax = (hd :: tl).getD k.val 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hKlt, Option.getD_some]
      dsimp only; rw [hKind, hGetEq]
      exact (Nat.min_le_right _ _).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hQ) 1)) _)
theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, i :: tl => by
      cases i <;> simp only [advQuerySitesAux, List.length_cons] <;>
        have := advQuerySitesAux_length_le (pc + 1) tl <;> omega
theorem pow_eq_sixteen_mul_bankSz {w : ℕ} (hw4 : 4 ≤ w) : 2 ^ w = 16 * bankSz w := by
  unfold bankSz; rw [← Nat.pow_add 2 4 (w - 4), Nat.add_sub_cancel' hw4]
theorem wordsFor_512_le_8 {w : ℕ} (hWin : RAMWordWindow w) : wordsFor w 512 ≤ 8 := by
  have hw0 := pos_of_ramWordWindow hWin; have hw64 := hWin.1
  unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
  have := Nat.div_lt_of_lt_mul (m := 512 + w - 1) (n := w) (k := 9) (by omega); omega
theorem fin2_update_sub1_sum (rem f : Fin 2 → ℕ) (ki : Fin 2) (hPos : 0 < rem ki) :
    Function.update rem ki (rem ki - 1) 0 * f 0 +
      Function.update rem ki (rem ki - 1) 1 * f 1 + f ki =
    rem 0 * f 0 + rem 1 * f 1 := by
  have hSub : (rem ki - 1) * f ki + f ki = rem ki * f ki := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hPos)]
  fin_cases ki <;> simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hSub ⊢ <;> omega
theorem advDispFuel_le_of_len_le {r B k : ℕ} (hk : 1 ≤ k) (p : RAMProgram r)
    (hLen : p.length ≤ B) (hPow : B < 2 ^ k) :
    advDispFuel (advQuerySitesAux 0 p).length ≤ k :=
  advDispFuel_le_of_lt_pow hk (lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p).trans hLen) hPow)
theorem flatModelDispR_wrapHaltCap2_le {ℓ : ℕ} (R : TwoStageRAMTransducer)
    (hLen : (wrapHaltCap2 ℓ R).initP.length + (wrapHaltCap2 ℓ R).handlePreP.length +
      (wrapHaltCap2 ℓ R).chDoneP.length + (wrapHaltCap2 ℓ R).resumeP.length +
      (wrapHaltCap2 ℓ R).handlePostP.length + (wrapHaltCap2 ℓ R).finishP.length ≤ 2510000) :
    flatModelDispR (wrapHaltCap2 ℓ R) ≤ 22 := by
  have h1 := fun {r} (p : RAMProgram r) (h : p.length ≤ 2510000) =>
    advDispFuel_le_of_len_le (by decide : 1 ≤ 22) p h (by decide)
  unfold flatModelDispR; repeat' apply max_le
  all_goals exact h1 _ (by omega)
theorem ramProgramBits_ge_six_mul_len {r : ℕ} (p : RAMProgram r) :
    6 * p.length ≤ ramProgramBits p := by
  have hSum : 6 * p.length ≤ (p.map ramInstrBits).sum := by
    induction p with
    | nil => simp
    | cons i _ ih => simp only [List.length_cons, List.map_cons, List.sum_cons]
                     have := ramInstrBits_ge_six i; omega
  unfold ramProgramBits; omega
/-- Shared `MPrim` query/answer word-fit predicate (reused in `flatInst_geomBounds` & `FlatPrefixBundle`). -/
abbrev FlatMPrimFit {Pt : Type} [BitCodec Pt] (ℓ w W_exec : ℕ) : Prop :=
  ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    wordsFor w qLen ≤ W_exec →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
          (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
theorem mprimFit_of_wExec_and_widthOK {Pt : Type} [BitCodec Pt]
    {ℓ w nIO M W_exec : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * M) nIO) (hWExec : 12 * W_exec ≤ M) (hBaseIO : 9 * ℓ + 2 ^ 23 + 1 ≤ nIO) :
    FlatMPrimFit (Pt := Pt) ℓ w W_exec := by
  have hw64 : 64 ≤ w := hWin.1; have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hPowEq := pow_eq_sixteen_mul_bankSz (le_trans (by decide) hw64)
  have hWLt : (16 * M + nIO + 1) * (w + 1) < 16 * bankSz w := by have := ramWidthOK_lt_two_pow hW; omega
  have hM_mul : M * w < bankSz w := by nlinarith
  have hnIO_lt : 4 * nIO + 65 < bankSz w := by nlinarith
  have hw_lt : w < bankSz w := by
    have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by omega)
    have := hWin.2; omega
  intro pq qLen hWq
  have hqLenLe : qLen ≤ w * wordsFor w qLen := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have := Nat.div_add_mod (qLen + w - 1) w; have := Nat.mod_lt (qLen + w - 1) hw0; omega
  have h12q : 12 * qLen < bankSz w := by
    have := Nat.mul_le_mul_left w ((Nat.mul_le_mul_left 12 hWq).trans hWExec); nlinarith
  have hW_lt : W_exec < bankSz w := by nlinarith
  refine ⟨by unfold Fits; omega, by omega, fun a ha => ?_⟩
  intro bits
  have hBL : bits.length = (BitCodec.encode (⟨pq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q')).length + 1 := rfl
  have hQL : qLen = (BitCodec.encode pq).length + 1 := rfl
  have hSh : (BitCodec.encode (⟨pq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q')).length ≤
      (BitCodec.encode pq).length + mprimAnsBudget ℓ pq := ha
  have := mprimAnsBudget_le (Pt := Pt) ℓ pq
  have hPL : (packBits w bits).length ≤ bits.length := by rw [packBits_length hw0]; exact wordsFor_le_self w _
  exact ⟨by unfold Fits; omega, by omega⟩
theorem ramKindBudgetAt_of_evalOracleRAM_qb {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w T_A : ℕ} {p_A : RAMProgram r_A} {dOut : Bool}
    {ansG : G.Domain → ℕ} {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
    (hQB : ∀ k : Fin K, IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A ()))
        (fun q => (match q with | .inl _ => false | .inr gq => decide (kindOf gq = k)) = true)
        (counts k)) :
    ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
      RAMKindBudgetAt G w p_A T_A ansG kindOf T_A counts c_A0 := by
  have hLeft : ∀ {ι : Type} {T : OracleSpec ι} {α β : Type}
      (M : OracleComp T α) (N : α → OracleComp T β) (p : ι → Prop) [DecidablePred p] {b : ℕ},
      IsQueryBoundP (M >>= N) p b → IsQueryBoundP M p b := fun M N p _ => by
    induction M using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind _ _ ih =>
        intro b h; rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun u => ih u (h.2 u)⟩
  intro c_A0 hLoad
  refine ramKindBudgetAt_of_isQueryBoundP T_A counts c_A0 fun k => ?_
  have hK := hQB k; unfold evalOracleRAM ramRunPhase at hK
  simp only [BitCodec.encode, hLoad, simulateQ_bind] at hK; exact hLeft _ _ _ hK
theorem isQueryBoundP_restrictAnsAt_of_qb {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {α : Type} {ansG : G.Domain → ℕ}
    {P : (unifSpec + G).Domain → Prop} [DecidablePred P]
    {P' : (unifSpec + specAnsAt G ansG).Domain → Prop} [DecidablePred P']
    (hP : ∀ q, P' q ↔ match q with | .inl u => P (.inl u) | .inr gq => P (.inr gq))
    (X : OracleComp (unifSpec + G) α) :
    ∀ {B : ℕ}, IsQueryBoundP X P B →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansG) X) P' B := by
  rw [restrictAnsAt_eq_restrictAnsPred]
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind q _ ih =>
      intro B hX; rw [isQueryBoundP_query_bind_iff] at hX
      rcases q with u | gq
      · rw [resPred_inl_bind, isQueryBoundP_query_bind_iff]; have hIff := hP (.inl u)
        refine ⟨hX.1.imp (fun h h' => h (hIff.1 h')) id, fun r => ?_⟩
        by_cases hp : P (.inl u) <;> simp only [hp, hIff, ↓reduceIte] at hX ⊢ <;> exact ih r (hX.2 r)
      · rw [resPred_inr_bind, isQueryBoundP_query_bind_iff]; have hIff := hP (.inr gq)
        refine ⟨hX.1.imp (fun h h' => h (hIff.1 h')) id, fun a => ?_⟩
        by_cases hp : P (.inr gq) <;> simp only [hp, hIff, ↓reduceIte] at hX ⊢ <;> exact ih a.1 (hX.2 a.1)
/-- Shared adversary register-compression & kind-budget builder for both Model and CLI. -/
theorem flatInst_compressAdv {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w T_A Q_A D_A Sp_A r_A0 : ℕ} {ansG : G.Domain → ℕ}
    {p_A0 : RAMProgram r_A0} {dOut : Bool} {oa : OracleComp (unifSpec + G) Bool}
    {kindOf : G.Domain → Fin 2} {counts : Fin 2 → ℕ}
    {memOK : Finset ℕ → Prop} {postOut : List Bool → Prop} {qBufOK : ℕ → List Bool → Prop}
    (hWin : RAMWordWindow w) (hFitsDA : Fits w (ramLinkFactor * D_A))
    (hBitsA0 : ramProgramBits p_A0 + (BitCodec.encode dOut).length ≤ D_A)
    (hHaltsA0 : RAMPhaseHaltsStepAt G w p_A0 T_A Q_A Sp_A ansG memOK (fun out _ => postOut out)
      (RAMSnapshot.empty r_A0) [])
    (hCanonA0 : RAMPhaseCanonQueriesWhere G w qBufOK p_A0 T_A ansG (RAMSnapshot.empty r_A0) [])
    (hEqA0 : eqOnAnsAt (spec := G) ansG
      (evalOracleRAM (spec := G) w RAMMacros.none p_A0 dOut T_A ()) oa)
    (hKind : ∀ ki : Fin 2, IsQueryBoundP oa
      (fun q => (match q with | .inl _ => false | .inr gq => decide (kindOf gq = ki)) = true)
      (counts ki)) :
    let p_A := compressRAMProgram p_A0; let r_A := compressedRegs p_A0
    ramProgramBits p_A ≤ D_A ∧ 6 * p_A.length ≤ D_A ∧
    flatRShift + r_A + 4096 < immCapC ∧
    RAMPhaseHaltsStepAt G w p_A T_A Q_A Sp_A ansG memOK (fun out _ => postOut out)
      (RAMSnapshot.empty r_A) [] ∧
    RAMPhaseCanonQueriesWhere G w qBufOK p_A T_A ansG (RAMSnapshot.empty r_A) [] ∧
    eqOnAnsAt (spec := G) ansG (evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A ()) oa ∧
    (∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
      RAMKindBudgetAt G w p_A T_A ansG kindOf T_A counts c_A0) ∧
    (advQuerySitesAux 0 p_A).length < 2 ^ w ∧
    advDispFuel (advQuerySitesAux 0 p_A).length ≤ 192 := by
  intro p_A r_A
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hDA_lt_w : D_A < 2 ^ w := by unfold Fits ramLinkFactor at hFitsDA; omega
  obtain ⟨_, hBitsA', hHaltsA', hCanonA', hEvalEqA'⟩ :=
    compressAdvProg_spec p_A0 dOut () (lt_of_lt_of_le hDA_lt_w hPow192) hBitsA0 hHaltsA0 hCanonA0
  have hBitsA_le : ramProgramBits p_A ≤ D_A := by dsimp only [p_A]; omega
  have hLenA_le : 6 * p_A.length ≤ D_A := (ramProgramBits_ge_six_mul_len p_A).trans hBitsA_le
  have hrA_imm : flatRShift + r_A + 4096 < immCapC := by
    have := compressedRegs_le_four_mul p_A0; have := ramProgramBits_ge_six_mul_len p_A0
    dsimp only [r_A]; unfold flatRShift immCapC; omega
  have hEqA' : eqOnAnsAt (spec := G) ansG
      (evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A ()) oa := by
    unfold eqOnAnsAt; rw [hEvalEqA']; exact hEqA0
  have hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w :=
    lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p_A).trans (by omega)) hDA_lt_w
  refine ⟨hBitsA_le, hLenA_le, hrA_imm, hHaltsA', hCanonA', hEqA',
    ramKindBudgetAt_of_evalOracleRAM_qb (dOut := dOut) fun ki => ?_, hASitesFit,
    advDispFuel_le_of_lt_pow (by decide) (lt_of_lt_of_le hASitesFit hPow192)⟩
  have hRes := isQueryBoundP_restrictAnsAt_of_qb (ansG := ansG)
    (P' := fun q => (match q with | .inl _ => false | .inr gq => decide (kindOf gq = ki)) = true)
    (fun q => by rcases q with _ | _ <;> rfl) oa (hKind ki)
  unfold eqOnAnsAt at hEqA'; rw [hEqA']
  exact isQueryBoundP_mono_pred hRes (fun q hq => by rcases q with _ | _ <;> exact hq) le_rfl
/-- Shared geometry, bank-fit, and `qTot`/`qs k`/`MPrim` bounds for both Model and CLI. -/
theorem flatInst_geomBounds {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n M qInst T_ki S_R W_R_exec : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hk : k < qStart) (hqk_le : qs k ≤ qInst)
    (hW_M : RAMWidthOK w (16 * M) (sessionIOBound ℓ qep n))
    (hW_comp : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (hSR_le : S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
      sessionIOBound ℓ qep n + 2)
    (hWExec : 12 * W_R_exec ≤ M) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR; let nIO := sessionIOBound ℓ qep n
    BankGeom w (sessionChainSlotWords w ℓ (qs k) nIO) ∧ S_R ≤ bankSz w ∧
      (∀ L, L ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (qs k + 3) →
        wordsFor w L ≤ sessionChainSlotWords w ℓ (qs k) nIO ∧
        Fits w (L + 2) ∧ 1 + wordsFor w (L + 2) ≤ bankSz w) ∧
      qTot < 2 ^ w ∧ qTot < immCapC ∧ qs k < 2 ^ w ∧ qs k < immCapC ∧
      (∀ {r0 : ℕ} (p0 : RAMProgram r0), p0.length ≤ 2510000 → (advQuerySitesAux 0 p0).length < 2 ^ w) ∧
      FlatMPrimFit (Pt := Pt) ℓ w W_R_exec := by
  intro qDR qTot nIO
  have hqk_le_qTot : qs k ≤ qTot :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)).trans (by dsimp [qTot]; omega)
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK hWin hℓ hqk_le hW_chain
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hPowEq : 2 ^ w = 16 * bankSz w := pow_eq_sixteen_mul_bankSz (le_trans (by decide) hWin.1)
  have h1 := ramWidthOK_lt_two_pow hW_comp
  have hSR_bank : S_R ≤ bankSz w := by
    have h4 : (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * 65 < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by have := hWin.1; omega)) h1
    dsimp only [nIO] at h4; omega
  have hQTot_lt_w : qTot < 2 ^ w := by
    have hQ : qTot ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      unfold modelRAMTime ramTime ramTimeK ramQueryIOK ramTime0
      have hMul : qTot * 1 ≤ (qTot + 1) * (nIO + 1) :=
        Nat.mul_le_mul (Nat.le_succ qTot) (Nat.succ_pos nIO)
      dsimp only [qTot, qDR] at hMul ⊢; clear * - hMul; omega
    have hM : qTot ≤ (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) :=
      le_trans (by clear * - hQ; omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    exact lt_of_le_of_lt hM h1
  have hQTot_imm : qTot < immCapC := by
    unfold immCapC; exact lt_of_lt_of_le hQTot_lt_w (hPow192.trans (by decide))
  refine ⟨G_geom, hSR_bank, hBuf, hQTot_lt_w, hQTot_imm,
    lt_of_le_of_lt hqk_le_qTot hQTot_lt_w, lt_of_le_of_lt hqk_le_qTot hQTot_imm,
    fun p0 hp0 => lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p0).trans hp0)
      (lt_of_lt_of_le (by decide) hPow64),
    mprimFit_of_wExec_and_widthOK hWin hW_M hWExec
      (by unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega)⟩
/-- Generic answer-restricted bounded adversary predicate shared by Model (`BhG`) and CLI (`BhCliGA`). -/
@[expose] def AdvPredBoundedRes {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    (P_G : (q : G.Domain) → G.Range q → Prop) (kindOf : G.Domain → Fin 2) (n : ℕ)
    (X : OracleComp (unifSpec + specAnsPred G P_G) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) : Prop :=
  OracleComp.construct (fun _ _ _ => True)
    (fun q _ r f rm => match q with
      | .inl _ => ∀ u, r u f rm
      | .inr gq => 0 < f ∧ (BitCodec.encode gq).length ≤ n ∧ 0 < rm (kindOf gq) ∧
          ∀ a, r a (f - 1) (Function.update rm (kindOf gq) (rm (kindOf gq) - 1)))
    X fuel rem
theorem advPredBoundedRes_of_counts {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    (P_G : (q : G.Domain) → G.Range q → Prop) (kindOf : G.Domain → Fin 2) (n : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ)
    (hTot : IsQueryBoundP oa (fun q => (match q with | .inl _ => false | .inr _ => true) = true) fuel)
    (hKind : ∀ k : Fin 2, IsQueryBoundP oa
      (fun q => (match q with | .inl _ => false | .inr gq => decide (kindOf gq = k)) = true) (rem k))
    (hFit : AllQueriesFit n oa) :
    AdvPredBoundedRes P_G kindOf n (simulateQ (restrictAnsPred (spec := G) P_G) oa) fuel rem := by
  induction oa using OracleComp.inductionOn generalizing fuel rem with
  | pure _ => simp [AdvPredBoundedRes]
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff] at hTot; rcases q with u | gq
      · rw [resPred_inl_bind]; intro v
        refine ih v fuel rem (by simpa using hTot.2 v) (fun k => ?_) (hFit v)
        have hk := hKind k; rw [isQueryBoundP_query_bind_iff] at hk; simpa using hk.2 v
      · have hK0 := hKind (kindOf gq); rw [isQueryBoundP_query_bind_iff] at hK0
        rw [resPred_inr_bind]
        refine ⟨hTot.1.resolve_left (by simp), hFit.1, hK0.1.resolve_left (by simp), fun a =>
          ih a.1 (fuel - 1) _ (by simpa using hTot.2 a.1) (fun k => ?_) (hFit.2 a.1)⟩
        have hk := hKind k; rw [isQueryBoundP_query_bind_iff] at hk
        by_cases heq : kindOf gq = k
        · subst heq; rw [Function.update_self]; simpa using hk.2 a.1
        · rw [Function.update_of_ne (Ne.symm heq)]; simpa [heq] using hk.2 a.1
/-- Generic handle-loop interpreter over answer-restricted `X`, shared by Model and CLI. -/
@[expose] noncomputable def runHandleLoopRes {ιG ιO : Type} {G : OracleSpec ιG} {W_out : OracleSpec ιO}
    (P_G : (q : G.Domain) → G.Range q → Prop) {r : ℕ}
    (step : (gq : G.Domain) → RAMSnapshot r → OracleComp (unifSpec + W_out) (List Bool × RAMSnapshot r))
    (decR : ∀ gq : G.Domain, List Bool → G.Range gq)
    (X : OracleComp (unifSpec + specAnsPred G P_G) Bool) (fuel : ℕ) (snap : RAMSnapshot r) :
    OracleComp (unifSpec + W_out) (Bool × RAMSnapshot r) :=
  OracleComp.construct (fun b _ s => pure (b, s))
    (fun q _ r f s => match q with
      | .inl u => (query (spec := unifSpec + W_out) (.inl u) : OracleComp _ _) >>=
          fun v => r v f s
      | .inr gq => match f with
          | 0 => pure (false, s)
          | f' + 1 => step gq s >>= fun pr =>
              @dite _ (P_G gq (decR gq pr.1)) (Classical.propDecidable _)
                (fun h => r ⟨decR gq pr.1, h⟩ f' pr.2) (fun _ => pure (false, pr.2)))
    X fuel snap
/-- Generic factorization of `sim (Prod.map id proj <$> runRAMHandleLoop ...)` through
`runHandleLoopRes`, unifying both Model Stage-2 (`R.handlePostP`) and CLI Stage-1 (`R₁.handleP`). -/
theorem runRAMHandleLoop_factor_res {ιG ιC ιO : Type} {G : OracleSpec ιG}
    {W_chal : OracleSpec ιC} {W_out : OracleSpec ιO}
    [BitCodec G.Domain] [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {P_G : (q : G.Domain) → G.Range q → Prop} {kindOf : G.Domain → Fin 2} {n w r r' : ℕ}
    (sim : ∀ {α : Type}, OracleComp (unifSpec + W_chal) α → OracleComp (unifSpec + W_out) α)
    (hSimPure : ∀ {α} (x : α), sim (pure x) = pure x)
    (hSimBind : ∀ {α β} (m : OracleComp _ α) (f : α → OracleComp _ β),
      sim (m >>= f) = sim m >>= fun a => sim (f a))
    (hSimMap : ∀ {α β} (f : α → β) (m : OracleComp _ α), sim (f <$> m) = f <$> sim m)
    (hSimInl : ∀ u, sim (query (spec := unifSpec + W_chal) (.inl u)) =
      query (spec := unifSpec + W_out) (.inl u))
    (proj : RAMSnapshot r' → RAMSnapshot r) (handleP : RAMProgram r')
    (stepFuelFn : G.Domain → ℕ) (game : GameWireCodec G) (hEnc : ∀ gq, game.encQ gq = BitCodec.encode gq)
    (cAOut : WireCodec Bool)
    (stepOut : (gq : G.Domain) → RAMSnapshot r → OracleComp (unifSpec + W_out) (List Bool × RAMSnapshot r))
    (Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot r → Prop)
    (hStepEq : ∀ f rem snap gq, Inv (f + 1) rem (proj snap) → 0 < rem (kindOf gq) →
      (BitCodec.encode gq).length ≤ n →
      sim (Prod.map id proj <$> evalRAMPhase (spec := W_chal) w RAMMacros.none handleP
        (stepFuelFn gq) snap (BitCodec.encode gq)) = stepOut gq (proj snap))
    (hStepPost : ∀ f rem snap gq, Inv (f + 1) rem (proj snap) → 0 < rem (kindOf gq) →
      (BitCodec.encode gq).length ≤ n →
      ∀ pr ∈ support (stepOut gq (proj snap)),
        P_G gq (game.decR gq pr.1) ∧
        Inv f (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) pr.2)
    (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r'),
      Inv fuel rem (proj snap) →
      AdvPredBoundedRes P_G kindOf n (simulateQ (restrictAnsPred (spec := G) P_G) oa) fuel rem →
      sim (Prod.map id proj <$> runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none handleP
        stepFuelFn game cAOut oa fuel snap) =
      runHandleLoopRes P_G stepOut game.decR
        (simulateQ (restrictAnsPred (spec := G) P_G) oa) fuel (proj snap) := by
  induction oa using OracleComp.inductionOn with
  | pure b => intro _ _ _ _ _; simp [runRAMHandleLoop, runHandleLoopRes, hSimPure]
  | query_bind q mx ih =>
      intro fuel rem snap hInv hAdv; rcases q with u | gq
      · rw [resPred_inl_bind] at hAdv ⊢
        simp only [runRAMHandleLoop, runHandleLoopRes, OracleComp.construct_query_bind,
          map_bind, hSimBind, hSimInl]
        exact bind_congr fun v => ih v fuel rem snap hInv (hAdv v)
      · rw [resPred_inr_bind] at hAdv ⊢; obtain ⟨_, hLen, hRemPos, hNext⟩ := hAdv
        cases fuel with
        | zero => omega
        | succ f' =>
            have hEq := hStepEq f' rem snap gq hInv hRemPos hLen
            simp only [runRAMHandleLoop, runHandleLoopRes, OracleComp.construct_query_bind,
              map_bind, hSimBind]
            rw [hEnc, ← hEq, hSimMap, bind_map_left]
            refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
            obtain ⟨hPG, hInv'⟩ := hStepPost f' rem snap gq hInv hRemPos hLen _
              (by rw [← hEq, hSimMap, support_map]; exact Set.mem_image_of_mem _ hpr)
            dsimp only [Prod.map, id] at hPG ⊢; simp only [hPG, ↓reduceDIte]
            exact ih (game.decR gq pr.1) f' _ pr.2 hInv' (hNext ⟨game.decR gq pr.1, hPG⟩)
end SharedHelpers

/-! ## §2. Shared `wrapHaltCap2 ℓ R` Amortized 5-Invariant Phase Pack (Model + CLI) -/

section SharedPrefixWrapSpec
variable {Pt : Type} [BitCodec Pt] {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ}
  {counts : Fin 2 → ℕ} {R : TwoStageRAMTransducer}
local notation "PackT" =>
  PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R
@[expose] def flatWrapQPreNeed (pack : PackT) (fuel : ℕ) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  (fuel * max (pack.qPreM 0) (pack.qPreM 1) +
      max pack.qC (pack.qR + qTot * max (pack.qPostM 0) (pack.qPostM 1)) + pack.qF ≤ qPRem) ∨
  (rem 0 * max (pack.qPreM 0) (pack.qPostM 0) + rem 1 * max (pack.qPreM 1) (pack.qPostM 1) +
      max pack.qC pack.qR + pack.qF ≤ qPRem)
@[expose] def flatWrapQPauNeed (pack : PackT) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  (pack.qR + qTot * max (pack.qPostM 0) (pack.qPostM 1) + pack.qF ≤ qPRem) ∨
  (rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 + pack.qR + pack.qF ≤ qPRem)

@[expose] def flatWrapQPostNeed (pack : PackT) (fuel : ℕ) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  (fuel * max (pack.qPostM 0) (pack.qPostM 1) + pack.qF ≤ qPRem) ∨
  (rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 + pack.qF ≤ qPRem)

@[expose] def flatWrapTKMax (w nIO : ℕ) (R : TwoStageRAMTransducer) (k : Fin 2) : ℕ :=
  max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w nIO + 16

@[expose] def flatWrapInvPre (pack : PackT) (fuel : ℕ) (rem : Fin 2 → ℕ)
    (tRem qPRem wPRem : ℕ) (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  pack.Inv1 fuel (proj4 snap_w) ∧
  rem 0 * flatWrapTKMax w nIO R 0 + rem 1 * flatWrapTKMax w nIO R 1 +
    R.tCD + (R.tRes + 16) + R.tFin ≤ tRem ∧
  flatWrapQPreNeed pack fuel rem qPRem ∧
  rem 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem 1 * max (pack.wPreM 1) (pack.wPostM 1) +
    max pack.wC pack.wR + pack.wF ≤ wPRem ∧ wPRem ≤ W_R

@[expose] def flatWrapInvPaused (pack : PackT) (gq : (BhG S ℓ).Domain) (rem : Fin 2 → ℕ)
    (tRem qPRem wPRem : ℕ) (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  pack.InvPau gq (proj4 snap_w) ∧
  rem 0 * flatWrapTKMax w nIO R 0 + rem 1 * flatWrapTKMax w nIO R 1 +
    (R.tRes + 16) + R.tFin ≤ tRem ∧
  flatWrapQPauNeed pack rem qPRem ∧
  rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 + pack.wR + pack.wF ≤ wPRem ∧ wPRem ≤ W_R

@[expose] def flatWrapInvDone (pack : PackT) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  pack.Inv2 qTot (proj4 snap_w) ∧ R.tFin ≤ tRem ∧ pack.qF ≤ qPRem ∧
    pack.wF ≤ wPRem ∧ wPRem ≤ W_R

@[expose] def flatWrapInvPost (pack : PackT) (fuel : ℕ) (rem : Fin 2 → ℕ)
    (tRem qPRem wPRem : ℕ) (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  pack.Inv2 fuel (proj4 snap_w) ∧
  rem 0 * flatWrapTKMax w nIO R 0 + rem 1 * flatWrapTKMax w nIO R 1 + R.tFin ≤ tRem ∧
  flatWrapQPostNeed pack fuel rem qPRem ∧
  rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 + pack.wF ≤ wPRem ∧ wPRem ≤ W_R

@[expose] def flatWrapInvFin (pack : PackT) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  (∃ m, pack.Inv2 m (proj4 snap_w)) ∧ R.tFin ≤ tRem ∧ pack.qF ≤ qPRem ∧
    pack.wF ≤ wPRem ∧ wPRem ≤ W_R

private theorem flatWrap_rem_max_step (rem f₁ f₂ : Fin 2 → ℕ) (ki : Fin 2) (hPos : 0 < rem ki) :
    let rem' := Function.update rem ki (rem ki - 1)
    rem' 0 * max (f₁ 0) (f₂ 0) + rem' 1 * max (f₁ 1) (f₂ 1) + f₁ ki ≤
      rem 0 * max (f₁ 0) (f₂ 0) + rem 1 * max (f₁ 1) (f₂ 1) ∧
    rem' 0 * f₂ 0 + rem' 1 * f₂ 1 ≤
      rem' 0 * max (f₁ 0) (f₂ 0) + rem' 1 * max (f₁ 1) (f₂ 1) := by
  intro rem'
  have := fin2_update_sub1_sum rem (fun k => max (f₁ k) (f₂ k)) ki hPos
  have := le_max_left (f₁ ki) (f₂ ki)
  exact ⟨by dsimp [rem']; omega,
    Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _))
      (Nat.mul_le_mul_left _ (le_max_right _ _))⟩

private theorem fin2_le_max (f : Fin 2 → ℕ) (ki : Fin 2) : f ki ≤ max (f 0) (f 1) := by
  fin_cases ki <;> first | exact le_max_left _ _ | exact le_max_right _ _

abbrev flatWrapPhaseOK {Pt : Type} [BitCodec Pt] {ℓ w nIO nAns r : ℕ}
    (isStg2 : Bool) (p : RAMProgram r) (T : ℕ)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop) (snap : RAMSnapshot r)
    (inBits : List Bool) : Prop :=
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p T T (bankSz w) ansChal
      (fun s => ∀ x ∈ s, x < bankSz w) post snap inBits ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ nIO (fun _ => True) isStg2) p T ansChal snap inBits

private abbrev WrapPack (Pt : Type) [BitCodec Pt] (ℓ w nAns S_R r T qB wB : ℕ)
    (p₀ : RAMProgram r) (qBufOK : ℕ → List Bool → Prop)
    (post₀ : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  (∃ Q, Q ≤ T ∧ RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T Q S_R
      ansW (fun s => ∀ a ∈ s, a < S_R) post₀ snap bs) ∧
    RAMPhaseMPrimCountAt (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T qB ansW snap bs ∧
    RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T wB ansW snap bs ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w qBufOK p₀ T ansW snap bs

private theorem wrap_lift4_phaseOK {isS2 : Bool} {T qB wB : ℕ} {p₀ : RAMProgram R.r}
    {qBufOK : ℕ → List Bool → Prop} {post₀ : List Bool → RAMSnapshot R.r → Prop}
    {postF : List Bool → RAMSnapshot (wrapHaltCap2 ℓ R).r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r} {bs : List Bool}
    (hSR : S_R ≤ bankSz w)
    (hImp : ∀ rl b, qBufOK rl b → flatR2QBufOK Pt ℓ nIO (fun _ => True) isS2 rl b)
    (hPack : WrapPack Pt ℓ w nAns S_R R.r T qB wB p₀ qBufOK post₀ (proj4 snap_w) bs)
    (hMono : ∀ o sn tU qP qG wP, tU ≤ T ∧ qP ≤ qB ∧ wP ≤ wB ∧
      ((∀ rl b, qBufOK rl b → b.head? = some false) → qG = 0) ∧ post₀ o (proj4 sn) →
      postF o sn tU qP qG wP) :
    flatWrapPhaseOK (Pt := Pt) (ℓ := ℓ) (w := w) (nIO := nIO) (nAns := nAns)
      isS2 (liftRegs4 p₀) T postF snap_w bs := by
  obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := hPack
  obtain ⟨⟨c₀, hL, hRun⟩, hCanW⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := snap_w)
    (ramPhaseHaltsStepAt_mono_S_mem hSR (fun _ hs x hx => lt_of_lt_of_le (hs x hx) hSR) hH) hCnt hWds hCan
  exact ⟨⟨c₀, hL, ramRunHaltsFlat_mono hMono (ramRunHaltsFlat_mono_Q hQLe hRun)⟩,
    ramPhaseCanonQueriesWhere_mono hImp hCanW⟩

private theorem wrap_byTag_phaseOK {isS2 : Bool} {cap0 cap1 T T' qB wB : ℕ} {p₀ : RAMProgram R.r}
    {qBufOK : ℕ → List Bool → Prop} {post₀ : List Bool → RAMSnapshot R.r → Prop}
    {postF : List Bool → RAMSnapshot (wrapHaltCap2 ℓ R).r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r} {gq : (BhGA S ℓ).Domain}
    (hw4 : 4 ≤ w) (hSR : S_R ≤ bankSz w) (hC0 : Fits w cap0) (hC1 : Fits w cap1) (hTEq : T' = T + 16)
    (hImp : ∀ rl b, qBufOK rl b → flatR2QBufOK Pt ℓ nIO (fun _ => True) isS2 rl b)
    (hPack : WrapPack Pt ℓ w nAns S_R R.r T qB wB p₀ qBufOK post₀ (proj4 snap_w) (BitCodec.encode gq))
    (hMono : ∀ (bTag : Bool),
      (¬ isBhDlOrIj gq → bhAnsBudgetTight S ℓ gq = if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17) →
      ∀ o sn tU qP qG wP, tU ≤ T' ∧ qP ≤ qB ∧ wP ≤ wB ∧
        ((∀ rl b, qBufOK rl b → b.head? = some false) → qG = 0) ∧
        (o = [] ∨ (o.length ≤ (if bTag then cap1 else cap0) ∧ post₀ o (proj4 sn))) →
        postF o sn tU qP qG wP) :
    flatWrapPhaseOK (Pt := Pt) (ℓ := ℓ) (w := w) (nIO := nIO) (nAns := nAns)
      isS2 (wrapHaltCapByTag cap0 cap1 p₀) T' postF snap_w (BitCodec.encode gq) := by
  obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := hPack
  obtain ⟨bTag, _, hEncEq, _, hTightEq⟩ := bhGA_encode_cons S ℓ gq
  have hH' : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T _ (bankSz w)
      (ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < bankSz w) post₀ (proj4 snap_w) (BitCodec.encode gq) :=
    ramPhaseHaltsStepAt_mono_S_mem hSR (fun _ hs x hx => lt_of_lt_of_le (hs x hx) hSR) hH
  obtain ⟨⟨c₀, hL, hRun⟩, hCanW, _⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
    (cap0 := cap0) (cap1 := cap1) hw4 hC0 hC1 hQLe (hEncEq ▸ hH')
    (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
  rw [← hEncEq] at hL hCanW; rw [← hTEq] at hRun hCanW
  exact ⟨⟨c₀, hL, ramRunHaltsFlat_mono (hMono bTag hTightEq) hRun⟩,
    ramPhaseCanonQueriesWhere_mono hImp hCanW⟩

omit [BitCodec Pt] in
private theorem flatWrap_step_le {T_split : ℕ} (isPre : Bool) (hKB : RAMKindBudget2 R w nIO 2 counts T_split)
    (gq : (BhGA S ℓ).Domain) (hLen : (BitCodec.encode gq).length ≤ nIO) :
    let Rw := wrapHaltCap2 ℓ R; let ws := prefixWire S ℓ Pt
    stepFuel w (if isPre then Rw.tPre else Rw.tPost) (if isPre then Rw.tPreK else Rw.tPostK)
      ws.game gq ≤ flatWrapTKMax w nIO R (bhQueryKind gq) := by
  cases isPre
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [stepFuel_wrapHaltCap2_post]
    have := stepFuel_le_kindMax (w := w) (nIO := nIO) (tMax := R.tPost) (game := (prefixWire S ℓ Pt).game)
      hKB.2.1 (k := bhQueryKind gq) rfl hLen; dsimp [flatWrapTKMax]; omega
  · simp only [↓reduceIte]; rw [stepFuel_wrapHaltCap2_pre]
    have := stepFuel_le_kindMax (w := w) (nIO := nIO) (tMax := R.tPre) (game := (prefixWire S ℓ Pt).game)
      hKB.1 (k := bhQueryKind gq) rfl hLen; dsimp [flatWrapTKMax]; omega

/-- Unified 6-phase `RAMPhaseHaltsFlat` + `RAMPhaseCanonQueriesWhere` builder for `wrapHaltCap2`. -/
theorem flatPrefixWrap_spec_parts {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qTot S_R Q_R W_R T_split : ℕ)
    (counts : Fin 2 → ℕ) (R : TwoStageRAMTransducer) (flip : Bool)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hSR_bank : S_R ≤ bankSz w)
    (hKB : RAMKindBudget2 R w nIO 2 counts T_split)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R) :
    let Rw := wrapHaltCap2 ℓ R; let ws := prefixWire S ℓ Pt
    let T_R_tot := T_split + 16 * (counts 0 + counts 1 + 1); let nChMax := 18 * ℓ + 2 ^ 26
    let phOK := flatWrapPhaseOK (Pt := Pt) (ℓ := ℓ) (w := w) (nIO := nIO) (nAns := nAns)
    let postResp := fun (gq : (BhGA S ℓ).Domain) (f' : ℕ) (rem' : Fin 2 → ℕ)
        (tRem qPRem wPRem : ℕ) (respBits : List Bool) (snap' : RAMSnapshot Rw.r) (tU qP _ wP : ℕ) =>
      tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧ (respBits = [] ∨
        (respBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
         BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
           BitCodec.encode gq ++ respBits ∧
         flatWrapInvPost pack f' rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'))
    phOK false Rw.initP Rw.tInit
        (fun _ snap₀ tU qP qG wP => qG = 0 ∧ tU ≤ T_R_tot ∧ qP ≤ Q_R ∧ wP ≤ W_R ∧
          flatWrapInvPre pack qTot counts (T_R_tot - tU) (Q_R - qP) (W_R - wP) snap₀)
        (RAMSnapshot.empty Rw.r) [] ∧
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r)
        (gq : (BhGA S ℓ).Domain),
      flatWrapInvPre pack (fuel + 1) rem tRem qPRem wPRem snap → 0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      phOK false Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game gq)
        (fun outBits snap' tU qP qG wP => qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          match outBits with
          | true :: chBits => chBits.length ≤ nChMax ∧
              (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
              flatWrapInvPaused pack gq rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | false :: respBits => respBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
                BitCodec.encode gq ++ respBits ∧
              flatWrapInvPre pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | [] => True) snap (BitCodec.encode gq)) ∧
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r) (b : Bool),
      flatWrapInvPre pack fuel rem tRem qPRem wPRem snap →
      phOK false Rw.chDoneP Rw.tCD
        (fun chBits snap' tU qP qG wP => qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
          flatWrapInvDone pack (tRem - tU) (qPRem - qP) (wPRem - wP) snap') snap [b]) ∧
    (∀ (gq : (BhGA S ℓ).Domain) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r),
      flatWrapInvPaused pack gq rem tRem qPRem wPRem snap →
      phOK true Rw.resumeP Rw.tRes (postResp gq qTot rem tRem qPRem wPRem) snap [flip]) ∧
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r)
        (gq : (BhGA S ℓ).Domain),
      flatWrapInvPost pack (fuel + 1) rem tRem qPRem wPRem snap → 0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      phOK true Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game gq)
        (postResp gq fuel rem' tRem qPRem wPRem) snap (BitCodec.encode gq)) ∧
    (∀ (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r) (b : Bool),
      flatWrapInvFin pack tRem qPRem wPRem snap →
      phOK true Rw.finishP Rw.tFin
        (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem) snap [b, flip]) := by
  intro Rw ws T_R_tot nChMax phOK postResp
  have hw0 := pos_of_ramWordWindow hWin; have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hFlat1Head : ∀ rl bs, flatPrefixQBufOK1 Pt ℓ rl bs → bs.head? = some false := by
    rintro _ _ ⟨_, rfl⟩; rfl
  have hSumT : R.tInit + R.tCD + (R.tRes + 16) + R.tFin +
      counts 0 * flatWrapTKMax w nIO R 0 + counts 1 * flatWrapTKMax w nIO R 1 ≤ T_R_tot := by
    have hKB' := hKB.2.2; rw [Fin.sum_univ_two] at hKB'
    dsimp only [flatWrapTKMax, T_R_tot]; simp only [Fin.val_zero, Fin.val_one] at hKB' ⊢
    have hD (k : Fin 2) : counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) +
        ramKindIO w nIO + 16) =
        counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w nIO) +
        16 * counts k := by ring
    have := hD 0; have := hD 1; simp only [Fin.val_zero, Fin.val_one] at *; omega
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  have hI1 (rl : ℕ) (bs : List Bool) (h : flatPrefixQBufOK1 Pt ℓ rl bs) :=
    flatPrefixQBufOK1_imp_r2 (Pt := Pt) ℓ nIO h
  have hI2 (rl : ℕ) (bs : List Bool) (h : flatPrefixQBufOK2 Pt ℓ nIO rl bs) :=
    flatPrefixQBufOK2_imp_r2 (Pt := Pt) ℓ nIO h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wrap_lift4_phaseOK (nIO := nIO) (nAns := nAns) (S_R := S_R) (R := R) (T := R.tInit)
      (qB := pack.qI) (wB := pack.wI) hSR_bank hI1 (post₀ := fun _ => pack.Inv1 qTot)
      (by dsimp only [Rw, wrapHaltCap2]; rw [proj4_empty]; exact pack.hInit)
      fun _ _ tU qP qG wP ⟨htU, hqP, hwP, hqG, hInv1⟩ => by
        have hQ : qP ≤ Q_R ∧ flatWrapQPreNeed pack qTot counts (Q_R - qP) := by
          rcases pack.hQSum with _ | _ <;>
            [exact ⟨by omega, Or.inl (by omega)⟩; exact ⟨by omega, Or.inr (by omega)⟩]
        have hW := pack.hWSum
        exact ⟨hqG hFlat1Head, by clear * - htU hSumT; omega, hQ.1, by clear * - hwP hW; omega,
          hInv1, by clear * - htU hSumT; omega, hQ.2, by clear * - hwP hW; omega, by omega⟩
  · intro fuel rem tRem qPRem wPRem snap gq ⟨hInv1, hTRem, hQRem, hWRem, hWLe⟩ hRemPos hLen rem'
    have hStepLe := flatWrap_step_le (Pt := Pt) true hKB gq hLen
    exact wrap_byTag_phaseOK (nIO := nIO) (nAns := nAns) (S_R := S_R) (R := R) hw4 hSR_bank
      (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by omega) hPow64)
      (stepFuel_wrapHaltCap2_pre ℓ w R ws.game gq) hI1
      (pack.hPre fuel (proj4 snap) gq hInv1 hLen)
      fun bTag _ out _ tU qP qG wP ⟨htU, hqP, hwP, hqG, hOut⟩ => by
        have := fin2_update_sub1_sum rem (flatWrapTKMax w nIO R) (bhQueryKind gq) hRemPos
        have htU' := htU.trans hStepLe
        obtain ⟨hWUpd, hWPostLe⟩ :=
          flatWrap_rem_max_step rem pack.wPreM pack.wPostM (bhQueryKind gq) hRemPos
        have hQ : qP ≤ qPRem ∧ flatWrapQPreNeed pack fuel rem' (qPRem - qP) ∧
            flatWrapQPauNeed pack rem' (qPRem - qP) := by
          rcases hQRem with _ | _
          · have := fin2_le_max pack.qPreM (bhQueryKind gq); rw [Nat.succ_mul] at *
            exact ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
          · obtain ⟨hRQ, hPL⟩ :=
              flatWrap_rem_max_step rem pack.qPreM pack.qPostM (bhQueryKind gq) hRemPos
            dsimp [rem', flatWrapQPreNeed, flatWrapQPauNeed] at hRQ hPL ⊢
            exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
        dsimp only [rem'] at hWUpd hWPostLe ⊢
        refine ⟨hqG hFlat1Head, by omega, hQ.1, by omega, ?_⟩
        rcases hOut with rfl | ⟨hOutLen, hPost⟩; · trivial
        rcases out with _ | ⟨_ | _, tlOut⟩
        · trivial
        · exact ⟨hPost.2.2, by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hPost.1],
            hPost.2.1, by omega, hQ.2.1, by omega, by omega⟩
        · simp only [List.length_cons] at hOutLen
          have hChLen : tlOut.length ≤ nChMax := by
            cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hOutLen <;>
              dsimp [nChMax] <;> omega
          exact ⟨hChLen, hPost.1, hPost.2, by omega, hQ.2.2, by omega, by omega⟩
  · intro fuel rem tRem qPRem wPRem snap b ⟨hInv1, hTRem, hQRem, hWRem, hWLe⟩
    exact wrap_lift4_phaseOK (nIO := nIO) (nAns := nAns) (S_R := S_R) (R := R) (T := R.tCD)
      (qB := pack.qC) (wB := pack.wC) hSR_bank hI1 (pack.hCD fuel (proj4 snap) b hInv1)
      fun _ _ tU qP qG wP ⟨htU, hqP, hwP, hqG, hCD⟩ => by
        have hQ : qP ≤ qPRem ∧ pack.qF ≤ qPRem - qP := by
          rcases hQRem with _ | _ <;> exact ⟨by omega, by omega⟩
        exact ⟨hqG hFlat1Head, by omega, hQ.1, by omega, hCD.1, hCD.2,
          by omega, hQ.2, by omega, by omega⟩
  · intro gq rem tRem qPRem wPRem snap ⟨hInvPau, hTRem, hQRem, hWRem, hWLe⟩
    obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj4 snap) flip hInvPau
    obtain ⟨⟨c₀, hL, hRun⟩, hCanW, _⟩ :=
      wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17) hw0 hCap217 hQLe
        (ramPhaseHaltsStepAt_mono_S_mem hSR_bank
          (fun _ hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank) hH) hCnt hWds hCan
    refine ⟨⟨c₀, hL, ramRunHaltsFlat_mono (fun _ _ tU qP _ wP ⟨htU, hqP, hwP, _, hOut⟩ => ?_) hRun⟩,
      ramPhaseCanonQueriesWhere_mono hI2 hCanW⟩
    have hQ : qP ≤ qPRem ∧ flatWrapQPostNeed pack qTot rem (qPRem - qP) := by
      rcases hQRem with _ | _ <;>
        [exact ⟨by omega, Or.inl (by omega)⟩; exact ⟨by omega, Or.inr (by omega)⟩]
    refine ⟨by omega, hQ.1, by omega, ?_⟩
    rcases hOut with rfl | ⟨_, rfl | ⟨hEnc, hInv2, hRespLen⟩⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨hRespLen, by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hEnc],
        hInv2, by omega, hQ.2, by omega, by omega⟩
  · intro fuel rem tRem qPRem wPRem snap gq ⟨hInv2, hTRem, hQRem, hWRem, hWLe⟩ hRemPos hLen rem'
    have hStepLe := flatWrap_step_le (Pt := Pt) false hKB gq hLen
    exact wrap_byTag_phaseOK (nIO := nIO) (nAns := nAns) (S_R := S_R) (R := R) hw4 hSR_bank
      hCap217 (lt_of_lt_of_le (by omega) hPow64) (stepFuel_wrapHaltCap2_post ℓ w R ws.game gq)
      hI2 (pack.hPost fuel (proj4 snap) gq hInv2 hLen)
      fun _ hTightEq out _ tU qP _ wP ⟨htU, hqP, hwP, _, hOut⟩ => by
        have := fin2_update_sub1_sum rem (flatWrapTKMax w nIO R) (bhQueryKind gq) hRemPos
        have htU' := htU.trans hStepLe
        have := fin2_update_sub1_sum rem pack.wPostM (bhQueryKind gq) hRemPos
        have hQ : qP ≤ qPRem ∧ flatWrapQPostNeed pack fuel rem' (qPRem - qP) := by
          rcases hQRem with _ | _
          · have := fin2_le_max pack.qPostM (bhQueryKind gq); rw [Nat.succ_mul] at *
            exact ⟨by omega, Or.inl (by omega)⟩
          · have := fin2_update_sub1_sum rem pack.qPostM (bhQueryKind gq) hRemPos
            dsimp [rem', flatWrapQPostNeed] at this ⊢; exact ⟨by omega, Or.inr (by omega)⟩
        dsimp only [rem'] at *
        refine ⟨by omega, hQ.1, by omega, ?_⟩
        rcases hOut with rfl | ⟨hOutLen, rfl | ⟨hEnc, hInv2', hDlLen⟩⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
        · have hRespLen : out.length ≤ bhAnsBudgetTight S ℓ gq := by
            by_cases hDI : isBhDlOrIj gq
            · have h8 : bhAnsBudgetTight S ℓ gq = 8 * ℓ + 1024 := by
                rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
                  first | exact False.elim hDI | rfl
              rw [h8]; exact hDlLen hDI
            · rw [hTightEq hDI]; exact hOutLen
          exact Or.inr ⟨hRespLen, by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hEnc],
            hInv2', by omega, hQ.2, by omega, by omega⟩
  · intro tRem qPRem wPRem snap b ⟨⟨m, hInv2⟩, hTRem, hQRem, hWRem, _⟩
    exact wrap_lift4_phaseOK (nIO := nIO) (nAns := nAns) (S_R := S_R) (R := R) (T := R.tFin)
      (qB := pack.qF) (wB := pack.wF) hSR_bank hI2 (pack.hFin m (proj4 snap) b flip hInv2)
      fun _ _ tU qP _ wP ⟨htU, hqP, hwP, _, _⟩ => ⟨by omega, by omega, by omega⟩

end SharedPrefixWrapSpec

/-! ## §3. Honest-Path Non-Abort (`FlatModelNoAbortPred`) & Exact `wrapHaltCap2` ↔ `R` Kernel Coupling -/

section SharedHonestCoupling

theorem sessHonestAns_imp_short {ℓ qep n : ℕ} (S : Setup)
    (smq : (SessGA ℓ).Domain) (a : (SessGA ℓ).Range smq) (h : SessHonestAns ℓ smq a) :
    ShortAnsAt (SessGA ℓ) (fun _ => sessionGameAnsBound ℓ qep n) smq a := by
  have := (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep (.inr ⟨0, smq⟩)).trans
    (modelGameAnsBudget_le_sessionGameAnsBound S ℓ qep n (.inr ⟨0, smq⟩))
  have := sessHonestAnsBudget_eq_bhAnsBudgetTight S ℓ 0 smq
  have hSh := h.1; unfold ShortAnsAt at hSh ⊢; dsimp only at hSh ⊢; omega

theorem sessHonestAns_nonempty (ℓ : ℕ) (q : (SessG ℓ).Domain) :
    ∃ a : (SessG ℓ).Range q, SessHonestAns ℓ q a := by
  rcases q with (((qTr | qCh) | qDl) | qIj) | qCr <;>
    refine ⟨none, ?_, by first | trivial | (intro _ _ _ h; nomatch h) | (intro _ h; nomatch h)⟩ <;>
    (simp only [ShortAnsAt, sessHonestAnsBudget, BitCodec.encode,
      List.length_cons, List.length_append, List.length_nil]; omega)

@[expose] def MPrimSessHonestBoth (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop
  | .inl pq, a => ShortAnsAt (MPrimGA ℓ Pt) (mprimTightBudget ℓ) pq a ∧
                  ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a
  | .inr sq, a => SessHonestAns ℓ sq a

theorem mprimSessHonestBoth_imp_honest {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) (a : (MPrimGA ℓ Pt + SessGA ℓ).Range q)
    (h : MPrimSessHonestBoth ℓ q a) : MPrimSessHonest ℓ q a := by
  rcases q with _ | _ <;> first | exact h.1 | exact h

theorem mprimSessHonestBoth_imp_short {Pt : Type} [BitCodec Pt] {ℓ qep n : ℕ} (S : Setup)
    (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) (a : (MPrimGA ℓ Pt + SessGA ℓ).Range q)
    (h : MPrimSessHonestBoth ℓ q a) :
    ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n)) q a := by
  rcases q with pq | sq
  · exact (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ)
      (mprimAnsBudget ℓ) _ pq a).2 h.2
  · exact (shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ)
      (mprimAnsBudget ℓ) _ sq a).2 (sessHonestAns_imp_short S sq a h)

theorem support_restrictAnsPred_mono {ι : Type} {W : OracleSpec ι}
    {P₁ P₂ : (q : W.Domain) → W.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a)
    {α : Type} (X : OracleComp (unifSpec + W) α) :
    ∀ a ∈ support (simulateQ (restrictAnsPred (spec := W) P₁) X),
      a ∈ support (simulateQ (restrictAnsPred (spec := W) P₂) X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ ha; simpa using ha
  | query_bind q _ ih =>
      intro a ha; rcases q with u | wq
      · rw [resPred_inl_bind, mem_support_bind_iff] at ha; rw [resPred_inl_bind, mem_support_bind_iff]
        obtain ⟨r, _, hr⟩ := ha; exact ⟨r, by simp, ih r a hr⟩
      · rw [resPred_inr_bind, mem_support_bind_iff] at ha; rw [resPred_inr_bind, mem_support_bind_iff]
        obtain ⟨⟨y, hy⟩, _, hr⟩ := ha; exact ⟨⟨y, hImp wq y hy⟩, by simp, ih y a hr⟩

private theorem isQueryBoundP_restrictAnsPred_mono {ι : Type} {W : OracleSpec ι}
    {P₁ P₂ : (q : W.Domain) → W.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a)
    {α : Type} (X : OracleComp (unifSpec + W) α)
    {p : (unifSpec + W).Domain → Prop} [DecidablePred p] :
    ∀ {B : ℕ}, IsQueryBoundP (simulateQ (restrictAnsPred (spec := W) P₂) X) p B →
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := W) P₁) X) p B := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind q _ ih =>
      intro B hX; rcases q with u | wq
      · rw [resPred_inl_bind, isQueryBoundP_query_bind_iff] at hX ⊢
        exact ⟨hX.1, fun r => ih r (hX.2 r)⟩
      · rw [resPred_inr_bind, isQueryBoundP_query_bind_iff] at hX ⊢
        exact ⟨hX.1, fun a => ih a.1 (hX.2 ⟨a.1, hImp wq a.1 a.2⟩)⟩

private theorem simulateQ_liftM_unif {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    (impl : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + W₂)))
    (hInl : ∀ u, impl (.inl u) = liftM (OracleSpec.query (spec := unifSpec + W₂) (.inl u)))
    {β : Type} (c : ProbComp β) :
    simulateQ impl (liftM c : OracleComp (unifSpec + W₁) β) =
      (liftM c : OracleComp (unifSpec + W₂) β) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u' my ihy =>
      change simulateQ impl (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inl u')) >>=
        fun r => (liftM (my r) : OracleComp (unifSpec + W₁) β)) = _
      simp only [simulateQ_bind, simulateQ_spec_query, hInl]; exact bind_congr ihy

section SharedMPHelpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  {ℓ : ℕ}

theorem mprim_honestBoth_of_sim {ιW ι₂ : Type} {W : OracleSpec ιW} {W₂ : OracleSpec ι₂}
    (MP : ModelPrimBundle ℓ Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (impl : QueryImpl (unifSpec + W) (OracleComp (unifSpec + W₂)))
    (hInl : ∀ u, impl (.inl u) = liftM (OracleSpec.query (spec := unifSpec + W₂) (.inl u)))
    (pq : (MPrimGA ℓ Pt).Domain) (y : (MPrimGA ℓ Pt).Range pq)
    (hy : y ∈ support (simulateQ impl (simMPrimAdv ℓ Pt MP W (.inr (.inl pq))))) :
    MPrimSessHonestBoth ℓ (.inl pq) y := by
  have hTight := mprim_tightShortAnsAt ℓ Pt hPt MP hP hSpqr
  have hShort := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  cases pq <;>
    (dsimp only [simMPrimAdv] at hy; rw [simulateQ_liftM_unif impl hInl] at hy;
     have hS := mem_support_liftM_probComp _ y hy; exact ⟨hTight _ y hS, hShort _ y hS⟩)

private theorem support_simMPrimAdv_restrictAnsPred_subset {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimBundle ℓ Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {P_W : (q : W.Domain) → W.Range q → Prop}
    {P_sum : (q : (MPrimGA ℓ Pt + W).Domain) → (MPrimGA ℓ Pt + W).Range q → Prop}
    (hInl : ∀ pq y, MPrimSessHonestBoth ℓ (.inl pq) y → P_sum (.inl pq) y)
    (hInr : ∀ wq y, P_W wq y → P_sum (.inr wq) y)
    {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α) :
    ∀ x ∈ support (simulateQ (restrictAnsPred (spec := W) P_W) (simulateQ (simMPrimAdv ℓ Pt MP W) c)),
      x ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + W) P_sum) c) := by
  induction c using OracleComp.inductionOn with
  | pure _ => intro _ hx; simpa using hx
  | query_bind q _ ih =>
      intro x hx; rcases q with u | (pq | wq)
      · rw [simulateQ_bind, simulateQ_spec_query] at hx
        change x ∈ support (simulateQ (restrictAnsPred P_W)
          (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) >>= _)) at hx
        rw [resPred_inl_bind, mem_support_bind_iff] at hx; rw [resPred_inl_bind, mem_support_bind_iff]
        obtain ⟨v, _, hv⟩ := hx; exact ⟨v, by simp, ih v x hv⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hx
        obtain ⟨y, hy, hx'⟩ := hx
        rw [resPred_inr_bind, mem_support_bind_iff]
        exact ⟨⟨y, hInl pq y (mprim_honestBoth_of_sim MP hPt hP hSpqr _ (fun _ => rfl) pq y hy)⟩,
          by simp, ih y x hx'⟩
      · rw [simulateQ_bind, simulateQ_spec_query] at hx
        change x ∈ support (simulateQ (restrictAnsPred P_W)
          (liftM (OracleSpec.query (spec := unifSpec + W) (.inr wq)) >>= _)) at hx
        rw [resPred_inr_bind, mem_support_bind_iff] at hx; rw [resPred_inr_bind, mem_support_bind_iff]
        obtain ⟨y, _, hx'⟩ := hx; exact ⟨⟨y.1, hInr wq y.1 y.2⟩, by simp, ih y.1 x hx'⟩

theorem support_simMPrimAdv_restrictAnsPred_subset_supportAnsAt {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimBundle ℓ Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {P_W : (q : W.Domain) → W.Range q → Prop} {ansW : W.Domain → ℕ}
    (hShort : ∀ q a, P_W q a → ShortAnsAt W ansW q a)
    {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α) :
    ∀ x ∈ support (simulateQ (restrictAnsPred (spec := W) P_W) (simulateQ (simMPrimAdv ℓ Pt MP W) c)),
      x ∈ supportAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW) c := by
  unfold supportAnsAt; rw [restrictAnsAt_eq_restrictAnsPred]
  exact support_simMPrimAdv_restrictAnsPred_subset MP hPt hP hSpqr
    (fun pq y hy => (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := W) (mprimAnsBudget ℓ) ansW pq y).2 hy.2)
    (fun wq y hy => (shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := W) (mprimAnsBudget ℓ) ansW wq y).2 (hShort wq y hy)) c

theorem support_simMPrimAdv_restrictAnsPred_subset_supportHonest
    (MP : ModelPrimBundle ℓ Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    ∀ a ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)),
      a ∈ support (simulateQ
        (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) X) :=
  support_simMPrimAdv_restrictAnsPred_subset MP hPt hP hSpqr (fun _ _ h => h) (fun _ _ h => h) X

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] in
private theorem support_restrictAnsPred_subset_supportAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {P : (q : W.Domain) → W.Range q → Prop} {ansB : W.Domain → ℕ}
    (hSub : ∀ q a, P q a → ShortAnsAt W ansB q a) {α : Type} (c : OracleComp (unifSpec + W) α) :
    ∀ x ∈ support (simulateQ (restrictAnsPred (spec := W) P) c),
      x ∈ supportAnsAt (spec := W) ansB c := by
  unfold supportAnsAt; rw [restrictAnsAt_eq_restrictAnsPred]; exact support_restrictAnsPred_mono hSub c

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] in
private def attachProbComp {β : Type} {P : β → Prop} (c : ProbComp β)
    (hP : ∀ y ∈ support c, P y) : ProbComp { y // P y } :=
  match c with
  | .pure y => pure ⟨y, hP y (by simp)⟩
  | .queryBind u my =>
      liftM (OracleSpec.query (spec := unifSpec) u) >>= fun r =>
        attachProbComp (my r) (fun y hy => hP y (by
          change y ∈ support (liftM (OracleSpec.query (spec := unifSpec) u) >>= my)
          rw [mem_support_bind_iff]; exact ⟨r, by simp, hy⟩))

private theorem simulateQ_simMPrimAdv_eq_of_restrictAnsPred_eq
    (MP : ModelPrimBundle ℓ Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} (X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hEq : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) X =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) Y) :
    eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) Y) := by
  have hTight := mprim_tightShortAnsAt ℓ Pt hPt MP hP hSpqr
  have hShort := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  let mpImpl : (pq : (MPrimGA ℓ Pt).Domain) → ProbComp ((MPrimGA ℓ Pt).Range pq) :=
    SignalPqxdh.primImpl MP.P + _root_.SessionPrim.sessPrimImpl ℓ Pt
      MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
  let liftImpl : QueryImpl (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)))
    | .inl u => liftM (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inl u))
    | .inr (.inl pq) => liftM (attachProbComp (P := fun y => MPrimSessHonestBoth ℓ (.inl pq) y)
        (mpImpl pq) (fun y hy => ⟨hTight pq y hy, hShort pq y hy⟩))
    | .inr (.inr sq) => liftM (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inr sq))
  have hLift : ∀ {β : Type} {P : β → Prop} (c : ProbComp β) (hc : ∀ y ∈ support c, P y)
      (f : β → OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) α),
      (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (liftM c : OracleComp (unifSpec + SessGA ℓ) β) >>= f) =
      ((liftM (attachProbComp c hc) :
        OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) _) >>= fun y => f y.1) := by
    intro β P c hc f; induction c using OracleComp.inductionOn with
    | pure _ => change (simulateQ _ (pure _) >>= f) = (pure _ >>= _); simp
    | query_bind u' my ihy =>
        change (simulateQ (restrictAnsPred (SessHonestAns ℓ))
          (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u')) >>=
            fun r => (liftM (my r) : OracleComp (unifSpec + SessGA ℓ) β)) >>= f) =
          ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inl u')) >>=
            fun r => (liftM (attachProbComp (my r) _) : OracleComp _ _)) >>= fun y => f y.1)
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsPred]; rw [bind_assoc, bind_assoc]
        exact bind_congr fun r => ihy r _
  have hFactor : ∀ (Z : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α),
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) Z) =
      simulateQ liftImpl
        (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) Z) := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        rcases q with u | (pq | sq)
        · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, restrictAnsPred, liftImpl]; exact bind_congr ih
        · rw [resPred_inr_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
          dsimp only [liftImpl]
          rw [show simMPrimAdv ℓ Pt MP (SessGA ℓ) (.inr (.inl pq)) = liftM (mpImpl pq) by cases pq <;> rfl, hLift]
          exact bind_congr fun y => ih y.1
        · rw [resPred_inr_bind, simulateQ_bind, simulateQ_spec_query]
          change simulateQ (restrictAnsPred (SessHonestAns ℓ))
            (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>= _) = _
          rw [resPred_inr_bind, simulateQ_bind, simulateQ_spec_query]; dsimp only [liftImpl]
          exact bind_congr fun a => ih a.1
  unfold eqOnAnsPred; rw [hFactor X, hFactor Y, hEq]

theorem evalRAMPhase_noInr_support_subset_honest {r w T S : ℕ}
    (MP : ModelPrimBundle ℓ Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {p : RAMProgram r} {ansSess : (SessGA ℓ).Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hHead : ∀ rl bs', qBufOK rl bs' → bs'.head? = some false)
    (hNoG : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p T T S
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) memOK post snap bs)
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w qBufOK p T
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap bs)
    (_hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (_hLawS : LawfulBitCodec (SessGA ℓ).Domain) :
    ∀ x ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T snap bs))),
      x ∈ support (simulateQ
        (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T snap bs)) := by
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) ansSess
  let noQ {α : Type} (M : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :=
    IsQueryBoundP M (fun q => q.isRight = true) 0
  have hNoQ : ∀ {α : Type} (M : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) {a}, noQ M →
      a ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) M)) →
      a ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ)) M) ∧
      a ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansW M := fun M => by
    induction M using OracleComp.inductionOn with
    | pure _ => intro _ _ ha; simp [supportAnsAt] at ha ⊢; exact ha
    | query_bind q _ ih =>
        intro a h0 ha; dsimp only [noQ] at h0; rw [isQueryBoundP_query_bind_iff] at h0; rcases q with u | _
        · rw [simulateQ_bind, simulateQ_spec_query] at ha
          change a ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
            (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)) >>= _)) at ha
          rw [simulateQ_bind, simulateQ_spec_query] at ha
          simp only [restrictAnsAt, mem_support_bind_iff] at ha
          obtain ⟨v, _, hv⟩ := ha; have hI := ih v (by simpa using h0.2 v) hv
          unfold supportAnsAt; rw [restrictAnsAt_eq_restrictAnsPred]
          exact ⟨by rw [resPred_inl_bind, mem_support_bind_iff]; exact ⟨v, by simp, hI.1⟩,
                 by rw [resPred_inl_bind, mem_support_bind_iff]; exact ⟨v, by simp, hI.2⟩⟩
        · have := h0.1; simp at this
  have hNoQ_step : ∀ c, (∀ a b d e, p[c.pc]? ≠ some (.query a b d e)) →
      noQ (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c) := fun c hNQ => by
    unfold ramStepWithin; cases hp : p[c.pc]? with
    | none => exact isQueryBoundP_pure _ _ _
    | some instr =>
        dsimp only; split_ifs
        · refine isQueryBoundP_bind_zero_left_flat ?_ fun s _ => by
            cases s <;> (dsimp only; (try split_ifs) <;> exact isQueryBoundP_pure _ _ _)
          unfold ramStep; rw [hp]; cases instr with
          | query => exact absurd hp (hNQ _ _ _ _)
          | rand => exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun _ => by
              simp only [Sum.isRight, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> exact isQueryBoundP_pure _ _ _⟩
          | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> exact isQueryBoundP_pure _ _ _)
          | «macro» => simp [RAMMacros.none]
          | _ => dsimp only; (try split_ifs) <;> exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_pure _ _ _
  let rec go : ∀ fuel c, ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w qBufOK p T ansW fuel c →
      ∀ o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T fuel c))),
        o ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
          (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T fuel c))
    | 0, _, _, _, ho => by simpa [ramRunWithin] using ho
    | _ + 1, c, ⟨hHd, hSt⟩, o, ho => by
        unfold ramRunWithin at ho ⊢; rw [simulateQ_bind, simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hStMem, hContMem⟩ := ho
        have hStep :
            st ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
              (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c)) ∧
            st ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansW
              (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c) := by
          cases hp : p[c.pc]? with
          | none => exact hNoQ _ (hNoQ_step c (by simp [hp])) hStMem
          | some instr =>
              cases instr with
              | query ptr len out outLen =>
                  unfold ramStepWithin ramStep at hStMem ⊢; rw [hp] at hStMem hHd ⊢; dsimp only at hStMem ⊢
                  by_cases hPre :
                      c.time + ramInstrPreCost w RAMMacros.none (.query ptr len out outLen) c.data.regs ≤ T
                  · simp only [hPre, ↓reduceIte] at hStMem ⊢
                    by_cases hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
                    · simp only [hFit, ↓reduceIte] at hStMem ⊢
                      cases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
                          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                      | none =>
                          exact hNoQ _ (by simp only [pure_bind]; exact isQueryBoundP_pure _ _ _)
                            (by rwa [hDec] at hStMem)
                      | some pr =>
                          rw [hDec] at hStMem; rcases pr with ⟨q, _⟩
                          have hHeadF := hHead _ _ (hHd (by simp [ramInstrPreCost] at hPre; omega))
                          cases q with
                          | inr _ =>
                              cases hu : unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len) with
                              | nil => rw [hu] at hHeadF; cases hHeadF
                              | cons _ tl =>
                                  rw [hu] at hHeadF hDec; cases hHeadF; simp only [BitCodec.decode] at hDec
                                  cases BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) tl <;> simp at hDec
                          | inl pq =>
                              dsimp only at hStMem ⊢
                              rw [bind_assoc, simulateQ_bind, simulateQ_bind,
                                show simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
                                  (query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inr (.inl pq))) =
                                  simMPrimAdv ℓ Pt MP (SessGA ℓ) (.inr (.inl pq)) from simulateQ_spec_query _ _,
                                mem_support_bind_iff] at hStMem
                              obtain ⟨y, hy, hEqSt⟩ := hStMem
                              have hHy := mprim_honestBoth_of_sim MP hPt hP hSpqr
                                (restrictAnsAt (spec := SessGA ℓ) ansSess) (fun _ => rfl) pq y hy
                              have hCB := hNoQ _ (by split_ifs <;> simp only [pure_bind] <;>
                                (try split_ifs) <;> exact isQueryBoundP_pure _ _ _) hEqSt
                              unfold supportAnsAt; rw [restrictAnsAt_eq_restrictAnsPred]
                              refine ⟨?_, ?_⟩ <;>
                                (rw [bind_assoc, simulateQ_bind,
                                   show ∀ impl, simulateQ impl
                                     (query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inr (.inl pq))) =
                                     impl (.inr (.inl pq)) from fun impl => simulateQ_spec_query impl _]
                                 simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc,
                                   Function.comp_apply, pure_bind, mem_support_bind_iff])
                              · exact ⟨⟨y, hHy⟩, by simp, hCB.1⟩
                              · exact ⟨⟨y, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt)
                                  (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) ansSess pq y).2 hHy.2⟩,
                                  by simp, hCB.2⟩
                    · simp only [hFit, ↓reduceIte, pure_bind] at hStMem ⊢
                      exact hNoQ _ (isQueryBoundP_pure _ _ _) hStMem
                  · simp only [hPre, ↓reduceIte] at hStMem ⊢
                    exact hNoQ _ (isQueryBoundP_pure _ _ _) hStMem
              | _ => exact hNoQ _ (hNoQ_step c (by simp [hp])) hStMem
        rw [simulateQ_bind, mem_support_bind_iff]; refine ⟨st, hStep.1, ?_⟩
        cases st with
        | fault | halt _ _ => simpa using hContMem
        | next c' => exact go _ c' (hSt (.next c') hStep.2) o hContMem
  obtain ⟨c₀, hLoad, _⟩ := hNoG
  intro x hx; unfold evalRAMPhase ramRunPhase at hx ⊢; rw [hLoad] at hx ⊢; dsimp only at hx ⊢
  rw [simulateQ_bind, simulateQ_bind, mem_support_bind_iff] at hx
  obtain ⟨o, ho, hx'⟩ := hx; rw [simulateQ_bind, mem_support_bind_iff]
  exact ⟨o, go T c₀ (hCan c₀ hLoad) o ho, by cases o <;> simpa using hx'⟩

end SharedMPHelpers

@[expose] def midToRes {S : Setup} {ℓ r r' : ℕ}
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (f : RAMSnapshot r → RAMSnapshot r') :
    RAMTransducerMid (BhG S ℓ) Bool r → RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool r'
  | .done b snap => .done b (f snap)
  | .paused gq snap cont =>
      .paused gq (f snap) fun a => simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (cont a.1)

/-- Shared `FlatModelNoAbortPred` specialization for `wrapHaltCap2 ℓ R` (reused in `FlatPrefixBundle.close_sessMix`). -/
abbrev FlatWrapNoAbortPred {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n qTot S_R Q_R W_R : ℕ) (counts : Fin 2 → ℕ)
    (MP : ModelPrimBundle ℓ Pt) (R : TwoStageRAMTransducer) (flip : Bool)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) qTot S_R Q_R W_R counts R) : Prop :=
  letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  let nIO := sessionIOBound ℓ qep n; let ws := prefixWire S ℓ Pt
  let P_bh := fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  FlatModelNoAbortPred MP w nIO bhQueryKind counts (wrapHaltCap2 ℓ R) ws flip qTot qTot
    (fun _ => sessionGameAnsBound ℓ qep n) (SessHonestAns ℓ)
    (flatWrapInvPre pack) (flatWrapInvPaused pack) (flatWrapInvPost pack)
    (fun fuel rem snap_w =>
      RAMStage1LoopHonestRespPred ws R w RAMMacros.none 2 qTot nIO P_bh
        (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) fuel rem (proj4 snap_w) ∧
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel (proj4 snap_w))
    (fun gq rem snap_w => bhAnsBudgetTight S ℓ gq = 2 ^ 17 ∧
      RAMStage2PausedHonestRespPred ws R w RAMMacros.none 2 qTot rem nIO P_bh
        (fun _ _ => True) (MPrimSessHonest ℓ)
        (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0) gq (proj4 snap_w))
    (fun fuel rem snap_w => RAMStage2PostLoopHonestRespPred ws R w RAMMacros.none 2 nIO P_bh
      (MPrimSessHonest ℓ) fuel rem (proj4 snap_w))

/-- Shared `RAMPhaseHaltsFlat ∧ RAMPhaseCanonQueriesWhere` bundle for Stage-1 `R₁` phases. -/
abbrev flatR1PhaseOK {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w nIO r1Sz r : ℕ)
    (allowK : Fin 2 → Prop) (p : RAMProgram r) (T : ℕ)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  RAMPhaseHaltsFlat (MPrimGA ℓ Pt + BhGA S ℓ) w p T T r1Sz ansW (fun s => ∀ a ∈ s, a < r1Sz) post snap bs ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
      (flatR1QBufOK (BhGA S ℓ) Pt ℓ nIO bhQueryKind allowK) p T ansW snap bs

section PrivateCoupling

private local instance instBhGRangeCodec {S : Setup} {ℓ : ℕ} :
    ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec

variable {Pt : Type} [BitCodec Pt]
variable {S : Setup} {ℓ qep w n nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
variable {R : TwoStageRAMTransducer}

local notation "WS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "simBoth" => simulateQ (restrictAnsPred (spec := WS) (MPrimSessHonestBoth ℓ))
local notation "simHon" => simulateQ (restrictAnsPred (spec := WS) (MPrimSessHonest ℓ))
local notation "simSess" => simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
local notation "evMS" => evalRAMPhase (spec := WS) w RAMMacros.none
local notation "wsP" => prefixWire S ℓ Pt
local notation "PackT" =>
  PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R
local notation "dfltBh" =>
  (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], (0 : BitVec 256))

private def Pbh (w : ℕ) (S : Setup) (ℓ : ℕ) :
    (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
  fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a

local notation "resBh" => simulateQ (restrictAnsPred (spec := BhG S ℓ) (Pbh w S ℓ))
local notation "LoopHon1" =>
  RAMStage1LoopHonestRespPred wsP R w RAMMacros.none 2 qTot nIO (Pbh w S ℓ)
    (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True)
local notation "PauHon2" => fun rem =>
  RAMStage2PausedHonestRespPred wsP R w RAMMacros.none 2 qTot rem nIO
    (Pbh w S ℓ) (fun _ _ => True) (MPrimSessHonest ℓ) dfltBh
local notation "PostHon2" =>
  RAMStage2PostLoopHonestRespPred wsP R w RAMMacros.none 2 nIO
    (Pbh w S ℓ) (MPrimSessHonest ℓ)

omit [BitCodec Pt] in
private theorem bh_resp_nonNil {gq : (BhGA S ℓ).Domain} {bits : List Bool}
    (hEq : bits = BitCodec.encode ((wsP).game.decR gq bits)) : bits ≠ [] := fun hNil => by
  have h := encode_bhRange_pos S ℓ gq ((wsP).game.decR gq [])
  rw [hNil] at hEq; rw [← hEq] at h; exact Nat.not_lt_zero 0 h

private theorem wrapByTag_honestEq {T qB wB cap0 cap1 : ℕ} {p₀ : RAMProgram R.r}
    {qBufOK : ℕ → List Bool → Prop} {post₀ : List Bool → RAMSnapshot R.r → Prop}
    {snap : RAMSnapshot (wrapHaltCap2 ℓ R).r} {gq : (BhGA S ℓ).Domain}
    (hWin : RAMWordWindow w) (hCap0 : Fits w cap0) (hCap1 : Fits w cap1)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n)
    (hPack : WrapPack Pt ℓ w nAns S_R R.r T qB wB p₀ qBufOK post₀ (proj4 snap) (BitCodec.encode gq))
    (hLenOK : ∀ bTag : Bool, bhAnsBudgetTight S ℓ gq ≤ (if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17) →
      ∀ pr ∈ support (simHon (evMS p₀ T (proj4 snap) (BitCodec.encode gq))),
        pr.1.length ≤ if bTag then cap1 else cap0) :
    simBoth (Prod.map id proj4 <$> evMS (wrapHaltCapByTag cap0 cap1 p₀) (T + 16) snap (BitCodec.encode gq)) =
    simBoth (evMS p₀ T (proj4 snap) (BitCodec.encode gq)) := by
  obtain ⟨bTag, _, hEncEq, hTightLe, _⟩ := bhGA_encode_cons S ℓ gq
  obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := hPack
  have hWrap := (wrapHaltCapByTag_phaseHaltsFlat_and_honest (cap0 := cap0) (cap1 := cap1)
    (le_trans (by decide) hWin.1) hCap0 hCap1 hQLe (hEncEq ▸ hH) (hEncEq ▸ hCnt) (hEncEq ▸ hWds)
    (hEncEq ▸ hCan)).2.2 (MPrimSessHonestBoth ℓ) (hAnsEq ▸ mprimSessHonestBoth_imp_short S)
    fun pr hpr0 => hLenOK bTag hTightLe pr
      (hEncEq ▸ support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr0)
  rwa [← hEncEq] at hWrap

private theorem wrapPre_honestEq (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n) (pack : PackT)
    {fuel : ℕ} {rem : Fin 2 → ℕ} {snap : RAMSnapshot (wrapHaltCap2 ℓ R).r}
    {gq : (BhGA S ℓ).Domain} (hInv1 : pack.Inv1 (fuel + 1) (proj4 snap))
    (hHon : LoopHon1 (fuel + 1) rem (proj4 snap))
    (hPau : PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R (fuel + 1) (proj4 snap))
    (hRemPos : 0 < rem (bhQueryKind gq)) (hLen : (BitCodec.encode gq).length ≤ nIO) :
    simBoth (Prod.map id proj4 <$> evMS (wrapHaltCap2 ℓ R).handlePreP
      (stepFuel w (wrapHaltCap2 ℓ R).tPre (wrapHaltCap2 ℓ R).tPreK (wsP).game gq) snap (BitCodec.encode gq)) =
    simBoth (evMS R.handlePreP (stepFuel w R.tPre R.tPreK (wsP).game gq) (proj4 snap) (BitCodec.encode gq)) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  rw [stepFuel_wrapHaltCap2_pre]
  refine wrapByTag_honestEq hWin (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by omega) hPow64)
    hAnsEq (pack.hPre fuel (proj4 snap) gq hInv1 hLen) fun bTag hTightLe pr hpr => ?_
  have hH1 := hHon.2 gq (bhQueryKind gq) rfl hRemPos hLen pr hpr
  have hP1 := hPau gq hLen pr hpr
  rcases hp1 : pr.1 with _ | ⟨_ | _, tlOut⟩
  · rw [hp1] at hH1; exact False.elim hH1
  · rw [hp1] at hH1; have hSh := hH1.2.1.1; unfold ShortAnsAt at hSh
    rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hH1.1] at hSh
    simp only [List.length_cons]
    cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hTightLe ⊢ <;> omega
  · rw [hp1] at hP1; simp only [List.length_cons, hP1.2]; cases bTag <;> simp

private theorem wrapRes_honestEq (hWin : RAMWordWindow w)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n) (pack : PackT)
    {gq : (BhGA S ℓ).Domain} {rem : Fin 2 → ℕ} {snap : RAMSnapshot (wrapHaltCap2 ℓ R).r}
    {flip : Bool} (hInvPau : pack.InvPau gq (proj4 snap))
    (hTight217 : bhAnsBudgetTight S ℓ gq = 2 ^ 17) (hPauHon : PauHon2 rem gq (proj4 snap)) :
    simBoth (Prod.map id proj4 <$> evMS (wrapHaltCap2 ℓ R).resumeP (wrapHaltCap2 ℓ R).tRes snap [flip]) =
    simBoth (evMS R.resumeP R.tRes (proj4 snap) [flip]) := by
  obtain ⟨⟨_, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj4 snap) flip hInvPau
  exact (wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17) (pos_of_ramWordWindow hWin)
    (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hWin.1)) hQLe hH hCnt hWds hCan).2.2
    (MPrimSessHonestBoth ℓ) (hAnsEq ▸ mprimSessHonestBoth_imp_short S) fun pr hpr0 => by
      have hH1 := hPauHon flip trivial pr (support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr0)
      have hSh := hH1.2.1.1; unfold ShortAnsAt at hSh
      rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hH1.1, hTight217] at hSh; omega

private theorem wrapPost_honestEq (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n) (pack : PackT)
    {fuel : ℕ} {rem : Fin 2 → ℕ} {snap : RAMSnapshot (wrapHaltCap2 ℓ R).r}
    {gq : (BhGA S ℓ).Domain} (hInv2 : pack.Inv2 (fuel + 1) (proj4 snap))
    (hHon : PostHon2 (fuel + 1) rem (proj4 snap))
    (hRemPos : 0 < rem (bhQueryKind gq)) (hLen : (BitCodec.encode gq).length ≤ nIO) :
    simBoth (Prod.map id proj4 <$> evMS (wrapHaltCap2 ℓ R).handlePostP
      (stepFuel w (wrapHaltCap2 ℓ R).tPost (wrapHaltCap2 ℓ R).tPostK (wsP).game gq) snap (BitCodec.encode gq)) =
    simBoth (evMS R.handlePostP (stepFuel w R.tPost R.tPostK (wsP).game gq) (proj4 snap) (BitCodec.encode gq)) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  rw [stepFuel_wrapHaltCap2_post]
  refine wrapByTag_honestEq hWin (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by omega) hPow64)
    hAnsEq (pack.hPost fuel (proj4 snap) gq hInv2 hLen) fun _ hTightLe pr hpr => ?_
  have hH1 := hHon gq (bhQueryKind gq) rfl hRemPos hLen pr hpr
  have hSh := hH1.2.1.1; unfold ShortAnsAt at hSh
  rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hH1.1] at hSh; omega

private noncomputable def runStage1Res
    (X : OracleComp (unifSpec + specAnsPred (BhG S ℓ) (Pbh w S ℓ)) Bool) (fuel : ℕ)
    (snap : RAMSnapshot R.r) :
    OracleComp (unifSpec + specAnsPred WS (MPrimSessHonestBoth ℓ))
      (PrefixCtx × RAMTransducerMid (specAnsPred (BhG S ℓ) (Pbh w S ℓ)) Bool R.r) :=
  OracleComp.construct
    (fun b _ s => simBoth (evMS R.chDoneP R.tCD s [b]) >>= fun pr =>
      pure ((wsP).cCh.decodeOut pr.1, .done b pr.2))
    (fun q mx r f s => match q with
      | .inl u =>
          liftM (OracleSpec.query (spec := unifSpec + specAnsPred WS (MPrimSessHonestBoth ℓ)) (.inl u)) >>=
            fun v => r v f s
      | .inr gq => match f with
          | 0 => simBoth (evMS R.chDoneP R.tCD s [false]) >>= fun pr =>
              pure ((wsP).cCh.decodeOut pr.1, .done false pr.2)
          | f' + 1 =>
              simBoth (evMS R.handlePreP (stepFuel w R.tPre R.tPreK (wsP).game gq) s (BitCodec.encode gq)) >>=
                fun pr => match pr.1 with
                | true :: chBits => pure ((wsP).cCh.decodeOut chBits, .paused gq pr.2 mx)
                | false :: respBits =>
                    @dite _ (Pbh w S ℓ gq ((wsP).game.decR gq respBits)) (Classical.propDecidable _)
                      (fun h => r ⟨(wsP).game.decR gq respBits, h⟩ f' pr.2)
                      (fun _ => pure ((wsP).cCh.decodeOut [], .done false pr.2))
                | [] => pure ((wsP).cCh.decodeOut [], .done false pr.2))
    X fuel snap

private noncomputable abbrev runHR
    (X : OracleComp (unifSpec + specAnsPred (BhG S ℓ) (Pbh w S ℓ)) Bool) (fuel : ℕ)
    (snap : RAMSnapshot R.r) :
    OracleComp (unifSpec + specAnsPred WS (MPrimSessHonestBoth ℓ)) (Bool × RAMSnapshot R.r) :=
  runHandleLoopRes (Pbh w S ℓ)
    (fun gq s => simBoth (evMS R.handlePostP (stepFuel w R.tPost R.tPostK (wsP).game gq)
      s (BitCodec.encode gq)))
    (wsP).game.decR X fuel snap

local notation "runS1R" => runStage1Res (Pt := Pt) (S := S) (ℓ := ℓ) (w := w) (R := R)
local notation "AdvRes" => AdvPredBoundedRes (Pbh w S ℓ) bhQueryKind nIO

omit [BitCodec Pt] in
private theorem advRes_of_advGameBounded (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    {fuel : ℕ} {rem : Fin 2 → ℕ} (h : AdvGameBounded (wsP).game fuel rem nIO oa) :
    AdvRes (resBh oa) fuel rem :=
  advPredBoundedRes_of_counts (Pbh w S ℓ) bhQueryKind nIO oa fuel rem
    (isQueryBoundP_mono_pred h.1 (by rintro (_ | _) hq <;> exact hq) le_rfl)
    (fun k => isQueryBoundP_mono_pred (h.2.1 k) (fun q hq => by
      rcases q with _ | gq
      · simp at hq
      · exact decide_eq_true (congrArg Fin.val (of_decide_eq_true hq))) le_rfl) h.2.2

private theorem runRAMStage1Loop_factor_res_gen {r' : ℕ}
    (proj : RAMSnapshot r' → RAMSnapshot R.r) (preP chDoneP : RAMProgram r') (tPre : ℕ)
    (tPreK : List ℕ) (tCD : ℕ)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n) (pack : PackT)
    (hPreEq : ∀ fuel rem snap gq, pack.Inv1 (fuel + 1) (proj snap) → LoopHon1 (fuel + 1) rem (proj snap) →
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R (fuel + 1) (proj snap) →
      0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ nIO →
      simBoth (Prod.map id proj <$> evMS preP (stepFuel w tPre tPreK (wsP).game gq) snap (BitCodec.encode gq)) =
      simBoth (evMS R.handlePreP (stepFuel w R.tPre R.tPreK (wsP).game gq) (proj snap) (BitCodec.encode gq)))
    (hCDEq : ∀ snap b, simBoth (Prod.map id proj <$> evMS chDoneP tCD snap [b]) =
      simBoth (evMS R.chDoneP R.tCD (proj snap) [b]))
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool) :
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r'),
      AdvRes (resBh oa) fuel rem → pack.Inv1 fuel (proj snap) → LoopHon1 fuel rem (proj snap) →
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel (proj snap) →
      simBoth (Prod.map id (midToRes (Pbh w S ℓ) proj) <$>
          runRAMStage1Loop (W_chal₁ := WS) w RAMMacros.none preP
            (stepFuel w tPre tPreK (wsP).game) chDoneP tCD (wsP).game (wsP).cCh (wsP).cAOut oa fuel snap) =
        runS1R (resBh oa) fuel (proj snap) := by
  have hHonSub : ∀ q a, MPrimSessHonestBoth ℓ q a →
      ShortAnsAt WS (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) q a :=
    hAnsEq ▸ mprimSessHonestBoth_imp_short S
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro _ _ snap _ _ _ _
      simp only [runRAMStage1Loop, runStage1Res, OracleComp.construct_pure, map_bind, simulateQ_bind,
        map_pure, simulateQ_pure]
      rw [← hCDEq snap b, simulateQ_map, bind_map_left]; rfl
  | query_bind q mx ih =>
      intro fuel rem snap hAdv hInv1 hHon hPau; rcases q with u | gq
      · rw [resPred_inl_bind] at hAdv ⊢
        simp only [runRAMStage1Loop, runStage1Res, OracleComp.construct_query_bind, map_bind,
          simulateQ_bind]
        exact bind_congr fun v => ih v fuel rem snap (hAdv v) hInv1 hHon hPau
      · rw [resPred_inr_bind] at hAdv ⊢; obtain ⟨_, hLen, hRemPos, hAdvNext⟩ := hAdv
        cases fuel with
        | zero => omega
        | succ f' =>
            have hEq := hPreEq f' rem snap gq hInv1 hHon hPau hRemPos hLen
            obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hPre f' (proj snap) gq hInv1 hLen
            simp only [runRAMStage1Loop, runStage1Res, OracleComp.construct_query_bind,
              map_bind, simulateQ_bind]
            rw [← hEq, simulateQ_map, bind_map_left]
            refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
            have hpr' : (pr.1, proj pr.2) ∈ support (simBoth (evMS R.handlePreP
                (stepFuel w R.tPre R.tPreK (wsP).game gq) (proj snap) (BitCodec.encode gq))) := by
              rw [← hEq, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpr
            have hprH := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr'
            have hH1 := hHon.2 gq (bhQueryKind gq) rfl hRemPos hLen _ hprH
            have hP1 := hPau gq hLen _ hprH
            have hPost := (post_of_stepAt_evalRAMPhase hH
              (support_restrictAnsPred_subset_supportAnsAt hHonSub _ _ hpr')).2
            dsimp only [Prod.map, id]
            rcases hp1 : pr.1 with _ | ⟨_ | _, tlOut⟩
            · rw [hp1] at hH1; exact False.elim hH1
            · rw [hp1] at hH1 hP1 hPost; simp only [hH1.2.1, ↓reduceDIte]
              exact ih ((wsP).game.decR gq tlOut) f' _ pr.2 (hAdvNext ⟨_, hH1.2.1⟩) hPost.2.1 hH1.2.2 hP1
            · simp [midToRes]

private theorem advRes_mono_fuel
    (X : OracleComp (unifSpec + specAnsPred (BhG S ℓ) (Pbh w S ℓ)) Bool) :
    ∀ {f₁ f₂ : ℕ} {rem : Fin 2 → ℕ}, f₁ ≤ f₂ → AdvRes X f₁ rem → AdvRes X f₂ rem := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; trivial
  | query_bind q _ ih =>
      intro f₁ f₂ rem hLe hAdv; rcases q with u | gq
      · exact fun v => ih v hLe (hAdv v)
      · obtain ⟨hF, hLen, hRem, hNext⟩ := hAdv
        exact ⟨lt_of_lt_of_le hF hLe, hLen, hRem, fun a => ih a (by omega) (hNext a)⟩

private theorem deq_bind_of_pushEq {α β γ : Type}
    (oa₁ : ProbComp α) (oa₂ : ProbComp β) (f₁ : α → γ) (f₂ : β → γ)
    (hPush : f₁ <$> oa₁ = f₂ <$> oa₂) (k₁ : α → ProbComp Bool) (k₂ : β → ProbComp Bool)
    (hPt : ∀ a b, a ∈ support oa₁ → f₁ a = f₂ b → k₁ a =ᵈ k₂ b) :
    (oa₁ >>= k₁) =ᵈ (oa₂ >>= k₂) := by
  let F : γ → ProbComp Bool := fun c =>
    @dite _ (∃ a ∈ support oa₁, f₁ a = c) (Classical.propDecidable _)
      (fun h => k₁ (Classical.choose h)) (fun _ => oa₁ >>= k₁)
  have hSame : ∀ a₁ a₂, a₁ ∈ support oa₁ → a₂ ∈ support oa₁ → f₁ a₁ = f₁ a₂ → k₁ a₁ =ᵈ k₁ a₂ := by
    intro a₁ a₂ h1 h2 hEq
    have hM : f₁ a₁ ∈ support (f₂ <$> oa₂) := by rw [← hPush, support_map]; exact Set.mem_image_of_mem _ h1
    rw [support_map, Set.mem_image] at hM; obtain ⟨b, _, hb⟩ := hM
    exact (hPt a₁ b h1 hb.symm).trans (hPt a₂ b h2 (hEq.symm.trans hb.symm)).symm
  have hL : (oa₁ >>= k₁) =ᵈ ((f₁ <$> oa₁) >>= F) := by
    rw [bind_map_left]
    refine evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_congr_of_support _ _ _ fun a ha => ?_)
    have hEx : ∃ a' ∈ support oa₁, f₁ a' = f₁ a := ⟨a, ha, rfl⟩
    simp only [hEx, ↓reduceDIte]
    exact (hSame a _ ha (Classical.choose_spec hEx).1 (Classical.choose_spec hEx).2.symm).evalDist_eq
  have hR : ((f₂ <$> oa₂) >>= F) =ᵈ (oa₂ >>= k₂) := by
    rw [bind_map_left]
    refine evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_congr_of_support _ _ _ fun b hb => ?_)
    have hEx : ∃ a' ∈ support oa₁, f₁ a' = f₂ b := by
      have hM : f₂ b ∈ support (f₁ <$> oa₁) := by rw [hPush, support_map]; exact Set.mem_image_of_mem _ hb
      rwa [support_map, Set.mem_image] at hM
    simp only [hEx, ↓reduceDIte]
    exact (hPt _ b (Classical.choose_spec hEx).1 (Classical.choose_spec hEx).2).evalDist_eq
  exact hL.trans ((by rw [hPush] : ((f₁ <$> oa₁) >>= F) =ᵈ ((f₂ <$> oa₂) >>= F)).trans hR)

private theorem stageOne_zero_eq_and_supp :
    (∀ {α : Type} (X Y : OracleComp (unifSpec + SessGA ℓ) α),
      IsQueryBoundP (simSess X) (fun q => q.isRight = true) 0 →
      eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) X Y → stageOneAsProbComp X = stageOneAsProbComp Y) ∧
    (∀ {α : Type} (Z : OracleComp (unifSpec + SessGA ℓ) α),
      IsQueryBoundP (simSess Z) (fun q => q.isRight = true) 0 →
      ∀ a ∈ support (stageOneAsProbComp Z), a ∈ support (simSess Z)) := by
  let dropSess : QueryImpl (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) ProbComp
    | .inl u => liftM (OracleSpec.query (spec := unifSpec) u)
    | .inr sq => pure ⟨sessNoneDflt ℓ sq, sessNoneDflt_honest ℓ sq⟩
  have hDrop : ∀ {α : Type} (Z : OracleComp (unifSpec + SessGA ℓ) α),
      IsQueryBoundP (simSess Z) (fun q => q.isRight = true) 0 →
      stageOneAsProbComp Z = simulateQ dropSess (simSess Z) ∧
      ∀ a ∈ support (stageOneAsProbComp Z), a ∈ support (simSess Z) := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure _ => intro _; exact ⟨by simp [stageOneAsProbComp], fun _ ha => by simpa [stageOneAsProbComp] using ha⟩
    | query_bind q _ ih =>
        intro hZ; rcases q with u | sq
        · rw [resPred_inl_bind, isQueryBoundP_query_bind_iff] at hZ
          refine ⟨by simp only [stageOneAsProbComp, simulateQ_bind, simulateQ_spec_query,
              QueryImpl.add_apply, QueryImpl.ofLift_apply, restrictAnsPred, dropSess]
                     exact bind_congr fun r => (ih r (by simpa using hZ.2 r)).1,
            fun a ha => by
              simp only [stageOneAsProbComp, simulateQ_bind, simulateQ_spec_query,
                QueryImpl.add_apply, QueryImpl.ofLift_apply, mem_support_bind_iff] at ha
              obtain ⟨r, _, hr⟩ := ha; rw [resPred_inl_bind, mem_support_bind_iff]
              exact ⟨r, by simp, (ih r (by simpa using hZ.2 r)).2 a hr⟩⟩
        · rw [resPred_inr_bind, isQueryBoundP_query_bind_iff] at hZ; have := hZ.1; simp at this
  exact ⟨fun X Y hZX hEq => by
    rw [(hDrop X hZX).1, (hDrop Y (by rwa [← hEq])).1, hEq], fun Z hZ => (hDrop Z hZ).2⟩

section WithMP

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
variable (MP : ModelPrimBundle ℓ Pt)

local notation "simMP" => simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))

omit [BitCodec Pt] [Inhabited Pt] in
private theorem mpArgs_sim_eq_simMPrimAdv {ιW : Type} (W : OracleSpec ιW) :
    (ModelPrimArgs.mk MP.P ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT,
      MP.sP.lam⟩).sim W = simMPrimAdv ℓ Pt MP W := by
  funext q; rcases q with _ | ((_ | _) | _) <;> rfl

variable (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
variable (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)

include hPtLe hP hSpqr

private theorem flatPrefixWrap_noAbortPred (T_split : ℕ) (flip : Bool)
    (hLawPt : LawfulBitCodec Pt) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hSR_bank : S_R ≤ bankSz w) (hKB : RAMKindBudget2 R w (sessionIOBound ℓ qep n) 2 counts T_split)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) qTot S_R Q_R W_R counts R)
    (hHonest : RAMStage1ChainHonestRespPred wsP R w RAMMacros.none 2 qTot qTot counts (sessionIOBound ℓ qep n)
      (Pbh w S ℓ) (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True))
    (hPauseOK : PrefixChainHonestPauseOK (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n) qTot R) :
    FlatWrapNoAbortPred S ℓ qep w n qTot S_R Q_R W_R counts MP R flip pack := by
  have hLawM := lawful_mPrimG_domain ℓ Pt hLawPt; have hLawS := lawful_sessG_domain ℓ
  have hParts := flatPrefixWrap_spec_parts S ℓ w (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
    qTot S_R Q_R W_R T_split counts R flip hWin hℓ hSR_bank hKB pack
  have hR2Head : ∀ rl bs, flatR2QBufOK Pt ℓ (sessionIOBound ℓ qep n) (fun _ => True) false rl bs → bs.head? = some false := by
    rintro _ _ (⟨_, rfl⟩ | ⟨hF, _⟩); rfl; cases hF
  have hToR : ∀ {X : OracleComp (unifSpec + WS) (List Bool × RAMSnapshot (R.r + 4))}
      {Y : OracleComp (unifSpec + WS) (List Bool × RAMSnapshot R.r)} {p},
      simBoth (Prod.map id proj4 <$> X) = simBoth Y →
      p ∈ support (simBoth X) → (p.1, proj4 p.2) ∈ support (simHon Y) :=
    fun hEq hp => support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _
      (by rw [← hEq, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hEv := evalRAMPhase_liftRegs4 (spec := WS) w R.tInit R.initP (RAMSnapshot.empty (R.r + 4)) []
    rw [proj4_empty] at hEv
    have hpR := hToR (congrArg simBoth hEv) (evalRAMPhase_noInr_support_subset_honest MP hPtLe hP hSpqr
      hR2Head hParts.1.1 hParts.1.2 hLawM hLawS p hp)
    exact ⟨hHonest () trivial _ hpR, hPauseOK _ hpR⟩
  · intro fuel rem tRem qPRem wPRem snap gq hInv hHPre hRemPos hLen p hp
    have hPP := hParts.2.1 fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen
    have hpR := hToR (wrapPre_honestEq (qep := qep) (n := n) hWin hℓ rfl pack hInv.1 hHPre.1 hHPre.2 hRemPos hLen)
      (evalRAMPhase_noInr_support_subset_honest MP hPtLe hP hSpqr hR2Head hPP.1 hPP.2 hLawM hLawS p hp)
    have hH1 := hHPre.1.2 gq (bhQueryKind gq) rfl hRemPos hLen _ hpR
    have hP1 := hHPre.2 gq hLen _ hpR
    rcases hp1 : p.1 with _ | ⟨_ | _, _⟩
    · rw [hp1] at hH1; exact hH1
    · rw [hp1] at hH1 hP1; exact ⟨hH1.2.2, hP1⟩
    · rw [hp1] at hH1 hP1; exact ⟨hP1.1, fun x₂ _ p₁ hp₁ => hH1.2 x₂ trivial p₁ hp₁⟩
  · intro gq rem tRem qPRem wPRem snap hInv hHPau p hp
    have hH1 := hHPau.2 flip trivial _ (hToR (wrapRes_honestEq (qep := qep) (n := n) hWin rfl pack hInv.1 hHPau.1 hHPau.2)
      (support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP hPtLe hP hSpqr _ p hp))
    exact ⟨bh_resp_nonNil hH1.1, hH1.2.2⟩
  · intro fuel rem tRem qPRem wPRem snap gq hInv hHPost hRemPos hLen p hp
    have hH1 := hHPost gq (bhQueryKind gq) rfl hRemPos hLen _
      (hToR (wrapPost_honestEq (qep := qep) (n := n) hWin hℓ rfl pack hInv.1 hHPost hRemPos hLen)
        (support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP hPtLe hP hSpqr _ p hp))
    exact ⟨bh_resp_nonNil hH1.1, hH1.2.2⟩

private theorem capQ_modelCls_eq_of_isQueryBoundP {α : Type} (X : OracleComp (unifSpec + WS) α)
    (qS c : ℕ) (hQB0 : ∀ j : Fin 2, IsQueryBoundP (simHon X)
      (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
      (![qS, c] j)) :
    eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
      (simMP (capQ (modelCls ℓ Pt (SessGA ℓ).Domain) ![qS, c]
        (modelDflt ℓ Pt (SessGA ℓ) bhModelSmDefault) X))
      (simMP X) := by
  let cls := modelCls ℓ Pt (SessGA ℓ).Domain; let dflt := modelDflt ℓ Pt (SessGA ℓ) bhModelSmDefault
  have hUnfStep : ∀ q (mx : _ → OracleComp (unifSpec + WS) α) (b : Fin 2 → ℕ),
      (¬ ∃ j : Fin 2, cls j q = true ∧ b j = 0) →
      (simulateQ (capImpl cls dflt) (liftM (OracleSpec.query (spec := unifSpec + WS) q) >>= mx)).run' b =
        (liftM (OracleSpec.query (spec := unifSpec + WS) q) >>=
          fun r => (simulateQ (capImpl cls dflt) (mx r)).run' (capDec cls q b)) := fun q mx b hNo => by
    unfold StateT.run'; rw [simulateQ_bind, simulateQ_spec_query]
    change Prod.fst <$> (capImpl cls dflt q b >>= fun x =>
      (simulateQ (capImpl cls dflt) (mx x.1)).run x.2) = _
    simp only [capImpl, hNo, ↓reduceIte, bind_map_left, map_bind]; rfl
  have hCapRun : ∀ (Z : OracleComp (unifSpec + WS) α) (b : Fin 2 → ℕ),
      (∀ j : Fin 2, IsQueryBoundP (simHon Z)
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true) (b j)) →
      simSess (simMP ((simulateQ (capImpl cls dflt) Z).run' b)) = simSess (simMP Z) := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure a => intro b _; change simSess (simMP (Prod.fst <$> pure (a, b))) = _; simp
    | query_bind q mx ih =>
        intro b hQB; let b' := capDec cls q b
        rcases q with u | x
        · have hDecEq : b' = b := by funext j; fin_cases j <;> simp [b', capDec, cls, modelCls]
          rw [hUnfStep (.inl u) mx b (by rintro ⟨j, hj, _⟩; fin_cases j <;> simp [cls, modelCls] at hj),
            show capDec cls (.inl u) b = b from hDecEq]
          simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv]
          exact bind_congr fun r => ih r b fun j => by
            have hj := hQB j; rw [resPred_inl_bind, isQueryBoundP_query_bind_iff] at hj; simpa using hj.2 r
        · have hSt : ∀ j, (¬ (modelSessChalPreds ℓ Pt j x = true) ∨ 0 < b j) ∧
              ∀ a : { y // MPrimSessHonest ℓ x y }, IsQueryBoundP (simHon (mx a.1))
                (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
                (if modelSessChalPreds ℓ Pt j x = true then b j - 1 else b j) := fun j => by
            have hj := hQB j; rw [resPred_inr_bind, isQueryBoundP_query_bind_iff] at hj; exact hj
          rcases x with pq | sq
          · have hPos : 0 < b 1 := (hSt 1).1.resolve_left (by simp [modelSessChalPreds])
            rw [hUnfStep (.inr (.inl pq)) mx b (by
              rintro ⟨j, hj, hb0⟩; fin_cases j; simp [cls, modelCls] at hj; exact Nat.ne_of_gt hPos hb0)]
            simp only [simulateQ_bind, simulateQ_spec_query]
            refine oracleComp_bind_congr_support _ _ _ fun y hy => ih y b' fun j => ?_
            have hHy := (mprim_honestBoth_of_sim MP hPtLe hP hSpqr
              (restrictAnsPred (SessHonestAns ℓ)) (fun _ => rfl) pq y hy).1
            rw [show b' j = if modelSessChalPreds ℓ Pt j (.inl pq) = true then b j - 1 else b j by
              fin_cases j <;> simp [b', capDec, cls, modelCls, modelSessChalPreds]]
            exact (hSt j).2 ⟨y, hHy⟩
          · have hPos : 0 < b 0 := (hSt 0).1.resolve_left (by simp [modelSessChalPreds])
            rw [hUnfStep (.inr (.inr sq)) mx b (by
              rintro ⟨j, hj, hb0⟩; fin_cases j; exact Nat.ne_of_gt hPos hb0; simp [cls, modelCls] at hj)]
            simp only [simulateQ_bind, simulateQ_spec_query]
            change (simSess (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq))) >>= _) =
              (simSess (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq))) >>= _)
            simp only [simulateQ_spec_query, restrictAnsPred, map_eq_bind_pure_comp, bind_assoc,
              Function.comp, pure_bind]
            exact bind_congr fun a => ih a.1 b' fun j => by
              rw [show b' j = if modelSessChalPreds ℓ Pt j (.inr sq) = true then b j - 1 else b j by
                fin_cases j <;> simp [b', capDec, cls, modelCls, modelSessChalPreds]]
              exact (hSt j).2 a
  exact hCapRun X ![qS, c] hQB0

omit [Inhabited Pt] in
private theorem isQueryBoundP_simMPrimAdv_restrictAnsPred {α : Type}
    (X : OracleComp (unifSpec + WS) α) :
    ∀ {qMax : ℕ},
      IsQueryBoundP (simBoth X)
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 0 t) = true) qMax →
      IsQueryBoundP (simSess (simMP X)) (fun q => q.isRight = true) qMax := by
  have hLiftZero : ∀ {β : Type} (c0 : ProbComp β),
      IsQueryBoundP (liftM c0 : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) β)
        (fun q => q.isRight = true) 0 := fun c0 => by
    induction c0 using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u' my ihy =>
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ))
          (.inl u')) >>= fun r => (liftM (my r) : OracleComp _ _)) _ 0
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), ihy⟩
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind q _ ih =>
      intro qMax hX; rcases q with u | (pq | sq)
      · rw [resPred_inl_bind, isQueryBoundP_query_bind_iff] at hX
        rw [simulateQ_bind, simulateQ_spec_query]
        change IsQueryBoundP (simSess (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)) >>= _)) _ _
        rw [resPred_inl_bind, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r (by simpa using hX.2 r)⟩
      · rw [resPred_inr_bind, isQueryBoundP_query_bind_iff] at hX; simp only [simulateQ_bind, simulateQ_spec_query]
        refine isQueryBoundP_bind_zero_left_flat
          (by cases pq <;> (dsimp [simMPrimAdv]; rw [simulateQ_liftM_unif _ (fun _ => rfl)]; exact hLiftZero _))
          fun y hy => ih y (by
            have h2 := hX.2 ⟨y, mprim_honestBoth_of_sim MP hPtLe hP hSpqr
              (restrictAnsPred (SessHonestAns ℓ)) (fun _ => rfl) pq y hy⟩
            simpa [show modelSessChalPreds ℓ Pt 0 (.inl pq) = false from rfl] using h2)
      · rw [resPred_inr_bind, isQueryBoundP_query_bind_iff] at hX
        rw [simulateQ_bind, simulateQ_spec_query]
        change IsQueryBoundP (simSess (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>= _)) _ _
        rw [resPred_inr_bind, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (hX.1.resolve_left (by simp [modelSessChalPreds])),
          fun a => by simpa [modelSessChalPreds] using ih a.1 (hX.2 a)⟩

private theorem flatPrefixWrap_kernel_coupling (qMax c : ℕ) (flip : Bool)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (qMax + 1) + 25002 < 2 ^ 32) (hqMax_le : qMax ≤ qTot)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n) (pack : PackT)
    (hHonest : RAMStage1ChainHonestRespPred wsP R w RAMMacros.none 2 qTot qTot counts nIO
      (Pbh w S ℓ) (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True))
    (hPauseOK : PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R)
    {B_cap B_raw : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hAdvCap : AdvGameBounded (wsP).game qTot counts nIO B_cap)
    (hEqCapRaw : eqOnAnsPred (spec := BhG S ℓ) (Pbh w S ℓ) B_cap B_raw)
    (hCapsCap :
      (∀ j : Fin 2, IsQueryBoundP (simHon (R.eval1Kernel w RAMMacros.none wsP (fun _ => B_cap) () qTot))
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true) (![0, c] j)) ∧
      (∀ p ∈ support (simHon (R.eval1Kernel w RAMMacros.none wsP (fun _ => B_cap) () qTot)),
        ∀ j : Fin 2, IsQueryBoundP (simHon (R.eval2Kernel w RAMMacros.none wsP p.2 flip qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true) (![qMax, c] j))) :
    let Rw := wrapHaltCap2 ℓ R
    let MP_args : ModelPrimArgs ℓ Pt :=
      ⟨MP.P, ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩⟩
    let oa_k := stageOneAsProbComp (simMP (Rw.eval1Kernel w RAMMacros.none wsP (fun _ => B_raw) () qTot))
    let oa_cap := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_cap)
    let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf MP.sP.C.F MP.sP.K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr MP.sP.C (spqrV1SessionUniformCoins MP.sP.C.F MP.sP.K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr MP.sP.decT MP.sP.encT) X
    (∀ y ∈ support oa_k,
      IsQueryBoundP (simSess (simMP (Rw.eval2Kernel w RAMMacros.none wsP y.2 flip qTot)))
        (fun q' => q'.isRight = true) qMax) ∧
    (oa_cap >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) =ᵈ
    (oa_k >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2
      (simMP (Rw.eval2Kernel w RAMMacros.none wsP o.2 flip qTot))) := by
  intro Rw MP_args oa_k oa_cap runTrack
  let mHon := fun {α : Type} (c0 : OracleComp (unifSpec + WS) α) =>
    support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest c0
  have hHonSub : ∀ q a, MPrimSessHonestBoth ℓ q a →
      ShortAnsAt WS (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) q a :=
    hAnsEq ▸ mprimSessHonestBoth_imp_short S
  have hAdvResCap := advRes_of_advGameBounded (w := w) B_cap hAdvCap
  have hAdvResRaw : AdvRes (resBh B_raw) qTot counts := hEqCapRaw ▸ hAdvResCap
  have hSupAt := fun {α : Type} (c0 : OracleComp (unifSpec + WS) α) =>
    support_restrictAnsPred_subset_supportAnsAt hHonSub c0
  have hPostFactor : ∀ {r' : ℕ} (proj : RAMSnapshot r' → RAMSnapshot R.r) (postP : RAMProgram r')
      (tPost : ℕ) (tPostK : List ℕ)
      (hEq : ∀ f rem snap gq, pack.Inv2 (f + 1) (proj snap) → PostHon2 (f + 1) rem (proj snap) →
        0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ nIO →
        simBoth (Prod.map id proj <$> evMS postP (stepFuel w tPost tPostK (wsP).game gq) snap (BitCodec.encode gq)) =
        simBoth (evMS R.handlePostP (stepFuel w R.tPost R.tPostK (wsP).game gq) (proj snap) (BitCodec.encode gq)))
      (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r'),
      AdvRes (resBh oa) fuel rem → pack.Inv2 fuel (proj snap) → PostHon2 fuel rem (proj snap) →
      simBoth (Prod.map id proj <$> runRAMHandleLoop (W_chal := WS) w RAMMacros.none postP
        (stepFuel w tPost tPostK (wsP).game) (wsP).game (wsP).cAOut oa fuel snap) =
      runHR (resBh oa) fuel (proj snap) := fun proj postP tPost tPostK hEq oa fuel rem snap hAdv hI hH =>
    runRAMHandleLoop_factor_res (sim := fun c => simBoth c) (fun _ => by simp) (fun _ _ => by rw [simulateQ_bind])
      (fun _ _ => by rw [simulateQ_map]) (fun _ => by simp [restrictAnsPred]) proj postP _ (wsP).game
      (fun _ => rfl) (wsP).cAOut _ (fun f rm sn => pack.Inv2 f sn ∧ PostHon2 f rm sn)
      (fun f rm sn gq hIH => hEq f rm sn gq hIH.1 hIH.2)
      (fun f rm sn gq hIH hPos hLen pr hpr => by
        obtain ⟨⟨_, _, hHP⟩, _, _, _⟩ := pack.hPost f (proj sn) gq hIH.1 hLen
        have hH1 := hIH.2 gq (bhQueryKind gq) rfl hPos hLen pr (mHon _ _ hpr)
        exact ⟨hH1.2.1, ((post_of_stepAt_evalRAMPhase hHP (hSupAt _ _ hpr)).2.resolve_left
          (bh_resp_nonNil hH1.1)).2.1, hH1.2.2⟩)
      oa fuel rem snap ⟨hI, hH⟩ hAdv
  let eval1Res := simBoth (evMS R.initP R.tInit (RAMSnapshot.empty R.r) []) >>=
    fun pr => runS1R (resBh B_cap) qTot pr.2
  have hEv1Factor : ∀ {r' : ℕ} (proj : RAMSnapshot r' → RAMSnapshot R.r) (R' : TwoStageRAMTransducer)
      (hRr : R'.r = r') (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (hAdv : AdvRes (resBh oa) qTot counts)
      (hEqOa : resBh oa = resBh B_cap)
      (hInitEq : simBoth (Prod.map id proj <$> evMS (hRr ▸ R'.initP) R'.tInit (RAMSnapshot.empty r') []) =
        simBoth (evMS R.initP R.tInit (RAMSnapshot.empty R.r) []))
      (hPreEq : ∀ f rem sn gq, pack.Inv1 (f + 1) (proj sn) → LoopHon1 (f + 1) rem (proj sn) →
        PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R (f + 1) (proj sn) →
        0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ nIO →
        simBoth (Prod.map id proj <$> evMS (hRr ▸ R'.handlePreP) (stepFuel w R'.tPre R'.tPreK (wsP).game gq) sn (BitCodec.encode gq)) =
        simBoth (evMS R.handlePreP (stepFuel w R.tPre R.tPreK (wsP).game gq) (proj sn) (BitCodec.encode gq)))
      (hCDEq : ∀ sn b, simBoth (Prod.map id proj <$> evMS (hRr ▸ R'.chDoneP) R'.tCD sn [b]) =
        simBoth (evMS R.chDoneP R.tCD (proj sn) [b])),
      simBoth (Prod.map id (midToRes (Pbh w S ℓ) proj) <$>
        (hRr ▸ R'.eval1Kernel w RAMMacros.none wsP (fun _ => oa) () qTot)) = eval1Res := by
    rintro _ proj R' rfl oa hAdv hEqOa hInitEq hPreEq hCDEq
    unfold TwoStageRAMTransducer.eval1Kernel; dsimp only [eval1Res]
    rw [simulateQ_map] at hInitEq
    rw [map_bind, simulateQ_bind, ← hInitEq, bind_map_left]
    refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
    have hpr' : (pr.1, proj pr.2) ∈ support (simBoth (evMS R.initP R.tInit (RAMSnapshot.empty R.r) [])) := by
      rw [← hInitEq, support_map]; exact Set.mem_image_of_mem _ hpr
    have hprH := mHon _ _ hpr'
    rw [runRAMStage1Loop_factor_res_gen proj R'.handlePreP R'.chDoneP R'.tPre R'.tPreK R'.tCD hAnsEq pack
      hPreEq hCDEq oa qTot counts pr.2 hAdv
      (post_of_stepAt_evalRAMPhase pack.hInit.1.choose_spec.2 (hSupAt _ _ hpr')).2
      (hHonest () trivial _ hprH) (hPauseOK _ hprH), hEqOa]; rfl
  have hEv1Rw : simBoth (Prod.map id (midToRes (Pbh w S ℓ) proj4) <$>
      Rw.eval1Kernel w RAMMacros.none wsP (fun _ => B_raw) () qTot) = eval1Res :=
    hEv1Factor proj4 Rw rfl B_raw hAdvResRaw hEqCapRaw.symm
      (by have hI := evalRAMPhase_liftRegs4 (spec := WS) w R.tInit R.initP (RAMSnapshot.empty (R.r + 4)) []
          rw [proj4_empty] at hI; exact congrArg simBoth hI)
      (fun _ _ _ _ hI hH hP hR hL => wrapPre_honestEq hWin hℓ hAnsEq pack hI hH hP hR hL)
      (fun s b => congrArg simBoth (evalRAMPhase_liftRegs4 (spec := WS) w R.tCD R.chDoneP s [b]))
  have hEv1R : simBoth (Prod.map id (midToRes (Pbh w S ℓ) id) <$>
      R.eval1Kernel w RAMMacros.none wsP (fun _ => B_cap) () qTot) = eval1Res :=
    hEv1Factor id R rfl B_cap hAdvResCap rfl (by simp) (fun _ _ _ _ _ _ _ _ _ => by simp) (fun _ _ => by simp)
  have hMidInvLoop : ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r), fuel ≤ qTot → AdvRes (resBh oa) fuel rem →
      pack.Inv1 fuel snap → LoopHon1 fuel rem snap →
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel snap →
      ∀ p ∈ support (runS1R (resBh oa) fuel snap),
        match p.2 with
        | .done _ sn => pack.Inv2 qTot sn
        | .paused gq sn cont => pack.InvPau gq sn ∧ bhAnsBudgetTight S ℓ gq = 2 ^ 17 ∧
            (∃ rem', PauHon2 rem' gq sn ∧ ∀ a, AdvRes (cont a) qTot rem') := fun oa => by
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro fuel _ snap _ _ hInv1 _ _ p hp
        simp only [simulateQ_pure, runStage1Res, OracleComp.construct_pure, mem_support_bind_iff,
          support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨pr, hpr, rfl⟩ := hp
        exact (post_of_stepAt_evalRAMPhase (pack.hCD fuel snap b hInv1).1.choose_spec.2 (hSupAt _ _ hpr)).2.2
    | query_bind q mx ih =>
        intro fuel rem snap hFuelLe hAdv hInv1 hHon hPau p hp; rcases q with u | gq
        · rw [resPred_inl_bind] at hAdv hp
          change p ∈ support (liftM (OracleSpec.query (spec := unifSpec + specAnsPred WS (MPrimSessHonestBoth ℓ)) (.inl u)) >>=
            fun v => runS1R (resBh (mx v)) fuel snap) at hp
          rw [mem_support_bind_iff] at hp; obtain ⟨v, _, hv⟩ := hp
          exact ih v fuel rem snap hFuelLe (hAdv v) hInv1 hHon hPau p hv
        · rw [resPred_inr_bind] at hAdv hp; obtain ⟨_, hLen, hRemPos, hAdvNext⟩ := hAdv
          cases fuel with
          | zero => omega
          | succ f' =>
              change p ∈ support (simBoth (evMS R.handlePreP (stepFuel w R.tPre R.tPreK (wsP).game gq)
                snap (BitCodec.encode gq)) >>= _) at hp
              rw [mem_support_bind_iff] at hp; obtain ⟨pr, hpr, hCont⟩ := hp
              have hprH := mHon _ _ hpr
              have hH1 := hHon.2 gq (bhQueryKind gq) rfl hRemPos hLen pr hprH
              have hP1 := hPau gq hLen pr hprH
              have hPost := (post_of_stepAt_evalRAMPhase
                (pack.hPre f' snap gq hInv1 hLen).1.choose_spec.2 (hSupAt _ _ hpr)).2
              rcases hp1 : pr.1 with _ | ⟨_ | _, tlOut⟩
              · rw [hp1] at hH1; exact False.elim hH1
              · rw [hp1] at hH1 hP1 hPost hCont; simp only [hH1.2.1, ↓reduceDIte] at hCont
                exact ih ((wsP).game.decR gq tlOut) f' _ pr.2 (by omega) (hAdvNext ⟨_, hH1.2.1⟩)
                  hPost.2.1 hH1.2.2 hP1 p hCont
              · rw [hp1] at hH1 hP1 hPost hCont
                simp only [support_pure, Set.mem_singleton_iff] at hCont; subst hCont
                exact ⟨hPost.2, hP1.1, _, fun x₂ _ p₁ hp₁ => hH1.2 x₂ trivial p₁ hp₁,
                  fun a => advRes_mono_fuel _ (by omega) (hAdvNext a)⟩
  have hEval1ResInv : ∀ p ∈ support eval1Res,
      match p.2 with
      | .done _ sn => pack.Inv2 qTot sn
      | .paused gq sn cont => pack.InvPau gq sn ∧ bhAnsBudgetTight S ℓ gq = 2 ^ 17 ∧
          (∃ rem', PauHon2 rem' gq sn ∧ ∀ a, AdvRes (cont a) qTot rem') := by
    intro p hp; dsimp [eval1Res] at hp; rw [mem_support_bind_iff] at hp; obtain ⟨pr, hpr, hp'⟩ := hp
    exact hMidInvLoop B_cap qTot counts pr.2 le_rfl hAdvResCap
      (post_of_stepAt_evalRAMPhase pack.hInit.1.choose_spec.2 (hSupAt _ _ hpr)).2
      (hHonest () trivial _ (mHon _ _ hpr)) (hPauseOK _ (mHon _ _ hpr)) p hp'
  have hFinLift : ∀ (sn₁ : RAMSnapshot Rw.r) (sn₂ : RAMSnapshot R.r) (b : Bool), proj4 sn₁ = sn₂ →
      simBoth (evMS (liftRegs4 R.finishP) R.tFin sn₁ [b, flip] >>= fun p => pure ((wsP).cOut.decodeOut p.1)) =
      simBoth (evMS R.finishP R.tFin sn₂ [b, flip] >>= fun p => pure ((wsP).cOut.decodeOut p.1)) := by
    intro sn₁ sn₂ b hEq; rw [simulateQ_bind, simulateQ_bind]
    have hF := congrArg simBoth (hEq ▸ evalRAMPhase_liftRegs4 (spec := WS) w R.tFin R.finishP sn₁ [b, flip])
    rw [simulateQ_map] at hF; rw [← hF, bind_map_left]; rfl
  have hEv2Eq : ∀ (ctx : PrefixCtx) (m₁ : RAMTransducerMid (BhG S ℓ) Bool Rw.r)
      (m₂ : RAMTransducerMid (BhG S ℓ) Bool R.r),
      midToRes (Pbh w S ℓ) proj4 m₁ = midToRes (Pbh w S ℓ) id m₂ →
      (ctx, midToRes (Pbh w S ℓ) id m₂) ∈ support eval1Res →
      simBoth (Rw.eval2Kernel w RAMMacros.none wsP m₁ flip qTot) =
      simBoth (R.eval2Kernel w RAMMacros.none wsP m₂ flip qTot) := by
    intro ctx m₁ m₂ hMEq hMem
    have hInv := hEval1ResInv (ctx, midToRes (Pbh w S ℓ) id m₂) hMem
    cases m₁ with
    | done b₁ sn₁ =>
        cases m₂ with
        | paused _ _ _ => simp [midToRes] at hMEq
        | done b₂ sn₂ =>
            simp only [midToRes, id_eq, RAMTransducerMid.done.injEq] at hMEq; rcases hMEq with ⟨rfl, hSnEq⟩
            exact hFinLift sn₁ sn₂ b₁ hSnEq
    | paused gq₁ sn₁ cont₁ =>
        cases m₂ with
        | done _ _ => simp [midToRes] at hMEq
        | paused gq₂ sn₂ cont₂ =>
            simp only [midToRes, id_eq, RAMTransducerMid.paused.injEq] at hMEq
            rcases hMEq with ⟨rfl, hSnEq, hContEq⟩
            have hContFun : ∀ a : { x : (BhG S ℓ).Range gq₁ // Pbh w S ℓ gq₁ x },
                resBh (cont₁ a.1) = resBh (cont₂ a.1) := fun a => congrFun (eq_of_heq hContEq) a
            dsimp only [midToRes, id_eq] at hInv
            obtain ⟨hInvPau, hTight217, rem', hPauHon, hAdvCont⟩ := hInv
            obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hRes gq₁ sn₂ flip hInvPau
            have hResEq := wrapRes_honestEq hWin hAnsEq pack (snap := sn₁) (flip := flip)
              (hSnEq.symm ▸ hInvPau) hTight217 (hSnEq.symm ▸ hPauHon); rw [hSnEq] at hResEq
            unfold TwoStageRAMTransducer.eval2Kernel
            change simBoth (evMS Rw.resumeP Rw.tRes sn₁ [flip] >>= _) =
              simBoth (evMS R.resumeP R.tRes sn₂ [flip] >>= _)
            rw [simulateQ_bind, simulateQ_bind, ← hResEq, simulateQ_map, bind_map_left]
            refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
            have hpr' : (pr.1, proj4 pr.2) ∈ support (simBoth (evMS R.resumeP R.tRes sn₂ [flip])) := by
              rw [← hResEq, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpr
            have hH1 := hPauHon flip trivial _ (mHon _ _ hpr')
            have hInv2 : pack.Inv2 qTot (proj4 pr.2) :=
              ((post_of_stepAt_evalRAMPhase hH (hSupAt _ _ hpr')).2.resolve_left (bh_resp_nonNil hH1.1)).2.1
            have hAdv2 := hAdvCont ⟨(wsP).game.decR gq₁ pr.1, hH1.2.1⟩
            have hLoop1 := hPostFactor proj4 Rw.handlePostP Rw.tPost Rw.tPostK
              (fun _ _ _ _ hI hH hR hL => wrapPost_honestEq hWin hℓ hAnsEq pack hI hH hR hL)
              (cont₁ ((wsP).game.decR gq₁ pr.1)) qTot rem' pr.2
              ((hContFun ⟨_, hH1.2.1⟩).symm ▸ hAdv2) hInv2 hH1.2.2
            have hLoop2 := hPostFactor id R.handlePostP R.tPost R.tPostK (fun _ _ _ _ _ _ _ _ => by simp)
              (cont₂ ((wsP).game.decR gq₁ pr.1)) qTot rem' (proj4 pr.2) hAdv2 hInv2 hH1.2.2
            simp only [Prod.map_id, id_map] at hLoop2
            have hLoopEq : simBoth (Prod.map id proj4 <$> runRAMHandleLoop (W_chal := WS) w RAMMacros.none
                  Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK (wsP).game) (wsP).game (wsP).cAOut
                  (cont₁ ((wsP).game.decR gq₁ pr.1)) qTot pr.2) =
                simBoth (runRAMHandleLoop (W_chal := WS) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (wsP).game) (wsP).game (wsP).cAOut
                  (cont₂ ((wsP).game.decR gq₁ pr.1)) qTot (proj4 pr.2)) := by
              rw [hLoop1, hLoop2, hContFun ⟨_, hH1.2.1⟩]; rfl
            dsimp only [Prod.map, id]
            rw [simulateQ_bind, simulateQ_bind, ← hLoopEq, simulateQ_map, bind_map_left]
            exact bind_congr fun p2 => hFinLift p2.2 (proj4 p2.2) p2.1 rfl
  let p4 : RAMSnapshot Rw.r → RAMSnapshot R.r := proj4
  let mP4 := Prod.map (id : PrefixCtx → PrefixCtx) (midToRes (Pbh w S ℓ) p4)
  let mId := Prod.map (id : PrefixCtx → PrefixCtx) (midToRes (Pbh w S ℓ) (id : RAMSnapshot R.r → RAMSnapshot R.r))
  have hCapsCapBoth1 := isQueryBoundP_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ (hCapsCap.1 0)
  have hZeroR := isQueryBoundP_simMPrimAdv_restrictAnsPred MP hPtLe hP hSpqr _ hCapsCapBoth1
  have hZeroRw : IsQueryBoundP (simBoth (Rw.eval1Kernel w RAMMacros.none wsP (fun _ => B_raw) () qTot))
      (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 0 t) = true) 0 := by
    have h1 := (isQueryBoundP_map_iff _ mId _).2 hCapsCapBoth1
    rw [← simulateQ_map, hEv1R, ← hEv1Rw] at h1
    change IsQueryBoundP (simBoth (mP4 <$> _)) _ 0 at h1
    rw [simulateQ_map] at h1; exact (isQueryBoundP_map_iff _ mP4 _).1 h1
  have hZeroRwS := isQueryBoundP_simMPrimAdv_restrictAnsPred MP hPtLe hP hSpqr _ hZeroRw
  obtain ⟨hStage1Zero, hStage1Supp⟩ := stageOne_zero_eq_and_supp (ℓ := ℓ)
  have hCapEq : ∀ {α : Type} (Z : OracleComp (unifSpec + WS) α) (qS : ℕ),
      (∀ j : Fin 2, IsQueryBoundP (simHon Z)
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
        (![qS, c] j)) →
      eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
        (simulateQ (ModelPrimArgs.sim MP_args (SessGA ℓ))
          (capQ (modelCls ℓ Pt (SessGA ℓ).Domain) ![qS, c]
            (modelDflt ℓ Pt (SessGA ℓ) bhModelSmDefault)
            (simulateQ (unifBridge (MPrimG ℓ Pt + SessG ℓ)).toQueryImpl Z)))
        (simMP Z) := fun Z qS hQB => by
    rw [simulateQ_unifBridge_loc, mpArgs_sim_eq_simMPrimAdv MP (SessGA ℓ)]
    exact capQ_modelCls_eq_of_isQueryBoundP MP hPtLe hP hSpqr Z qS c hQB
  have hOaCapEq : oa_cap =
      stageOneAsProbComp (simMP (R.eval1Kernel w RAMMacros.none wsP (fun _ => B_cap) () qTot)) :=
    (hStage1Zero _ _ hZeroR (hCapEq _ 0 hCapsCap.1).symm).symm
  have hPushEq : mP4 <$> oa_k = mId <$> oa_cap := by
    rw [hOaCapEq]; dsimp [oa_k]
    have hS1Map : ∀ {α β : Type} (f : α → β) (Z : OracleComp (unifSpec + SessGA ℓ) α),
        f <$> stageOneAsProbComp Z = stageOneAsProbComp (f <$> Z) := fun _ _ => by
      unfold stageOneAsProbComp; rw [simulateQ_map]
    rw [hS1Map, hS1Map]
    refine hStage1Zero _ _ (by rw [simulateQ_map]; exact (isQueryBoundP_map_iff _ _ _).2 hZeroRwS) ?_
    rw [← simulateQ_map, ← simulateQ_map]
    exact simulateQ_simMPrimAdv_eq_of_restrictAnsPred_eq MP hPtLe hP hSpqr _ _ (hEv1Rw.trans hEv1R.symm)
  have hZLift : ∀ z ∈ support oa_cap,
      z ∈ support (simBoth (R.eval1Kernel w RAMMacros.none wsP (fun _ => B_cap) () qTot)) ∧
      mId z ∈ support eval1Res := by
    intro z hzCap; rw [hOaCapEq] at hzCap
    have hzB := support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP hPtLe hP hSpqr _ z
      (hStage1Supp _ hZeroR z hzCap)
    exact ⟨hzB, by rw [← hEv1R, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hzB⟩
  refine ⟨fun y hy => ?_, deq_bind_of_pushEq oa_cap oa_k mId mP4 hPushEq.symm
    (fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip))
    (fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (simMP (Rw.eval2Kernel w RAMMacros.none wsP o.2 flip qTot)))
    fun z y hzCap hEqMap => ?_⟩
  · have hM : mP4 y ∈ support (mId <$> oa_cap) := by
      rw [← hPushEq, support_map]; exact Set.mem_image_of_mem _ hy
    rw [support_map, Set.mem_image] at hM; obtain ⟨z, hzCap, hZMap⟩ := hM
    obtain ⟨hzB, hMemRes⟩ := hZLift z hzCap
    refine isQueryBoundP_simMPrimAdv_restrictAnsPred MP hPtLe hP hSpqr _ ?_
    rw [hEv2Eq z.1 y.2 z.2 (congrArg Prod.snd hZMap).symm hMemRes]
    exact isQueryBoundP_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _
      (hCapsCap.2 z (mHon _ _ hzB) 0)
  · obtain ⟨hzB, hMemRes⟩ := hZLift z hzCap; have hzHon := mHon _ _ hzB
    have hP2 : eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
        (prefixStage2 (S := S) MP_args w qTot c R z.2 flip)
        (simMP (R.eval2Kernel w RAMMacros.none wsP z.2 flip qTot)) :=
      hCapEq _ qTot fun j => by
        fin_cases j
        · exact isQueryBoundP_mono_pred (hCapsCap.2 z hzHon 0) (fun _ h => h) hqMax_le
        · exact hCapsCap.2 z hzHon 1
    have hEq2 := hP2.trans (simulateQ_simMPrimAdv_eq_of_restrictAnsPred_eq MP hPtLe hP hSpqr _ _
      (hEv2Eq z.1 y.2 z.2 (congrArg Prod.snd hEqMap).symm hMemRes).symm)
    have hHonZ : (simSess (prefixStage2 (S := S) MP_args w qTot c R z.2 flip)).IsQueryBoundP
        (fun q => q matches .inr _) qMax := by
      have hQBZ : IsQueryBoundP (simSess (prefixStage2 (S := S) MP_args w qTot c R z.2 flip))
          (fun q => q.isRight = true) qMax := by
        rw [hP2]; exact isQueryBoundP_simMPrimAdv_restrictAnsPred MP hPtLe hP hSpqr _
          (isQueryBoundP_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ (hCapsCap.2 z hzHon 0))
      exact isQueryBoundP_mono_pred hQBZ (fun q hq => by cases q <;> simp at hq ⊢) le_rfl
    have hCtxEq : z.1 = y.1 := congrArg Prod.fst hEqMap
    rcases z with ⟨⟨idA₁, idB₁, s₁⟩, mz⟩; rcases y with ⟨⟨idA₂, idB₂, s₂⟩, my⟩
    rcases Prod.mk.inj hCtxEq with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
    exact (gameRTrackHalted_deq_of_bothHonest (Pt := Pt) ℓ MP.sP.C MP.sP.K idA₁ idB₁ qep qMax
      hq32 s₁ MP.sP.decT MP.sP.encT _ _ hHonZ (by rwa [← hEq2])
      (deqOnAnsPred.of_eqOnAnsPred hEq2)).map Prod.fst

end WithMP

end PrivateCoupling

section MonoD

local macro "mP3" hD:ident x:term : term =>
  `(let ⟨B, ⟨g, a, b, c0⟩, h1⟩ := $x; ⟨B, ⟨g, a, targetRAMWithin_mono b le_rfl le_rfl $hD, c0⟩, h1⟩)
local macro "mO5" hD:ident x:term : term =>
  `(let ⟨A', B, h1, ⟨g, a, b, c0, d⟩, h3⟩ := $x
    ⟨A', B, h1, ⟨g, a, b, targetRAMWithin_mono c0 le_rfl le_rfl $hD, d⟩, h3⟩)
local macro "mO6" hD:ident x:term : term =>
  `(let ⟨A', B, h1, h2, ⟨g, a, b, c0, d⟩, h4⟩ := $x
    ⟨A', B, h1, h2, ⟨g, a, b, targetRAMWithin_mono c0 le_rfl le_rfl $hD, d⟩, h4⟩)
local macro "mFs" hD:ident x:term : term =>
  `(⟨fun j hj => ⟨mP3 $hD (($x).1 j hj).1, mO5 $hD (($x).1 j hj).2⟩, fun la => mO5 $hD (($x).2 la)⟩)

theorem sessMixMapsPurePreds_mono_D {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w T D₁ D₂ q c : ℕ} {MP : ModelPrimBundle ℓ Pt}
    {Y : Type} {oa : ProbComp Y} {ida idb : Y → IdentityKey} {qep : ℕ} {s_of : Y → BitVec 256}
    {M : Y → SessionMaps Pt ℓ} {A : Y → SessAdv ℓ} (hD : D₁ ≤ D₂)
    (h : SessMixMapsPurePreds oa ida idb qep q s_of (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c) M A) :
    SessMixMapsPurePreds oa ida idb qep q s_of (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c) M A :=
  { fig8Auth := fun tL htL => ⟨mO6 hD (h.fig8Auth tL htL).1, fun t ht =>
      ⟨mO6 hD ((h.fig8Auth tL htL).2 t ht).1, fun j hj => mFs hD (((h.fig8Auth tL htL).2 t ht).2 j hj)⟩⟩
    fig8Priv := fun i hi => ⟨fun tL htL => ⟨mO6 hD ((h.fig8Priv i hi).1 tL htL).1,
      mO6 hD ((h.fig8Priv i hi).1 tL htL).2.1, mO6 hD ((h.fig8Priv i hi).1 tL htL).2.2⟩,
      mFs hD (h.fig8Priv i hi).2.1, mFs hD (h.fig8Priv i hi).2.2⟩
    hiddenSalt2 := fun t ht => ⟨mO6 hD (h.hiddenSalt2 t ht).1, mO6 hD (h.hiddenSalt2 t ht).2.1,
      fun j hj => mFs hD ((h.hiddenSalt2 t ht).2.2 j hj)⟩
    hiddenSalt3 := fun t ht => ⟨mO6 hD (h.hiddenSalt3 t ht).1, mO6 hD (h.hiddenSalt3 t ht).2.1,
      fun j hj => mFs hD ((h.hiddenSalt3 t ht).2.2 j hj)⟩
    hiddenSaltU := fun tL htL par hpar => ⟨mO6 hD (h.hiddenSaltU tL htL par hpar).1, fun t ht =>
      ⟨mO6 hD ((h.hiddenSaltU tL htL par hpar).2 t ht).1,
        fun j hj => mFs hD (((h.hiddenSaltU tL htL par hpar).2 t ht).2 j hj)⟩⟩
    epoch0 := mP3 hD h.epoch0, uniformStart := mP3 hD h.uniformStart
    spkLeak := mO5 hD h.spkLeak, spkLeakU := mO5 hD h.spkLeakU
    hop2Prg := fun j hj => mP3 hD (h.hop2Prg j hj), hop2Prf := fun j hj => mO5 hD (h.hop2Prf j hj) }

end MonoD

/-- Shared compiled-prefix, `wrapHaltCap2`, geometry, and dynamic-session-cap bundle used by both
`model_sessLeafMPrimBoundFlat_tight33_closed` and `cli_sessLeafMPrimBoundFlat_tight33_of_stage1`. -/
structure FlatPrefixBundle {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k w n M T_ki : ℕ) (flip : Bool) where
  (R : TwoStageRAMTransducer)
  (c_R1 c_R2 W_R_exec S_R T_split : ℕ)
  hRwr : (wrapHaltCap2 ℓ R).r ≤ 256
  hRwReloc : relocTransducer2BitsTight (wrapHaltCap2 ℓ R) ≤ 1500000000
  hRwLenSum : (wrapHaltCap2 ℓ R).initP.length + (wrapHaltCap2 ℓ R).handlePreP.length +
    (wrapHaltCap2 ℓ R).chDoneP.length + (wrapHaltCap2 ℓ R).resumeP.length +
    (wrapHaltCap2 ℓ R).handlePostP.length + (wrapHaltCap2 ℓ R).finishP.length ≤ 2510000
  hSplitSlack :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n; let c_min := modelStepCostMin S ℓ qep b qStart qs
    2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min
  hKB : RAMKindBudget2 R w (sessionIOBound ℓ qep n) 2
    (bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)) T_split
  pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n)
    (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) S_R
    (2 * modelStepCostMin S ℓ qep b qStart qs) W_R_exec
    (bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)) R
  hHonestR :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)) (sessionIOBound ℓ qep n)
      (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
      (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True)
  hPauseOK : PrefixChainHonestPauseOK (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n)
    (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) R
  hQueryCapsR :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool), BhTargetAdvPerInstanceBounded S oa b qStart qs →
      AdvGameBounded (prefixWire S ℓ Pt).game qTot (bhKindCounts b qStart qDR) (sessionIOBound ℓ qep n) oa →
      (∀ j : Fin 2, IsQueryBoundP (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
        (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true) (![0, min c_R1 c] j)) ∧
      (∀ p ∈ support (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
        (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
        ∀ (fl : Bool) (j : Fin 2), IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 fl qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![qs k, min c_R2 c] j))
  hReSampCoup :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∀ (hWin : RAMWordWindow w) (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs → AllGameQueriesFit (sessionIOBound ℓ qep n) B_A →
      let hw0 := pos_of_ramWordWindow hWin
      ∃ J : ProbComp ((PrefixCtx × _) × (PrefixCtx × _)),
        Prod.fst <$> J =ᵈ stageOneAsProbComp
          ((reSampR2 (e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0) (Re.prefixRed k)).eval1
            (fun _ => B_A) () qTot false) ∧
        Prod.snd <$> J =ᵈ stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A) ∧
        ∀ p ∈ support J, p.1.1 = p.2.1 ∧ deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
          ((reSampR2 (e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0) (Re.prefixRed k)).eval2
            p.1.2 flip qTot false)
          (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip)
  G_geom : BankGeom w (sessionChainSlotWords w ℓ (qs k) (sessionIOBound ℓ qep n))
  hW_sessIO : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) (sessionIOBound ℓ qep n)) (sessionIOBound ℓ qep n)
  hSR_bank : S_R ≤ bankSz w
  hBuf : ∀ L, L ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (qs k + 3) →
    wordsFor w L ≤ sessionChainSlotWords w ℓ (qs k) (sessionIOBound ℓ qep n) ∧
    Fits w (L + 2) ∧ 1 + wordsFor w (L + 2) ≤ bankSz w
  hQTot_lt_w : b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i < 2 ^ w
  hQTot_imm : b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i < immCapC
  hQK_lt_w : qs k < 2 ^ w
  hQK_imm : qs k < immCapC
  hPhaseSitesFit : ∀ {r0 : ℕ} (p0 : RAMProgram r0), p0.length ≤ 2510000 →
    (advQuerySitesAux 0 p0).length < 2 ^ w
  hMPrimFit : FlatMPrimFit (Pt := Pt) ℓ w W_R_exec

theorem flatPrefixBundle_build {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hSG : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (k : ℕ) (hk : k < qStart) (w n M T_ki : ℕ) (flip : Bool)
    (hWin : RAMWordWindow w) (hnMin : sessionWireMin ≤ n)
    (hW_M : RAMWidthOK w (16 * M) (sessionIOBound ℓ qep n))
    (hW_comp : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep (Finset.sup (Finset.range qStart) qs) T_ki n)
      (sessionIOBound ℓ qep n))
    (hSlackToM :
      let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n; let c_min := modelStepCostMin S ℓ qep b qStart qs
      ∀ W_R_exec T_split,
        2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
          4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min → 12 * W_R_exec ≤ M) :
    Nonempty (FlatPrefixBundle S ℓ P C K qep decT encT Dh encPt δ_dh b qStart qs k w n M T_ki flip) := by
  have hℓ := hSG.plain_bound
  have hqk_le_qInst : qs k ≤ Finset.sup (Finset.range qStart) qs :=
    Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  obtain ⟨R, c_R1, c_R2, W_R_exec, hRDesc, hRLin, hRr252, _, _, _, _,
      ⟨S_R, _, T_split, _, _, _, _, _, _, hSR_le, _, _, _, hSplitSlack, _, _, _, hKB, _, ⟨pack⟩⟩,
      hHonestR, hPauseOK, hQueryCapsR, hReSampCoup⟩ :=
    compiledHaltedPrefixFlatForNative_tight28_closed (Pt := Pt) S ℓ hLaw hPtFixed hS P C K qep
      decT encT Dh encPt δ_dh hP hSpqr hSG b qStart qs hq32 w n hWin hnMin hW_comp k hk
  obtain ⟨hRwr, hRwReloc, hRwLenSum, _, _, _, _, _, _⟩ :=
    wrapHaltCap2_static_bounds ℓ hℓ R hRr252 hRDesc hRLin
  have hW_sessIO : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
    have hStep : sessionRAMTimeMax ℓ qep (qs k) (sessionIOBound ℓ qep n) ≤
        sessionStepTimeMax ℓ qep (Finset.sup (Finset.range qStart) qs) n := by
      unfold sessionRAMTimeMax sessionStepTimeMax ramTime ramTimeK ramQueryIOK ramTime0
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul_left _ (sessionCostSum_mono hqk_le_qInst))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))) _
    refine ramWidthOK_mono ?_ le_rfl hW_chain; unfold sessionTimeH; dsimp only; clear * - hStep; omega
  obtain ⟨G_geom, hSR_bank, hBuf, hQTot_lt_w, hQTot_imm, hQK_lt_w, hQK_imm, hPhaseSitesFit, hMPrimFit⟩ :=
    flatInst_geomBounds (Pt := Pt) (M := M) (W_R_exec := W_R_exec) hWin hℓ hk hqk_le_qInst
      hW_M hW_comp hW_chain hSR_le (hSlackToM W_R_exec T_split hSplitSlack)
  exact ⟨⟨R, c_R1, c_R2, W_R_exec, S_R, T_split, hRwr, hRwReloc, hRwLenSum, hSplitSlack, hKB, pack,
    hHonestR, hPauseOK, hQueryCapsR, fun _ B_A h1 h2 => hReSampCoup B_A h1 h2 flip, G_geom, hW_sessIO,
    hSR_bank, hBuf, hQTot_lt_w, hQTot_imm, hQK_lt_w, hQK_imm, hPhaseSitesFit, hMPrimFit⟩⟩

section FlatPrefixBundleMethods

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
variable {S : Setup} {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem} {qep : ℕ}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {δ_dh : ℝ≥0∞}
  {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k w n M T_ki : ℕ} {flip : Bool}

/-- Shared final transfer closing bias, `MakesAtMostQueries`, and `SessMixMapsInPreds` directly
from a `FlatPrefixBundle` and `FlatSessBaseEnv` (reused by both Model and CLI instantiations). -/
theorem FlatPrefixBundle.close_sessMix
    (B : FlatPrefixBundle S ℓ P C K qep decT encT Dh encPt δ_dh b qStart qs k w n M T_ki flip)
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hSG : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (hk : k < qStart) (hq32 : 2 * (qs k + 1) + 25002 < 2 ^ 32)
    {D_base c_pref : ℕ} (D_sessH cSess : ℕ) (hWin : RAMWordWindow w) (hnMin : sessionWireMin ≤ n)
    (B_A B_raw : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFitIO : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hDeqARaw :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
      deqOnAnsPred (spec := BhG S ℓ)
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a) B_A B_raw)
    {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ)
    (E : FlatSessBaseEnv ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ (w := w) (n := n) (qep := qep)
      (q := qs k) (qInst := Finset.sup (Finset.range qStart) qs) (T_ki := T_ki)
      (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    (hD_base : D_base + 5820000000 + 5690000 ≤ D_sessH)
    (hcSessEq : c_pref + sessionPrimCap ℓ qep (Finset.sup (Finset.range qStart) qs) = cSess)
    (hJointFlat :
      let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
      let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let Rw := wrapHaltCap2 ℓ B.R; let ws := prefixWire S ℓ Pt
      FlatWrapNoAbortPred S ℓ qep w n qTot B.S_R (2 * modelStepCostMin S ℓ qep b qStart qs)
        B.W_R_exec (bhKindCounts b qStart qDR) MP B.R flip B.pack →
      (∀ y ∈ support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))),
        IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)))
          (fun q' => q'.isRight = true) (qs k)) →
      ∃ J_flat : ProbComp ((PrefixCtx × RAMTransducerMid (BhGA S ℓ) Bool Rw.r) × (PrefixCtx × St)),
        Prod.fst <$> J_flat =ᵈ stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot)) ∧
        Prod.snd <$> J_flat =ᵈ oa_ram ∧
        ∀ p ∈ support J_flat, p.1.1 = p.2.1 ∧
          eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) (A_sm_ram p.2)
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
              (Rw.eval2Kernel w RAMMacros.none ws p.1.2 flip qTot))) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
    let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ => (Re.prefixRed k).eval2 o.2 flip qTot false
    let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) X
    𝒟[oa_dsl >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_dsl o)].boolBias ≤
      𝒟[oa_ram >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o)].boolBias ∧
    (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
    SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n) D_sessH (qs k) cSess)
      (fun y => Session.DslMaps.dslMaps (qs k)
        (v1SessionRedsHaltedClamped ℓ C K y.1.1 y.1.2.1 Dh encPt encT decT 0 qep (qs k))) A_sm_ram := by
  intro qDR qInst qTot MP Re oa_dsl A_sm_dsl runTrack
  obtain ⟨kPt, hkPt512, hPtEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt512
  have hw0 := pos_of_ramWordWindow hWin; have hℓ := hSG.plain_bound
  let nIO := sessionIOBound ℓ qep n; let counts := bhKindCounts b qStart qDR
  let C_caps := dynSessionFlatRelocCaps_tight33 (Pt := Pt) hℓ ⟨kPt, hkPt512, hPtEq⟩
    C K Dh encPt encT decT hWin B.hW_sessIO
  have hCMax := dynSessionFlatRelocCaps_tight33_maxPathReloc_le (Pt := Pt) hℓ ⟨kPt, hkPt512, hPtEq⟩
    C K Dh encPt encT decT hWin B.hW_sessIO
  have hSpecsAll := sessionRedsPhaseSpecs_to_allCapBudget (Pt := Pt)
    (dynSessionRAMRedsTight_phaseSpecs_closed_ans (nAns_sess := sessionGameAnsBound ℓ qep n) hWin hLaw
      ⟨kPt, hkPt512, hPtEq⟩ (hnMin.trans (n_le_sessionIOBound ℓ qep n)) hℓ hq32 B.hW_sessIO
      (by unfold sessionGameAnsBound; omega) C K Dh encPt encT decT)
  have hPure_ram := sessMixMapsPurePreds_mono_D
    (show D_base + C_caps.maxPathReloc + flatSessChainGlue ≤ D_sessH by
      unfold flatSessChainGlue; dsimp only [C_caps] at hCMax ⊢; clear * - hCMax hD_base; omega)
    (by have hP := flatSessMixMapsPurePreds E C_caps hSpecsAll; rwa [hcSessEq] at hP)
  let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩; let Rw := wrapHaltCap2 ℓ B.R
  have hqk_le_qTot : qs k ≤ qTot :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)).trans (by dsimp [qTot]; omega)
  have hAdvA := advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBh hFitIO
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  obtain ⟨hBhCap, hAdvCap, hEqCapRaw, hDeqACap⟩ := mkBCap_spec (Pt := Pt) w S ℓ b qStart qs nIO hBh hFitIO hDeqARaw
  let B_cap := mkBCap b qStart qs nIO B_raw
  let mkCaps := fun oa h1 h2 => let hC := B.hQueryCapsR oa h1 h2
    And.intro
      (fun j : Fin 2 =>
        isQueryBoundP_mono_pred (n₂ := (![0, c] : Fin 2 → ℕ) j) (hC.1 j) (fun _ h => h)
          (by fin_cases j; exact le_rfl; exact Nat.min_le_right _ _))
      (fun p hp (j : Fin 2) =>
        isQueryBoundP_mono_pred (n₂ := (![qs k, c] : Fin 2 → ℕ) j) (hC.2 p hp flip j) (fun _ h => h)
          (by fin_cases j; exact le_rfl; exact Nat.min_le_right _ _))
  obtain ⟨hSessQB, hDeq_cap_k⟩ := flatPrefixWrap_kernel_coupling MP hPtLe hP hSpqr (qs k) c flip
    hWin hℓ hq32 hqk_le_qTot rfl B.pack B.hHonestR B.hPauseOK hAdvCap hEqCapRaw (mkCaps B_cap hBhCap hAdvCap)
  have hNoAb := flatPrefixWrap_noAbortPred MP hPtLe hP hSpqr B.T_split flip hLaw hWin hℓ
    B.hSR_bank B.hKB B.pack B.hHonestR B.hPauseOK
  obtain ⟨J_flat, hJF1, hJF2, hJF_supp⟩ := hJointFlat hNoAb hSessQB
  have hJointTrack : ∀ {α β : Type} (J : ProbComp ((PrefixCtx × α) × (PrefixCtx × β)))
      {oa₁ : ProbComp (PrefixCtx × α)} {oa₂ : ProbComp (PrefixCtx × β)}
      (h1 : Prod.fst <$> J =ᵈ oa₁) (h2 : Prod.snd <$> J =ᵈ oa₂)
      (hCtx : ∀ p ∈ support J, p.1.1 = p.2.1)
      (f₁ : PrefixCtx × α → SessAdv ℓ) (f₂ : PrefixCtx × β → SessAdv ℓ)
      (hPt : ∀ idA idB s a b, ((idA, idB, s), a) ∈ support oa₁ → ((idA, idB, s), b) ∈ support oa₂ →
        (((idA, idB, s), a), ((idA, idB, s), b)) ∈ support J →
        runTrack idA idB s (f₁ ((idA, idB, s), a)) =ᵈ runTrack idA idB s (f₂ ((idA, idB, s), b))),
      (oa₁ >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (f₁ o)) =ᵈ
        (oa₂ >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (f₂ o)) := by
    intro α β J oa₁ oa₂ h1 h2 hCtx f₁ f₂ hPt
    refine deq_bind_of_joint J h1 h2 _ _ fun p hp => ?_
    have hp1 : p.1 ∈ support oa₁ := by rw [← OracleComp.support_eq_of_evalDistEq h1, support_map]; exact Set.mem_image_of_mem _ hp
    have hp2 : p.2 ∈ support oa₂ := by rw [← OracleComp.support_eq_of_evalDistEq h2, support_map]; exact Set.mem_image_of_mem _ hp
    have hc := hCtx p hp; rcases p with ⟨⟨⟨idA₁, idB₁, s₁⟩, a⟩, ⟨⟨idA₂, idB₂, s₂⟩, b⟩⟩
    rcases Prod.mk.inj hc with ⟨rfl, hc'⟩; rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
    exact hPt idA₁ idB₁ s₁ a b hp1 hp2 hp
  have hDeq_k_ram := hJointTrack J_flat hJF1 hJF2 (fun p hp => (hJF_supp p hp).1)
    (fun o => simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (Rw.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) o.2 flip qTot))
    A_sm_ram fun idA idB s a b hp1 _ hp => by
      have hEqP := (hJF_supp _ hp).2
      have hHon1 := isQueryBoundP_mono_pred (P₂ := fun q => q matches .inr _) (hSessQB _ hp1)
        (fun q hq => by cases q <;> simp at hq ⊢) le_rfl
      exact (gameRTrackHalted_deq_of_bothHonest (Pt := Pt) ℓ C K idA idB qep (qs k) hq32 s decT encT
        _ _ hHon1 (by rwa [hEqP]) (deqOnAnsPred.of_eqOnAnsPred hEqP.symm)).map Prod.fst
  have hDeq_raw_cap := prefixStage_runTrack_deq_of_deqOnAnsPred S ℓ MP_args qep w qTot (qs k) c nIO counts B.R flip
    hPtLe hP hSpqr hq32 hqk_le_qTot B.hHonestR hAdvA hAdvCap (mkCaps B_A hBh hAdvA)
    (mkCaps B_cap hBhCap hAdvCap) hDeqACap
  obtain ⟨J_comp, hJ_comp1, hJ_comp2, hJ_comp_supp⟩ := B.hReSampCoup hWin B_A hBh hFitIO
  have hMQ_dsl := (sessionTracked_bias_le_redsHalted (Pt := Pt) S ℓ P C K qep decT encT
    hP.toWellFormedPrimitivesδ b qStart qs B_A (targetAdvPerInstanceBounded_of_bh hBh)).2.1
  let rsFn := e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0
  let oa_rs := stageOneAsProbComp ((reSampR2 rsFn (Re.prefixRed k)).eval1 (fun _ => B_A) () qTot false)
  have hMQ_rs : ∀ o₂ ∈ support oa_rs,
      MakesAtMostQueries ((reSampR2 rsFn (Re.prefixRed k)).eval2 o₂.2 flip qTot false) (qs k) := fun o₂ ho₂ =>
    (isQueryBoundP_eval2_reSampR2_iff rsFn (atomicSampR_deq w hw0)
      (fun _ _ => by dsimp only [e2eSessionTargetIface]; simp)
      (fun u => by
        change (liftM ((unifSpec + SessG ℓ).query (.inl u)) : OracleComp (unifSpec + SessG ℓ) _).IsQueryBoundP
          (· matches Sum.inr _) 0
        rw [isQueryBoundP_query_iff]; intro h; simp at h)
      (Re.prefixRed k) o₂.2 flip qTot false (qs k)).mpr
      (hMQ_dsl k hk o₂ (by rwa [← support_stageOne_reSampR2 w hw0 (Re.prefixRed k) (fun _ => B_A) () qTot false]) flip)
  have hDeq_rs_raw := hJointTrack J_comp hJ_comp1 hJ_comp2 (fun p hp => (hJ_comp_supp p hp).1)
    (fun o => (reSampR2 rsFn (Re.prefixRed k)).eval2 o.2 flip qTot false)
    (fun o => prefixStage2 (S := S) MP_args w qTot c B.R o.2 flip) fun idA idB s a b hp1 _ hp => by
      have hDeqP := (hJ_comp_supp _ hp).2; have hMQ1 := hMQ_rs _ hp1
      have hHon2 := isQueryBoundP_mono_pred (P₂ := fun q => q matches .inr _)
        (isQueryBoundP_restrictAnsPred_of_deqOnAnsPred (pred := fun _ => true)
          (sessHonestAns_nonempty ℓ) hDeqP
          (isQueryBoundP_mono_pred (P₂ := fun q => liftPred (fun _ => true) q = true) hMQ1
            (fun q hq => by cases q <;> simp [liftPred] at hq ⊢) le_rfl))
        (fun q hq => by cases q <;> simp [liftPred] at hq ⊢) le_rfl
      exact (gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA idB qep (qs k) hq32 s decT encT
        _ _ hMQ1 hHon2 hDeqP).map Prod.fst
  obtain ⟨J_rs, hJ_rs1, hJ_rs2, hJ_rs_supp⟩ :=
    reSampR2_joint_prefixRed (Pt := Pt) (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (qep := qep) (decT := decT) (encT := encT) w hw0 b qStart qDR qInst k B_A qTot flip
  have hDeq_dsl_rs := hJointTrack J_rs hJ_rs1 hJ_rs2 (fun p hp => (hJ_rs_supp p hp).1)
    A_sm_dsl (fun o => (reSampR2 rsFn (Re.prefixRed k)).eval2 o.2 flip qTot false)
    fun idA idB s a b hp1 hp2 hp =>
      (gameRTrackHaltedHonestAns_holds (Pt := Pt) ℓ C K idA idB qep (qs k) hq32 s decT encT
        _ _ (hMQ_dsl k hk _ hp1 flip) (hMQ_rs _ hp2) (deqOnAnsPred.of_advEq _ (hJ_rs_supp _ hp).2)).map Prod.fst
  have hBiasEq := congrArg (fun d => d.boolBias)
    (hDeq_dsl_rs.trans (hDeq_rs_raw.trans (hDeq_raw_cap.trans (hDeq_cap_k.trans hDeq_k_ram)))).evalDist_eq
  obtain ⟨WF, Kc, hSessLink, hSlotWF, hKcSlot⟩ :=
    exists_tightSessionRAMLinkWAbs_slotProps (Pt := Pt) (ℓ := ℓ) (w := w) (n := nIO)
      hSG.plain_bound hLaw ⟨kPt, hkPt512, hPtEq⟩ hWin (le_trans hnMin (n_le_sessionIOBound ℓ qep n))
  have hMapEq :
      (fun o : PrefixCtx × St =>
        ((dynSessionRAMFamilyTight ℓ Pt w hw0 nIO) C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep (qs k)).toMaps
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w (qs k) qep) =
      (fun y : PrefixCtx × St =>
        dynSessionMapsAt ⟨C, K, Dh, encPt, encT, decT, 0⟩ w (qs k) qep y.1.1 y.1.2.1
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 nIO qep (qs k))) :=
    funext fun y => dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt
      (ℓ := ℓ) (Pt := Pt) hWin.1 nIO C K y.1.1 y.1.2.1 Dh encPt encT decT 0 qep (qs k)
  exact ⟨hBiasEq.le, E.hBaseAq,
    sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs hSessLink C K Dh encPt encT decT
      (fun _ _ hab => Option.some.inj ((hSG.dec_enc _).symm.trans (hab ▸ hSG.dec_enc _)))
      hSG.plain_bound hq32 B.hW_sessIO (hSlotWF C qep (qs k)) (hKcSlot C qep (qs k))
      (sessMPrimLeafPredsEqOn_closedW ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n) D_sessH (qs k) cSess)
      oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
      E.hBaseAq E.hBaseFit (hMapEq.symm ▸ hPure_ram)⟩

/-- Shared `FlatCliSpecAt` builder factoring out all ~40 `R₂` / `wrapHaltCap2` / `Session` fields
common to both `model_sessLeafMPrimBoundFlat_tight33_closed` and
`cli_sessLeafMPrimBoundFlat_tight33_of_stage1`. -/
theorem FlatPrefixBundle.mkCliSpecAt
    (B : FlatPrefixBundle S ℓ P C K qep decT encT Dh encPt δ_dh b qStart qs k w n M T_ki flip)
    {ιG0 ιT1 : Type} {G₀ : OracleSpec ιG0} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    {r_A T_A Sp_A n_A T_R1_tot : ℕ} {p_A : RAMProgram r_A} {dOut : Bool}
    {ans_A : G₀.Domain → ℕ} {kindOf0 : G₀.Domain → Fin 2}
    {R₁ : OracleRAMTransducer} (hr₁ : R₁.r ≤ 256)
    {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool}
    {InvR1 : ℕ → (Fin 2 → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop}
    {r1InHi3 : Bool}
    (hLaw : LawfulBitCodec Pt) (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) (hℓ : ℓ < 10 ^ 6)
    (hWin : RAMWordWindow w)
    (hWire1 : FlatCliR1WireOK ws₁) (hLawG0 : LawfulBitCodec G₀.Domain)
    (hGameQ0Pos : ∀ gq : G₀.Domain, 0 < (BitCodec.encode gq).length)
    (hAdvHalts : RAMPhaseHaltsStepAt G₀ w p_A T_A (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      Sp_A ans_A (fun s => ∀ a ∈ s, a < flatCliAdvLim w r1InHi3)
      (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
      (RAMSnapshot.empty r_A) [])
    (hAdvCanon : RAMPhaseCanonQueriesWhere G₀ w
      (fun rawLen qbs => rawLen ≤ n_A ∧ ∃ gq : G₀.Domain, qbs = BitCodec.encode gq)
      p_A T_A ans_A (RAMSnapshot.empty r_A) [])
    (hAdvKind : ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 T_A
        (bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)) c_A0)
    (hAnsALe : ∀ gq : G₀.Domain, ans_A gq ≤ sessionGameAnsBound ℓ qep n)
    (hSlotQA : wordsFor w (n_A + sessionGameAnsBound ℓ qep n + 1) ≤
      sessionChainSlotWords w ℓ (qs k) (sessionIOBound ℓ qep n))
    (hFitQA : Fits w (n_A + sessionGameAnsBound ℓ qep n + 1))
    (hBankQA : 1 + wordsFor w n_A ≤ flatCliR1Sz w (sessionChainSlotWords w ℓ (qs k) (sessionIOBound ℓ qep n)) r1InHi3)
    (hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hR1InitSitesFit : (advQuerySitesAux 0 R₁.initP).length < 2 ^ w)
    (hR1HandleSitesFit : (advQuerySitesAux 0 R₁.handleP).length < 2 ^ w)
    (hR1FinSitesFit : (advQuerySitesAux 0 R₁.finishP).length < 2 ^ w)
    (hInvR1Q : ∀ fuelA rem0 tR1 qP1 qG1 wP1 rem1 snap1,
      InvR1 fuelA rem0 tR1 qP1 qG1 wP1 rem1 snap1 → qP1 ≤ 0)
    (hR1Init :
      let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n; let counts := bhKindCounts b qStart qDR
      let r1Sz := flatCliR1Sz w (sessionChainSlotWords w ℓ (qs k) nIO) r1InHi3
      flatR1PhaseOK (Pt := Pt) S ℓ w nIO r1Sz R₁.r (fun _ => False) R₁.initP R₁.tInit
        (fun _ snap₁ tU qP qG wP => tU ≤ T_R1_tot ∧ qP ≤ 0 ∧ qG ≤ qTot ∧ qG ≤ 0 ∧ wP ≤ 0 ∧
          ∀ rem₁', RemDecN (fun _ : Fin 2 => False) qG counts rem₁' →
            InvR1 qTot counts (T_R1_tot - tU) (0 - qP) (qTot - qG) (0 - wP) rem₁' snap₁)
        (RAMSnapshot.empty R₁.r) [])
    (hR1HandleKindBound : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q,
      InvR1 (fuelA + 1) rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → 0 < rem₀ (kindOf0 g0q) →
      (BitCodec.encode g0q).length ≤ n_A → ∀ k₁, k₁ = kindOf0 g0q → 0 < rem₁ k₁)
    (hR1Handle :
      let nIO := sessionIOBound ℓ qep n
      let r1Sz := flatCliR1Sz w (sessionChainSlotWords w ℓ (qs k) nIO) r1InHi3
      ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q,
        InvR1 (fuelA + 1) rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → 0 < rem₀ (kindOf0 g0q) →
        (BitCodec.encode g0q).length ≤ n_A →
        let rem₀' := Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)
        flatR1PhaseOK (Pt := Pt) S ℓ w nIO r1Sz R₁.r (fun k₁ => k₁ = kindOf0 g0q) R₁.handleP
          (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q)
          (fun outBits snap₁' tU qP qG wP => tU ≤ tR1 ∧ qP ≤ qP1 ∧ qG ≤ qG1 ∧ qG ≤ 1 ∧ wP ≤ wP1 ∧
            outBits.length ≤ ans_A g0q ∧
            BitCodec.encode (⟨g0q, ws₁.game.decR g0q outBits⟩ : Σ q', G₀.Range q') =
              BitCodec.encode g0q ++ outBits ∧
            ∀ rem₁', RemDecN (fun k₁ => k₁ = kindOf0 g0q) qG rem₁ rem₁' →
              InvR1 fuelA rem₀' (tR1 - tU) (qP1 - qP) (qG1 - qG) (wP1 - wP) rem₁' snap₁')
          snap₁ (BitCodec.encode g0q))
    (hR1Fin :
      let nIO := sessionIOBound ℓ qep n
      let r1Sz := flatCliR1Sz w (sessionChainSlotWords w ℓ (qs k) nIO) r1InHi3
      ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁,
        InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
        flatR1PhaseOK (Pt := Pt) S ℓ w nIO r1Sz R₁.r (fun _ => False) R₁.finishP R₁.tFin
          (fun outBits _ tU qP qG wP => tU ≤ tR1 ∧ qP ≤ qP1 ∧ qG ≤ qG1 ∧ qG ≤ 0 ∧ wP ≤ wP1 ∧
            ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
          snap₁ [b₁]) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let counts := bhKindCounts b qStart qDR; let c_min := modelStepCostMin S ℓ qep b qStart qs
    let dfltCtx : PrefixCtx := (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0)
    FlatCliSpecAt B.G_geom p_A dOut T_A qTot Sp_A n_A nAns ans_A kindOf0 counts R₁ hr₁ ws₁
      qTot T_R1_tot 0 qTot 0 nIO nAns (bhAnsBudgetTight S ℓ) bhQueryKind counts
      0 (fun _ => False) (fun _ => 1) (fun g0q k₁ => k₁ = kindOf0 g0q) 0 (fun _ => False)
      (wrapHaltCap2 ℓ B.R) B.hRwr (prefixWire S ℓ Pt) dfltCtx flip qTot qTot
      (B.T_split + 16 * (counts 0 + counts 1 + 1)) (2 * c_min) (qs k) B.W_R_exec
      (18 * ℓ + 2 ^ 26) nIO nAns (fun _ => nAns) (fun _ => True)
      InvR1 (flatWrapInvPre B.pack) (flatWrapInvPaused B.pack) (flatWrapInvDone B.pack)
      (flatWrapInvPost B.pack) (flatWrapInvFin B.pack) r1InHi3 := by
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
  let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
  let counts := bhKindCounts b qStart qDR; let c_min := modelStepCostMin S ℓ qep b qStart qs
  let Rw := wrapHaltCap2 ℓ B.R
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hChMaxLeAns : 18 * ℓ + 2 ^ 26 ≤ nAns := by dsimp [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega
  have hSlotG1 := B.hBuf (nIO + nAns + 2) (by clear * - hnAnsLeIO hnIO_ge_28; omega)
  have hSlotCh := B.hBuf (18 * ℓ + 2 ^ 26) (by clear * - hChMaxLeAns hnAnsLeIO hnIO_ge_28; omega)
  have hSlotSess := B.hBuf (nIO + nAns + 1) (by clear * - hnAnsLeIO hnIO_ge_28; omega)
  have hParts := flatPrefixWrap_spec_parts S ℓ w nIO nAns qTot B.S_R (2 * c_min) B.W_R_exec B.T_split
    counts B.R flip hWin hℓ B.hSR_bank B.hKB B.pack
  exact
    { hWire1 := hWire1, hWire2 := flatModelWireOK_prefixWire S ℓ _ rfl
      hLawG0 := hLawG0, hLawG1 := lawful_bhGA_domain S ℓ
      hGameQ0Pos := hGameQ0Pos, hGameQ1Pos := bhGA_encode_pos S ℓ
      hLawMPrim := lawful_mPrimG_domain ℓ Pt hLaw, hLawSess := lawful_sessG_domain ℓ
      hShortNEMPrim := shortAnsNonemptyAt_mprim hPtLe ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hP hSpqr
      hShortNEG1 := shortAnsNonemptyAt_bh (S := S) (ℓ := ℓ) (fun _ => le_rfl)
      hShortNESess := shortAnsNonemptyAt_sessGA ℓ (by unfold sessionGameAnsBound sessionAnsSlack; omega)
      hAdvHalts := hAdvHalts, hAdvCanon := hAdvCanon, hAdvKind := hAdvKind, hAnsALe := hAnsALe
      hSlot768 := (B.hBuf 768 (by clear * - hnIO_ge_28; omega)).1
      hSlotQA := hSlotQA, hFitQA := hFitQA, hBankQA := hBankQA
      hSlotG1 := hSlotG1.1, hFitG1 := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotG1.2.1)
      hBankG1 := le_trans (Nat.add_le_add_left (wordsFor_mono w (by omega : nIO ≤ nIO + 2)) 1)
        (B.hBuf nIO (by clear * - hnIO_ge_28; omega)).2.2
      hAnsG1Le := fun g1q _ => bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n g1q
      hSlotCh := hSlotCh.1, hFitCh := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotCh.2.1)
      hSlotSess := le_trans (wordsFor_mono w (by omega)) hSlotSess.1
      hFitSess := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotSess.2.1)
      hAnsSessLe := fun _ _ _ => le_rfl
      hFitFuelA := B.hQTot_lt_w, hFitFuel1 := B.hQTot_lt_w, hFitFuel2 := B.hQTot_lt_w, hFitQGSess := B.hQK_lt_w
      hFuelASmall := B.hQTot_imm, hFuel1Small := B.hQTot_imm, hFuel2Small := B.hQTot_imm, hQGSessSmall := B.hQK_imm
      hASitesFit := hASitesFit, hR1InitSitesFit := hR1InitSitesFit
      hR1HandleSitesFit := hR1HandleSitesFit, hR1FinSitesFit := hR1FinSitesFit
      hR2InitSitesFit := B.hPhaseSitesFit Rw.initP (by dsimp [Rw]; have := B.hRwLenSum; omega)
      hR2PreSitesFit := B.hPhaseSitesFit Rw.handlePreP (by dsimp [Rw]; have := B.hRwLenSum; omega)
      hR2CDSitesFit := B.hPhaseSitesFit Rw.chDoneP (by dsimp [Rw]; have := B.hRwLenSum; omega)
      hR2ResSitesFit := B.hPhaseSitesFit Rw.resumeP (by dsimp [Rw]; have := B.hRwLenSum; omega)
      hR2PostSitesFit := B.hPhaseSitesFit Rw.handlePostP (by dsimp [Rw]; have := B.hRwLenSum; omega)
      hR2FinSitesFit := B.hPhaseSitesFit Rw.finishP (by dsimp [Rw]; have := B.hRwLenSum; omega)
      hMPrimFit := fun pq hOr => B.hMPrimFit pq (hOr.resolve_right (by omega))
      hInvW := ⟨hInvR1Q, fun _ _ _ _ _ _ h => h.2.2.2.2,
        fun _ _ _ _ _ _ h => h.2.2.2.2, fun _ _ _ _ h => h.2.2.2.2,
        fun _ _ _ _ _ _ h => h.2.2.2.2, fun _ _ _ _ h => h.2.2.2.2⟩
      hR1InitKindBound := fun _ hF => False.elim hF, hR1Init := hR1Init
      hR1HandleKindBound := hR1HandleKindBound, hR1Handle := hR1Handle
      hR1FinKindBound := fun _ _ _ _ _ _ _ _ _ _ hF => False.elim hF, hR1Fin := hR1Fin
      hR2Init := hParts.1, hR2Pre := hParts.2.1, hR2CD := hParts.2.2.1
      hR2Res := hParts.2.2.2.1, hR2Post := hParts.2.2.2.2.1
      hR2DoneToFin := fun _ _ _ _ h => ⟨⟨qTot, h.1⟩, h.2⟩
      hR2PostToFin := fun fuel _ _ _ _ _ h =>
        ⟨⟨fuel, h.1⟩, by have := h.2.1; omega, by rcases h.2.2.1 with _ | _ <;> omega,
          by have := h.2.2.2.1; omega, h.2.2.2.2⟩
      hR2Fin := hParts.2.2.2.2.2 }

end FlatPrefixBundleMethods

end SharedHonestCoupling

/-! ## §4. Shared `RAMPhaseHaltsStepAt` → `RAMPhaseHaltsFlat` Helpers & Identity `BhGA` Adapter -/

section Stage1SharedHelpers

theorem ramPhaseCanonQueriesWhere_of_zeroQ {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S_mem : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (qBufOK : ℕ → List Bool → Prop) {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt W w p T 0 S_mem ansW memOK post snap bs) :
    RAMPhaseCanonQueriesWhere W w qBufOK p T ansW snap bs := by
  have go : ∀ fuel c, ramRunHaltsAt W w p T 0 S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere W w qBufOK p T ansW fuel c := fun fuel => by
    induction fuel with
    | zero => intro _ h0; exact False.elim h0
    | succ _ ih =>
        intro c ⟨_, _, _, _, hPre, hNext⟩
        refine ⟨?_, fun st hst => ?_⟩
        · cases hpc : p[c.pc]? with
          | none => trivial
          | some instr => cases instr with
            | query _ _ _ _ => unfold ramQueryPreOK at hPre; rw [hpc] at hPre; omega
            | _ => trivial
        · cases st with
          | fault => exact False.elim (hNext _ hst)
          | halt _ _ => trivial
          | next c' => exact ih c' (hNext _ hst)
  intro c₀ hLoad; obtain ⟨c₀', hLoad', hRun⟩ := h
  rw [hLoad] at hLoad'; cases Option.some.inj hLoad'; exact go T c₀ hRun

theorem ramStepWithin_next_queries {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {c c' : RAMCfg r}
    (hst : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T p c)) :
    ∃ instr, p[c.pc]? = some instr ∧
      c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T ∧
      (match instr with | .query _ _ _ _ => c'.queries = c.queries + 1 | _ => c'.queries = c.queries) ∧
      (match instr with
        | .jump t => c'.pc = t | .branch _ t => c'.pc = c.pc + 1 ∨ c'.pc = t
        | _ => c'.pc = c.pc + 1) := by
  unfold ramStepWithin ramStep supportAnsAt at hst
  cases hpc : p[c.pc]? with
  | none => rw [hpc] at hst; simp at hst
  | some instr =>
      rw [hpc] at hst; dsimp only at hst
      by_cases hT : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
      · simp only [hT, ↓reduceIte, simulateQ_bind, mem_support_bind_iff] at hst
        obtain ⟨s0, hs0, hs1⟩ := hst; refine ⟨instr, rfl, hT, ?_⟩
        cases s0 with
        | fault => simp at hs1
        | halt _ _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
        | next c0 =>
            dsimp only at hs1; split_ifs at hs1
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs1; cases hs1
              have hP := fun {x : RAMStep r} (h : RAMStep.next c' ∈ support (simulateQ (restrictAnsAt (spec := W) ansW) (pure x))) => by
                simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at h; exact h
              cases instr with
              | const _ _ | copy _ _ | jump _ | load _ _ | store _ _ | halt _ _ | bin _ _ _ _ =>
                  dsimp only at hs0; try split_ifs at hs0
                  all_goals (have := hP hs0; try cases this; try exact ⟨rfl, rfl⟩)
              | branch cnd _ =>
                  cases cnd <;> (dsimp only at hs0; split_ifs at hs0 <;> (cases hP hs0; exact ⟨rfl, by simp⟩))
              | rand _ _ =>
                  rw [simulateQ_bind, mem_support_bind_iff] at hs0; obtain ⟨_, _, hy⟩ := hs0
                  split_ifs at hy <;> (have := hP hy; try cases this; try exact ⟨rfl, rfl⟩)
              | «macro» _ _ _ _ _ => unfold RAMMacros.none at hs0; dsimp only at hs0; split_ifs at hs0 <;> simp at hs0
              | query ptr len _ _ =>
                  dsimp only at hs0; split_ifs at hs0
                  · cases hD : BitCodec.decode (α := W.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                    | none => rw [hD] at hs0; simp at hs0
                    | some _ =>
                        rw [hD, simulateQ_bind, mem_support_bind_iff] at hs0; obtain ⟨_, _, hy⟩ := hs0
                        split_ifs at hy <;> (have := hP hy; try cases this; try exact ⟨rfl, rfl⟩)
                  · simp at hs0
            · simp at hs1
      · simp only [hT, ↓reduceIte] at hst; simp at hst

theorem ramPhaseHaltsFlat_of_stepAt_inrOnly_at {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r w T Q S_mem r1Sz : ℕ} {p : RAMProgram r}
    {ansW : (MPrimGA ℓ Pt + G₁).Domain → ℕ} {memOK : Finset ℕ → Prop}
    {qBufOK : ℕ → List Bool → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {postFlat : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hQLeT : Q ≤ T) (hMem : ∀ s, memOK s → ∀ a ∈ s, a < r1Sz)
    (hInrOnly : ∀ rawLen qbs, qBufOK rawLen qbs →
      ∃ g1q : G₁.Domain, qbs = BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain))
    (hPost : ∀ out snap' tU qG, tU ≤ T → qG ≤ Q → post out snap' → postFlat out snap' tU 0 qG 0)
    (hStep : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G₁) w p T Q S_mem ansW memOK post snap bs)
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p T ansW snap bs) :
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + G₁) w p T T r1Sz ansW
      (fun s => ∀ a ∈ s, a < r1Sz) postFlat snap bs := by
  have hCard : ∀ s : Finset ℕ, memOK s → s.card ≤ r1Sz := fun s hs =>
    (Finset.card_le_card fun a ha => Finset.mem_range.mpr (hMem s hs a ha)).trans (by simp)
  have go : ∀ fuel qG c, qG = c.queries →
      ramRunHaltsAt (MPrimGA ℓ Pt + G₁) w p T Q S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p T ansW fuel c →
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p T T r1Sz ansW
        (fun s => ∀ a ∈ s, a < r1Sz) postFlat fuel 0 qG 0 c := fun fuel => by
    induction fuel with
    | zero => intro _ _ _ h0 _; exact False.elim h0
    | succ _ ih =>
        intro qG c hqG ⟨hT, hQ, _, hM, hPre, hNext⟩ ⟨hCanPre, hCanNext⟩
        refine ⟨hT, hQ.trans hQLeT, hCard _ hM, hMem _ hM, ?_, fun st hst => ?_⟩
        · unfold ramQueryPreOK at hPre ⊢; cases hpc : p[c.pc]? with
          | none => trivial
          | some instr => rw [hpc] at hPre; cases instr with
            | query _ _ _ _ => exact ⟨hPre.1.trans hQLeT, hCard _ hPre.2.2, hMem _ hPre.2.2⟩
            | _ => trivial
        · have hN := hNext st hst; have hCN := hCanNext st hst; cases st with
          | fault => exact False.elim hN
          | halt out c' =>
              exact ⟨hN.1, hN.2.1.trans hQLeT, hCard _ hN.2.2.2.1, hMem _ hN.2.2.2.1,
                hPost out ⟨c'.data, c'.touched⟩ c'.time qG hN.1 (hqG ▸ hQ) hN.2.2.2.2⟩
          | next c' =>
              obtain ⟨instr, hpc, hPreT, hQStep, _⟩ := ramStepWithin_next_queries hst
              rw [hpc] at hCanPre ⊢; cases instr with
              | query ptr len _ _ =>
                  obtain ⟨g1q, hQbs⟩ := hInrOnly _ _ (hCanPre (by unfold ramInstrPreCost at hPreT; dsimp at hPreT; omega))
                  have hIsP : ((unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? ==
                      some false) = false := by rw [hQbs]; rfl
                  dsimp only; simp only [hIsP, Bool.not_false, Bool.and_true, ↓reduceIte]
                  exact ih (qG + 1) c' (by omega) hN hCN
              | _ => dsimp only; simp only [Bool.false_and]; exact ih qG c' (by omega) hN hCN
  obtain ⟨c₀, hLoad, hRun⟩ := hStep
  have hQ0 : c₀.queries = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  exact ⟨c₀, hLoad, go T 0 c₀ hQ0.symm hRun (hCan c₀ hLoad)⟩

theorem remDecN_zero_eq {K : ℕ} {P : Fin K → Prop} {r r' : Fin K → ℕ}
    (h : RemDecN P 0 r r') : r' = r := by cases h; rfl

theorem remDecN_update_le {K : ℕ} {k₀ : Fin K} {qG : ℕ} {r₀ r₁ r₁' : Fin K → ℕ}
    (hqG : qG ≤ 1) (hLe : ∀ ki, r₀ ki ≤ r₁ ki) (hDec : RemDecN (fun ki => ki = k₀) qG r₁ r₁') :
    ∀ ki, Function.update r₀ k₀ (r₀ k₀ - 1) ki ≤ r₁' ki := by
  rcases (by omega : qG = 0 ∨ qG = 1) with rfl | rfl
  · rw [remDecN_zero_eq hDec]; intro ki; by_cases h : ki = k₀
    · subst h; rw [Function.update_self]; exact (Nat.sub_le _ _).trans (hLe _)
    · rw [Function.update_of_ne h]; exact hLe ki
  · cases hDec with
    | succ k hk _ h0 =>
        cases remDecN_zero_eq h0; cases hk; intro ki; by_cases h : ki = k₀
        · subst h; simp only [Function.update_self]; exact Nat.sub_le_sub_right (hLe _) 1
        · simp only [Function.update_of_ne h]; exact hLe ki

theorem flatCli_codeLen_and_stepBounds {r_A : ℕ}
    {ℓ qep w n n_A D_A T_split : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    {p_A : RAMProgram r_A} {R₁ : OracleRAMTransducer} {R : TwoStageRAMTransducer}
    (hWin : RAMWordWindow w) (hDA_lt192 : D_A < 2 ^ 192) (hnA_le : n_A ≤ sessionIOBound ℓ qep n)
    (hLenA_le : 6 * p_A.length ≤ D_A) (hDispA : advDispFuel (advQuerySitesAux 0 p_A).length ≤ 192)
    (hL1I : R₁.initP.length ≤ 500) (hL1H : R₁.handleP.length ≤ 200000) (hL1F : R₁.finishP.length ≤ 200)
    (hRwLenSum : (wrapHaltCap2 ℓ R).initP.length + (wrapHaltCap2 ℓ R).handlePreP.length +
      (wrapHaltCap2 ℓ R).chDoneP.length + (wrapHaltCap2 ℓ R).resumeP.length +
      (wrapHaltCap2 ℓ R).handlePostP.length + (wrapHaltCap2 ℓ R).finishP.length ≤ 2510000) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let counts := bhKindCounts b qStart qDR; let Rw := wrapHaltCap2 ℓ R
    flatCliProlLen true p_A R₁ Rw + flatCliSubLen p_A R₁ Rw < 3 * 2 ^ 193 ∧
    T_split + 16 * (counts 0 + counts 1 + 1) ≤ T_split + 32 * qTot + 16 ∧
    flatCliStage1Fixed w 512 n_A nIO (18 * ℓ + 2 ^ 26) true ≤ 106 * nIO + 17108 ∧
    flatCliR1G1StepCost w nIO nAns R₁ ≤ 106 * nIO + 196 ∧
    flatCliAdvQCost n_A nAns p_A ≤ 84 * nIO + 484 ∧
    flatCliResumeOverhead nIO nAns R₁ ≤ 42 * nIO + 336 ∧
    flatCliPrimStepCost2 58 Rw ≤ 275 ∧
    flatCliSessStepCost nIO nAns Rw ≤ 84 * (nIO + 1) + 1600 := by
  intro qDR qTot nAns nIO counts Rw
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
  have hChMaxLeAns : 18 * ℓ + 2 ^ 26 ≤ nAns := by
    dsimp [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega
  have hDispR1 : flatCliDispR1 R₁ ≤ 18 := by
    have hB := fun {r0} (p0 : RAMProgram r0) (hl : p0.length ≤ 200000) =>
      advDispFuel_le_of_lt_pow (w := 18) (by decide)
        (lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p0).trans hl) (by decide))
    have h0 := hB R₁.initP (by omega); have h1 := hB R₁.handleP hL1H; have h2 := hB R₁.finishP (by omega)
    unfold flatCliDispR1; clear * - h0 h1 h2; omega
  have hCntSum : counts 0 + counts 1 ≤ 2 * qTot := by
    dsimp only [counts, qTot]; unfold bhKindCounts; dsimp only; omega
  have hWords512 := wordsFor_512_le_8 hWin
  have hDivIO : nIO / w ≤ nIO := Nat.div_le_self _ _
  have hDivAns : nAns / w ≤ nIO := (Nat.div_le_self _ _).trans hnAnsLeIO
  have hDivCh : (18 * ℓ + 2 ^ 26) / w ≤ nIO := (Nat.div_le_self _ _).trans (hChMaxLeAns.trans hnAnsLeIO)
  have hDispRw2 : flatCliDispR2 Rw ≤ 22 :=
    flatModelDispR_wrapHaltCap2_le R hRwLenSum
  refine ⟨?_, by clear * - hCntSum; omega,
    by unfold flatCliStage1Fixed; simp only [↓reduceIte]; clear * - hWords512 hnA_le hDivIO hDivCh; omega,
    by unfold flatCliR1G1StepCost; clear * - hDispR1 hDivIO hDivAns hnAnsLeIO; omega,
    by unfold flatCliAdvQCost; clear * - hDispA hnA_le hnAnsLeIO; omega,
    by unfold flatCliResumeOverhead; clear * - hDispR1 hnAnsLeIO; omega,
    by unfold flatCliPrimStepCost2; clear * - hDispRw2; omega,
    by unfold flatCliSessStepCost; clear * - hDispRw2 hnAnsLeIO; omega⟩
  have hA := advUnitLenF_le p_A
  have hQ0 := relocCallUnit2ALen_le_linear R₁.initP; have hQ1 := relocCallUnit2ALen_le_linear R₁.handleP
  have hQ2 := relocCallUnit2ALen_le_linear R₁.finishP
  have hP0 := relocCallUnit2ALen_le_linear Rw.initP; have hP1 := relocCallUnit2ALen_le_linear Rw.handlePreP
  have hP2 := relocCallUnit2ALen_le_linear Rw.chDoneP; have hP3 := relocCallUnit2ALen_le_linear Rw.resumeP
  have hP4 := relocCallUnit2ALen_le_linear Rw.handlePostP; have hP5 := relocCallUnit2ALen_le_linear Rw.finishP
  have h1 : flatCliProlLen true p_A R₁ Rw + flatCliSubLen p_A R₁ Rw ≤ 5 * D_A + 72000000 := by
    unfold flatCliProlLen flatCliSubLen flatCliSubQRetOff; simp only [↓reduceIte]
    dsimp only [Rw] at hP0 hP1 hP2 hP3 hP4 hP5 ⊢
    clear * - hA hQ0 hQ1 hQ2 hP0 hP1 hP2 hP3 hP4 hP5 hLenA_le hL1I hL1H hL1F hRwLenSum; omega
  have h2 : 72000000 < 2 ^ 192 :=
    lt_of_lt_of_le (by decide : 72000000 < 2 ^ 27) (Nat.pow_le_pow_right (by decide) (by decide))
  refine lt_of_le_of_lt h1 ?_
  rw [show (3 : ℕ) * 2 ^ 193 = 6 * 2 ^ 192 by rw [show (193 : ℕ) = 192 + 1 by rfl, Nat.pow_succ]; ring]
  generalize (2 ^ 192 : ℕ) = P at hDA_lt192 h2 ⊢; clear * - hDA_lt192 h2; omega

/-- Shared final time-budget inequality for both Model (`isModel = true`) and CLI (`isModel = false`). -/
theorem nat_flatTime_le (isModel : Bool)
    {TA qTot nIO TR1 c1 TR2 Tsplit cmin qsk WR st1 r1g1 adv res prim2 sess2 ov ramT : ℕ}
    (hnIO : 2 ^ 28 ≤ nIO) (hTR2 : TR2 ≤ Tsplit + 32 * qTot + 16)
    (hSt1 : st1 ≤ 106 * nIO + 17108) (hR1 : r1g1 ≤ 106 * nIO + 196)
    (hAdv : adv ≤ 84 * nIO + 484) (hRes : res ≤ 42 * nIO + 336)
    (hPrim2 : prim2 ≤ 275) (hSess : sess2 ≤ 84 * (nIO + 1) + 1600)
    (hOv : 1024 * (nIO + 1) * qTot + 1024 * (nIO + 1) = ov)
    (hSplit : 2 * Tsplit + 600 * (2 * cmin + 2 * cmin) + 12 * WR + 64 ≤
      4 * ramT + 2 ^ 17 * cmin)
    (hModel : isModel = true → 2 * TR1 ≤ (100 * nIO + 200) * qTot + 32) :
    st1 + (2 * TR1 + 0 + r1g1 * qTot + 0 + 2 * TR2 + prim2 * (2 * cmin) + sess2 * qsk +
      12 * WR + TA + adv * qTot) + res + 200 + 18 * (0 + 2 * cmin) + 16 ≤
      (if isModel then TA else TA + 4 * TR1 + ov + 2 ^ 17 * c1) +
        4 * ramT + ov + 2 ^ 17 * cmin + qsk * (84 * (nIO + 1) + 1600) + 1000 := by
  have h1 := Nat.mul_le_mul_right qTot hR1
  have h2 := Nat.mul_le_mul_right qTot hAdv
  have h3 : (100 * nIO + 200) * qTot + (106 * nIO + 196) * qTot + 64 * qTot +
      (84 * nIO + 484) * qTot = (290 * nIO + 944) * qTot := by ring
  have h4 : (290 * nIO + 944) * qTot ≤ (1024 * (nIO + 1)) * qTot :=
    Nat.mul_le_mul_right qTot (by omega)
  have h5 : st1 + 32 + 32 + res + 200 + 16 ≤ 1024 * (nIO + 1) := by omega
  have h6 : prim2 * (2 * cmin) + 18 * (2 * cmin) ≤ 600 * (2 * cmin + 2 * cmin) := by
    have := Nat.mul_le_mul_right (2 * cmin) hPrim2; omega
  have h7 : sess2 * qsk ≤ qsk * (84 * (nIO + 1) + 1600) := by
    rw [Nat.mul_comm qsk]; exact Nat.mul_le_mul_right qsk hSess
  cases isModel with
  | true =>
      have hM := hModel rfl; simp only [↓reduceIte]
      clear * - hM hTR2 h1 h2 h3 h4 h5 hOv h6 h7 hSplit; omega
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      clear * - hTR2 h1 h2 h3 h4 h5 hOv h6 h7 hSplit; omega

end Stage1SharedHelpers

section IdBhTransducer

private def idBhWire (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    TransducerWireSpec (BhGA S ℓ) (MPrimGA ℓ Pt + BhGA S ℓ)
      (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Unit Unit Bool Bool where
  cIn := nativeWire (); cAIn := nativeWire ()
  cAOut := nativeWire false; cOut := nativeWire false
  game := (prefixWire S ℓ Pt).game; bridge := unifBridge (MPrimGA ℓ Pt + BhGA S ℓ)

private theorem lawful_bhRange (S : Setup) (ℓ : ℕ) (gq : (BhGA S ℓ).Domain) :
    letI : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
    LawfulBitCodec ((BhGA S ℓ).Range gq) := by
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  rcases gq with (_ | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact NativeCodecsLawful.lawful_keyIndResponse
  all_goals (have := lawful_party; have := lawful_publicKey; have := lawful_identityKey; lawful_codec)

private theorem idBhWire_decR_encode (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (gq : (BhGA S ℓ).Domain) (a : (BhGA S ℓ).Range gq) :
    letI : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
    (idBhWire S ℓ Pt).game.decR gq (BitCodec.encode a) = a := by
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  change decodeOrDefault (OracleRangeCodec.dflt (G := BhGA S ℓ) gq) (BitCodec.encode a) = a
  unfold decodeOrDefault; have hL := lawful_bhRange S ℓ gq a []; rw [List.append_nil] at hL; rw [hL]

private def idBhInitP : RAMProgram 14 := [.const 0 0, .halt 0 0]
private def idBhFinP : RAMProgram 14 := [.const 0 1, .const 1 1, .halt 0 1]
private def idBhBlk1 (w slotWords : ℕ) : RAMProgram 14 :=
  [ .const 0 0, .const 1 1, .const 2 w, .const 3 1, .load 4 0, .const 5 slotWords,
    .store 5 1, .const 6 1, .const 7 0, .const 11 slotWords, .const 12 (2 * slotWords) ]
private def idBhLoop1 : RAMProgram 14 := bitCopyLoopCode (r := 14) 3 4 5 6 0 1 2 7 8 9 10 11
private def idBhBlk2 (slotWords : ℕ) : RAMProgram 14 :=
  [ .copy 7 6, .copy 3 12, .copy 4 13, .const 5 (3 * slotWords), .const 6 0 ]
private def idBhLoop2 : RAMProgram 14 := bitCopyLoopCode (r := 14) 3 4 5 6 0 1 2 7 8 9 10 38
private def idBhHandleP (w slotWords : ℕ) : RAMProgram 14 :=
  idBhBlk1 w slotWords ++ idBhLoop1 ++ [.query 11 6 12 13] ++
    idBhBlk2 slotWords ++ idBhLoop2 ++ [.halt 5 6]
private def idBhPreP (w slotWords : ℕ) : RAMProgram 14 :=
  idBhBlk1 w slotWords ++ idBhLoop1 ++ [.halt 11 6]
private def idBhTransducer (w slotWords nIO nAns : ℕ) : OracleRAMTransducer where
  r := 14; initP := idBhInitP; handleP := idBhHandleP w slotWords; finishP := idBhFinP
  tInit := 4; tStep := 25 * nIO + 25 * nAns + 100; tFin := 8; tStepK := []

private theorem idBhHandleP_length (w slotWords : ℕ) : (idBhHandleP w slotWords).length = 60 := by
  simp [idBhHandleP, idBhBlk1, idBhLoop1, idBhBlk2, idBhLoop2]

private theorem idBhSAR : StreamAppendRegs (r := 14) 3 4 5 6 0 1 2 7 8 9 10 := ⟨by decide, by decide⟩

private def idBhSmall256 : RAMInstr 14 → Bool
  | .const _ v => decide (v < 256)
  | .jump t | .branch _ t => decide (t < 256)
  | .macro _ _ _ _ _ => false
  | _ => true

private theorem idBhInitP_small : idBhInitP.all idBhSmall256 = true := by decide
private theorem idBhFinP_small : idBhFinP.all idBhSmall256 = true := by decide
private theorem idBhLoop1_small : idBhLoop1.all idBhSmall256 = true := by decide
private theorem idBhLoop2_small : idBhLoop2.all idBhSmall256 = true := by decide

private theorem idBhTransducer_relocBits_le {w slotWords nIO nAns : ℕ}
    (hw : w ≤ 192) (hSlot : 4 * slotWords < 2 ^ 192) :
    relocTransducer1BitsTight (idBhTransducer w slotWords nIO nAns) ≤ 500000 := by
  let B : ℕ := 2 ^ 192
  have hB : ∀ {v}, v < B → natFieldBits v ≤ 386 := fun hv => natFieldBits_le_of_lt_pow hv
  have h192 : ∀ {n : ℕ}, n < 256 → n < B := fun hn =>
    lt_of_lt_of_le hn (le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 192)))
  have hR : ∀ r : Fin 14, natFieldBits r.val ≤ 10 := fun r =>
    natFieldBits_le_of_lt_pow (k := 4) (by omega)
  have hInstr : ∀ i : RAMInstr 14,
      (match i with | .const _ v => v < B | .jump t | .branch _ t => t < B
                    | .macro _ _ _ _ _ => False | _ => True) →
      ramInstrBits i ≤ 415 := fun i hi => by
    cases i with
    | «macro» _ _ _ _ _ => exact False.elim hi
    | branch c t => cases c with | eq a b | lt a b => dsimp only [ramInstrBits]; have := hR a; have := hR b; have := hB hi; omega
    | const d v => dsimp only [ramInstrBits]; have := hR d; have := hB hi; omega
    | jump t => dsimp only [ramInstrBits]; have := hB hi; omega
    | copy d s | load d s | store d s | rand d s | halt d s =>
        dsimp only [ramInstrBits]; have := hR d; have := hR s; omega
    | bin _ d a b => dsimp only [ramInstrBits]; have := hR d; have := hR a; have := hR b; omega
    | query a b c d => dsimp only [ramInstrBits]; have := hR a; have := hR b; have := hR c; have := hR d; omega
  have hHaltLe : ∀ {r : ℕ} (pc : ℕ) (xs : List (RAMInstr r)), (advHaltSitesAux pc xs).length ≤ xs.length := by
    intro r pc xs; induction xs generalizing pc with
    | nil => exact le_rfl
    | cons i tl ih => cases i <;> simp only [advHaltSitesAux, List.length_cons] <;> have := ih (pc + 1) <;> omega
  have hPhase : ∀ (p : RAMProgram 14), p.length < 64 →
      (∀ i ∈ p, match i with | .const _ v => v < B | .jump t | .branch _ t => t < B
                             | .macro _ _ _ _ _ => False | _ => True) →
      relocPhaseBitsTight p ≤ 530 + 7196 * p.length := fun p hLen hAll => by
    have hSum : (p.map ramInstrBits).sum ≤ 415 * p.length := by
      induction p with
      | nil => simp
      | cons i tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := hInstr i (hAll i (by simp))
          have := ih (by simp at hLen; omega) (fun x hx => hAll x (by simp [hx]))
          omega
    have hF14 : natFieldBits 14 ≤ 10 := natFieldBits_le_of_lt_pow (k := 4) (by decide)
    have hFLen : natFieldBits p.length ≤ 14 := natFieldBits_le_of_lt_pow (k := 6) hLen
    have hQ := advQuerySitesAux_length_le 0 p; have hH := hHaltLe 0 p
    unfold relocPhaseBitsTight ramProgramBits; omega
  have hOKSmall : ∀ (p : RAMProgram 14), p.all idBhSmall256 = true →
      ∀ i ∈ p, match i with | .const _ v => v < B | .jump t | .branch _ t => t < B
                            | .macro _ _ _ _ _ => False | _ => True := fun p hall i hi => by
    have h := List.all_eq_true.1 hall i hi
    cases i <;> simp only [idBhSmall256, decide_eq_true_eq] at h <;> first | exact True.intro | exact h192 h | cases h
  have hP1 := hPhase idBhInitP (by decide) (hOKSmall idBhInitP idBhInitP_small)
  have hP3 := hPhase idBhFinP (by decide) (hOKSmall idBhFinP idBhFinP_small)
  have hP2 := hPhase (idBhHandleP w slotWords) (by rw [idBhHandleP_length]; decide) (fun i hi => by
    have hSlotB : 4 * slotWords < B := hSlot
    simp only [idBhHandleP, List.mem_append, List.mem_singleton] at hi
    rcases hi with (((((h | h) | rfl) | h) | h) | rfl)
    · simp only [idBhBlk1, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact True.intro | exact h192 (by clear * - hw; omega) |
          exact lt_of_le_of_lt (Nat.le_mul_of_pos_left slotWords (by decide)) hSlotB |
          exact lt_of_le_of_lt (Nat.mul_le_mul_right slotWords (by decide)) hSlotB
    · exact hOKSmall idBhLoop1 idBhLoop1_small i h
    · exact True.intro
    · simp only [idBhBlk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        first | exact True.intro | exact h192 (by decide) |
          exact lt_of_le_of_lt (Nat.mul_le_mul_right slotWords (by decide)) hSlotB
    · exact hOKSmall idBhLoop2 idBhLoop2_small i h
    · exact True.intro)
  rw [idBhHandleP_length] at hP2; unfold relocTransducer1BitsTight idBhTransducer; dsimp only
  have : idBhInitP.length = 2 := rfl; have : idBhFinP.length = 3 := rfl; omega

section IdBhSpecHelpers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem ramExec_halt {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {ptr len : Fin r}
    (hp : p[c.pc]? = some (.halt ptr len))
    (hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hT : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c = pure (some
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len),
        ⟨c.pc, c.data, c.time + 1 + wordsFor w (c.data.regs len), c.queries,
          c.touched ∪ Finset.Ico (c.data.regs ptr)
            (c.data.regs ptr + wordsFor w (c.data.regs len))⟩)) := by
  rw [ramExec_step w p maxTime c (by omega)]; unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hT, hF,
    show c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime by omega, ↓reduceIte, pure_bind]

private theorem wordsFor_one_id {w : ℕ} (hw : 0 < w) : wordsFor w 1 = 1 := by
  unfold wordsFor; simp only [Nat.ne_of_gt hw, ↓reduceIte]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem packBits_singleton_true {w : ℕ} (hw : 0 < w) : packBits w [true] = [1] := by
  unfold packBits; rw [List.length_singleton, wordsFor_one_id hw]
  simp only [packBitsAux,
    List.take_of_length_le (show ([true] : List Bool).length ≤ w by simp; omega)]; rfl

private theorem ramLoad_ok_mem {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w) (hF1 : Fits w bs.length) (hF2 : Fits w ((packBits w bs).length + 1)) :
    let c₀ : RAMCfg r := ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w bs).length + 1)⟩
    ramLoad w snap bs = some c₀ ∧ c₀.data.mem 0 = bs.length ∧
      unpackWords w c₀.data.mem 1 bs.length = bs :=
  ⟨by unfold ramLoad; simp only [hF1, hF2, and_self, ↓reduceIte],
   by dsimp only; rw [writeWords_cons, show 0 + 1 = 1 from rfl,
        writeWords_out _ 1 _ 0 (Or.inl (by omega)), Function.update_self],
   by dsimp only; rw [writeWords_cons]; exact unpackWords_writeWords_packBits hw _ 1 bs⟩

private theorem idBhStraightPhase_spec {w T S_mem : ℕ} {pre : RAMProgram 14} {ptr len : Fin 14}
    {ansW : spec.Domain → ℕ} (hNE : ShortAnsNonemptyAt spec ansW) (hw0 : 0 < w)
    {snap : RAMSnapshot 14} {bs out : List Bool} {post : List Bool → RAMSnapshot 14 → Prop}
    (hF1 : Fits w bs.length) (hF2 : Fits w ((packBits w bs).length + 1)) :
    let c₀ : RAMCfg 14 := ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w bs).length + 1)⟩
    let d₁ := straightData pre c₀.data
    let t₁ := straightTouched pre c₀.data c₀.touched ∪
      Finset.Ico (d₁.regs ptr) (d₁.regs ptr + wordsFor w (d₁.regs len))
    straightOk w pre c₀.data → Fits w (d₁.regs ptr + wordsFor w (d₁.regs len)) →
    pre.length + (1 + wordsFor w (d₁.regs len)) ≤ T →
    unpackWords w d₁.mem (d₁.regs ptr) (d₁.regs len) = out →
    (∀ a ∈ t₁, a < S_mem) → post out ⟨d₁, t₁⟩ →
    evalRAMPhase (spec := spec) w RAMMacros.none (pre ++ [.halt ptr len]) T snap bs =
      pure (out, ⟨d₁, t₁⟩) ∧
    RAMPhaseHaltsStepAt spec w (pre ++ [.halt ptr len]) T 0 S_mem ansW
      (fun s => ∀ a ∈ s, a < S_mem) post snap bs := by
  intro c₀ d₁ t₁ hOk hF hTm hOut hMem hPost
  obtain ⟨hLoad, _, _⟩ := ramLoad_ok_mem (r := 14) (snap := snap) (bs := bs) hw0 hF1 hF2
  have hPPre : ProgAt (pre ++ [.halt ptr len]) 0 pre := fun i hi => by
    rw [Nat.zero_add, List.getElem?_append_left hi]; exact List.getElem?_eq_getElem hi
  have hS := ramExec_straight (spec := spec) (c := c₀) (maxTime := T) hPPre rfl hOk (by dsimp [c₀]; omega)
  rw [Nat.zero_add] at hS
  have hExec := hS.trans (ramExec_halt (spec := spec)
    (by rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl) hF hTm)
  rw [hOut] at hExec
  refine ⟨by unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only; rw [hExec, pure_bind],
    ⟨c₀, hLoad, (np_ramRunHaltsAt_iff spec _ _ _ _ _ _ _ _ _ _).1
      (ramRunHaltsAt_of_supportAnsAt spec hNE (fun hSub hm a ha => hm a (hSub ha)) fun o ho => ?_)⟩⟩
  rw [ramRunWithin_eq_ramExec w _ T T c₀ (by omega), hExec] at ho
  simp only [Link.NativePhaseReloc.supportAnsAt, simulateQ_pure, support_pure,
    Set.mem_singleton_iff] at ho; subst ho
  exact ⟨out, _, rfl, by dsimp only [d₁] at hTm ⊢; omega, le_rfl,
    (Finset.card_le_card fun a ha => Finset.mem_range.mpr (hMem a ha)).trans (by simp), hPost, hMem⟩

private theorem idBhInitP_exec_and_spec {w slotWords : ℕ} (hw : 64 ≤ w) (hSlotPos : 1 ≤ slotWords)
    (ansW : spec.Domain → ℕ) (hNE : ShortAnsNonemptyAt spec ansW) :
    (∃ sn₀, (∀ a ∈ sn₀.touched, a < 4 * slotWords) ∧
      evalRAMPhase (spec := spec) w RAMMacros.none idBhInitP 4 (RAMSnapshot.empty 14) [] =
        pure ([], sn₀)) ∧
    RAMPhaseHaltsStepAt spec w idBhInitP 4 0 (4 * slotWords) ansW
      (fun s => ∀ a ∈ s, a < 4 * slotWords)
      (fun _ sn => ∀ a ∈ sn.touched, a < 4 * slotWords) (RAMSnapshot.empty 14) [] := by
  have hw0 : 0 < w := by omega
  have h2w : 4 < 2 ^ w := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hW0 : wordsFor w 0 = 0 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_eq_of_lt (by omega)
  have hTSub : ∀ a, a ∈ straightTouched [.const 0 0]
      (RAMCfg.data ⟨0, ⟨(RAMSnapshot.empty 14).data.regs,
        writeWords (RAMSnapshot.empty 14).data.mem 0 (0 :: packBits w [])⟩,
        0, 0, (RAMSnapshot.empty 14).touched ∪ Finset.range ((packBits w []).length + 1)⟩)
      ((RAMSnapshot.empty 14).touched ∪ Finset.range ((packBits w []).length + 1)) ∪
      Finset.Ico 0 (0 + wordsFor w 0) → a < 4 * slotWords :=
    fun a ha => by simp [straightTouched, RAMSnapshot.empty, packBits_length hw0, hW0] at ha; omega
  have hS := idBhStraightPhase_spec (spec := spec) (pre := [.const 0 0]) (ptr := 0) (len := 0)
    (T := 4) (S_mem := 4 * slotWords) (snap := RAMSnapshot.empty 14) (bs := []) (out := [])
    (post := fun _ sn => ∀ a ∈ sn.touched, a < 4 * slotWords) hNE hw0
    (by simp [Fits]) (by simp [packBits_length hw0, hW0, Fits]; omega)
    ⟨by unfold Fits; omega, trivial⟩ (by simp [straightData, RAMData.set, hW0, Fits])
    (by simp [straightData, RAMData.set, hW0]) (by simp [straightData, RAMData.set, unpackWords])
    (fun a ha => hTSub a (by simpa [straightData, RAMData.set] using ha))
    (fun a ha => hTSub a (by simpa [straightData, RAMData.set] using ha))
  exact ⟨⟨_, fun a ha => hTSub a (by simpa [straightData, RAMData.set] using ha), hS.1⟩, hS.2⟩

private theorem idBhFinP_exec_and_spec {w slotWords : ℕ} (hw : 64 ≤ w) (hSlotPos : 1 ≤ slotWords)
    (ansW : spec.Domain → ℕ) (hNE : ShortAnsNonemptyAt spec ansW)
    (snap : RAMSnapshot 14) (hSnap : ∀ a ∈ snap.touched, a < 4 * slotWords) (b : Bool) :
    (∃ sn', evalRAMPhase (spec := spec) w RAMMacros.none idBhFinP 8 snap [b] = pure ([b], sn')) ∧
    RAMPhaseHaltsStepAt spec w idBhFinP 8 0 (4 * slotWords) ansW
      (fun s => ∀ a ∈ s, a < 4 * slotWords)
      (fun out _ => ∃ y : Bool, ∃ rem, BitCodec.decode out = some (y, rem)) snap [b] := by
  have hw0 : 0 < w := by omega
  have h2w : 8 < 2 ^ w := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  have hW1 := wordsFor_one_id hw0
  have hF1 : Fits w 1 := by unfold Fits; omega
  have hF2 : Fits w ((packBits w [b]).length + 1) := by
    simp [packBits_length hw0, hW1, Fits]; omega
  have hUnp := (ramLoad_ok_mem (r := 14) (snap := snap) (bs := [b]) hw0 hF1 hF2).2.2
  have hS := idBhStraightPhase_spec (spec := spec) (pre := [.const 0 1, .const 1 1])
    (ptr := 0) (len := 1) (T := 8) (S_mem := 4 * slotWords) (snap := snap) (bs := [b]) (out := [b])
    (post := fun out _ => ∃ y : Bool, ∃ rem, BitCodec.decode out = some (y, rem)) hNE hw0 hF1 hF2
    ⟨hF1, hF1, trivial⟩ (by simp [straightData, RAMData.set, hW1, Fits]; omega)
    (by simp [straightData, RAMData.set, hW1])
    (by simp only [straightData, RAMData.set, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 14) ≠ 1)]
        simpa using hUnp)
    (fun a ha => by
      simp only [straightData, straightTouched, RAMData.set, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 14) ≠ 1), hW1, Finset.mem_union,
        Finset.mem_range, Finset.mem_Ico, packBits_length hw0, List.length_singleton] at ha
      rcases ha with (h | h) | h; exact hSnap a h; omega; omega)
    ⟨b, [], by cases b <;> rfl⟩
  exact ⟨⟨_, hS.1⟩, hS.2⟩

private def idBhLoop2Ge33 : RAMInstr 14 → Bool
  | .query _ _ _ _ => false | .jump t | .branch _ t => decide (33 ≤ t) | _ => true
private theorem idBhLoop2_ge33_ok : idBhLoop2.all idBhLoop2Ge33 = true := by decide
private theorem idBhLoop1_noQ : idBhLoop1.all (fun | .query _ _ _ _ => false | _ => true) = true := by decide

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
private theorem pure_eq_imp {α : Type} {a b : α}
    (h : (pure a : OracleComp spec α) = pure b) : a = b := by
  change PFunctor.FreeM.pure a = PFunctor.FreeM.pure b at h; cases h; rfl

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
private theorem bind_eq_pure {α β : Type} {m : OracleComp spec α} {k : α → OracleComp spec β} {x : β}
    (h : (m >>= k) = pure x) : ∃ a, m = pure a ∧ k a = pure x := by
  cases m with | pure a => exact ⟨a, rfl, h⟩ | queryBind _ _ => cases h

private theorem idBhHandleP_pc_ge33_canon {w slotWords T : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {ansW : spec.Domain → ℕ} :
    ∀ fuel (c : RAMCfg 14), 33 ≤ c.pc →
      ramCanonQueriesWhere spec w qBufOK (idBhHandleP w slotWords) T ansW fuel c
  | 0, _, _ => trivial
  | f + 1, c, hpc => by
      have hOkAt : ∀ {instr : RAMInstr 14}, (idBhHandleP w slotWords)[c.pc]? = some instr →
          idBhLoop2Ge33 instr = true := fun hp => by
        rw [show idBhHandleP w slotWords = (idBhBlk1 w slotWords ++ idBhLoop1 ++ [.query 11 6 12 13]) ++
            (idBhBlk2 slotWords ++ idBhLoop2 ++ [.halt 5 6]) by simp [idBhHandleP, List.append_assoc],
          List.getElem?_append_right (by simp [idBhBlk1, idBhLoop1]; omega)] at hp
        exact List.all_eq_true.1 (by simp [idBhBlk2, idBhLoop2Ge33, idBhLoop2_ge33_ok]) _ (List.mem_of_getElem? hp)
      refine ⟨by cases hp : (idBhHandleP w slotWords)[c.pc]? with
          | none => trivial
          | some i => cases i with | query => have := hOkAt hp; simp [idBhLoop2Ge33] at this | _ => trivial,
        fun st hst => by cases st with
          | fault | halt _ _ => trivial
          | next c' =>
              obtain ⟨i, hp, _, _, hpc'⟩ := ramStepWithin_next_queries hst; have hOk := hOkAt hp
              refine idBhHandleP_pc_ge33_canon f c' ?_
              cases i with
              | jump t => rw [hpc']; simpa [idBhLoop2Ge33] using hOk
              | branch _ t => rcases hpc' with h | h <;> rw [h]; omega; simpa [idBhLoop2Ge33] using hOk
              | _ => rw [hpc']; omega⟩

private theorem idBhHandleP_canon_of_preHalt {w slotWords T : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {ansW : spec.Domain → ℕ} {out : List Bool} {c_halt : RAMCfg 14}
    (hBuf : qBufOK (c_halt.data.regs 6) out) :
    ∀ fuel (c : RAMCfg 14),
      ramRunWithin (spec := spec) w RAMMacros.none (idBhPreP w slotWords) T fuel c =
        pure (some (out, c_halt)) →
      ramCanonQueriesWhere spec w qBufOK (idBhHandleP w slotWords) T ansW fuel c
  | 0, _, h => absurd (pure_eq_imp h) (by simp)
  | f + 1, c, hRun => by
      have hBL : (idBhBlk1 w slotWords ++ idBhLoop1).length = 32 := by simp [idBhBlk1, idBhLoop1]
      have hSp : idBhHandleP w slotWords = (idBhBlk1 w slotWords ++ idBhLoop1) ++
          ([RAMInstr.query 11 6 12 13] ++ idBhBlk2 slotWords ++ idBhLoop2 ++ [.halt 5 6]) := by
        simp [idBhHandleP, List.append_assoc]
      have hSpP : idBhPreP w slotWords = (idBhBlk1 w slotWords ++ idBhLoop1) ++ [.halt 11 6] := by
        simp [idBhPreP, List.append_assoc]
      by_cases h32 : c.pc = 32
      · have hp1 : (idBhPreP w slotWords)[c.pc]? = some (.halt 11 6) := by
          rw [h32, hSpP, List.getElem?_append_right (by omega), hBL]; rfl
        have hp2 : (idBhHandleP w slotWords)[c.pc]? = some (.query 11 6 12 13) := by
          rw [h32, hSp, List.getElem?_append_right (by omega), hBL]; rfl
        unfold ramRunWithin ramStepWithin ramStep at hRun; simp only [hp1, ramInstrPreCost] at hRun
        repeat' (split_ifs at hRun <;> simp only [pure_bind] at hRun)
        · obtain ⟨hOutEq, hCfgEq⟩ := Prod.mk.inj (Option.some.inj (pure_eq_imp hRun))
          refine ⟨by rw [hp2]; intro _; rw [hOutEq, show c.data = c_halt.data by simpa using congrArg RAMCfg.data hCfgEq]; exact hBuf,
            fun st hst => by cases st with
            | fault | halt _ _ => trivial
            | next c' =>
                obtain ⟨_, hp, _, _, hpc'⟩ := ramStepWithin_next_queries hst
                rw [hp2] at hp; cases hp; exact idBhHandleP_pc_ge33_canon f c' (by omega)⟩
        all_goals exact absurd (pure_eq_imp hRun) (by simp)
      · unfold ramRunWithin at hRun; obtain ⟨s, hs, hk⟩ := bind_eq_pure hRun
        have hNF : s ≠ .fault := fun h => by subst h; exact absurd (pure_eq_imp hk) (by simp)
        by_cases hlt : c.pc < 32
        · have hSame : (idBhHandleP w slotWords)[c.pc]? = (idBhPreP w slotWords)[c.pc]? := by
            rw [hSp, hSpP]
            exact (List.getElem?_append_left (by omega)).trans (List.getElem?_append_left (by omega)).symm
          refine ⟨?_, fun st hst => ?_⟩
          · cases hp : (idBhHandleP w slotWords)[c.pc]? with
            | none => trivial
            | some i => cases i with
              | query =>
                  exfalso; rw [hSp, List.getElem?_append_left (by omega)] at hp
                  rcases List.mem_append.1 (List.mem_of_getElem? hp) with h | h
                  · simp [idBhBlk1] at h
                  · have := List.all_eq_true.1 idBhLoop1_noQ _ h; simp at this
              | _ => trivial
          · rw [show ramStepWithin (spec := spec) w RAMMacros.none T (idBhHandleP w slotWords) c = pure s by
              rw [← hs]; unfold ramStepWithin ramStep; rw [hSame]] at hst
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; rw [hst]
            cases s with | fault => exact absurd rfl hNF | halt _ _ => trivial | next c' => exact idBhHandleP_canon_of_preHalt hBuf f c' hk
        · have hp1 : (idBhPreP w slotWords)[c.pc]? = none :=
            List.getElem?_eq_none (by simp [idBhPreP, idBhBlk1, idBhLoop1]; omega)
          unfold ramStepWithin at hs; rw [hp1] at hs; exact absurd (pure_eq_imp hs).symm hNF

end IdBhSpecHelpers

section IdBhHandleSec

variable {Pt : Type} [BitCodec Pt] {S : Setup} {ℓ w slotWords nIO nAns : ℕ}

local notation "spId" => MPrimGA ℓ Pt + BhGA S ℓ
local notation "ansId" =>
  ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
local notation "TId" => 25 * nIO + 25 * nAns + 100

private theorem idBhBitCopy_exec {p : RAMProgram 14} {pc0 srcBase srcLen dstBase i0 : ℕ}
    {pfx : List Bool} {mem0 : ℕ → ℕ} {t0 : Finset ℕ} {c : RAMCfg 14}
    (hw0 : 0 < w) (hSlotFit : 4 * slotWords < 2 ^ w) (hFitIO : Fits w (nIO + nAns + 2))
    (hPL : ProgAt p pc0 (bitCopyLoopCode 3 4 5 6 0 1 2 7 8 9 10 pc0)) (hpc : c.pc = pc0)
    (hRegs : c.data.regs 0 = 0 ∧ c.data.regs 1 = 1 ∧ c.data.regs 2 = w ∧
      c.data.regs 3 = srcBase ∧ c.data.regs 4 = srcLen ∧ c.data.regs 5 = dstBase ∧
      c.data.regs 6 = pfx.length ∧ c.data.regs 7 = i0)
    (hi0 : i0 ≤ srcLen) (hDisj : srcBase + wordsFor w srcLen ≤ dstBase)
    (hDst : dstBase + wordsFor w (pfx.length + (srcLen - i0)) ≤ 4 * slotWords)
    (hFitL : srcLen + pfx.length ≤ nIO + nAns + 2)
    (hMem : c.data.mem = writeWords mem0 dstBase (packBits w pfx))
    (hTSub : c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
      Finset.Ico dstBase (dstBase + wordsFor w (pfx.length + (srcLen - i0))))
    (ht0 : ∀ x ∈ t0, x < 4 * slotWords) (hTm : c.time + 21 * (srcLen - i0) + 1 ≤ TId) :
    ∃ c' : RAMCfg 14, ramExec (spec := spId) w p TId c = ramExec (spec := spId) w p TId c' ∧
      c'.pc = pc0 + 21 ∧ c'.data.regs 6 = pfx.length + (srcLen - i0) ∧
      c'.data.mem = writeWords mem0 dstBase (packBits w (pfx ++ (unpackWords w mem0 srcBase srcLen).drop i0)) ∧
      c'.queries = c.queries ∧ (∀ x ∈ c'.touched, x < 4 * slotWords) ∧
      c'.time ≤ c.time + 21 * (srcLen - i0) + 1 ∧
      ∀ r : Fin 14, r ∉ ([6, 7, 8, 9, 10] : List (Fin 14)) → c'.data.regs r = c.data.regs r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hRegs
  obtain ⟨c', hE, hpc', h6', hM', hQ', hT', hTm', hFr⟩ :=
    bitCopyLoop_exec (spec := spId) (w := w) (maxTime := TId) hw0 idBhSAR hPL
      mem0 c.data.regs t0 i0 pfx (by omega) h0 h1 h2 (Or.inl (by rw [h3, h4, h5]; exact hDisj))
      (by rw [h4]; unfold Fits at hFitIO ⊢; omega) (by rw [h3, h4]; unfold Fits; omega)
      (by rw [h4]; unfold Fits at hFitIO ⊢; omega) (by rw [h5, h4]; unfold Fits; omega)
      (srcLen - i0) i0 c le_rfl (by omega) hpc h7 (by simpa using h6)
      (by simpa [h5] using hMem) (fun _ _ => rfl) (by simpa [h3, h4, h5] using hTSub) hTm
  refine ⟨c', hE, hpc', by simpa [h4] using h6', by simpa [h5, h3, h4] using hM', hQ',
    fun x hx => ?_, hTm', hFr⟩
  have hx' := hT' hx; simp only [h3, h4, h5, Finset.mem_union, Finset.mem_Ico] at hx'
  rcases hx' with (hx0 | hxS) | hxD; exact ht0 x hx0; omega; omega

private theorem idBhHandleP_exec_and_spec
    (hLaw : LawfulBitCodec Pt) (hw : 64 ≤ w) (hSlotPos : 1 ≤ slotWords)
    (hSlotFit : 4 * slotWords < 2 ^ w) (hSlotW : wordsFor w (nIO + nAns + 2) ≤ slotWords)
    (hSlot1 : 1 + wordsFor w nIO ≤ slotWords) (hFitIO : Fits w (nIO + nAns + 2))
    (hAnsLe : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ nAns)
    (hNE_mp : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (snap : RAMSnapshot 14) (hSnap : ∀ a ∈ snap.touched, a < 4 * slotWords)
    (gq : (BhGA S ℓ).Domain) (hLen : (BitCodec.encode gq).length ≤ nIO) :
    letI : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
    (∃ fSn : (BhGA S ℓ).Range gq → RAMSnapshot 14,
      (∀ a, ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq a →
        ∀ x ∈ (fSn a).touched, x < 4 * slotWords) ∧
      simulateQ (restrictAnsAt (spec := spId) ansId)
          (evalRAMPhase (spec := spId) w RAMMacros.none (idBhHandleP w slotWords) TId snap
            (BitCodec.encode gq)) =
        ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spId ansId) (.inr (.inr gq))) :
            OracleComp _ _) >>= fun a =>
          pure (BitCodec.encode (α := (BhGA S ℓ).Range gq) a.1, fSn a.1))) ∧
    RAMPhaseHaltsStepAt spId w (idBhHandleP w slotWords) TId 1 (4 * slotWords) ansId
      (fun s => ∀ a ∈ s, a < 4 * slotWords)
      (fun out sn' => out.length ≤ bhAnsBudgetTight S ℓ gq ∧
        BitCodec.encode (⟨gq, (idBhWire S ℓ Pt).game.decR gq out⟩ : Σ q', (BhGA S ℓ).Range q') =
          BitCodec.encode gq ++ out ∧ ∀ a ∈ sn'.touched, a < 4 * slotWords)
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere spId w
      (fun rawLen bs => ∃ g1q : (BhGA S ℓ).Domain,
        bhQueryKind g1q = bhQueryKind gq ∧ (BitCodec.encode g1q).length ≤ nIO ∧
        rawLen = (BitCodec.encode (.inr g1q : (spId).Domain)).length ∧
        bs = BitCodec.encode (.inr g1q : (spId).Domain))
      (idBhHandleP w slotWords) TId ansId snap (BitCodec.encode gq) := by
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  set qbs := BitCodec.encode gq; have hw0 : 0 < w := by omega
  have hW_q := wordsFor_mono w hLen
  have hW_q1 : wordsFor w (1 + qbs.length) ≤ slotWords := (wordsFor_mono w (by omega)).trans hSlotW
  obtain ⟨hLoad, hMem0, hUnp0⟩ := ramLoad_ok_mem (r := 14) (snap := snap) (bs := qbs) hw0
    (by unfold Fits at hFitIO ⊢; omega) (by rw [packBits_length hw0]; unfold Fits; omega)
  let c₀ : RAMCfg 14 := ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (qbs.length :: packBits w qbs)⟩,
    0, 0, snap.touched ∪ Finset.range ((packBits w qbs).length + 1)⟩
  let c₁ : RAMCfg 14 := ⟨11, straightData (idBhBlk1 w slotWords) c₀.data, 11, 0,
    straightTouched (idBhBlk1 w slotWords) c₀.data c₀.touched⟩
  have hR1 : c₁.data.regs 0 = 0 ∧ c₁.data.regs 1 = 1 ∧ c₁.data.regs 2 = w ∧ c₁.data.regs 3 = 1 ∧
      c₁.data.regs 4 = qbs.length ∧ c₁.data.regs 5 = slotWords ∧ c₁.data.regs 6 = 1 ∧
      c₁.data.regs 7 = 0 := by simp [c₁, idBhBlk1, straightData, RAMData.set]; exact hMem0
  have hLoop1 : ∀ p : RAMProgram 14, ProgAt p 0 (idBhBlk1 w slotWords) → ProgAt p 11 idBhLoop1 →
      ∃ c₂ : RAMCfg 14, ramExec (spec := spId) w p TId c₀ = ramExec (spec := spId) w p TId c₂ ∧
        c₂.pc = 32 ∧ c₂.data.regs 6 = 1 + qbs.length ∧ c₂.data.regs 0 = 0 ∧ c₂.data.regs 1 = 1 ∧
        c₂.data.regs 2 = w ∧ c₂.data.regs 11 = slotWords ∧ c₂.data.regs 12 = 2 * slotWords ∧
        unpackWords w c₂.data.mem (c₂.data.regs 11) (c₂.data.regs 6) =
          BitCodec.encode (.inr gq : (spId).Domain) ∧
        c₂.queries = 0 ∧ (∀ a ∈ c₂.touched, a < 4 * slotWords) ∧
        c₂.time ≤ 21 * qbs.length + 12 := fun p hP1 hPL1 => by
    have hS1 := ramExec_straight (spec := spId) (c := c₀) (maxTime := TId) hP1 rfl
      ⟨by unfold Fits; omega, by unfold Fits; omega, Nat.lt_two_pow_self, by unfold Fits; omega,
       by unfold Fits; omega, by unfold Fits; omega, by unfold Fits; omega, by unfold Fits; omega,
       by unfold Fits; omega, trivial⟩ (by simp [c₀, idBhBlk1])
    have hC1M : c₁.data.mem = writeWords c₀.data.mem slotWords (packBits w [true]) := by
      rw [packBits_singleton_true hw0, writeWords_cons, writeWords_nil]
      simp [c₁, idBhBlk1, straightData, RAMData.set]
    have hC1T : c₁.touched ⊆ c₀.touched ∪ Finset.Ico 1 (1 + wordsFor w qbs.length) ∪
        Finset.Ico slotWords (slotWords + wordsFor w (1 + qbs.length)) := fun a ha => by
      simp only [c₁, idBhBlk1, straightTouched, RAMData.set, Finset.mem_insert, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 14) ≠ 3),
        Function.update_of_ne (by decide : (0 : Fin 14) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 14) ≠ 1)] at ha
      have hW1 : 1 ≤ wordsFor w (1 + qbs.length) :=
        (wordsFor_one_id hw0).symm.le.trans (wordsFor_mono w (by omega))
      simp only [Finset.mem_union, Finset.mem_Ico]
      rcases ha with rfl | rfl | ha
      · exact Or.inr ⟨le_rfl, by omega⟩
      · exact Or.inl (Or.inl (Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))))
      · exact Or.inl (Or.inl ha)
    obtain ⟨c₂, hE2, hpc2, hR6', hM2, hQ2, hT2, hTm2, hFr2⟩ :=
      idBhBitCopy_exec (Pt := Pt) (S := S) (ℓ := ℓ) (mem0 := c₀.data.mem) (t0 := c₀.touched)
        (pfx := [true]) (i0 := 0) hw0 hSlotFit hFitIO hPL1 rfl hR1 (Nat.zero_le _) (by omega)
        (by simp; omega) (by simp; omega) hC1M (by simpa using hC1T) (fun x hx => by
          simp only [c₀, Finset.mem_union, Finset.mem_range, packBits_length hw0] at hx
          rcases hx with h | h; exact hSnap x h; omega) (by dsimp [c₁]; omega)
    have hR6_2 : c₂.data.regs 6 = 1 + qbs.length := by simpa using hR6'
    have hR11_2 : c₂.data.regs 11 = slotWords :=
      (hFr2 11 (by decide)).trans (by simp [c₁, idBhBlk1, straightData, RAMData.set])
    refine ⟨c₂, hS1.trans hE2, hpc2, hR6_2, (hFr2 0 (by decide)).trans hR1.1,
      (hFr2 1 (by decide)).trans hR1.2.1, (hFr2 2 (by decide)).trans hR1.2.2.1, hR11_2,
      (hFr2 12 (by decide)).trans (by simp [c₁, idBhBlk1, straightData, RAMData.set]), by
        rw [hR11_2, hR6_2, hM2, hUnp0, show 1 + qbs.length = (true :: qbs).length by simp; omega]
        exact unpackWords_writeWords_packBits hw0 _ slotWords (true :: qbs), hQ2, hT2,
      by dsimp [c₁] at hTm2; omega⟩
  have hPAll : ProgAt (idBhHandleP w slotWords) 0 (idBhHandleP w slotWords) :=
    fun _ hi => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem hi
  obtain ⟨hP04, hP5⟩ := ProgAt.split_append hPAll; obtain ⟨hP03, hP4⟩ := ProgAt.split_append hP04
  obtain ⟨hP02, hP3⟩ := ProgAt.split_append hP03; obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
  obtain ⟨hP_blk1, hP_loop1⟩ := ProgAt.split_append hP01
  obtain ⟨c₂, hE_c2, hpc2, hR6_2, hR0_2, hR1_2, hR2_2, hR11_2, hR12_2, hUnpQ, hQ2, hT2, hTm2⟩ :=
    hLoop1 (idBhHandleP w slotWords) hP_blk1 (by simpa [idBhBlk1] using hP_loop1)
  have hDecQ : BitCodec.decode (α := (spId).Domain) (unpackWords w c₂.data.mem slotWords (1 + qbs.length)) =
      some (.inr gq, []) := by
    rw [← hR11_2, ← hR6_2, hUnpQ]
    simpa using lawfulBitCodec_sum (lawful_mPrimG_domain ℓ Pt hLaw) (lawful_bhGA_domain S ℓ) (.inr gq) []
  let sig (a : (BhGA S ℓ).Range gq) := BitCodec.encode (⟨.inr gq, a⟩ : Σ q', (spId).Range q')
  have hAnsBounds : ∀ (a : (BhGA S ℓ).Range gq), ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq a →
      sig a = (true :: qbs) ++ BitCodec.encode a ∧ (BitCodec.encode a).length ≤ bhAnsBudgetTight S ℓ gq ∧
      (sig a).length = 1 + qbs.length + (BitCodec.encode a).length ∧
      wordsFor w (sig a).length ≤ slotWords ∧ wordsFor w (BitCodec.encode a).length ≤ slotWords ∧
      Fits w (sig a).length ∧ Fits w (2 * slotWords + (packBits w (sig a)).length) ∧
      c₂.time + 1 + wordsFor w (1 + qbs.length) + (packBits w (sig a)).length ≤
        23 * qbs.length + (BitCodec.encode a).length + 16 := fun a hSh => by
    have hSig : sig a = (true :: qbs) ++ BitCodec.encode a := by
      change true :: BitCodec.encode (⟨gq, a⟩ : Σ q', (BhGA S ℓ).Range q') = _
      rw [bhGA_encode_sigma_eq S ℓ gq a]; rfl
    have hALen : (BitCodec.encode a).length ≤ bhAnsBudgetTight S ℓ gq := by
      unfold ShortAnsAt at hSh; rw [bhGA_encode_sigma_eq S ℓ gq a, List.length_append] at hSh; omega
    have hALenN := hALen.trans (hAnsLe gq)
    have hRL : (sig a).length = 1 + qbs.length + (BitCodec.encode a).length := by
      rw [hSig, List.length_append, List.length_cons]; omega
    have hWSig : wordsFor w (sig a).length ≤ slotWords :=
      (wordsFor_mono w (show (sig a).length ≤ nIO + nAns + 2 by omega)).trans hSlotW
    refine ⟨hSig, hALen, hRL, hWSig, (wordsFor_mono w (by omega)).trans hSlotW,
      by unfold Fits at hFitIO ⊢; omega, by rw [packBits_length hw0]; unfold Fits; omega, ?_⟩
    rw [packBits_length hw0]; have := wordsFor_le_self w (1 + qbs.length)
    have := wordsFor_le_self w (sig a).length; omega
  let mkC3 (a : (BhGA S ℓ).Range gq) : RAMCfg 14 :=
    ⟨33, ⟨Function.update c₂.data.regs 13 (sig a).length, writeWords c₂.data.mem (2 * slotWords) (packBits w (sig a))⟩,
      c₂.time + 1 + wordsFor w (1 + qbs.length) + (packBits w (sig a)).length, 1,
      c₂.touched ∪ Finset.Ico slotWords (slotWords + wordsFor w (1 + qbs.length)) ∪
        Finset.Ico (2 * slotWords) (2 * slotWords + (packBits w (sig a)).length)⟩
  have hPostQ : ∀ (a : (BhGA S ℓ).Range gq), ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq a →
      ∃ c_end : RAMCfg 14, ramExec (spec := spId) w (idBhHandleP w slotWords) TId (mkC3 a) =
          pure (some (BitCodec.encode a, c_end)) ∧
        c_end.time ≤ TId ∧ c_end.queries = 1 ∧ (∀ x ∈ c_end.touched, x < 4 * slotWords) := fun a hSh => by
    obtain ⟨hSig, hALen, hRespLen, hWResp, hWAns, _, _, hTm3⟩ := hAnsBounds a hSh
    have hALenN := hALen.trans (hAnsLe gq); let c₃ := mkC3 a
    have hP3' : ProgAt (idBhHandleP w slotWords) 33 (idBhBlk2 slotWords) := by
      simpa [idBhBlk1, idBhLoop1] using hP3
    have hS2 := ramExec_straight (spec := spId) (w := w) (c := c₃) (maxTime := TId) hP3' rfl
      ⟨by unfold Fits; omega, by unfold Fits; omega, trivial⟩ (by dsimp [c₃, mkC3, idBhBlk2]; omega)
    let c₄ : RAMCfg 14 := ⟨38, straightData (idBhBlk2 slotWords) c₃.data, c₃.time + 5, 1, c₃.touched⟩
    change ramExec w (idBhHandleP w slotWords) TId c₃ = ramExec w (idBhHandleP w slotWords) TId c₄ at hS2
    have hR4 : c₄.data.regs 0 = 0 ∧ c₄.data.regs 1 = 1 ∧ c₄.data.regs 2 = w ∧
        c₄.data.regs 3 = 2 * slotWords ∧ c₄.data.regs 4 = 1 + qbs.length + (BitCodec.encode a).length ∧
        c₄.data.regs 5 = 3 * slotWords ∧ c₄.data.regs 6 = 0 ∧ c₄.data.regs 7 = 1 + qbs.length := by
      simp [c₄, c₃, mkC3, idBhBlk2, straightData, RAMData.set, hR0_2, hR1_2, hR2_2, hR6_2, hR12_2, hRespLen]
    obtain ⟨c₅, hE5, hpc5, hR6_5, hM5, hQ5, hT5, hTm5, hFr5⟩ :=
      idBhBitCopy_exec (Pt := Pt) (S := S) (ℓ := ℓ) (pc0 := 38) (mem0 := c₃.data.mem) (t0 := c₃.touched)
        (pfx := []) (i0 := 1 + qbs.length) hw0 hSlotFit hFitIO
        (by simpa [idBhBlk1, idBhLoop1, idBhBlk2, idBhLoop2] using hP4) rfl hR4 (by omega)
        (by rw [← hRespLen]; omega) (by simp only [List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left]; omega)
        (by simp; omega) (by rw [packBits_nil, writeWords_nil]; rfl)
        (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
        (fun x hx => by
          simp only [c₃, mkC3, Finset.mem_union, Finset.mem_Ico, packBits_length hw0] at hx
          rcases hx with (h | h) | h; exact hT2 x h; omega; omega)
        (by dsimp [c₄, c₃, mkC3]; omega)
    have hBs2 : unpackWords w c₃.data.mem (2 * slotWords) (1 + qbs.length + (BitCodec.encode a).length) =
        (true :: qbs) ++ BitCodec.encode a := by
      rw [← hRespLen, ← hSig]; exact unpackWords_writeWords_packBits hw0 _ (2 * slotWords) _
    have hR5_5 : c₅.data.regs 5 = 3 * slotWords := (hFr5 5 (by decide)).trans hR4.2.2.2.2.2.1
    have hR6_5' : c₅.data.regs 6 = (BitCodec.encode a).length := by simpa using hR6_5
    have hM5' : c₅.data.mem = writeWords c₃.data.mem (3 * slotWords) (packBits w (BitCodec.encode a)) := by
      have hDrop : ((true :: qbs) ++ BitCodec.encode a).drop (1 + qbs.length) = BitCodec.encode a := by
        simpa [Nat.add_comm] using List.drop_left (l₁ := true :: qbs) (l₂ := BitCodec.encode a)
      rwa [hBs2, List.nil_append, hDrop] at hM5
    have hHalt := ramExec_halt (spec := spId) (maxTime := TId) (w := w) (c := c₅) (ptr := 5) (len := 6)
      (by rw [hpc5]; simpa [idBhBlk1, idBhLoop1, idBhBlk2, idBhLoop2] using hP5 0 (by simp))
      (by rw [hR5_5, hR6_5']; unfold Fits; omega)
      (by rw [hR6_5']; have := wordsFor_le_self w (BitCodec.encode a).length; dsimp [c₄, c₃, mkC3] at hTm5 ⊢; omega)
    refine ⟨⟨c₅.pc, c₅.data, c₅.time + 1 + wordsFor w (BitCodec.encode a).length, c₅.queries,
        c₅.touched ∪ Finset.Ico (3 * slotWords) (3 * slotWords + wordsFor w (BitCodec.encode a).length)⟩,
      by rw [hS2, hE5, hHalt, hR5_5, hR6_5', hM5', unpackWords_writeWords_packBits hw0 _ (3 * slotWords) _],
      by dsimp [c₄, c₃, mkC3] at hTm5 ⊢; have := wordsFor_le_self w (BitCodec.encode a).length; omega,
      hQ5, fun x hx => by rcases Finset.mem_union.1 hx with h | h; exact hT5 x h; simp only [Finset.mem_Ico] at h; omega⟩
  have hExecRes : simulateQ (restrictAnsAt (spec := spId) ansId) (ramExec (spec := spId) w (idBhHandleP w slotWords) TId c₀) =
      ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spId ansId) (.inr (.inr gq))) : OracleComp _ _) >>= fun a =>
        pure (some (BitCodec.encode (α := (BhGA S ℓ).Range gq) a.1,
          (hPostQ a.1 ((shortAnsAt_sum_inr_iff _ _ _ _).1 a.2)).choose))) := by
    have hPreQ : c₂.time + (1 + wordsFor w (1 + qbs.length)) ≤ TId := by
      have := wordsFor_le_self w (1 + qbs.length); omega
    have hFitQ : Fits w (slotWords + wordsFor w (1 + qbs.length)) := by unfold Fits; omega
    rw [hE_c2, ramExec_step w (idBhHandleP w slotWords) TId c₂ (by omega)]; unfold ramStepWithin ramStep
    rw [hpc2, show (idBhHandleP w slotWords)[32]? = some (.query 11 6 12 13) by
      simpa [idBhBlk1, idBhLoop1] using hP2 0 (by simp)]
    dsimp only [ramInstrPreCost]
    simp only [hR11_2, hR6_2, hPreQ, hFitQ, hDecQ, ↓reduceIte, bind_assoc, simulateQ_bind]
    change ((Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spId ansId)
        (.inr (.inr gq))) : OracleComp (unifSpec + specAnsAt spId ansId) _)) >>= _) = _
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    refine bind_congr fun a => ?_
    have hSh := (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) gq a.1).1 a.2
    obtain ⟨_, hALen, _, _, _, hFL, hFO, hTm3⟩ := hAnsBounds a.1 hSh
    have hTQ : c₂.time + 1 + wordsFor w (1 + qbs.length) + (packBits w (sig a.1)).length ≤ TId := by
      have := hALen.trans (hAnsLe gq); omega
    simp only [hR12_2, hQ2, Nat.zero_add]
    change simulateQ _ (if Fits w (sig a.1).length ∧ Fits w (2 * slotWords + (packBits w (sig a.1)).length) then _ else _) >>= _ = _
    simp only [hFL, hFO, and_self, ↓reduceIte, simulateQ_pure, pure_bind]
    dsimp only [sig] at hTQ; simp only [hTQ, ↓reduceIte, simulateQ_pure, pure_bind]
    exact (congrArg (simulateQ (restrictAnsAt (spec := spId) ansId)) (hPostQ a.1 hSh).choose_spec.1).trans (simulateQ_pure _ _)
  have hNE_sp := shortAnsNonemptyAt_sum hNE_mp (shortAnsNonemptyAt_bh (S := S) (ℓ := ℓ) (fun _ => le_rfl))
  let fSn : (BhGA S ℓ).Range gq → RAMSnapshot 14 := fun a =>
    letI := Classical.propDecidable
    if h : ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq a then
      let ce := (hPostQ a h).choose; ⟨ce.data, ce.touched⟩
    else RAMSnapshot.empty 14
  refine ⟨⟨fSn, fun a hSh => by simp only [fSn, hSh, ↓reduceDIte]; exact (hPostQ a hSh).choose_spec.2.2.2, ?_⟩, ?_, ?_⟩
  · unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad, simulateQ_bind, hExecRes, bind_assoc]
    exact bind_congr fun a => by
      simp only [pure_bind, simulateQ_pure, fSn,
        (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) gq a.1).1 a.2, ↓reduceDIte]
  · refine ⟨c₀, hLoad, (np_ramRunHaltsAt_iff spId _ _ _ _ _ _ _ _ _ _).1
      (ramRunHaltsAt_of_supportAnsAt spId hNE_sp (fun hSub hm x hx => hm x (hSub hx)) fun o ho => ?_)⟩
    unfold Link.NativePhaseReloc.supportAnsAt at ho
    rw [ramRunWithin_eq_ramExec w (idBhHandleP w slotWords) TId TId c₀ (by omega)] at ho
    change o ∈ support (simulateQ (restrictAnsAt (spec := spId) ansId)
      (ramExec (spec := spId) w (idBhHandleP w slotWords) TId c₀)) at ho
    rw [hExecRes, mem_support_bind_iff] at ho
    obtain ⟨a, _, ho'⟩ := ho; simp only [support_pure, Set.mem_singleton_iff] at ho'; subst ho'
    have hSh := (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) gq a.1).1 a.2
    obtain ⟨_, hTmE, _, hTE⟩ := (hPostQ a.1 hSh).choose_spec
    exact ⟨BitCodec.encode (α := (BhGA S ℓ).Range gq) a.1, _, rfl, hTmE, by omega,
      (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hTE x hx)).trans (by simp),
      ⟨(hAnsBounds a.1 hSh).2.1,
       by rw [idBhWire_decR_encode S ℓ Pt gq a.1, bhGA_encode_sigma_eq S ℓ gq a.1], hTE⟩, hTE⟩
  · intro c₀' hLoad'; rw [hLoad] at hLoad'; cases Option.some.inj hLoad'
    obtain ⟨hPP01, hPPH⟩ := ProgAt.split_append
      (show ProgAt (idBhPreP w slotWords) 0 (idBhPreP w slotWords) from
        fun _ hi => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem hi)
    obtain ⟨hPPre1, hPPreL1⟩ := ProgAt.split_append hPP01
    obtain ⟨c₂p, hEp, hpc2p, hR6p, _, _, _, hR11p, _, hUnpPre, _, _, hTm2p⟩ :=
      hLoop1 (idBhPreP w slotWords) hPPre1 (by simpa [idBhBlk1] using hPPreL1)
    have hHaltP := ramExec_halt (spec := spId) (maxTime := TId) (w := w) (c := c₂p) (ptr := 11) (len := 6)
      (by rw [hpc2p]; simpa [idBhBlk1, idBhLoop1] using hPPH 0 (by simp))
      (by rw [hR11p, hR6p]; unfold Fits; omega)
      (by rw [hR6p]; have := wordsFor_le_self w (1 + qbs.length); omega)
    exact idBhHandleP_canon_of_preHalt
      ⟨gq, rfl, hLen, by change c₂p.data.regs 6 = (true :: qbs).length; rw [hR6p, List.length_cons]; omega, rfl⟩
      TId c₀ (by rw [ramRunWithin_eq_ramExec w (idBhPreP w slotWords) TId TId c₀ (by omega), hEp, hHaltP, hUnpPre])

private theorem idBhHandleP_sim_eq [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) {gq : (BhGA S ℓ).Domain} {α : Type} {F : (BhGA S ℓ).Range gq → α}
    {X : OracleComp (unifSpec + spId) α}
    (hEq : simulateQ (restrictAnsAt (spec := spId) ansId) X =
      ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spId ansId) (.inr (.inr gq))) :
          OracleComp _ _) >>= fun a => pure (F a.1))) :
    simulateQ (restrictAnsPred (spec := BhGA S ℓ) (Pbh w S ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) X) =
      ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred (BhGA S ℓ) (Pbh w S ℓ)) (.inr gq)) :
          OracleComp _ _) >>= fun a => pure (F a.1)) := by
  cases X with
  | pure _ => cases hEq
  | queryBind q mx =>
      rcases q with _ | (_ | gq')
      · cases hEq
      · cases hEq
      · change OracleComp.queryBind (spec := unifSpec + specAnsAt spId ansId) (.inr (.inr gq'))
            (fun a => simulateQ (restrictAnsAt (spec := spId) ansId) (mx a.1)) =
          OracleComp.queryBind (spec := unifSpec + specAnsAt spId ansId) (.inr (.inr gq)) (fun a => pure (F a.1)) at hEq
        injection hEq with hQ hK; injection hQ with hQ; injection hQ with hQ; subst gq'
        have hKe := eq_of_heq hK
        rw [show OracleComp.queryBind (spec := unifSpec + spId) (.inr (.inr gq)) mx =
          liftM (OracleSpec.query (spec := unifSpec + spId) (.inr (.inr gq))) >>= mx from rfl,
          simulateQ_bind, simulateQ_spec_query]; dsimp only [simMPrimAdv]
        change simulateQ (restrictAnsPred (Pbh w S ℓ))
          (liftM (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr gq)) >>= _) = _
        rw [resPred_inr_bind]
        refine bind_congr fun a => ?_
        have hSub : simulateQ (restrictAnsAt (spec := spId) ansId) (mx a.1) = pure (F a.1) :=
          congrFun hKe ⟨a.1, (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) gq a.1).2 a.2.1⟩
        cases hM : mx a.1 with
        | pure _ => rw [hM] at hSub; rw [pure_eq_imp hSub]; simp
        | queryBind q' _ => rw [hM] at hSub; rcases q' with _ | _ <;> cases hSub

private theorem idBhTransducer_evalKernel_eq
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] {qTot : ℕ} {counts : Fin 2 → ℕ}
    (MP : ModelPrimBundle ℓ Pt) (hLaw : LawfulBitCodec Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hw : 64 ≤ w) (hSlotPos : 1 ≤ slotWords) (hSlotFit : 4 * slotWords < 2 ^ w)
    (hSlotW : wordsFor w (nIO + nAns + 2) ≤ slotWords)
    (hSlot1 : 1 + wordsFor w nIO ≤ slotWords) (hFitIO : Fits w (nIO + nAns + 2))
    (hAnsLe : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ nAns)
    (oa : OracleComp (unifSpec + BhGA S ℓ) Bool)
    (hAdvRes : AdvPredBoundedRes (Pbh w S ℓ) bhQueryKind nIO
      (simulateQ (restrictAnsPred (spec := BhGA S ℓ) (Pbh w S ℓ)) oa) qTot counts) :
    eqOnAnsPred (spec := BhGA S ℓ) (Pbh w S ℓ) oa
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        ((idBhTransducer w slotWords nIO nAns).evalKernel w RAMMacros.none (idBhWire S ℓ Pt) (fun _ => oa) () qTot)) := by
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  let resP := fun {α : Type} (c : OracleComp (unifSpec + BhGA S ℓ) α) =>
    simulateQ (restrictAnsPred (spec := BhGA S ℓ) (Pbh w S ℓ)) c
  let sim := fun {α : Type} (c : OracleComp (unifSpec + spId) α) =>
    resP (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) c)
  have hNE_mp := shortAnsNonemptyAt_mprim hPtLe MP hP hSpqr
  have hNE_sp := shortAnsNonemptyAt_sum hNE_mp (shortAnsNonemptyAt_bh (S := S) (ℓ := ℓ) (fun _ => le_rfl))
  obtain ⟨sn₀, hSn₀, hInit⟩ := (idBhInitP_exec_and_spec (spec := spId) hw hSlotPos ansId hNE_sp).1
  have hLoop : ∀ (X : OracleComp (unifSpec + BhGA S ℓ) Bool) (q : ℕ) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot 14), (∀ a ∈ snap.touched, a < 4 * slotWords) →
      AdvPredBoundedRes (Pbh w S ℓ) bhQueryKind nIO (resP X) q rem →
      sim (runRAMHandleLoop (W_chal := spId) w RAMMacros.none (idBhHandleP w slotWords)
            (fun _ => TId) (idBhWire S ℓ Pt).game (idBhWire S ℓ Pt).cAOut X q snap >>= fun p =>
          evalRAMPhase (spec := spId) w RAMMacros.none idBhFinP 8 p.2 [p.1] >>= fun q =>
            pure (decodeOrDefault false q.1)) = resP X := fun X => by
    induction X using OracleComp.inductionOn with
    | pure b =>
        intro _ _ snap hSn _
        obtain ⟨_, hF⟩ := (idBhFinP_exec_and_spec (spec := spId) hw hSlotPos ansId hNE_sp snap hSn b).1
        change sim (evalRAMPhase (spec := spId) w RAMMacros.none idBhFinP 8 snap [b] >>= _) = pure b
        rw [hF, pure_bind]; simp only [sim, resP, simulateQ_pure]; cases b <;> rfl
    | query_bind t mx ih =>
        intro q rem snap hSn hAdv'; rcases t with u | gq
        · dsimp only [resP] at hAdv' ⊢; rw [resPred_inl_bind] at hAdv' ⊢
          simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, sim, resP, simulateQ_bind]
          exact bind_congr fun r => by simpa only [runRAMHandleLoop, sim, resP, simulateQ_bind, bind_assoc] using ih r q rem snap hSn (hAdv' r)
        · dsimp only [resP] at hAdv' ⊢; rw [resPred_inr_bind] at hAdv' ⊢; obtain ⟨_, hLen, _, hCont⟩ := hAdv'
          cases q with
          | zero => omega
          | succ q' =>
              obtain ⟨⟨fSn, hFSn, hEqRes⟩, _, _⟩ := idBhHandleP_exec_and_spec (Pt := Pt) hLaw hw hSlotPos
                hSlotFit hSlotW hSlot1 hFitIO hAnsLe hNE_mp snap hSn gq hLen
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, sim, resP, simulateQ_bind]
              rw [show (idBhWire S ℓ Pt).game.encQ gq = BitCodec.encode gq from rfl,
                idBhHandleP_sim_eq (w := w) MP (F := fun a => (BitCodec.encode a, fSn a)) hEqRes, bind_assoc]
              exact bind_congr fun a => by
                rw [pure_bind]; dsimp only; rw [idBhWire_decR_encode S ℓ Pt gq a.1]
                simpa only [runRAMHandleLoop, sim, resP, simulateQ_bind, bind_assoc] using ih a.1 q' _ (fSn a.1) (hFSn a.1 a.2.1) (hCont a)
  unfold eqOnAnsPred OracleRAMTransducer.evalKernel idBhTransducer; dsimp only [stepFuel, List.foldl]
  change resP oa = sim (evalRAMPhase (spec := spId) w RAMMacros.none idBhInitP 4 (RAMSnapshot.empty 14) [] >>= _)
  rw [hInit, pure_bind]; exact (hLoop oa qTot counts sn₀ hSn₀ hAdvRes).symm

end IdBhHandleSec

end IdBhTransducer

section FlatModelInst

/-- **Unconditional Flat Model → Session Leaf Theorem (`model_sessLeafMPrimBoundFlat_tight33_closed`):**
for every `(T_A, D_A)`-bounded native word-RAM multi-session model adversary (`2 * 2 ^ (w - 4)`),
closes every Session leaf `k < qStart` at `ramLinkFactor * D_A + 2 ^ 33`, `modelTimeSess`, and
`modelSessMPrimCap` via the unified `FlatSessionPrologueCli` (`r1InHi3 := true`) engine with the
stateless `idBhTransducer` adapter. -/
theorem model_sessLeafMPrimBoundFlat_tight33_closed {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hSG : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n)
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w (ramLinkFactor * D_A))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hBhRAM : GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) w n (modelGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A B_A)
    (k : ℕ) (hk : k < qStart) (flip : Bool) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let T_sess := modelTimeSess S ℓ qep b qStart qs T_A n
    let D_sessH := ramLinkFactor * D_A + 2 ^ 33; let cSess := modelSessMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
    let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ => (Re.prefixRed k).eval2 o.2 flip qTot false
    ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
      (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
      𝒟[oa_dsl >>= fun o =>
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
            3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_dsl o)].boolBias ≤
        𝒟[oa_ram >>= fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_ram o)].boolBias ∧
      (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
      SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T_sess D_sessH (qs k) cSess)
        (fun y => Session.DslMaps.dslMaps (qs k)
          (v1SessionRedsHaltedClamped ℓ C K y.1.1 y.1.2.1 Dh encPt encT decT 0 qep (qs k))) A_sm_ram := by
  intro qDR qInst qTot MP T_sess D_sessH cSess Re oa_dsl A_sm_dsl
  obtain ⟨kPt, hkPt512, hPtEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt512
  have hℓ := hSG.plain_bound; have hw0 := pos_of_ramWordWindow hWin
  let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
  let counts := bhKindCounts b qStart qDR; let c_min := modelStepCostMin S ℓ qep b qStart qs
  let T_ki := modelTimeKi S ℓ qep b qStart qs T_A n
  have hqk_le_qInst : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hnLeIO := n_le_sessionIOBound ℓ qep n
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hChMaxLeAns : 18 * ℓ + 2 ^ 26 ≤ nAns := by dsimp [nAns]; unfold sessionGameAnsBound sessionAnsSlack; omega
  obtain ⟨⟨Sp_A, r_A0, p_A0, dOut, hBitsA0, hRunA0⟩, hAllFitA⟩ := hBhRAM
  obtain ⟨hHaltsA0, hCanonA0, hEqA0⟩ := hRunA0 () (by simp [BitCodec.encode])
  have hFitIO : AllGameQueriesFit nIO B_A := allGameQueriesFit_mono hnLeIO B_A hAllFitA
  have hAdvA := advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBh hFitIO
  obtain ⟨hBitsA_le, hLenA_le, hrA_imm, hHaltsA', hCanonA', hEqA', hAdvKind, hASitesFit, hDispA⟩ :=
    flatInst_compressAdv (kindOf := bhQueryKind) (counts := counts) hWin hFitsDA hBitsA0
      hHaltsA0 hCanonA0 hEqA0 fun ki => isQueryBoundP_mono_pred (hAdvA.2.1 ki)
        (fun q hq => by rcases q with _ | _; simp at hq; exact hq) le_rfl
  let p_A := compressRAMProgram p_A0
  have hTki := modelTimeKi_le_comp_part S ℓ qep b qStart qs T_A n
  have hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO := by
    refine ramWidthOK_mono ?_ le_rfl hW
    unfold modelAddrBudget sessionTimeH; dsimp [T_ki, qDR, qInst, qTot, nIO] at hTki ⊢; omega
  obtain ⟨B⟩ := flatPrefixBundle_build S ℓ hLaw ⟨kPt, hkPt512, hPtEq⟩ hS P C K qep decT encT Dh encPt
    δ_dh hP hSpqr hSG b qStart qs hq32 k hk w n (modelAddrBudget S ℓ qep b qStart qs T_A n) T_ki flip
    hWin hnMin hW (modelRAMWidthOK_comp_nIO_of_addrBudget hW) hW_chain fun W_R_exec T_split hSl => by
      have h1 : 12 * W_R_exec ≤ T_ki := by dsimp [T_ki]; unfold modelTimeKi; dsimp [c_min, qTot, qDR, nIO] at hSl ⊢; omega
      unfold modelAddrBudget; dsimp [T_ki, qDR, qInst, qTot, nIO] at h1 hTki ⊢; clear * - h1 hTki; omega
  let sW := sessionChainSlotWords w ℓ (qs k) nIO
  let R₁ := idBhTransducer w sW nIO nAns; let Rw := wrapHaltCap2 ℓ B.R
  let T_R1_tot := (25 * nIO + 25 * nAns + 100) * qTot + 16
  let T_R2_tot := B.T_split + 16 * (counts 0 + counts 1 + 1)
  have hSlotG1 := B.hBuf (nIO + nAns + 2) (by clear * - hnAnsLeIO hnIO_ge_28; omega)
  have hSlotSess := B.hBuf (nIO + nAns + 1) (by clear * - hnAnsLeIO hnIO_ge_28; omega)
  have hSlotPos : 1 ≤ sW :=
    (show 1 ≤ wordsFor w 768 by unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0).trans
      (B.hBuf 768 (by clear * - hnIO_ge_28; omega)).1
  have hSlotFit : 4 * sW < 2 ^ w := by
    have h1 := B.G_geom.hSlot_fit; have h2 := B.G_geom.pow_eq; have h3 := B.G_geom.bank_ge_four
    dsimp only [sW, nIO] at h1 ⊢; clear * - h1 h2 h3; omega
  have hSlot1 : 1 + wordsFor w nIO ≤ sW := by
    have h1 : 1 + wordsFor w nIO ≤ wordsFor w (nIO + w) := by
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      rw [show nIO + w + w - 1 = (nIO + w - 1) + w by omega, Nat.add_div_right _ hw0]; omega
    exact h1.trans ((wordsFor_mono w (by have := hWin.2; clear * - hnIO_ge_28 hChMaxLeAns this; omega)).trans hSlotG1.1)
  have hFitBuf : Fits w (nIO + nAns + 2) := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotG1.2.1)
  have hAnsTightLe := bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n
  have hNE_mp := shortAnsNonemptyAt_mprim hPtLe MP hP hSpqr
  have hNE_sp := shortAnsNonemptyAt_sum hNE_mp (shortAnsNonemptyAt_bh (S := S) (ℓ := ℓ) (fun _ => le_rfl))
  let InvR1 : ℕ → (Fin 2 → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin 2 → ℕ) → RAMSnapshot 14 → Prop :=
    fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ =>
      (∀ a ∈ snap₁.touched, a < 4 * sW) ∧ (∀ ki : Fin 2, rem₀ ki ≤ rem₁ ki) ∧
      qP1 = 0 ∧ wP1 = 0 ∧ fuelA ≤ qG1 ∧ fuelA * (25 * nIO + 25 * nAns + 100) + 8 ≤ tR1
  have hR1Mem : ∀ s : Finset ℕ, (∀ a ∈ s, a < 4 * sW) → ∀ a ∈ s, a < flatCliR1Sz w sW true :=
    fun _ hs a ha => lt_of_lt_of_le (hs a ha) (by dsimp only [flatCliR1Sz]; clear * -; omega)
  have hR1r : R₁.r ≤ 256 := by dsimp only [R₁, idBhTransducer]; decide
  let mkZeroFlat := fun {T : ℕ} {p0 : RAMProgram 14} {snap : RAMSnapshot 14} {bs : List Bool}
      {post₀ : List Bool → RAMSnapshot 14 → Prop} {postF : List Bool → RAMSnapshot 14 → ℕ → ℕ → ℕ → ℕ → Prop}
      (hS : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w p0 T 0 (4 * sW)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) (fun s => ∀ a ∈ s, a < 4 * sW) post₀ snap bs)
      (hP : ∀ o sn tU qG, tU ≤ T → qG ≤ 0 → post₀ o sn → postF o sn tU 0 qG 0) =>
    let hC := ramPhaseCanonQueriesWhere_of_zeroQ (fun _ _ => False) hS
    (⟨ramPhaseHaltsFlat_of_stepAt_inrOnly_at (Nat.zero_le _) hR1Mem (fun _ _ hF => False.elim hF) hP hS hC,
      ramPhaseCanonQueriesWhere_mono (fun _ _ hF => False.elim hF) hC⟩ :
      flatR1PhaseOK (Pt := Pt) S ℓ w nIO (flatCliR1Sz w sW true) 14 (fun _ => False) p0 T postF snap bs)
  have hSpec := B.mkCliSpecAt (G₀ := BhGA S ℓ) (p_A := p_A) (dOut := dOut) (T_A := T_A) (Sp_A := Sp_A)
    (n_A := nIO) (T_R1_tot := T_R1_tot) (ans_A := modelGameAnsBudget S ℓ qep) (kindOf0 := bhQueryKind)
    (R₁ := R₁) hR1r (ws₁ := idBhWire S ℓ Pt) (InvR1 := InvR1) (r1InHi3 := true)
    hLaw hPtLe hP hSpqr hℓ hWin ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    (lawful_bhGA_domain S ℓ) (bhGA_encode_pos S ℓ) hHaltsA'
    (ramPhaseCanonQueriesWhere_mono (fun _ _ h => ⟨h.1.trans hnLeIO, h.2⟩) hCanonA') hAdvKind
    (modelGameAnsBudget_le_sessionGameAnsBound S ℓ qep n) hSlotSess.1
    (lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotSess.2.1))
    (by dsimp only [flatCliR1Sz, sW, nIO] at hSlot1 ⊢; clear * - hSlot1; omega) hASitesFit
    (B.hPhaseSitesFit R₁.initP (by dsimp [R₁, idBhTransducer, idBhInitP]; omega))
    (B.hPhaseSitesFit R₁.handleP (by dsimp [R₁, idBhTransducer]; rw [idBhHandleP_length]; omega))
    (B.hPhaseSitesFit R₁.finishP (by dsimp [R₁, idBhTransducer, idBhFinP]; omega))
    (fun _ _ _ _ _ _ _ _ h => h.2.2.1.le)
    (mkZeroFlat (idBhInitP_exec_and_spec (spec := MPrimGA ℓ Pt + BhGA S ℓ) hWin.1 hSlotPos
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) hNE_sp).2
      fun _ _ tU qG htU hqG hSn => by
        dsimp only [R₁, idBhTransducer, T_R1_tot] at htU ⊢
        refine ⟨by clear * - htU; omega, le_rfl, by omega, hqG, le_rfl, fun _ hDec => ?_⟩
        have hq0 : qG = 0 := Nat.eq_zero_of_le_zero hqG; subst hq0; rw [remDecN_zero_eq hDec]
        exact ⟨hSn, fun _ => le_rfl, rfl, rfl, le_rfl, by rw [Nat.mul_comm qTot]; clear * - htU; omega⟩)
    (fun _ _ _ _ _ _ _ _ g0q hInv hPos _ _ hk₁ => by subst hk₁; have := hInv.2.1 (bhQueryKind g0q); omega)
    (fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hInv _ hLen => by
      rcases hInv with ⟨hSn1, hRemLe, hqP1, hwP1, hQG1, hTR1⟩; subst hqP1 hwP1
      obtain ⟨_, hSH, hCH⟩ := idBhHandleP_exec_and_spec (Pt := Pt) hLaw hWin.1 hSlotPos hSlotFit
        hSlotG1.1 hSlot1 hFitBuf hAnsTightLe hNE_mp snap₁ hSn1 g0q hLen
      refine ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly_at (by dsimp [R₁, idBhTransducer, stepFuel]; omega)
        hR1Mem (fun _ _ ⟨g1q, _, _, _, hEq⟩ => ⟨g1q, hEq⟩)
        (fun out sn' tU qG htU hqG ⟨hOutLen, hEnc, hSn'⟩ => by
          dsimp only [R₁, idBhTransducer, stepFuel] at htU ⊢
          have hTR1' : fuelA * (25 * nIO + 25 * nAns + 100) + (25 * nIO + 25 * nAns + 100) + 8 ≤ tR1 := by
            rw [Nat.succ_mul] at hTR1; exact hTR1
          exact ⟨by clear * - htU hTR1'; omega, le_rfl, by clear * - hqG hQG1; omega, hqG, le_rfl,
            hOutLen.trans (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep g0q), hEnc, fun rem₁' hDec =>
              ⟨hSn', remDecN_update_le hqG hRemLe hDec, rfl, rfl, by clear * - hqG hQG1; omega,
                by clear * - htU hTR1'; omega⟩⟩) hSH hCH,
        ramPhaseCanonQueriesWhere_mono (fun _ _ h => Or.inr h) hCH⟩)
    (fun fuelA rem₀ tR1 qP1 _ wP1 _ snap₁ b₁ hInv => by
      rcases hInv with ⟨hSn1, _, hqP1, hwP1, _, hTR1⟩; subst hqP1 hwP1
      exact mkZeroFlat (idBhFinP_exec_and_spec (spec := MPrimGA ℓ Pt + BhGA S ℓ) hWin.1 hSlotPos
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) hNE_sp snap₁ hSn1 b₁).2
        fun _ _ tU qG htU hqG hDec => by
          dsimp only [R₁, idBhTransducer] at htU ⊢
          exact ⟨by clear * - htU hTR1; omega, le_rfl, by omega, hqG, le_rfl, hDec⟩)
  have hDA_lt192 : D_A < 2 ^ 192 := lt_of_lt_of_le (by unfold Fits ramLinkFactor at hFitsDA; omega)
    (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨hCodeLen, hTR2_le, hSt1Fix, hR1Step, hAdvStep, hResOv, hPrimStep2, hSessStep⟩ :=
    flatCli_codeLen_and_stepBounds (ℓ := ℓ) (qep := qep) (n := n) (n_A := nIO) (T_split := B.T_split)
      (b := b) (qStart := qStart) (qs := qs) (R₁ := R₁) (R := B.R)
      hWin hDA_lt192 le_rfl hLenA_le hDispA (by dsimp [R₁, idBhTransducer, idBhInitP]; omega)
      (by dsimp [R₁, idBhTransducer]; rw [idBhHandleP_length]; omega)
      (by dsimp [R₁, idBhTransducer, idBhFinP]; omega) B.hRwLenSum
  have hTR1_le : 2 * T_R1_tot ≤ (100 * nIO + 200) * qTot + 32 := by
    have hMul := Nat.mul_le_mul_right qTot (show 2 * (25 * nIO + 25 * nAns + 100) ≤ 100 * nIO + 200 by omega)
    have hEq : 2 * T_R1_tot = 2 * (25 * nIO + 25 * nAns + 100) * qTot + 32 := by dsimp [T_R1_tot]; ring
    clear * - hMul hEq; omega
  have hTimeBudget :
      flatCliTotalTime w 58 512 T_A qTot T_R1_tot 0 qTot 0 T_R2_tot (2 * c_min) (qs k) B.W_R_exec
        nIO nAns nIO nAns (18 * ℓ + 2 ^ 26) nIO nAns true p_A R₁ Rw + 18 * (0 + 2 * c_min) + 16 ≤
        T_ki + qs k * (84 * (nIO + 1) + 1600) + 1000 := by
    unfold flatCliTotalTime flatCliRemTime; simp only [Nat.mul_zero]
    dsimp only [T_ki]; unfold modelTimeKi
    exact nat_flatTime_le true (c1 := 0) hnIO_ge_28 hTR2_le hSt1Fix hR1Step hAdvStep hResOv
      hPrimStep2 hSessStep (by unfold linkOverhead; ring) B.hSplitSlack (fun _ => hTR1_le)
  let E := flatCliSession_baseEnv_on_at MP hLaw kPt hkPt512 hPtEq hP hSpqr hWin hℓ
    hqk_le_qInst (hq32 k hk) hnMin hW_chain B.G_geom p_A dOut bhQueryKind counts R₁ hR1r
    (idBhWire S ℓ Pt) bhQueryKind counts (fun _ => False) (fun _ => 1)
    (fun g0q k₁ => k₁ = bhQueryKind g0q) (fun _ => False) Rw B.hRwr (prefixWire S ℓ Pt)
    (bhIdKeyOf [], bhIdKeyOf [], 0) flip true (fun _ => rfl)
    hSpec hrA_imm hCodeLen hBitsA_le
    (idBhTransducer_relocBits_le hWin.2 (lt_of_lt_of_le hSlotFit (Nat.pow_le_pow_right (by decide) hWin.2)))
    B.hRwReloc (c_pref := 2 * modelAdvKMPrimCap S ℓ qep b qStart qs)
    (by have hMin : c_min ≤ modelAdvKMPrimCap S ℓ qep b qStart qs := Nat.min_le_left _ _; omega)
    (by dsimp [T_ki]; unfold modelTimeKi; dsimp [c_min]; omega) hTimeBudget
  let B_eval := evalOracleRAM (spec := BhGA S ℓ) w RAMMacros.none p_A dOut T_A ()
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  have hEqAEval : eqOnAnsPred (spec := BhG S ℓ) (Pbh w S ℓ) B_A B_eval :=
    eqOnAnsPred_of_eqOnAnsAt (fun q a h => by
      have := bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep q; have hSh := h.1
      unfold ShortAnsAt at hSh ⊢; omega) hEqA'.symm
  have hAdvRes_A := advPredBoundedRes_of_counts (Pbh w S ℓ) bhQueryKind nIO B_A qTot counts
    (isQueryBoundP_mono_pred hAdvA.1 (fun q hq => by rcases q with _ | _ <;> exact hq) le_rfl)
    (fun ki => isQueryBoundP_mono_pred (hAdvA.2.1 ki) (fun q hq => by rcases q with _ | _ <;> exact hq) le_rfl) hFitIO
  have hDeqARaw := deqOnAnsPred.of_eqOnAnsPred (hEqAEval.trans
    (idBhTransducer_evalKernel_eq MP hLaw hPtLe hP hSpqr hWin.1 hSlotPos hSlotFit hSlotG1.1 hSlot1
      hFitBuf hAnsTightLe B_eval (by rw [← hEqAEval]; exact hAdvRes_A)))
  exact ⟨_, _, _, B.close_sessMix hLaw ⟨kPt, hkPt512, hPtEq⟩ hP hSpqr hSG hk (hq32 k hk)
    D_sessH cSess hWin hnMin B_A _ hBh hFitIO hDeqARaw _ _ E
    (by have hG : flatCliProlSubGlue ≤ 600000 := by decide
        change ramLinkFactor * D_A + 2 * 500000 + 1500000000 + flatCliProlSubGlue + 5820000000 + 5690000 ≤
          ramLinkFactor * D_A + 2 ^ 33; clear * - hG; omega)
    (by dsimp [cSess, qDR, qInst]; unfold modelSessMPrimCap; dsimp)
    (fun hNoAb hSessQB => flatCliSession_honest_coupling_pred_at (r1InHi3 := true) MP hPtLe hP hSpqr
      hSpec (SessHonestAns ℓ) (sessHonestAns_imp_short S) hNoAb hSessQB)⟩

end FlatModelInst

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
