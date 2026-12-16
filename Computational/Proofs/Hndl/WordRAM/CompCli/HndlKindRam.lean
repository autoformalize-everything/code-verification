/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import KeyInd1KeyHndlAdvantage, bhHndlKindRedWithSessionTracked, guardPostCorrCli appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlKeyIndAnsBudget appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import KeyIndHndlMPrimRAMWithinWords, KeyIndHndlMPrimRAMWithin, InSecKeyInd1KeyHndlMPrim appear in public signatures
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import kemFailCoreTracker appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt appears in public signatures

import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRamExec
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrap
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue
import Computational.Proofs.WordRAM.Form1.FlatLink.GenericStage
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap

/-!
# Flat Bank-`0..3` HNDL Handshake (`bhHndlKindRedWithSessionTracked`) Word-RAM Linker (`HndlKindRam`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only, read-only reuse of existing `WordRAM/`).

Links `A` (Bank 0) + `hndlHop1Transducer` (Bank 1, `MPrimGA`-free, `.revealDhSecrets`-enabled,
`SM.corr`-stripped, `relocTransducer1BitsTight ≤ 129_000_000`) + `hndlKindWrapTransducer`
(Bank 2, `.revealDhSecrets`-forwarding, `relocTransducer1BitsTight ≤ 341_000_000`) via
`HndlKindRamExec.{hndlProg_safe, hndlProg_obs_deq}` into a single flat native Word-RAM
`BoundedAdv (KeyIndAdversary S) b_ki`:
- **`flatLink_cli_hndl_keyInd_raw`**: produces `(T_exec, c_exec, W_exec, advK_ram)` with
  * exact raw advice cap **`512 * D_A + 470_200_000`** bits and clean power-of-2 cap
    **`ramLinkFactor * D_A + 2 ^ 29`** (`64 MiB`, adversary exponent **1**),
  * split-aware time slack `T_exec + 64 * c_exec + 12 * W_exec ≤ cliTimeKi S ℓ qep b qStart qs T_A n_h`,
  * `KeyIndHndlMPrimRAMWithinWords` + `KeyIndHndlMPrimRAMWithin`,
  * `deqOnAnsAt (hndlKeyIndAnsBudget S b_ki)` and exact `KeyInd1KeyHndlAdvantage` equality to
    `bhHndlKindRedWithSessionTracked (kemFailCoreTracker ...) P realPEParams.C realPEParams.Q.K qep ... B_A`,
  * `InSecKeyInd1KeyHndlMPrim` upper bounds at both raw and `2 ^ 29` caps!
- **`flatLink_cli_hndl_keyInd`**: clean headline corollary bounding `KeyInd1KeyHndlAdvantage` by
  `InSecKeyInd1KeyHndlMPrim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRam

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAns
  OracleRAMTransducer RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec ansBudgetSum decodeOrDefault
  eqOnAnsAt evalOracleRAM evalRAMPhase ramLinkFactor ramLoad ramProgramBits ramRunHaltsAt ramTime
  restrictAnsAt runRAMHandleLoop stepFuel wordsFor)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (GhostState)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  KeyIndResponse QueryBounded QueryBudget Setup isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndRoQuery isKeyIndSendQuery keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc keyIndReductionBudget
  modelPrims)
open CryptoVerification.E2E.RAM (BhG adapterWire bhGame kindWire)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliAddrBudget cliAdvKMPrimCap cliModelPrimsA cliTimeKi cliWireMin modelAdvKMPrimCap
  modelStepCostMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (HaltedTargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.Hndl.CompCli.Defs (KeyInd1KeyHndlAdvantage
  bhHndlKindRedWithSessionTracked guardPostCorrCli guardPostCorrCliStep)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (
  cliGameAdversaryPerInstanceBounded_guardPostCorrCli)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base (hndlHop1BaseResidual)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget
  hndlBhAnsBudget_le_sessionGameAnsBound hndlBhGoodAns hndlCliWireBound hndlHop1StepMax
  hndlHop1Transducer hndlHop1_flatStage1_bundle hndlKeyIndAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (HndlKindChainWithin
  HndlKindLoopWithin HndlKindObsChain HndlKindObsLoop InSecKeyInd1KeyHndlMPrim
  KeyIndHndlMPrimRAMWithin KeyIndHndlMPrimRAMWithinWords hndlKeyIndAnsBudgetWords
  hndlKeyIndAnsBudgetWords_le_hndlKeyIndAnsChal hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal
  hndlKeyIndAnsChal hndlWrapKindRed hndlWrapKindRed_redsHalted_adv_eq_tracked
  hndlWrapKindRed_redsHalted_queryBounded keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt
  le_inSecKeyInd1KeyHndlMPrim)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRamExec (HndlFB3AStage1Spec HndlProgEnv
  hndlKindLoopWithin_finish_spec hndlProg_obs_deq hndlProg_safe
  hndlRamMPrimCountAt_to_modelAdvKLink hndlStage1OnlyBhQBufOK)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes (hndlKindRes17)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrap (hndlKindWrapTransducer_bundle)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase (hndlKindWrapTransducer)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_eq
  encode_option_none_len modelPrims_spqrOutBounded mprim_shortAnsAt shortAns_modelDrSigma_iff
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_model_of_addrBudget
  lawful_x25519Pt realSessionGroupAndKemOK x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (allBhKiQueriesFit_cliDslBA_hop1
  lawful_bhCliGA_domain)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allQ_query_bind_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight deqOnAnsAt
  deqOnAnsAt_stateT_of_deqOnAnsPred deqOnAnsPred eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed (kindP6Obligations_spec17)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflAllQ_bind_drop
  aflAllQ_restrictAnsAt aflIsQueryBoundP_bind_drop aflIsQueryBoundP_min
  aflIsQueryBoundP_mono_pred aflIsQueryBoundP_of_eq aflIsQueryBoundP_of_ramMPrimCountAt
  aflIsQueryBoundP_restrictAnsAt_inr aflPost_of_some_mem_support_ramExec
  aflSimulateQ_restrictAnsPred_liftM_probComp)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort (FB3ACapsFiveOK
  fb3aSafeFrom_to_phase_certs fb3aTimeSlack_le_cliTimeKi)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps (queryBounded_and_fit_prog)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams kiSubCls)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv (fb3aDecOptBool
  fb3aEvalOracleRAM_eq_map_ramExec fb3aRamLoad_unit_empty fb3aRunRAMHandleLoop_pure
  fb3aRunRAMHandleLoop_query_inl fb3aRunRAMHandleLoop_query_inr_succ fb3aStepGlueA)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (fb3aObsLiftImpl
  fb3aStepGlueBh)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsState
  fb3aDeqS_bind_of_mem_support fb3aNone_not_mem_support_ramExec_of_halts fb3aObsFinComp
  fb3aObsHandleImpl fb3aObsInitComp fb3aRamMPrimCountAt_mono_ans fb3aRamRunHaltsAt_mono_ans_mem
  fb3aSimMPrimShort fb3aSimulateQ_evalRAMPhase_eq_ramExec
  fb3aSimulateQ_restrictAnsAt_runPhaseCapMP fb3aSimulateQ_simMPrimShort
  fb3aSupport_runPhaseCapMP_subset)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (SixCaps bhDfltWF
  runRestrictedSixCaps runRestrictedSixCaps_bind_eq_of_bounds shortAnsNonemptyAt_mprim_keyInd
  simulateQ_ramExec_eq_of_halts_le stepBhCounts)
open Computational.Proofs.WordRAM.Form1.FlatLink.GenericStage (gs_bankSz_mul_16
  gs_bhTargetAdvPerInstanceBounded_to_flat gs_model_capsFit gs_model_nIO_lt_bankSz
  gs_model_ramWidthOK_kind gs_model_sr2_le_bankSz gs_ramCanonQueriesWhere_mono
  gs_ramProgram_len_le_bits gs_ramTime_mono_c gs_ramWidthOK_lt_two_pow gs_ramWidthOK_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz immCapC)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt wordsFor_le_self
  wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred ramExec)

/-! ## §1. Foundational HNDL `CapsFiveOK` & Bank-2 Cap-Freedom -/

section ObsCapFreedom

private theorem hndlPost_of_mem_support_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w t_act t_decl Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {fuel : ℕ}
    (hLoad : ramLoad w snap bs = some c₀) (hLe : t_act ≤ t_decl)
    (hH : ramRunHaltsAt spec w p t_act Q S ansB memOK post fuel c₀)
    {out : List Bool} {snap' : RAMSnapshot r}
    (hMem : (out, snap') ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB)
      (evalRAMPhase (spec := spec) w RAMMacros.none p t_decl snap bs))) :
    post out snap' := by
  rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad hLe hH, support_map, Set.mem_image] at hMem
  obtain ⟨o, ho, hEq⟩ := hMem
  cases o with
  | none => exact False.elim (fb3aNone_not_mem_support_ramExec_of_halts hH ho)
  | some oc =>
      rcases oc with ⟨out', c_end⟩
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact aflPost_of_some_mem_support_ramExec hH ho

private theorem hndlBhDfltWF_good {S : Setup} {ℓ w : ℕ} {b : QueryBudget} {qStart : ℕ}
    (gq : (BhGA S ℓ).Domain) :
    hndlBhGoodAns w S ℓ b qStart gq (bhDfltWF S ℓ gq) := by
  have hAns2 : ∀ q : (BhGA S ℓ).Domain, 2 ≤ hndlBhAnsBudget S ℓ b qStart q := by
    rintro ((kq | _) | ⟨_, (((_ | _) | _) | _) | _⟩)
    · cases kq <;> dsimp [hndlBhAnsBudget, hndlKeyIndAnsBudget, bhAnsBudgetTight,
        SignalPqxdh.Security.Abstract.keyIndAnsBudget] <;> omega
    all_goals (dsimp [hndlBhAnsBudget, bhAnsBudgetTight]; omega)
  let N := hndlBhAnsBudget S ℓ b qStart gq
  have hN : 2 ≤ N := hAns2 gq
  have hSub : ShortAnsAt (BhGA S ℓ) (fun _ => N) gq (bhDfltWF S ℓ gq) →
      ShortAnsAt (BhGA S ℓ) (hndlBhAnsBudget S ℓ b qStart) gq (bhDfltWF S ℓ gq) := id
  have hSumBh : (fun _ : (BhGA S ℓ).Domain => N) =
      ansBudgetSum (ansBudgetSum (fun _ => N) (fun _ => N)) (fun _ => N) := by
    funext x; rcases x with (x | x) | x <;> rfl
  have hSumSm : (fun _ : (CryptoVerification.E2E.Abstract.SessGA ℓ).Domain => N) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => N) (fun _ => N)) (fun _ => N)) (fun _ => N)) (fun _ => N) := by
    funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
  rcases gq with (kq | ctl) | ⟨i, (((sq1 | sq2) | sq3) | sq4) | sq5⟩
  · refine ⟨hSub ?_, trivial⟩
    rw [hSumBh, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    have h2 : (BitCodec.encode KeyIndResponse.noneResp).length = 2 := by
      change (BitCodec.encode (0 : Nat)).length = 2
      rw [encode_nat_len_eq]; simp [MainSecurity.natToBits]
    dsimp [bhDfltWF]; omega
  · refine ⟨hSub ?_, fun _ h => by cases h⟩
    rw [hSumBh, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega
  all_goals
    refine ⟨hSub ?_, by
      first | exact trivial | exact fun _ _ _ h => by cases h | exact fun _ h => by cases h⟩
    rw [hSumBh, shortAnsAt_sum_inr_iff]
    change MainSecurity.ShortAns _ N _ _
    rw [shortAns_modelDrSigma_iff]
    unfold MainSecurity.ShortAns
    rw [hSumSm]
    repeat (first | rw [shortAnsAt_sum_inl_iff] | rw [shortAnsAt_sum_inr_iff])
    rw [shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega

private theorem hndlCapsFiveOK_of_resamp {S : Setup}
    (b_ki : QueryBudget) (n_ki c_R2_cap : ℕ)
    (oa_resamp oa_target : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQB : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki)
    (hFit : AllGameQueriesFit n_ki oa_resamp)
    (hEq : eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) oa_resamp oa_target) :
    FB3ACapsFiveOK n_ki
      (c_R2_cap, min b_ki.q_ro b_ki.q_total, min S.N_send_tot b_ki.q_total,
       min S.N_recv_tot b_ki.q_total, min b_ki.q_on b_ki.q_total, b_ki.q_total)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)) oa_target) := by
  let ansK := hndlKeyIndAnsBudget S b_ki
  unfold eqOnAnsAt at hEq
  rw [← hEq]
  obtain ⟨hRo0, hSd0, hRc0, hTt0, hOn0⟩ := hQB
  have hTtR := aflIsQueryBoundP_restrictAnsAt_inr ansK (fun _ => true) oa_resamp
    (aflIsQueryBoundP_mono_pred
      (fun q hq => by rcases q with _ | _ <;> simp [liftPred, isGameQuery] at hq ⊢)
      oa_resamp hTt0)
  have hSub : ∀ (Pr : KeyIndQuery S → Bool) (PrG : ℕ ⊕ KeyIndQuery S → Prop)
      [DecidablePred PrG] (cap : ℕ),
      (∀ q, liftPred Pr q = true → PrG q) → IsQueryBoundP oa_resamp PrG cap →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) oa_resamp)
        (fun q => liftPred Pr q = true) (min cap b_ki.q_total) := fun Pr PrG _ cap hImp hB =>
    aflIsQueryBoundP_min
      (aflIsQueryBoundP_restrictAnsAt_inr ansK Pr oa_resamp
        (aflIsQueryBoundP_mono_pred hImp oa_resamp hB))
      (aflIsQueryBoundP_mono_pred
        (fun q hq => by rcases q with _ | _ <;> simp [liftPred] at hq ⊢) _ hTtR)
  refine ⟨?_, ?_, ?_, ?_, hTtR,
    aflAllQ_restrictAnsAt n_ki ansK (fun _ => trivial) (fun _ h => h) oa_resamp hFit⟩
  · exact hSub (fun kq => decide (kiSubCls kq = 2)) (isKeyIndRoQuery (S := S)) b_ki.q_ro
      (fun q hq => by rcases q with _ | kq; · simp [liftPred] at hq
                      · cases kq <;> simp [liftPred, kiSubCls, isKeyIndRoQuery] at hq ⊢) hRo0
  · exact hSub (fun kq => decide (kiSubCls kq = 0)) (isKeyIndSendQuery (S := S)) S.N_send_tot
      (fun q hq => by rcases q with _ | kq; · simp [liftPred] at hq
                      · cases kq <;> simp [liftPred, kiSubCls, isKeyIndSendQuery] at hq ⊢) hSd0
  · exact hSub (fun kq => decide (kiSubCls kq = 1)) (isKeyIndRecvQuery (S := S)) S.N_recv_tot
      (fun q hq => by rcases q with _ | kq; · simp [liftPred] at hq
                      · cases kq <;> simp [liftPred, kiSubCls, isKeyIndRecvQuery] at hq ⊢) hRc0
  · exact hSub (fun kq => decide (kiSubCls kq ≠ 2)) (isKeyIndOnlineQuery (S := S)) b_ki.q_on
      (fun q hq => by rcases q with _ | kq; · simp [liftPred] at hq
                      · cases kq <;> simp [liftPred, kiSubCls, isKeyIndOnlineQuery] at hq ⊢) hOn0

private theorem hndlRunRestrictedSixCaps_no_none {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α β : Type}
    {Z₁ : OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansK)) α}
    {c_Z1 : ℕ} {caps : SixCaps}
    (hMp : IsQueryBoundP Z₁ (fun q => q matches .inr (.inl _)) c_Z1) (hcLe : c_Z1 ≤ caps.1)
    {K_un : α → OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) β}
    (hCaps5 : FB3ACapsFiveOK n_ki caps
      (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un)) :
    none ∉ support (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
      (runRestrictedSixCaps n_ki Z₁ caps)) := by
  intro ho
  obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5
  have hNoNone := runRestrictedSixCaps_bind_eq_of_bounds n_ki hPt MP hP hSpqr ansK true Z₁
    (K_cap := fun _ _ => pure false) (K_un := fun _ => pure false) hMp hcLe
    ⟨aflIsQueryBoundP_bind_drop bRo, aflIsQueryBoundP_bind_drop bSd, aflIsQueryBoundP_bind_drop bRc,
     aflIsQueryBoundP_bind_drop bOn, aflIsQueryBoundP_bind_drop bTt, aflAllQ_bind_drop bAll⟩
    (fun _ _ _ _ _ => rfl)
  have key := congrArg (fun c => true ∈ support c) hNoNone
  simp only [mem_support_bind_iff] at key
  obtain ⟨_, _, hF⟩ := key.mp ⟨none, ho, by simp⟩
  simp at hF

private def HndlObsInv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b bK : QueryBudget) (qStart : ℕ) : FB3AObsState P → Prop
  | none => True
  | some (snap, _, fuel_bh, c0, c1) =>
      HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel_bh c0 c1 snap

private theorem hndlObsInitComp_inv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b bK : QueryBudget) (qStart : ℕ)
    (hObs : HndlKindObsChain S ℓ MP b bK qStart P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap P.R₂)
    {st₀ : FB3AObsState P}
    (hMem : st₀ ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
      (fb3aObsInitComp P S MP))) :
    HndlObsInv P S MP b bK qStart st₀ := by
  unfold fb3aObsInitComp at hMem
  rw [simulateQ_bind, mem_support_bind_iff] at hMem
  obtain ⟨o, ho, hRest⟩ := hMem
  cases o with
  | none =>
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
      subst hRest; trivial
  | some p =>
      rcases p with ⟨⟨aBits, snap₀⟩, caps₁⟩
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
      subst hRest
      exact hObs (aBits, snap₀)
        (fb3aSupport_runPhaseCapMP_subset P.n_ki MP (hndlKeyIndAnsBudget S bK) _ _ ho)

private theorem hndlObsHandleImpl_fit_inv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b bK : QueryBudget) (qStart : ℕ)
    (gq : (BhGA S ℓ).Domain) (st : FB3AObsState P) (hInv : HndlObsInv P S MP b bK qStart st) :
    ∀ x ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        ((fb3aObsHandleImpl P S MP gq).run st)),
      hndlBhGoodAns P.w S ℓ b qStart gq x.1 ∧ HndlObsInv P S MP b bK qStart x.2 := by
  have hDflt := hndlBhDfltWF_good (S := S) (ℓ := ℓ) (w := P.w) (b := b) (qStart := qStart) gq
  intro x hx
  cases st with
  | none =>
      simp only [fb3aObsHandleImpl, StateT.run_mk, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hx
      subst hx; exact ⟨hDflt, trivial⟩
  | some lv =>
      rcases lv with ⟨snap, caps, fuel_bh, c0, c1⟩
      dsimp only [fb3aObsHandleImpl, StateT.run_mk] at hx
      split_ifs at hx with hGq
      · cases hSB : stepBhCounts fuel_bh c0 c1 gq with
        | none =>
            rw [hSB] at hx
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
            subst hx; exact ⟨hDflt, trivial⟩
        | some fc =>
            rcases fc with ⟨fuel', c0', c1'⟩
            rw [hSB] at hx
            have hBhUnp : fuel_bh = fuel' + 1 ∧
                (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) ∧
                c0' = (if bhQueryKind gq = 1 then c0 else c0 - 1) ∧
                c1' = (if bhQueryKind gq = 1 then c1 - 1 else c1) := by
              unfold stepBhCounts at hSB
              split_ifs at hSB with hf0 hk1 hc1 hc0 <;> simp at hSB
              all_goals
                obtain ⟨rfl, rfl, rfl⟩ := hSB
                refine ⟨by omega, ?_, by simp [hk1], by simp [hk1]⟩
                simp [hk1]; omega
            rw [simulateQ_bind, mem_support_bind_iff] at hx
            obtain ⟨o, ho, hRest⟩ := hx
            cases o with
            | none =>
                simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
                subst hRest; exact ⟨hDflt, trivial⟩
            | some p =>
                rcases p with ⟨⟨out_R, snap'⟩, caps'⟩
                dsimp only at hRest
                split_ifs at hRest with hBad
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
                  subst hRest; exact ⟨hDflt, trivial⟩
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
                  subst hRest
                  dsimp only [HndlObsInv] at hInv ⊢
                  rw [hBhUnp.1] at hInv
                  obtain ⟨_, ⟨ans, hEncAns, hDecEq⟩, hOLe, hWF, hLoop'⟩ :=
                    hInv gq hGq hBhUnp.2.1 (out_R, snap')
                      (fb3aSupport_runPhaseCapMP_subset P.n_ki MP (hndlKeyIndAnsBudget S bK) _ _ ho)
                  rw [← hBhUnp.2.2.1, ← hBhUnp.2.2.2] at hLoop'
                  refine ⟨⟨?_, hWF⟩, hLoop'⟩
                  unfold ShortAnsAt
                  rw [hDecEq, hEncAns, List.length_append]
                  omega
      · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact ⟨hDflt, trivial⟩

private theorem hndlPhaseMpBound {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S_R2 : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (bK : QueryBudget)
    {p_R : RAMProgram P.R₂.r} {t_act t_decl Q_R c_mp : ℕ}
    {post_R : List Bool → RAMSnapshot P.R₂.r → Prop}
    {snap : RAMSnapshot P.R₂.r} {bs : List Bool} (hLe : t_act ≤ t_decl)
    (hH : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R t_act Q_R S_R2
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK))
      (fun s => ∀ a ∈ s, a < S_R2) post_R snap bs)
    (hCnt : RAMPhaseMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R t_act c_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK)) snap bs) :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none p_R t_decl snap bs))
      (fun q => q matches .inr (.inl _)) c_mp := by
  intro ansB
  have hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S) ansB :=
    shortAnsNonemptyAt_mprim_keyInd hPt MP hP hSpqr fun kq => by
      cases kq <;> dsimp [hndlKeyIndAnsBudget] <;> omega
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (_ | kq)
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK kq
  obtain ⟨c0, hL, hH0⟩ := hH
  have hH_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hH0
  rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hL hLe hH_ansB]
  exact (isQueryBoundP_map_iff _ _ _).2
    (aflIsQueryBoundP_of_ramMPrimCountAt hNE (fun _ h => by cases h) (fun _ h => by cases h)
      hH_ansB (fb3aRamMPrimCountAt_mono_ans hAnsLe (hCnt c0 hL)))

private theorem hndlObsStateT_loop_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S_R2 : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b bK : QueryBudget) (qStart : ℕ)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (X : OracleComp (unifSpec + BhG S ℓ) Bool) :
    let ansK := hndlKeyIndAnsBudget S bK
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    ∀ {snap : RAMSnapshot P.R₂.r} {caps : SixCaps}
      {fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem : ℕ},
      IsQueryBoundP X (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) fuel_bh →
      IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) c1 →
      IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) c0 →
      AllGameQueriesFit P.nIO X →
      HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R_rem c_R_rem W_R_rem snap →
      HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel_bh c0 c1 snap →
      c_R_rem ≤ caps.1 →
      FB3ACapsFiveOK P.n_ki caps
        (simulateQ simS
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
              P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ))
              (bhGame S ℓ) (kindWire S ℓ Pt).cAOut X fuel_bh snap >>= fun p =>
                evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                  P.R₂.finishP P.R₂.tFin p.2 (BitCodec.encode p.1) >>= fun q =>
                pure (decodeOrDefault false q.1)))) →
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (((simulateQ (fb3aObsLiftImpl P MP) X).run (some (snap, caps, fuel_bh, c0, c1))) >>=
          fb3aObsFinComp P S MP) =
      simulateQ simS
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
            P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ))
            (bhGame S ℓ) (kindWire S ℓ Pt).cAOut X fuel_bh snap >>= fun p =>
              evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                P.R₂.finishP P.R₂.tFin p.2 (BitCodec.encode p.1) >>= fun q =>
              pure (decodeOrDefault false q.1))) := by
  intro ansK ansB simS
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (_ | kq)
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK kq
  induction X using OracleComp.inductionOn with
  | pure b_out =>
      intro snap caps fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem _ _ _ _ hLoop _ hcLe hC5
      simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind, StateT.run_pure,
        simulateQ_pure] at hC5 ⊢
      obtain ⟨tF, cF, _, htFDecl, _, hcFLe, _, hHF, _, hCntF, _⟩ :=
        hndlKindLoopWithin_finish_spec hLoop b_out
      unfold fb3aObsFinComp
      rw [simulateQ_bind,
        fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps]
      simp only [simulateQ_bind] at hC5 ⊢
      refine Eq.trans
        (OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
          rcases o with _ | ⟨⟨_, _⟩, _⟩ <;> simp)
        (runRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _
          (hndlPhaseMpBound P S_R2 hPt MP hP hSpqr bK htFDecl hHF hCntF)
          (le_trans hcFLe hcLe) hC5 fun _ _ _ _ _ => rfl)
  | query_bind t mx ih =>
      intro snap caps fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem
        hQT hQK1 hQK0 hFit hLoop hObsLoop hcLe hC5
      rw [isQueryBoundP_query_bind_iff] at hQT hQK1 hQK0
      rcases t with u | gq
      · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc,
          simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.input_query,
          OracleQuery.cont_query, id_map] at hC5 ⊢
        have hL : ∀ st : FB3AObsState P,
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((fb3aObsLiftImpl P MP (.inl u)).run st) =
            ((liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) :
              OracleComp _ _) >>= fun v => pure (v, st)) := fun _ => rfl
        have hR : simulateQ simS
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (HasQuery.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                (m := OracleComp _) (.inl u))) =
            (liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) :
              OracleComp _ _) := by
          rw [simulateQ_HasQuery_query]; dsimp only [restrictAnsAt]
          rw [simulateQ_HasQuery_query]; rfl
        rw [hR] at hC5
        obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hC5
        change IsQueryBoundP
          ((liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) :
            OracleComp _ _) >>= _) _ _ at bRo bSd bRc bOn bTt
        rw [isQueryBoundP_query_bind_iff] at bRo bSd bRc bOn bTt
        have bAllStep := (allQ_query_bind_iff
          (fun q : ℕ ⊕ KeyIndQuery S =>
            match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ P.n_ki)
          (.inl u) _).1 bAll
        rw [hL, hR]; simp only [bind_assoc, pure_bind]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        have hC5v : FB3ACapsFiveOK P.n_ki caps _ :=
          ⟨aflIsQueryBoundP_of_eq (bRo.2 v) (by simp [liftPred]),
           aflIsQueryBoundP_of_eq (bSd.2 v) (by simp [liftPred]),
           aflIsQueryBoundP_of_eq (bRc.2 v) (by simp [liftPred]),
           aflIsQueryBoundP_of_eq (bOn.2 v) (by simp [liftPred]),
           aflIsQueryBoundP_of_eq (bTt.2 v) (by simp [liftPred]), bAllStep.2 v⟩
        have hIH := ih v (aflIsQueryBoundP_of_eq (hQT.2 v) (by simp [isGameQuery]))
          (aflIsQueryBoundP_of_eq (hQK1.2 v) (by simp [liftPred]))
          (aflIsQueryBoundP_of_eq (hQK0.2 v) (by simp [liftPred]))
          (hFit v) hLoop hObsLoop hcLe
          (by simpa only [simulateQ_bind, runRAMHandleLoop, bind_assoc] using hC5v)
        simpa only [simulateQ_bind, runRAMHandleLoop, bind_assoc] using hIH
      · have hGqFit : (BitCodec.encode gq).length ≤ P.nIO := hFit.1
        have hFuelPos : 1 ≤ fuel_bh := hQT.1.resolve_left (fun hf => hf rfl)
        obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel_bh = fuel' + 1 := ⟨fuel_bh - 1, by omega⟩
        have hKindPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0 := by
          by_cases hk1 : bhQueryKind gq = 1 <;> simp only [hk1, ↓reduceIte]
          · exact hQK1.1.resolve_left (fun hf => hf (by simp [liftPred, hk1]))
          · exact hQK0.1.resolve_left (fun hf => hf (by simp [liftPred, hk1]))
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        have hStepBh : stepBhCounts (fuel' + 1) c0 c1 gq = some (fuel', c0', c1') := by
          unfold stepBhCounts
          by_cases hk1 : bhQueryKind gq = 1 <;> simp only [hk1, ↓reduceIte] at hKindPos ⊢
          · simp [show c1 ≠ 0 by omega, c0', c1', hk1]
          · simp [show c0 ≠ 0 by omega, c0', c1', hk1]
        obtain ⟨tH, cH, wH, htHDecl, _, hcHLe, _, hHH, _, hCntH, _⟩ :=
          hLoop.2 gq hGqFit hKindPos
        have hMpH := hndlPhaseMpBound P S_R2 hPt MP hP hSpqr bK htHDecl hHH
          (fun c0 hL => hndlRamMPrimCountAt_to_modelAdvKLink (hCntH c0 hL))
        have hEncQEq : (bhGame S ℓ).encQ gq = BitCodec.encode gq := rfl
        simp only [runRAMHandleLoop, OracleComp.construct_query_bind, hEncQEq,
          bind_assoc, simulateQ_bind] at hC5 ⊢
        simp only [simulateQ_spec_query, fb3aObsLiftImpl, QueryImpl.add_apply_inr, StateT.run_bind,
          fb3aObsHandleImpl, StateT.run_mk, hGqFit, ↓reduceIte, hStepBh, simulateQ_bind, bind_assoc]
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps]
        refine' Eq.trans (OracleComp.bind_congr_of_forall_mem_support _ fun o ho => _)
          (runRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _ hMpH
            (le_trans hcHLe hcLe) hC5 fun hs caps' hMemH hRemCap hC5' => _)
        · cases o with
          | none =>
              exact absurd ho (hndlRunRestrictedSixCaps_no_none P.n_ki hPt MP hP hSpqr ansK hMpH
                (le_trans hcHLe hcLe) hC5)
          | some p => rcases p with ⟨x, c⟩; rfl
        · rcases hs with ⟨out_R, snap'⟩
          obtain ⟨hNe, _, hOLe, _, hObsLoop'⟩ := hObsLoop gq hGqFit hKindPos _
            (by rwa [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK])
          have hNotBad : ¬ (out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length) := by
            have hT := hTightAns gq
            have hOLe' : out_R.length ≤ hndlBhAnsBudget S ℓ b qStart gq := hOLe
            rintro (hE | hGt); exact hNe hE; omega
          obtain ⟨c_R0, hLoadH, hHH0⟩ := hHH
          have hLoop' := (hndlPost_of_mem_support_evalRAMPhase hLoadH htHDecl
            (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hHH0)
            (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hMemH)
            hNe).2.2.2
          simp only [hNotBad, ↓reduceIte, simulateQ_pure, pure_bind]
          have hIH := ih ((bhGame S ℓ).decR gq out_R) (caps := caps')
            (aflIsQueryBoundP_of_eq (hQT.2 ((bhGame S ℓ).decR gq out_R)) (by simp [isGameQuery]))
            (aflIsQueryBoundP_of_eq (hQK1.2 ((bhGame S ℓ).decR gq out_R))
              (by by_cases hk1 : bhQueryKind gq = 1 <;> simp [liftPred, hk1]))
            (aflIsQueryBoundP_of_eq (hQK0.2 ((bhGame S ℓ).decR gq out_R))
              (by by_cases hk1 : bhQueryKind gq = 1 <;> simp [liftPred, hk1]))
            (hFit.2 ((bhGame S ℓ).decR gq out_R)) hLoop' hObsLoop' (by omega)
            (by simpa only [simulateQ_bind, runRAMHandleLoop, bind_assoc] using hC5')
          simp only [simulateQ_bind, runRAMHandleLoop] at hIH ⊢
          exact hIH

/-- Bank-2 cap-freedom on `B_A` under HNDL answer budgets: along
`ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)`, none of `P.prog`'s Bank-2 syntactic
6-cap guards or Catch-C guards fire on `B_A`. -/
private theorem hndlObsStateT_B_A_eq_evalKernel {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S_R2 : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (b bK : QueryBudget) (qStart : ℕ)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    {T_R2_exec W_R2_exec : ℕ}
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_exec P.c_R2_cap W_R2_exec P.R₂)
    (hObsChain : HndlKindObsChain S ℓ MP b bK qStart P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      P.R₂)
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hBhTot : IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true)
      P.qTot_bh_cap)
    (hBhK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      P.cnt1_cap)
    (hBhK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      P.cnt0_cap)
    (hFitIO : AllGameQueriesFit P.nIO B_A)
    (hCaps5_init : FB3ACapsFiveOK P.n_ki
      (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap)))) :
    eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B_A).run st₀) >>= fb3aObsFinComp P S MP)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap)) := by
  let ansK := hndlKeyIndAnsBudget S bK
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (_ | kq)
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK kq
  unfold eqOnAnsAt
  rw [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK] at hCaps5_init ⊢
  unfold OracleRAMTransducer.evalKernel at hCaps5_init ⊢
  have hCInEq : (kindWire S ℓ Pt).cIn.encode () = BitCodec.encode () := rfl
  have hGameEq : (kindWire S ℓ Pt).game = bhGame S ℓ := rfl
  simp only [hCInEq, hGameEq, simulateQ_bind] at hCaps5_init ⊢
  obtain ⟨tI, cI, _, htIDecl, _, hcILe, _, hHI, _, hCntI, _⟩ := hKindChain
  let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hMpI := hndlPhaseMpBound P S_R2 hPt MP hP hSpqr bK htIDecl hHI
    (fun c0 hL => hndlRamMPrimCountAt_to_modelAdvKLink (hCntI c0 hL))
  unfold fb3aObsInitComp
  rw [simulateQ_bind, fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀]
  simp only [bind_assoc]
  refine' Eq.trans (OracleComp.bind_congr_of_forall_mem_support _ fun o ho => _)
    (runRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _ hMpI hcILe
      hCaps5_init fun hs caps₁ hMemI hRemCap hC5_1 => _)
  · cases o with
    | none => exact absurd ho (hndlRunRestrictedSixCaps_no_none P.n_ki hPt MP hP hSpqr ansK hMpI
        hcILe hCaps5_init)
    | some p => rcases p with ⟨x, c⟩; rfl
  · rcases hs with ⟨aBits, snap₀⟩
    simp only [simulateQ_pure, pure_bind]
    obtain ⟨c_R_init, hLoadI, hHI0⟩ := hHI
    have hLoop0 := hndlPost_of_mem_support_evalRAMPhase hLoadI htIDecl
      (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hHI0)
      (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hMemI)
    have hObsLoop0 := hObsChain (aBits, snap₀)
      (by rwa [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK])
    have hE := hndlObsStateT_loop_eq P S_R2 hPt MP hP hSpqr b bK qStart hTightAns hLenFit B_A
      hBhTot hBhK1 hBhK0 hFitIO hLoop0 hObsLoop0 (by dsimp [caps₀] at hRemCap; omega)
      (by have h := hC5_1; simp only [simulateQ_bind] at h ⊢; exact h)
    simp only [simulateQ_bind, simulateQ_pure] at hE
    exact hE

end ObsCapFreedom

/-! ## §2. Stage-1 `evalKernel` `A_ram ↔ A_real` Congruence under `hndlBhGoodAns` -/

section Stage1Bridge

private theorem hndlEvalRAMPhase_post_of_simMPrim {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (b : QueryBudget) (qStart : ℕ) {r : ℕ}
    (w T Q S_mem : ℕ) (p : RAMProgram r)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hStep : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w p T Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      memOK post snap bs) :
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none p T snap bs))),
      post pr.1 pr.2 := by
  intro pr hpr
  obtain ⟨c₀, hLoad, hHalts⟩ := hStep
  have hSub : ∀ {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) α) (x : α),
      x ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) c)) →
      x ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))) c) := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure a => intro x hx; simpa using hx
    | query_bind q k ih =>
        intro x hx
        rcases q with u | (pq | bq)
        · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv,
            mem_support_bind_iff] at hx
          obtain ⟨v, _, hv⟩ := hx
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
          exact ⟨v, by simp, ih v x hv⟩
        · have hShort := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
          simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, mem_support_bind_iff] at hx
          obtain ⟨y, hy, hx'⟩ := hx
          have hLift : ∀ {β : Type} (pc : ProbComp β) (v : β),
              v ∈ support (liftM pc : OracleComp (unifSpec + specAnsPred (BhGA S ℓ)
                (hndlBhGoodAns w S ℓ b qStart)) β) → v ∈ support pc := by
            intro β pc
            induction pc using OracleComp.inductionOn with
            | pure a => intro v hv; simpa using hv
            | query_bind u' f ihp =>
                intro v hv
                change v ∈ support ((liftM ((unifSpec + specAnsPred (BhGA S ℓ)
                    (hndlBhGoodAns w S ℓ b qStart)).query (.inl u')) :
                    OracleComp (unifSpec + specAnsPred (BhGA S ℓ)
                      (hndlBhGoodAns w S ℓ b qStart)) _) >>=
                  fun r => (liftM (f r) : OracleComp (unifSpec + specAnsPred (BhGA S ℓ)
                    (hndlBhGoodAns w S ℓ b qStart)) β)) at hv
                rw [mem_support_bind_iff] at hv
                obtain ⟨r, _, hrv⟩ := hv
                rw [mem_support_bind_iff]; exact ⟨r, by simp, ihp r v hrv⟩
          have hShY : ShortAnsAt (MPrimGA ℓ Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
              (.inl pq) y := by
            refine (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (BhGA S ℓ)
              (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) pq y).2 ?_
            rcases pq with p' | p'
            · rw [aflSimulateQ_restrictAnsPred_liftM_probComp] at hy
              exact hShort (.inl p') y (hLift _ y hy)
            · rw [aflSimulateQ_restrictAnsPred_liftM_probComp] at hy
              exact hShort (.inr p') y (hLift _ y hy)
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
          refine ⟨y, ?_, ih y x hx'⟩
          rw [support_map, Set.mem_image]
          exact ⟨⟨y, hShY⟩, by simp, rfl⟩
        · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv,
            mem_support_bind_iff] at hx
          obtain ⟨y, hy, hx'⟩ := hx
          have hQHy : simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
              (query (spec := unifSpec + BhGA S ℓ) (.inr bq)) =
              Subtype.val <$> query (spec := unifSpec + specAnsPred (BhGA S ℓ)
                (hndlBhGoodAns w S ℓ b qStart)) (.inr bq) := by
            simp [restrictAnsPred, OracleSpec.query]
          rw [hQHy, support_map, Set.mem_image] at hy
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
          have hShA := (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (BhGA S ℓ)
            (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) bq a).2 ha.1
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
          refine ⟨a, ?_, ih a x hx'⟩
          rw [support_map, Set.mem_image]
          exact ⟨⟨a, hShA⟩, by simp, rfl⟩
  exact hndlPost_of_mem_support_evalRAMPhase hLoad le_rfl hHalts (hSub _ pr hpr)

private noncomputable def hndlHandleLoopOnAnsAt {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (w nAns0 : ℕ) (MP : ModelPrimBundle ℓ Pt) (b : QueryBudget) (qStart : ℕ)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (Z : OracleComp (unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) Bool) :
    ℕ → RAMSnapshot R₁.r →
    OracleComp (unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
      (Bool × RAMSnapshot R₁.r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot R₁.r →
      OracleComp (unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
        (Bool × RAMSnapshot R₁.r))
    (fun b_out _ snap => pure (b_out, snap))
    (fun t _ ih qRem snap => match t with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (BhGA S ℓ)
              (hndlBhGoodAns w S ℓ b qStart)) (.inl u)) : OracleComp _ _) >>= fun v =>
            ih v qRem snap
      | .inr gq => match qRem with
        | 0 => pure (false, snap)
        | qRem' + 1 =>
            simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
              (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
                  (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (ws₁.game.encQ gq))) >>= fun p =>
              @dite _ (ShortAnsAt G_in (fun _ => nAns0) gq (ws₁.game.decR gq p.1))
                (Classical.propDecidable _)
                (fun hSh => ih ⟨ws₁.game.decR gq p.1, hSh⟩ qRem' p.2)
                (fun _ => pure (false, p.2)))
    Z

private theorem hndlRunRAMHandleLoop_eq_onAnsAt {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {b : QueryBudget} {qStart w n0 nAns0 nIO qFuel1 S_R1 : ℕ} {R₁ : OracleRAMTransducer}
    {ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool}
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart w n0 nAns0 nIO qFuel1 S_R1 ws₁ R₁)
    (X : OracleComp (unifSpec + G_in) Bool) :
    ∀ {qRem : ℕ} {rem : Fin S1.K → ℕ} {snap : RAMSnapshot R₁.r},
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) X)
        (fun t => liftPred (fun _ => true) t = true) qRem →
      (∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) X)
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      AllQ (fun q : ℕ ⊕ G_in.Domain =>
        match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0)
        (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) X) →
      S1.Inv_loop qRem rem snap →
      simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
          (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut X qRem snap)) =
      hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
        (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) X) qRem snap := by
  induction X using OracleComp.inductionOn with
  | pure b_out =>
      intro _ _ _ _ _ _ _
      simp [fb3aRunRAMHandleLoop_pure, hndlHandleLoopOnAnsAt]
  | query_bind t mx ih =>
      intro qRem rem snap hTot hKind hFit hInv
      rcases t with u | gq
      · simp only [simulateQ_query_bind, restrictAnsAt, OracleQuery.input_query,
          OracleQuery.cont_query] at hTot hKind hFit ⊢
        rw [fb3aRunRAMHandleLoop_query_inl, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
        dsimp only [simMPrimAdv]
        have hQ : simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
            (query (spec := unifSpec + BhGA S ℓ) (.inl u)) =
            query (spec := unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
              (.inl u) := by
          simp [restrictAnsPred, OracleSpec.query]
        rw [hQ]
        change (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (BhGA S ℓ)
            (hndlBhGoodAns w S ℓ b qStart)) (.inl u)) : OracleComp _ _) >>= _ = _
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ =>
          ih v
            (aflIsQueryBoundP_of_eq (((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot).2 v)
              (by simp [liftPred]))
            (fun k => aflIsQueryBoundP_of_eq
              (((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind k)).2 v) (by simp [liftPred]))
            (((allQ_query_bind_iff _ (.inl u : ℕ ⊕ G_in.Domain) _).1 hFit).2 v) hInv
      · simp only [simulateQ_query_bind, restrictAnsAt, OracleQuery.input_query,
          OracleQuery.cont_query] at hTot hKind hFit ⊢
        have hTot'0 : IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
              (.inr gq)) : OracleComp _ _) >>= fun a =>
              simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a.1))
            (fun t => liftPred (fun _ => true) t = true) qRem := by
          simpa [bind_map_left] using hTot
        have hKind'0 : ∀ k, IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
              (.inr gq)) : OracleComp _ _) >>= fun a =>
              simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a.1))
            (fun t => liftPred (fun q' => decide (S1.kindOf q' = k)) t = true) (rem k) := fun k => by
          simpa [bind_map_left] using hKind k
        have hFit'0 : AllQ (fun q : ℕ ⊕ G_in.Domain =>
              match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0)
            ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
              (.inr gq)) : OracleComp _ _) >>= fun a =>
              simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a.1)) := by
          simpa [bind_map_left] using hFit
        have hFuelPos : 0 < qRem :=
          ((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot'0).1.resolve_left (fun hF => hF rfl)
        obtain ⟨qRem', rfl⟩ : ∃ q', qRem = q' + 1 := ⟨qRem - 1, by omega⟩
        have hKindPos : 0 < rem (S1.kindOf gq) :=
          ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind'0 (S1.kindOf gq))).1.resolve_left
            (fun hF => hF (by simp [liftPred]))
        have hFitStep := (allQ_query_bind_iff _ (.inr gq : ℕ ⊕ G_in.Domain) _).1 hFit'0
        rw [fb3aRunRAMHandleLoop_query_inr_succ, simulateQ_bind, simulateQ_bind]
        have hLoopR : hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
            ((Subtype.val <$> query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
              (.inr gq)) >>=
              fun a => simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a))
            (qRem' + 1) snap =
            simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
              (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
                  (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (ws₁.game.encQ gq))) >>= fun p =>
              @dite _ (ShortAnsAt G_in (fun _ => nAns0) gq (ws₁.game.decR gq p.1))
                (Classical.propDecidable _)
                (fun _ => hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
                  (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0))
                    (mx (ws₁.game.decR gq p.1))) qRem' p.2)
                (fun _ => pure (false, p.2)) := by
          rw [bind_map_left]
          conv_lhs =>
            unfold hndlHandleLoopOnAnsAt
            rw [show (query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
                  (.inr gq) : OracleComp _ _) =
                liftM ((unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)).query (.inr gq))
                from rfl, OracleComp.construct_query_bind]
          dsimp only
          refine congrArg₂ (· >>= ·) rfl (funext fun p => by split_ifs <;> rfl)
        change _ = hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
          ((Subtype.val <$> query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
            (.inr gq)) >>=
            fun a => simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a))
          (qRem' + 1) snap
        rw [hLoopR]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
        obtain ⟨hLenP, hEncP, hInv'⟩ := hndlEvalRAMPhase_post_of_simMPrim hPt MP hP hSpqr b qStart
          w _ _ S1.S_mem_card R₁.handleP
          (S1.hHandle qRem' rem snap gq hInv hKindPos hFitStep.1).1 p
          (by rw [S1.hEncQ] at hp; exact hp)
        have hSh : ShortAnsAt G_in (fun _ => nAns0) gq (ws₁.game.decR gq p.1) := by
          change (BitCodec.encode (⟨gq, ws₁.game.decR gq p.1⟩ : Σ q', G_in.Range q')).length ≤
            (BitCodec.encode gq).length + nAns0
          rw [← hEncP, List.length_append]; omega
        simp only [hSh, ↓reduceDIte]
        exact ih (ws₁.game.decR gq p.1)
          (aflIsQueryBoundP_of_eq
            (((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot'0).2 ⟨ws₁.game.decR gq p.1, hSh⟩)
            (by simp [liftPred]))
          (fun k => aflIsQueryBoundP_of_eq
            (((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind'0 k)).2 ⟨ws₁.game.decR gq p.1, hSh⟩)
            (by
              by_cases hEq : k = S1.kindOf gq
              · subst hEq; simp [Function.update_self, liftPred]
              · simp [Function.update_of_ne hEq, liftPred, Ne.symm hEq]))
          (hFitStep.2 ⟨ws₁.game.decR gq p.1, hSh⟩) hInv'

private theorem hndlEvalKernel_r1_congr_eqOnAnsPred {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {b : QueryBudget} {qStart w n0 nAns0 nIO qFuel1 S_R1 : ℕ} {R₁ : OracleRAMTransducer}
    {ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool}
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart w n0 nAns0 nIO qFuel1 S_R1 ws₁ R₁)
    {A₁ A₂ : OracleComp (unifSpec + G_in) Bool}
    (hEqA : eqOnAnsAt (spec := G_in) (fun _ => nAns0) A₁ A₂)
    (hTotA : IsQueryBoundP A₂ (fun t => liftPred (fun _ => true) t = true) qFuel1)
    (hKindA : ∀ k : Fin S1.K, IsQueryBoundP A₂
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hFitA : AllGameQueriesFit n0 A₂) :
    eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none ws₁ (fun _ => A₁) () qFuel1))
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none ws₁ (fun _ => A₂) () qFuel1)) := by
  have hTotZ2 := aflIsQueryBoundP_restrictAnsAt_inr (fun _ => nAns0) (fun _ => true) A₂ hTotA
  have hKindZ2 := fun k => aflIsQueryBoundP_restrictAnsAt_inr (fun _ => nAns0)
    (fun gq => decide (S1.kindOf gq = k)) A₂ (hKindA k)
  have hFitZ2 := aflAllQ_restrictAnsAt n0 (fun _ => nAns0)
    (Pq := fun q : ℕ ⊕ G_in.Domain =>
      match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0)
    (fun _ => trivial) (fun _ h => h) A₂ hFitA
  unfold eqOnAnsAt at hEqA
  unfold eqOnAnsPred OracleRAMTransducer.evalKernel
  simp only [simulateQ_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  have hInv0 := hndlEvalRAMPhase_post_of_simMPrim hPt MP hP hSpqr b qStart
    w R₁.tInit S1.qInit S1.S_mem_card R₁.initP S1.hInitHalts p₀ (by rw [S1.hInEnc] at hp₀; exact hp₀)
  rw [hndlRunRAMHandleLoop_eq_onAnsAt hPt MP hP hSpqr S1 A₁
        (hEqA.symm ▸ hTotZ2) (fun k => hEqA.symm ▸ hKindZ2 k) (hEqA.symm ▸ hFitZ2) hInv0,
      hEqA, ← hndlRunRAMHandleLoop_eq_onAnsAt hPt MP hP hSpqr S1 A₂ hTotZ2 hKindZ2 hFitZ2 hInv0]

end Stage1Bridge

/-! ## §3. Abstract Flat Bank-`0..3` HNDL 2-Stage Linker (`flatBank3Abort_hndl_keyInd_link_slack`) -/

section AbstractFlatHndlLinker

/-- Flat Bank-`0..3` HNDL 2-stage linker (`MPrimGA`-free Stage 1 + `.revealDhSecrets`-forwarding
Stage 2), outputting `BoundedAdv (KeyIndAdversary S) b_ki` with `KeyIndHndlMPrimRAMWithinWords`,
widened `KeyIndHndlMPrimRAMWithin`, and `deqOnAnsAt (hndlKeyIndAnsBudget S b_ki)`. -/
private theorem flatBank3Abort_hndl_keyInd_link_slack {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (b b_ki : QueryBudget) (qStart : ℕ)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ)
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (E : HndlProgEnv b b_ki qStart P G ws₁ S_R1 S_R2 S1)
    {D_A D_B : ℕ} (hpA : ramProgramBits P.p_A ≤ D_A)
    (hPCImm : 28 * (P.R₁.initP.length + P.R₁.handleP.length + P.R₁.finishP.length +
        P.R₂.initP.length + P.R₂.handleP.length + P.R₂.finishP.length) + 12 * D_A + 2000 < immCapC)
    (hDB : 512 * D_A + relocTransducer1BitsTight P.R₁ + relocTransducer1BitsTight P.R₂ + 200000 ≤ D_B)
    (hCapsKi : P.q_ro_cap ≤ b_ki.q_ro ∧ P.q_send_cap ≤ S.N_send_tot ∧
      P.q_recv_cap ≤ S.N_recv_tot ∧ P.q_tot_cap ≤ b_ki.q_total ∧ P.q_on_cap ≤ b_ki.q_on)
    (dOut_A : Bool) {T_A Q_A S_A T_R2_tot W_R2_tot T_exec T_ki cAdvK : ℕ}
    (hTLe : T_exec ≤ T_ki) (hcLe : P.c_R1_cap + P.c_R2_cap ≤ cAdvK)
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b b_ki qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hObsChain : HndlKindObsChain S ℓ MP b b_ki qStart P.w P.nIO P.qTot_bh_cap P.cnt0_cap
      P.cnt1_cap P.R₂)
    (A_real : OracleComp (unifSpec + G_in) Bool)
    (hHaltsA : RAMPhaseHaltsStepAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty P.r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A (fun _ => P.nAns0) (RAMSnapshot.empty P.r_A) (BitCodec.encode ()))
    (hEqA : eqOnAnsAt (spec := G_in) (fun _ => P.nAns0)
      (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) A_real)
    (hTotA : IsQueryBoundP A_real (fun t => liftPred (fun _ => true) t = true) P.qFuel1)
    (hKindA : ∀ k : Fin S1.K, IsQueryBoundP A_real
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hFitA : AllGameQueriesFit P.n0 A_real)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns P.w S ℓ b qStart) B_A
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (P.R₁.evalKernel P.w RAMMacros.none ws₁ (fun _ => A_real) () P.qFuel1)))
    (hBhTot : IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true)
      P.qTot_bh_cap)
    (hBhK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      P.cnt1_cap)
    (hBhK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      P.cnt0_cap)
    (hFitIO : AllGameQueriesFit P.nIO B_A)
    (hCaps5_init : FB3ACapsFiveOK P.n_ki
      (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap))))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ T_exec) :
    ∃ advK_ram : BoundedAdv (KeyIndAdversary S) b_ki,
      KeyIndHndlMPrimRAMWithinWords ℓ S MP P.w P.n_ki T_exec D_B b_ki
        (P.c_R1_cap + P.c_R2_cap) W_R2_tot advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithin ℓ Pt S MP P.w P.n_ki T_ki D_B b_ki cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap))
        advK_ram.1.run := by
  have hw11 : 11 ≤ P.w := by have := G.hw_lo; omega
  have hProgBits : ramProgramBits P.prog + (BitCodec.encode false).length ≤ D_B :=
    le_trans (P.ramProgramBits_prog_le G hpA hPCImm) hDB
  let g_exec : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
    fun x => evalOracleRAM P.w RAMMacros.none P.prog false T_exec x
  obtain ⟨hQB_prog, hFit_prog, hQKi_exec, hQMp_exec⟩ :=
    queryBounded_and_fit_prog P MP b_ki hw11 hCapsKi T_exec
  let advK_ram : BoundedAdv (KeyIndAdversary S) b_ki :=
    ⟨⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g_exec ())⟩, hQB_prog⟩
  obtain ⟨c_A0, hLoadA0, hHaltsA0⟩ := hHaltsA
  have hCanonA0 := hCanonA c_A0 hLoadA0
  have hEqA_map : fb3aDecOptBool dOut_A <$>
      simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0) =
      simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0)) A_real := by
    unfold eqOnAnsAt at hEqA
    rw [fb3aEvalOracleRAM_eq_map_ramExec hLoadA0, simulateQ_map] at hEqA
    exact hEqA
  have hTotBnd0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun _ => true) t = true) P.qFuel1 := by
    refine (isQueryBoundP_map_iff _ (fb3aDecOptBool dOut_A) _).1 ?_
    rw [hEqA_map]
    exact aflIsQueryBoundP_restrictAnsAt_inr (fun _ => P.nAns0) (fun _ => true) A_real hTotA
  have hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k) := fun k => by
    refine (isQueryBoundP_map_iff _ (fb3aDecOptBool dOut_A) _).1 ?_
    rw [hEqA_map]
    exact aflIsQueryBoundP_restrictAnsAt_inr (fun _ => P.nAns0)
      (fun gq => decide (S1.kindOf gq = k)) A_real (hKindA k)
  obtain ⟨c₀, hLoad₀, _, _, _, _, _, _⟩ := fb3aRamLoad_unit_empty (r := P.regs) (w := P.w) (by omega)
  let ansK_w := hndlKeyIndAnsBudgetWords S b_ki P.n_ki
  have hSafeW := hndlProg_safe ansK_w (hndlKeyIndAnsBudgetWords_le_hndlKeyIndAnsChal S b_ki P.n_ki)
    E hKindChain hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 hTime hLoad₀
  obtain ⟨hHaltW, hCanW, hWdsW⟩ := fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_w)
    (fun kq => by cases kq <;> dsimp [ansK_w, hndlKeyIndAnsBudgetWords, hndlKeyIndAnsBudget] <;> omega)
    (Q := b_ki.q_total + (P.c_R1_cap + P.c_R2_cap)) hw11 (by omega) hLoad₀ hSafeW
  have hAdvK_words : KeyIndHndlMPrimRAMWithinWords ℓ S MP P.w P.n_ki T_exec D_B b_ki
      (P.c_R1_cap + P.c_R2_cap) W_R2_tot advK_ram.1.run :=
    ⟨⟨g_exec,
      aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQKi_exec,
      aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQMp_exec,
      ⟨4 * 2 ^ (P.w - 4), P.regs, P.prog, false, hProgBits,
        fun ⟨⟩ _ => ⟨hHaltW, hCanW, hWdsW, rfl⟩⟩, rfl⟩, hFit_prog⟩
  have hAdvK_mprim : KeyIndHndlMPrimRAMWithin ℓ Pt S MP P.w P.n_ki T_ki D_B b_ki cAdvK
      advK_ram.1.run := by
    let ansK_0 := hndlKeyIndAnsBudget S b_ki
    have hAns2_0 : ∀ kq : KeyIndQuery S, 2 ≤ ansK_0 kq := fun kq => by
      cases kq <;> dsimp [ansK_0, hndlKeyIndAnsBudget] <;> omega
    have hSafeExec0 := hndlProg_safe ansK_0 (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki)
      E hKindChain hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 hTime hLoad₀
    have hSafeKi0 := hndlProg_safe ansK_0 (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki)
      E hKindChain hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 (le_trans hTime hTLe) hLoad₀
    obtain ⟨⟨c₀_ex, hL_ex, hH_ex⟩, _, _⟩ :=
      fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_0) hAns2_0
        (Q := b_ki.q_total + (P.c_R1_cap + P.c_R2_cap)) hw11 (by omega) hLoad₀ hSafeExec0
    obtain ⟨hHaltKi, hCanKi, _⟩ :=
      fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_0) hAns2_0
        (Q := b_ki.q_total + cAdvK) hw11 (by omega) hLoad₀ hSafeKi0
    refine ⟨⟨g_exec,
      aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQKi_exec,
      isQueryBoundP_mono_nat
        (aflIsQueryBoundP_mono_pred
          (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQMp_exec) hcLe,
      ⟨4 * 2 ^ (P.w - 4), P.regs, P.prog, false, hProgBits, fun ⟨⟩ _ => ⟨hHaltKi, hCanKi, ?_⟩⟩,
      rfl⟩, hFit_prog⟩
    unfold eqOnAnsAt; dsimp only [g_exec]
    rw [fb3aEvalOracleRAM_eq_map_ramExec hL_ex, fb3aEvalOracleRAM_eq_map_ramExec hL_ex,
      simulateQ_map, simulateQ_map, ← simulateQ_ramExec_eq_of_halts_le hTLe hH_ex]
  have hSimEqR1 := hndlEvalKernel_r1_congr_eqOnAnsPred hPt MP hP hSpqr S1 hEqA hTotA hKindA hFitA
  let B₁ : OracleComp (unifSpec + BhGA S ℓ) Bool :=
    simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
      (P.R₁.evalKernel P.w RAMMacros.none ws₁
        (fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) () P.qFuel1)
  have hDeqB1 : deqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns P.w S ℓ b qStart) B_A B₁ :=
    hDeqBA.trans (deqOnAnsPred.of_eqOnAnsPred hSimEqR1.symm)
  have hKernelEq := hndlObsStateT_B_A_eq_evalKernel P S_R2 hPt MP hP hSpqr b b_ki qStart
    E.hTightAns E.hLenFit hKindChain hObsChain hBhTot hBhK1 hBhK0 hFitIO hCaps5_init
  have hStateT_deq : deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B_A).run st₀) >>= fb3aObsFinComp P S MP)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B₁).run st₀) >>= fb3aObsFinComp P S MP) := by
    unfold deqOnAnsAt
    rw [simulateQ_bind, simulateQ_bind]
    refine fb3aDeqS_bind_of_mem_support _ fun st₀ hst₀ => ?_
    exact deqOnAnsAt_stateT_of_deqOnAnsPred (hndlBhGoodAns P.w S ℓ b qStart)
      (hndlKeyIndAnsBudget S b_ki) (HndlObsInv P S MP b b_ki qStart) (fb3aObsHandleImpl P S MP)
      (hndlObsHandleImpl_fit_inv P S MP b b_ki qStart) hDeqB1 st₀
      (hndlObsInitComp_inv P S MP b b_ki qStart hObsChain hst₀)
      (fun _ _ => deqOnAnsAt.refl _ _)
  have hProgDeq := hndlProg_obs_deq hPt MP hP hSpqr E dOut_A hKindChain hObsChain
    hLoadA0 hHaltsA0 hCanonA0 hTotBnd0 hKindBnd0 hTime
  exact ⟨advK_ram, hAdvK_words, hAdvK_mprim,
    (deqOnAnsAt.of_eqOnAnsAt hKernelEq.symm).trans (hStateT_deq.trans hProgDeq.symm)⟩

end AbstractFlatHndlLinker

/-! ## §4. Concrete Flat 2-Stage CLI HNDL Handshake Linker (`flatLink_cli_hndl_keyInd`) -/

section ConcreteCliHndlKind

private theorem cli_sr1_le_bankSz_h {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {n : ℕ} (hw64 : 64 ≤ w)
    (hW_adapt : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) ≤
      bankSz w := by
  have hPow := gs_bankSz_mul_16 hw64
  have hWVal := gs_ramWidthOK_lt_two_pow hW_adapt
  have hMul : 16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) ≤
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
        sessionIOBound ℓ qep n + 1) * (w + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  omega

private theorem cli_ramWidthOK_adapt_h
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  let cBoth := CryptoVerification.E2E.bhAdapterCostBudget S b qStart qDR ℓ +
    CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart qDR ℓ
  have hRt : ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO ≤ ramTime cBoth qTot nIO :=
    gs_ramTime_mono_c (le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _))
  refine gs_ramWidthOK_mono ?_ hW
  dsimp only [cBoth, qTot, qDR, nIO] at hRt ⊢
  unfold cliAddrBudget CryptoVerification.E2E.Abstract.modelAddrBudget
    CryptoVerification.E2E.Abstract.cliTimeAdapted
  dsimp only; omega

private theorem allQueriesFit_cliGameAdversaryReassoc_guardPostCorrCli_h
    {S : Setup} {ℓ : ℕ} (n : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hFit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit n (cliGameAdversaryReassoc (guardPostCorrCli A)) := by
  let reassocImpl : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliGA S ℓ)) := fun q => match q with
    | .inl (.inl (.inl u)) => query (spec := unifSpec + BhCliGA S ℓ) (.inl u)
    | .inl (.inl (.inr kq)) => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inl (.inl kq)))
    | .inl (.inr cq) => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inl (.inr cq)))
    | .inr smq => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inr smq))
  have hMapFit : ∀ {α β : Type} (f : α → β) (c : OracleComp (unifSpec + BhCliGA S ℓ) α),
      AllQueriesFit n c → AllQueriesFit n (f <$> c) := by
    intro α β f c
    induction c using OracleComp.inductionOn with
    | pure _ => intro _; trivial
    | query_bind q mx ih =>
        intro hF; rcases q with u | gq
        · simp only [map_bind, AllQueriesFit, OracleComp.construct_query_bind] at hF ⊢
          exact fun v => ih v (hF v)
        · simp only [map_bind, AllQueriesFit, OracleComp.construct_query_bind] at hF ⊢
          exact ⟨hF.1, fun a => ih a (hF.2 a)⟩
  have hAux : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α)
      (corr : ℕ → Bool),
      AllQueriesFit n (simulateQ reassocImpl oa) →
      AllQueriesFit n (simulateQ reassocImpl ((simulateQ guardPostCorrCliStep oa).run corr)) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; trivial
    | query_bind q mx ih =>
        intro corr hF
        rcases q with ((u | kq) | cq) | ⟨i, sq⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, guardPostCorrCliStep, reassocImpl,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
            AllQueriesFit, query, OracleComp.construct_query_bind] at hF ⊢
          exact fun v => ih v corr (hF v)
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, guardPostCorrCliStep, reassocImpl,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
            AllQueriesFit, query, OracleComp.construct_query_bind] at hF ⊢
          exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, guardPostCorrCliStep, reassocImpl,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
            AllQueriesFit, query, OracleComp.construct_query_bind] at hF ⊢
          exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
        · rcases sq with sqL | P
          · have hRunEq :
                (simulateQ guardPostCorrCliStep
                  (liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
                    (.inr (i, .inl sqL))) >>= mx)).run corr =
                  if corr i = true then
                    (simulateQ guardPostCorrCliStep
                      (mx (CryptoVerification.E2E.bhSmDefaultWithSpqr (.inl sqL)))).run corr
                  else
                    liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
                      (.inr (i, .inl sqL))) >>=
                      fun r => (simulateQ guardPostCorrCliStep (mx r)).run corr := by
              rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
                guardPostCorrCliStep, StateT.run_bind, StateT.run_get, pure_bind]
              by_cases hc : corr i = true <;> simp [hc, StateT.run_lift]
            rw [hRunEq]
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, reassocImpl, AllQueriesFit, query,
              OracleComp.construct_query_bind] at hF
            by_cases hc : corr i = true
            · simp only [hc, ↓reduceIte]
              exact ih _ corr (hF.2 _)
            · simp only [hc, reassocImpl, AllQueriesFit, query]
              exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
          · have hRunEq :
                (simulateQ guardPostCorrCliStep
                  (liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
                    (.inr (i, .inr P))) >>= mx)).run corr =
                  liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
                    (.inr (i, .inr P))) >>= fun r =>
                      (simulateQ guardPostCorrCliStep (mx r)).run
                        (if r.isSome then Function.update corr i true else corr) := by
              rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
              change ((do
                let r ← StateT.lift (liftM (OracleSpec.query
                  (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P))))
                let r' ← (do
                  if r.isSome then modify (fun c => Function.update c i true)
                  return r)
                simulateQ guardPostCorrCliStep (mx r')) : StateT (ℕ → Bool) _ _).run corr = _
              rw [StateT.run_bind, StateT.run_lift, bind_assoc]
              refine bind_congr fun r => ?_
              rw [pure_bind]; cases r <;> simp [StateT.run_bind, StateT.run_modify]
            rw [hRunEq]
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, reassocImpl, AllQueriesFit, query,
              OracleComp.construct_query_bind] at hF ⊢
            exact ⟨hF.1, fun a =>
              ih a (if a.isSome then Function.update corr i true else corr) (hF.2 a)⟩
  have hSimEq : ∀ oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) Bool,
      cliGameAdversaryReassoc ⟨oa⟩ = simulateQ reassocImpl oa := fun oa =>
    congrArg (fun f => simulateQ f oa) (funext fun q => by
      rcases q with (((_ | _) | _) | _) <;> rfl)
  rw [hSimEq] at hFit ⊢
  change AllQueriesFit n (simulateQ reassocImpl
    (Prod.fst <$> (simulateQ guardPostCorrCliStep A.run).run (fun _ => false)))
  rw [simulateQ_map]
  exact hMapFit Prod.fst _ (hAux A.run (fun _ => false) hFit)

private theorem keyIndHndlMPrimRAMWithinWords_mono_D {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} {w n_ki T D₁ D₂ : ℕ} {bK : QueryBudget} {q_mprim W_mp : ℕ}
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool} (hD : D₁ ≤ D₂)
    (h : KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_ki T D₁ bK q_mprim W_mp oa) :
    KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_ki T D₂ bK q_mprim W_mp oa := by
  obtain ⟨⟨g, hQki, hQmp, ⟨Sp, r, p, dOut, hBits, hRun⟩, hEq⟩, hFit⟩ := h
  exact ⟨⟨g, hQki, hQmp, ⟨Sp, r, p, dOut, le_trans hBits hD, hRun⟩, hEq⟩, hFit⟩

private theorem keyIndHndlMPrimRAMWithin_mono_D {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} {w n_ki T D₁ D₂ : ℕ} {bK : QueryBudget} {q_mprim : ℕ}
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool} (hD : D₁ ≤ D₂)
    (h : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D₁ bK q_mprim oa) :
    KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D₂ bK q_mprim oa := by
  obtain ⟨⟨g, hQki, hQmp, ⟨Sp, r, p, dOut, hBits, hRun⟩, hEq⟩, hFit⟩ := h
  exact ⟨⟨g, hQki, hQmp, ⟨Sp, r, p, dOut, le_trans hBits hD, hRun⟩, hEq⟩, hFit⟩

set_option maxRecDepth 2048 in
/-- **Flat Bank-`0..3` CLI HNDL Handshake Word-RAM Lift (Raw + `2 ^ 29` Clean Caps):**
links any `(T_A, D_A)`-bounded native Word-RAM CLI adversary `A` through `hndlHop1Transducer`
(Bank 1, `.revealDhSecrets`-enabled, `SM.corr`-stripped) and `hndlKindWrapTransducer` (Bank 2,
`.revealDhSecrets`-forwarding) into a single flat `BoundedAdv (KeyIndAdversary S) b_ki` witness
`advK_ram` satisfying:
* exact raw advice cap **`512 * D_A + 470_200_000`** bits and clean power-of-2 cap
  **`ramLinkFactor * D_A + 2 ^ 29`** (`64 MiB`, adversary exponent **1**),
* split-aware time slack `T_exec + 64 * c_exec + 12 * W_exec ≤ cliTimeKi S ℓ qep b qStart qs T_A n_h`,
* `KeyIndHndlMPrimRAMWithinWords` + `KeyIndHndlMPrimRAMWithin`,
* exact `deqOnAnsAt (hndlKeyIndAnsBudget S b_ki)` to `hndlWrapKindRed Re.kindRed B_A`,
* exact `KeyInd1KeyHndlAdvantage` equality to `bhHndlKindRedWithSessionTracked (kemFailCoreTracker ...) ... B_A`,
* `InSecKeyInd1KeyHndlMPrim` upper bounds at both caps! -/
theorem flatLink_cli_hndl_keyInd_raw
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
      (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let n_h := hndlCliWireBound S b qStart n
    let b_ki := keyIndReductionBudget S qStart b
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
      realPEParams.C.F realPEParams.Q.K
    let B_A := cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)
    let advK_spec : KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (512 * D_A + 470200000) b_ki
        c_exec W_exec advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithin ℓ X25519Pt S MP w n_h T_ki (512 * D_A + 470200000) b_ki
        cAdvK advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (ramLinkFactor * D_A + 2 ^ 29) b_ki
        c_exec W_exec advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithin ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29) b_ki
        cAdvK advK_ram.1.run ∧
      KeyInd1KeyHndlAdvantage S P advK_spec = KeyInd1KeyHndlAdvantage S P advK_ram.1 ∧
      KeyInd1KeyHndlAdvantage S P advK_spec ≤
        InSecKeyInd1KeyHndlMPrim ℓ X25519Pt S MP w n_h T_ki (512 * D_A + 470200000) b_ki cAdvK ∧
      KeyInd1KeyHndlAdvantage S P advK_spec ≤
        InSecKeyInd1KeyHndlMPrim ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29)
          b_ki cAdvK := by
  intro P MP n_h b_ki T_ki cAdvK T B_A advK_spec
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let nAns := sessionGameAnsBound ℓ qep n_h
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
    x25519DecT x25519EncT b qStart qDR qInst
  have hPt : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := x25519Pt_fixed_width; intro p; rw [hEq p]; exact hk
  have ⟨hw64, hw192⟩ := hWin
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hSG := realSessionGroupAndKemOK hℓ
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n_h hW
  have hW_adapt := cli_ramWidthOK_adapt_h hW
  have hW_kind := gs_model_ramWidthOK_kind hW_model
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hProgBits, hCompA⟩, hFitA⟩ := hA_ram
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  -- Stage 1: `hndlHop1Transducer` + `HndlFB3AStage1Spec`
  let H1 := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hWin hS hℓ hW_adapt
  let R₁ := hndlHop1Transducer S ℓ qep b qStart qs w n_h hWin hS hℓ hW_adapt
  obtain ⟨hr₁, hRelocR1, hL1I, hL1H, hL1F, hTimeR1, hStepLe1, ⟨InvL1, hInit1, hHdl1, hFin1⟩,
      hAdv1⟩ := hndlHop1_flatStage1_bundle S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  obtain ⟨hTotA0, hKindA0, hEqBA0⟩ := hAdv1 A hA_inst hFitA
  let S1 : HndlFB3AStage1Spec S ℓ X25519Pt b qStart w n_h nAns nIO qTot
      (ramTime c1_exec qTot nIO) (adapterWire S ℓ) R₁ :=
    { K := 2, kindOf := bhQueryKind, counts := bhKindCounts b qStart qDR
      stepMax := hndlHop1StepMax w S ℓ b qStart nIO
      qInit := 0, qKind := fun _ => 1, qFin := 0, S_mem_card := H1.w0.S_mem
      Inv_loop := InvL1, hEncQ := fun _ => rfl, hInEnc := rfl
      hAOutEnc := fun _ => rfl, hOutDec := fun _ => rfl, hStepLe := hStepLe1
      hInitHalts := hInit1.1, hInitCanon := hInit1.2
      hHandle := fun qRem' rem snap gq hInv hPos hLen => by
        obtain ⟨h1, h2⟩ := hHdl1 qRem' rem snap gq hInv hPos hLen
        exact ⟨h1, fun c₀ hL => gs_ramCanonQueriesWhere_mono
          (fun _ _ ⟨bq, _, hLenB, hRaw, hBs⟩ => ⟨by dsimp only [nIO, n_h] at *; omega, bq, hBs⟩)
          _ (h2 c₀ hL)⟩
      hFin := hFin1 }
  -- Stage 2: `hndlKindWrapTransducer` + `hndlKindWrapTransducer_bundle`
  have hObl := @kindP6Obligations_spec17 X25519Pt _ _ _ _ _ S ℓ MP qep w n_h hWin b qStart qs
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hSG.plain_bound
  let res2 := hndlKindRes17 S ℓ MP qep w n_h hWin b qStart qs lawful_x25519Pt x25519Pt_fixed_width
    hS hW_kind hObl
  let R₂ := hndlKindWrapTransducer S ℓ MP qep w n_h hWin b qStart qs lawful_x25519Pt
    x25519Pt_fixed_width res2
  obtain ⟨S_R2, T_R2_tot, c2_exec, W_R2_tot, hr₂, hRelocR2, hL2Tot, hSR2, hc2Le, hBudR2,
      hChain0, hObs0, hB2⟩ :=
    hndlKindWrapTransducer_bundle S ℓ lawful_x25519Pt x25519Pt_fixed_width hS P
      realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta
      hP hSpqr hSG b qStart qs w n hWin hnMin hW_kind hObl
  -- Geometry, parameters, and numeric side conditions
  have hPow := gs_bankSz_mul_16 hw64
  have hNIOLt : 16 * nIO + 16 < bankSz w :=
    gs_model_nIO_lt_bankSz S ℓ qep b qStart qs w
      (CryptoVerification.E2E.Abstract.cliTimeAdapted S ℓ qep b qStart qs T_A n_h) n_h hw64 hW_model
  have hnLeAns : n_h ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  let slotWords : ℕ := max (wordsFor w (nIO + nAns) + 1) 4
  have hSlotFit : 8 * slotWords ≤ bankSz w := by
    have hW1 := wordsFor_le_self w (nIO + nAns)
    have hBank64 : 32 ≤ bankSz w := by
      have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    dsimp only [slotWords]; clear * - hW1 hBank64 hNIOLt hnAnsLeIO; omega
  let G_geom : FB3AGeom w slotWords := ⟨hw64, hw192, le_max_right _ _, hSlotFit⟩
  have hSR1Le : ramTime c1_exec qTot nIO ≤ bankSz w := cli_sr1_le_bankSz_h hw64 hW_adapt
  have hSR2Le : S_R2 ≤ bankSz w := gs_model_sr2_le_bankSz hw64 hW_kind hSR2
  let P_fb : FB3AParams :=
    ⟨w, slotWords, n_h, n_h, nAns, nIO, nAns, qTot, 0, c2_exec,
     min b_ki.q_ro b_ki.q_total, min S.N_send_tot b_ki.q_total,
     min S.N_recv_tot b_ki.q_total, min b_ki.q_on b_ki.q_total,
     b_ki.q_total, qTot, bhKindCounts b qStart qDR 0, bhKindCounts b qStart qDR 1,
     r_A, p_A, R₁, hr₁, R₂, hr₂⟩
  let tR1_sum := R₁.tInit + (∑ k : Fin 2, S1.counts k * S1.stepMax k) + R₁.tFin
  let T_exec := T_A + fb3aStepGlueA n_h nAns w * qTot + 2 * tR1_sum +
    fb3aStepGlueBh nIO nAns * qTot +
    22 * nIO + 2 * T_R2_tot + 12 * c2_exec + 140 * b_ki.q_total + 450
  have hT_sl : T_exec + 64 * c2_exec + 12 * W_R2_tot ≤ T_ki := by
    have hClassic := fb3aTimeSlack_le_cliTimeKi S ℓ qep b qStart qs w n_h T_A tR1_sum T_R2_tot
      c2_exec W_R2_tot hw192 hTimeR1 hBudR2
    dsimp only [T_exec, T_ki, nAns, nIO, qTot, qDR, b_ki] at hClassic ⊢; omega
  have hcLe : 0 + c2_exec ≤ cAdvK := by
    have h2 : c2_exec ≤ modelAdvKMPrimCap S ℓ qep b qStart qs := le_trans hc2Le (Nat.min_le_left _ _)
    unfold cAdvK cliAdvKMPrimCap; dsimp only; clear * - h2; omega
  -- Stage-2 `B_A` bounds & `FB3ACapsFiveOK`
  have hA_strip := cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA_inst
  have hFitA_strip := allQueriesFit_cliGameAdversaryReassoc_guardPostCorrCli_h n_h A hFitA
  obtain ⟨hTgt_strip, hBh_strip⟩ := cliDslBA_hop1_perInstanceQueryBounds S ℓ (guardPostCorrCli A)
    b qStart qs hA_strip
  have hFitIOBA := (cliDslBA_hop1_allQueriesFit S ℓ qep n_h b qStart (guardPostCorrCli A)
    hFitA_strip).1
  have hFitKiBA := allBhKiQueriesFit_cliDslBA_hop1 S ℓ qep n_h b qStart (guardPostCorrCli A)
    hFitA_strip
  obtain ⟨hBhTot0, hBhK0, hBhK1⟩ := gs_bhTargetAdvPerInstanceBounded_to_flat hBh_strip
  have hBhTot : IsQueryBoundP B_A
      (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) qTot :=
    aflIsQueryBoundP_mono_pred
      (fun q hq => by rcases q with _ | _ <;> simp [liftPred, isGameQuery] at hq ⊢) B_A hBhTot0
  have hHaltedBA : HaltedTargetAdvPerInstanceBounded B_A b qStart qs := hTgt_strip
  obtain ⟨oa_resamp, hQB_res, hFit_res, hEq_res, hDeqRe⟩ := hB2 B_A hHaltedBA hFitIOBA hFitKiBA
  have hCaps5_init := hndlCapsFiveOK_of_resamp b_ki n_h c2_exec oa_resamp
    (simulateQ (simMPrimAdv ℓ X25519Pt MP (keyIndSpec S))
      (R₂.evalKernel w RAMMacros.none (kindWire S ℓ X25519Pt) (fun _ => B_A) () qTot))
    hQB_res hFit_res hEq_res
  -- Assemble `E : HndlProgEnv` and invoke `flatBank3Abort_hndl_keyInd_link_slack`
  have hMC := gs_model_capsFit S ℓ qep b qStart qs w n_h c2_exec hw64 hW_kind hc2Le
  have hLenA : p_A.length < 2 ^ w := by
    have h1 := gs_ramProgram_len_le_bits p_A
    unfold Fits ramLinkFactor at hFitsD
    clear * - h1 hProgBits hFitsD; omega
  have hL1I' : R₁.initP.length ≤ 340 := hL1I
  have hL1H' : R₁.handleP.length ≤ 91390 := hL1H
  have hL1F' : R₁.finishP.length ≤ 114 := hL1F
  have hL2Tot' : R₂.initP.length + R₂.handleP.length + R₂.finishP.length ≤ 600300 := hL2Tot
  have hPCImm : 28 * (R₁.initP.length + R₁.handleP.length + R₁.finishP.length +
      R₂.initP.length + R₂.handleP.length + R₂.finishP.length) + 12 * D_A + 2000 < immCapC := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    unfold Fits ramLinkFactor at hFitsD; unfold immCapC
    clear * - hL1I' hL1H' hL1F' hL2Tot' hFitsD hPow192; omega
  have hDB_raw : 512 * D_A + relocTransducer1BitsTight R₁ + relocTransducer1BitsTight R₂ + 200000 ≤
      512 * D_A + 470200000 := by
    have h1 : relocTransducer1BitsTight R₁ ≤ 129000000 := hRelocR1
    have h2 : relocTransducer1BitsTight R₂ ≤ 341000000 := hRelocR2
    clear * - h1 h2; omega
  have hRawLeFlat : 512 * D_A + 470200000 ≤ ramLinkFactor * D_A + 2 ^ 29 := by
    unfold ramLinkFactor; clear * -; omega
  let E : HndlProgEnv b b_ki qStart P_fb G_geom (adapterWire S ℓ) (ramTime c1_exec qTot nIO)
      S_R2 S1 :=
    { hSR1Le := hSR1Le, hSR2Le := hSR2Le
      hDecEncG := fun gq =>
        ⟨by rcases gq with a | b' <;> [change 1 ≤ (false :: BitCodec.encode a).length;
              change 1 ≤ (true :: BitCodec.encode b').length] <;> simp,
         by simpa using lawful_bhCliGA_domain S ℓ gq []⟩
      hLenA := hLenA
      hLen40_R1 := ⟨by dsimp only [P_fb]; clear * - hL1I'; omega,
        by dsimp only [P_fb]; clear * - hL1H'; omega,
        by dsimp only [P_fb]; clear * - hL1F'; omega⟩
      hLen40_R2 := ⟨by dsimp only [P_fb]; clear * - hL2Tot'; omega,
        by dsimp only [P_fb]; clear * - hL2Tot'; omega,
        by dsimp only [P_fb]; clear * - hL2Tot'; omega⟩
      hnKiFit := by dsimp only [P_fb]; clear * - hPow hNIOLt hnLeAns hnAnsLeIO; omega
      hLenFit := by dsimp only [P_fb]; clear * - hPow hNIOLt hnAnsLeIO; omega
      hLen0Fit := by dsimp only [P_fb]; clear * - hPow hNIOLt hnLeAns hnAnsLeIO; omega
      hTightAns := fun gq => hndlBhAnsBudget_le_sessionGameAnsBound S ℓ qep b qStart n gq
      hSlot0 := le_trans (Nat.add_le_add_right (wordsFor_mono w
        (by dsimp only [P_fb]; clear * - hnLeAns hnAnsLeIO; omega)) 1) (le_max_left _ _)
      hSlot1 := le_max_left _ _
      hCapsFit := ⟨hMC.2.2.2.2.2.2.1, Nat.pos_of_ne_zero (by positivity), hMC.1,
        hMC.2.1, hMC.2.2.1, hMC.2.2.2.1, hMC.2.2.2.2.1, hMC.2.2.2.2.2.1,
        hMC.2.2.2.2.2.2.1, hMC.2.2.2.2.2.2.2.1, hMC.2.2.2.2.2.2.2.2⟩ }
  have hTLe : T_exec ≤ T_ki := by clear * - hT_sl; omega
  obtain ⟨advK_ram, hAdvK_words_raw, hAdvK_mprim_raw, hDeqKernel⟩ :=
    flatBank3Abort_hndl_keyInd_link_slack (D_A := D_A) (D_B := 512 * D_A + 470200000)
      (T_exec := T_exec) P_fb G_geom hPt MP hP hSpqr b b_ki qStart (adapterWire S ℓ)
      (ramTime c1_exec qTot nIO) S_R2 S1 E (le_trans (Nat.le_add_right _ _) hProgBits)
      hPCImm hDB_raw
      ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, Nat.min_le_left _ _⟩
      dOut_A hTLe hcLe hChain0 hObs0 (cliGameAdversaryReassoc A)
      hHaltsA hCanonA hEqA
      (aflIsQueryBoundP_mono_pred
        (fun t ht => by cases t with | inl _ => cases ht | inr _ => rfl) _ hTotA0)
      (fun k => aflIsQueryBoundP_mono_pred
        (fun t ht => by cases t with | inl _ => cases ht | inr _ => exact ht) _ (hKindA0 k))
      hFitA B_A (deqOnAnsPred.of_eqOnAnsPred (hEqBA0 X hP)) hBhTot hBhK1 hBhK0 hFitIOBA
      hCaps5_init le_rfl
  -- Bridge advantage equality and clean `2 ^ 29` caps
  have hQB_wrap := hndlWrapKindRed_redsHalted_queryBounded S ℓ P realPEParams.C realPEParams.Q.K
    qep x25519DecT x25519EncT hP.toWellFormedPrimitivesδ b qStart qs B_A hHaltedBA
  have hAdvEq : KeyInd1KeyHndlAdvantage S P advK_spec = KeyInd1KeyHndlAdvantage S P advK_ram.1 :=
    (hndlWrapKindRed_redsHalted_adv_eq_tracked S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT hP.toWellFormedPrimitivesδ b qStart qs B_A hHaltedBA).symm.trans
    (keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt hP hQB_wrap advK_ram.2
      (hDeqRe.trans ((deqOnAnsAt.of_eqOnAnsAt hEq_res).trans hDeqKernel)))
  have hAdvK_words_raw' : KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (512 * D_A + 470200000)
      b_ki c2_exec W_R2_tot advK_ram.1.run := by simpa [P_fb] using hAdvK_words_raw
  have hAdvK_mprim_flat := keyIndHndlMPrimRAMWithin_mono_D hRawLeFlat hAdvK_mprim_raw
  exact ⟨T_exec, c2_exec, W_R2_tot, advK_ram, hT_sl, by simpa using hcLe,
    hAdvK_words_raw', hAdvK_mprim_raw,
    keyIndHndlMPrimRAMWithinWords_mono_D hRawLeFlat hAdvK_words_raw', hAdvK_mprim_flat, hAdvEq,
    hAdvEq.le.trans (le_inSecKeyInd1KeyHndlMPrim (MP := MP) advK_ram hAdvK_mprim_raw),
    hAdvEq.le.trans (le_inSecKeyInd1KeyHndlMPrim (MP := MP) advK_ram hAdvK_mprim_flat)⟩

/-- **Clean Headline Corollary — Flat Bank-`0..3` CLI HNDL Handshake Bound:**
for every `(T_A, D_A)`-bounded native Word-RAM CLI adversary `A`, bounds
`KeyInd1KeyHndlAdvantage S P ⟨bhHndlKindRedWithSessionTracked ... B_A⟩` directly by
`InSecKeyInd1KeyHndlMPrim` at **`D_B = ramLinkFactor * D_A + 2 ^ 29`** (`64 MiB`, adversary
exponent **1**), `T_ki = cliTimeKi ... n_h`, and `cAdvK = cliAdvKMPrimCap ...`. -/
theorem flatLink_cli_hndl_keyInd
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
      (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let n_h := hndlCliWireBound S b qStart n
    let b_ki := keyIndReductionBudget S qStart b
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
      realPEParams.C.F realPEParams.Q.K
    let B_A := cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)
    KeyInd1KeyHndlAdvantage S P
        ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
          x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩ ≤
      InSecKeyInd1KeyHndlMPrim ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29)
        b_ki cAdvK := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hBound⟩ :=
    flatLink_cli_hndl_keyInd_raw S ℓ hS X hP qep hℓ b qStart qs w n T_A D_A hWin hnMin hW
      hFitsD A hA_inst hA_ram
  exact hBound

end ConcreteCliHndlKind

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRam
