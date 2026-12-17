/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv -- proof-setup: allow-public-import FB3AParams, FB3AGeom, FB3AStage1Spec, fb3aStepGlueA, fb3aStepGlueBh, fb3aStepGlueR1Mp, SixCaps, KindChainWithin, KindObsChain appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import KeyIndMPrimRAMWithinWords, KeyIndMPrimSharedRoWitness, KindNoHkdfChain, BhAnsWordWFSat, bhAnsBudgetTight, deqOnAnsAt, deqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import KindChainWithin, KindObsChain appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit -- proof-setup: allow-public-import AllQ appears in public FB3ACapsFiveOK signature
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz, immCapC appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt, clsPredTwoSum appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr
import ProofLib.Solvers

/-!
# Flat Bank-`0..3` Catch-C Abort + Per-Kind + Split-Time 2-Stage Linker (`FlatBank3Abort`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Closes the flat 2-stage banked linking contract (`flatBank3Abort_keyInd_link_slack`,
`fb3aCapsFiveOK_of_resamp`, `fb3aTimeSlack_le_cliTimeKi`) for Catch-C early-aborting +
per-kind `(c0, c1)` + split-aware time + `KindObsChain` + unconditional 6-cap transducers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMCfg RAMData
  RAMInstr RAMMacros RAMProgram RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMSnapshot RAMStep
  ShortAnsAt TransducerWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM
  evalRAMPhase linkOverhead packBits ramCanonQueriesWhere ramInstrPreCost
  ramLoad ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramTime restrictAnsAt
  runRAMHandleLoop stepFuel supportAnsAt unpackWords wordsFor)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  KeyIndResponse QueryBounded QueryBudget Setup isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndRoQuery isKeyIndSendQuery keyIndSpec primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open CryptoVerification.E2E (bhQueryKind keyIndReductionBudget)
open CryptoVerification.E2E.RAM (BhG bhGame kindWire)
open CryptoVerification.E2E.Abstract (AllMPrimKeyIndQueriesFit BhGA KeyIndMPrimProgQueryBounded
  KeyIndMPrimProgRAMWithin KeyIndMPrimRAMWithin MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliTimeAdapted cliTimeKi isMPrimKeyIndQuery modelStepCostMin modelTimeKi mprimAnsBudget
  sessionGameAnsBound sessionIOBound simMPrimAdv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allQ_bind allQ_map allQ_query
  allQ_query_bind_iff allQ_simulateQ)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  KeyIndMPrimRAMWithinWords KeyIndMPrimSharedRoWitness KindNoHkdfChain NoMPrimHkdfFree
  RAMPhaseMPrimWordsAt bhAnsBudgetTight deqOnAnsAt deqOnAnsAt_stateT_of_deqOnAnsPred deqOnAnsPred
  eqOnAnsPred keyInd1KeyRealMPrimAdvantage_eq_realAdvantage_of_noHkdfFree
  keyInd1KeyRoMPrimSharedAdvantage_eq_roAdvantage_of_noHkdfFree noMPrimHkdfFree_map_iff
  restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (KindChainWithin KindLoopWithin
  KindObsChain KindObsLoop RAMPhaseMPrimCountAt ramMPrimCountAt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz immCapC)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt clsPredTwoSum
  packBits_nil ramRunHaltsAt_of_supportAnsAt supportAnsAt_subset_support)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred ramExec)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (np_ramRunHaltsAt_iff
  restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflAllQ_bind_drop
  aflAllQ_liftM_prob_mem aflAllQ_restrictAnsAt aflIsQueryBoundP_bind_drop
  aflIsQueryBoundP_liftM_prob_mem aflIsQueryBoundP_min aflIsQueryBoundP_mono_nat
  aflIsQueryBoundP_mono_pred aflIsQueryBoundP_of_eq aflIsQueryBoundP_of_ramMPrimCountAt
  aflIsQueryBoundP_restrictAnsAt_inr aflIsQueryBoundP_restrictHonest_of_restrictAnsAt
  aflMap_liftM_probComp aflOracleComp_map_subtype_val_inj aflPost_of_some_mem_support_ramExec
  aflSimulateQ_restrictAnsAt_liftM_probComp aflSimulateQ_restrictAnsPred_liftM_probComp)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3ACapCls FB3AGeom FB3AParams
  fb3aCapPred kiSubCls)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps (queryBounded_and_fit_prog_direct)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (CapsFiveOK SafeFrom SixCaps
  bhDfltWF bhDfltWF_short_and_wf capsFiveOK_of_resamp runRestrictedSixCaps runRestrictedSixCaps_bind_eq_of_bounds
  runRestrictedSixCaps_pure runRestrictedSixCaps_query_inl runRestrictedSixCaps_query_inr
  safeFrom_to_phase_certs shortAnsNonemptyAt_mprim_keyInd simulateQ_ramExec_eq_of_halts_le
  stepBhCounts stepSixCaps)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsState
  fb3aDeqS_bind_of_mem_support fb3aNone_not_mem_support_ramExec_of_halts fb3aObsFinComp
  fb3aObsHandleImpl fb3aObsInitComp fb3aRamMPrimCountAt_mono_ans fb3aRamRunHaltsAt_mono_ans_mem
  fb3aRunPhaseCapMP fb3aSimMPrimShort fb3aSimulateQ_evalRAMPhase_eq_ramExec
  fb3aSimulateQ_restrictAnsAt_runPhaseCapMP fb3aSimulateQ_simMPrimShort
  fb3aSupport_runPhaseCapMP_subset)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (fb3aHonestW fb3aObsLiftImpl
  fb3aStepGlueBh fb3aStepGlueR1Mp)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv (FB3AProgEnv FB3AStage1Spec
  fb3aDecOptBool fb3aEvalOracleRAM_eq_map_ramExec fb3aProg_obs_deq fb3aProg_safe
  fb3aRamLoad_unit_empty fb3aRunRAMHandleLoop_pure fb3aRunRAMHandleLoop_query_inl
  fb3aRunRAMHandleLoop_query_inr_succ fb3aStepGlueA)

local notation:max "WBH " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + BhGA S ℓ
local notation:max "WKI " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "OComp " sp:arg => OracleComp (unifSpec + sp)
local notation:max "SimAns " sp:arg b:arg => simulateQ (restrictAnsAt (spec := sp) b)
local notation:max "AnsBH " ℓ:arg Pt:arg S:arg =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
local notation:max "AnsKI " ℓ:arg Pt:arg S:arg =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)
local notation:max "OCAnsKI " S:arg =>
  OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
local notation:max "BitPair " S:arg => BitCodec (Sigma (OracleSpec.Range S))
local notation:max "SimHon " w:arg S:arg ℓ:arg Pt:arg => simulateQ (restrictHonest (fb3aHonestW w S ℓ Pt))
local notation:max "SimMP " ℓ:arg Pt:arg MP:arg sp:arg => simulateQ (simMPrimAdv ℓ Pt MP sp)
local notation:max "AnsKI20 " ℓ:arg => ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)
local notation:max "BhWF " w:arg S:arg ℓ:arg =>
  fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧ BhAnsWordWFSat w S ℓ q a

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff

/-! ## §1. `bhDfltWF`, `CapsFiveOK`, `fb3aSimMPrimShort`, & `runRestrictedSixCaps` Helpers -/

section FoundationalHelpers

private theorem fb3aPost_of_mem_support_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitPair spec]
    {r w t_act t_decl Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {fuel : ℕ}
    (hLoad : ramLoad w snap bs = some c₀) (hLe : t_act ≤ t_decl)
    (hH : ramRunHaltsAt spec w p t_act Q S ansB memOK post fuel c₀)
    {out : List Bool} {snap' : RAMSnapshot r}
    (hMem : (out, snap') ∈ support (SimAns spec ansB
      (evalRAMPhase (spec := spec) w RAMMacros.none p t_decl snap bs))) :
    post out snap' := by
  rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad hLe hH, support_map, Set.mem_image] at hMem
  obtain ⟨o, ho, hEq⟩ := hMem
  cases o with
  | none => exact False.elim (fb3aNone_not_mem_support_ramExec_of_halts hH ho)
  | some oc =>
      rcases oc with ⟨out', c_end⟩; simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
      exact aflPost_of_some_mem_support_ramExec hH ho


/-- Remaining 5 `KeyInd` query caps + `n_ki` length bound on a `specAnsAt (keyIndSpec S)`
computation (used to show Bank-2's syntactic 6-cap guards never fire on `B_A`). -/
abbrev FB3ACapsFiveOK {S : Setup} {ansK : KeyIndQuery S → ℕ} {α : Type}
    (n_ki : ℕ) (caps : SixCaps)
    (Y : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) α) : Prop :=
  CapsFiveOK n_ki caps Y

/-- Derive `FB3ACapsFiveOK` from a resampled adversary `oa_resamp` satisfying `QueryBounded` +
`AllGameQueriesFit` + `eqOnAnsAt` with `simMPrimAdv (R₂.evalKernel B_A)`. -/
theorem fb3aCapsFiveOK_of_resamp {S : Setup}
    (b_ki : QueryBudget) (n_ki c_R2_cap : ℕ)
    (oa_resamp oa_target : OComp (keyIndSpec S) Bool)
    (hQB : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki)
    (hFit : AllGameQueriesFit n_ki oa_resamp)
    (hEq : eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp oa_target) :
    FB3ACapsFiveOK n_ki
      (c_R2_cap, min b_ki.q_ro b_ki.q_total, min S.N_send_tot b_ki.q_total,
       min S.N_recv_tot b_ki.q_total, min b_ki.q_on b_ki.q_total, b_ki.q_total)
      (SimAns (keyIndSpec S) (keyIndAnsBudget S) oa_target) :=
  capsFiveOK_of_resamp b_ki n_ki c_R2_cap oa_resamp oa_target hQB hFit hEq

private theorem fb3aRunRestrictedSixCaps_no_none {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α β : Type} {Z₁ : OracleComp (unifSpec + MainSecurity.specAnsAt (WKI ℓ Pt S) (ansBudgetSum (mprimAnsBudget ℓ) ansK)) α}
    {c_Z1 : ℕ} {caps : SixCaps}
    (hMp : IsQueryBoundP Z₁ (fun q => q matches .inr (.inl _)) c_Z1) (hcLe : c_Z1 ≤ caps.1)
    {K_un : α → OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) β}
    (hCaps5 : FB3ACapsFiveOK n_ki caps (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un)) :
    none ∉ support (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) (runRestrictedSixCaps n_ki Z₁ caps)) := by
  intro ho; obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5
  have hNoNone := runRestrictedSixCaps_bind_eq_of_bounds n_ki hPt MP hP hSpqr ansK true Z₁
    (K_cap := fun _ _ => pure false) (K_un := fun _ => pure false) hMp hcLe
    ⟨aflIsQueryBoundP_bind_drop bRo, aflIsQueryBoundP_bind_drop bSd, aflIsQueryBoundP_bind_drop bRc,
     aflIsQueryBoundP_bind_drop bOn, aflIsQueryBoundP_bind_drop bTt, aflAllQ_bind_drop bAll⟩ (fun _ _ _ _ _ => rfl)
  have key := congrArg (fun c => true ∈ support c) hNoNone
  simp only [mem_support_bind_iff] at key
  obtain ⟨_, _, hF⟩ := key.mp ⟨none, ho, by simp⟩; simp at hF

end FoundationalHelpers

/-! ## §2. Bank-2 Observational Cap-Freedom, `FB3AObsInv`, & `SafeFrom → PhaseCerts` -/

section ObsCapFreedomAndCerts

private def FB3AObsInv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt) : FB3AObsState P → Prop
  | none => True
  | some (snap, _, fuel_bh, c0, c1) => KindObsLoop S ℓ MP P.w P.nIO P.R₂ fuel_bh c0 c1 snap

private theorem fb3aObsInitComp_inv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (hObs : KindObsChain S ℓ MP P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap P.R₂)
    {st₀ : FB3AObsState P}
    (hMem : st₀ ∈ support (SimAns (keyIndSpec S) (keyIndAnsBudget S) (fb3aObsInitComp P S MP))) :
    FB3AObsInv P S MP st₀ := by
  unfold fb3aObsInitComp at hMem; rw [simulateQ_bind, mem_support_bind_iff] at hMem
  obtain ⟨o, ho, hRest⟩ := hMem
  cases o with
  | none => simp only [simulateQ_pure] at hRest; supp_solve [FB3AObsInv]
  | some p =>
      rcases p with ⟨⟨aBits, snap₀⟩, caps₁⟩
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest; subst hRest
      exact hObs (aBits, snap₀) (fb3aSupport_runPhaseCapMP_subset P.n_ki MP (keyIndAnsBudget S) _ _ ho)

private theorem fb3aObsHandleImpl_fit_inv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (gq : (BhGA S ℓ).Domain) (st : FB3AObsState P) (hInv : FB3AObsInv P S MP st) :
    ∀ x ∈ support (SimAns (keyIndSpec S) (keyIndAnsBudget S) ((fb3aObsHandleImpl P S MP gq).run st)),
      (ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq x.1 ∧ BhAnsWordWFSat P.w S ℓ gq x.1) ∧
        FB3AObsInv P S MP x.2 := by
  have hDflt := bhDfltWF_short_and_wf (w := P.w) (ansB := bhAnsBudgetTight S ℓ)
    (fun q => by rcases q with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> (dsimp [bhAnsBudgetTight]; omega)) gq
  intro x hx
  cases st with
  | none =>
      simp only [fb3aObsHandleImpl, StateT.run_mk, simulateQ_pure] at hx
      supp_solve [FB3AObsInv]
  | some lv =>
      rcases lv with ⟨snap, caps, fuel_bh, c0, c1⟩
      dsimp only [fb3aObsHandleImpl, StateT.run_mk] at hx
      split_ifs at hx with hGq
      · cases hSB : stepBhCounts fuel_bh c0 c1 gq with
        | none => rw [hSB] at hx; simp only [simulateQ_pure] at hx; supp_solve [FB3AObsInv]
        | some fc =>
            rcases fc with ⟨fuel', c0', c1'⟩; rw [hSB] at hx
            have hBhUnp : fuel_bh = fuel' + 1 ∧ (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) ∧
                c0' = (if bhQueryKind gq = 1 then c0 else c0 - 1) ∧
                  c1' = (if bhQueryKind gq = 1 then c1 - 1 else c1) := by
              unfold stepBhCounts at hSB; split_ifs at hSB with hf0 hk1 hc1 hc0 <;> simp at hSB
              all_goals (obtain ⟨rfl, rfl, rfl⟩ := hSB; refine ⟨by omega, ?_, by simp [hk1], by simp [hk1]⟩; simp [hk1]; omega)
            rw [simulateQ_bind, mem_support_bind_iff] at hx; obtain ⟨o, ho, hRest⟩ := hx
            cases o with
            | none => simp only [simulateQ_pure] at hRest; supp_solve [FB3AObsInv]
            | some p =>
                rcases p with ⟨⟨out_R, snap'⟩, caps'⟩; dsimp only at hRest
                split_ifs at hRest with hBad
                · simp only [simulateQ_pure] at hRest; supp_solve [FB3AObsInv]
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
                  subst hRest
                  dsimp only [FB3AObsInv] at hInv ⊢; rw [hBhUnp.1] at hInv
                  obtain ⟨_, ⟨ans, hEncAns, hDecEq⟩, hOLe, hWF, hLoop'⟩ :=
                    hInv gq hGq hBhUnp.2.1 (out_R, snap')
                    (fb3aSupport_runPhaseCapMP_subset P.n_ki MP (keyIndAnsBudget S) _ _ ho)
                  rw [← hBhUnp.2.2.1, ← hBhUnp.2.2.2] at hLoop'
                  refine ⟨⟨?_, hWF⟩, hLoop'⟩; unfold ShortAnsAt
                  rw [hDecEq, hEncAns, List.length_append]; omega
      · simp only [simulateQ_pure] at hx; supp_solve [FB3AObsInv]

private theorem fb3aObsStateT_loop_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S_R2 : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hAnsLe : ∀ q : (WKI ℓ Pt S).Domain,
      AnsKI ℓ Pt S q ≤ AnsKI20 ℓ q)
    (hPhaseMpBound : ∀ {p_R : RAMProgram P.R₂.r} {t_act t_decl Q_R c_mp : ℕ}
      {post_R : List Bool → RAMSnapshot P.R₂.r → Prop} {snap : RAMSnapshot P.R₂.r} {bs : List Bool},
      t_act ≤ t_decl →
      RAMPhaseHaltsStepAt (WKI ℓ Pt S) P.w p_R t_act Q_R S_R2
        (AnsKI20 ℓ) (fun s => ∀ a ∈ s, a < S_R2) post_R snap bs →
      RAMPhaseMPrimCountAt (WKI ℓ Pt S) P.w p_R t_act c_mp
        (AnsKI20 ℓ) snap bs →
      IsQueryBoundP (SimAns (WKI ℓ Pt S) (AnsKI ℓ Pt S)
        (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none p_R t_decl snap bs))
        (fun q => q matches .inr (.inl _)) c_mp)
    (X : OComp (BhG S ℓ) Bool) {snap : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem : ℕ}
    (hQT : IsQueryBoundP X (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) fuel_bh)
    (hQK1 : IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) c1)
    (hQK0 : IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) c0)
    (hFit : AllGameQueriesFit P.nIO X)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem snap)
    (hObsLoop : KindObsLoop S ℓ MP P.w P.nIO P.R₂ fuel_bh c0 c1 snap)
    (hcLe : c_R_rem ≤ caps.1)
    (hC5 : FB3ACapsFiveOK P.n_ki caps
      (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
        (SimAns (WKI ℓ Pt S) (AnsKI ℓ Pt S)
          (runRAMHandleLoop (W_chal := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.handleP
            (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ)) (bhGame S ℓ) (kindWire S ℓ Pt).cAOut X fuel_bh snap >>= fun p =>
              evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.finishP P.R₂.tFin p.2 (BitCodec.encode p.1) >>= fun q =>
              pure (decodeOrDefault false q.1))))) :
    SimAns (keyIndSpec S) (keyIndAnsBudget S)
      (((simulateQ (fb3aObsLiftImpl P MP) X).run (some (snap, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) =
    simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
      (SimAns (WKI ℓ Pt S) (AnsKI ℓ Pt S)
        (runRAMHandleLoop (W_chal := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.handleP
          (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ)) (bhGame S ℓ) (kindWire S ℓ Pt).cAOut X fuel_bh snap >>= fun p =>
            evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.finishP P.R₂.tFin p.2 (BitCodec.encode p.1) >>= fun q =>
            pure (decodeOrDefault false q.1))) := by
  let ansK := keyIndAnsBudget S
  let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsKI ℓ Pt S
  let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  induction X using OracleComp.inductionOn generalizing snap caps fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem with
  | pure b_out =>
      simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind, StateT.run_pure, simulateQ_pure] at hC5 ⊢
      obtain ⟨tF, cF, _, htFDecl, _, hcFLe, _, hHF, _, hCntF, _⟩ :=
        (by cases fuel_bh with | zero => exact hLoop b_out | succ _ => exact hLoop.1 b_out :
          ∃ tF cF wF, tF ≤ P.R₂.tFin ∧ tF ≤ T_R_rem ∧ cF ≤ c_R_rem ∧ wF ≤ W_R_rem ∧
            RAMPhaseHaltsStepAt (WKI ℓ Pt S) P.w P.R₂.finishP tF tF S_R2 (AnsKI20 ℓ) (fun touched => ∀ a ∈ touched, a < S_R2) (fun _ _ => True) snap (BitCodec.encode b_out) ∧
            RAMPhaseCanonQueriesWhere (WKI ℓ Pt S) P.w (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq) P.R₂.finishP tF (AnsKI20 ℓ) snap (BitCodec.encode b_out) ∧
            RAMPhaseMPrimCountAt (WKI ℓ Pt S) P.w P.R₂.finishP tF cF (AnsKI20 ℓ) snap (BitCodec.encode b_out) ∧
            RAMPhaseMPrimWordsAt (WKI ℓ Pt S) P.w P.R₂.finishP tF wF (AnsKI20 ℓ) snap (BitCodec.encode b_out))
      unfold fb3aObsFinComp
      rw [simulateQ_bind, fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps]
      simp only [simulateQ_bind] at hC5 ⊢
      refine Eq.trans (OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by rcases o with _ | ⟨⟨_, _⟩, _⟩ <;> simp)
        (runRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _
          (hPhaseMpBound htFDecl hHF hCntF) (le_trans hcFLe hcLe) hC5 fun _ _ _ _ _ => rfl)
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hQT hQK1 hQK0
      rcases t with u | gq
      · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc,
          simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.input_query, OracleQuery.cont_query, id_map] at hC5 ⊢
        have hL : ∀ st : FB3AObsState P, SimAns (keyIndSpec S) ansK ((fb3aObsLiftImpl P MP (.inl u)).run st) =
            ((liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) : OracleComp _ _) >>= fun v => pure (v, st)) := fun _ => rfl
        have hR : simulateQ simS (SimAns (WKI ℓ Pt S) ansB
            (HasQuery.query (spec := unifSpec + WKI ℓ Pt S) (m := OracleComp _) (.inl u))) =
            (liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) : OracleComp _ _) := by
          rw [simulateQ_HasQuery_query]; dsimp only [restrictAnsAt]
          rw [simulateQ_HasQuery_query]; rfl
        rw [hR] at hC5; obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hC5
        change IsQueryBoundP ((liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) : OracleComp _ _) >>= _) _ _ at bRo bSd bRc bOn bTt
        rw [isQueryBoundP_query_bind_iff] at bRo bSd bRc bOn bTt
        have bAllStep := (allQ_query_bind_iff (fun q : ℕ ⊕ KeyIndQuery S => match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ P.n_ki) (.inl u) _).1 bAll
        rw [hL, hR]; simp only [bind_assoc, pure_bind]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        have hC5v : FB3ACapsFiveOK P.n_ki caps _ :=
          ⟨aflIsQueryBoundP_of_eq (bRo.2 v) (by simp [liftPred]), aflIsQueryBoundP_of_eq (bSd.2 v) (by simp [liftPred]),
           aflIsQueryBoundP_of_eq (bRc.2 v) (by simp [liftPred]), aflIsQueryBoundP_of_eq (bOn.2 v) (by simp [liftPred]),
           aflIsQueryBoundP_of_eq (bTt.2 v) (by simp [liftPred]), bAllStep.2 v⟩
        have hIH := ih v (aflIsQueryBoundP_of_eq (hQT.2 v) (by simp [isGameQuery]))
          (aflIsQueryBoundP_of_eq (hQK1.2 v) (by simp [liftPred]))
          (aflIsQueryBoundP_of_eq (hQK0.2 v) (by simp [liftPred])) (hFit v) hLoop hObsLoop hcLe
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
          unfold stepBhCounts; by_cases hk1 : bhQueryKind gq = 1 <;> simp only [hk1, ↓reduceIte] at hKindPos ⊢
          · simp [show c1 ≠ 0 by omega, c0', c1', hk1]
          · simp [show c0 ≠ 0 by omega, c0', c1', hk1]
        obtain ⟨tH, cH, wH, htHDecl, _, hcHLe, _, hHH, _, hCntH, _⟩ := hLoop.2 gq hGqFit hKindPos
        have hMpH := hPhaseMpBound htHDecl hHH hCntH
        have hEncQEq : (bhGame S ℓ).encQ gq = BitCodec.encode gq := rfl
        simp only [runRAMHandleLoop, OracleComp.construct_query_bind, hEncQEq, bind_assoc, simulateQ_bind] at hC5 ⊢
        simp only [simulateQ_spec_query, fb3aObsLiftImpl, QueryImpl.add_apply_inr, StateT.run_bind,
          fb3aObsHandleImpl, StateT.run_mk, hGqFit, ↓reduceIte, hStepBh, simulateQ_bind, bind_assoc]
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps]
        refine' Eq.trans (OracleComp.bind_congr_of_forall_mem_support _ fun o ho => _)
          (runRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _ hMpH (le_trans hcHLe hcLe) hC5 fun hs caps' hMemH hRemCap hC5' => _)
        · cases o with
          | none => exact absurd ho (fb3aRunRestrictedSixCaps_no_none P.n_ki hPt MP hP hSpqr ansK hMpH (le_trans hcHLe hcLe) hC5)
          | some p => rcases p with ⟨x, c⟩; rfl
        · rcases hs with ⟨out_R, snap'⟩
          obtain ⟨hNe, _, hOLe, _, hObsLoop'⟩ := hObsLoop gq hGqFit hKindPos _
            (by rwa [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK])
          have hNotBad : ¬ (out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length) := by
            have hT := hTightAns gq; have hOLe' : out_R.length ≤ bhAnsBudgetTight S ℓ gq := hOLe
            rintro (hE | hGt); exact hNe hE; omega
          obtain ⟨c_R0, hLoadH, hHH0⟩ := hHH
          have hLoop' := (fb3aPost_of_mem_support_evalRAMPhase hLoadH htHDecl
            (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hHH0)
            (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hMemH) hNe).2.2.2
          simp only [hNotBad, ↓reduceIte, simulateQ_pure, pure_bind]
          have hIH := ih ((bhGame S ℓ).decR gq out_R) (caps := caps')
            (aflIsQueryBoundP_of_eq (hQT.2 ((bhGame S ℓ).decR gq out_R)) (by simp [isGameQuery]))
            (aflIsQueryBoundP_of_eq (hQK1.2 ((bhGame S ℓ).decR gq out_R)) (by by_cases hk1 : bhQueryKind gq = 1 <;> simp [liftPred, hk1]))
            (aflIsQueryBoundP_of_eq (hQK0.2 ((bhGame S ℓ).decR gq out_R)) (by by_cases hk1 : bhQueryKind gq = 1 <;> simp [liftPred, hk1]))
            (hFit.2 ((bhGame S ℓ).decR gq out_R)) hLoop' hObsLoop' (by omega)
            (by simpa only [simulateQ_bind, runRAMHandleLoop, bind_assoc] using hC5')
          simp only [simulateQ_bind, runRAMHandleLoop] at hIH ⊢; exact hIH

/-- Bank-2 cap-freedom on `B_A`: along `ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S)`, none of
`P.prog`'s Bank-2 syntactic caps or Catch-C guards fire on `B_A`. -/
theorem fb3aObsStateT_B_A_eq_evalKernel {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S_R2 : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    {T_R2_exec W_R2_exec : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      S_R2 T_R2_exec P.c_R2_cap W_R2_exec P.R₂)
    (hObsChain : KindObsChain S ℓ MP P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap P.R₂)
    {B_A : OComp (BhG S ℓ) Bool}
    (hBhTot : IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) P.qTot_bh_cap)
    (hBhK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) P.cnt1_cap)
    (hBhK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) P.cnt0_cap)
    (hFitIO : AllGameQueriesFit P.nIO B_A)
    (hCaps5_init : FB3ACapsFiveOK P.n_ki
      (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
      (SimAns (keyIndSpec S) (keyIndAnsBudget S)
        (SimMP ℓ Pt MP (keyIndSpec S)
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap)))) :
    eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B_A).run st₀) >>= fb3aObsFinComp P S MP)
      (SimMP ℓ Pt MP (keyIndSpec S)
        (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap)) :=
          by
  let ansK := keyIndAnsBudget S
  let ansB : (WKI ℓ Pt S).Domain → ℕ := AnsKI ℓ Pt S
  let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  have hNE : ShortAnsNonemptyAt (WKI ℓ Pt S) ansB :=
    shortAnsNonemptyAt_mprim_keyInd hPt MP hP hSpqr (fun _ => by dsimp [ansK, keyIndAnsBudget]; omega)
  have hAnsLe : ∀ q : (WKI ℓ Pt S).Domain, ansB q ≤ AnsKI20 ℓ q := by
    rintro (mp | kq); exact le_rfl; dsimp [ansB, ansK, ansBudgetSum, keyIndAnsBudget]; omega
  have hPhaseMpBound : ∀ {p_R : RAMProgram P.R₂.r} {t_act t_decl Q_R c_mp : ℕ}
      {post_R : List Bool → RAMSnapshot P.R₂.r → Prop} {snap : RAMSnapshot P.R₂.r} {bs : List Bool},
      t_act ≤ t_decl →
      RAMPhaseHaltsStepAt (WKI ℓ Pt S) P.w p_R t_act Q_R S_R2
        (AnsKI20 ℓ) (fun s => ∀ a ∈ s, a < S_R2) post_R snap bs →
      RAMPhaseMPrimCountAt (WKI ℓ Pt S) P.w p_R t_act c_mp
        (AnsKI20 ℓ) snap bs →
      IsQueryBoundP (SimAns (WKI ℓ Pt S) ansB
        (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none p_R t_decl snap bs))
        (fun q => q matches .inr (.inl _)) c_mp := fun hLe ⟨c0, hL, hH⟩ hCnt => by
    have hH_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hH
    rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hL hLe hH_ansB]
    exact (isQueryBoundP_map_iff _ _ _).2 (aflIsQueryBoundP_of_ramMPrimCountAt hNE
      (fun _ h => by cases h) (fun _ h => by cases h) hH_ansB (fb3aRamMPrimCountAt_mono_ans hAnsLe (hCnt c0 hL)))
  unfold eqOnAnsAt; rw [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK] at hCaps5_init ⊢
  unfold OracleRAMTransducer.evalKernel at hCaps5_init ⊢
  have hCInEq : (kindWire S ℓ Pt).cIn.encode () = BitCodec.encode () := rfl
  have hGameEq : (kindWire S ℓ Pt).game = bhGame S ℓ := rfl
  simp only [hCInEq, hGameEq, simulateQ_bind] at hCaps5_init ⊢
  obtain ⟨tI, cI, _, htIDecl, _, hcILe, _, hHI, _, hCntI, _⟩ := hKindChain
  let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hMpI := hPhaseMpBound htIDecl hHI hCntI
  unfold fb3aObsInitComp
  rw [simulateQ_bind, fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀]
  simp only [bind_assoc]
  refine' Eq.trans (OracleComp.bind_congr_of_forall_mem_support _ fun o ho => _)
    (runRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _ hMpI hcILe hCaps5_init fun hs caps₁ hMemI hRemCap hC5_1 => _)
  · cases o with
    | none => exact absurd ho (fb3aRunRestrictedSixCaps_no_none P.n_ki hPt MP hP hSpqr ansK hMpI hcILe hCaps5_init)
    | some p => rcases p with ⟨x, c⟩; rfl
  · rcases hs with ⟨aBits, snap₀⟩; simp only [simulateQ_pure, pure_bind]
    obtain ⟨c_R_init, hLoadI, hHI0⟩ := hHI
    have hLoop0 := fb3aPost_of_mem_support_evalRAMPhase hLoadI htIDecl
      (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hHI0)
      (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hMemI)
    have hObsLoop0 := hObsChain (aBits, snap₀) (by rwa [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK])
    have hE := fb3aObsStateT_loop_eq P S_R2 hPt MP hP hSpqr hTightAns hLenFit hAnsLe hPhaseMpBound
      B_A hBhTot hBhK1 hBhK0 hFitIO hLoop0 hObsLoop0 (by dsimp [caps₀] at hRemCap; omega)
      (by have h := hC5_1; simp only [simulateQ_bind] at h ⊢; exact h)
    simp only [simulateQ_bind, simulateQ_pure] at hE; exact hE

/-- Extract `RAMPhaseHaltsStepAt` + `RAMPhaseCanonQueriesWhere` + `RAMPhaseMPrimWordsAt` at
`Sp = 4 * 2 ^ (P.w - 4)` from `SafeFrom` on `c₀`. -/
theorem fb3aSafeFrom_to_phase_certs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : FB3AParams) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ansK : KeyIndQuery S → ℕ} (hAns2 : ∀ kq, 2 ≤ ansK kq)
    {maxTime Q W_mp : ℕ} (hw11 : 11 ≤ P.w) (hQ : P.q_tot_cap + P.c_R1_cap + P.c_R2_cap ≤ Q)
    {c₀ : RAMCfg P.regs} (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀)
    (hSafe : SafeFrom (Pt := Pt) P (ansBudgetSum (mprimAnsBudget ℓ) ansK) maxTime W_mp c₀) :
    let W := WKI ℓ Pt S
    let ansB : (WKI ℓ Pt S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    RAMPhaseHaltsStepAt W P.w P.prog maxTime Q (4 * 2 ^ (P.w - 4)) ansB
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (P.w - 4))
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty P.regs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W P.w
      (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ P.n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      P.prog maxTime ansB (RAMSnapshot.empty P.regs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W P.w P.prog maxTime W_mp ansB (RAMSnapshot.empty P.regs) (BitCodec.encode ()) :=
  safeFrom_to_phase_certs P hPt MP hP hSpqr hAns2 hw11 hQ hLoad₀ hSafe

end ObsCapFreedomAndCerts

/-! ## §3. Stage-1 `evalKernel` `A_ram ↔ A_real` Congruence & `restrictHonest → eqOnAnsPred` -/

section Stage1Bridge

private def fb3aHandleLoopOnAnsAt {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (w : ℕ) (ans0 : G_in.Domain → ℕ) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool)
    (Z : OracleComp (unifSpec + MainSecurity.specAnsAt G_in ans0) Bool) :
    ℕ → RAMSnapshot R₁.r → OracleComp (unifSpec + specHonest (WBH ℓ Pt S) (fb3aHonestW w S ℓ Pt)) (Bool × RAMSnapshot R₁.r) :=
  OracleComp.construct (C := fun _ => ℕ → RAMSnapshot R₁.r → OracleComp _ (Bool × RAMSnapshot R₁.r))
    (fun b _ snap => pure (b, snap))
    (fun t _ ih qRem snap => match t with
      | .inl u => (liftM (OracleSpec.query (spec := unifSpec + specHonest (WBH ℓ Pt S) (fb3aHonestW w S ℓ Pt)) (.inl u)) : OracleComp _ _) >>= fun v => ih v qRem snap
      | .inr gq => match qRem with
        | 0 => pure (false, snap)
        | qRem' + 1 =>
            SimHon w S ℓ Pt
              (evalRAMPhase (spec := WBH ℓ Pt S) w RAMMacros.none R₁.handleP
                (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (ws₁.game.encQ gq)) >>= fun p =>
              if hSh : ShortAnsAt G_in ans0 gq (ws₁.game.decR gq p.1) then ih ⟨ws₁.game.decR gq p.1, hSh⟩ qRem' p.2
              else pure (false, p.2)) Z

private theorem fb3aRunRAMHandleLoop_eq_onAnsAt {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {w n0 : ℕ} {ans0 : G_in.Domain → ℕ} {nIO qFuel1 S_R1 : ℕ} {R₁ : OracleRAMTransducer}
    {ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool}
    (S1 : FB3AStage1Spec S ℓ Pt w n0 ans0 nIO qFuel1 S_R1 ws₁ R₁)
    (X : OComp G_in Bool) :
    ∀ {qRem : ℕ} {rem : Fin S1.K → ℕ} {snap : RAMSnapshot R₁.r},
      IsQueryBoundP (SimAns G_in ans0 X) (fun t => liftPred (fun _ => true) t = true) qRem →
      (∀ k : Fin S1.K, IsQueryBoundP (SimAns G_in ans0 X) (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      AllQ (fun q : ℕ ⊕ G_in.Domain => match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0) (SimAns G_in ans0 X) →
      S1.Inv_honest qRem rem snap →
      SimHon w S ℓ Pt
        (runRAMHandleLoop (W_chal := WBH ℓ Pt S) w RAMMacros.none R₁.handleP
          (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut X qRem snap) =
      fb3aHandleLoopOnAnsAt w ans0 R₁ ws₁ (SimAns G_in ans0 X) qRem snap := by
  induction X using OracleComp.inductionOn with
  | pure b => intro _ _ _ _ _ _ _; simp [fb3aRunRAMHandleLoop_pure, fb3aHandleLoopOnAnsAt]
  | query_bind t mx ih =>
      intro qRem rem snap hTot hKind hFit hHon
      rcases t with u | gq
      · simp only [simulateQ_query_bind, restrictAnsAt, OracleQuery.input_query, OracleQuery.cont_query] at hTot hKind hFit ⊢
        rw [fb3aRunRAMHandleLoop_query_inl, simulateQ_bind, simulateQ_spec_query]
        change (liftM (OracleSpec.query (spec := unifSpec + specHonest (WBH ℓ Pt S) (fb3aHonestW w S ℓ Pt)) (.inl u)) : OracleComp _ _) >>= _ = _
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ih v
          (aflIsQueryBoundP_of_eq (((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot).2 v) (by simp [liftPred]))
          (fun k => aflIsQueryBoundP_of_eq (((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind k)).2 v) (by simp [liftPred]))
          (((allQ_query_bind_iff _ (.inl u : ℕ ⊕ G_in.Domain) _).1 hFit).2 v) hHon
      · simp only [simulateQ_query_bind, restrictAnsAt, OracleQuery.input_query, OracleQuery.cont_query] at hTot hKind hFit ⊢
        have hTot'0 : IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in ans0) (.inr gq)) : OracleComp _ _) >>= fun a => SimAns G_in ans0 (mx a.1))
            (fun t => liftPred (fun _ => true) t = true) qRem := by simpa [bind_map_left] using hTot
        have hKind'0 : ∀ k, IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in ans0) (.inr gq)) : OracleComp _ _) >>= fun a => SimAns G_in ans0 (mx a.1))
            (fun t => liftPred (fun q' => decide (S1.kindOf q' = k)) t = true) (rem k) :=
              fun k => by simpa [bind_map_left] using hKind k
        have hFit'0 : AllQ (fun q : ℕ ⊕ G_in.Domain => match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0)
            ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in ans0) (.inr gq)) : OracleComp _ _) >>= fun a => SimAns G_in ans0 (mx a.1)) := by
          simpa [bind_map_left] using hFit
        have hFuelPos : 0 < qRem := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot'0).1.resolve_left (fun hF => hF rfl)
        obtain ⟨qRem', rfl⟩ : ∃ q', qRem = q' + 1 := ⟨qRem - 1, by omega⟩
        have hKindPos : 0 < rem (S1.kindOf gq) :=
          ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind'0 (S1.kindOf gq))).1.resolve_left (fun hF => hF (by simp [liftPred]))
        have hFitStep := (allQ_query_bind_iff _ (.inr gq : ℕ ⊕ G_in.Domain) _).1 hFit'0
        rw [fb3aRunRAMHandleLoop_query_inr_succ, simulateQ_bind]
        change SimHon w S ℓ Pt (evalRAMPhase (spec := WBH ℓ Pt S) w RAMMacros.none R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (ws₁.game.encQ gq)) >>= _ = _
        refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
        obtain ⟨hEncP, hLenP, hHon'⟩ := S1.hHandleHonest qRem' rem snap gq hHon hKindPos hFitStep.1 p (by rw [S1.hEncQ] at hp; exact hp)
        have hSh : ShortAnsAt G_in ans0 gq (ws₁.game.decR gq p.1) := by
          change (BitCodec.encode (⟨gq, ws₁.game.decR gq p.1⟩ : Σ q', G_in.Range q')).length ≤ (BitCodec.encode gq).length + ans0 gq
          rw [← hEncP, List.length_append]; omega
        simp only [hSh, ↓reduceDIte]
        exact ih (ws₁.game.decR gq p.1)
          (aflIsQueryBoundP_of_eq (((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot'0).2 ⟨ws₁.game.decR gq p.1, hSh⟩) (by simp [liftPred]))
          (fun k => by
            have hk := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind'0 k)).2 ⟨ws₁.game.decR gq p.1, hSh⟩
            by_cases hEq : k = S1.kindOf gq
            · subst hEq; rw [Function.update_self]
              exact aflIsQueryBoundP_of_eq hk (by simp [liftPred])
            · rw [Function.update_of_ne hEq]
              exact aflIsQueryBoundP_of_eq hk (by simp [liftPred, Ne.symm hEq]))
          (hFitStep.2 ⟨ws₁.game.decR gq p.1, hSh⟩) hHon'

private theorem fb3aEvalKernel_restrictHonest_congr {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {w n0 : ℕ} {ans0 : G_in.Domain → ℕ} {nIO qFuel1 S_R1 : ℕ} {R₁ : OracleRAMTransducer}
    {ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool}
    (S1 : FB3AStage1Spec S ℓ Pt w n0 ans0 nIO qFuel1 S_R1 ws₁ R₁)
    {A₁ A₂ : OComp G_in Bool}
    (hEqA : eqOnAnsAt (spec := G_in) ans0 A₁ A₂)
    (hTotA : IsQueryBoundP A₂ (fun t => liftPred (fun _ => true) t = true) qFuel1)
    (hKindA : ∀ k : Fin S1.K, IsQueryBoundP A₂ (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hFitA : AllGameQueriesFit n0 A₂) :
    SimHon w S ℓ Pt (R₁.evalKernel w RAMMacros.none ws₁ (fun _ => A₁) () qFuel1) =
    SimHon w S ℓ Pt (R₁.evalKernel w RAMMacros.none ws₁ (fun _ => A₂) () qFuel1) := by
  have hTotZ2 := aflIsQueryBoundP_restrictAnsAt_inr ans0 (fun _ => true) A₂ hTotA
  have hKindZ2 := fun k => aflIsQueryBoundP_restrictAnsAt_inr ans0 (fun gq => decide (S1.kindOf gq = k)) A₂ (hKindA k)
  have hFitZ2 := aflAllQ_restrictAnsAt n0 ans0 (Pq := fun q : ℕ ⊕ G_in.Domain => match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0) (fun _ => trivial) (fun _ ht => ht) A₂ hFitA
  unfold eqOnAnsAt at hEqA; unfold OracleRAMTransducer.evalKernel; simp only [simulateQ_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  have hHon0 := S1.hInitHonest p₀ (by rw [S1.hInEnc] at hp₀; exact hp₀)
  rw [fb3aRunRAMHandleLoop_eq_onAnsAt S1 A₁ (hEqA.symm ▸ hTotZ2) (fun k => hEqA.symm ▸ hKindZ2 k) (hEqA.symm ▸ hFitZ2) hHon0,
      hEqA, ← fb3aRunRAMHandleLoop_eq_onAnsAt S1 A₂ hTotZ2 hKindZ2 hFitZ2 hHon0]

private theorem fb3aEqOnAnsPred_simMPrimAdv_of_restrictHonest {w : ℕ} {S : Setup} {ℓ : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} {Y₁ Y₂ : OComp (WBH ℓ Pt S) α}
    (hEqH : SimHon w S ℓ Pt Y₁ = SimHon w S ℓ Pt Y₂) :
    eqOnAnsPred (spec := BhG S ℓ) (BhWF w S ℓ)
      (SimMP ℓ Pt MP (BhGA S ℓ) Y₁) (SimMP ℓ Pt MP (BhGA S ℓ) Y₂) := by
  let bhPred : (q : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range q → Prop :=
    fun q a => ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) q a ∧ BhAnsWordWFSat w S ℓ q a
  have hFit := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  let TgtSpec := unifSpec + specAnsPred (BhGA S ℓ) bhPred
  let evalHonestMPrim : QueryImpl (unifSpec + specHonest (WBH ℓ Pt S) (fb3aHonestW w S ℓ Pt)) (OracleComp TgtSpec)
    | .inl u => (OracleSpec.query (spec := TgtSpec) (.inl u) : OracleComp TgtSpec _)
    | .inr (.inl (.inl p)) => let c := primImpl MP.P p
        liftM ((fun x : Subtype (MonadAttach.CanReturn c) => (⟨x.1, hFit (.inl p) x.1 x.2⟩ : { a // fb3aHonestW w S ℓ Pt (.inl (.inl p)) a })) <$> MonadAttach.attach c)
    | .inr (.inl (.inr p)) => let c := SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p
        liftM ((fun x : Subtype (MonadAttach.CanReturn c) => (⟨x.1, hFit (.inr p) x.1 x.2⟩ : { a // fb3aHonestW w S ℓ Pt (.inl (.inr p)) a })) <$> MonadAttach.attach c)
    | .inr (.inr bq) => (OracleSpec.query (spec := TgtSpec) (.inr bq) : OracleComp TgtSpec _)
  have hCompEq : evalHonestMPrim ∘ₛ restrictHonest (fb3aHonestW w S ℓ Pt) =
    restrictAnsPred (spec := BhGA S ℓ) bhPred ∘ₛ simMPrimAdv ℓ Pt MP (BhGA S ℓ) := by
    funext t; rcases t with u | ((p | p) | bq)
    · simp [QueryImpl.compose, restrictHonest, simMPrimAdv, restrictAnsPred, evalHonestMPrim, TgtSpec]
    · simp only [QueryImpl.compose, restrictHonest, simMPrimAdv]
      rw [simulateQ_map, simulateQ_spec_query]
      dsimp only [evalHonestMPrim]; rw [aflSimulateQ_restrictAnsPred_liftM_probComp, aflMap_liftM_probComp, Functor.map_map]
      exact congrArg liftM WeaklyLawfulMonadAttach.map_attach
    · simp only [QueryImpl.compose, restrictHonest, simMPrimAdv]
      rw [simulateQ_map, simulateQ_spec_query]
      dsimp only [evalHonestMPrim]; rw [aflSimulateQ_restrictAnsPred_liftM_probComp, aflMap_liftM_probComp, Functor.map_map]
      exact congrArg liftM WeaklyLawfulMonadAttach.map_attach
    · simp [QueryImpl.compose, restrictHonest, simMPrimAdv, restrictAnsPred, evalHonestMPrim, TgtSpec]; rfl
  unfold eqOnAnsPred
  change simulateQ (restrictAnsPred (spec := BhGA S ℓ) bhPred) (SimMP ℓ Pt MP (BhGA S ℓ) Y₁) = _
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, ← hCompEq, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, hEqH]

end Stage1Bridge

/-! ## §4. Master Exported Flat 2-Stage Linker Theorems & CLI Time-Slack Arithmetic -/

section MainTheorems

/-- **Shared-RO Flat Bank-`0..3` Linker (`flatBank3Abort_keyInd_link_slack_sharedRo`):**
same as `flatBank3Abort_keyInd_link_slack`, additionally emitting a `KeyIndMPrimSharedRoWitness`
when `R₁` forbids `MPrimGA` queries and `R₂` satisfies `KindNoHkdfChain`. -/
theorem flatBank3Abort_keyInd_link_slack_sharedRo {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitPair G_in]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b_ki : QueryBudget)
    (ans0 : G_in.Domain → ℕ) (hAns0Le : ∀ gq, ans0 gq ≤ P.nAns0)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (WBH ℓ Pt S) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hNE_W1 : ShortAnsNonemptyAt (WBH ℓ Pt S)
      (AnsBH ℓ Pt S))
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    {D_A D_B : ℕ} (hpA : ramProgramBits P.p_A ≤ D_A)
    (hPCImm : 28 * (P.R₁.initP.length + P.R₁.handleP.length + P.R₁.finishP.length +
        P.R₂.initP.length + P.R₂.handleP.length + P.R₂.finishP.length) + 12 * D_A + 2000 < immCapC)
    (hDB : 512 * D_A + relocTransducer1BitsTight P.R₁ + relocTransducer1BitsTight P.R₂ + 200000 ≤ D_B)
    (hLenA : P.p_A.length < 2 ^ P.w)
    (hLen40_R1 : P.R₁.initP.length < 2 ^ 40 ∧ P.R₁.handleP.length < 2 ^ 40 ∧
      P.R₁.finishP.length < 2 ^ 40)
    (hLen40_R2 : P.R₂.initP.length < 2 ^ 40 ∧ P.R₂.handleP.length < 2 ^ 40 ∧
      P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    (hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
      P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
      P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
      P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w)
    (hCapsKi : P.q_ro_cap ≤ b_ki.q_ro ∧ P.q_send_cap ≤ S.N_send_tot ∧
      P.q_recv_cap ≤ S.N_recv_tot ∧ P.q_tot_cap ≤ b_ki.q_total ∧ P.q_on_cap ≤ b_ki.q_on)
    (dOut_A : Bool) {T_A Q_A S_A T_R2_tot W_R2_tot T_exec T_ki cAdvK : ℕ}
    (hTLe : T_exec ≤ T_ki) (hcLe : P.c_R1_cap + P.c_R2_cap ≤ cAdvK)
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hObsChain : KindObsChain S ℓ MP P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap P.R₂)
    (ansM : (MPrimGA ℓ Pt).Domain → ℕ)
    (hAnsMLe : ∀ mp, ansM mp ≤ mprimAnsBudget ℓ mp)
    (hMpFit : ∀ (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q),
      a ∈ support ((primImpl MP.P +
        SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
          MP.sP.decT MP.sP.lam) q) →
      ShortAnsAt (MPrimGA ℓ Pt) ansM q a)
    (hNoChain : KindNoHkdfChain S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂)
    (hOnlyBhInit : RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) P.w
      (fun _ bs => match bs with | false :: _ => False | _ => True)
      P.R₁.initP P.R₁.tInit
      (AnsBH ℓ Pt S)
      (RAMSnapshot.empty P.R₁.r) (BitCodec.encode ()))
    (hOnlyBhHandle : ∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (gq : G_in.Domain),
      S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) →
        (BitCodec.encode gq).length ≤ P.n0 →
      RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) P.w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq)
        (AnsBH ℓ Pt S) snap (BitCodec.encode gq))
    (hOnlyBhFin : ∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (bOut : Bool),
      S1.Inv_loop qRem rem snap →
      RAMPhaseCanonQueriesWhere (WBH ℓ Pt S) P.w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        P.R₁.finishP P.R₁.tFin
        (AnsBH ℓ Pt S) snap (BitCodec.encode bOut))
    (A_real : OComp G_in Bool)
    (hHaltsA : RAMPhaseHaltsStepAt G_in P.w P.p_A T_A Q_A S_A ans0
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty P.r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A ans0 (RAMSnapshot.empty P.r_A) (BitCodec.encode ()))
    (hEqA : eqOnAnsAt (spec := G_in) ans0
      (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) A_real)
    (hTotA : IsQueryBoundP A_real (fun t => liftPred (fun _ => true) t = true) P.qFuel1)
    (hKindA : ∀ k : Fin S1.K, IsQueryBoundP A_real
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hFitA : AllGameQueriesFit P.n0 A_real)
    (hMpR1 : IsQueryBoundP
      (SimAns (WBH ℓ Pt S) (AnsBH ℓ Pt S)
        (P.R₁.evalKernel P.w RAMMacros.none ws₁ (fun _ => A_real) () P.qFuel1))
      (fun t => liftPred (clsPredTwoSum 0) t = true) P.c_R1_cap)
    (B_A : OComp (BhG S ℓ) Bool)
    (hDeqBA : deqOnAnsPred (spec := BhG S ℓ)
      (BhWF P.w S ℓ)
      B_A
      (SimMP ℓ Pt MP (BhGA S ℓ)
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
      (SimAns (keyIndSpec S) (keyIndAnsBudget S)
        (SimMP ℓ Pt MP (keyIndSpec S)
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap))))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueR1Mp * P.c_R1_cap + fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ T_exec) :
    ∃ advK_ram : BoundedAdv (KeyIndAdversary S) b_ki,
      KeyIndMPrimRAMWithinWords ℓ S MP P.w P.n_ki T_exec D_B b_ki.q_total
        (P.c_R1_cap + P.c_R2_cap) (4096 * P.c_R1_cap + W_R2_tot) advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ Pt S MP P.w P.n_ki T_ki D_B b_ki.q_total cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (SimMP ℓ Pt MP (keyIndSpec S)
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap))
        advK_ram.1.run ∧
      KeyIndMPrimSharedRoWitness ℓ S MP P.w P.n_ki T_ki D_B b_ki cAdvK advK_ram := by
  have hw11 : 11 ≤ P.w := by have := G.hw_lo; omega
  have hProgBits : ramProgramBits P.prog + (BitCodec.encode false).length ≤ D_B :=
    le_trans (P.ramProgramBits_prog_le G hpA hPCImm) hDB
  -- 1. Construct `advK_ram` with unconditional syntactic 6-cap `QueryBounded` + `AllGameQueriesFit`
  let g_exec : Unit → OComp (WKI ℓ Pt S) Bool :=
    fun x => evalOracleRAM P.w RAMMacros.none P.prog false T_exec x
  let oa_adv := SimMP ℓ Pt MP (keyIndSpec S) (g_exec ())
  obtain ⟨hQB_prog, hFit_prog, hQBDirect, hFitDirect⟩ :=
    queryBounded_and_fit_prog_direct P MP b_ki hw11 hCapsKi T_exec
  have hQKi_exec : IsQueryBoundP (g_exec ()) (fun q => q matches .inr (.inr _)) b_ki.q_total :=
    aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQBDirect.2.2.2.1
  have hQMp_exec : IsQueryBoundP (g_exec ()) (fun q => q matches .inr (.inl _)) (P.c_R1_cap + P.c_R2_cap) :=
    aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQBDirect.2.2.2.2.2
  let advK_ram : BoundedAdv (KeyIndAdversary S) b_ki := ⟨⟨oa_adv⟩, hQB_prog⟩
  -- 2. Unpack `c_A0` and transfer `hTotA`, `hKindA` from `A_real` to `ramExec P.p_A T_A c_A0`
  obtain ⟨c_A0, hLoadA0, hHaltsA0⟩ := hHaltsA
  have hCanonA0 := hCanonA c_A0 hLoadA0
  have hEqA_map : fb3aDecOptBool dOut_A <$>
      SimAns G_in ans0
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0) =
      SimAns G_in ans0 A_real := by
    unfold eqOnAnsAt at hEqA
    rw [fb3aEvalOracleRAM_eq_map_ramExec hLoadA0, simulateQ_map] at hEqA
    exact hEqA
  have hTotBnd0 : IsQueryBoundP
      (SimAns G_in ans0
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun _ => true) t = true) P.qFuel1 := by
    refine (isQueryBoundP_map_iff _ (fb3aDecOptBool dOut_A) _).1 ?_
    rw [hEqA_map]
    exact aflIsQueryBoundP_restrictAnsAt_inr ans0 (fun _ => true) A_real hTotA
  have hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (SimAns G_in ans0
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k) :=
        fun k => by
    refine (isQueryBoundP_map_iff _ (fb3aDecOptBool dOut_A) _).1 ?_
    rw [hEqA_map]
    exact aflIsQueryBoundP_restrictAnsAt_inr ans0
      (fun gq => decide (S1.kindOf gq = k)) A_real (hKindA k)
  -- 3. Initial `ramLoad` on `()` for `P.prog`, `KeyIndMPrimRAMWithinWords`, & widened `KeyIndMPrimRAMWithin`
  have hProgEnv : FB3AProgEnv P G ans0 ws₁ S_R1 S_R2 S1 :=
    ⟨hAns0Le, hSR1Le, hSR2Le, hNE_W1, hDecEncG, hLenA, hLen40_R1, hLen40_R2,
     hnKiFit, hLenFit, hLen0Fit, hTightAns, hSlot0, hSlot1, hCapsFit⟩
  obtain ⟨c₀, hLoad₀, _, _, _, _, _, _⟩ :=
    fb3aRamLoad_unit_empty (r := P.regs) (w := P.w) (by omega)
  let ansK_w : KeyIndQuery S → ℕ := fun _ => min (max P.n_ki (2 ^ 17)) (2 ^ 20)
  have hSafeW := fb3aProg_safe (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK_w)
    (fun q => by rcases q with _ | kq; exact le_rfl; exact Nat.min_le_right _ _)
    hProgEnv (noHkdf := false)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    hKindChain (fun h => absurd h (by decide)) hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 hTime hLoad₀
  obtain ⟨hHaltW, hCanW, hWdsW⟩ :=
    fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_w)
      (fun _ => by dsimp [ansK_w]; omega) (Q := b_ki.q_total + (P.c_R1_cap + P.c_R2_cap))
      hw11 (by omega) hLoad₀ hSafeW
  have hAdvK_words : KeyIndMPrimRAMWithinWords ℓ S MP P.w P.n_ki T_exec D_B b_ki.q_total
      (P.c_R1_cap + P.c_R2_cap) (4096 * P.c_R1_cap + W_R2_tot) advK_ram.1.run := by
    refine ⟨⟨g_exec,
      aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQKi_exec,
      aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQMp_exec,
      ⟨4 * 2 ^ (P.w - 4), P.regs, P.prog, false, hProgBits, fun x _ => ?_⟩, rfl⟩, hFit_prog⟩
    cases x
    exact ⟨hHaltW, hCanW, hWdsW, rfl⟩
  let ansK_0 := keyIndAnsBudget S
  have hSafeExec0 := fb3aProg_safe (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK_0)
    (fun q => by rcases q with _ | kq; exact le_rfl; dsimp [ansBudgetSum, ansK_0, keyIndAnsBudget]; omega)
    hProgEnv (noHkdf := false)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    hKindChain (fun h => absurd h (by decide)) hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 hTime hLoad₀
  have hSafeKi0 := fb3aProg_safe (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK_0)
    (fun q => by rcases q with _ | kq; exact le_rfl; dsimp [ansBudgetSum, ansK_0, keyIndAnsBudget]; omega)
    hProgEnv (noHkdf := false)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    hKindChain (fun h => absurd h (by decide)) hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 (le_trans hTime hTLe) hLoad₀
  obtain ⟨⟨c₀_ex, hL_ex, hH_ex⟩, _, _⟩ :=
    fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_0)
      (fun _ => by dsimp [ansK_0, keyIndAnsBudget]; omega)
      (Q := b_ki.q_total + (P.c_R1_cap + P.c_R2_cap)) hw11 (by omega) hLoad₀ hSafeExec0
  obtain ⟨hHaltKi, hCanKi, _⟩ :=
    fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_0)
      (fun _ => by dsimp [ansK_0, keyIndAnsBudget]; omega)
      (Q := b_ki.q_total + cAdvK) hw11 (by omega) hLoad₀ hSafeKi0
  have hRAMCompKi :
      ∃ Sp, MainSecurity.RAMComputesWithinCanonWhere (WKI ℓ Pt S) P.w
        (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (P.w - 4))
        (fun rawLen bs =>
          match bs with
          | false :: _ => True
          | _ => rawLen ≤ P.n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
        g_exec 0 (AnsKI ℓ Pt S) T_ki (b_ki.q_total + cAdvK)
        Sp D_B := by
    refine ⟨4 * 2 ^ (P.w - 4), P.regs, P.prog, false, hProgBits, fun x _ => ?_⟩
    cases x
    refine ⟨hHaltKi, hCanKi, ?_⟩
    unfold eqOnAnsAt
    dsimp only [g_exec]
    rw [fb3aEvalOracleRAM_eq_map_ramExec hL_ex, fb3aEvalOracleRAM_eq_map_ramExec hL_ex,
      simulateQ_map, simulateQ_map, ← simulateQ_ramExec_eq_of_halts_le hTLe hH_ex]
  have hAdvK_mprim : KeyIndMPrimRAMWithin ℓ Pt S MP P.w P.n_ki T_ki D_B b_ki.q_total cAdvK
      advK_ram.1.run :=
    ⟨⟨g_exec,
      aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQKi_exec,
      aflIsQueryBoundP_mono_nat
        (aflIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQMp_exec)
        hcLe,
      hRAMCompKi, rfl⟩, hFit_prog⟩
  -- 4. Bridge `A_ram ↔ A_real` through `R₁.evalKernel` under `restrictHonest`
  have hHonSub : ∀ q a, fb3aHonestW P.w S ℓ Pt q a →
      ShortAnsAt (WBH ℓ Pt S)
        (AnsBH ℓ Pt S) q a := by
    rintro (mp | bq) a ha
    · exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) mp a).2 ha
    · exact (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) bq a).2 ha.1
  have hKernCongr := fb3aEvalKernel_restrictHonest_congr S1 hEqA hTotA hKindA hFitA
  have hMpKernel : IsQueryBoundP
      (SimHon P.w S ℓ Pt
        (P.R₁.evalKernel P.w RAMMacros.none ws₁
          (fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) () P.qFuel1))
      (fun t => liftPred (clsPredTwoSum 0) t = true) P.c_R1_cap := by
    rw [hKernCongr]
    exact aflIsQueryBoundP_restrictHonest_of_restrictAnsAt hHonSub (clsPredTwoSum 0) _ hMpR1
  have hSimEqR1 := fb3aEqOnAnsPred_simMPrimAdv_of_restrictHonest hPt MP hP hSpqr hKernCongr
  let B₁ : OComp (BhGA S ℓ) Bool :=
    SimMP ℓ Pt MP (BhGA S ℓ)
      (P.R₁.evalKernel P.w RAMMacros.none ws₁
        (fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) () P.qFuel1)
  have hDeqB1 : deqOnAnsPred (spec := BhG S ℓ)
      (BhWF P.w S ℓ)
      B_A B₁ :=
    hDeqBA.trans (deqOnAnsPred.of_eqOnAnsPred hSimEqR1.symm)
  -- 5. Assemble the 3-step `deqOnAnsAt` chain: `R₂.evalKernel B_A` ↔ `StateT B_A` ↔ `StateT B₁` ↔ `P.prog`
  have hKernelEq := fb3aObsStateT_B_A_eq_evalKernel P S_R2 hPt MP hP hSpqr hTightAns hLenFit
    hKindChain hObsChain hBhTot hBhK1 hBhK0 hFitIO hCaps5_init
  have hStateT_deq : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B_A).run st₀) >>= fb3aObsFinComp P S MP)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B₁).run st₀) >>= fb3aObsFinComp P S MP) := by
    unfold deqOnAnsAt
    rw [simulateQ_bind, simulateQ_bind]
    refine fb3aDeqS_bind_of_mem_support _ fun st₀ hst₀ => ?_
    have hInv₀ : FB3AObsInv P S MP st₀ := fb3aObsInitComp_inv P S MP hObsChain hst₀
    exact deqOnAnsAt_stateT_of_deqOnAnsPred
      (BhWF P.w S ℓ)
      (keyIndAnsBudget S) (FB3AObsInv P S MP) (fb3aObsHandleImpl P S MP)
      (fb3aObsHandleImpl_fit_inv P S MP) hDeqB1 st₀ hInv₀ (fun _ _ => deqOnAnsAt.refl _ _)
  have hProgDeq := fb3aProg_obs_deq hPt MP hP hSpqr hProgEnv dOut_A
    hKindChain hObsChain hLoadA0 hHaltsA0 hCanonA0 hTotBnd0 hKindBnd0 hMpKernel hTime
  have hDeqFinal : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (SimMP ℓ Pt MP (keyIndSpec S)
        (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap))
      advK_ram.1.run :=
    (deqOnAnsAt.of_eqOnAnsAt hKernelEq.symm).trans (hStateT_deq.trans hProgDeq.symm)
  -- 6. Shared-RO witness (when requested)
  have hShared : KeyIndMPrimSharedRoWitness ℓ S MP P.w P.n_ki T_ki D_B b_ki cAdvK advK_ram := by
    have hQBDirect_wide : KeyIndMPrimProgQueryBounded ℓ Pt S b_ki cAdvK (g_exec ()) :=
      ⟨hQBDirect.1, hQBDirect.2.1, hQBDirect.2.2.1, hQBDirect.2.2.2.1, hQBDirect.2.2.2.2.1,
        aflIsQueryBoundP_mono_nat hQBDirect.2.2.2.2.2 hcLe⟩
    have hProgWit : KeyIndMPrimProgRAMWithin ℓ Pt S P.w P.n_ki T_ki D_B b_ki cAdvK g_exec :=
      ⟨hQBDirect_wide, hRAMCompKi, hFitDirect⟩
    have hNoProg : NoMPrimHkdfFree
        (SimAns (WKI ℓ Pt S) (ansBudgetSum ansM (keyIndAnsBudget S)) (g_exec ())) := by
      dsimp only [g_exec]
      rw [fb3aEvalOracleRAM_eq_map_ramExec hLoad₀, simulateQ_map, noMPrimHkdfFree_map_iff]
      exact (fb3aProg_safe (ansBudgetSum ansM (keyIndAnsBudget S))
        (fun q => by rcases q with mp | _; exact hAnsMLe mp; dsimp [ansBudgetSum, keyIndAnsBudget]; omega)
        hProgEnv (noHkdf := true)
        (fun _ => hOnlyBhInit) (fun _ => hOnlyBhHandle) (fun _ => hOnlyBhFin)
        hKindChain (fun _ => hNoChain) hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 hTime hLoad₀).2.2.2 rfl
    have hRealEq := keyInd1KeyRealMPrimAdvantage_eq_realAdvantage_of_noHkdfFree (MP := MP)
      hP hMpFit (g_exec ()) hNoProg
    have hSharedEq := keyInd1KeyRoMPrimSharedAdvantage_eq_roAdvantage_of_noHkdfFree (MP := MP)
      hP hMpFit (g_exec ()) hNoProg
    exact ⟨g_exec, hProgWit, rfl, hRealEq, hSharedEq⟩
  exact ⟨advK_ram, hAdvK_words, hAdvK_mprim, hDeqFinal, hShared⟩


/-- Arithmetic helper: the flat Bank-`0..3` execution time + `64 * c_exec + 12 * W_exec` fits
comfortably inside `cliTimeKi S ℓ qep b qStart qs T_A n`! -/
theorem fb3aTimeSlack_le_cliTimeKi (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (w n T_A tR1_sum T_R2_tot c2_exec W_R2_tot : ℕ) (hw192 : w ≤ 192)
    (hR1_le : tR1_sum ≤ ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
    (hR2_slack : 2 * T_R2_tot + 12 * W_R2_tot + 128 * c2_exec ≤
      4 * ramTime (modelStepCostMin S ℓ qep b qStart qs)
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
      2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let b_ki := keyIndReductionBudget S qStart b
    let T_exec := T_A + fb3aStepGlueA n nAns w * qTot + 2 * tR1_sum +
      fb3aStepGlueR1Mp * c1_exec + fb3aStepGlueBh nIO nAns * qTot +
      22 * nIO + 2 * T_R2_tot + 12 * c2_exec + 140 * b_ki.q_total + 450
    T_exec + 64 * (c1_exec + c2_exec) + 12 * (4096 * c1_exec + W_R2_tot) ≤
      cliTimeKi S ℓ qep b qStart qs T_A n := by
  intro qDR qTot nAns nIO c1_exec b_ki T_exec
  have hnLeAns : n ≤ nAns := by dsimp [nAns]; unfold sessionGameAnsBound; omega
  have hAnsLeIO : nAns ≤ nIO := by dsimp [nIO]; unfold sessionIOBound; omega
  have hBkiTot : b_ki.q_total ≤ 2 * qTot := by
    dsimp [b_ki, qTot]; unfold keyIndReductionBudget; dsimp only
    have := Nat.min_le_left qStart S.N_send_tot; omega
  have hGlueProd : (fb3aStepGlueA n nAns w + fb3aStepGlueBh nIO nAns) * qTot ≤ (150 * nIO + 634) * qTot := by
    bound_solve [fb3aStepGlueA, fb3aStepGlueBh]
  have hOvh : (150 * nIO + 634) * qTot + 22 * nIO + 280 * qTot + 450 ≤ linkOverhead qTot nIO := by
    unfold linkOverhead; have h1 : 1 ≤ nIO + 1 := by omega
    have h2 : 1 ≤ qTot + 1 := by omega
    have h3 : qTot * nIO + qTot + nIO + 1 = (qTot + 1) * (nIO + 1) := by nat_ring
    nlinarith
  have hCliEq : cliTimeKi S ℓ qep b qStart qs T_A n =
      (T_A + 4 * ramTime c1_exec qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * c1_exec) +
        4 * ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO +
        linkOverhead qTot nIO + 2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs := rfl
  have hR1' : tR1_sum ≤ ramTime c1_exec qTot nIO := hR1_le
  have hR2' : 2 * T_R2_tot + 12 * W_R2_tot + 128 * c2_exec ≤
      4 * ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO + 2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs := hR2_slack
  have hMulDist : fb3aStepGlueA n nAns w * qTot + fb3aStepGlueBh nIO nAns * qTot =
      (fb3aStepGlueA n nAns w + fb3aStepGlueBh nIO nAns) * qTot := by nat_ring
  rw [hCliEq]; dsimp only [T_exec, fb3aStepGlueR1Mp] at *; omega

end MainTheorems

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort
