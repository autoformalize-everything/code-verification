/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appears in exported CLI flat Session theorem
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import gameRTrackHalted, sampledSessionPqrOf appear in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn appears in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse -- proof-setup: allow-public-import SessMixMapsInPreds appears in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Session.DslMaps -- proof-setup: allow-public-import dslMaps appears in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile -- proof-setup: allow-public-import hop1KindMatchQBufOK appears in exported Stage-1 CLI Session theorem
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import hop1OnlyBhQBufOK appears in exported Stage-1 CLI Session theorem
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in exported Stage-1 CLI Session theorem
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Session.SessChainGuardBridge

/-! # Concrete Flat Bank-`0..3` CLI 2-Stage → Session Leaf Instantiation (`FlatSessionPrologueCliInst`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinBudget
  OracleRAMTransducer OracleRangeCodec RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum eqOnAnsAt
  evalOracleRAM evalRAMPhase linkOverhead ramLinkFactor ramTime restrictAnsAt stepFuel)
open _root_.CryptoGames.LibsignalSession (IdentityKey)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt
  x25519EncT)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.LibsignalSpqrV1 (spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded SessAdv
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc
  configRefuseEarlyBobCorr modelPrims paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp
  v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliAddrBudget cliGameAnsBudget cliModelPrimsA cliSessMPrimCap cliTimeAdapted cliTimeKi
  cliTimeSess cliWireMin modelAdvKMPrimCap modelSessMPrimCap modelStepCostMin modelTimeKi
  mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound sessionTimeH simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG adapterWire prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_comp_of_addrBudget
  cliRAMWidthOK_model_of_addrBudget lawful_x25519Pt realSessionGroupAndKemOK
  x25519Pt_encode_le_512 x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (cliGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliHop1PhaseResidual_of_ramWidthOK
  hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (cliHop1Transducer hop1OnlyBhQBufOK
  hop1StepMax)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (cliAddrBudget_lt_bank_and_ramWidthOK
  isQueryBoundP_cliGameAdversaryReassoc_counts lawful_bhCliGA_domain)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  bhAnsBudgetTight deqOnAnsPred eqOnAnsPred modelTimeKi_le_comp_part restrictAnsPred
  sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessHonestAns)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3 (cliHop1_flatStage1_bundle)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (wrapHaltCap2)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli (flatCliSession_baseEnv_on
  flatCliSession_honest_coupling_pred)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliProlSubGlue)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (flatCliRemTime
  flatCliTotalTime)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (advPredBoundedRes_of_counts
  fin2_update_sub1_sum flatCli_codeLen_and_stepBounds flatInst_compressAdv
  flatPrefixBundle_build nat_flatTime_le post_of_stepAt_evalRAMPhase
  ramPhaseCanonQueriesWhere_mono ramPhaseCanonQueriesWhere_of_zeroQ
  ramPhaseHaltsFlat_of_stepAt_inrOnly_at ramWidthOK_mono remDecN_update_le remDecN_zero_eq
  runRAMHandleLoop_factor_res sessHonestAns_imp_short
  support_simMPrimAdv_restrictAnsPred_subset_supportAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (wordsFor_mono)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMixMapsInPreds)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (compressRAMProgram)

/-! ## §1. Stage-1 `R₁.evalKernel` Coupling -/

section Stage1FlatHelpers

private theorem flatCli_eqKernelR1 {r_A : ℕ}
    (S : Setup) (ℓ qep w n T_A qTot S_mem : ℕ) (counts : Fin 2 → ℕ)
    (MP : ModelPrimBundle ℓ X25519Pt) (R₁ : OracleRAMTransducer)
    (p_A : RAMProgram r_A) (dOut : Bool) (A : CliGameAdversary S ℓ (BitVec 512))
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hQTotA : IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot)
    (hKindA : ∀ ki : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = ki)) = true)
      (counts ki))
    (hAllFitA : AllQueriesFit n (cliGameAdversaryReassoc A))
    (hEqA' : eqOnAnsAt (spec := BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep)
      (evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ())
      (cliGameAdversaryReassoc A))
    (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop) (memOK : Finset ℕ → Prop)
    (hR1I_s : RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.initP R₁.tInit 0 S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) memOK
      (fun _ snap₀ => InvL qTot counts snap₀) (RAMSnapshot.empty R₁.r) (BitCodec.encode ()))
    (hR1H_s : ∀ m rem snap (gq : (BhCliGA S ℓ).Domain),
      InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.handleP
        (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) 1 S_mem
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) memOK
        (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, (adapterWire S ℓ).game.decR gq out⟩ :
            Σ q', (BhCliGA S ℓ).Range q') ∧
          InvL m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap')
        snap (BitCodec.encode gq)) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    eqOnAnsPred (spec := BhGA S ℓ)
      (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ) (fun _ => cliGameAdversaryReassoc A) () qTot))
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
          (fun _ => evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ()) () qTot)) := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  let P_bh := fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  let P_cli := ShortAnsAt (BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep)
  let sim := fun {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α) =>
    simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) c)
  have hPostOf : ∀ {r T Q} {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
      {snap : RAMSnapshot r} {bs : List Bool},
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w p T Q S_mem
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) memOK post snap bs →
      ∀ pr ∈ support (sim (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none p T snap bs)),
        post pr.1 pr.2 := fun hStep pr hpr =>
    (post_of_stepAt_evalRAMPhase hStep
      (support_simMPrimAdv_restrictAnsPred_subset_supportAnsAt MP x25519Pt_encode_le_512 hP hSpqr
        (fun _ _ h => h.1) _ pr hpr)).2
  have hEqPred : simulateQ (restrictAnsPred (spec := BhCliGA S ℓ) P_cli)
      (evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ()) =
      simulateQ (restrictAnsPred (spec := BhCliGA S ℓ) P_cli) (cliGameAdversaryReassoc A) := by
    have hRA : restrictAnsAt (spec := BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep) =
        restrictAnsPred (spec := BhCliGA S ℓ) P_cli := by funext q; cases q <;> rfl
    rw [← hRA]; exact hEqA'
  have hAdvCliA := advPredBoundedRes_of_counts (G := BhCliGA S ℓ) P_cli bhQueryKind n
    (cliGameAdversaryReassoc A) qTot counts
    (isQueryBoundP_mono_pred hQTotA (fun q hq => by rcases q with _ | _ <;> exact hq) le_rfl)
    (fun ki => isQueryBoundP_mono_pred (hKindA ki) (fun q hq => by rcases q with _ | _ <;> exact hq) le_rfl)
    hAllFitA
  have hFactor := fun oa snap hInv hAdv => by
    have hF := runRAMHandleLoop_factor_res (W_chal := MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (P_G := P_cli) (kindOf := bhQueryKind) (n := n) (w := w) (sim := sim)
      (fun _ => by simp [sim]) (fun _ _ => by simp [sim, simulateQ_bind])
      (fun _ _ => by simp [sim, simulateQ_map])
      (fun _ => by simp [sim, simMPrimAdv, restrictAnsPred])
      id R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game)
      (adapterWire S ℓ).game (fun _ => rfl) (adapterWire S ℓ).cAOut
      (fun gq s => sim (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none
        R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) s (BitCodec.encode gq)))
      InvL (fun _ _ _ _ _ _ _ => by simp)
      (fun m rem sn gq hI hPos hLen pr hpr => by
        obtain ⟨hLenOut, hEnc, hI'⟩ := hPostOf (hR1H_s m rem sn gq hI hPos hLen) pr hpr
        refine ⟨?_, hI'⟩; unfold P_cli ShortAnsAt
        rw [← hEnc, List.length_append]; exact Nat.add_le_add_left hLenOut _)
      oa qTot counts snap hInv hAdv
    simpa only [Prod.map_id, id_map, id_eq] using hF
  unfold eqOnAnsPred; dsimp only [OracleRAMTransducer.evalKernel]; simp only [simulateQ_bind]
  refine oracleComp_bind_congr_support _ _ _ fun pr0 hpr0 => ?_
  have hInv0 := hPostOf hR1I_s pr0 hpr0
  dsimp only [sim] at hFactor
  rw [hFactor _ pr0.2 hInv0 hAdvCliA, hFactor _ pr0.2 hInv0 (hEqPred.symm ▸ hAdvCliA), hEqPred]

end Stage1FlatHelpers

/-! ## §2. Deliverable — Unconditional Flat CLI 2-Stage → Session Leaf Theorem (`2 ^ 33 = 1 GiB`) -/

section FlatCliInst

variable (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
  (X : UnreachedPqxdhPrimitives)
  (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
  (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
  (w n T_A D_A : ℕ)
  (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
  (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
  (hFitsDA : Fits w (ramLinkFactor * D_A))
  (A : CliGameAdversary S ℓ (BitVec 512))
  (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
  (hA_ram : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
    (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (cliGameAdversaryReassoc A))
  (k : ℕ) (hk : k < qStart) (flip : Bool)

include hS hP hℓ hq32 hWin hnMin hW hFitsDA hA_inst hA_ram hk

set_option quotPrecheck false in
local notation "CliSessGame(" o "," adv ")" =>
  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
    (sessionSchemeFixedSpk
      (paramsIdsWithSpqr realPEParams.C
        (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
        (o).1.1 (o).1.2.1) ℓ (o).1.2.2)
    3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) (adv)

set_option quotPrecheck false in
local notation "CliSessLeafGoal(" ba ")" =>
  let P := modelPrims X realPEParams; let MP := cliModelPrimsA ℓ P
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR; let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n
  let D_sessH := ramLinkFactor * D_A + 2 ^ 33; let cSess := cliSessMPrimCap S ℓ qep b qStart qs
  let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
    x25519DecT x25519EncT b qStart qDR qInst
  let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => ba) () qTot false)
  let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ =>
    (Re.prefixRed k).eval2 o.2 flip qTot false
  ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
    (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
    𝒟[oa_dsl >>= fun o => CliSessGame(o, A_sm_dsl o)].boolBias ≤
      𝒟[oa_ram >>= fun o => CliSessGame(o, A_sm_ram o)].boolBias ∧
    (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
    SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ X25519Pt MP w T_sess D_sessH (qs k) cSess)
      (fun y => dslMaps (qs k)
        (v1SessionRedsHaltedClamped ℓ realPEParams.C realPEParams.Q.K y.1.1 y.1.2.1
          x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k))) A_sm_ram

/-- **Parametric Stage-1 Flat Bank-`0..3` CLI 2-Stage → Session Leaf Bound
(`cli_sessLeafMPrimBoundFlat_tight33_of_stage1`):**
links external CLI adversary `A` with any Stage-1 adapter `(B_A, R₁)` matching the public
`cliHop1_flatStage1_bundle` phase contract at relaxed caps (`relocTransducer1BitsTight R₁ ≤ 206,000,000`),
yielding `SessMixMapsInPreds` at unchanged `(T_sess, ramLinkFactor * D_A + 2 ^ 33, cSess)`. -/
theorem cli_sessLeafMPrimBoundFlat_tight33_of_stage1
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hFitIO : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (R₁ : OracleRAMTransducer) (hrR1 : R₁.r ≤ 256)
    (hRelocR1 : relocTransducer1BitsTight R₁ ≤ 206000000)
    (hL1I : R₁.initP.length ≤ 500) (hL1H : R₁.handleP.length ≤ 200000) (hL1F : R₁.finishP.length ≤ 200)
    (S_mem : ℕ) (stepMax : Fin 2 → ℕ)
    (hTimeR1 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n; let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      R₁.tInit + (∑ ki : Fin 2, counts ki * stepMax ki) + R₁.tFin ≤ ramTime c1_exec qTot nIO)
    (hStepFuel1 : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq))
    (hPhases :
      let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n; let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR; let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let ws := adapterWire S ℓ
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      ∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
        (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 S_mem ansW memOK
          (fun _ snap₀ => InvL qTot counts snap₀) (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ())) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
          InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
          let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
          let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
          RAMPhaseHaltsStepAt W w R₁.handleP tH 1 S_mem ansW memOK
            (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
              BitCodec.encode gq ++ out =
                BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
              InvL m rem' snap') snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
            R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
          InvL m rem snap →
          RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 S_mem ansW memOK
            (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
            snap (BitCodec.encode bOut) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
            snap (BitCodec.encode bOut)))
    (hDeqHop1 :
      let P := modelPrims X realPEParams; let MP := cliModelPrimsA ℓ P
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      deqOnAnsPred (spec := BhG S ℓ)
        (fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧ BhAnsWordWFSat w S ℓ q a)
        B_A (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
            (fun _ => cliGameAdversaryReassoc A) () qTot))) :
    CliSessLeafGoal(B_A) := by
  intro P MP qDR qInst qTot T_sess D_sessH cSess Re oa_dsl A_sm_dsl
  have ⟨kPt, hkPt512, hPtEq⟩ := x25519Pt_fixed_width
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hSG := realSessionGroupAndKemOK hℓ
  let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
  let counts := bhKindCounts b qStart qDR; let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let c_min := modelStepCostMin S ℓ qep b qStart qs
  let T_adapt := cliTimeAdapted S ℓ qep b qStart qs T_A n
  let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
  have hqk_le_qInst : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hnLeAns : n ≤ nAns := by dsimp [nAns]; unfold sessionGameAnsBound; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
  have hnLeIO : n ≤ nIO := le_trans hnLeAns hnAnsLeIO
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by
    dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  obtain ⟨⟨Sp_A, r_A0, p_A0, dOut, hBitsA0, hRunA0⟩, hAllFitA⟩ := hA_ram
  obtain ⟨hHaltsA0, hCanonA0, hEqA0⟩ := hRunA0 () (by simp [BitCodec.encode])
  obtain ⟨hQTotA0, hKindA0⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA_inst
  obtain ⟨hBitsA_le, hLenA_le, hrA_imm, hHaltsA', hCanonA', hEqA', hAdvKind, hASitesFit, hDispA⟩ :=
    flatInst_compressAdv (kindOf := bhQueryKind) (counts := counts) hWin hFitsDA hBitsA0
      hHaltsA0 hCanonA0 hEqA0 hKindA0
  let p_A := compressRAMProgram p_A0
  have hAddrB := cliAddrBudget_lt_bank_and_ramWidthOK S ℓ qep b qStart qs w n T_A hWin hW
  obtain ⟨InvL, ⟨hR1I_s, hR1I_c⟩, hR1H_sc, hR1F_sc⟩ := hPhases
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  have hW_comp := cliRAMWidthOK_comp_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  have hTki := modelTimeKi_le_comp_part S ℓ qep b qStart qs T_adapt n
  have hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO := by
    refine ramWidthOK_mono ?_ le_rfl hW_model
    unfold CryptoVerification.E2E.Abstract.modelAddrBudget sessionTimeH
    dsimp only [T_ki, T_adapt, cliTimeKi, qDR, qInst, qTot, nIO] at hTki ⊢; clear * - hTki; omega
  obtain ⟨B⟩ := flatPrefixBundle_build (Pt := X25519Pt) S ℓ lawful_x25519Pt x25519Pt_fixed_width hS P
    realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta
    hP hSpqr hSG b qStart qs hq32 k hk w n (cliAddrBudget S ℓ qep b qStart qs T_A n) T_ki flip
    hWin hnMin hW hW_comp hW_chain fun W_R_exec T_split hSplitSlack => by
      have h1 : 12 * W_R_exec ≤ T_ki := by
        dsimp [T_ki]; unfold cliTimeKi modelTimeKi
        dsimp only [c_min, qTot, qDR, nIO] at hSplitSlack ⊢; clear * - hSplitSlack; omega
      have hModMono : CryptoVerification.E2E.Abstract.modelAddrBudget S ℓ qep b qStart qs T_adapt n ≤
          cliAddrBudget S ℓ qep b qStart qs T_A n := le_rfl
      unfold CryptoVerification.E2E.Abstract.modelAddrBudget at hModMono
      dsimp only [T_ki, T_adapt, cliTimeKi, qDR, qInst, qTot, nIO] at h1 hTki hModMono ⊢
      clear * - h1 hTki hModMono; omega
  let Rw := wrapHaltCap2 ℓ B.R
  have hR1_mem_bank : ramTime c1_exec qTot nIO ≤ bankSz w := by
    have h1 := hAddrB.1; have h2 := hAddrB.2.2.1; unfold bankSz
    dsimp only [c1_exec, qTot, qDR, nIO] at h1 h2 ⊢; clear * - h1 h2; omega
  have hSlotQA := B.hBuf (n + nAns + 1) (by clear * - hnLeIO hnAnsLeIO hnIO_ge_28; omega)
  let T_R1_tot := ramTime c1_exec qTot nIO; let T_R2_tot := B.T_split + 16 * (counts 0 + counts 1 + 1)
  let InvR1 : ℕ → (Fin 2 → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop :=
    fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ =>
      InvL fuelA rem₀ snap₁ ∧ (∀ ki : Fin 2, rem₀ ki ≤ rem₁ ki) ∧
      qP1 = 0 ∧ wP1 = 0 ∧ fuelA ≤ qG1 ∧ rem₀ 0 * stepMax 0 + rem₀ 1 * stepMax 1 + R₁.tFin ≤ tR1
  have hR1Mem : ∀ s : Finset ℕ, (∀ a ∈ s, a < T_R1_tot) → ∀ a ∈ s, a < bankSz w :=
    fun _ hs a ha => lt_of_lt_of_le (hs a ha) hR1_mem_bank
  have hSumStep : counts 0 * stepMax 0 + counts 1 * stepMax 1 = ∑ ki : Fin 2, counts ki * stepMax ki := by
    simp [Fin.sum_univ_two]
  have hSpec := B.mkCliSpecAt (G₀ := BhCliGA S ℓ) (p_A := p_A) (dOut := dOut) (T_A := T_A)
    (Sp_A := Sp_A) (n_A := n) (T_R1_tot := T_R1_tot) (ans_A := cliGameAnsBudget S ℓ qep)
    (kindOf0 := bhQueryKind) (R₁ := R₁) hrR1 (ws₁ := adapterWire S ℓ) (InvR1 := InvR1)
    (r1InHi3 := false) lawful_x25519Pt x25519Pt_encode_le_512 hP hSpqr hℓ hWin
    ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    (lawful_bhCliGA_domain S ℓ)
    (fun gq => by rcases gq with a | b <;> (change 0 < (_ :: BitCodec.encode _).length; simp))
    hHaltsA' hCanonA' hAdvKind (cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
    hSlotQA.1 (lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotQA.2.1))
    (le_trans (Nat.add_le_add_left (wordsFor_mono w (by omega : n ≤ n + 2)) 1)
      (B.hBuf n (by clear * - hnLeIO hnIO_ge_28; omega)).2.2)
    hASitesFit (B.hPhaseSitesFit R₁.initP (by omega)) (B.hPhaseSitesFit R₁.handleP (by omega))
    (B.hPhaseSitesFit R₁.finishP (by omega)) (fun _ _ _ _ _ _ _ _ h => h.2.2.1.le)
    ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly_at (Nat.zero_le _) hR1Mem
      (fun _ _ ⟨_, bq, hEq⟩ => ⟨bq, hEq⟩)
      (fun _ _ tU qG htU hqG hI => by
        refine ⟨by dsimp [T_R1_tot, c1_exec, qTot, qDR, nIO] at htU hTimeR1 ⊢
                   clear * - htU hTimeR1; omega,
          le_rfl, by omega, hqG, le_rfl, fun _ hDec => ?_⟩
        have hqG0 : qG = 0 := Nat.eq_zero_of_le_zero hqG; subst hqG0
        rw [remDecN_zero_eq hDec]
        exact ⟨hI, fun _ => le_rfl, rfl, rfl, le_rfl,
          by dsimp [T_R1_tot, c1_exec, qTot, qDR, nIO, counts] at htU hTimeR1 hSumStep ⊢
             clear * - htU hTimeR1 hSumStep; omega⟩)
      hR1I_s hR1I_c, ramPhaseCanonQueriesWhere_of_zeroQ _ hR1I_s⟩
    (fun _ _ _ _ _ _ _ _ g0q hInv _ _ _ hk₁ => by
      subst hk₁; have := hInv.2.1 (bhQueryKind g0q); omega)
    (fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hInv hPos hLen => by
      rcases hInv with ⟨hInvL, hRemLe, hqP1, hwP1, hQG1, hTR1⟩; subst hqP1 hwP1
      obtain ⟨hSH, hCH⟩ := hR1H_sc fuelA rem₀ snap₁ g0q hInvL hPos hLen
      have hFuelLe := hStepFuel1 g0q hLen
      have hFuelPos : 1 ≤ stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game g0q := by
        by_contra h0
        have ht0 : stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game g0q = 0 := by omega
        rw [ht0] at hSH; exact hSH.choose_spec.2
      refine ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly_at hFuelPos hR1Mem
        (fun _ _ ⟨bq, _, _, _, hEq⟩ => ⟨bq, hEq⟩)
        (fun _ _ tU qG htU hqG ⟨hOutLen, hEnc, hInvL'⟩ => by
          have hStepLe := htU.trans hFuelLe
          have hUpdT := fin2_update_sub1_sum rem₀ stepMax (bhQueryKind g0q) hPos
          refine ⟨by clear * - hStepLe hUpdT hTR1; omega, le_rfl,
            by clear * - hqG hQG1; omega, hqG, le_rfl, hOutLen, hEnc.symm, fun rem₁' hDec =>
              ⟨hInvL', remDecN_update_le hqG hRemLe hDec, rfl, rfl,
                by clear * - hqG hQG1; omega, by clear * - hStepLe hUpdT hTR1; omega⟩⟩) hSH hCH,
        ramPhaseCanonQueriesWhere_mono
          (fun _ _ ⟨bq, hK, hL, hRL, hEq⟩ => Or.inr ⟨bq, hK, hL, hRL, hEq⟩) hCH⟩)
    (fun fuelA rem₀ tR1 qP1 _ wP1 _ snap₁ b₁ hInv => by
      rcases hInv with ⟨hInvL, _, hqP1, hwP1, _, hTR1⟩; subst hqP1 hwP1
      obtain ⟨hSF, hCF⟩ := hR1F_sc fuelA rem₀ snap₁ b₁ hInvL
      exact ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly_at (Nat.zero_le _) hR1Mem
        (fun _ _ ⟨_, bq, hEq⟩ => ⟨bq, hEq⟩)
        (fun _ _ tU qG htU hqG hDec =>
          ⟨by clear * - htU hTR1; omega, le_rfl, by omega, hqG, le_rfl, hDec⟩)
        hSF hCF, ramPhaseCanonQueriesWhere_of_zeroQ _ hSF⟩)
  have hDA_lt192 : D_A < 2 ^ 192 :=
    lt_of_lt_of_le (by unfold Fits ramLinkFactor at hFitsDA; omega)
      (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨hCodeLen, hTR2_le, hSt1Fix, hG1Step, hAdvStep, hResOv, hPrim2, hSessStep⟩ :=
    flatCli_codeLen_and_stepBounds (ℓ := ℓ) (qep := qep) (n := n) (n_A := n)
      (T_split := B.T_split) (b := b) (qStart := qStart) (qs := qs) (R₁ := R₁) (R := B.R)
      hWin hDA_lt192 hnLeIO hLenA_le hDispA hL1I hL1H hL1F B.hRwLenSum
  have hTimeBudget :
      flatCliTotalTime w 58 512 T_A qTot T_R1_tot 0 qTot 0 T_R2_tot (2 * c_min) (qs k)
        B.W_R_exec n nAns nIO nAns (18 * ℓ + 2 ^ 26) nIO nAns true p_A R₁ Rw +
        18 * (0 + 2 * c_min) + 16 ≤
      T_ki + qs k * (84 * (nIO + 1) + 1600) + 1000 := by
    unfold flatCliTotalTime flatCliRemTime; simp only [Nat.mul_zero]
    dsimp only [T_ki]; unfold cliTimeKi modelTimeKi cliTimeAdapted
    exact nat_flatTime_le false hnIO_ge_28 hTR2_le hSt1Fix hG1Step hAdvStep hResOv
      hPrim2 hSessStep (by unfold linkOverhead; ring) B.hSplitSlack (fun h => by cases h)
  let E := flatCliSession_baseEnv_on MP lawful_x25519Pt kPt hkPt512 hPtEq hP hSpqr hWin hℓ
    hqk_le_qInst (hq32 k hk) hnMin hW_chain B.G_geom p_A dOut bhQueryKind counts R₁ hrR1
    (adapterWire S ℓ) bhQueryKind counts (fun _ => False) (fun _ => 1)
    (fun g0q k₁ => k₁ = bhQueryKind g0q) (fun _ => False) Rw B.hRwr
    (prefixWire S ℓ X25519Pt) (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0)
    flip hSpec hrA_imm hCodeLen hBitsA_le hRelocR1 B.hRwReloc
    (c_pref := cliAdapterStepCostMin S ℓ b qStart qDR + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs)
    (by have h1 : c_min ≤ modelAdvKMPrimCap S ℓ qep b qStart qs := Nat.min_le_left _ _; omega)
    (by dsimp [T_ki]; unfold cliTimeKi modelTimeKi; dsimp [c_min]; omega) hTimeBudget
  have hBh' : BhTargetAdvPerInstanceBounded S B_A b qStart qs :=
    ⟨hBh.1, hBh.2.1, hBh.2.2.1, hBh.2.2.2.1, hBh.2.2.2.2.1,
     hBh.2.2.2.2.2.1, hBh.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.2⟩
  have hDeqARaw := hDeqHop1.trans (deqOnAnsPred.of_eqOnAnsPred
    (flatCli_eqKernelR1 S ℓ qep w n T_A qTot S_mem counts MP R₁ p_A dOut A hP hSpqr
      (isQueryBoundP_mono_pred hQTotA0 (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl)
      (fun ki => isQueryBoundP_mono_pred (hKindA0 ki)
        (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl)
      hAllFitA hEqA' InvL _ hR1I_s fun m rem snap gq hI hP0 hL =>
        (hR1H_sc m rem snap gq hI hP0 hL).1))
  exact ⟨_, _, _, B.close_sessMix lawful_x25519Pt x25519Pt_fixed_width hP hSpqr hSG hk (hq32 k hk)
    D_sessH cSess hWin hnMin B_A _ hBh' hFitIO hDeqARaw _ _ E
    (by have hG : flatCliProlSubGlue ≤ 600000 := by decide
        change ramLinkFactor * D_A + 2 * 206000000 + 1500000000 + flatCliProlSubGlue + 5820000000 + 5690000 ≤
          ramLinkFactor * D_A + 2 ^ 33
        clear * - hG; omega)
    (by dsimp [cSess, qDR, qInst]; unfold cliSessMPrimCap modelSessMPrimCap; dsimp; omega)
    (fun hNoAb hSessQB => flatCliSession_honest_coupling_pred MP x25519Pt_encode_le_512 hP hSpqr hSpec
      (SessHonestAns ℓ) (sessHonestAns_imp_short S) hNoAb hSessQB)⟩

/-- **Concrete Flat Bank-`0..3` CLI 2-Stage → Session Leaf Bound
(`cli_sessLeafMPrimBoundFlat_tight33_closed`):**
instantiates `cli_sessLeafMPrimBoundFlat_tight33_of_stage1` with `cliHop1Transducer`, yielding
the unconditional flat-linked CLI Session leaf bound at `ramLinkFactor * D_A + 2 ^ 33`,
`cliTimeSess`, and `cliSessMPrimCap`. -/
theorem cli_sessLeafMPrimBoundFlat_tight33_closed :
    CliSessLeafGoal(cliDslBA_hop1 S ℓ b qStart A) := by
  have hAddrB := cliAddrBudget_lt_bank_and_ramWidthOK S ℓ qep b qStart qs w n T_A hWin hW
  have hW_adapt := ramWidthOK_mono (Nat.mul_le_mul_left 16 hAddrB.2.2.1) le_rfl hW
  let H₁ := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hWin
    (cliHop1QueryCodecSpecTotal S ℓ w hWin hℓ) H₁
  obtain ⟨hrR1, hRelocR1, hL1I, hL1H, hL1F, hTimeR1, hStepFuel1, hPhases, hBundleA⟩ :=
    cliHop1_flatStage1_bundle S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  obtain ⟨_, _, hDeqHop1⟩ := hBundleA A hA_inst hA_ram.2
  exact cli_sessLeafMPrimBoundFlat_tight33_of_stage1 S ℓ hS X hP qep hℓ b qStart qs hq32
    w n T_A D_A hWin hnMin hW hFitsDA A hA_inst hA_ram k hk flip
    (cliDslBA_hop1 S ℓ b qStart A)
    (cliDslBA_hop1_perInstanceQueryBounds S ℓ A b qStart qs hA_inst).1
    (cliDslBA_hop1_allQueriesFit S ℓ qep n b qStart A hA_ram.2).1
    R₁ hrR1 (le_trans hRelocR1 (by decide))
    (le_trans hL1I (by decide)) (le_trans hL1H (by decide)) (le_trans hL1F (by decide))
    H₁.w0.S_mem (hop1StepMax w S ℓ b qStart (sessionIOBound ℓ qep n))
    hTimeR1 hStepFuel1 hPhases (hDeqHop1 X hP)

end FlatCliInst

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst
