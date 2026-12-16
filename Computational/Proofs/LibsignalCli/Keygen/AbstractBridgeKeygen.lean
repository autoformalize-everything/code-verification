/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.HeadlineKeygenAbstract
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
-- proof-setup: allow-public-import (CliHaltedPointwiseCoupledKeygen in CliKeygenAbstractLinksAt)
public import Computational.Proofs.LibsignalCli.Keygen.DirBridge
-- proof-setup: allow-public-import (deqOnAnsAt, sessMPrimLeafPredsEqOn, SessMixMapsInPreds in CliKeygenAbstractLinksAt)
public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
-- proof-setup: allow-public-import (redsHalted in CliKeygenAbstractLinksAt)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
-- proof-setup: allow-public-import (v1SessionRedsHaltedClamped in CliKeygenAbstractLinksAt)
public import Computational.Proofs.LibsignalCli.HeadlineSession
-- proof-setup: allow-public-import (gameRTrackHalted, sampledSessionPqrOf in CliKeygenAbstractLinksAt)
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
-- proof-setup: allow-public-import (dslMaps in CliKeygenAbstractLinksAt)
public import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MainHaltedCompBound
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas
import Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256

/-!
# Abstract Word-RAM Headline Bridge for the `keygen`-Backed PQXDH CLI

Mirrors `WordRAM/Form1/Cli/AbstractBridge.lean` for the directory-opaque `keygen` headline
`CliPqxdhBinarySecureWithKeygenAbstract`:
* Defines `CliKeygenAbstractLinksAt` / `CliKeygenAbstractLinks` (flat exponent `1` on
  `ramLinkFactor`, default `(2 ^ 29, 2 ^ 31, 2 ^ 33)` advice budgets, over `SetupMatchesKeygen S`
  and `CliHaltedPointwiseCoupledKeygen`);
* Assembles `cliAbstractKeygenConclusion_elf_of_cliLink` and `cliElfSecureWithKeygenAbstractAt_of_cliLink`
  from `KeygenPatchRun`, `DirBridge`, `ConcreteX25519Prims`, and
  `kyber1024_kem_delta_correct_proof`;
* Assembles the top-level bridge `cliPqxdhBinarySecureWithKeygenAbstract_of_cliLink` consuming
  `hL4 : CliPqxdhBinaryCorrect bytes` purely on the proof side (keeping `L4` decoupled from
  `CliPqxdhBinarySecureWithKeygenAbstract`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.AbstractBridgeKeygen

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open _root_.MainSecurity (Fits GameAdvRAMWithinBudget RAMWidthOK RAMWordWindow ramLinkFactor ramWireMax)
open _root_.SignalPqxdh (
  BoundedAdv CryptoWellFormedPrimitivesδ KemDeltaCorrect KeyInd1KeyRealAdvantage
  KeyInd1KeyRoAdvantage KeyIndAdversary QueryBudget Setup
)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget pqxdhTimeH)
open _root_.CryptoGames.LibsignalSession (IdentityKey)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncPt x25519EncT x25519Dh)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (spqrV1SessionUniformCoins)
open CryptoVerification.E2E (
  CliGameAdversary CliGameAdversaryPerInstanceBounded CliHonestSendCoins SessAdv SetupMatchesKeygen
  cliGameAdversaryReassoc configRefuseEarlyBobCorr keyIndReductionBudget modelPrimsWithKeygen
  paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp v1SessionRedsHaltedClamped
)
open CryptoVerification.E2E.Abstract (
  BhKeygenCliGA CliAbstractKeygenConclusion KeyIndMPrimRAMWithin cliKeygenAddrBudget
  cliKeygenAdvKMPrimCap cliKeygenAdviceBudget cliKeygenGameAnsBudget
  cliKeygenKeyIndPrimAdviceBudget cliKeygenModelPrimsA cliKeygenSessMPrimCap cliKeygenTimeKi
  cliKeygenTimeSess cliKeygenWireMin pqxdhKeyIndMPrimInSecBoundδ realMathOracles
  sessionAdviceBudget sessionIOBound
)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.LibsignalCli.Abstract (
  CliPqxdhBinarySecureWithKeygenAbstract CliPqxdhBinarySecureWithKeygenAbstractAt
  CliPqxdhElfSecureWithKeygenAbstract CliPqxdhElfSecureWithKeygenAbstractAt
)
open CryptoVerification.SignalSession (
  CliPqxdhBinaryCorrect CliPqxdhElfCorrect CliReachesSampleNttStuckKeygen cliRun realPEParams
  realPEParamsWithKeygen
)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (
  gameRTrackHalted sampledSessionPqrOf
)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (
  KeyIndMPrimSharedRoWitness deqOnAnsAt keyInd1KeyReal_le_ro_add_of_sharedRoWitness
  sessMPrimLeafPredsEqOn
)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMixMapsInPreds)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.LibsignalCli.Keygen.DirBridge (CliHaltedPointwiseCoupledKeygen)

/-! ## 1. Flat-linked Word-RAM obligation bundle (`CliKeygenAbstractLinksAt`) -/

/-- Flat-linked Word-RAM link obligations for `CliPqxdhElfSecureWithKeygenAbstractAt` (flat
exponent `1` on `ramLinkFactor`, over `SetupMatchesKeygen S`, `realMathOracles`,
`realPEParamsWithKeygen`, and `CliHaltedPointwiseCoupledKeygen`). -/
@[expose] def CliKeygenAbstractLinksAt (D_cli D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  SetupMatchesKeygen S →
  ℓ < 10 ^ 6 →
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  CryptoWellFormedPrimitivesδ P →
  ∀ (δ_kem : ℝ≥0∞), KemDeltaCorrect P δ_kem →
  ∀ (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_A D_A : ℕ),
    RAMWordWindow w →
    cliKeygenWireMin ≤ n →
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    RAMWidthOK w (16 * cliKeygenAddrBudget S ℓ qep b qStart qs T_A n) nIO →
    Fits w (ramLinkFactor * D_A + D_cli) →
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      CliHonestSendCoins A →
      GameAdvRAMWithinBudget (BhKeygenCliGA S ℓ) w n (cliKeygenGameAnsBudget S ℓ qep) T_A qTot D_A
        (cliGameAdversaryReassoc A) →
      let MP := cliKeygenModelPrimsA ℓ P
      let b_ki := keyIndReductionBudget S qStart b
      let T_ki := cliKeygenTimeKi S ℓ qep b qStart qs T_A n
      let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18)
      let T_sess := cliKeygenTimeSess S ℓ qep b qStart qs T_A n
      let cAdvK := cliKeygenAdvKMPrimCap S ℓ qep b qStart qs
      let cSess := cliKeygenSessMPrimCap S ℓ qep b qStart qs
      let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT b qStart qDR qInst
      ∃ B_A : OracleComp (unifSpec + BhG S ℓ) Bool,
        TargetAdvPerInstanceBounded B_A b qStart qs ∧
        CliHaltedPointwiseCoupledKeygen S ℓ realMathOracles realPEParamsWithKeygen qep b qStart qs
          A B_A ∧
        (∃ advK_ram : BoundedAdv (KeyIndAdversary S) b_ki,
          KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli)
            b_ki.q_total cAdvK advK_ram.1.run ∧
          deqOnAnsAt (spec := SignalPqxdh.keyIndSpec S) (keyIndAnsBudget S)
            (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run ∧
          KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki (ramLinkFactor * D_A + D_cli)
            b_ki cAdvK advK_ram) ∧
        (n ≤ ramWireMax →
          KeyInd1KeyRoAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
            pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim
              (ramLinkFactor * D_A + D_ki) cAdvK) ∧
        (∀ k < qStart, ∀ flip : Bool,
          let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
          let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ =>
            (Re.prefixRed k).eval2 o.2 flip qTot false
          ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
            (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
            𝒟[oa_dsl >>= fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr realPEParams.C
                      (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                      o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                  (A_sm_dsl o)].boolBias ≤
              𝒟[oa_ram >>= fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr realPEParams.C
                      (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                      o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                  (A_sm_ram o)].boolBias ∧
            (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
            SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k)
              (fun o => o.1.2.2)
              (sessMPrimLeafPredsEqOn ℓ X25519Pt MP w T_sess (ramLinkFactor * D_A + D_sess)
                (qs k) cSess)
              (fun o => dslMaps (qs k)
                (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
                  o.1.1 o.1.2.1 x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k)))
              A_sm_ram)

/-- Default `CliKeygenAbstractLinksAt` instantiated at
`(cliKeygenAdviceBudget, cliKeygenKeyIndPrimAdviceBudget, sessionAdviceBudget) =
(2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliKeygenAbstractLinks (S : Setup) (ℓ : ℕ) : Prop :=
  CliKeygenAbstractLinksAt cliKeygenAdviceBudget cliKeygenKeyIndPrimAdviceBudget
    sessionAdviceBudget S ℓ

/-! ## 2. Per-run, ELF-direct, and L4-decoupled binary headline bridges -/

private theorem realPEParamsWithKeygen_toUnreachedPrims_eq :
    realPEParamsWithKeygen.toUnreachedPrims realMathOracles =
      CryptoVerification.E2E.realUnreachedPrims _root_.CryptoGames.MLKEM.kyber1024KemKeyGen := by
  rfl

private theorem withExcusedAbortTermWithKeygen_mono {Pt : Type} (S : Setup)
    (run : CryptoVerification.SignalSession.CliRun)
    (M : CryptoVerification.E2E.MathPqxdhOracles)
    (W : CryptoVerification.E2E.PEParamsWithKeygen) (ℓ qep : ℕ)
    (decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt)
    (encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (exc? : Option (CryptoVerification.SignalSession.Inputs → Prop)) {r₁ r₂ : ℝ≥0∞}
    (h : r₁ ≤ r₂) :
    CryptoVerification.E2E.withExcusedAbortTermWithKeygen S run M W ℓ qep decT encT A exc? r₁ ≤
      CryptoVerification.E2E.withExcusedAbortTermWithKeygen S run M W ℓ qep decT encT A exc? r₂ := by
  cases exc? with
  | none => exact h
  | some _ => exact add_le_add h le_rfl

private theorem cliDslRawClause1_elf_keygen_of_coupled (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hElf : CliPqxdhElfCorrect elf)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (δ_kem : ℝ≥0∞)
    (hKemBin : KemDeltaCorrect
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) δ_kem)
    (δ_spqr : ℝ≥0∞)
    (hSpqrKem : realPEParamsWithKeygen.base.Q.K.CorrectWith δ_spqr)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hCoupled : CliHaltedPointwiseCoupledKeygen S ℓ realMathOracles realPEParamsWithKeygen qep
      b qStart qs A B_A) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    let advK_B : KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    CryptoVerification.E2E.CliPqxdhWithKeygenAdvantage S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A ≤
      CryptoVerification.E2E.withExcusedAbortTermWithKeygen S (cliRun elf) realMathOracles
        realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A
        (some (CliReachesSampleNttStuckKeygen elf))
        (2 * KeyInd1KeyRealAdvantage S P advK_B +
          (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
            𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
              fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
                  realPEParams.C.F realPEParams.Q.K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr realPEParams.C
                      (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                      o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                  ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
          2 * _root_.SignalPqxdh.Security.kemDecapsFailureTermActive S b.q_on δ_kem +
          2 * (qDR : ℝ≥0∞) * δ_spqr) := by
  intro P qDR qInst qTot Re advK_B
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  obtain ⟨_hReds_cost, hComp⟩ :=
    Computational.Proofs.LibsignalCli.MainHaltedCompBound.haltedCompositionRedsBound_redsHalted
      (Pt := X25519Pt) S ℓ
  let run := cliRun elf
  let Wp : CryptoVerification.E2E.PEParams := realPEParams
  let exc6 := CliReachesSampleNttStuckKeygen elf
  let run₀ := Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.patchRunWithKeygen exc6 run X Wp
  obtain ⟨hSpec5, _hNoMatch, hKg, hDir⟩ := hElf X
  have hImp : ∀ i, CryptoVerification.SignalSession.CliReachesSampleNttStuck elf i → exc6 i :=
    fun _ h => Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas.cliReachesSampleNttStuck_imp_keygen h
  have hCli₀ : CryptoVerification.SignalSession.CliSpecPqxdh run₀ X Wp :=
    Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.cliSpecPq_patchRunWithKeygen hImp hSpec5
  have hKg₀ : CryptoVerification.SignalSession.CliSpecPqxdhKeygen run₀ Wp :=
    Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.cliSpecPqxdhKeygen_patchRunWithKeygen hKg
  have hDir₀ : Computational.Proofs.LibsignalCli.Keygen.DirBridge.CliSpecDirReadEquivTotal run₀ Wp :=
    Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.cliSpecDirReadEquiv_patchRunWithKeygen
      hImp hSpec5 hDir
  have hK_tot :=
    Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses.encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      (K := Wp.Q.K) rfl
  have hD : ∀ k x, Wp.C.D k (Wp.C.E k x) = x :=
    LibsignalBinary.UntrustedSpecs.Crypto.Aes256.aes256Dec_aes256Enc
  have hRun0 := hCoupled run₀ hCli₀ hKg₀ hDir₀ δ_kem hKemBin δ_spqr hSpqrKem
  obtain ⟨_hQ_ki, _hQ_sm, hTel⟩ := hComp X Wp hK_tot hP x25519Dh x25519EncPt x25519EncT x25519DecT
    qep hℓ
    Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519Dh_commutes
    Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519RealizesDh_realCrypto
    Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519DecT_x25519EncT
    Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519EncT_ne_dummyKey
    Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519Dh_zero
    hD b qStart qs B_A hB_qb
  have hTrans :=
    Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.cliPqWithKeygenAdvantage_le_add_badProb
      S (run := run) (run₀ := run₀) realMathOracles realPEParamsWithKeygen ℓ qep
      x25519DecT x25519EncT A
      (bad := CryptoVerification.E2E.CliKeygenExcusedAbort exc6 run)
      (fun i hi =>
        (Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.patchRunWithKeygen_eq_of_not
          (run := run) (X := X) hi).symm)
  have hTrackEq :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$>
              Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.gameRSessionTracked
                (Computational.Proofs.LibsignalCli.MainHaltedDefs.kemFailCoreTracker Wp.C.F Wp.Q.K)
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                    o.1.1 o.1.2.1)
                  ℓ o.1.2.2)
                (2 + 1) qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) =
      ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf Wp.C.F Wp.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                  o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias := by
    refine Finset.sum_congr rfl fun k _ => iSup_congr fun flip => ?_
    simp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound.gameRSessionTracked_kemFailCoreTracker_eq]
  have hTel' := hTel.trans (le_of_eq (congrArg (_ + ·) hTrackEq))
  have hRun0' := hRun0.trans (add_le_add (add_le_add hTel' le_rfl) le_rfl)
  exact hTrans.trans (add_le_add hRun0' le_rfl)

/-- Per-run `keygen`-backed ELF-direct CLI conclusion (`CliAbstractKeygenConclusion`) from
`CliPqxdhElfCorrect elf` and `CliKeygenAbstractLinksAt`. -/
theorem cliAbstractKeygenConclusion_elf_of_cliLink (D_cli D_ki D_sess : ℕ)
    (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hElf : CliPqxdhElfCorrect elf)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (δ_kem : ℝ≥0∞)
    (hKemBin : KemDeltaCorrect
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) δ_kem)
    (δ_spqr : ℝ≥0∞)
    (hSpqrKem : realPEParamsWithKeygen.base.Q.K.CorrectWith δ_spqr)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ)
    (hwWin : RAMWordWindow w) (hnMin : cliKeygenWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliKeygenAddrBudget S ℓ qep b qStart qs T_A n)
      (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hCoins : CliHonestSendCoins A)
    (hRAM : GameAdvRAMWithinBudget (BhKeygenCliGA S ℓ) w n (cliKeygenGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (cliGameAdversaryReassoc A))
    (hLinks : CliKeygenAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliAbstractKeygenConclusion D_cli D_ki D_sess S ℓ w n T_A D_A (cliRun elf)
      realMathOracles realPEParamsWithKeygen
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)
      (some (CliReachesSampleNttStuckKeygen elf)) δ_kem δ_spqr qep b qStart qs A := by
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  let MP := cliKeygenModelPrimsA ℓ P
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let b_ki := keyIndReductionBudget S qStart b
  let T_ki := cliKeygenTimeKi S ℓ qep b qStart qs T_A n
  let D_B := ramLinkFactor * D_A + D_cli
  let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18)
  let D_prim := ramLinkFactor * D_A + D_ki
  let T_sess := cliKeygenTimeSess S ℓ qep b qStart qs T_A n
  let D_sessH := ramLinkFactor * D_A + D_sess
  let cAdvK := cliKeygenAdvKMPrimCap S ℓ qep b qStart qs
  let cSess := cliKeygenSessMPrimCap S ℓ qep b qStart qs
  let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
    x25519DecT x25519EncT b qStart qDR qInst
  have hSG := Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge.realSessionGroupAndKemOK hℓ
  obtain ⟨B_A, hB_tgt, hCoupled, ⟨advK_ram, hAdvK_mprim, hAdvK_eqOn, hAdvK_shared⟩, hClause2, hSessLeaf⟩ :=
    hLinks hSetup hℓ hP δ_kem hKemBin qep b qStart qs hq32 w n T_A D_A hwWin hnMin hW hFitsD
      A hA hCoins hRAM
  have hRaw :=
    cliDslRawClause1_elf_keygen_of_coupled S ℓ elf hElf hP δ_kem hKemBin δ_spqr hSpqrKem qep hℓ
      b qStart qs A B_A hB_tgt hCoupled
  have hKiRealEq :
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ =
        KeyInd1KeyRealAdvantage S P advK_ram.1 :=
    Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.keyInd1KeyReal_advantage_eq_of_deqOnAnsAt
      hP hAdvK_eqOn
  have hKiRoEq :
      KeyInd1KeyRoAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ =
        KeyInd1KeyRoAdvantage S P advK_ram.1 :=
    Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.keyInd1KeyRo_advantage_eq_of_deqOnAnsAt
      hP hAdvK_eqOn
  have hSessSum_le :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr realPEParams.C
                  (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                  o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) ≤
      ∑ k ∈ Finset.range qStart,
        CryptoVerification.E2E.Abstract.sessionAbstractBound realPEParams.C x25519Dh x25519EncPt
          qep (qs k) _root_.CryptoGames.RFC7748.x25519Delta
          (CryptoVerification.E2E.Abstract.evalSessMPrimInSecs ℓ X25519Pt MP qep (qs k) w T_sess
            D_sessH cSess) := by
    refine Finset.sum_le_sum fun k hk => iSup_le fun flip => ?_
    have hk_lt : k < qStart := Finset.mem_range.mp hk
    obtain ⟨St, oa_ram, A_sm_ram, hBias_le, hMQ_ram, hInP⟩ := hSessLeaf k hk_lt flip
    have hStep1 :=
      Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound.boolBias_gameRTrackHalted_session_mixAvg_mw_le
        ℓ realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
        hSG.encaps1_total hSG.sym_roundtrip hℓ hSG.dh_commutes hSG.x25519_realizes
        hSG.dec_enc hSG.enc_ne_dummy hSG.dh_zero hSG.dh_ker_uniform
        qep (qs k) (hq32 k hk_lt) _root_.CryptoGames.RFC7748.x25519Delta hSG.dh_base_coll
        oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram hMQ_ram
    have hCollapse :=
      Computational.Proofs.WordRAM.Session.AbstractBoundCollapse.sessionAdvantageMixAvgGMW_le_of_preds
        realPEParams.C x25519Dh x25519EncPt x25519EncT qep (qs k)
        _root_.CryptoGames.RFC7748.x25519Delta oa_ram (fun o => o.1.1) (fun o => o.1.2.1)
        (fun o => o.1.2.2)
        (fun o => dslMaps (qs k)
          (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
            o.1.1 o.1.2.1 x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k)))
        A_sm_ram
        (sessMPrimLeafPredsEqOn ℓ X25519Pt MP w T_sess D_sessH (qs k) cSess)
        (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.toScalarVals
          (CryptoVerification.E2E.Abstract.evalSessMPrimInSecs ℓ X25519Pt MP qep (qs k) w T_sess
            D_sessH cSess))
        hInP
        (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.sessLeafPredsBounded_evalSessMPrimInSecs_eqOn
          ℓ X25519Pt
          Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge.x25519Pt_encode_le_512
          MP qep (qs k) w T_sess D_sessH cSess)
    rw [Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.sessionBoundScalar_eq_sessionAbstractBound] at hCollapse
    exact hBias_le.trans (hStep1.trans hCollapse)
  refine ⟨?_, fun hnMax ε_ro hRo => ?_⟩
  · have hC1 : KeyInd1KeyRealAdvantage S P advK_ram.1 ≤
        CryptoVerification.E2E.Abstract.InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki D_B b_ki
          cAdvK :=
      Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.le_inSecKeyInd1KeyRealMPrim
        (MP := MP) advK_ram hAdvK_mprim
    refine hRaw.trans (withExcusedAbortTermWithKeygen_mono S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A _ ?_)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hKiRealEq.le.trans hC1) zero_le) hSessSum_le) le_rfl) le_rfl
  · have hRoStep : KeyInd1KeyRealAdvantage S P advK_ram.1 ≤
        KeyInd1KeyRoAdvantage S P advK_ram.1 + ε_ro :=
      keyInd1KeyReal_le_ro_add_of_sharedRoWitness (MP := MP) hAdvK_shared hRo
    have hL1Step : KeyInd1KeyRoAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim D_prim cAdvK :=
      hClause2 hnMax
    have hC2 : KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim D_prim cAdvK + ε_ro := by
      rw [← hKiRealEq, ← hKiRoEq] at hRoStep
      exact hRoStep.trans (add_le_add hL1Step le_rfl)
    refine hRaw.trans (withExcusedAbortTermWithKeygen_mono S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A _ ?_)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hC2 zero_le) hSessSum_le) le_rfl) le_rfl

/-- Abstract ELF-direct `keygen`-backed CLI security (`CliPqxdhElfSecureWithKeygenAbstractAt`)
from `CliPqxdhElfCorrect elf` and `CliKeygenAbstractLinksAt`. -/
theorem cliElfSecureWithKeygenAbstractAt_of_cliLink (D_cli D_ki D_sess : ℕ)
    (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hElf : CliPqxdhElfCorrect elf)
    (hLinks : CliKeygenAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhElfSecureWithKeygenAbstractAt D_cli D_ki D_sess S ℓ elf := by
  obtain ⟨hValid, hDelta⟩ :=
    Computational.Proofs.Kyber1024Delta.HeadlineProof.kyber1024_kem_delta_correct_proof
  intro hSetup hKemColl ε hGap δ_spqr hSpqrKem qep hℓ b qStart qs hq32 w n T_A D_A hwWin hnMin hW
    hFitsD A hA hCoins hRAM
  have hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) := by
    change CryptoWellFormedPrimitivesδ
      (CryptoVerification.E2E.modelPrims
        (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    rw [realPEParamsWithKeygen_toUnreachedPrims_eq]
    exact Computational.Proofs.LibsignalCli.ConcreteX25519Prims.cryptoWellFormedPrimitivesδ_realUnreachedPrims
      _root_.CryptoGames.MLKEM.kyber1024KemKeyGen hValid hKemColl
  have hKemBin : KemDeltaCorrect
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) (ε + 1 / 2 ^ 112) := by
    change KemDeltaCorrect
      (CryptoVerification.E2E.modelPrims
        (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
      (ε + 1 / 2 ^ 112)
    rw [realPEParamsWithKeygen_toUnreachedPrims_eq]
    exact hDelta ε hGap
  exact cliAbstractKeygenConclusion_elf_of_cliLink D_cli D_ki D_sess S ℓ elf hElf hSetup hP
    (ε + 1 / 2 ^ 112) hKemBin δ_spqr hSpqrKem qep hℓ b qStart qs hq32 w n T_A D_A hwWin hnMin hW
    hFitsD A hA hCoins hRAM hLinks

/-- Default-budget (`2 ^ 29 / 2 ^ 31 / 2 ^ 33`) ELF-direct `keygen`-backed CLI security. -/
theorem cliElfSecureWithKeygenAbstract_of_cliLink (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hElf : CliPqxdhElfCorrect elf)
    (hLinks : CliKeygenAbstractLinks S ℓ) :
    CliPqxdhElfSecureWithKeygenAbstract S ℓ elf :=
  cliElfSecureWithKeygenAbstractAt_of_cliLink cliKeygenAdviceBudget
    cliKeygenKeyIndPrimAdviceBudget sessionAdviceBudget S ℓ elf hElf hLinks

/-- **L4-decoupled top-level binary security (`CliPqxdhBinarySecureWithKeygenAbstractAt`)**:
consumes `hL4 : CliPqxdhBinaryCorrect bytes` purely on the proof side and outputs the L4-free
headline proposition. -/
theorem cliPqxdhBinarySecureWithKeygenAbstractAt_of_cliLink (D_cli D_ki D_sess : ℕ)
    {bytes : List (BitVec 8)} (hL4 : CliPqxdhBinaryCorrect bytes)
    (hLinks : ∀ (S : Setup) (ℓ : ℕ), CliKeygenAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhBinarySecureWithKeygenAbstractAt D_cli D_ki D_sess bytes := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  exact ⟨elf, hParse, fun S ℓ =>
    cliElfSecureWithKeygenAbstractAt_of_cliLink D_cli D_ki D_sess S ℓ elf hElf (hLinks S ℓ)⟩

/-- **L4-decoupled top-level binary security at default budgets `(2 ^ 29, 2 ^ 31, 2 ^ 33)`**
(`0`-sorry wrapper over `cliPqxdhBinarySecureWithKeygenAbstractAt_of_cliLink`). -/
theorem cliPqxdhBinarySecureWithKeygenAbstract_of_cliLink {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hLinks : ∀ (S : Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CliPqxdhBinarySecureWithKeygenAbstract bytes :=
  cliPqxdhBinarySecureWithKeygenAbstractAt_of_cliLink cliKeygenAdviceBudget
    cliKeygenKeyIndPrimAdviceBudget sessionAdviceBudget hL4 hLinks

end Computational.Proofs.LibsignalCli.Keygen.AbstractBridgeKeygen
