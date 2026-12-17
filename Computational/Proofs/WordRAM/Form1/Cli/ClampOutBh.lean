/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.Cli.Link -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.HeadlinePqCliClosed
import Computational.Proofs.LibsignalCli.MainHaltedAdapterBound
import Computational.Proofs.LibsignalCli.MainHaltedCompBound
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.PatchRun
import Computational.Proofs.LibsignalCli.Oom.Transfer
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256

/-!
# Generalized Raw Clause-1 ELF Bridge for CLI (`ClampOutBh`, SC6)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KemDeltaCorrect KeyInd1KeyRealAdvantage
  KeyIndAdversary QueryBounded QueryBudget Setup pqxdhKeyIndImpl1KeyReal)
open _root_.SignalPqxdh.Security (kemDecapsFailureTerm kemDecapsFailureTermActive)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.LibsignalSpqrV1 (spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (CliReachesSampleNttStuck CliRun
  CliSpecPqxdh CliSpecPqxdhOrExcusedAbort cliRun realPEParams)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliHonestSendCoins CliKemFailProb CliPqxdhAdvantage CliPqxdhExcusedAbort L_bh PEParams
  UnreachedPqxdhPrimitives bhE2EExpWithKi cliGameAdversaryReassoc cliPqAdapterBoundActiveProp_holds
  configRefuseEarlyBobCorr keyIndReductionBudget modelPrims paramsIdsWithSpqr sessionSchemeFixedSpk
  stageOneAsProbComp withExcusedAbortTerm)
open CryptoVerification.E2E.RAM (BhG)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.MainHaltedAdapterBound (cliHaltedAdapterCoupling_tblAtomic)
open Computational.Proofs.LibsignalCli.MainHaltedCompBound (haltedCompositionRedsBound_redsHalted)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhE2EExpWithKiSessionTracked
  gameRSessionTracked)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
  (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open Computational.Proofs.LibsignalCli.Oom.PatchRun (cliSpecPq_patchRun patchRun patchRun_eq_of_not)
open Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound (TargetHonestSendCoins
  boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta)
open Computational.Proofs.LibsignalCli.Oom.Transfer (cliPqAdvantage_le_add_badProb
  cliPqAdvantage_le_add_kemFail_and_badProb)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Form1.Cli.Link (cliDslBA cliDslRe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (gameRSessionTracked_kemFailCoreTracker_eq)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)

local notation "TrackExp" S:max X:max qep:max B:max =>
  bhE2EExpWithKiSessionTracked
    (kemFailCoreTracker (_root_.CryptoGames.LibsignalSession.Crypto.F (PEParams.C realPEParams))
      (CryptoVerification.E2E.PqxdhPrims.K (PEParams.Q realPEParams)))
    true S (modelPrims X realPEParams)
    (pqxdhKeyIndImpl1KeyReal S (modelPrims X realPEParams))
    (PEParams.C realPEParams)
    (CryptoVerification.E2E.PqxdhPrims.K (PEParams.Q realPEParams))
    qep x25519DecT x25519EncT B

local notation "PrefGame" ℓ:max qep:max o:max adv:max =>
  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
    (_root_.CryptoGames.LibsignalSession.Crypto.F (PEParams.C realPEParams))
    (CryptoVerification.E2E.PqxdhPrims.K (PEParams.Q realPEParams))
    (sessionSchemeFixedSpk
      (paramsIdsWithSpqr (PEParams.C realPEParams)
        (spqrV1SessionUniformCoins
          (_root_.CryptoGames.LibsignalSession.Crypto.F (PEParams.C realPEParams))
          (CryptoVerification.E2E.PqxdhPrims.K (PEParams.Q realPEParams)))
        (Prod.fst (Prod.fst o)) (Prod.fst (Prod.snd (Prod.fst o))))
      ℓ (Prod.snd (Prod.snd (Prod.fst o))))
    3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) adv

private theorem cliComp_tel_halted (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs) :
    let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
    let Re := cliDslRe S ℓ X qep b qStart qs
    let advK_B : KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    QueryBounded advK_B (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip : Bool,
          CryptoGames.SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
      𝒟[TrackExp S X qep B_A].boolBias ≤
        2 * KeyInd1KeyRealAdvantage S (modelPrims X realPEParams) advK_B +
          ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
            𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
              fun o => PrefGame ℓ qep o ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias := by
  intro qTot Re advK_B
  obtain ⟨_, hComp⟩ := haltedCompositionRedsBound_redsHalted (Pt := X25519Pt) S ℓ
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := realPEParams.Q.K) rfl
  obtain ⟨hQ_ki, hQ_sm, hTel⟩ := hComp X realPEParams hK_tot hP x25519Dh x25519EncPt x25519EncT
    x25519DecT qep hℓ x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT
    x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc b qStart qs B_A hB_qb
  refine ⟨hQ_ki, hQ_sm, hTel.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ =>
    iSup_mono fun flip => ?_))⟩
  simp only [gameRSessionTracked_kemFailCoreTracker_eq]; exact le_rfl

/-- Pointwise non-`KemFailBad` CLI-to-halted-model experiment coupling predicate on `B_A`. -/
@[expose] def CliHaltedPointwiseCoupled (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (qep : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop :=
  let P := modelPrims X realPEParams
  ∀ (run₀ : CliRun), CliSpecPqxdh run₀ X realPEParams →
    ∀ (δ_kem : ℝ≥0∞), KemDeltaCorrect P δ_kem →
      ∃ δ_extra : ℝ≥0∞,
        2 * δ_extra ≤ kemDecapsFailureTerm S δ_kem ∧
        ∀ v : Bool,
          Pr{let z ← CryptoVerification.E2E.cliPqxdhExpFlagged S run₀ X realPEParams ℓ qep
              x25519DecT x25519EncT A}[
            z.1 = v ∧
              ¬ (realPEParams.Q.K.KemFailBad
                  (z.2.filterMap CryptoVerification.E2E.cliCoinsTape?) = true)] ≤
              𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
                true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K qep
                x25519DecT x25519EncT B_A] {v} + δ_extra

theorem cliHaltedPointwiseCoupled_cliDslBA (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliHaltedPointwiseCoupled S ℓ X qep A (cliDslBA S ℓ A) := fun run₀ hCli₀ δ_kem hKemBin =>
  (cliHaltedAdapterCoupling_tblAtomic (Pt := X25519Pt) S ℓ).2.2 run₀ X realPEParams hCli₀
    (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := realPEParams.Q.K) rfl)
    hP δ_kem hKemBin x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ x25519Dh_commutes
    x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero
    aes256Dec_aes256Enc b qStart qs hq32 A hA

theorem cliHaltedPointwiseCoupled_of_expEq (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hExpEq : TrackExp S X qep B_A = TrackExp S X qep (cliDslBA S ℓ A)) :
    CliHaltedPointwiseCoupled S ℓ X qep A B_A := by
  intro run₀ hCli₀ δ_kem hKemBin
  obtain ⟨δ_extra, hδ_le, hPtwise⟩ :=
    cliHaltedPointwiseCoupled_cliDslBA S ℓ X hP qep hℓ b qStart qs hq32 A hA run₀ hCli₀ δ_kem hKemBin
  exact ⟨δ_extra, hδ_le, fun v => by rw [hExpEq]; exact hPtwise v⟩

/-- Generalized raw tracker-halted ELF Clause-1 bound for any coupled `B_A`. -/
theorem cliDslRawClause1_elf_of_coupled (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hCoupled : CliHaltedPointwiseCoupled S ℓ X qep A B_A) :
    let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
    let Re := cliDslRe S ℓ X qep b qStart qs
    let advK_B : KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    QueryBounded advK_B (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip : Bool,
          CryptoGames.SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * KeyInd1KeyRealAdvantage S (modelPrims X realPEParams) advK_B +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
                fun o => PrefGame ℓ qep o ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
            kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A) := by
  intro qTot Re advK_B
  let run := cliRun elf; let Wp : PEParams := realPEParams
  let exc := CliReachesSampleNttStuck elf; let run₀ := patchRun exc run X Wp
  obtain ⟨δ_extra, hδ_le, hPtwiseB⟩ := hCoupled run₀ (cliSpecPq_patchRun hSpec) δ_kem hKemBin
  obtain ⟨hQ_ki, hQ_sm, hTel⟩ := cliComp_tel_halted S ℓ X hP qep hℓ b qStart qs B_A hB_qb
  refine ⟨hQ_ki, hQ_sm, ?_⟩
  have hTrans := cliPqAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run₀) X Wp ℓ qep
    x25519DecT x25519EncT A _ δ_extra (bad := CliPqxdhExcusedAbort exc run Wp)
    (fun i hi => (patchRun_eq_of_not (run := run) (X := X) hi).symm) hPtwiseB
  exact hTrans.trans (add_le_add (add_le_add (add_le_add hTel hδ_le) le_rfl) le_rfl)

theorem cliDslRawClause1_elf_of_BA (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512)) (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) (hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hExpEq : TrackExp S X qep B_A = TrackExp S X qep (cliDslBA S ℓ A)) :
    let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
    let Re := cliDslRe S ℓ X qep b qStart qs
    let advK_B : KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    QueryBounded advK_B (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip : Bool,
          CryptoGames.SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * KeyInd1KeyRealAdvantage S (modelPrims X realPEParams) advK_B +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
                fun o => PrefGame ℓ qep o ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
            kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A) :=
  cliDslRawClause1_elf_of_coupled S ℓ elf X hSpec hP δ_kem hKemBin qep hℓ b qStart qs A B_A
    hB_qb (cliHaltedPointwiseCoupled_of_expEq S ℓ X hP qep hℓ b qStart qs hq32 A hA B_A hExpEq)

/-- Alignment predicate on `B_A` for the honest-send-coins CLI bridge. -/
@[expose] def CliHonestModelAligned (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (qep : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop :=
  let P := modelPrims X realPEParams
  (CliHonestSendCoins A → TargetHonestSendCoins B_A) ∧
    bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
        x25519DecT x25519EncT B_A =
      bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
        x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc A) ())

theorem cliDslRawClause1_elf_honestCoins_of_aligned (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (δ_spqr : ℝ≥0∞) (hSpqrKem : realPEParams.Q.K.CorrectWith δ_spqr)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512)) (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hCoins : CliHonestSendCoins A) (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hAligned : CliHonestModelAligned S ℓ X qep A B_A) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let Re := cliDslRe S ℓ X qep b qStart qs
    let advK_B : KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    QueryBounded advK_B (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip : Bool,
          CryptoGames.SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * KeyInd1KeyRealAdvantage S (modelPrims X realPEParams) advK_B +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
                fun o => PrefGame ℓ qep o ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
            2 * kemDecapsFailureTermActive S b.q_on δ_kem +
            2 * (qDR : ℝ≥0∞) * δ_spqr) := by
  intro qDR qTot Re advK_B
  let run := cliRun elf; let Wp : PEParams := realPEParams; let P := modelPrims X Wp
  let exc := CliReachesSampleNttStuck elf; let run₀ := patchRun exc run X Wp
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := Wp.Q.K) rfl
  have hInjEncT : Function.Injective x25519EncT := fun x y hxy =>
    Option.some.inj ((x25519DecT_x25519EncT x).symm.trans (hxy ▸ x25519DecT_x25519EncT y))
  obtain ⟨hQ_ki, hQ_sm, hTel'⟩ := cliComp_tel_halted S ℓ X hP qep hℓ b qStart qs B_A hB_qb
  refine ⟨hQ_ki, hQ_sm, ?_⟩
  have hTrans := cliPqAdvantage_le_add_badProb S (run := run) (run₀ := run₀) X Wp ℓ qep
    x25519DecT x25519EncT A (bad := CliPqxdhExcusedAbort exc run Wp)
    (fun i hi => (patchRun_eq_of_not (run := run) (X := X) hi).symm)
  have hAdap := cliPqAdapterBoundActiveProp_holds (Pt := X25519Pt) S ℓ run₀ X Wp
    (cliSpecPq_patchRun hSpec) hK_tot hP δ_kem hKemBin x25519Dh x25519EncPt x25519EncT x25519DecT
    qep hℓ x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT hInjEncT
    x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc b qStart qs hq32 A hA
  change CliPqxdhAdvantage S run₀ X Wp ℓ qep x25519DecT x25519EncT A ≤
      𝒟[bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) Wp.C Wp.Q.K ℓ qep
          x25519DecT x25519EncT
          ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A) ())].boolBias +
        2 * kemDecapsFailureTermActive S b.q_on δ_kem at hAdap
  rw [← hAligned.2] at hAdap
  have hSpqr := boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta true S P
    (pqxdhKeyIndImpl1KeyReal S P) Wp.C Wp.Q.K hK_tot.1 hSpqrKem qep x25519DecT x25519EncT
    B_A hB_qb.2.2.2.2.2.2.2.1 (hAligned.1 hCoins)
  rw [← mul_assoc] at hSpqr
  refine hTrans.trans (add_le_add ?_ le_rfl)
  exact hAdap.trans ((add_le_add hSpqr le_rfl).trans
    ((add_le_add (add_le_add hTel' le_rfl) le_rfl).trans (le_of_eq (add_right_comm _ _ _))))

end Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh
