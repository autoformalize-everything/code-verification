/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LibsignalCli.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Cli.Assembly -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainOfLemmas -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.AtomicLift -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.MainHaltedGame
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.PatchRun
import Computational.Proofs.LibsignalCli.Oom.Transfer
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256

/-!
# DSL link for the word-RAM CLI conclusion (SC6)
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace Computational.Proofs.WordRAM.Form1.Cli.Link

open Arm64.Process (ElfImage)
open MainSecurity (RAMWordWindow)
open MainSecurity.RAMBound (AllGameQueriesFit ramWireMax)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta)
open _root_.SignalPqxdh (KeyIndAdversary QueryBudget Setup SetupFits32)
open CryptoVerification.LibsignalCli (CliPqxdhBinaryCorrectAndSecureAnyKemRAM)
open CryptoVerification.SignalSession (realPEParams CliReachesSampleNttStuck cliRun CliPqxdhBinaryCorrect)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  cliGameAdversaryReassoc stageOneAsProbComp UnreachedPqxdhPrimitives PEParams CliPqxdhExcusedAbort
  modelPrims bhPrefixFullBoundMixV1With realUnreachedPrims v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (BhG CliRAMReds CliRAMRedsOK CliRAMWidthOK cliWireMin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.AtomicLift (cliToModelAdapterProgTblAtomic)
open Computational.Proofs.WordRAM.Form1.Cli.Assembly (cliAdvK cliPrefixTerm cliStage1 cliStage2
  KeyIndRAMBody cliRAMConclusion_of_link)
open Computational.Proofs.LibsignalCli.MainHaltedGame (cliHaltedBoundAt_concrete)
open Computational.Proofs.LibsignalCli.Oom.PatchRun (cliSpecPq_patchRun patchRun patchRun_eq_of_not)
open Computational.Proofs.LibsignalCli.Oom.Transfer (cliPqAdvantage_le_add_kemFail_and_badProb)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519Dh_commutes
  x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero
  x25519Dh_kerUniform x25519Dh_base_fiber_prob_le)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
  (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)

@[expose] noncomputable def cliDslBA (S : Setup) (ℓ : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) : OracleComp (unifSpec + BhG S ℓ) Bool :=
  (cliToModelAdapterProgTblAtomic (S := S) (ℓ := ℓ) x25519DecT x25519EncT).eval
    (fun _ => cliGameAdversaryReassoc A) ()

@[expose] noncomputable def cliDslRe (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :=
  redsHalted (Pt := X25519Pt) S ℓ (modelPrims X realPEParams) realPEParams.C realPEParams.Q.K qep
    x25519DecT x25519EncT b qStart (∑ k ∈ Finset.range qStart, qs k)
    (Finset.sup (Finset.range qStart) qs)

@[expose] noncomputable def cliDslAdvK (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) : KeyIndAdversary S :=
  ⟨(cliDslRe S ℓ X qep b qStart qs).kindRed.eval (fun _ => cliDslBA S ℓ A) ()⟩

private noncomputable def cliDslPrefixTerm (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) (k : ℕ) (flip : Bool) : ℝ≥0∞ :=
  bhPrefixFullBoundMixV1With S (modelPrims X realPEParams) ℓ (v1SessionRedsHaltedClamped ℓ)
    realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
    (b.q_total + qStart + ∑ j ∈ Finset.range qStart, qs j) (qs k) x25519Delta k flip
    (cliDslRe S ℓ X qep b qStart qs) (cliDslBA S ℓ A)

def CliRAMLink (S : Setup) (ℓ w n : ℕ) (R : CliRAMReds) : Prop :=
  (∀ (kemKeyGen : List UInt8 → List UInt8 × List UInt8) (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
      (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
      (_hW : CliRAMWidthOK S ℓ qep w n b qStart qs) (A : CliGameAdversary S ℓ (BitVec 512))
      (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
      (_hfit : AllGameQueriesFit n (cliGameAdversaryReassoc A)),
      let X := realUnreachedPrims kemKeyGen; let P := modelPrims X realPEParams
      (cliAdvK S ℓ w n R P qep b qStart qs A).run = (cliDslAdvK S ℓ X qep b qStart qs A).run ∧
      (∀ k < qStart, ∀ flip : Bool,
        cliDslPrefixTerm S ℓ X qep b qStart qs A k flip ≤ cliPrefixTerm S ℓ w R P qep b qStart qs A k flip) ∧
      ∀ k < qStart, ∀ o ∈ support (stageOneAsProbComp (cliStage1 S ℓ w R P qep b qStart qs A k)),
        ∀ flip, CryptoGames.SM.MakesAtMostQueries (cliStage2 S ℓ w R P qep b qStart qs k o.2 flip) (qs k)) ∧
  ∀ b : QueryBudget, KeyIndRAMBody S b w n (R.keyInd b)

theorem cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_link {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hR : ∀ (S : Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SetupFits32 S → ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLink S ℓ w n R) :
    CliPqxdhBinaryCorrectAndSecureAnyKemRAM bytes := by
  rcases hL4 with ⟨elf, hParse, hElfBin⟩
  refine ⟨elf, hParse, hElfBin, fun S ℓ w n hw hn₁ hn₂ hfits => ?_⟩
  obtain ⟨R, hOK, hLink, hKI⟩ := hR S ℓ w n hw hn₁ hn₂ hfits
  refine ⟨R, hOK, ?_⟩
  intro kemKeyGen X _ hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs hq32 hW A hA hfit
  have hP := cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl
  obtain ⟨hRun, hPref, hQs⟩ := hLink kemKeyGen qep hℓ b qStart qs hq32 hW A hA hfit
  let run := cliRun elf; let Wp : PEParams := realPEParams
  let exc := CliReachesSampleNttStuck elf; let run₀ := patchRun exc run X Wp
  have hK_tot := encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := Wp.Q.K) rfl
  obtain ⟨hK, _, ⟨exp_H, δ_extra, hPtwise, hBiasH⟩⟩ :=
    (cliHaltedBoundAt_concrete (Pt := X25519Pt) S ℓ).2 run₀ X Wp (cliSpecPq_patchRun (hElfBin X).1) hK_tot
      hP δ_kem hKemBin x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ x25519Dh_commutes
      x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero
      aes256Dec_aes256Enc x25519Dh_kerUniform b qStart qs hq32 x25519Delta x25519Dh_base_fiber_prob_le A hA
  have hC1 := (cliPqAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run₀) X Wp ℓ qep
    x25519DecT x25519EncT A exp_H δ_extra (bad := CliPqxdhExcusedAbort exc run Wp)
    (fun i hi => (patchRun_eq_of_not (run := run) (X := X) hi).symm) hPtwise).trans
    (add_le_add (add_le_add hBiasH le_rfl) le_rfl)
  exact cliRAMConclusion_of_link S ℓ w n R (cliRun elf) X (modelPrims X realPEParams)
    (some exc) δ_kem qep b qStart qs A
    (cliDslAdvK S ℓ X qep b qStart qs A) (cliDslPrefixTerm S ℓ X qep b qStart qs A)
    hRun hK hC1 hPref hQs (hKI _) hP hKemBin

end Computational.Proofs.WordRAM.Form1.Cli.Link
