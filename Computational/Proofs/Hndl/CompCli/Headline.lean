/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.Hndl.CompCli.AdapterRefinement
import Computational.Proofs.Hndl.CompCli.Composition
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256

/-!
# Post-Quantum HNDL ELF-Direct CLI Security Headlines (`Headline`)

Assembles the end-to-end Tier-1 Harvest-Now-Decrypt-Later (HNDL) security theorems for any
`libsignal-cli` AArch64 ELF binary satisfying the **unmodified** whole-process functional
correctness theorem `CliPqxdhBinaryCorrect bytes` (instantiated at `cliElfBytes` by
`libsignal_cli_pq_binary_correct_proof` with zero edits to `LibsignalBinary/` or Lemma 4):

1. **`cliRun_hndl_refines_model_of_binaryCorrect`:** Direct Lemma-4 reuse at `realPEParams` and
   `X25519Pt`, showing that any binary meeting `CliPqxdhBinaryCorrect bytes` refines the
   session-tracked HNDL model experiment `bhE2EHndlExpWithKiSessionTracked` (with `.revealDhSecrets`
   enabled on the handshake phase and pre-compromise session confidentiality) up to
   `kemDecapsFailureTerm`, `2 * CliKemFailProbHndl`, and `2 * CliPqxdhHndlFlagProb` on
   `SampleNTT` excused aborts.
2. **`cliPqxdhHndlSecureAnyKem_of_binaryCorrect` &
   `cliPqxdhHndlSecureAnyKem_scalar_of_elfCorrect`:** KEM-generic multi-session HNDL security
   at concrete `realPEParams` and `X25519Pt`, bounding `CliPqxdhHndlAdvantage` by
   `2 * KeyInd1KeyHndlAdvantage` (or `2 * ε_hndl advK` under any `KeyInd1KeyHndlBoundAt` hypothesis
   from `HNDL-PROOF-PQXDH`) plus the `qStart`-session **zero-DDH** symmetric-ratchet bound
   (`sessionHndlAdvantageBound` / `sessionHndlScalarBound` over explicit adversary classes
   `SessHndlAdvClasses`), Kyber/ML-KEM decapsulation-failure terms, and excused-abort probability.
3. **`cliPqxdhHndlSecure_of_binaryCorrect` & `cliPqxdhHndlSecure_scalar_of_binaryCorrect`:**
   Concrete Round-3 CRYSTALS-Kyber-1024 instantiation (`kyber1024KemKeyGen`,
   `δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε`) discharging Kyber-1024 key-length validity
   and `KemDeltaCorrect` via `kyber1024_kem_delta_correct_proof`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliPqxdhExcusedAbort L_bh cliGameAdversaryReassoc keyIndReductionBudget modelPrims
  realUnreachedPrims sessionAdvantageBound stageOneAsProbComp v1SessionRedsHaltedClamped
  v1SessionRedsHaltedRaw)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuck cliRun realPEParams)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.Hndl.CompCli.Defs (CliKemFailProbHndl CliKemFailProbHndlFullPcs
  CliPqxdhHndlAdvantage CliPqxdhHndlFlagProb CliPqxdhHndlFullPcsAdvantage
  CliPqxdhHndlFullPcsFlagProb KeyInd1KeyHndlAdvantage KeyInd1KeyHndlBoundAt
  MultiSessHndlRedsInClasses SessHndlAdvClasses SessHndlInSecValues SessHndlPrimitiveBounds
  bhE2EHndlExpWithKiSessionTracked bhHndlKindRedWithSessionTracked
  bhHndlPrefixRedWithSessionTracked guardPostCorrCli pqxdhKeyIndImpl1KeyHndl
  sessionHndlAdvantageBound sessionHndlScalarBound)
open Computational.Proofs.Hndl.CompCli.AdapterRefinement (cliRun_hndlFullPcs_refines_model_excused
  cliRun_hndl_refines_model_excused)
open Computational.Proofs.Hndl.CompCli.Composition (bhE2EHndlExp_boolBias_le
  bhE2EHndlExp_boolBias_le_scalar bhE2EHndlFullPcsExp_boolBias_le)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (cliGameAdversaryPerInstanceBounded_guardPostCorrCli
  targetAdvPerInstanceBounded_L_bh targetFsGuarded_L_bh_guardPostCorrCli)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_base_fiber_prob_le x25519Dh_commutes x25519Dh_kerUniform x25519Dh_zero
  x25519EncT_ne_dummyKey x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses (
  encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)

namespace Computational.Proofs.Hndl.CompCli.Headline

/-! ## 1. Direct Lemma-4 Reuse at Concrete `realPEParams` & `X25519Pt` -/

/-- **Exact Lemma-4 reuse theorem on parsed ELF binaries (`CliPqxdhBinaryCorrect`):**
Any ELF binary `bytes` satisfying the *existing unmodified* `CliPqxdhBinaryCorrect bytes`
(such as `cliElfBytes` via `libsignal_cli_pq_binary_correct_proof`) immediately satisfies the
HNDL binary-to-model refinement with **zero changes to `LibsignalBinary/` or Lemma 4**, because
`.revealDhSecrets` reads only game-level handshake state. -/
theorem cliRun_hndl_refines_model_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
        (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
          (kemKeyGen seed).2.length = 3168)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (δ_kem : ℝ≥0∞)
        (_hKemBin : SignalPqxdh.KemDeltaCorrect
          (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kemKeyGen
        let P := modelPrims X realPEParams
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          𝒟[bhE2EHndlExpWithKiSessionTracked
              (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K) true S P
              (pqxdhKeyIndImpl1KeyHndl S P) realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT B_A].boolBias +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElfBin⟩
  refine ⟨elf, hParse, hElfBin, ?_⟩
  intro S ℓ kemKeyGen hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs A hA
  exact cliRun_hndl_refines_model_excused S ℓ
    (CliReachesSampleNttStuck elf) (cliRun elf) (realUnreachedPrims kemKeyGen) realPEParams
    (hElfBin (realUnreachedPrims kemKeyGen)).1
    (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental rfl)
    (cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl)
    δ_kem hKemBin
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc
    b qStart qs A hA

/-! ## 2. KEM-Generic Multi-Session HNDL Security on Any `CliPqxdhElfCorrect` ELF -/

/-- **KEM-generic multi-session HNDL security (adversary-explicit zero-DDH session bound):**
For any parsed ELF satisfying `CliPqxdhElfCorrect elf`, bounds `CliPqxdhHndlAdvantage` by
`2 * KeyInd1KeyHndlAdvantage` (at an explicit `QueryBounded` adversary `advK`) plus the
`qStart`-session zero-DDH symmetric-ratchet bound `sessionHndlAdvantageBound`,
`kemDecapsFailureTerm`, `2 * CliKemFailProbHndl`, and `2 * CliPqxdhHndlFlagProb`. -/
theorem cliPqxdhHndlSecureAnyKem_of_elfCorrect
    (elf : ElfImage) (hElf : CliPqxdhElfCorrect elf)
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
    (hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
      (kemKeyGen seed).2.length = 3168)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
             (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
           pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (δ_kem : ℝ≥0∞)
    (hKemBin : SignalPqxdh.KemDeltaCorrect
      (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let X := realUnreachedPrims kemKeyGen
    let P := modelPrims X realPEParams
    let T := kemFailCoreTracker (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
      (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
      realPEParams.C.F realPEParams.Q.K
    let ki := pqxdhKeyIndImpl1KeyHndl S P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
    let advK : SignalPqxdh.KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
    SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
    CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      2 * KeyInd1KeyHndlAdvantage S P advK +
        (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
            realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
            (min qep (qs k + 4)) (qs k) x25519Delta
            (stageOneAsProbComp
              ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
            (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
            (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
        2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  intro X P T ki qDR qTot B_A advK
  have hK_tot := encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
    (K := realPEParams.Q.K) rfl
  have hP := cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl
  have hRef := cliRun_hndl_refines_model_excused S ℓ
    (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams
    (hElf X).1 hK_tot hP δ_kem hKemBin
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc
    b qStart qs A hA
  have hB : Computational.Proofs.LibsignalCli.MainHaltedDefs.TargetAdvPerInstanceBounded B_A b
      qStart qs :=
    targetAdvPerInstanceBounded_L_bh x25519DecT x25519EncT
      (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA)
  have hFs := targetFsGuarded_L_bh_guardPostCorrCli (S := S) (ℓ := ℓ) (PQC := BitVec 512)
    x25519DecT x25519EncT A
  obtain ⟨hQ, hComp⟩ := bhE2EHndlExp_boolBias_le S ℓ P realPEParams.C realPEParams.Q.K hK_tot
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc
    x25519Dh_kerUniform b qStart qs hq32 x25519Delta x25519Dh_base_fiber_prob_le
    B_A hB hFs
  refine ⟨hQ, hRef.trans ?_⟩
  gcongr

/-- **KEM-generic multi-session HNDL security (7-primitive zero-DDH scalar bound, parametric in
`KeyInd1KeyHndlBoundAt` and adversary classes `cls`):**
Takes any HNDL handshake bound `hHndlKi : KeyInd1KeyHndlBoundAt S P (keyIndReductionBudget S qStart b) ε_hndl`
(such as the PQ-only handshake bound proved by `HNDL-PROOF-PQXDH`), symmetric/KDF primitive
bounds `SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ cls E` restricted to adversary
classes `cls : SessHndlAdvClasses X25519Pt ℓ` (avoiding unbounded `∀ B` brute-force vacuity on
concrete `realPEParams.C`), and membership of the explicitly constructed reductions in `cls`
(`MultiSessHndlRedsInClasses`), yielding a closed-form zero-DDH advantage bound on `cliRun elf`. -/
theorem cliPqxdhHndlSecureAnyKem_scalar_of_elfCorrect
    (elf : ElfImage) (hElf : CliPqxdhElfCorrect elf)
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
    (hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
      (kemKeyGen seed).2.length = 3168)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
             (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
           pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (δ_kem : ℝ≥0∞)
    (hKemBin : SignalPqxdh.KemDeltaCorrect
      (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (ε_hndl : SignalPqxdh.KeyIndAdversary S → ℝ≥0∞)
    (hHndlKi : KeyInd1KeyHndlBoundAt S (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
      (keyIndReductionBudget S qStart b) ε_hndl)
    (cls : SessHndlAdvClasses X25519Pt ℓ)
    (E : SessHndlInSecValues)
    (hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ cls E)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hCls : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
      S (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
      realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
      b qStart qs
      ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
        (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
      cls) :
    let X := realUnreachedPrims kemKeyGen
    let P := modelPrims X realPEParams
    let T := kemFailCoreTracker (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
      (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
      realPEParams.C.F realPEParams.Q.K
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
    let advK : SignalPqxdh.KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
    CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      2 * ε_hndl advK +
        (∑ k ∈ Finset.range qStart,
          sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
            (min qep (qs k + 4)) (qs k) x25519Delta E) +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
        2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  intro X P T B_A advK
  have hK_tot := encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
    (K := realPEParams.Q.K) rfl
  have hP := cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl
  have hRef := cliRun_hndl_refines_model_excused S ℓ
    (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams
    (hElf X).1 hK_tot hP δ_kem hKemBin
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc
    b qStart qs A hA
  have hB : Computational.Proofs.LibsignalCli.MainHaltedDefs.TargetAdvPerInstanceBounded B_A b
      qStart qs :=
    targetAdvPerInstanceBounded_L_bh x25519DecT x25519EncT
      (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA)
  have hFs := targetFsGuarded_L_bh_guardPostCorrCli (S := S) (ℓ := ℓ) (PQC := BitVec 512)
    x25519DecT x25519EncT A
  have hComp := bhE2EHndlExp_boolBias_le_scalar S ℓ P realPEParams.C realPEParams.Q.K hK_tot
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc
    x25519Dh_kerUniform b qStart qs hq32 x25519Delta x25519Dh_base_fiber_prob_le
    ε_hndl hHndlKi cls E hE B_A hB hFs hCls
  refine hRef.trans ?_
  gcongr

/-! ## 3. Concrete `CliPqxdhBinaryCorrect` Headlines (KEM-Generic & Round-3 Kyber-1024) -/

/-- **KEM-generic binary HNDL headline from unmodified `CliPqxdhBinaryCorrect bytes`:**
Directly instantiable at `cliElfBytes` via `libsignal_cli_pq_binary_correct_proof`. -/
theorem cliPqxdhHndlSecureAnyKem_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
        (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
          (kemKeyGen seed).2.length = 3168)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (δ_kem : ℝ≥0∞)
        (_hKemBin : SignalPqxdh.KemDeltaCorrect
          (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let ki := pqxdhKeyIndImpl1KeyHndl S P
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qTot := b.q_total + qStart + qDR
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * KeyInd1KeyHndlAdvantage S P advK +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
                realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
                (min qep (qs k + 4)) (qs k) x25519Delta
                (stageOneAsProbComp
                  ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                    x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
                (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
                (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K
                  qep x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  exact ⟨elf, hParse, hElf, fun S ℓ kemKeyGen hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs
    hq32 A hA =>
    cliPqxdhHndlSecureAnyKem_of_elfCorrect elf hElf S ℓ kemKeyGen hKemValid hKemColl δ_kem hKemBin
      qep hℓ b qStart qs hq32 A hA⟩

/-- **Concrete Round-3 CRYSTALS-Kyber-1024 binary HNDL headline (adversary-explicit zero-DDH
session bound):**
Instantiates `cliPqxdhHndlSecureAnyKem_of_binaryCorrect` at `kyber1024KemKeyGen` with
`δ_kem = ε + 1 / 2 ^ 112` under `SignalPqxdh.KyberNoiseGap ε` using
`kyber1024_kem_delta_correct_proof`. Directly instantiable at `cliElfBytes` via
`libsignal_cli_pq_binary_correct_proof`. -/
theorem cliPqxdhHndlSecure_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let ki := pqxdhKeyIndImpl1KeyHndl S P
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qTot := b.q_total + qStart + qDR
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * KeyInd1KeyHndlAdvantage S P advK +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
                realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
                (min qep (qs k + 4)) (qs k) x25519Delta
                (stageOneAsProbComp
                  ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                    x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
                (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
                (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K
                  qep x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  exact ⟨elf, hParse, hElf, fun S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 A hA =>
    cliPqxdhHndlSecureAnyKem_of_elfCorrect elf hElf S ℓ kyber1024KemKeyGen hKemValid hKemColl
      (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) qep hℓ b qStart qs hq32 A hA⟩

/-- **Concrete Round-3 CRYSTALS-Kyber-1024 binary HNDL headline (7-primitive zero-DDH scalar
bound, parametric in `KeyInd1KeyHndlBoundAt` and adversary classes `cls`):**
Composes seamlessly in one step with `HNDL-PROOF-PQXDH` and `libsignal_cli_pq_binary_correct_proof`
at `cliElfBytes`, using zero DDH assumptions on either the handshake or pre-compromise sessions and
zero unbounded `∀ B` primitive quantifiers on concrete `realPEParams.C`. -/
theorem cliPqxdhHndlSecure_scalar_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (ε_hndl : SignalPqxdh.KeyIndAdversary S → ℝ≥0∞)
        (_hHndlKi : KeyInd1KeyHndlBoundAt S
          (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          (keyIndReductionBudget S qStart b) ε_hndl)
        (cls : SessHndlAdvClasses X25519Pt ℓ)
        (E : SessHndlInSecValues)
        (_hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ cls E)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hCls : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
          S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
          b qStart qs
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
          cls),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * ε_hndl advK +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta E) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  exact ⟨elf, hParse, hElf, fun S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 ε_hndl hHndlKi cls E hE
    A hA hCls =>
    cliPqxdhHndlSecureAnyKem_scalar_of_elfCorrect elf hElf S ℓ kyber1024KemKeyGen hKemValid hKemColl
      (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) qep hℓ b qStart qs hq32 ε_hndl hHndlKi cls E hE A hA hCls⟩

/-! ## 4. Full-PCS HNDL-Handshake Headlines (Unrestricted `corr-P` + `.revealDhSecrets`) -/

/-- **Full-PCS HNDL-handshake binary-to-model refinement on unmodified `CliPqxdhBinaryCorrect`:**
Allows unrestricted Double Ratchet `corr-P` corruptions (`cliDrvSMM`, full FS + `Δ = 3` PCS) AND
`.revealDhSecrets` on the handshake phase, directly on raw `A` (no `guardPostCorrCli` wrapper). -/
theorem cliRun_hndlFullPcs_refines_model_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
        (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
          (kemKeyGen seed).2.length = 3168)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (δ_kem : ℝ≥0∞)
        (_hKemBin : SignalPqxdh.KemDeltaCorrect
          (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kemKeyGen
        let P := modelPrims X realPEParams
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc A) ()
        CliPqxdhHndlFullPcsAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          𝒟[bhE2EHndlExpWithKiSessionTracked
              (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K) true S P
              (pqxdhKeyIndImpl1KeyHndl S P) realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT B_A].boolBias +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProbHndlFullPcs S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFullPcsFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElfBin⟩
  refine ⟨elf, hParse, hElfBin, ?_⟩
  intro S ℓ kemKeyGen hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs A hA
  exact cliRun_hndlFullPcs_refines_model_excused S ℓ
    (CliReachesSampleNttStuck elf) (cliRun elf) (realUnreachedPrims kemKeyGen) realPEParams
    (hElfBin (realUnreachedPrims kemKeyGen)).1
    (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental rfl)
    (cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl)
    δ_kem hKemBin
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc
    b qStart qs A hA

/-- **KEM-generic Full-PCS HNDL-handshake security on any `CliPqxdhElfCorrect` ELF:**
Combines `.revealDhSecrets` on the PQXDH handshake with unrestricted Double Ratchet `corr-P`
(full FS + `Δ = 3` PCS) on every promoted session. -/
theorem cliPqxdhHndlFullPcsSecureAnyKem_of_elfCorrect
    (elf : ElfImage) (hElf : CliPqxdhElfCorrect elf)
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
    (hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
      (kemKeyGen seed).2.length = 3168)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
             (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
           pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (δ_kem : ℝ≥0∞)
    (hKemBin : SignalPqxdh.KemDeltaCorrect
      (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let X := realUnreachedPrims kemKeyGen
    let P := modelPrims X realPEParams
    let T := kemFailCoreTracker (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
      (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
      realPEParams.C.F realPEParams.Q.K
    let ki := pqxdhKeyIndImpl1KeyHndl S P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
      (fun _ => cliGameAdversaryReassoc A) ()
    let advK : SignalPqxdh.KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
    SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
    CliPqxdhHndlFullPcsAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      2 * KeyInd1KeyHndlAdvantage S P advK +
        (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          sessionAdvantageBound ℓ (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ)
            realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
            qep (qs k) x25519Delta
            (stageOneAsProbComp
              ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
            (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
            (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndlFullPcs S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
        2 * CliPqxdhHndlFullPcsFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  intro X P T ki qDR qTot B_A advK
  have hK_tot := encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
    (K := realPEParams.Q.K) rfl
  have hP := cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl
  have hRef := cliRun_hndlFullPcs_refines_model_excused S ℓ
    (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams
    (hElf X).1 hK_tot hP δ_kem hKemBin
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc
    b qStart qs A hA
  have hB : Computational.Proofs.LibsignalCli.MainHaltedDefs.TargetAdvPerInstanceBounded B_A b
      qStart qs :=
    targetAdvPerInstanceBounded_L_bh x25519DecT x25519EncT hA
  obtain ⟨hQ, hComp⟩ := bhE2EHndlFullPcsExp_boolBias_le S ℓ P realPEParams.C realPEParams.Q.K hK_tot
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
    x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero aes256Dec_aes256Enc
    x25519Dh_kerUniform b qStart qs hq32 x25519Delta x25519Dh_base_fiber_prob_le
    B_A hB
  refine ⟨hQ, hRef.trans ?_⟩
  gcongr

/-- **Concrete Round-3 Kyber-1024 Full-PCS HNDL-handshake binary headline from unmodified
`CliPqxdhBinaryCorrect bytes`:** unrestricted Double Ratchet `corr-P` (full FS + `Δ = 3` PCS)
combined with `.revealDhSecrets` on the PQXDH handshake. -/
theorem cliPqxdhHndlFullPcsSecure_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let ki := pqxdhKeyIndImpl1KeyHndl S P
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qTot := b.q_total + qStart + qDR
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc A) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
        CliPqxdhHndlFullPcsAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * KeyInd1KeyHndlAdvantage S P advK +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              sessionAdvantageBound ℓ (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ)
                realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
                qep (qs k) x25519Delta
                (stageOneAsProbComp
                  ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                    x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
                (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
                (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K
                  qep x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndlFullPcs S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFullPcsFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  exact ⟨elf, hParse, hElf, fun S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 A hA =>
    cliPqxdhHndlFullPcsSecureAnyKem_of_elfCorrect elf hElf S ℓ kyber1024KemKeyGen hKemValid hKemColl
      (ε + 1 / 2 ^ 112) (hKemDelta ε hGap) qep hℓ b qStart qs hq32 A hA⟩

end Computational.Proofs.Hndl.CompCli.Headline
