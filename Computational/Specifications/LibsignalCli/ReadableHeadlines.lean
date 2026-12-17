/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableCommon

/-!
# Computational Security Statements for `libsignal-cli` (Theorems 2a & 2b)

**Trusted: the statement.**

Top-level computational security statements proved for the pinned `libsignal-cli` AArch64 binary in
`Computational/Theorems/Main.lean`:
1. **Theorem 2a (`CliSecureStandardModel`):** standard-model multi-session reduction to
   protocol-level real-HKDF PQXDH key indistinguishability, the Double Ratchet and SPQR session
   bounds, KEM decapsulation failures, and `SampleNTT` divergence (`DEV-CLI22`), conjoined with
   `CliProcessWellBehaved`.
2. **Theorem 2b (`CliSecureRandomOracleHkdf`):** shared random-oracle HKDF instantiation
   (`DEV-CLI16`, under `ramWireMax`), expanding the PQXDH term into XEdDSA, Kyber-1024, X25519,
   handshake KEM decapsulation failure, and `ε_ro`. Subject to the fixed-SHA-256 auxiliary-input
   ROM caveat (`DEV-CLI16`, matching `ConcreteBenchmark.lean`): against non-uniform advice
   `D ≥ 768` bits for fixed concrete SHA-256, an adversary can hardcode `hkdfDerive96 []`; read
   Theorem 2b (`CliSecureRandomOracleHkdf`) in an idealized black-box ROM or use
   `CliSecureStandardModel` for a ROM-free standard-model guarantee.

Concrete `T_A = 2 ^ 64` benchmark corollaries live in
`Computational/Specifications/LibsignalCli/ConcreteBenchmark.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace CryptoVerification.LibsignalCli.Readable

open Arm64.Process (ElfImage)
open MainSecurity (ramWireMax)
open SignalPqxdh (KyberNoiseGap pqxdhKeyIndBoundActive sampleKemKeyGen)
open SignalPqxdh.Security (kemDecapsFailureTermActive)
open SignalPqxdh.Security.Abstract (pqxdhTimeH)
open CryptoVerification.SignalSession (realPEParamsWithKeygen)
open CryptoVerification.E2E (CliHonestSendCoins)
open CryptoVerification.E2E.Abstract (
  cliKeygenAdvKMPrimCap cliKeygenSessMPrimCap cliKeygenTimeKi cliKeygenTimeSess keygenPrimitives
)

/-! ## Theorem 2a (Standard-Model Compositional Reduction) & Theorem 2b (Shared RO-HKDF) -/

/-- **Theorem 2a (standard-model binary security).** `bytes` parses as a well-behaved AArch64 ELF,
and for every `keygen`-realizable deployment, Word-RAM budget, admissible adversary using honest
uniform SPQR send coins, and statistical KEM premises, multi-session distinguishing advantage is
bounded in the standard model (no random oracle or wire-length cap) by protocol-level real-HKDF
PQXDH insecurity, the session bounds, KEM decapsulation failures, and `SampleNTT` divergence. -/
def CliSecureStandardModel (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliProcessWellBehaved elf ∧
    ∀ (d : KeygenDeployment)
      (budget : KeygenWordRAMBudget d)
      (A : KeygenWordRAMAdversary d budget)
      (_hHonestSendCoins : CliHonestSendCoins A.adv)
      (_hKemColl : ∀ targetPk,
        𝒟[do let (pk, _) ← sampleKemKeyGen keygenPrimitives; pure (pk == targetPk)] {true}
          ≤ 1 / (2 : ℝ≥0∞) ^ 255)
      (ε_kyber : ℝ≥0∞) (_hKyberNoise : KyberNoiseGap ε_kyber)
      (δ_spqr : ℝ≥0∞) (_hSpqrKem : realPEParamsWithKeygen.base.Q.K.CorrectWith δ_spqr),
      let T_ki   := cliKeygenTimeKi d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                      d.queries.qs budget.steps budget.n
      let D_ki   := 2 ^ 10 * budget.advice + 2 ^ 29
      let T_sess := cliKeygenTimeSess d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                      d.queries.qs budget.steps budget.n
      let D_sess := 2 ^ 10 * budget.advice + 2 ^ 33
      let cAdvK  := cliKeygenAdvKMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                      d.queries.qs
      let cSess  := cliKeygenSessMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                      d.queries.qs
      let δ_kem  := ε_kyber + 1 / (2 : ℝ≥0∞) ^ 112
      CliAdvantage elf d A.adv ≤
        2 * InSec_PQXDH_RealHKDF_MPrim d budget.w budget.n T_ki D_ki cAdvK +
        AllSessionsBound d budget.w T_sess D_sess cSess +
        2 * kemDecapsFailureTermActive d.setup d.queries.b.q_on δ_kem +
        2 * (d.queries.qDR : ℝ≥0∞) * δ_spqr +
        2 * SampleNttDivergenceProb elf d A.adv

/-- **Theorem 2b (shared random-oracle HKDF binary security, `DEV-CLI16`).** Under the wire-length
cap `ramWireMax` and a shared-RO soundness witness `ε_ro`, expands the PQXDH term into XEdDSA,
Kyber-1024, and X25519 insecurities plus `ε_ro`, with both active Kyber decapsulation-failure terms
(handshake reduction at `d.b_ki.q_on` and CLI-to-model coupling at `d.queries.b.q_on`). Subject to
the fixed-SHA-256 auxiliary-input ROM caveat (`DEV-CLI16`, matching `ConcreteBenchmark.lean`):
against non-uniform advice `D ≥ 768` bits for fixed concrete SHA-256, an adversary can hardcode
`hkdfDerive96 []`; read Theorem 2b (`CliSecureRandomOracleHkdf`) in an idealized black-box ROM or
use `CliSecureStandardModel` for a ROM-free standard-model guarantee. -/
def CliSecureRandomOracleHkdf (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliProcessWellBehaved elf ∧
    ∀ (d : KeygenDeployment)
      (budget : KeygenWordRAMBudget d)
      (_hWire : budget.n ≤ ramWireMax)
      (A : KeygenWordRAMAdversary d budget)
      (_hHonestSendCoins : CliHonestSendCoins A.adv)
      (_hKemColl : ∀ targetPk,
        𝒟[do let (pk, _) ← sampleKemKeyGen keygenPrimitives; pure (pk == targetPk)] {true}
          ≤ 1 / (2 : ℝ≥0∞) ^ 255)
      (ε_kyber : ℝ≥0∞) (_hKyberNoise : KyberNoiseGap ε_kyber)
      (δ_spqr : ℝ≥0∞) (_hSpqrKem : realPEParamsWithKeygen.base.Q.K.CorrectWith δ_spqr),
      let T_ki   := cliKeygenTimeKi d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                      d.queries.qs budget.steps budget.n
      let D_ki   := 2 ^ 10 * budget.advice + 2 ^ 29
      let T_prim := 3 * pqxdhTimeH d.setup d.b_ki d.b_ki.q_ro T_ki (budget.n + 2 ^ 18)
      let D_prim := 2 ^ 10 * budget.advice + 2 ^ 31
      let T_sess := cliKeygenTimeSess d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                      d.queries.qs budget.steps budget.n
      let D_sess := 2 ^ 10 * budget.advice + 2 ^ 33
      let cAdvK  := cliKeygenAdvKMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                      d.queries.qs
      let cSess  := cliKeygenSessMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                      d.queries.qs
      let δ_kem  := ε_kyber + 1 / (2 : ℝ≥0∞) ^ 112
      ∀ (ε_ro : ℝ≥0∞),
        HkdfSharedRoSoundness_MPrim d budget.w budget.n T_ki D_ki cAdvK ε_ro →
        CliAdvantage elf d A.adv ≤
          2 * (pqxdhKeyIndBoundActive d.setup d.b_ki.q_on
                (InSec_XEdDSA_GapSig_MPrim d budget.w T_prim D_prim cAdvK)
                (InSec_Kyber1024_KemShCr_MPrim d budget.w T_prim D_prim cAdvK)
                (InSec_X25519_GapDH_MPrim d budget.w T_prim D_prim cAdvK) +
               kemDecapsFailureTermActive d.setup d.b_ki.q_on δ_kem +
               ε_ro) +
          AllSessionsBound d budget.w T_sess D_sess cSess +
          2 * kemDecapsFailureTermActive d.setup d.queries.b.q_on δ_kem +
          2 * (d.queries.qDR : ℝ≥0∞) * δ_spqr +
          2 * SampleNttDivergenceProb elf d A.adv

end CryptoVerification.LibsignalCli.Readable
