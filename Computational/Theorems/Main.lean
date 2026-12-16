/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import Computational.Specifications.LibsignalCli.ConcreteBenchmark
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.SignalSession.CliElf
import Computational.Proofs.LibsignalCli.ElfHeadlinePq
import Computational.Proofs.LibsignalCli.Keygen.Hop1FlatBound

/-!
# Binary Security and Correctness Theorems for `libsignal-cli`

**Trusted: the statement.** Built by `lake build CliElfLib`. Each theorem below applies to the
SHA-256-pinned AArch64 `libsignal-cli` ELF binary (`cliElfBytes`,
`LibsignalBinary/Specifications/SignalSession/CliElf.lean`), executing unpatched under
`Program.pureMem` with 1 GiB physical memory and `SampleNTT` non-termination as the only divergence
exception (`DEV-CLI22`). See `Computational/docs/TRUSTED_BASE.md` for the trusted base and
`Computational/Specifications/REVIEW_GUIDE.md` for a reading guide.

| Result | Theorem | Specification |
|---|---|---|
| Lemma 4 (binary refinement) | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` | `LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean` |
| Theorem 2a (standard model) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model` | `Computational/Specifications/LibsignalCli/ReadableHeadlines.lean` |
| Theorem 2b (shared RO-HKDF) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_random_oracle_hkdf` | `Computational/Specifications/LibsignalCli/ReadableHeadlines.lean` |
| Concrete `T_A = 2 ^ 64` benchmark (Clause 1) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause1` | `Computational/Specifications/LibsignalCli/ConcreteBenchmark.lean` |
| Concrete `T_A = 2 ^ 64` benchmark (Clause 2) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause2` | `Computational/Specifications/LibsignalCli/ConcreteBenchmark.lean` |

Post-quantum harvest-now-decrypt-later (HNDL) companions at the `OracleComp` level (standard model,
with DH secrets revealed) are proved in `Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean`, and
unconditional end-to-end Word-RAM post-quantum HNDL companions live in
`Computational/Proofs/Hndl/WordRAM/CompCli/EndToEndHeadline.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession

/-- **Lemma 4 (binary refinement).** Byte-exact functional refinement of the pinned `libsignal-cli`
AArch64 binary against the PQXDH, Double Ratchet, and SPQR session specification. -/
theorem libsignal_cli_pq_binary_correct :
    CliPqxdhBinaryCorrect cliElfBytes :=
  libsignal_cli_pq_binary_correct_proof

end CryptoVerification.SignalSession

namespace CryptoVerification.LibsignalCli

open CryptoVerification.SignalSession (cliElfBytes)
open CryptoVerification.LibsignalCli.Readable (CliSecureRandomOracleHkdf CliSecureStandardModel)
open CryptoVerification.LibsignalCli.Benchmark (CliBinaryBenchmarkClause1
  CliBinaryBenchmarkClause2)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FlatBound (cliKeygenAbstractLinks_closed)

/-- **Theorem 2a (standard-model binary security).** The pinned binary is a well-behaved AArch64 ELF
and bounds multi-session distinguishing advantage in the standard model (no random oracle) by
protocol-level real-HKDF PQXDH insecurity, the Double Ratchet and SPQR session bounds, Kyber-1024
and ML-KEM-768 decapsulation failures, and `SampleNTT` divergence (`DEV-CLI22`). -/
theorem libsignal_cli_pq_secure_standard_model :
    CliSecureStandardModel cliElfBytes :=
  Abstract.libsignal_cli_pq_secure_standard_model_proof cliKeygenAbstractLinks_closed

/-- **Theorem 2b (shared random-oracle HKDF binary security, `DEV-CLI16`).** Under the wire-length
cap and a shared random-oracle soundness witness for HKDF, bounds multi-session advantage directly
in terms of XEdDSA, Kyber-1024, X25519, and the Double Ratchet and SPQR session primitives, plus
KEM decapsulation failures and `SampleNTT` divergence. Note the fixed-SHA-256 auxiliary-input ROM
caveat (`DEV-CLI16`, matching `ConcreteBenchmark.lean`): against non-uniform advice `D ≥ 768` bits
for fixed concrete SHA-256, an adversary can hardcode `hkdfDerive96 []`; read Theorem 2b
(`libsignal_cli_pq_secure_random_oracle_hkdf`) in an idealized black-box ROM or use Theorem 2a
(`libsignal_cli_pq_secure_standard_model`) for a
ROM-free standard-model guarantee. -/
theorem libsignal_cli_pq_secure_random_oracle_hkdf :
    CliSecureRandomOracleHkdf cliElfBytes :=
  Abstract.libsignal_cli_pq_secure_random_oracle_hkdf_proof cliKeygenAbstractLinks_closed

/-- **Concrete `T_A = 2 ^ 64` benchmark corollary (Clause 1, standard model).** Under concrete
standard-model hardness and `SampleNTT` rarity assumptions, the pinned binary is well-behaved and
bounds distinguishing advantage by `1 / 4` across all message lengths `ℓ ≤ 1024` against Word-RAM
adversaries with `w = 128`, `n = 2 ^ 16`, `T_A = 2 ^ 64`, and `D_A = 2 ^ 32`. -/
theorem libsignal_cli_pq_benchmark_clause1 :
    CliBinaryBenchmarkClause1 cliElfBytes :=
  Abstract.libsignal_cli_pq_benchmark_clause1_proof cliKeygenAbstractLinks_closed

/-- **Concrete `T_A = 2 ^ 64` benchmark corollary (Clause 2, shared RO-HKDF, `DEV-CLI16`).** Same
concrete `1 / 4` advantage guarantee under concrete primitive hardness, shared-RO HKDF soundness,
and `SampleNTT` rarity assumptions (subject to the fixed-SHA-256 auxiliary-input ROM caveat
documented in `ConcreteBenchmark.lean`; use Clause 1 for a ROM-free standard-model guarantee). -/
theorem libsignal_cli_pq_benchmark_clause2 :
    CliBinaryBenchmarkClause2 cliElfBytes :=
  Abstract.libsignal_cli_pq_benchmark_clause2_proof cliKeygenAbstractLinks_closed

end CryptoVerification.LibsignalCli
