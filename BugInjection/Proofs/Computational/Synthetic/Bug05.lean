/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant
public import BugInjection.Framework.ComputationalDisproof
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipElf
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipTier1a

/-!
# Computational Disproof Carrier for `Synthetic/Bug05` (`synthetic-verify-mac-skip`)

Bundles the real-ELF Tier 2 (`VerifyMacSkipElf`) and unconditional Tier 1a
(`VerifyMacSkipTier1a`) disproof proofs for `BugInjection/Mutants/Synthetic/Bug05/DisproofComputational.lean`.
The abstract total-runner theorem lives in `BugInjection/Proofs/Computational/Tier2/VerifyMacSkipGame.lean`
(`disproof_tier2_of_total_spec`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Synthetic.Bug05

open CryptoVerification.LibsignalCli.Benchmark (
  BenchmarkClause1Assumptions BenchmarkClause2Assumptions BenchmarkSampleNttRare
  CliBinaryBenchmarkClause1 CliBinaryBenchmarkClause2
)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open BugInjection.Computational (
  BenchmarkGuaranteeRefuted BinaryRefinementRefuted GameAdvantageRefuted
)

theorem disproof_tier2_of_sampleNttRare_proof :
    BenchmarkSampleNttRare mutantCliElfBytes → GameAdvantageRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Tier2.VerifyMacSkipElf.mutantCliElf_tier2_of_sampleNttRare

theorem disproof_benchmark_of_sampleNttRare_proof :
    BenchmarkSampleNttRare mutantCliElfBytes → BenchmarkGuaranteeRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Tier2.VerifyMacSkipElf.mutantCliElf_benchmark_of_sampleNttRare

theorem disproof_refutes_clause1_proof :
    CliBinaryBenchmarkClause1 mutantCliElfBytes →
      BenchmarkSampleNttRare mutantCliElfBytes →
        ¬ BenchmarkClause1Assumptions :=
  BugInjection.Proofs.Computational.Tier2.VerifyMacSkipElf.mutantCliElf_refutes_clause1

theorem disproof_refutes_clause2_proof :
    CliBinaryBenchmarkClause2 mutantCliElfBytes →
      BenchmarkSampleNttRare mutantCliElfBytes →
        ¬ BenchmarkClause2Assumptions :=
  BugInjection.Proofs.Computational.Tier2.VerifyMacSkipElf.mutantCliElf_refutes_clause2

theorem disproof_tier1a_proof : BinaryRefinementRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Tier2.VerifyMacSkipTier1a.mutantCliElf_tier1a

theorem disproof_proof :
    (BenchmarkSampleNttRare mutantCliElfBytes → GameAdvantageRefuted mutantCliElfBytes) ∧
    (BenchmarkSampleNttRare mutantCliElfBytes → BenchmarkGuaranteeRefuted mutantCliElfBytes) ∧
    BinaryRefinementRefuted mutantCliElfBytes :=
  ⟨disproof_tier2_of_sampleNttRare_proof,
   disproof_benchmark_of_sampleNttRare_proof,
   disproof_tier1a_proof⟩

end BugInjection.Proofs.Computational.Synthetic.Bug05
