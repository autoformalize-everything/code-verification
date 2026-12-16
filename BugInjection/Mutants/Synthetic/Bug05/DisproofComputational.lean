/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant
import BugInjection.Proofs.Computational.Synthetic.Bug05

/-!
# Computational Disproof Obligation for `Synthetic/Bug05` (`synthetic-verify-mac-skip`)

Bug `synthetic-verify-mac-skip`: `SignalMessage::verify_mac` ignores the computed MAC tag and
unconditionally returns `Ok(true)`. See `BugInjection/Mutants/Synthetic/Bug05/README.md` for
the Rust patch and plain-language overview.

`mutantCliElfBytes` (`CryptoVerification.BugInjection.mutantCliElfBytes`,
`GeneratedLean.BugInjectionMutant`) is the mutant's real compiled `libsignal-cli` AArch64 ELF,
built by the stock `ld.lld` recipe (`scripts/cli-elf-stock --stdbin --build --unpinned`) with
this bug's patch applied and pinned by SHA-256 via `file_bytes%`. Elaborated under
`CV_BUG_INJECTION=synthetic-verify-mac-skip`; the `#guard`s reject any other image or ELF.

**Proof.** Delegates to `BugInjection.Proofs.Computational.Synthetic.Bug05`
(`BugInjection/Proofs/Computational/Synthetic/Bug05.lean`), backed by the Tier 2 Word-RAM
padding-oracle break (`BugInjection/Proofs/Computational/Tier2/VerifyMacSkip{Adv,Ram,Game,Elf}.lean`,
including the abstract total-runner theorem `VerifyMacSkipGame.disproof_tier2_of_total_spec`) and
the unconditional Tier 1a refutation (`BugInjection/Proofs/Computational/Tier2/VerifyMacSkipTier1a.lean`).

## Disproof Headlines (`0 sorry`, `std3`-only, zero crypto assumptions)

1. **Tier 2 (`disproof_tier2_of_sampleNttRare`, `disproof_benchmark_of_sampleNttRare`,
   `disproof_refutes_clause1`, `disproof_refutes_clause2`):**
   An explicit admissible 128-bit Word-RAM adversary (`verifyMacSkipAdv 1`, 3 sessions, 0 `send` /
   `deliver` / `chall` queries) submits randomized 88-byte forged Whisper messages
   (`forgedWhisper b`) and exploits AES-256-CBC PKCS#7 padding (`≥ 1/256` per session → `≥ 37/64`)
   to achieve `benchmarkAdvantage mutantCliElf 1 (verifyMacSkipAdv 1) > 1/4 = benchmarkEpsTarget`
   under `BenchmarkSampleNttRare mutantCliElfBytes`, refuting `ConcreteCliGuarantee` and both
   `CliBinaryBenchmarkClause{1,2}` soundness assumptions.
2. **Unconditional Tier 1a (`disproof_tier1a`):**
   Zero-excuse (`0` `SampleNTT`, `0` crypto assumptions) refutation of byte-exact binary
   refinement (`BinaryRefinementRefuted mutantCliElfBytes := ¬ CliPqxdhBinaryCorrect
   mutantCliElfBytes`), proved via the ML-KEM-free `spqr::recv` `Ordering::Greater` path
   (`VerifyMacSkipSpqrGt`) and 2-tag MAC pigeonhole (`VerifyMacSkipTier1a`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug05.DisproofComputational

open CryptoVerification.LibsignalCli.Benchmark (
  BenchmarkClause1Assumptions BenchmarkClause2Assumptions BenchmarkSampleNttRare
  CliBinaryBenchmarkClause1 CliBinaryBenchmarkClause2
)
open CryptoVerification.BugInjection (mutantCliElfBytes)
open BugInjection.Computational (
  BenchmarkGuaranteeRefuted BinaryRefinementRefuted GameAdvantageRefuted
)

-- The image this module is elaborated against is the mutant of `synthetic-verify-mac-skip`, its
-- machine code differs from the ordinary image's, and `mutantCliElfBytes` differs from `cliElfBytes`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-verify-mac-skip"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

/-- **Real-ELF Tier 2 Disproof (`GameAdvantageRefuted`):** `verifyMacSkipAdv 1` breaks
`cliPqExpWithKeygen` on `mutantCliElfBytes` (`advantage > 1/4 = benchmarkEpsTarget`) under
`BenchmarkSampleNttRare mutantCliElfBytes`, with zero cryptographic assumptions. -/
theorem disproof_tier2_of_sampleNttRare :
    BenchmarkSampleNttRare mutantCliElfBytes → GameAdvantageRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Synthetic.Bug05.disproof_tier2_of_sampleNttRare_proof

/-- **Real-ELF Concrete Benchmark Guarantee Disproof (`BenchmarkGuaranteeRefuted`):** refutes
`ConcreteCliGuarantee mutantCliElfBytes` under `BenchmarkSampleNttRare mutantCliElfBytes`. -/
theorem disproof_benchmark_of_sampleNttRare :
    BenchmarkSampleNttRare mutantCliElfBytes → BenchmarkGuaranteeRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Synthetic.Bug05.disproof_benchmark_of_sampleNttRare_proof

/-- **Real-ELF Clause 1 Soundness Refutation:** `CliBinaryBenchmarkClause1 mutantCliElfBytes`
together with `BenchmarkSampleNttRare mutantCliElfBytes` refutes `BenchmarkClause1Assumptions`. -/
theorem disproof_refutes_clause1 :
    CliBinaryBenchmarkClause1 mutantCliElfBytes →
      BenchmarkSampleNttRare mutantCliElfBytes →
        ¬ BenchmarkClause1Assumptions :=
  BugInjection.Proofs.Computational.Synthetic.Bug05.disproof_refutes_clause1_proof

/-- **Real-ELF Clause 2 Soundness Refutation:** `CliBinaryBenchmarkClause2 mutantCliElfBytes`
together with `BenchmarkSampleNttRare mutantCliElfBytes` refutes `BenchmarkClause2Assumptions`. -/
theorem disproof_refutes_clause2 :
    CliBinaryBenchmarkClause2 mutantCliElfBytes →
      BenchmarkSampleNttRare mutantCliElfBytes →
        ¬ BenchmarkClause2Assumptions :=
  BugInjection.Proofs.Computational.Synthetic.Bug05.disproof_refutes_clause2_proof

/-- **Unconditional (`0`-excuse) Real-ELF Tier 1a Disproof (`BinaryRefinementRefuted`):** refutes
`CliPqxdhBinaryCorrect mutantCliElfBytes` with zero cryptographic or `SampleNTT` assumptions. -/
theorem disproof_tier1a : BinaryRefinementRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Synthetic.Bug05.disproof_tier1a_proof

/-- **Combined computational disproof headline** checked by `scripts/bug_injection.py disproof
--kind computational synthetic-verify-mac-skip`: bundles Tier 2 (`GameAdvantageRefuted` and
`BenchmarkGuaranteeRefuted` under `BenchmarkSampleNttRare`) and unconditional Tier 1a
(`BinaryRefinementRefuted`) on the real compiled `mutantCliElfBytes`. -/
theorem disproof :
    (BenchmarkSampleNttRare mutantCliElfBytes → GameAdvantageRefuted mutantCliElfBytes) ∧
    (BenchmarkSampleNttRare mutantCliElfBytes → BenchmarkGuaranteeRefuted mutantCliElfBytes) ∧
    BinaryRefinementRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Synthetic.Bug05.disproof_proof

-- Name-resolution checks against fully qualified target types.
example :
    CryptoVerification.LibsignalCli.Benchmark.BenchmarkSampleNttRare
        CryptoVerification.BugInjection.mutantCliElfBytes →
      BugInjection.Computational.GameAdvantageRefuted
        CryptoVerification.BugInjection.mutantCliElfBytes :=
  disproof_tier2_of_sampleNttRare

example :
    BugInjection.Computational.BinaryRefinementRefuted
      CryptoVerification.BugInjection.mutantCliElfBytes :=
  disproof_tier1a

#print axioms disproof
#print axioms disproof_tier2_of_sampleNttRare
#print axioms disproof_benchmark_of_sampleNttRare
#print axioms disproof_refutes_clause1
#print axioms disproof_refutes_clause2
#print axioms disproof_tier1a

end BugInjection.Mutants.Synthetic.Bug05.DisproofComputational
