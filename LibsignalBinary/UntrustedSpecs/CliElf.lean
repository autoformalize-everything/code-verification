/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.UntrustedSpecs.Cli.SpecDefs
import LibsignalBinary.Proofs.CliElfProof

/-!
# Concrete `cliElfBytes` Headline Theorems (`LibsignalBinary.UntrustedSpecs.CliElf`)

**Checked by Lean.** Public theorem facade for `LibsignalBinary.Proofs.CliElfProof`, exposing
`cliElf_extended_correct` and `libsignal_cli_pq_binary_correct` over `cliElfBytes`.

Owned exclusively by `lean_lib CliElfLib` (never imported by `LibsignalBinary.lean`).
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.CliElf

open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect cliElfBytes)
open LibsignalBinary.UntrustedSpecs.Cli (CliExtendedBinaryCorrect)

/-- Concrete extended functional correctness and progress of `cliElfBytes` (`0-sorry` wrapper
consumed by `Symbolic`'s `RefinementElf`). -/
theorem cliElf_extended_correct : CliExtendedBinaryCorrect cliElfBytes :=
  LibsignalBinary.Proofs.CliElfProof.cliElf_extended_correct_proof

/-- Whole-process PQXDH + SPQR binary correctness of `cliElfBytes` (`0-sorry` wrapper consumed by
`Computational`'s `ElfHeadlinePq`). -/
theorem libsignal_cli_pq_binary_correct : CliPqxdhBinaryCorrect cliElfBytes :=
  LibsignalBinary.Proofs.CliElfProof.libsignal_cli_pq_binary_correct_proof

end LibsignalBinary.UntrustedSpecs.CliElf
