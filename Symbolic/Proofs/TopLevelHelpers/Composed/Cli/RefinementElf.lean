/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import Symbolic.Specifications.Refinement.ElfBinding
import LibsignalBinary.UntrustedSpecs.CliElf
import Symbolic.Proofs.Keygen.RefinementKeygen

/-!
# Whole-Protocol CLI Refinement for `cliElfBytes`

Instantiates `comp_refines_cli_keygen_of_extendedCorrect` at `cliElf_extended_correct`
(`LibsignalBinary.UntrustedSpecs.CliElf`) to conclude directory-opaque `CompRefinesCliBinary cliElfBytes`
(`0-sorry` top-level assembly).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli

open CryptoVerification.SignalSession (cliElfBytes)
open DY.Libsignal.Composed.Refinement.Cli (CompRefinesCliBinary)
open LibsignalBinary.UntrustedSpecs.CliElf (cliElf_extended_correct)
open Symbolic.Proofs.Keygen.RefinementKeygen (comp_refines_cli_keygen_of_extendedCorrect)

/-- Directory-opaque `keygen`-bootstrapped CLI refinement and progress for `cliElfBytes`
(`CompRefinesCliBinary cliElfBytes`). -/
theorem comp_refines_cli_elf_proof :
    CompRefinesCliBinary cliElfBytes :=
  comp_refines_cli_keygen_of_extendedCorrect cliElf_extended_correct

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli
