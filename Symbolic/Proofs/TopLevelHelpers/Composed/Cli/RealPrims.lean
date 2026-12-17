/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import Symbolic.Specifications.Security.Readable
import Symbolic.Proofs.Keygen.RefinementKeygen
import Symbolic.Proofs.Readable.HeadlineEquiv
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsSecBridge
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RefinementElf
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RefinementPreservation

/-!
# Real-Primitive Headline Proofs (`RP-TOP`)

Proves the three canonical directory-opaque `keygen` real-primitive headline proof obligations
(`RealPrimsAdmissible`, `CompRefinesCliBinary cliElfBytes`, and `SignalSessionSecure cliElfBytes`,
blueprint node `RP-TOP`):

1. `real_prims_admissible_proof`: delegates to
   `Symbolic.Proofs.Keygen.RefinementKeygen.real_prims_admissible_kg_proof`.
2. `comp_refines_cli_proof`: delegates to `comp_refines_cli_elf_proof`.
3. `signal_session_secure_proof`: applies `comp_refinement_preservation_cli_proof` to
   `model_security_proof` and `comp_refines_cli_proof` via
   `RealPrimsSecBridge.signalSessionSecure_of_refines`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli

open CryptoVerification.SignalSession (cliElfBytes)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsAdmissible CompRefinesCliBinary)
open DY.Libsignal.Composed.Security (SignalSessionSecure)
open DY.Libsignal.Composed.Security.Readable (CompRefinesCliBinaryReadable
  SignalSessionSecureReadable)

theorem real_prims_admissible_proof : RealPrimsAdmissible :=
  Symbolic.Proofs.Keygen.RefinementKeygen.real_prims_admissible_kg_proof

theorem comp_refines_cli_proof : CompRefinesCliBinary cliElfBytes :=
  comp_refines_cli_elf_proof

theorem signal_session_secure_proof : SignalSessionSecure cliElfBytes :=
  RealPrimsSecBridge.signalSessionSecure_of_refines
    model_security_proof
    comp_refinement_preservation_cli_proof
    comp_refines_cli_proof

theorem comp_refines_cli_readable_proof : CompRefinesCliBinaryReadable cliElfBytes :=
  (Symbolic.Proofs.Readable.HeadlineEquiv.compRefinesCliBinaryReadable_iff cliElfBytes).mpr
    comp_refines_cli_proof

theorem signal_session_secure_readable_proof : SignalSessionSecureReadable cliElfBytes :=
  (Symbolic.Proofs.Readable.HeadlineEquiv.signalSessionSecureReadable_iff cliElfBytes).mpr
    signal_session_secure_proof

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli
