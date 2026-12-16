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
import BugInjection.Proofs.Computational.Natural.Bug34

/-!
# Computational Disproof Obligation for `Natural/Bug34` (`natural-34-initiator-session-ratchet-key-as-base-key`)

Bug `natural-34-initiator-session-ratchet-key-as-base-key`: initialize_initiator_session records sending_ratchet_key.public_key instead of our_ephemeral_key_pair().public_key as alice_base_key.

Unconditionally refutes Lemma 4 byte-exact binary refinement (`BinaryRefinementRefuted
mutantCliElfBytes := ¬ CliPqxdhBinaryCorrect mutantCliElfBytes`) on the real compiled
`libsignal-cli` AArch64 mutant ELF (`CryptoVerification.BugInjection.mutantCliElfBytes`,
`GeneratedLean.BugInjectionMutant`).

Elaborated under `CV_BUG_INJECTION=natural-34-initiator-session-ratchet-key-as-base-key`; the `#guard`s reject any other image or ELF.
Nothing imports this file; it is in no default target or clean-binary TCB audit.

**Proof.** Delegates to `BugInjection.Proofs.Computational.Natural.Bug34.disproof_proof` (`BugInjection/Proofs/Computational/Natural/Bug34.lean`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Mutants.Natural.Bug34.DisproofComputational

open CryptoVerification.BugInjection (mutantCliElfBytes)

-- Guard against building against any image or ELF other than `natural-34-initiator-session-ratchet-key-as-base-key`.
#guard CryptoVerification.BugInjection.mutant == "natural-34-initiator-session-ratchet-key-as-base-key"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

/-- Live-ELF computational disproof of `Natural/Bug34` (`natural-34-initiator-session-ratchet-key-as-base-key`):
refutes `CliPqxdhBinaryCorrect mutantCliElfBytes` (`BinaryRefinementRefuted mutantCliElfBytes`). -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Natural.Bug34.disproof_proof

-- Name-resolution check: `disproof` has the fully qualified target type.
example :
    BugInjection.Computational.BinaryRefinementRefuted
      CryptoVerification.BugInjection.mutantCliElfBytes :=
  disproof

#print axioms disproof

end BugInjection.Mutants.Natural.Bug34.DisproofComputational
