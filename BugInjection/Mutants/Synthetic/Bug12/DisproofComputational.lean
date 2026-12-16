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
import BugInjection.Proofs.Computational.Synthetic.Bug12

/-!
# Computational Disproof Obligation for `Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`)

Bug `synthetic-decrypt-clone-not-persisted`: try_decrypt_from_record omits record.set_session_state(current_state), leaving the pre-decrypt session state on disk and accepting replayed messages.

Unconditionally refutes Lemma 4 byte-exact binary refinement (`BinaryRefinementRefuted
mutantCliElfBytes := ¬ CliPqxdhBinaryCorrect mutantCliElfBytes`) on the real compiled
`libsignal-cli` AArch64 mutant ELF (`CryptoVerification.BugInjection.mutantCliElfBytes`,
`GeneratedLean.BugInjectionMutant`).

Elaborated under `CV_BUG_INJECTION=synthetic-decrypt-clone-not-persisted`; the `#guard`s reject any other image or ELF.
Nothing imports this file; it is in no default target or clean-binary TCB audit.

**Proof.** Delegates to `BugInjection.Proofs.Computational.Synthetic.Bug12.disproof_proof` (`BugInjection/Proofs/Computational/Synthetic/Bug12.lean`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug12.DisproofComputational

open CryptoVerification.BugInjection (mutantCliElfBytes)

-- Guard against building against any image or ELF other than `synthetic-decrypt-clone-not-persisted`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-decrypt-clone-not-persisted"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

/-- Live-ELF computational disproof of `Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`):
refutes `CliPqxdhBinaryCorrect mutantCliElfBytes` (`BinaryRefinementRefuted mutantCliElfBytes`). -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Synthetic.Bug12.disproof_proof

-- Name-resolution check: `disproof` has the fully qualified target type.
example :
    BugInjection.Computational.BinaryRefinementRefuted
      CryptoVerification.BugInjection.mutantCliElfBytes :=
  disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug12.DisproofComputational
