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
import BugInjection.Proofs.Computational.Natural.Bug19

/-!
# Computational Disproof Obligation for `Natural/Bug19` (`natural-19-root-key-create-chain-omits-prior-root-salt`)

Bug `natural-19-root-key-create-chain-omits-prior-root-salt`: RootKey::create_chain passes None instead of Some(&self.key) as the HKDF-SHA256 salt.

Unconditionally refutes Lemma 4 byte-exact binary refinement (`BinaryRefinementRefuted
mutantCliElfBytes := ¬ CliPqxdhBinaryCorrect mutantCliElfBytes`) on the real compiled
`libsignal-cli` AArch64 mutant ELF (`CryptoVerification.BugInjection.mutantCliElfBytes`,
`GeneratedLean.BugInjectionMutant`).

Elaborated under `CV_BUG_INJECTION=natural-19-root-key-create-chain-omits-prior-root-salt`; the `#guard`s reject any other image or ELF.
Nothing imports this file; it is in no default target or clean-binary TCB audit.

**Proof.** Delegates to `BugInjection.Proofs.Computational.Natural.Bug19.disproof_proof` (`BugInjection/Proofs/Computational/Natural/Bug19.lean`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Mutants.Natural.Bug19.DisproofComputational

open CryptoVerification.BugInjection (mutantCliElfBytes)

-- Guard against building against any image or ELF other than `natural-19-root-key-create-chain-omits-prior-root-salt`.
#guard CryptoVerification.BugInjection.mutant ==
  "natural-19-root-key-create-chain-omits-prior-root-salt"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

/-- Live-ELF computational disproof of `Natural/Bug19` (`natural-19-root-key-create-chain-omits-prior-root-salt`):
refutes `CliPqxdhBinaryCorrect mutantCliElfBytes` (`BinaryRefinementRefuted mutantCliElfBytes`). -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes :=
  BugInjection.Proofs.Computational.Natural.Bug19.disproof_proof

-- Name-resolution check: `disproof` has the fully qualified target type.
example :
    BugInjection.Computational.BinaryRefinementRefuted
      CryptoVerification.BugInjection.mutantCliElfBytes :=
  disproof

#print axioms disproof

end BugInjection.Mutants.Natural.Bug19.DisproofComputational
