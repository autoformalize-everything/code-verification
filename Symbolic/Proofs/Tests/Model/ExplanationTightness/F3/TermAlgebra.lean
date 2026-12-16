/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra -- proof-setup: allow-public-import

/-!
# Composed Term Algebra Re-Exports for F3

Re-exports the `Swarm.COMPOSED.CompTermAlgebra` injectivity and normalization lemmas consumed by
`F3/PubClosure.lean` and downstream callers.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra

open DY (Bytes)
open DY.DiffieHellman (dhPk)

abbrev concat_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.concat_inj
abbrev kdfExtract_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfExtract_inj
abbrev kemEncap_snd_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemEncap_snd_inj
abbrev kemDecap_eq_some_iff := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_eq_some_iff
abbrev dhPk_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.dhPk_inj

@[simp] theorem x25519Key_dhPk (sk : Bytes) : DY.X25519.normalizeX25519Key (dhPk sk) = dhPk sk :=
  Symbolic.Swarm.COMPOSED.CompTermAlgebra.x25519Key_dhPk sk

end Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra
