/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.SpecLemmas.ModelProofDefs
public import Symbolic.Proofs.SpecLemmas.LeakableSecretProofDefs

/-!
# Composed Refinement Step and Leak-Guard Lemmas

Proves list-append composition for `runSteps` (`runSteps_append`) and the equivalence between
`Cli.KeyInDirs` and `∃ p, Cli.KeyInDir` (`keyInDirs_iff_exists_keyInDir`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement

open DY

theorem runSteps_append : ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
    runSteps (ss₁ ++ ss₂) tr = runSteps ss₂ (runSteps ss₁ tr)
  | [], _, _ => rfl
  | s :: ss₁, ss₂, tr => runSteps_append ss₁ ss₂ (s.next tr)

/-- `Cli.KeyInDirs` is equivalent to `Cli.KeyInDir` for some participant. -/
theorem keyInDirs_iff_exists_keyInDir (r : ProtocolSetup) (hne : r.alice ≠ r.bob) (t : Cli.CliTurn) (k : HwBytes) :
    Cli.KeyInDirs r t k ↔ ∃ p, Cli.KeyInDir r t p k := by
  have _ := hne
  unfold Cli.KeyInDirs LeakableSecret Cli.KeyInDir Cli.SetupDHSecret Cli.BobSetupDHSecret
  constructor
  · rintro (hk | (h0 | h1 | h2 | hopk) | ⟨p, rec, hrec, hkey⟩)
    · exact ⟨r.bob, Or.inr (Or.inl ⟨rfl, Or.inl hk⟩)⟩
    · exact ⟨r.alice, Or.inl ⟨rfl, h0⟩⟩
    · exact ⟨r.bob, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩)⟩
    · exact ⟨r.bob, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl h2))⟩)⟩
    · exact ⟨r.bob, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr hopk))⟩)⟩
    · exact ⟨p, Or.inr (Or.inr ⟨rec, hrec, hkey⟩)⟩
  · rintro ⟨p, ⟨_, h0⟩ | ⟨_, hk | h1 | h2 | hopk⟩ | ⟨rec, hrec, hkey⟩⟩
    · exact Or.inr (Or.inl (Or.inl h0))
    · exact Or.inl hk
    · exact Or.inr (Or.inl (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h2))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hopk))))
    · exact Or.inr (Or.inr ⟨p, rec, hrec, hkey⟩)

end DY.Libsignal.Composed.Refinement
