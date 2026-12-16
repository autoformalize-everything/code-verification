/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.EtMDefs

/-!
# AEAD / CBC / EtM Proof-Side Definitions

**Checked by Lean.** Untrusted public definitions shared between `LibsignalBinary/Proofs/` and
`Computational/Proofs/` for MAC precomposition (`MACScheme.precomp`) and Encrypt-then-MAC oracle
constructions (`AEADScheme.EtMProof.coin`, `AEADScheme.EtMProof.cImpl`).
-/

public section

open OracleComp OracleSpec

namespace CryptoGames

namespace MACScheme

variable {K X Y T : Type}

/-- `mac.precomp g`: the MAC / PRF `y ↦ mac.tag k (g y)` on `Y`. -/
@[expose] def precomp (mac : MACScheme K X T) (g : Y → X) : MACScheme K Y T :=
  ⟨fun k y => mac.tag k (g y)⟩

end MACScheme

namespace AEADScheme
namespace EtMProof

variable {KE M C : Type}

/-- Adversary coins in any `StateT σ ProbComp`. -/
abbrev coin {σ : Type} (n : ℕ) : StateT σ ProbComp (Fin (n + 1)) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) n

/-- Oracle implementation of `cipher.branch`. -/
@[expose] def cImpl [SampleableType C] (cipher : CipherScheme KE M C) :
    QueryImpl (unifSpec + CipherScheme.indcpaSpec M C)
      (StateT (CipherScheme.INDCPAState KE) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (CipherScheme.INDCPAState KE) ProbComp) + CipherScheme.indcpaEncrypt cipher

end EtMProof
end AEADScheme

end CryptoGames
