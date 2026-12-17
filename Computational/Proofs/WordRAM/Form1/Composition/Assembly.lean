/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.E2E.Dsl.M4AtomicWitness  -- proof-setup: allow-public-import

/-! # Word-RAM multi-session composition (L3, form 1): DSL witness export (`Assembly`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.Assembly

open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (CompositionCostedReductionFamily)
open Computational.Proofs.E2E.Dsl.M4AtomicWitness (concreteCompositionRedsAtomicV2)

/-- The proved DSL witness `concreteCompositionRedsAtomicV2` as a composition family. -/
abbrev atomicFamily (Pt : Type) (S : SignalPqxdh.Setup) (ℓ : ℕ) :=
  fun (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
      (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) =>
    (fun b qStart qDR qInst =>
      concreteCompositionRedsAtomicV2 (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst :
      CompositionCostedReductionFamily S ℓ P C K qep decT encT)

end Computational.Proofs.WordRAM.Form1.Composition.Assembly
