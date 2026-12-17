/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Binary.MutantParse
public import GeneratedLean.BugInjectionMutant

/-! Direct-ELF descriptor bundle (`n22Spec`) for `Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate`. -/

namespace Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.BaseFull

public section

set_option autoImplicit false

open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced)
open Symbolic.BugInjection.Disproofs.Impl.MutantParse (mutantCliElfDesc)
open CryptoVerification.BugInjection (mutantCliElfBytes)

@[expose] noncomputable def n22Spec : ElfFullSpecPlaced :=
  { desc := mutantCliElfDesc
    elfBytes := mutantCliElfBytes }

end

end Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.BaseFull
