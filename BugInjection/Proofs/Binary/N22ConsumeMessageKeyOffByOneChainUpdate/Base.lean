/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Binary.MutantParse
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.BaseFull

/-! Direct-ELF descriptor validity (`n22Spec_valid`) for `Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate`. -/

namespace Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Base

public section

set_option autoImplicit false

open CryptoVerification.BugInjection (mutantCliElfAddrs mutantCliElfImage)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (
  ElfFullValidElf elfFullValidElf_of_desc_ok
)
open Symbolic.BugInjection.Disproofs.Impl.MutantParse (
  mutantCliElfDesc_ok mutantCliElf_parse
)

theorem n22Spec_valid : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage BaseFull.n22Spec :=
  elfFullValidElf_of_desc_ok mutantCliElf_parse mutantCliElfDesc_ok

end

end Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Base
