/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.FastElfFull
public import BugInjection.Proofs.Spec.CliExec.FastElfSymtab

/-!
# Mutant ELF Parsing and `.symtab` Address Resolution

Proves that `ElfImage.parse` on the SHA-pinned `mutantCliElfBytes` overlay yields
`mutantCliElfImage` via chunked descriptor-based parsing (`elab_mutant_parse_certs`), and that
`resolveCliElfAddrs` on `(mutantCliElfBytes, mutantCliElfImage)` yields `mutantCliElfAddrs` via
single-pass `SymTrie` `.symtab`/`.strtab` verification.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.MutantParse

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs resolveCliElfAddrs)
open CryptoVerification.BugInjection (mutantCliElfBytes mutantCliElfImage mutantCliElfAddrs)
open Symbolic.BugInjection.Proofs.CliExec.FastElfFull

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 4000000 in
elab_mutant_parse_certs __mutantCert from mutantCliElfBytes mutantCliElfImage mutantCliElfAddrs

/-- Pre-validated `FastElfCore.FastElfDesc` for the pinned mutant ELF (`mutantCliElfBytes`). -/
def mutantCliElfDesc : FastElfCore.FastElfDesc :=
  __mutantCert_desc

/-- Kernel-checked descriptor certificate for `mutantCliElfBytes` and `mutantCliElfDesc`. -/
theorem mutantCliElfDesc_ok :
    FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg mutantCliElfBytes mutantCliElfDesc = true :=
  __mutantCert_desc_ok

/-- Parsing the pinned mutant ELF bytes yields `mutantCliElfImage`. -/
theorem mutantCliElf_parse : ElfImage.parse mutantCliElfBytes = .ok mutantCliElfImage :=
  __mutantCert_parse

theorem mutantCliElf_eq_of_parse {elf : ElfImage}
    (h : ElfImage.parse mutantCliElfBytes = .ok elf) : elf = mutantCliElfImage :=
  Except.ok.inj (h.symm.trans mutantCliElf_parse)

theorem mutantCliElf_eq_withSymbols {elf : ElfImage}
    (h : ElfImage.parse mutantCliElfBytes = .ok elf) :
    ∃ syms, elf = { mutantCliElfImage with symbols := syms } := by
  have he := mutantCliElf_eq_of_parse h
  subst he
  exact ⟨mutantCliElfImage.symbols, by cases mutantCliElfImage; rfl⟩

/-- Resolving the 5 `SampleNTT` `.symtab` addresses on the pinned mutant ELF yields `mutantCliElfAddrs`. -/
theorem mutantCliElf_resolveAddrs :
    resolveCliElfAddrs mutantCliElfBytes mutantCliElfImage = .ok mutantCliElfAddrs :=
  __mutantCert_resolveAddrs

theorem mutantCliElf_addrs_eq_of_resolve {addrs : CliElfAddrs}
    (h : resolveCliElfAddrs mutantCliElfBytes mutantCliElfImage = .ok addrs) :
    addrs = mutantCliElfAddrs :=
  Except.ok.inj (h.symm.trans mutantCliElf_resolveAddrs)

end Symbolic.BugInjection.Disproofs.Impl.MutantParse
