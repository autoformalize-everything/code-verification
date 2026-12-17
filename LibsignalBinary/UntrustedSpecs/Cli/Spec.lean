/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Cli.SpecDefs
import LibsignalBinary.Proofs.Cli.Spec
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3

/-!
# Extended Whole-Process `libsignal-cli` Specification Theorems

**Checked by Lean.** Pure public theorem facade for `LibsignalBinary.Proofs.Cli.Spec`,
`MainBridge2.bundleFilesFlat_publicBundle`, and `MainBridge3.publicBundleOf_withinCap_and_parse`
(zero `ProofLib`, zero `GeneratedLean`, zero `VerifiedLibraries` in the public closure).
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.Cli

open Arm64.Process (ElfImage)
open CryptoVerification.E2E (PreKeyBundleFields)
open CryptoVerification.SignalSession (
  CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen Inputs bundleDir cliRun filesOf
  publicBundleOf
)
open LibsignalBinary.UntrustedSpecs.SignalSession (
  FilesVisibleRaw InputsEquivRaw LoadableFile
)

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`, `cliRun elf` produces identical
outcomes on `i` and `i'`. -/
theorem cliRun_eq_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    cliRun elf i = cliRun elf i' :=
  LibsignalBinary.Proofs.Cli.Spec.cliRun_eq_of_inputsEquivRaw elf heq hvis hvis' hload hload'

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`, `CliReachesSampleNttStuck elf`
is invariant between `i` and `i'`. -/
theorem cliReachesSampleNttStuck_iff_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    CliReachesSampleNttStuck elf i ↔ CliReachesSampleNttStuck elf i' :=
  LibsignalBinary.Proofs.Cli.Spec.cliReachesSampleNttStuck_iff_of_inputsEquivRaw
    elf heq hvis hvis' hload hload'

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`,
`CliReachesSampleNttStuckKeygen elf` is invariant between `i` and `i'`. -/
theorem cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    CliReachesSampleNttStuckKeygen elf i ↔ CliReachesSampleNttStuckKeygen elf i' :=
  LibsignalBinary.Proofs.Cli.Spec.cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw
    elf heq hvis hvis' hload hload'

/-- Canonical `publicBundleOf b` directory files are flat and below `2^31` bytes. -/
theorem bundleFilesFlat_publicBundle (b : PreKeyBundleFields) :
    BundleFilesFlatRaw ((publicBundleOf b).files bundleDir) :=
  LibsignalBinary.Proofs.Cli.MainBridge2.bundleFilesFlat_publicBundle b

/-- Canonical `publicBundleOf b` directory files lie within `fileCapBytes` and parse back to
`publicBundleOf b`. -/
theorem publicBundleOf_withinCap_and_parse (b : PreKeyBundleFields) :
    BundleReadWithinCap (filesOf ((publicBundleOf b).files bundleDir)) bundleDir ∧
    parseBundleDir (filesOf ((publicBundleOf b).files bundleDir)) bundleDir =
      some (publicBundleOf b) :=
  LibsignalBinary.Proofs.Cli.MainBridge3.publicBundleOf_withinCap_and_parse b

end LibsignalBinary.UntrustedSpecs.Cli
