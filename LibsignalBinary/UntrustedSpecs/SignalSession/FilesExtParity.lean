/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import LibsignalBinary.UntrustedSpecs.SignalSession.FilesExtParityDefs
import LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity

/-!
# Filesystem Parity & Path-Normalization Theorems

**Checked by Lean.** Public theorem facade for
`LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.SignalSession

open Arm64 Arm64.Process
open CryptoVerification.SignalSession (Inputs cliProcessInputs stdioPaths)

theorem loadState_error_of_not_loadable_files {elf : ElfImage} {i : Inputs}
    (hbad : ¬ ∀ f ∈ i.files, LoadableFile f) :
    ∃ msg, elf.loadState (cliProcessInputs i) = .error msg :=
  LibsignalBinary.Proofs.SignalSession.Cli.Parity.loadState_error_of_not_loadable_files hbad

theorem splitSlash_go_append_slash :
    ∀ (cs cur rest : List Char), '/' ∉ cs →
      AsmCore.splitSlash.go cur (cs ++ '/' :: rest) =
        String.ofList (cur.reverse ++ cs) :: AsmCore.splitSlash.go [] rest :=
  LibsignalBinary.Proofs.SignalSession.Cli.Parity.splitSlash_go_append_slash

/-- Under `InputsEquivRaw i i'`, `FilesVisibleRaw i.files`, and `FilesVisibleRaw i'.files`,
`initFsState` produces identical file-system states. -/
theorem initFsState_eq_of_inputsEquiv_of_visible {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files) :
    Arm64.Process.initFsState (cliProcessInputs i) =
      Arm64.Process.initFsState (cliProcessInputs i') :=
  LibsignalBinary.Proofs.SignalSession.Cli.Parity.initFsState_eq_of_inputsEquiv_of_visible
    heq hvis hvis'

theorem loadState_eq_of_inputsEquiv_of_visible_of_loadable (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    elf.loadState (cliProcessInputs i) = elf.loadState (cliProcessInputs i') :=
  LibsignalBinary.Proofs.SignalSession.Cli.Parity.loadState_eq_of_inputsEquiv_of_visible_of_loadable
    elf heq hvis hvis' hload hload'

theorem normalizePath_head_slash (dir rest : String)
    (hno : '/' ∉ dir.toList) (hne : (!dir.isEmpty && dir != ".") = true) :
    (normalizePath ((dir ++ "/") ++ rest)).head? = some dir :=
  LibsignalBinary.Proofs.SignalSession.Cli.Parity.normalizePath_head_slash dir rest hno hne

theorem visible_of_head_slash {p : String} (dir rest : String)
    (hp : p = (dir ++ "/") ++ rest)
    (hno : '/' ∉ dir.toList) (hne : (!dir.isEmpty && dir != ".") = true)
    (hstd : some dir ∉ (stdioPaths.map normalizePath).map List.head?) :
    normalizePath p ≠ [] ∧ normalizePath p ∉ stdioPaths.map normalizePath :=
  LibsignalBinary.Proofs.SignalSession.Cli.Parity.visible_of_head_slash dir rest hp hno hne hstd

end LibsignalBinary.UntrustedSpecs.SignalSession
