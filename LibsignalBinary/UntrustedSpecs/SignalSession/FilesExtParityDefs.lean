/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.UntrustedSpecs.SignalSession.FsFoldDefs

/-!
# File Visibility, Input Equivalence, & Loadable-File Predicates

**Checked by Lean.** Pure definitions (`FilesVisibleRaw`, `InputsEquivRaw`, `LoadableFile`)
used by `LibsignalBinary.UntrustedSpecs.Cli` and `Symbolic` filesystem parity proofs.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.SignalSession

open Arm64 Arm64.Process
open CryptoVerification.SignalSession (Inputs LoadablePath filesOf stdioPaths)

/-- Every file normalizes to a non-empty path distinct from the `stdio` paths. -/
@[expose] def FilesVisibleRaw (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files, Arm64.normalizePath f.1 ≠ [] ∧
    Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath

/-- Two CLI inputs have identical `argv`, `dirs`, `stdin`, and observable `filesOf` maps. -/
@[expose] def InputsEquivRaw (i i' : Inputs) : Prop :=
  i.argv = i'.argv ∧ i.dirs = i'.dirs ∧ i.stdin = i'.stdin ∧
    ∀ p, filesOf i.files p = filesOf i'.files p

/-- A file entry whose path is loadable and whose byte length is within `MAX_LFS_FILESIZE`. -/
@[expose] def LoadableFile (f : String × List (BitVec 8)) : Prop :=
  LoadablePath f.1 ∧ f.2.length ≤ MAX_LFS_FILESIZE

end LibsignalBinary.UntrustedSpecs.SignalSession
