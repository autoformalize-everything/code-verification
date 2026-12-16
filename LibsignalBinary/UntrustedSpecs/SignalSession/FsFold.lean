/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SignalSession.FsFoldDefs
import LibsignalBinary.Proofs.SpecLemmas.FsFold

/-!
# Pure `FsState` Fold Theorems for `Process.initFsState`

**Checked by Lean.** Public theorem facade for `LibsignalBinary.Proofs.SpecLemmas.FsFold`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.SignalSession

open Arm64
open CryptoVerification.SignalSession (
  NoFiles SameFiles dirsFold filesFold stdioPaths
)

theorem SameFiles.setEntry {a b : FsState} (h : SameFiles a b) (p : FsPath) (e : Option FsEntry) :
    SameFiles (a.setEntry p e) (b.setEntry p e) :=
  CryptoVerification.SignalSession.SameFiles.setEntry h p e

theorem NoFiles.base : NoFiles ({} : FsState) :=
  CryptoVerification.SignalSession.NoFiles.base

/-- The loaded file system is the files fold over the directories fold. -/
theorem initFsState_entries (i : Process.ProcessInputs) (q : FsPath)
    (hq : q ∉ stdioPaths.map normalizePath) :
    (Process.initFsState i).entries q = (filesFold i.files (dirsFold i.dirs {})).entries q :=
  CryptoVerification.SignalSession.initFsState_entries i q hq

theorem SameFiles.filesFold_same {a b : FsState} (h : SameFiles a b)
    (l : List (String × List (BitVec 8))) : SameFiles (filesFold l a) (filesFold l b) :=
  CryptoVerification.SignalSession.SameFiles.filesFold_same h l

end LibsignalBinary.UntrustedSpecs.SignalSession
