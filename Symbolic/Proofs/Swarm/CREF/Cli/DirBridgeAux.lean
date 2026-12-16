/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDir
public import Symbolic.Proofs.LegacyFromInit.Statement
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg

/-!
# `RegularFileList` and `filesOf` Lookup Algebra

Defines `RegularFileList` for CLI directory file lists and reduces `filesOf` lookups on regular
file lists to right-biased folds over normalized paths (`filesOf_eq_optFold`,
`filesOf_append_of_regular`, `mem_of_filesOf_eq_some`), delegating proofs to `Cli.SDet`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.E2E (PEParams)
open CryptoVerification.SignalSession (PqParty PublicBundle bundleDir encodeDir filesOf stdioPaths)

/-- Directory names under which 2-segment files of `encodeDir`, `initDirs`, and `CliCall.extra`
live. -/
@[expose] def topFileDirs : List String :=
  ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

/-- Every file entry is visible (`normalizePath ≠ []`, not in `stdioPaths`), is not one of
`topFileDirs`, and has strict directory prefixes only inside `topFileDirs`. -/
@[expose] def RegularFileList (files : List (String × HwBytes)) : Prop :=
  ∀ f ∈ files, Arm64.normalizePath f.1 ≠ [] ∧
    Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath ∧
    (∀ d ∈ topFileDirs, Arm64.normalizePath f.1 ≠ [d]) ∧
    (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      ∃ d ∈ topFileDirs, pref = [d])

theorem RegularFileList.append {l₁ l₂ : List (String × HwBytes)}
    (h₁ : RegularFileList l₁) (h₂ : RegularFileList l₂) : RegularFileList (l₁ ++ l₂) :=
  SDet.RegularFileList.append h₁ h₂

theorem normalizePath_two {d s : String}
    (hd_sl : '/' ∉ d.toList) (hd_emp : d.isEmpty = false) (hd_dot : (d != ".") = true)
    (hs_sl : '/' ∉ s.toList) (hs_emp : s.isEmpty = false) (hs_dot : (s != ".") = true) :
    Arm64.normalizePath (d ++ "/" ++ s) = [d, s] :=
  SDet.normalizePath_two hd_sl hd_emp hd_dot hs_sl hs_emp hs_dot

theorem toString_nat_seg (n : Nat) :
    '/' ∉ (toString n).toList ∧ '.' ∉ (toString n).toList ∧
      (toString n).isEmpty = false ∧ (toString n != ".") = true :=
  SDet.toString_nat_seg n

theorem normalizePath_dir_nat_suf {d suf : String} (n : Nat)
    (hd_sl : '/' ∉ d.toList) (hd_emp : d.isEmpty = false) (hd_dot : (d != ".") = true)
    (hsuf_sl : '/' ∉ suf.toList) :
    Arm64.normalizePath (d ++ "/" ++ toString n ++ suf) = [d, toString n ++ suf] :=
  SDet.normalizePath_dir_nat_suf n hd_sl hd_emp hd_dot hsuf_sl

theorem regularFile_two {p d s : String} {v : HwBytes}
    (hp : Arm64.normalizePath p = [d, s]) (hd : d ∈ topFileDirs) :
    RegularFileList [(p, v)] :=
  SDet.regularFile_two hp hd

theorem regularFile_two' {p d : String} {v : HwBytes}
    (hlen : (Arm64.normalizePath p).length = 2)
    (hhd : (Arm64.normalizePath p).head? = some d) (hd : d ∈ topFileDirs) :
    RegularFileList [(p, v)] :=
  SDet.regularFile_two' hlen hhd hd

theorem regularFile_root {p : String} {v : HwBytes}
    (hp : Arm64.normalizePath p = [p]) (hne : p ≠ "")
    (hnstd : [p] ∉ stdioPaths.map Arm64.normalizePath) (hnd : p ∉ topFileDirs) :
    RegularFileList [(p, v)] :=
  SDet.regularFile_root hp hne hnstd hnd

theorem regularFileList_encodeDir (W : PEParams) (st : PqParty) :
    RegularFileList (encodeDir W st) :=
  SDet.regularFileList_encodeDir W st

theorem regularFileList_bundle_files (b : PublicBundle) :
    RegularFileList (b.files bundleDir) :=
  SDet.regularFileList_bundle_files b

theorem filesOf_eq_optFold {files : List (String × HwBytes)} (hreg : RegularFileList files)
    (p : String) :
    filesOf files p =
      files.foldl (fun acc f =>
        if Arm64.normalizePath p == Arm64.normalizePath f.1 then some f.2 else acc) none :=
  SDet.filesOf_eq_optFold hreg p

theorem filesOf_append_of_regular {l₁ l₂ : List (String × HwBytes)}
    (h₁ : RegularFileList l₁) (h₂ : RegularFileList l₂) (p : String) :
    filesOf (l₁ ++ l₂) p = (filesOf l₂ p).or (filesOf l₁ p) :=
  SDet.filesOf_append_of_regular h₁ h₂ p

theorem mem_of_filesOf_eq_some {files : List (String × HwBytes)} {p : String} {b : HwBytes}
    (hreg : RegularFileList files) (h : filesOf files p = some b) :
    ∃ f ∈ files, Arm64.normalizePath f.1 = Arm64.normalizePath p ∧ f.2 = b :=
  SDet.mem_of_filesOf_eq_some hreg h

end Symbolic.Swarm.CREF.Cli
