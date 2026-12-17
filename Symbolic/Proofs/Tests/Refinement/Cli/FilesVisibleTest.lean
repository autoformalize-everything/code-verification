/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.Statement
import LibsignalBinary.UntrustedSpecs.SignalSession.FsFold

/-!
# Filter Invariance of `filesOf` and `InputsFor` under `FilesVisible`

Proves that filtering an input file list to entries visible under `FilesVisible` leaves `filesOf`
unchanged at every path (`filesOf_filter_visible`), and hence turns any input meeting the first
four conjuncts of `InputsFor` into one meeting `InputsFor` (`inputsFor_filter_visible`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Refinement.Cli

open LibsignalBinary.UntrustedSpecs.SignalSession (initFsState_entries)

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.SignalSession

private def VisibleEntriesEq (a b : Arm64.FsState) : Prop :=
  ∀ q, q ≠ [] → q ∉ stdioPaths.map Arm64.normalizePath → a.entries q = b.entries q

private theorem VisibleEntriesEq.setEntry {a b : Arm64.FsState} (h : VisibleEntriesEq a b)
    (p : Arm64.FsPath) (e : Option Arm64.FsEntry) : VisibleEntriesEq (a.setEntry p e) (b.setEntry p e) := by
  intro q hne hstdio; simp only [Arm64.FsState.setEntry]; split <;> [rfl; exact h q hne hstdio]

private theorem VisibleEntriesEq.foldl_dir {a b : Arm64.FsState} (h : VisibleEntriesEq a b) :
    ∀ (l : List Arm64.FsPath),
      VisibleEntriesEq (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a)
        (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) b)
  | [] => h
  | _ :: xs => (h.setEntry _ _).foldl_dir xs

private theorem VisibleEntriesEq.filesFold_filter :
    ∀ (files : List (String × HwBytes)) {a b : Arm64.FsState}, VisibleEntriesEq a b →
      VisibleEntriesEq
        (filesFold (files.filter fun f =>
          decide (Arm64.normalizePath f.1 ≠ [] ∧ Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath)) a)
        (filesFold files b)
  | [], _, _, h => h
  | (p, bs) :: fs, a, b, h => by
    by_cases hv : Arm64.normalizePath p ≠ [] ∧ Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath
    · simp only [List.filter_cons, decide_eq_true hv, ↓reduceIte]
      exact filesFold_filter fs ((h.foldl_dir _).setEntry _ _)
    · simp only [List.filter_cons, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
      refine filesFold_filter fs ?_
      have hdrop : (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast = [] := by
        by_cases hq : Arm64.normalizePath p = []
        · rw [hq]; rfl
        · by_cases hm : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
          · rw [show stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] from rfl] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h' | h' | h' <;> (rw [h']; rfl)
          · exact False.elim (hv ⟨hq, hm⟩)
      dsimp only [filesFold]
      rw [hdrop]; intro q hne hstdio
      simp only [List.foldl_nil, Arm64.FsState.setFile, Arm64.FsState.setEntry]
      split
      · rename_i heq; exact False.elim (hv (beq_iff_eq.mp heq ▸ ⟨hne, hstdio⟩))
      · exact h q hne hstdio

/-- Filtering `files` to entries whose canonical path is non-empty and not in `stdioPaths`
leaves `filesOf` unchanged at every path. -/
theorem filesOf_filter_visible (files : List (String × HwBytes)) (p : String) :
    filesOf (files.filter fun f =>
      decide (Arm64.normalizePath f.1 ≠ [] ∧ Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath)) p =
      filesOf files p := by
  unfold filesOf fsView; split; · rfl
  rename_i hp
  suffices (Arm64.Process.initFsState
      { files := files.filter fun f =>
          decide (Arm64.normalizePath f.1 ≠ [] ∧ Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath) }).files p =
      (Arm64.Process.initFsState { files := files }).files p by rw [this]
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry]; split; · rfl
  rename_i hemp
  rw [initFsState_entries _ _ hp, initFsState_entries _ _ hp]
  exact VisibleEntriesEq.filesFold_filter files (fun _ _ _ => rfl) (Arm64.normalizePath p)
    (fun hnil => hemp (by rw [hnil]; rfl)) hp

/-- Filtering `i.files` to visible entries (assuming visible entries are loader-admissible)
preserves the first four conjuncts of `InputsFor` and establishes `FilesVisible`. -/
theorem inputsFor_filter_visible (c : CliCall) (d : DirectorySnapshot) (i : Inputs) (h1 : i.argv = c.cmd.argv)
    (h2 : i.dirs = partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => [])) (h3 : i.stdin = c.stdin)
    (h4 : ∀ p, p ∉ stdioPaths → filesOf i.files p = (filesOf c.extra p).or (d p)) (hload : ∀ f ∈ i.files,
      Arm64.normalizePath f.1 ≠ [] →
      Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath →
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧ f.2.length ≤ Arm64.MAX_LFS_FILESIZE) :
    InputsFor c d { i with
      files := i.files.filter fun f =>
        decide (Arm64.normalizePath f.1 ≠ [] ∧ Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath) } :=
  ⟨h1, h2, h3, fun p hp => by rw [filesOf_filter_visible]; exact h4 p hp, fun f hf => by
    obtain ⟨hm, hd⟩ := List.mem_filter.mp hf; obtain ⟨hne, hs⟩ := of_decide_eq_true hd
    exact ⟨hne, hs, hload f hm hne hs⟩⟩

#print axioms filesOf_filter_visible
#print axioms inputsFor_filter_visible

end Symbolic.Proofs.Tests.Refinement.Cli
