/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates

/-!
# Flat-Bundle `init` Separation and Extraction

Proves disjointness of flat-bundle `pqInitInputsF` from `send`/`recv` inputs and extracts the
parsed public bundle, coin tape, and `encodeDir` snapshot under `InputsEquiv`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli.SDet

open DY.Libsignal (HwBytes)
open CryptoVerification.E2E (PreKeyBundleFields PEParams initiateTapeLen)
open CryptoVerification.SignalSession

theorem regularFileList_of_bundleFilesFlat {files : List (String × HwBytes)}
    (hflat : BundleFilesFlat files) : RegularFileList files := fun f hf => by
  obtain ⟨⟨_, hnorm⟩, _⟩ := hflat f hf
  exact regularFile_two hnorm (by decide) f (List.mem_singleton.mpr rfl)

theorem regularFileList_pqInitInputsF (P : PEParams) (st : PqParty)
    {files : List (String × HwBytes)} (hflat : BundleFilesFlat files)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    RegularFileList (pqInitInputsF P st files t).files :=
  ((regularFileList_encodeDir P st).append (regularFileList_of_bundleFilesFlat hflat)).append
    (regularFileList_coins t.toList)

theorem pqSendInputs_pqInitInputsF_false {P : PEParams} {st₀ st₁ : PqParty}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    {files₁ : List (String × HwBytes)} {t₁ : List.Vector (BitVec 8) initiateTapeLen}
    (h : InputsEquiv (pqSendInputs P st₀ m₀ r₀) (pqInitInputsF P st₁ files₁ t₁)) : False := by
  have h0 : (some "send" : Option String) = some "init" := congrArg List.head? h.1; revert h0; decide

theorem pqRecvInputs_pqInitInputsF_false {P : PEParams} {st₀ st₁ : PqParty}
    {c₀ : HwBytes} {rc₀ : BitVec 256}
    {files₁ : List (String × HwBytes)} {t₁ : List.Vector (BitVec 8) initiateTapeLen}
    (h : InputsEquiv (pqRecvInputs P st₀ c₀ rc₀) (pqInitInputsF P st₁ files₁ t₁)) : False := by
  have h0 : (some "recv" : Option String) = some "init" := congrArg List.head? h.1; revert h0; decide

private theorem filesOf_flat_eq_none {files : List (String × HwBytes)}
    (hflat : BundleFilesFlat files) {p : String}
    (hp : (Arm64.normalizePath p).head? ≠ some "bundle") : filesOf files p = none :=
  filesOf_eq_none_of_forall_ne (regularFileList_of_bundleFilesFlat hflat) fun f hf he => by
    obtain ⟨⟨_, hnorm⟩, _⟩ := hflat f hf; exact hp (by rw [← he, hnorm]; rfl)

private theorem pqInitInputsF_at_bundle (P : PEParams) (st : PqParty)
    {files : List (String × HwBytes)} (hflat : BundleFilesFlat files)
    (t : List.Vector (BitVec 8) initiateTapeLen) {p : String}
    (hpb : (Arm64.normalizePath p).head? = some "bundle")
    (hpc : Arm64.normalizePath p ≠ ["coins"]) :
    filesOf (pqInitInputsF P st files t).files p = filesOf files p := by
  change filesOf (encodeDir P st ++ files ++ [(coinsFile, t.toList)]) p = _
  rw [filesOf_append_of_regular
      ((regularFileList_encodeDir P st).append (regularFileList_of_bundleFilesFlat hflat))
      (regularFileList_coins t.toList),
    filesOf_coins_eq_none t.toList hpc, Option.none_or,
    filesOf_append_of_regular (regularFileList_encodeDir P st)
      (regularFileList_of_bundleFilesFlat hflat),
    filesOf_encodeDir_eq_none_of_bundle P st hpb, Option.or_none]

theorem pqInitInputs_pqInitInputsF_extract {P : PEParams} {st₀ st₁ : PqParty}
    {b₀ : PreKeyBundleFields} {files₁ : List (String × HwBytes)}
    {t₀ t₁ : List.Vector (BitVec 8) initiateTapeLen}
    (hflat₁ : BundleFilesFlat files₁)
    (h : InputsEquiv (pqInitInputs P st₀ b₀ t₀) (pqInitInputsF P st₁ files₁ t₁)) :
    parseBundleFiles (filesOf files₁) = some (publicBundleOf b₀) ∧
      t₀ = t₁ ∧ ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st₁) p := by
  have hfiles := h.2.2.2
  have hflat₀ := bundleFilesFlat_publicBundleOf b₀
  have hreg₀ := (regularFileList_encodeDir P st₀).append (regularFileList_of_bundleFilesFlat hflat₀)
  have hreg₁ := (regularFileList_encodeDir P st₁).append (regularFileList_of_bundleFilesFlat hflat₁)
  have ht : t₀ = t₁ := by
    have hc := hfiles coinsFile
    change filesOf (_ ++ [(coinsFile, t₀.toList)]) _ = filesOf (_ ++ [(coinsFile, t₁.toList)]) _ at hc
    rw [filesOf_append_coins_self hreg₀, filesOf_append_coins_self hreg₁] at hc
    exact Subtype.ext (Option.some.inj hc)
  have hfive : ∀ {p : String}, (Arm64.normalizePath p).head? = some "bundle" →
      Arm64.normalizePath p ≠ ["coins"] →
      filesOf ((publicBundleOf b₀).files bundleDir) p = filesOf files₁ p := fun hpb hpc => by
    rw [← pqInitInputsF_at_bundle P st₀ hflat₀ t₀ hpb hpc,
      ← pqInitInputsF_at_bundle P st₁ hflat₁ t₁ hpb hpc]; exact hfiles _
  have hpb : parseBundleFiles (filesOf files₁) = some (publicBundleOf b₀) := by
    have heq : parseBundleFiles (filesOf ((publicBundleOf b₀).files bundleDir)) =
        parseBundleFiles (filesOf files₁) := by
      unfold parseBundleFiles; dsimp only
      rw [hfive (by decide) (by decide), hfive (by decide) (by decide),
        hfive (by decide) (by decide), hfive (by decide) (by decide),
        hfive (by decide) (by decide)]
    exact heq.symm.trans (parseBundleFiles_publicBundleOf b₀)
  refine ⟨hpb, ht, fun p => ?_⟩
  by_cases hpc : Arm64.normalizePath p = ["coins"]
  · rw [filesOf_encodeDir_eq_none_of_coins P st₀ hpc, filesOf_encodeDir_eq_none_of_coins P st₁ hpc]
  · by_cases hpb' : (Arm64.normalizePath p).head? = some "bundle"
    · rw [filesOf_encodeDir_eq_none_of_bundle P st₀ hpb', filesOf_encodeDir_eq_none_of_bundle P st₁ hpb']
    · have hp := hfiles p
      change filesOf (encodeDir P st₀ ++ (publicBundleOf b₀).files bundleDir ++ [(coinsFile, t₀.toList)]) p =
             filesOf (encodeDir P st₁ ++ files₁ ++ [(coinsFile, t₁.toList)]) p at hp
      rw [filesOf_append_of_regular hreg₀ (regularFileList_coins t₀.toList),
        filesOf_append_of_regular hreg₁ (regularFileList_coins t₁.toList),
        filesOf_coins_eq_none t₀.toList hpc, filesOf_coins_eq_none t₁.toList hpc,
        Option.none_or, Option.none_or,
        filesOf_append_of_regular (regularFileList_encodeDir P st₀) (regularFileList_of_bundleFilesFlat hflat₀),
        filesOf_append_of_regular (regularFileList_encodeDir P st₁) (regularFileList_of_bundleFilesFlat hflat₁),
        filesOf_flat_eq_none hflat₀ hpb', filesOf_flat_eq_none hflat₁ hpb',
        Option.none_or, Option.none_or] at hp
      exact hp

end DY.Libsignal.Composed.Refinement.Cli.SDet
