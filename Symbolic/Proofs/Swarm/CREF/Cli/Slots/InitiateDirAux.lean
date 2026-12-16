/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDefs
import LibsignalBinary.UntrustedSpecs.Cli.AddressParams
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux

/-!
# Path Sets and `filesOf` Fold Lemmas for Alice's `init` Directory

Characterizes Alice's persistent `init` file paths and lifts `RegularFileList` `filesOf`
identities (`filesOf_eq_optFold`, `filesOf_append_of_alicePaths`) onto `AlicePathList`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.E2E CryptoVerification.SignalSession

/-- Persistent paths of Alice's directory (`commonFiles` and optional session file). -/
@[expose] def aliceKeepPaths : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile, identityFile bobUuid, sessionFile ⟨bobUuid, 1⟩]

/-- Every file entry in `files` uses one of Alice's persistent canonical directory paths. -/
@[expose] def AlicePathList (files : List (String × HwBytes)) : Prop :=
  ∀ f ∈ files, f.1 ∈ aliceKeepPaths

theorem normalizePath_sessionFile_bob1 :
    Arm64.normalizePath (sessionFile ⟨bobUuid, 1⟩) = ["sessions", bobUuid ++ "." ++ toString 1] :=
  Symbolic.Swarm.CREF.Cli.normalizePath_sessionFile_of_valid
    (Symbolic.Swarm.CREF.Cli.validCliAddress_addrOfParty
      LibsignalBinary.UntrustedSpecs.Cli.validAddressPair_partyAddress .B)

private theorem alicePathList_regular {files : List (String × HwBytes)} (hal : AlicePathList files) :
    Symbolic.Swarm.CREF.Cli.RegularFileList files := by
  intro f hf
  have hs := hal f hf
  simp only [aliceKeepPaths, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h
  case inr.inr.inr.inr =>
    exact Symbolic.Swarm.CREF.Cli.regularFile_two (v := f.2)
      normalizePath_sessionFile_bob1 (by decide) f (List.mem_singleton.mpr (Prod.ext h rfl))
  all_goals rw [h]; exact ⟨by decide, by decide, by decide, by decide⟩

theorem foldl_false_eq_none (files : List (String × HwBytes)) (p : String)
    (hall : ∀ f ∈ files, SamePath p f.1 = false) :
    files.foldl (fun acc f => if SamePath p f.1 then some f.2 else acc) none = none := by
  induction files with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.foldl_cons, hall f (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem filesOf_eq_optFold {files : List (String × HwBytes)} (hal : AlicePathList files)
    (p : String) :
    filesOf files p = files.foldl (fun acc f => if SamePath p f.1 then some f.2 else acc) none :=
  Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold (alicePathList_regular hal) p

theorem filesOf_append_of_alicePaths {l₁ l₂ : List (String × HwBytes)}
    (h₁ : AlicePathList l₁) (h₂ : AlicePathList l₂) (p : String) :
    filesOf (l₁ ++ l₂) p = (filesOf l₂ p).or (filesOf l₁ p) :=
  Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular (alicePathList_regular h₁)
    (alicePathList_regular h₂) p

theorem sessionPathOf_alice_eq (r : ProtocolSetup) :
    sessionPathOf r r.alice = sessionFile ⟨bobUuid, 1⟩ := by
  simp [sessionPathOf, peerOf, peerNameOf]

theorem alicePathList_commonFiles (interp : ExternInterpretation) (r : ProtocolSetup) :
    AlicePathList (commonFiles interp r r.alice) := by
  intro f hf; unfold commonFiles at hf
  simp only [peerNameOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [aliceKeepPaths]

theorem pqInitInputs_files_eq (P : PEParams) (st : PqParty) (bE : PreKeyBundleFields)
    (tVec : List.Vector (BitVec 8) initiateTapeLen) :
    (pqInitInputs P st bE tVec).files =
      encodeDir P st ++ ((publicBundleOf bE).files bundleDir ++ [(coinsFile, tVec.toList)]) := by
  simp [pqInitInputs, pqInputs, List.append_assoc]

end Symbolic.Swarm.CREF.Cli.Slots
