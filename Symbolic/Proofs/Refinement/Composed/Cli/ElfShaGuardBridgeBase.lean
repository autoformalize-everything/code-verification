/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.SDet.Defs -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.EncodeDirInj

/-!
# Base Definitions and Party-Equivalence Helpers for SHA-256 Domain-Guard Transfer

Defines `withShaF`, `ShaAgreesOnInput`, `pqPartyEquiv_of_weakWF`, and `pqPartyEquiv_clearSession`
used by `CompHooks0Guard`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Refinement.Composed.Cli.ElfShaGuardBridgeBase

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PreKeyFields parsePreKey)
open DY.Libsignal.Composed.Refinement.Cli (
  BundleFilesFlat InputsEquiv PqFieldsMatch parseBundleFiles pqInitInputsF
  pqRecvMatchingFieldsModel preKeyOfBody?
)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  PqPartyEquiv pqPartyEquiv_of_filesOf_encodeDir_weak
)
open CryptoGames.HMAC (ShaState)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives
  encodeRecordUnderExtras initiateTapeLen wirePrekey wireWhisper
)
open CryptoVerification.SignalSession (
  Inputs PqParty PqSessionMatches PqxdhPartyInSpecDomain bundleDir encodeDir filesOf pqInitModel
  pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel publicBundleOf
)

/-- Replaces `P.C.F` with `F₀`, leaving all other cryptographic primitives unchanged. -/
@[expose] def withShaF (F₀ : ShaState → HwBytes → ShaState) (P : PEParams) : PEParams :=
  { P with C := { P.C with F := F₀ } }

/-- Per-call SHA-256 agreement guard between `P` and `withShaF F₀ P`. -/
@[expose] def ShaAgreesOnInput (F₀ : ShaState → HwBytes → ShaState)
    (P : PEParams) (i : Inputs) : Prop :=
  let P₀ : PEParams := withShaF F₀ P
  (∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (files : List (String × HwBytes))
      (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none →
    (files = (publicBundleOf b).files bundleDir ∨
      (BundleFilesFlat files ∧ parseBundleFiles (filesOf files) = some (publicBundleOf b))) →
    InputsEquiv i (pqInitInputsF P st files t) →
    pqInitModel X P st b t = pqInitModel X P₀ st b t) ∧
  (∀ (st : PqParty) (m : HwBytes) (coins : List.Vector (BitVec 8) 64),
    PqxdhPartyInSpecDomain P st → m.length < 2 ^ 32 →
    InputsEquiv i (pqSendInputs P st m coins) →
    pqSendModel P st m coins.toList = pqSendModel P₀ st m coins.toList) ∧
  (∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
    InputsEquiv i (pqRecvInputs P st (wireWhisper :: body) rc) →
    pqRecvWhisperModel P st body rc = pqRecvWhisperModel P₀ st body rc) ∧
  (∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (body : HwBytes) (m : PreKeyMessageFields)
      (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → m.inner.length + 2048 < 2 ^ 32 →
    (body = m.bytes ∨ (body.length < 2 ^ 32 ∧ preKeyOfBody? body = some m)) →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    ((∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
      pqRecvPrekeyModel X P st m rc = pqRecvPrekeyModel X P₀ st m rc) ∧
    (∀ x g, st.session = some (x, g) → ¬ PqSessionMatches x g m →
      pqRecvPrekeyModel X P { st with session := none } m rc =
        pqRecvPrekeyModel X P₀ { st with session := none } m rc)) ∧
  (∀ (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes) (body : HwBytes)
      (q : PreKeyFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → body.length < 2 ^ 32 →
    parsePreKey body = some q → PqFieldsMatch x g q →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    pqRecvMatchingFieldsModel P st x g q rc =
      pqRecvMatchingFieldsModel P₀ st x g q rc)

/-- Extracts `PqPartyEquiv st st₀` from `PqxdhPartyInSpecDomain P st` and weak decidable bounds
on `st₀` (no `ReachablePqxdhSession` required on `st₀`). -/
theorem pqPartyEquiv_of_weakWF {P : PEParams} {st st₀ : PqParty}
    (hwf : PqxdhPartyInSpecDomain P st)
    (hwf₀N : PqxdhPartyInSpecDomain P { st₀ with session := none })
    (hsess₀ : ∀ x₀ g₀, st₀.session = some (x₀, g₀) →
      g₀.party = st₀.party ∧ (encodeRecordUnderExtras (fun _ => x₀) g₀).length < 2 ^ 31)
    (hfiles : ∀ p, filesOf (encodeDir P st) p = filesOf (encodeDir P st₀) p) :
    PqPartyEquiv st st₀ :=
  pqPartyEquiv_of_filesOf_encodeDir_weak
    (fun x g h => ⟨(hwf.1 x g h).2.1, (hwf.1 x g h).2.2⟩) hsess₀ hwf.2.2 hwf₀N.2.2 hfiles

theorem pqPartyEquiv_clearSession {st st' : PqParty} (h : PqPartyEquiv st st') :
    PqPartyEquiv { st with session := none } { st' with session := none } :=
  { h with session_rel := .none }

end Symbolic.Proofs.Refinement.Composed.Cli.ElfShaGuardBridgeBase
