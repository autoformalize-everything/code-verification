/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs
public import LibsignalBinary.UntrustedSpecs.SignalSession.FsFoldDefs
import LibsignalBinary.Proofs.SignalSession.NonVacuity
import LibsignalBinary.Proofs.SignalSession.PqModelRun
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run

/-!
# PQXDH Session Model, Cap, Keygen, & Run Theorems

**Checked by Lean.** Public theorem facade for `PqModelRun`, `NonVacuity`, `PqSessionCap`,
`KeygenBundleEquiv`, and `SpecLemmas.SignalSession.Run`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.SignalSession

open Arm64 (FsState)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields ReachablePqxdhSession RecordExtras
  UnreachedPqxdhPrimitives encodeRecordUnderExtras keyPairOf
)
open CryptoVerification.SignalSession (
  Address CliSpecPqxdh LoadablePath NoFiles PqParty PqxdhPartyInSpecDomain SameFiles baseKeysFile
  dirsFold emptyParty encodeDir encodePublicDir fileCapBytes filesOf keygenTapeLen pqKeygenModel
  pqModelRun pqRecvInputs publicBundleOf textBytes
)

/-! ## Non-Vacuity & Model Run -/

/-- The empty party is in `CliSpecPqxdh`'s domain, for every `W`. -/
theorem wfPq_emptyParty_uncond (W : PEParams) : PqxdhPartyInSpecDomain W emptyParty :=
  CryptoVerification.SignalSession.wfPq_emptyParty_uncond W

/-- Satisfiability of `CliSpecPqxdh` for every `(X : UnreachedPqxdhPrimitives) (W : PEParams)`. -/
theorem cliSpecPq_pqModelRun (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    CliSpecPqxdh (pqModelRun X W) X W :=
  CryptoVerification.SignalSession.cliSpecPq_pqModelRun X W

/-! ## Session-Record & Directory Byte Caps (`PqSessionCap`) -/

/-- Every `ReachablePqxdhSessionWithAddrs` record encodes to at most `fileCapBytes` bytes. -/
theorem reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes
    {W : PEParams} {addrsAB addrsBA : Option Bytes}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState Bytes}
    (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes :=
  LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes hR

/-- Every `ReachablePqxdhSession` record encodes to at most `fileCapBytes` bytes. -/
theorem reachPq_encodeRecordX_length_le_fileCapBytes {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g : GhostState Bytes} (hR : ReachablePqxdhSession W me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes :=
  LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.reachPq_encodeRecordX_length_le_fileCapBytes hR

/-- Every non-`.base-keys` file in `encodeDirWithAddrs W myAddr peerAddr st` has length
`≤ fileCapBytes`, given `(textBytes myAddr.text).length ≤ fileCapBytes` and session reachability
under arbitrary `(addrsAB, addrsBA)`. -/
theorem encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen (W : PEParams)
    (myAddr peerAddr : Address) (ht : (textBytes myAddr.text).length ≤ fileCapBytes)
    (addrsAB addrsBA : Option Bytes) (st : PqParty)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSessionWithAddrs W addrsAB addrsBA st.me x g₀ ∧ g₀.session = g.session) :
    ∀ f ∈ encodeDirWithAddrs W myAddr peerAddr st,
      (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes :=
  LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
    W myAddr peerAddr ht addrsAB addrsBA st hsess

/-- Every non-`.base-keys` file in `encodeDir W st` has length `≤ fileCapBytes`, provided any
stored session in `st` agrees on `.session` with a `ReachablePqxdhSession`. -/
theorem encodeDir_nonBaseKeys_length_le_fileCapBytes (W : PEParams)
    (st : PqParty)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSession W st.me x g₀ ∧ g₀.session = g.session) :
    ∀ f ∈ encodeDir W st,
      (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes :=
  LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDir_nonBaseKeys_length_le_fileCapBytes
    W st hsess

/-! ## Keygen Bundle Equivalence (`KeygenBundleEquiv`) -/

/-- Selecting the signed pre-key (`1`), any published Kyber pre-key (`1` = last-resort or
`2..n+1` = one-time), and an optional one-time X25519 pre-key (`1..n`) from `public/` yields the
exact byte contents of `(publicBundleOf b).files "bundle"`. -/
theorem keygen_public_bundle_eq_publicBundleOf
    (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (useOtKyber : Option (Fin n)) (useOpk : Option (Fin n)) :
    let (st, pub) := pqKeygenModel W xeddsaSign P n t
    let fs := filesOf (encodePublicDir pub)
    let kpkPath := match useOtKyber with
      | none   => "public/last-resort-kyber-pre-keys/1"
      | some j => s!"public/one-time-kyber-pre-keys/{j.val + 2}"
    let assembled : List (String × List (BitVec 8)) :=
      [("bundle/identity-key",    (fs "public/identity-key").getD []),
       ("bundle/registration-id", (fs "public/registration-id").getD []),
       ("bundle/signed-pre-key",  (fs "public/signed-pre-keys/1").getD []),
       ("bundle/kyber-pre-key",   (fs kpkPath).getD [])] ++
      match useOpk with
      | none   => []
      | some j => [("bundle/one-time-pre-key", (fs s!"public/one-time-pre-keys/{j.val + 1}").getD [])]
    ∃ b : PreKeyBundleFields,
      filesOf assembled = filesOf ((publicBundleOf b).files "bundle") ∧
      b.idPub = (keyPairOf W.C st.me.idPriv).publicKey.bytes ∧
      b.regId = st.me.regId ∧
      b.spkId = 1#32 ∧
      (∃ spk, st.signed = [(1#32, spk)] ∧
        b.spkPub = (keyPairOf W.C spk.priv).publicKey.bytes ∧
        b.spkSig = spk.sig) ∧
      (match useOtKyber with
        | none => ∃ klr, st.kyberLastResort = [(1#32, klr, [])] ∧
            b.kpkId = 1#32 ∧ b.kpkPub = klr.pub ∧ b.kpkSig = klr.sig
        | some j => ∃ kot, st.kyberOneTime[j.val]? = some (BitVec.ofNat 32 (j.val + 2), some kot) ∧
            b.kpkId = BitVec.ofNat 32 (j.val + 2) ∧ b.kpkPub = kot.pub ∧ b.kpkSig = kot.sig) ∧
      (match useOpk with
        | none => b.opk = none
        | some j => ∃ opkSk, st.oneTime[j.val]? = some (BitVec.ofNat 32 (j.val + 1), some opkSk) ∧
            b.opk = some (BitVec.ofNat 32 (j.val + 1), (keyPairOf W.C opkSk).publicKey.bytes)) :=
  LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv.keygen_public_bundle_eq_publicBundleOf
    W xeddsaSign P n hn t useOtKyber useOpk

/-- `pqKeygenModel` produces a party state in `PqxdhPartyInSpecDomain W`. -/
theorem pqKeygenModel_inSpecDomain
    (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    PqxdhPartyInSpecDomain W (pqKeygenModel W xeddsaSign P n t).1 :=
  LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv.pqKeygenModel_inSpecDomain
    W xeddsaSign P n hn t

/-! ## CLI Run & Directory Path Lemmas (`SpecLemmas.SignalSession.Run`) -/

theorem count_dot_toString (n : Nat) : (toString n).toList.count '.' = 0 :=
  CryptoVerification.SignalSession.count_dot_toString n

/-- All directory and file paths of `pqRecvInputs` satisfy `LoadablePath`. -/
theorem loadable_pqRecvInputs (W : PEParams) (st : PqParty) (c : List (BitVec 8))
    (rc : BitVec 256) :
    (∀ d ∈ (pqRecvInputs W st c rc).dirs, LoadablePath d) ∧
    (∀ f ∈ (pqRecvInputs W st c rc).files, LoadablePath f.1) :=
  CryptoVerification.SignalSession.loadable_pqRecvInputs W st c rc

theorem NoFiles.sameFiles {a b : FsState} (ha : NoFiles a) (hb : NoFiles b) : SameFiles a b :=
  CryptoVerification.SignalSession.NoFiles.sameFiles ha hb

theorem NoFiles.dirsFold_none (dirs : List String) : NoFiles (dirsFold dirs {}) :=
  CryptoVerification.SignalSession.NoFiles.dirsFold_none dirs

end LibsignalBinary.UntrustedSpecs.SignalSession
