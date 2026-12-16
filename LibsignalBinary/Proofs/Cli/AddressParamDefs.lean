/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.SyscallFsDefs -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd.Proofs.Pure.Memrchr -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.UntrustedSpecs.Cli.AddressParamsDefs
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity -- proof-setup: allow-public-import

/-!
# Address-Parametric PQXDH CLI Models, `ValidCliAddress` Algebra, & `CliExtendedDirReadEquiv` (`OA-1a`)

Pure-Lean (zero `GeneratedLean`, zero `CliElf`, zero `Specifications/` edits) address-parametric
foundation lifting `LibsignalBinary/Proofs/Cli/` from hardcoded `partyAddress .A / .B` (`aliceUuid.1`
/ `bobUuid.1`) to arbitrary valid ACI protocol address pairs (`ValidAddressPair aA aB`, closing
`nsb-syn-26`):

1. **Address validity & canonical serialization:** `isLowerHexChar`, `isAciUuid`,
   `ValidCliAddress`, `ValidAddressPair`, `addrOfParty`, `parseUuidBytes`, `serializeAddress`,
   `serializeAddresses` (rfl-aligned with `Symbolic/Specifications/Refinement/CliAddresses.lean`).
2. **Address-parametric PQXDH & CLI directory models:** `serializedAddressesFor`,
   `pqxdhSessionParamsFor`, `recvPrekeyStateFor`, `ReachablePqxdhSessionFor`, `encodeDirFor`,
   `pqInputsFor`, `pq{Init,InitFRaw,Send,Recv}InputsFor`, `pqxdhExpectedOutcomeFor`,
   `OutcomeMatchesModelExceptPathFor`, `pq{Init,Send,RecvWhisper,RecvPrekey,RecvMatchingPm}ModelFor`,
   `NoMatchSessionFilePureFor`, `PqxdhPartyInSpecDomainFor`, and `pqKeygenExpectedOutcomeFor`, each
   reducing definitionally or via 1–4-line corollaries to the frozen `Specifications/` definitions
   at `(partyAddress .A, partyAddress .B)`.
3. **General `ValidCliAddress` proofs:** replaces `MainBridge2`'s 33 `partyAddress_{A,B}_text`
   `decide` lemmas for all `16^32 × 127` valid addresses (`ValidComp`, `PrintableAsciiArg`,
   `ArgvFitsInitialStack`, `LoadablePath`, `utf8`/`textBytes`/`bytesOfString`/`cStringOfBytes`,
   exact `uuidTryParse`, exact & injective `serviceIdParse`, `serializedAddressesFor =
   some (serializeAddresses _ _)`, `findLastByte = some 36`, and `1..=127` decimal parsing).
4. **Extended `DirReadEquiv` & address-parametric whole-process contracts:** `CliExtendedInputsFor`,
   `CliDirReadEquivOn`, `CliExtendedDirReadEquiv` (covering all bounded `init`/`send`/`recv` inputs
   with `bundleDir = "bundle"` and subsuming `CliSpecDirReadEquiv`),
   `CliSpecPqxdhKeygenForOrExcusedAbort`, `CliSpecPqxdhForOrExcusedAbort`, and
   `CliSpecPqxdhNoMatchForOrExcusedAbort`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.AddressParamDefs

open Arm64 (FsPath NAME_MAX hasDotDot hasLeadingSlash normalizePath)
open Arm64.Process (bytesOfString initFsState)
open AtomSep (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey MessageType Params SessionState SignalMessage initializeRecipientSession
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields ReachablePqxdhSession RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput djbKey encStateUnderExtras
  encodeRecordUnderExtras firstMessageBody initiateState initiateTapeLen keyPairOf lenField
  modelPrims ofU8 partyIdentityKey pqxdhSessionParams pqxdhSpqrSession recvPrekeyState
  responderRecordExtras serializedPartyAddresses wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (
  UuidParser addrBytes decodeHex decodeHex32 hexNibble hyphen hyphenatedLength kindByte
  parseHyphenated pniPrefix pniPrefix_word serviceIdParse tryParseHyphenated utf8 uuidTryParse
)
open CryptoVerification.SignalSession (
  Address ArgvFitsInitialStack CliPqxdhInputs CliRun
  CliSpecPqxdhKeygenOrExcusedAbort Cmd FsReadEquiv Inputs InputsFsValid KeygenPublicDir
  LoadablePath Outcome OutcomeDirReadEquiv OutcomeMatchesModelExceptPath OutcomeOrExcusedAbort
  PqParty PqSessionMatches PqxdhPartyInSpecDomain PrintableAsciiArg PublicBundle addressFile
  baseKeysBytes baseKeysFile bundleDir cliProcessInputs coinsFile encodeDir encodeKeygenOutFor
  fileCapBytes filesOf identityFile identityKeyPairFile keygenTapeLen kyberRecordBytes
  lastResortKyberPreKeyFile le32 markKyberUsed maxPlaintextBytes observe oneTimeKyberPreKeyFile
  oneTimePreKeyFile oneTimeRecordBytes partyAddress partyDirs pqInitInputs pqInitModel pqInputs
  pqKeygenExpectedOutcome pqKeygenInputs pqKeygenInputsFor pqKeygenModel pqRecvInputs
  pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome
  pqxdhSessionDecryptModel preKeysNamedBy publicBundleOf registrationIdFile removeOpk sessionFile
  signedPreKeyFile signedRecordBytes stdinCapBytes textBytes
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open VerifiedLibraries.RustStd.Pure (
  findLastByte findLastByteUpTo findLastByteUpTo_step_block findLastByteUpTo_succ_eq
)

/-! ## 1. `ValidCliAddress`, `ValidAddressPair`, & Canonical Binary Address Serialization -/

export LibsignalBinary.UntrustedSpecs.Cli (
  isLowerHexChar isAciUuid ValidCliAddress ValidAddressPair addrOfParty
  lowerHexVal parseUuidPairs parseUuidBytes serializeAddress serializeAddresses
  serializedAddressesFor pqxdhSessionParamsFor recvPrekeyStateFor
  ReachablePqxdhSessionFor encodeDirFor pqInputsFor pqInitInputsFor
  pqInitInputsFRawFor pqSendInputsFor pqRecvInputsFor pqxdhExpectedOutcomeFor
  OutcomeMatchesModelExceptPathFor pqInitModelFor pqSendModelFor
  pqxdhSessionDecryptModelFor pqRecvWhisperModelFor pqRecvPrekeyModelFor
  pqRecvMatchingPmModelFor NoMatchSessionFilePureFor PqxdhPartyInSpecDomainFor
  pqKeygenExpectedOutcomeFor CliSpecPqxdhKeygenForOrExcusedAbort
)

namespace ReachablePqxdhSessionFor
export LibsignalBinary.UntrustedSpecs.Cli.ReachablePqxdhSessionFor (
  initiate recvPrekey send recv
)
end ReachablePqxdhSessionFor

theorem validCliAddress_partyAddress (P : Party) : ValidCliAddress (partyAddress P) := by
  cases P <;> exact ⟨by decide, by decide, by decide⟩

theorem validAddressPair_partyAddress :
    ValidAddressPair (partyAddress .A) (partyAddress .B) :=
  ⟨validCliAddress_partyAddress .A, validCliAddress_partyAddress .B, by decide⟩

theorem addrOfParty_partyAddress (P : Party) :
    addrOfParty (partyAddress .A) (partyAddress .B) P = partyAddress P := by
  cases P <;> rfl

/-! ## 2. Address-Parametric PQXDH Session & CLI Directory Models -/

theorem serializedAddressesFor_partyAddress (uuidParse : UuidParser) (P Q : Party) :
    serializedAddressesFor uuidParse (partyAddress P) (partyAddress Q) =
      serializedPartyAddresses uuidParse P Q :=
  rfl

theorem pqxdhSessionParamsFor_partyAddress (W : PEParams) :
    pqxdhSessionParamsFor W (partyAddress .A) (partyAddress .B) = pqxdhSessionParams W :=
  rfl

theorem recvPrekeyStateFor_partyAddress (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (P : Party) (me : LocalIdentity) (k : ResponderPreKeySecrets) (m : PreKeyMessageFields)
    (rc : BitVec 256) :
    recvPrekeyStateFor X W (partyAddress .A) (partyAddress .B) P me k m rc =
      recvPrekeyState X W P me k m rc :=
  rfl

theorem reachablePqxdhSessionFor_partyAddress_iff {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g : GhostState (List (BitVec 8))} :
    ReachablePqxdhSessionFor W (partyAddress .A) (partyAddress .B) me x g ↔
      ReachablePqxdhSession W me x g := by
  constructor
  · intro h
    induction h with
    | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
    | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
    | send m r _ hlen ih => exact .send m r ih hlen
    | recv _ hlen hrec ih => exact .recv ih hlen hrec
  · intro h
    induction h with
    | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
    | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
    | send m r _ hlen ih => exact .send m r ih hlen
    | recv _ hlen hrec ih => exact .recv ih hlen hrec

theorem encodeDirFor_partyAddress (W : PEParams) (st : PqParty) :
    encodeDirFor W (partyAddress .A) (partyAddress .B) st = encodeDir W st := by
  unfold encodeDirFor encodeDir
  cases st.party <;> rfl

theorem pqInputsFor_partyAddress (W : PEParams) (st : PqParty) (cmd : Cmd)
    (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8)) :
    pqInputsFor W (partyAddress .A) (partyAddress .B) st cmd extra coins stdin =
      pqInputs W st cmd extra coins stdin := by
  unfold pqInputsFor pqInputs
  rw [encodeDirFor_partyAddress]
  rfl

theorem pqInitInputsFor_partyAddress (W : PEParams) (st : PqParty)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    pqInitInputsFor W (partyAddress .A) (partyAddress .B) st b t = pqInitInputs W st b t := by
  unfold pqInitInputsFor pqInitInputs
  rw [addrOfParty_partyAddress, pqInputsFor_partyAddress]

theorem pqSendInputsFor_partyAddress (W : PEParams) (st : PqParty)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) :
    pqSendInputsFor W (partyAddress .A) (partyAddress .B) st m r = pqSendInputs W st m r := by
  unfold pqSendInputsFor pqSendInputs
  rw [addrOfParty_partyAddress, pqInputsFor_partyAddress]

theorem pqRecvInputsFor_partyAddress (W : PEParams) (st : PqParty)
    (c : List (BitVec 8)) (rc : BitVec 256) :
    pqRecvInputsFor W (partyAddress .A) (partyAddress .B) st c rc = pqRecvInputs W st c rc := by
  unfold pqRecvInputsFor pqRecvInputs
  rw [addrOfParty_partyAddress, pqInputsFor_partyAddress]

theorem pqxdhExpectedOutcomeFor_partyAddress (W : PEParams) (i : Inputs)
    (r : Option (Option (PqParty × List (BitVec 8)))) :
    pqxdhExpectedOutcomeFor W (partyAddress .A) (partyAddress .B) i r =
      pqxdhExpectedOutcome W i r := by
  unfold pqxdhExpectedOutcomeFor pqxdhExpectedOutcome
  rcases r with _ | _ | ⟨st', out⟩ <;> simp [encodeDirFor_partyAddress]

theorem outcomeMatchesModelExceptPathFor_partyAddress (W : PEParams) (i : Inputs) (p : String)
    (r : Option (Option (PqParty × List (BitVec 8)))) (o : Outcome) :
    OutcomeMatchesModelExceptPathFor W (partyAddress .A) (partyAddress .B) i p r o ↔
      OutcomeMatchesModelExceptPath W i p r o := by
  unfold OutcomeMatchesModelExceptPathFor OutcomeMatchesModelExceptPath
  rw [pqxdhExpectedOutcomeFor_partyAddress]
  exact Iff.rfl

theorem pqInitModelFor_eq (X : UnreachedPqxdhPrimitives) (W : PEParams) (st : PqParty)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    pqInitModelFor X W st b t = pqInitModel X W st b t :=
  rfl

theorem pqSendModelFor_partyAddress (W : PEParams) (st : PqParty) (m r : List (BitVec 8)) :
    pqSendModelFor W (partyAddress .A) (partyAddress .B) st m r = pqSendModel W st m r :=
  rfl

theorem pqxdhSessionDecryptModelFor_partyAddress (W : PEParams) (st : PqParty) (x : RecordExtras)
    (g : GhostState (List (BitVec 8))) (msg : SignalMessage) (ty : MessageType) (rc : BitVec 256) :
    pqxdhSessionDecryptModelFor W (partyAddress .A) (partyAddress .B) st x g msg ty rc =
      pqxdhSessionDecryptModel W st x g msg ty rc :=
  rfl

theorem pqRecvWhisperModelFor_partyAddress (W : PEParams) (st : PqParty) (c : List (BitVec 8))
    (rc : BitVec 256) :
    pqRecvWhisperModelFor W (partyAddress .A) (partyAddress .B) st c rc =
      pqRecvWhisperModel W st c rc :=
  rfl

theorem pqRecvPrekeyModelFor_partyAddress (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (st : PqParty) (m : PreKeyMessageFields) (rc : BitVec 256) :
    pqRecvPrekeyModelFor X W (partyAddress .A) (partyAddress .B) st m rc =
      pqRecvPrekeyModel X W st m rc :=
  rfl

theorem pqxdhPartyInSpecDomainFor_partyAddress_iff {W : PEParams} {st : PqParty} :
    PqxdhPartyInSpecDomainFor W (partyAddress .A) (partyAddress .B) st ↔
      PqxdhPartyInSpecDomain W st := by
  unfold PqxdhPartyInSpecDomainFor PqxdhPartyInSpecDomain
  rw [encodeDirFor_partyAddress]
  simp only [reachablePqxdhSessionFor_partyAddress_iff]

theorem pqKeygenExpectedOutcomeFor_partyAddress (W : PEParams) (P : Party) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    pqKeygenExpectedOutcomeFor W P (partyAddress P) n t = pqKeygenExpectedOutcome W P n t :=
  rfl

/-! ## 3. General `ValidCliAddress` Proofs (Replacing `partyAddress_{A,B}_text` `decide` Lemmas) -/

private theorem char_eq_of_toNat {c d : Char} (h : c.toNat = d.toNat) : c = d :=
  Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))

theorem isLowerHexChar_cases {c : Char} (h : isLowerHexChar c = true) :
    c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨ c = '4' ∨ c = '5' ∨ c = '6' ∨ c = '7' ∨
    c = '8' ∨ c = '9' ∨ c = 'a' ∨ c = 'b' ∨ c = 'c' ∨ c = 'd' ∨ c = 'e' ∨ c = 'f' := by
  unfold isLowerHexChar at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) := h
  have hc : c.toNat = 48 ∨ c.toNat = 49 ∨ c.toNat = 50 ∨ c.toNat = 51 ∨ c.toNat = 52 ∨
      c.toNat = 53 ∨ c.toNat = 54 ∨ c.toNat = 55 ∨ c.toNat = 56 ∨ c.toNat = 57 ∨
      c.toNat = 97 ∨ c.toNat = 98 ∨ c.toNat = 99 ∨ c.toNat = 100 ∨ c.toNat = 101 ∨
      c.toNat = 102 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | ha | hb | hc' | hd | he | hf
  · exact Or.inl (char_eq_of_toNat h0)
  · exact Or.inr (Or.inl (char_eq_of_toNat h1))
  · exact Or.inr (Or.inr (Or.inl (char_eq_of_toNat h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat h5))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat h6)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat h7))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat h8)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat h9))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat ha)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat hb))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat hc')))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat hd))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (char_eq_of_toNat he)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (char_eq_of_toNat hf)))))))))))))))

theorem isLowerHexChar_props {c : Char} (h : isLowerHexChar c = true) :
    0 < c.toNat ∧ c.toNat < 128 ∧ c ≠ '/' ∧ c ≠ '.' ∧ c ≠ '-' ∧ c ≠ 'P' ∧
    lowerHexVal c < 16 := by
  rcases isLowerHexChar_cases h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem hexNibble_of_isLowerHexChar {c : Char} (h : isLowerHexChar c = true) :
    hexNibble (BitVec.ofNat 8 c.toNat) = some (BitVec.ofNat 8 (lowerHexVal c)) := by
  rcases isLowerHexChar_cases h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem lowerHexVal_inj {c₁ c₂ : Char} (h₁ : isLowerHexChar c₁ = true)
    (h₂ : isLowerHexChar c₂ = true) (heq : lowerHexVal c₁ = lowerHexVal c₂) : c₁ = c₂ := by
  rcases isLowerHexChar_cases h₁ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases isLowerHexChar_cases h₂ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | (simp [lowerHexVal] at heq)

theorem isAciUuid_length {s : String} (h : isAciUuid s = true) : s.toList.length = 36 := by
  unfold isAciUuid at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem isAciUuid_str_length {s : String} (h : isAciUuid s = true) : s.length = 36 := by
  rw [← String.length_toList, isAciUuid_length h]

theorem isAciUuid_at {s : String} (h : isAciUuid s = true) {i : Nat} (hi : i < 36) :
    let c := s.toList[i]'(isAciUuid_length h ▸ hi)
    if i = 8 ∨ i = 13 ∨ i = 18 ∨ i = 23 then c = '-' else isLowerHexChar c = true := by
  unfold isAciUuid at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hall := h.2 i (List.mem_range.mpr hi)
  have hget : s.toList.getD i ' ' = s.toList[i]'(h.1 ▸ hi) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h.1 ▸ hi)]
  dsimp only at hall ⊢
  rw [hget] at hall
  by_cases hh : i = 8 ∨ i = 13 ∨ i = 18 ∨ i = 23
  · have hb : (i == 8 || i == 13 || i == 18 || i == 23) = true := by
      rcases hh with rfl | rfl | rfl | rfl <;> decide
    simp only [hb, ↓reduceIte, beq_iff_eq] at hall
    simpa [hh] using hall
  · have hb : (i == 8 || i == 13 || i == 18 || i == 23) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨fun h8 => hh (Or.inl h8), fun h13 => hh (Or.inr (Or.inl h13))⟩,
        fun h18 => hh (Or.inr (Or.inr (Or.inl h18)))⟩,
        fun h23 => hh (Or.inr (Or.inr (Or.inr h23)))⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hall
    simpa [hh] using hall

theorem isAciUuid_ascii {s : String} (h : isAciUuid s = true) :
    ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < 128 ∧ c ≠ '/' ∧ c ≠ '.' := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hi36 : i < 36 := isAciUuid_length h ▸ hi
  have hat := isAciUuid_at h hi36
  dsimp only at hat
  split at hat
  · rw [hat]; decide
  · obtain ⟨h0, h128, hsl, hdot, _⟩ := isLowerHexChar_props hat
    exact ⟨h0, h128, hsl, hdot⟩

private theorem byteArray_loop_eq (arr : Array UInt8) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i acc = acc.reverse ++ arr.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  split
  · next hlt =>
    have hlt' : i < arr.toList.length := hlt
    have hg : (⟨arr⟩ : ByteArray).get! i = arr.toList[i] := by
      show arr[i]! = arr.toList[i]
      rw [getElem!_pos arr i hlt, Array.getElem_toList]
    rw [byteArray_loop_eq arr (i + 1), List.reverse_cons, List.append_assoc,
        List.singleton_append, hg, ← List.drop_eq_getElem_cons hlt']
  · next hge =>
    simp [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)]
termination_by arr.size - i
decreasing_by
  exact Nat.sub_lt_sub_left ‹i < (⟨arr⟩ : ByteArray).size› (Nat.lt_succ_self i)

private theorem byteArray_toList_eq_data (b : ByteArray) : b.toList = b.data.toList := by
  cases b with | mk arr => rw [ByteArray.toList.eq_1, byteArray_loop_eq]; simp

private theorem utf8EncodeCharFast_ascii {c : Char} (hc : c.toNat < 128) :
    String.utf8EncodeCharFast c = [UInt8.ofNat c.toNat] := by
  have hval : c.val.toNat < 128 := hc
  have hle : c.val ≤ 0x7f := by
    show c.val.toNat ≤ 0x7f
    omega
  simp [String.utf8EncodeCharFast, hle, UInt32.toUInt8, UInt8.ofNat]

private theorem flatMap_utf8EncodeCharFast_ascii {l : List Char} (hl : ∀ c ∈ l, c.toNat < 128) :
    l.flatMap String.utf8EncodeCharFast = l.map (fun c => UInt8.ofNat c.toNat) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_cons,
      utf8EncodeCharFast_ascii (hl c (List.mem_cons_self ..)), List.singleton_append]
    exact congrArg _ (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem utf8_eq_bytesOfString_of_ascii {s : String} (h : ∀ c ∈ s.toList, c.toNat < 128) :
    utf8 s = bytesOfString s := by
  have hto : s.toUTF8.toList = s.toList.flatMap String.utf8EncodeCharFast := by
    rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode.eq_1,
      byteArray_toList_eq_data, List.toList_data_toByteArray,
      String.utf8EncodeChar_eq_utf8EncodeCharFast]
  unfold utf8 bytesOfString
  rw [hto, flatMap_utf8EncodeCharFast_ascii h, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have hlt : c.toNat < 256 := Nat.lt_trans (h c hc) (by decide)
  simp only [Function.comp_apply]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hlt]

theorem textBytes_eq_bytesOfString_of_ascii {s : String} (h : ∀ c ∈ s.toList, c.toNat < 128) :
    textBytes s = bytesOfString s :=
  utf8_eq_bytesOfString_of_ascii h

theorem bytesOfString_cStringOfBytes (bs : List (BitVec 8)) :
    bytesOfString (cStringOfBytes bs) = bs := by
  unfold bytesOfString cStringOfBytes
  rw [String.toList_ofList, List.map_map]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, Function.comp_apply]
    have hlt : b.toNat < 256 := b.isLt
    have hchr : (Char.ofNat b.toNat).toNat = b.toNat := by
      have hvalid : b.toNat.isValidChar := Or.inl (by omega)
      simp only [Char.ofNat, hvalid, ↓reduceDIte]
      rfl
    rw [hchr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact congrArg (b :: ·) ih

theorem cStringOfBytes_bytesOfString_of_ascii {s : String} (h : ∀ c ∈ s.toList, c.toNat < 256) :
    cStringOfBytes (bytesOfString s) = s := by
  apply String.ext
  rw [cStringOfBytes, bytesOfString, String.toList_ofList, List.map_map]
  suffices hmap : ∀ l : List Char, (∀ c ∈ l, c.toNat < 256) →
      l.map ((fun b : BitVec 8 => Char.ofNat b.toNat) ∘ fun c : Char => BitVec.ofNat 8 c.toNat) = l from
    hmap s.toList h
  intro l hl
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hmod : (BitVec.ofNat 8 c.toNat).toNat = c.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl c (List.mem_cons_self ..))]
    simp only [List.map_cons, Function.comp_apply, hmod, Char.ofNat_toNat]
    exact congrArg (c :: ·) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem bytesOfString_no_nul_of_ascii {s : String}
    (h : ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < 256) :
    0#8 ∉ bytesOfString s := by
  intro hm
  rw [bytesOfString, List.mem_map] at hm
  rcases hm with ⟨c, hc, heq⟩
  obtain ⟨hpos, hlt⟩ := h c hc
  have hv : (BitVec.ofNat 8 c.toNat).toNat = 0 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hv
  omega

theorem bytesOfString_append (s₁ s₂ : String) :
    bytesOfString (s₁ ++ s₂) = bytesOfString s₁ ++ bytesOfString s₂ := by
  unfold bytesOfString
  rw [String.toList_append, List.map_append]

/-! ### Decimal digits (`toString d`) for `1 ≤ d ≤ 127` and `Address.text` -/

theorem toString_nat_digits (n : Nat) :
    ∀ c ∈ (toString n).toList, '0' ≤ c ∧ c ≤ '9' := by
  intro c hc
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hc
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  unfold Char.isDigit at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  exact hd

theorem toString_nat_ascii (n : Nat) :
    ∀ c ∈ (toString n).toList, 0 < c.toNat ∧ c.toNat < 128 ∧ c ≠ '/' ∧ c ≠ '.' := by
  intro c hc
  obtain ⟨hlo, hhi⟩ := toString_nat_digits n c hc
  have h1 : 48 ≤ c.toNat := hlo
  have h2 : c.toNat ≤ 57 := hhi
  have h47 : '/'.toNat = 47 := rfl
  have h46 : '.'.toNat = 46 := rfl
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro heq; subst heq; omega
  · intro heq; subst heq; omega

private theorem nat_toDigits_len_le (n : Nat) (h : n < 1000) :
    (Nat.toDigits 10 n).length ≤ 3 := by
  rw [Nat.toDigits_eq_ite (by decide)]
  split
  · simp
  · rw [List.length_append, List.length_singleton]
    have h1 : n / 10 < 100 := by omega
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · simp
    · rw [List.length_append, List.length_singleton]
      have h2 : (n / 10) / 10 < 10 := by omega
      rw [Nat.toDigits_eq_ite (by decide)]
      simp [h2]

theorem toString_nat_length_pos (n : Nat) : 1 ≤ (toString n).toList.length := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  split
  · simp
  · simp

theorem toString_nat_length_le_3 {n : Nat} (h : n < 1000) : (toString n).toList.length ≤ 3 := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  exact nat_toDigits_len_le n h

theorem validCliAddress_text_split {a : Address} :
    a.text = a.name ++ "." ++ toString a.device :=
  rfl

theorem validCliAddress_text_bytes_split (a : Address) :
    bytesOfString a.text = bytesOfString a.name ++ [0x2e#8] ++ bytesOfString (toString a.device) := by
  rw [validCliAddress_text_split, bytesOfString_append, bytesOfString_append]
  rfl

theorem validCliAddress_text_ascii {a : Address} (h : ValidCliAddress a) :
    ∀ c ∈ a.text.toList, 0 < c.toNat ∧ c.toNat < 128 ∧ c ≠ '/' := by
  intro c hc
  rw [validCliAddress_text_split, String.toList_append, String.toList_append,
    List.mem_append, List.mem_append] at hc
  rcases hc with (hn | hdot) | hd
  · obtain ⟨h0, h128, hsl, _⟩ := isAciUuid_ascii h.1 c hn
    exact ⟨h0, h128, hsl⟩
  · have : c = '.' := by simpa using hdot
    subst this; decide
  · obtain ⟨h0, h128, hsl, _⟩ := toString_nat_ascii a.device c hd
    exact ⟨h0, h128, hsl⟩

theorem validCliAddress_text_length {a : Address} (h : ValidCliAddress a) :
    38 ≤ a.text.length ∧ a.text.length ≤ 40 := by
  have hl : a.text.length = a.name.toList.length + 1 + (toString a.device).toList.length := by
    rw [← String.length_toList, validCliAddress_text_split, String.toList_append,
      String.toList_append, List.length_append, List.length_append]
    rfl
  have h1 := isAciUuid_length h.1
  have h2 := toString_nat_length_pos a.device
  have h3 := toString_nat_length_le_3 (n := a.device) (by have := h.2.2; omega)
  omega

theorem utf8_validCliName {a : Address} (h : ValidCliAddress a) :
    utf8 a.name = bytesOfString a.name :=
  utf8_eq_bytesOfString_of_ascii fun c hc => (isAciUuid_ascii h.1 c hc).2.1

theorem textBytes_validCliAddress {a : Address} (h : ValidCliAddress a) :
    textBytes a.text = bytesOfString a.text :=
  textBytes_eq_bytesOfString_of_ascii fun c hc => (validCliAddress_text_ascii h c hc).2.1

theorem cStringOfBytes_validCliName {a : Address} (h : ValidCliAddress a) :
    cStringOfBytes (bytesOfString a.name) = a.name :=
  cStringOfBytes_bytesOfString_of_ascii fun c hc =>
    Nat.lt_trans (isAciUuid_ascii h.1 c hc).2.1 (by decide)

theorem cStringOfBytes_validCliAddress {a : Address} (h : ValidCliAddress a) :
    cStringOfBytes (bytesOfString a.text) = a.text :=
  cStringOfBytes_bytesOfString_of_ascii fun c hc =>
    Nat.lt_trans (validCliAddress_text_ascii h c hc).2.1 (by decide)

theorem bytesOfString_validCliName_no_nul {a : Address} (h : ValidCliAddress a) :
    0#8 ∉ bytesOfString a.name :=
  bytesOfString_no_nul_of_ascii fun c hc =>
    ⟨(isAciUuid_ascii h.1 c hc).1, Nat.lt_trans (isAciUuid_ascii h.1 c hc).2.1 (by decide)⟩

theorem bytesOfString_validCliAddress_no_nul {a : Address} (h : ValidCliAddress a) :
    0#8 ∉ bytesOfString a.text :=
  bytesOfString_no_nul_of_ascii fun c hc =>
    ⟨(validCliAddress_text_ascii h c hc).1,
      Nat.lt_trans (validCliAddress_text_ascii h c hc).2.1 (by decide)⟩

/-- Component well-formedness (`rfl`-aligned with `MainBridge1.ValidComp`) for any valid ACI name. -/
theorem validComp_validCliName {a : Address} (h : ValidCliAddress a) :
    a.name ≠ "" ∧ a.name ≠ "." ∧ a.name ≠ ".." ∧ '/' ∉ a.name.toList ∧ a.name.length ≤ NAME_MAX := by
  have hl := isAciUuid_str_length h.1
  refine ⟨fun he => by rw [he] at hl; exact absurd hl (by decide),
    fun he => by rw [he] at hl; exact absurd hl (by decide),
    fun he => by rw [he] at hl; exact absurd hl (by decide),
    fun hsl => (isAciUuid_ascii h.1 '/' hsl).2.2.1 rfl,
    by unfold NAME_MAX; omega⟩

/-- Component well-formedness (`rfl`-aligned with `MainBridge1.ValidComp`) for any valid `a.text`. -/
theorem validComp_validCliAddressText {a : Address} (h : ValidCliAddress a) :
    a.text ≠ "" ∧ a.text ≠ "." ∧ a.text ≠ ".." ∧ '/' ∉ a.text.toList ∧ a.text.length ≤ NAME_MAX := by
  obtain ⟨hlo, hhi⟩ := validCliAddress_text_length h
  refine ⟨fun he => by rw [he] at hlo; exact absurd hlo (by decide),
    fun he => by rw [he] at hlo; exact absurd hlo (by decide),
    fun he => by rw [he] at hlo; exact absurd hlo (by decide),
    fun hsl => (validCliAddress_text_ascii h '/' hsl).2.2 rfl,
    by unfold NAME_MAX; omega⟩

theorem printableAsciiArg_validCliAddressText {a : Address} (h : ValidCliAddress a) :
    PrintableAsciiArg a.text := by
  obtain ⟨hlo, _⟩ := validCliAddress_text_length h
  exact ⟨fun he => by rw [he] at hlo; simp at hlo,
    fun c hc => ⟨(validCliAddress_text_ascii h c hc).1, (validCliAddress_text_ascii h c hc).2.1⟩⟩

private theorem printableAsciiArg_of_all {s : String}
    (hne : s ≠ "") (hall : s.toList.all (fun c => decide (0 < c.toNat ∧ c.toNat < 128)) = true) :
    PrintableAsciiArg s :=
  ⟨hne, fun c hc => of_decide_eq_true (List.all_eq_true.mp hall c hc)⟩

theorem argv_valid_of_validCliAddress {a : Address} (h : ValidCliAddress a) (cmd : Cmd)
    (hc : cmd = .init a bundleDir ∨ cmd = .send a ∨ cmd = .recv a ∨
      ∃ n ≤ 100, cmd = .keygen a n) :
    (∀ s ∈ cmd.argv, PrintableAsciiArg s) ∧ ArgvFitsInitialStack cmd.argv := by
  have hpa := printableAsciiArg_validCliAddressText h
  obtain ⟨_, hhi⟩ := validCliAddress_text_length h
  rcases hc with rfl | rfl | rfl | ⟨n, hn, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro s hs
      simp only [Cmd.argv, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact printableAsciiArg_of_all (by decide) (by decide)
      · exact hpa
      · unfold bundleDir; exact printableAsciiArg_of_all (by decide) (by decide)
    · unfold ArgvFitsInitialStack
      simp only [Cmd.argv, bundleDir, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      change ("init".length + 1 + 8) + (a.text.length + 1 + 8) + ("bundle".length + 1 + 8) + 0 ≤ 16384
      have h1 : "init".length = 4 := rfl
      have h2 : "bundle".length = 6 := rfl
      omega
  · refine ⟨?_, ?_⟩
    · intro s hs
      simp only [Cmd.argv, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact printableAsciiArg_of_all (by decide) (by decide)
      · exact hpa
    · unfold ArgvFitsInitialStack
      simp only [Cmd.argv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have h1 : "send".length = 4 := rfl
      omega
  · refine ⟨?_, ?_⟩
    · intro s hs
      simp only [Cmd.argv, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact printableAsciiArg_of_all (by decide) (by decide)
      · exact hpa
    · unfold ArgvFitsInitialStack
      simp only [Cmd.argv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have h1 : "recv".length = 4 := rfl
      omega
  · have hdn : PrintableAsciiArg (toString n) := by
      have hpos := toString_nat_length_pos n
      exact ⟨fun he => by rw [he] at hpos; simp at hpos,
        fun c hc => ⟨(toString_nat_ascii n c hc).1, (toString_nat_ascii n c hc).2.1⟩⟩
    have hnlen : (toString n).length ≤ 3 := by
      rw [← String.length_toList]
      exact toString_nat_length_le_3 (by omega)
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [Cmd.argv, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact printableAsciiArg_of_all (by decide) (by decide)
      · exact hpa
      · exact hdn
    · unfold ArgvFitsInitialStack
      simp only [Cmd.argv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have h1 : "keygen".length = 6 := rfl
      omega

private theorem splitSlash_go_cons_ne {c : Char} (cur cs : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: cs) = AsmCore.splitSlash.go (c :: cur) cs := by
  conv_lhs => unfold AsmCore.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq; injection heq with hc' _; exact absurd hc' hc
  · rename_i c' cs' _ heq; injection heq with h1 h2; subst h1 h2; rfl

private theorem splitSlash_go_no_slash_end {s : List Char} (cur : List Char)
    (h : ∀ c ∈ s, c ≠ '/') :
    AsmCore.splitSlash.go cur s = [String.ofList (cur.reverse ++ s)] := by
  induction s generalizing cur with
  | nil =>
    unfold AsmCore.splitSlash.go
    simp
  | cons c cs ih =>
    have hc : c ≠ '/' := h c (List.mem_cons_self ..)
    rw [splitSlash_go_cons_ne cur cs hc, ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem loadablePath_two_seg {d seg : String}
    (hd : d = "identities" ∨ d = "sessions")
    (hseg : seg ≠ ".." ∧ '/' ∉ seg.toList) :
    LoadablePath (d ++ "/" ++ seg) := by
  have hls : hasLeadingSlash (d ++ "/" ++ seg) = false := by
    unfold hasLeadingSlash
    rw [String.toList_append, String.toList_append]
    rcases hd with rfl | rfl <;> rfl
  have hsp : Arm64.splitSlash (d ++ "/" ++ seg) = [d, seg] := by
    unfold Arm64.splitSlash
    rw [String.toList_append, String.toList_append]
    have hslash : ∀ (cur cs : List Char),
        AsmCore.splitSlash.go cur ('/' :: cs) = String.ofList cur.reverse :: AsmCore.splitSlash.go [] cs :=
      fun _ _ => rfl
    rcases hd with rfl | rfl
    · change AsmCore.splitSlash.go [] ('i' :: 'd' :: 'e' :: 'n' :: 't' :: 'i' :: 't' :: 'i' :: 'e' :: 's' :: '/' :: seg.toList) = _
      repeat (first | rw [splitSlash_go_cons_ne _ _ (by decide)] | rw [hslash])
      rw [splitSlash_go_no_slash_end [] (fun c hc => fun he => hseg.2 (he ▸ hc))]
      simp only [List.reverse_nil, List.nil_append, String.ofList_toList]
      rfl
    · change AsmCore.splitSlash.go [] ('s' :: 'e' :: 's' :: 's' :: 'i' :: 'o' :: 'n' :: 's' :: '/' :: seg.toList) = _
      repeat (first | rw [splitSlash_go_cons_ne _ _ (by decide)] | rw [hslash])
      rw [splitSlash_go_no_slash_end [] (fun c hc => fun he => hseg.2 (he ▸ hc))]
      simp only [List.reverse_nil, List.nil_append, String.ofList_toList]
      rfl
  refine ⟨hls, ?_⟩
  unfold hasDotDot
  rw [hsp]
  simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil,
    or_false, not_or]
  exact ⟨by rcases hd with rfl | rfl <;> decide, hseg.1.symm⟩

theorem loadablePath_identityFile_of_valid {a : Address} (h : ValidCliAddress a) :
    LoadablePath (identityFile a.name) := by
  have hpre : identityFile a.name = "identities" ++ "/" ++ a.name := by
    unfold identityFile
    have : ("identities/" : String) = "identities" ++ "/" := by decide
    rw [this]
  rw [hpre]
  obtain ⟨_, _, hdd, hsl, _⟩ := validComp_validCliName h
  exact loadablePath_two_seg (Or.inl rfl) ⟨hdd, hsl⟩

theorem loadablePath_sessionFile_of_valid {a : Address} (h : ValidCliAddress a) :
    LoadablePath (sessionFile a) := by
  have hpre : sessionFile a = "sessions" ++ "/" ++ a.text := by
    unfold sessionFile
    have : ("sessions/" : String) = "sessions" ++ "/" := by decide
    rw [this]
  rw [hpre]
  obtain ⟨_, _, hdd, hsl, _⟩ := validComp_validCliAddressText h
  exact loadablePath_two_seg (Or.inr rfl) ⟨hdd, hsl⟩

/-! ### Exact `uuidTryParse`, `serviceIdParse`, & `serializeAddresses` for all `ValidCliAddress` -/

private theorem nibble_pack_eq {x y : Nat} (hx : x < 16) (hy : y < 16) :
    ((BitVec.ofNat 8 x <<< 4) ||| BitVec.ofNat 8 y) = BitVec.ofNat 8 (16 * x + y) := by
  have hall : ∀ a b : Fin 16,
      ((BitVec.ofNat 8 a.val <<< 4) ||| BitVec.ofNat 8 b.val) =
        BitVec.ofNat 8 (16 * a.val + b.val) := by
    decide
  exact hall ⟨x, hx⟩ ⟨y, hy⟩

private theorem decodeHex_of_lowerHexPairs : ∀ (l : List Char),
    l.length % 2 = 0 →
    (∀ c ∈ l, isLowerHexChar c = true) →
    decodeHex (l.map fun c => BitVec.ofNat 8 c.toNat) = some (parseUuidPairs l) ∧
    (parseUuidPairs l).length = l.length / 2
  | [], _, _ => ⟨rfl, rfl⟩
  | [_], heven, _ => by simp at heven
  | a :: b :: rest, heven, hall => by
    have ha := hall a (List.mem_cons_self ..)
    have hb := hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hrest : ∀ c ∈ rest, isLowerHexChar c = true :=
      fun c hc => hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    obtain ⟨ih_dec, ih_len⟩ := decodeHex_of_lowerHexPairs rest (by simp at heven; omega) hrest
    have hbyte : ((BitVec.ofNat 8 (lowerHexVal a) <<< 4) ||| BitVec.ofNat 8 (lowerHexVal b)) =
        BitVec.ofNat 8 (16 * lowerHexVal a + lowerHexVal b) :=
      nibble_pack_eq (isLowerHexChar_props ha).2.2.2.2.2.2 (isLowerHexChar_props hb).2.2.2.2.2.2
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, decodeHex, hexNibble_of_isLowerHexChar ha,
        hexNibble_of_isLowerHexChar hb, ih_dec, parseUuidPairs]
      dsimp only [Bind.bind, Option.bind, Pure.pure]
      rw [hbyte]
    · simp only [parseUuidPairs, List.length_cons, ih_len]
      omega

private theorem parseUuidPairs_inj : ∀ {l₁ l₂ : List Char},
    l₁.length = l₂.length →
    l₁.length % 2 = 0 →
    (∀ c ∈ l₁, isLowerHexChar c = true) →
    (∀ c ∈ l₂, isLowerHexChar c = true) →
    parseUuidPairs l₁ = parseUuidPairs l₂ →
    l₁ = l₂
  | [], [], _, _, _, _, _ => rfl
  | [_], _, _, heven, _, _, _ => by simp at heven
  | [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _, _, _, _ => by simp at hlen
  | a₁ :: b₁ :: r₁, a₂ :: b₂ :: r₂, hlen, heven, hall₁, hall₂, heq => by
    simp only [parseUuidPairs, List.cons.injEq] at heq
    have ha₁ := hall₁ a₁ (List.mem_cons_self ..)
    have hb₁ := hall₁ b₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ha₂ := hall₂ a₂ (List.mem_cons_self ..)
    have hb₂ := hall₂ b₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hv₁a := (isLowerHexChar_props ha₁).2.2.2.2.2.2
    have hv₁b := (isLowerHexChar_props hb₁).2.2.2.2.2.2
    have hv₂a := (isLowerHexChar_props ha₂).2.2.2.2.2.2
    have hv₂b := (isLowerHexChar_props hb₂).2.2.2.2.2.2
    have hnat : 16 * lowerHexVal a₁ + lowerHexVal b₁ = 16 * lowerHexVal a₂ + lowerHexVal b₂ := by
      have hto := congrArg BitVec.toNat heq.1
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 16 * lowerHexVal a₁ + lowerHexVal b₁ < 256 by omega),
        Nat.mod_eq_of_lt (show 16 * lowerHexVal a₂ + lowerHexVal b₂ < 256 by omega)] at hto
      exact hto
    have hA : a₁ = a₂ := lowerHexVal_inj ha₁ ha₂ (by omega)
    have hB : b₁ = b₂ := lowerHexVal_inj hb₁ hb₂ (by omega)
    have hR : r₁ = r₂ := parseUuidPairs_inj (by simp at hlen; omega) (by simp at heven; omega)
      (fun c hc => hall₁ c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
      (fun c hc => hall₂ c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) heq.2
    rw [hA, hB, hR]

private theorem isAciUuid_hexChunks {s : String} (h : isAciUuid s = true) :
    let cs := s.toList
    let chunks := cs.take 8 ++ (cs.drop 9).take 4 ++ (cs.drop 14).take 4 ++
      (cs.drop 19).take 4 ++ cs.drop 24
    cs.filter (· != '-') = chunks ∧ chunks.length = 32 ∧
    (∀ c ∈ chunks, isLowerHexChar c = true) := by
  intro cs chunks
  have hlen : cs.length = 36 := isAciUuid_length h
  have h_hyp : ∀ idx ∈ [8, 13, 18, 23],
      ∃ hlt : idx < cs.length, cs[idx]'hlt = '-' := by
    intro idx hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hlt : idx < 36 := by rcases hmem with rfl | rfl | rfl | rfl <;> omega
    refine ⟨hlen ▸ hlt, ?_⟩
    have hat := isAciUuid_at h hlt
    dsimp only at hat
    have hor : idx = 8 ∨ idx = 13 ∨ idx = 18 ∨ idx = 23 := hmem
    simpa [hor] using hat
  have h8 : cs[8]'(by omega) = '-' := (h_hyp 8 (by simp)).2
  have h13 : cs[13]'(by omega) = '-' := (h_hyp 13 (by simp)).2
  have h18 : cs[18]'(by omega) = '-' := (h_hyp 18 (by simp)).2
  have h23 : cs[23]'(by omega) = '-' := (h_hyp 23 (by simp)).2
  have h_slice : ∀ (a b : Nat), a ≤ b → b ≤ 36 →
      (∀ i, a ≤ i → i < b → i ≠ 8 ∧ i ≠ 13 ∧ i ≠ 18 ∧ i ≠ 23) →
      (∀ c ∈ (cs.drop a).take (b - a), isLowerHexChar c = true) ∧
      ((cs.drop a).take (b - a)).filter (· != '-') = (cs.drop a).take (b - a) := by
    intro a b hab hb hno
    have hall : ∀ c ∈ (cs.drop a).take (b - a), isLowerHexChar c = true := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hjlen : j < b - a := by
        have := List.length_take_le (b - a) (cs.drop a); omega
      have hidx : a + j < 36 := by omega
      have hat := isAciUuid_at h hidx
      dsimp only at hat
      have hne := hno (a + j) (by omega) (by omega)
      have hnot : ¬ (a + j = 8 ∨ a + j = 13 ∨ a + j = 18 ∨ a + j = 23) := by omega
      simp only [hnot, ↓reduceIte] at hat
      simpa [List.getElem_take, List.getElem_drop] using hat
    refine ⟨hall, List.filter_eq_self.mpr fun c hc => ?_⟩
    have hne := (isLowerHexChar_props (hall c hc)).2.2.2.2.1
    simp [hne]
  have hs0 := h_slice 0 8 (by omega) (by omega) (by intro i _ _; omega)
  have hs1 := h_slice 9 13 (by omega) (by omega) (by intro i _ _; omega)
  have hs2 := h_slice 14 18 (by omega) (by omega) (by intro i _ _; omega)
  have hs3 := h_slice 19 23 (by omega) (by omega) (by intro i _ _; omega)
  have hs4 := h_slice 24 36 (by omega) (by omega) (by intro i _ _; omega)
  have hsplit : cs = cs.take 8 ++ [cs[8]'(by omega)] ++ (cs.drop 9).take 4 ++
      [cs[13]'(by omega)] ++ (cs.drop 14).take 4 ++ [cs[18]'(by omega)] ++
      (cs.drop 19).take 4 ++ [cs[23]'(by omega)] ++ cs.drop 24 := by
    have step (k : Nat) (hk : k < cs.length) : cs.drop k = [cs[k]'hk] ++ cs.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hk]; rfl
    have t1 : cs = cs.take 8 ++ cs.drop 8 := (List.take_append_drop 8 cs).symm
    have t2 : cs.drop 9 = (cs.drop 9).take 4 ++ cs.drop 13 := by
      have := (List.take_append_drop 4 (cs.drop 9)).symm
      rwa [List.drop_drop] at this
    have t3 : cs.drop 14 = (cs.drop 14).take 4 ++ cs.drop 18 := by
      have := (List.take_append_drop 4 (cs.drop 14)).symm
      rwa [List.drop_drop] at this
    have t4 : cs.drop 19 = (cs.drop 19).take 4 ++ cs.drop 23 := by
      have := (List.take_append_drop 4 (cs.drop 19)).symm
      rwa [List.drop_drop] at this
    have hs8 : cs.drop 8 = [cs[8]'(by omega)] ++ cs.drop 9 := step 8 (by omega)
    have hs13 : cs.drop 13 = [cs[13]'(by omega)] ++ cs.drop 14 := step 13 (by omega)
    have hs18 : cs.drop 18 = [cs[18]'(by omega)] ++ cs.drop 19 := step 18 (by omega)
    have hs23 : cs.drop 23 = [cs[23]'(by omega)] ++ cs.drop 24 := step 23 (by omega)
    have h19 : cs.drop 19 = (cs.drop 19).take 4 ++ ([cs[23]'(by omega)] ++ cs.drop 24) := by
      conv_lhs => rw [t4, hs23]
    have h14 : cs.drop 14 = (cs.drop 14).take 4 ++ ([cs[18]'(by omega)] ++
        ((cs.drop 19).take 4 ++ ([cs[23]'(by omega)] ++ cs.drop 24))) := by
      conv_lhs => rw [t3, hs18, h19]
    have h9 : cs.drop 9 = (cs.drop 9).take 4 ++ ([cs[13]'(by omega)] ++
        ((cs.drop 14).take 4 ++ ([cs[18]'(by omega)] ++
          ((cs.drop 19).take 4 ++ ([cs[23]'(by omega)] ++ cs.drop 24))))) := by
      conv_lhs => rw [t2, hs13, h14]
    have h0' : cs = cs.take 8 ++ ([cs[8]'(by omega)] ++
        ((cs.drop 9).take 4 ++ ([cs[13]'(by omega)] ++
          ((cs.drop 14).take 4 ++ ([cs[18]'(by omega)] ++
            ((cs.drop 19).take 4 ++ ([cs[23]'(by omega)] ++ cs.drop 24))))))) := by
      conv_lhs => rw [t1, hs8, h9]
    simpa only [List.append_assoc] using h0'
  have hdrop24 : (cs.drop 24).take 12 = cs.drop 24 :=
    List.take_of_length_le (by simp [hlen])
  have hfilter : cs.filter (· != '-') = chunks := by
    conv_lhs => rw [hsplit]
    simp only [List.filter_append, h8, h13, h18, h23, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
    have hf0 : (cs.take 8).filter (· != '-') = cs.take 8 := by simpa using hs0.2
    have hf4 : (cs.drop 24).filter (· != '-') = cs.drop 24 := by simpa [hdrop24] using hs4.2
    rw [hf0, hs1.2, hs2.2, hs3.2, hf4]
  have hch_len : chunks.length = 32 := by
    simp [chunks, hlen]
  have hch_all : ∀ c ∈ chunks, isLowerHexChar c = true := by
    intro c hc
    simp only [chunks, List.mem_append] at hc
    rcases hc with (((h0 | h1) | h2) | h3) | h4
    · exact hs0.1 c (by simpa using h0)
    · exact hs1.1 c h1
    · exact hs2.1 c h2
    · exact hs3.1 c h3
    · exact hs4.1 c (by simpa [hdrop24] using h4)
  exact ⟨hfilter, hch_len, hch_all⟩

theorem parseUuidBytes_length {s : String} (h : isAciUuid s = true) :
    (parseUuidBytes s).length = 16 := by
  obtain ⟨hfilt, hlen, hall⟩ := isAciUuid_hexChunks h
  unfold parseUuidBytes
  rw [hfilt]
  have hres := (decodeHex_of_lowerHexPairs _ (by omega) hall).2
  omega

theorem uuidTryParse_isAciUuid {s : String} (h : isAciUuid s = true) :
    uuidTryParse (bytesOfString s) = some ⟨parseUuidBytes s, parseUuidBytes_length h⟩ := by
  obtain ⟨hfilt, hch_len, hch_all⟩ := isAciUuid_hexChunks h
  have hslen : (bytesOfString s).length = 36 := by
    rw [bytesOfString, List.length_map, isAciUuid_length h]
  have h_at : ∀ idx : Nat, (hi : idx < 36) →
      (bytesOfString s)[idx]? = some (BitVec.ofNat 8 (s.toList[idx]'(isAciUuid_length h ▸ hi)).toNat) := by
    intro idx hi
    rw [bytesOfString, List.getElem?_map, List.getElem?_eq_getElem (isAciUuid_length h ▸ hi)]
    rfl
  have h_hyp (idx : Nat) (hor : idx = 8 ∨ idx = 13 ∨ idx = 18 ∨ idx = 23) :
      (bytesOfString s)[idx]? = some hyphen := by
    have hi : idx < 36 := by rcases hor with rfl | rfl | rfl | rfl <;> omega
    rw [h_at idx hi]
    have hat := isAciUuid_at h hi
    dsimp only at hat
    simp only [hor, ↓reduceIte] at hat
    rw [hat]; rfl
  have hmap_chunks :
      (bytesOfString s).take 8 ++ ((bytesOfString s).drop 9).take 4 ++
        ((bytesOfString s).drop 14).take 4 ++ ((bytesOfString s).drop 19).take 4 ++
        (bytesOfString s).drop 24 =
      (s.toList.filter (· != '-')).map fun c => BitVec.ofNat 8 c.toNat := by
    rw [hfilt]
    simp only [bytesOfString, List.map_append, List.map_take, List.map_drop]
  unfold uuidTryParse parseHyphenated decodeHex32
  simp only [hslen, show 36 ≠ 32 by decide, ↓reduceIte,
    h_hyp 8 (Or.inl rfl), h_hyp 13 (Or.inr (Or.inl rfl)),
    h_hyp 18 (Or.inr (Or.inr (Or.inl rfl))), h_hyp 23 (Or.inr (Or.inr (Or.inr rfl))),
    and_self, hmap_chunks]
  have hdec := decodeHex_of_lowerHexPairs (s.toList.filter (· != '-'))
    (by rw [hfilt, hch_len]) (by rw [hfilt]; exact hch_all)
  rw [hdec.1]
  simp only [Option.bind_some]
  have hlen16 : (parseUuidPairs (s.toList.filter (· != '-'))).length = 16 := parseUuidBytes_length h
  simp only [hlen16, ↓reduceDIte]
  rfl

theorem serviceIdParse_isAciUuid {s : String} (h : isAciUuid s = true) :
    serviceIdParse uuidTryParse (bytesOfString s) =
      some (false, ⟨parseUuidBytes s, parseUuidBytes_length h⟩) := by
  have h0_hex : isLowerHexChar (s.toList[0]'(by rw [isAciUuid_length h]; omega)) = true := by
    have hat := isAciUuid_at h (i := 0) (by omega)
    simpa using hat
  have h0_ne_P : BitVec.ofNat 8 (s.toList[0]'(by rw [isAciUuid_length h]; omega)).toNat ≠ 0x50#8 := by
    rcases isLowerHexChar_cases h0_hex with
      h' | h' | h' | h' | h' | h' | h' | h' |
      h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] <;> decide
  have hnot_pni : pniPrefix.isPrefixOf (bytesOfString s) = false := by
    rw [pniPrefix_word]
    cases hcs : s.toList with
    | nil => have := isAciUuid_length h; rw [hcs] at this; simp at this
    | cons c0 rest =>
      have hne : (0x50#8 == BitVec.ofNat 8 c0.toNat) = false := by
        apply beq_false_of_ne
        intro heq
        apply h0_ne_P
        simpa [hcs] using heq.symm
      simp only [bytesOfString, hcs, List.map_cons, List.isPrefixOf, hne, Bool.false_and]
  have hslen : (bytesOfString s).length = hyphenatedLength := by
    rw [bytesOfString, List.length_map, isAciUuid_length h]; rfl
  unfold serviceIdParse tryParseHyphenated
  rw [hnot_pni]
  simp only [Bool.false_eq_true, ↓reduceIte, hslen, uuidTryParse_isAciUuid h]
  rfl

theorem serviceIdParse_isAciUuid_isSome {s : String} (h : isAciUuid s = true) :
    (serviceIdParse uuidTryParse (bytesOfString s)).isSome = true := by
  rw [serviceIdParse_isAciUuid h]; rfl

theorem parseUuidBytes_inj {s₁ s₂ : String} (h₁ : isAciUuid s₁ = true) (h₂ : isAciUuid s₂ = true)
    (heq : parseUuidBytes s₁ = parseUuidBytes s₂) : s₁ = s₂ := by
  obtain ⟨hf₁, hl₁, ha₁⟩ := isAciUuid_hexChunks h₁
  obtain ⟨hf₂, hl₂, ha₂⟩ := isAciUuid_hexChunks h₂
  have hfilt_eq : s₁.toList.filter (· != '-') = s₂.toList.filter (· != '-') :=
    parseUuidPairs_inj (by rw [hf₁, hf₂, hl₁, hl₂]) (by rw [hf₁, hl₁])
      (by rw [hf₁]; exact ha₁) (by rw [hf₂]; exact ha₂) heq
  rw [hf₁, hf₂] at hfilt_eq
  have hlen₁ : s₁.toList.length = 36 := isAciUuid_length h₁
  have hlen₂ : s₂.toList.length = 36 := isAciUuid_length h₂
  apply String.ext
  refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
  have hi36 : i < 36 := by omega
  by_cases hh : i = 8 ∨ i = 13 ∨ i = 18 ∨ i = 23
  · have hat₁ := isAciUuid_at h₁ hi36
    have hat₂ := isAciUuid_at h₂ hi36
    simp only [hh, ↓reduceIte] at hat₁ hat₂
    exact hat₁.trans hat₂.symm
  · have get_eq : ∀ (k : Nat) (hk : k < 32),
        (s₁.toList.take 8 ++ (s₁.toList.drop 9).take 4 ++ (s₁.toList.drop 14).take 4 ++
          (s₁.toList.drop 19).take 4 ++ s₁.toList.drop 24)[k]'(by omega) =
        (s₂.toList.take 8 ++ (s₂.toList.drop 9).take 4 ++ (s₂.toList.drop 14).take 4 ++
          (s₂.toList.drop 19).take 4 ++ s₂.toList.drop 24)[k]'(by omega) := fun k hk => by
      have := congrArg (fun l => l[k]?) hfilt_eq
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    by_cases h0 : i < 8
    · have := get_eq i (by omega)
      repeat rw [List.getElem_append_left (by simp [hlen₁, hlen₂]; omega)] at this
      simpa [List.getElem_take] using this
    · by_cases h1 : i < 13
      · have := get_eq (i - 1) (by omega)
        rw [List.getElem_append_left (by simp [hlen₁]; omega),
          List.getElem_append_left (by simp [hlen₁]; omega),
          List.getElem_append_left (by simp [hlen₁]; omega),
          List.getElem_append_right (by simp [hlen₁]; omega),
          List.getElem_append_left (by simp [hlen₂]; omega),
          List.getElem_append_left (by simp [hlen₂]; omega),
          List.getElem_append_left (by simp [hlen₂]; omega),
          List.getElem_append_right (by simp [hlen₂]; omega)] at this
        simp only [List.length_take, hlen₁, hlen₂, List.getElem_take, List.getElem_drop,
          show min 8 36 = 8 by decide, show 9 + (i - 1 - 8) = i by omega] at this
        exact this
      · by_cases h2 : i < 18
        · have := get_eq (i - 2) (by omega)
          rw [List.getElem_append_left (by simp [hlen₁]; omega),
            List.getElem_append_left (by simp [hlen₁]; omega),
            List.getElem_append_right (by simp [hlen₁]; omega),
            List.getElem_append_left (by simp [hlen₂]; omega),
            List.getElem_append_left (by simp [hlen₂]; omega),
            List.getElem_append_right (by simp [hlen₂]; omega)] at this
          simp only [List.length_append, List.length_take, List.length_drop, hlen₁, hlen₂,
            List.getElem_take, List.getElem_drop,
            show min 8 36 + min 4 (36 - 9) = 12 by decide,
            show 14 + (i - 2 - 12) = i by omega] at this
          exact this
        · by_cases h3 : i < 23
          · have := get_eq (i - 3) (by omega)
            rw [List.getElem_append_left (by simp [hlen₁]; omega),
              List.getElem_append_right (by simp [hlen₁]; omega),
              List.getElem_append_left (by simp [hlen₂]; omega),
              List.getElem_append_right (by simp [hlen₂]; omega)] at this
            simp only [List.length_append, List.length_take, List.length_drop, hlen₁, hlen₂,
              List.getElem_take, List.getElem_drop,
              show min 8 36 + min 4 (36 - 9) + min 4 (36 - 14) = 16 by decide,
              show 19 + (i - 3 - 16) = i by omega] at this
            exact this
          · have := get_eq (i - 4) (by omega)
            rw [List.getElem_append_right (by simp [hlen₁]; omega),
              List.getElem_append_right (by simp [hlen₂]; omega)] at this
            simp only [List.length_append, List.length_take, List.length_drop, hlen₁, hlen₂,
              List.getElem_drop,
              show min 8 36 + min 4 (36 - 9) + min 4 (36 - 14) + min 4 (36 - 19) = 20 by decide,
              show 24 + (i - 4 - 20) = i by omega] at this
            exact this

theorem serviceIdParse_isAciUuid_inj {s₁ s₂ : String} (h₁ : isAciUuid s₁ = true)
    (h₂ : isAciUuid s₂ = true)
    (heq : serviceIdParse uuidTryParse (bytesOfString s₁) =
      serviceIdParse uuidTryParse (bytesOfString s₂)) : s₁ = s₂ := by
  rw [serviceIdParse_isAciUuid h₁, serviceIdParse_isAciUuid h₂] at heq
  injection heq with hpair
  injection hpair with _ hvec
  exact parseUuidBytes_inj h₁ h₂ (congrArg Subtype.val hvec)

theorem serializedAddressesFor_eq_serializeAddresses {s r : Address}
    (hs : ValidCliAddress s) (hr : ValidCliAddress r) :
    serializedAddressesFor uuidTryParse s r = some (serializeAddresses s r) := by
  unfold serializedAddressesFor
  rw [utf8_validCliName hs, utf8_validCliName hr,
    serviceIdParse_isAciUuid hs.1, serviceIdParse_isAciUuid hr.1]
  dsimp only [Bind.bind, Option.bind, Pure.pure, addrBytes, kindByte,
    serializeAddresses, serializeAddress]
  rfl

/-! ### `findLastByte` at `'.'` (`0x2e`) and `1..=127` decimal digit parsing -/

theorem findLastByte_validCliAddress {a : Address} (h : ValidCliAddress a) :
    findLastByte (bytesOfString a.text) 0x2e#8 = some 36 := by
  rw [validCliAddress_text_bytes_split]
  set nameBs := bytesOfString a.name
  set devBs := bytesOfString (toString a.device)
  have hn_len : nameBs.length = 36 := by
    simp [nameBs, bytesOfString, isAciUuid_length h.1]
  have htot_len : (nameBs ++ [0x2e#8] ++ devBs).length = 37 + devBs.length := by
    simp [hn_len]; omega
  unfold findLastByte
  rw [htot_len]
  have hstep : findLastByteUpTo (nameBs ++ [0x2e#8] ++ devBs) 0x2e#8 (37 + devBs.length) =
      findLastByteUpTo (nameBs ++ [0x2e#8] ++ devBs) 0x2e#8 37 := by
    apply findLastByteUpTo_step_block (by omega)
    intro j hjlo hjhi hj
    have hj' : j < (nameBs ++ [0x2e#8] ++ devBs).length := by omega
    have hidx : (nameBs ++ [0x2e#8] ++ devBs)[j]'hj' = devBs[j - 37]'(by omega) := by
      rw [List.getElem_append_right (by simp [hn_len]; omega)]
      simp [hn_len]
    rw [hidx]
    have hmem : devBs[j - 37]'(by omega) ∈ bytesOfString (toString a.device) := List.getElem_mem ..
    rw [bytesOfString, List.mem_map] at hmem
    rcases hmem with ⟨c, hc, heqc⟩
    intro heq
    have hne := (toString_nat_ascii a.device c hc).2.2.2
    have hlt := (toString_nat_ascii a.device c hc).2.1
    have hto := congrArg BitVec.toNat (heqc.trans heq)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    exact hne (char_eq_of_toNat hto)
  rw [hstep]
  have h36 : (nameBs ++ [0x2e#8] ++ devBs)[36]'(by omega) = 0x2e#8 := by
    rw [List.getElem_append_left (by simp [hn_len]), List.getElem_append_right (by omega)]
    simp [hn_len]
  exact findLastByteUpTo_succ_eq (by omega) h36

theorem bytesOfString_validCliAddress_take_36 {a : Address} (h : ValidCliAddress a) :
    (bytesOfString a.text).take 36 = bytesOfString a.name := by
  rw [validCliAddress_text_bytes_split]
  have hn_len : (bytesOfString a.name).length = 36 := by
    simp [bytesOfString, isAciUuid_length h.1]
  rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem bytesOfString_validCliAddress_drop_37 {a : Address} (h : ValidCliAddress a) :
    (bytesOfString a.text).drop 37 = bytesOfString (toString a.device) := by
  rw [validCliAddress_text_bytes_split]
  have hn_len : (bytesOfString a.name ++ [0x2e#8]).length = 37 := by
    simp [bytesOfString, isAciUuid_length h.1]
  rw [List.drop_append_of_le_length (by omega)]
  simp [hn_len]

/-- Pure `u8::from_str_radix(digits, 10)` accumulator (identical to `ExtDepsTypes.parseDecimalU8Digits`). -/
@[expose] def parseDecimalU8Acc : Nat → List (BitVec 8) → Option Nat
  | acc, [] => some acc
  | acc, b :: rest =>
    let d := b - 0x30#8
    if 9 < d.toNat then none
    else
      let acc' := acc * 10 + d.toNat
      if 256 ≤ acc' then none
      else parseDecimalU8Acc acc' rest

private theorem parseDecimalU8Acc_append (acc : Nat) (xs ys : List (BitVec 8)) :
    parseDecimalU8Acc acc (xs ++ ys) =
      (parseDecimalU8Acc acc xs).bind fun acc' => parseDecimalU8Acc acc' ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.cons_append, parseDecimalU8Acc]
    split
    · rfl
    · split
      · rfl
      · exact ih _

private theorem digitChar_bv_sub (d : Nat) (hd : d < 10) :
    (BitVec.ofNat 8 (Nat.digitChar d).toNat - 0x30#8).toNat = d := by
  match d with
  | 0 => rw [Nat.digitChar_eq_zero.mpr rfl]; decide
  | 1 => rw [Nat.digitChar_eq_one.mpr rfl]; decide
  | 2 => rw [Nat.digitChar_eq_two.mpr rfl]; decide
  | 3 => rw [Nat.digitChar_eq_three.mpr rfl]; decide
  | 4 => rw [Nat.digitChar_eq_four.mpr rfl]; decide
  | 5 => rw [Nat.digitChar_eq_five.mpr rfl]; decide
  | 6 => rw [Nat.digitChar_eq_six.mpr rfl]; decide
  | 7 => rw [Nat.digitChar_eq_seven.mpr rfl]; decide
  | 8 => rw [Nat.digitChar_eq_eight.mpr rfl]; decide
  | 9 => rw [Nat.digitChar_eq_nine.mpr rfl]; decide
  | d + 10 => omega

private theorem parseDecimalU8Acc_toDigits (n : Nat) (hn : n < 256) :
    parseDecimalU8Acc 0 ((Nat.toDigits 10 n).map fun c => BitVec.ofNat 8 c.toNat) = some n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · next hlt =>
      simp only [List.map_singleton, parseDecimalU8Acc, digitChar_bv_sub k hlt,
        show ¬ (9 < k) by omega, ↓reduceIte, Nat.zero_mul, Nat.zero_add,
        show ¬ (256 ≤ k) by omega]
    · next hge =>
      simp only [List.map_append, List.map_singleton]
      rw [parseDecimalU8Acc_append, ih (k / 10) (Nat.div_lt_self (by omega) (by decide)) (by omega)]
      simp only [Option.bind_some, parseDecimalU8Acc, digitChar_bv_sub (k % 10) (Nat.mod_lt k (by decide)),
        show ¬ (9 < k % 10) by omega, ↓reduceIte,
        show k / 10 * 10 + k % 10 = k by omega, show ¬ (256 ≤ k) by omega]

theorem parseDecimalU8Acc_toString_device {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 127) :
    parseDecimalU8Acc 0 (bytesOfString (toString d)) = some d ∧
    ∃ b0 rest, bytesOfString (toString d) = b0 :: rest ∧ b0 ≠ 0x2b#8 ∧ b0 ≠ 0x2d#8 := by
  have h1' : parseDecimalU8Acc 0 (bytesOfString (toString d)) = some d := by
    unfold bytesOfString
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
    exact parseDecimalU8Acc_toDigits d (by omega)
  refine ⟨h1', ?_⟩
  cases hbs : bytesOfString (toString d) with
  | nil =>
    have hpos := toString_nat_length_pos d
    have hlen : (bytesOfString (toString d)).length = (toString d).toList.length := by
      simp [bytesOfString]
    have hzero : (toString d).toList.length = 0 := by rw [← hlen, hbs]; rfl
    omega
  | cons b0 rest =>
    have hmem : b0 ∈ bytesOfString (toString d) := by rw [hbs]; exact List.mem_cons_self ..
    rw [bytesOfString, List.mem_map] at hmem
    rcases hmem with ⟨c, hc, rfl⟩
    obtain ⟨hlo, hhi⟩ := toString_nat_digits d c hc
    have hlo' : 48 ≤ c.toNat := hlo
    have hhi' : c.toNat ≤ 57 := hhi
    refine ⟨BitVec.ofNat 8 c.toNat, rest, rfl, ?_, ?_⟩
    · intro heq
      have hto := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
      have h43 : (0x2b#8 : BitVec 8).toNat = 43 := rfl
      omega
    · intro heq
      have hto := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
      have h45 : (0x2d#8 : BitVec 8).toNat = 45 := rfl
      omega

/-! ## 4. Extended `DirReadEquiv` & Address-Parametric Whole-Process Contracts -/

/-- Extended bounded `init`/`send`/`recv` input domain (`bundleDir = "bundle"`) over arbitrary
`ValidAddressPair aA aB` and `PqxdhPartyInSpecDomainFor W aA aB st`. Subsumes `CliPqxdhInputs W`,
all non-canonical `recv` clauses (`pksmParseNone`, `untypedReject`, `matchingPathB`, `validMatch`,
`validOver`, `recvOverStdinCap`), and all flat-bundle `init` clauses (`initFiles`, `initOverFileCap`,
`initReject`). -/
@[expose] def CliExtendedInputsFor (W : PEParams) (i : Inputs) : Prop :=
  ∃ (aA aB : Address) (st : PqParty),
    ValidAddressPair aA aB ∧
    PqxdhPartyInSpecDomainFor W aA aB st ∧
    ((st.session = none ∧
        ∃ (extra : List (String × List (BitVec 8))) (t : List.Vector (BitVec 8) initiateTapeLen),
          (∀ f ∈ extra, (∃ name, normalizePath f.1 = [bundleDir, name]) ∧ f.2.length < 2 ^ 31) ∧
          (∀ f ∈ extra, LoadableFile f) ∧
          i = pqInitInputsFRawFor W aA aB st extra t) ∨
      (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
        m.length < 2 ^ 32 ∧ i = pqSendInputsFor W aA aB st m r) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256),
        c.length ≤ 2 ^ 32 ∧ i = pqRecvInputsFor W aA aB st c rc))

/-- Parametric directory read-equivalence framing on an arbitrary input domain `Dom`:
replacing `i₁` (`Dom i₁`) with an `InputsFsValid`, `FsReadEquiv` filesystem `i₂` (omitting empty
`.base-keys` and/or carrying untouched `public/*` files, with the same `argv` and `stdin`) yields
identical termination behavior, `OutcomeDirReadEquiv`-matching outcomes in both directions, and
preserves excused `SampleNTT` divergence. -/
@[expose] def CliDirReadEquivOn (Dom exc : Inputs → Prop) (run : CliRun) : Prop :=
  ∀ i₁ i₂ : Inputs,
    Dom i₁ →
    InputsFsValid i₂ →
    i₁.argv = i₂.argv →
    i₁.stdin = i₂.stdin →
    FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
    (∀ o₁, run i₁ = some o₁ →
      ∃ o₂, run i₂ = some o₂ ∧ OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂) ∧
    (∀ o₂, run i₂ = some o₂ →
      ∃ o₁, run i₁ = some o₁ ∧ OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂) ∧
    (run i₁ = none → exc i₁ → run i₂ = none ∧ exc i₂)

/-- Extended directory read-equivalence framing over all bounded `init`/`send`/`recv` inputs with
`bundleDir = "bundle"` and arbitrary `ValidAddressPair aA aB`. -/
@[expose] def CliExtendedDirReadEquiv (exc : Inputs → Prop) (run : CliRun) (W : PEParams) : Prop :=
  CliDirReadEquivOn (CliExtendedInputsFor W) exc run

private theorem bundleFilesFlat_and_loadable_publicBundle (b : PreKeyBundleFields) :
    (∀ f ∈ (publicBundleOf b).files bundleDir,
      (∃ name, normalizePath f.1 = [bundleDir, name]) ∧ f.2.length < 2 ^ 31) ∧
    (∀ f ∈ (publicBundleOf b).files bundleDir, LoadableFile f) := by
  have hnorm_b : ∀ name ∈ ["identity-key", "registration-id", "signed-pre-key",
      "kyber-pre-key", "one-time-pre-key"],
      normalizePath (bundleDir ++ "/" ++ name) = [bundleDir, name] ∧
      LoadablePath (bundleDir ++ "/" ++ name) := by
    intro name hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    unfold LoadablePath bundleDir
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have hmem_props : ∀ f ∈ (publicBundleOf b).files bundleDir,
      (∃ name, normalizePath f.1 = [bundleDir, name]) ∧
      LoadablePath f.1 ∧ f.2.length < 2 ^ 31 := by
    intro f hf
    unfold PublicBundle.files publicBundleOf at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl | rfl) | hopk
    · have hp := hnorm_b "identity-key" (by simp)
      refine ⟨⟨_, hp.1⟩, hp.2, ?_⟩
      simp [djbKey]
    · have hp := hnorm_b "registration-id" (by simp)
      refine ⟨⟨_, hp.1⟩, hp.2, ?_⟩
      simp [le32]
    · have hp := hnorm_b "signed-pre-key" (by simp)
      refine ⟨⟨_, hp.1⟩, hp.2, ?_⟩
      simp [le32, djbKey]
    · have hp := hnorm_b "kyber-pre-key" (by simp)
      refine ⟨⟨_, hp.1⟩, hp.2, ?_⟩
      simp [le32, CryptoVerification.E2E.kyberKey]
    · cases hbo : b.opk with
      | none => simp [hbo] at hopk
      | some ik =>
        rcases ik with ⟨id, k⟩
        simp only [hbo, Option.map_some, List.mem_singleton] at hopk
        subst hopk
        have hp := hnorm_b "one-time-pre-key" (by simp)
        refine ⟨⟨_, hp.1⟩, hp.2, ?_⟩
        simp [le32, djbKey]
  refine ⟨fun f hf => ⟨(hmem_props f hf).1, (hmem_props f hf).2.2⟩,
    fun f hf => ⟨(hmem_props f hf).2.1, by
      have hlt := (hmem_props f hf).2.2
      unfold Arm64.MAX_LFS_FILESIZE
      omega⟩⟩

theorem cliExtendedInputsFor_of_cliPqxdhInputs {W : PEParams} {i : Inputs}
    (h : CliPqxdhInputs W i) : CliExtendedInputsFor W i := by
  rcases h with ⟨st, hdom, hcases⟩
  refine ⟨partyAddress .A, partyAddress .B, st, validAddressPair_partyAddress,
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom, ?_⟩
  rcases hcases with ⟨hsess, b, t, rfl⟩ | ⟨m, r, hlt, rfl⟩ | ⟨c, rc, hlt, rfl⟩ |
      ⟨m, rc, hlt, rfl⟩ | ⟨c, rc, hlt, _, _, rfl⟩ | ⟨body, rc, hlt, _, rfl⟩
  · obtain ⟨hflat, hload⟩ := bundleFilesFlat_and_loadable_publicBundle b
    exact Or.inl ⟨hsess, (publicBundleOf b).files bundleDir, t, hflat, hload,
      (pqInitInputsFor_partyAddress W st b t).symm⟩
  · exact Or.inr (Or.inl ⟨m, r, hlt, (pqSendInputsFor_partyAddress W st m r).symm⟩)
  · exact Or.inr (Or.inr ⟨wireWhisper :: c, rc, by simp; omega,
      (pqRecvInputsFor_partyAddress W st (wireWhisper :: c) rc).symm⟩)
  · have hbytes_le : (wirePrekey :: m.bytes).length ≤ 2 ^ 32 := by
      have hm_le : m.bytes.length ≤ m.inner.length + 2047 := by
        unfold PreKeyMessageFields.bytes
          CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
        have h1 : (djbKey m.baseKey).length = 33 := by simp [djbKey]
        have h2 : (djbKey m.idPub).length = 33 := by simp [djbKey]
        have h3 : (CryptoVerification.E2E.kyberKey m.kyberCt).length = 1569 := by
          simp [CryptoVerification.E2E.kyberKey]
        have hvar_step : ∀ k n : Nat, n < 128 ^ (k + 1) →
            (CryptoGames.LibsignalSessionApi.Prost.varint n).length ≤ k + 1 := by
          intro k
          induction k with
          | zero =>
            intro n hlt'
            unfold CryptoGames.LibsignalSessionApi.Prost.varint
            have hn128 : n < 128 := by simpa using hlt'
            simp [hn128]
          | succ k ih =>
            intro n hlt'
            unfold CryptoGames.LibsignalSessionApi.Prost.varint
            split
            · simp
            · rw [List.length_cons]
              have hdiv : n / 128 < 128 ^ (k + 1) := by
                have hpow : 128 ^ (k + 1 + 1) = 128 * 128 ^ (k + 1) := by
                  rw [Nat.pow_succ, Nat.mul_comm]
                omega
              have hih := ih (n / 128) hdiv
              omega
        have hvar_lt32 : ∀ n : Nat, n < 2 ^ 32 →
            (CryptoGames.LibsignalSessionApi.Prost.varint n).length ≤ 5 := fun n hn =>
          hvar_step 4 n (by omega)
        have hkey_le1 : ∀ tag wt : Nat, tag < 16 → wt < 8 →
            (CryptoGames.LibsignalSessionApi.Prost.key tag wt).length ≤ 1 := fun tag wt ht hw => by
          unfold CryptoGames.LibsignalSessionApi.Prost.key CryptoGames.LibsignalSessionApi.Prost.varint
          have hlt' : 8 * tag + wt < 128 := by omega
          simp [hlt']
        have hu32_le : ∀ tag : Nat, tag < 16 → ∀ ov : Option (BitVec 32),
            (CryptoGames.LibsignalSessionApi.Prost.uint32Field tag ov).length ≤ 6 := by
          intro tag ht ov
          cases ov with
          | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
          | some v =>
            unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
            rw [List.length_append]
            have hk := hkey_le1 tag 0 ht (by decide)
            have hv := hvar_lt32 v.toNat v.isLt
            omega
        have hbytes_f : ∀ tag : Nat, tag < 16 → ∀ bs : List (BitVec 8), bs.length < 2 ^ 32 →
            (CryptoGames.LibsignalSessionApi.Prost.bytesField tag (some bs)).length ≤ 6 + bs.length := by
          intro tag ht bs hbs
          unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
          simp only [List.length_append]
          have hk := hkey_le1 tag 2 ht (by decide)
          have hv := hvar_lt32 bs.length hbs
          omega
        simp only [List.length_cons, List.length_append]
        have ha := hu32_le 1 (by decide) m.opkId
        have hb := hbytes_f 2 (by decide) (djbKey m.baseKey) (by omega)
        have hc := hbytes_f 3 (by decide) (djbKey m.idPub) (by omega)
        have hd := hbytes_f 4 (by decide) m.inner (by omega)
        have he := hu32_le 5 (by decide) (some m.regId)
        have hf := hu32_le 6 (by decide) (some m.spkId)
        have hg := hu32_le 7 (by decide) (some m.kpkId)
        have hh := hbytes_f 8 (by decide) (CryptoVerification.E2E.kyberKey m.kyberCt) (by omega)
        omega
      simp only [List.length_cons]
      omega
    exact Or.inr (Or.inr ⟨wirePrekey :: m.bytes, rc, hbytes_le,
      (pqRecvInputsFor_partyAddress W st (wirePrekey :: m.bytes) rc).symm⟩)
  · exact Or.inr (Or.inr ⟨c, rc, by omega, (pqRecvInputsFor_partyAddress W st c rc).symm⟩)
  · exact Or.inr (Or.inr ⟨wirePrekey :: body, rc, by simp; omega,
      (pqRecvInputsFor_partyAddress W st (wirePrekey :: body) rc).symm⟩)

theorem cliSpecPqxdhKeygen_of_for {exc : Inputs → Prop} {run : CliRun} {W : PEParams}
    (h : CliSpecPqxdhKeygenForOrExcusedAbort exc run W) :
    CliSpecPqxdhKeygenOrExcusedAbort exc run W :=
  fun P n hn t => h P (partyAddress P) n (validCliAddress_partyAddress P) hn t

/-- Address-parametric `CliSpecPqxdhOrExcusedAbort` for arbitrary valid `(aA, aB)`. -/
@[expose] def CliSpecPqxdhForOrExcusedAbort (exc : Inputs → Prop) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (aA aB : Address) : Prop :=
  ∀ st : PqParty, PqxdhPartyInSpecDomainFor W aA aB st →
    (∀ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen), st.session = none →
      OutcomeOrExcusedAbort exc run (pqInitInputsFor W aA aB st b t)
        (· = pqxdhExpectedOutcomeFor W aA aB (pqInitInputsFor W aA aB st b t)
          (pqInitModelFor X W st b t))) ∧
    (∀ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64), m.length < 2 ^ 32 →
      OutcomeOrExcusedAbort exc run (pqSendInputsFor W aA aB st m r)
        (· = if m.length > stdinCapBytes then
              .exited 2 [] (filesOf (pqSendInputsFor W aA aB st m r).files)
            else if m.length > maxPlaintextBytes then
              .exited 1 [] (filesOf (pqSendInputsFor W aA aB st m r).files)
            else
              pqxdhExpectedOutcomeFor W aA aB (pqSendInputsFor W aA aB st m r)
                (pqSendModelFor W aA aB st m r.toList))) ∧
    (∀ (c : List (BitVec 8)) (rc : BitVec 256), c.length < 2 ^ 32 →
      OutcomeOrExcusedAbort exc run (pqRecvInputsFor W aA aB st (wireWhisper :: c) rc)
        (· = if (wireWhisper :: c).length > stdinCapBytes then
              .exited 2 [] (filesOf (pqRecvInputsFor W aA aB st (wireWhisper :: c) rc).files)
            else
              pqxdhExpectedOutcomeFor W aA aB (pqRecvInputsFor W aA aB st (wireWhisper :: c) rc)
                (pqRecvWhisperModelFor W aA aB st c rc))) ∧
    (∀ (m : PreKeyMessageFields) (rc : BitVec 256), m.inner.length + 2048 < 2 ^ 32 →
      (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
      OutcomeOrExcusedAbort exc run (pqRecvInputsFor W aA aB st (wirePrekey :: m.bytes) rc)
        (· = if (wirePrekey :: m.bytes).length > stdinCapBytes then
              .exited 2 [] (filesOf (pqRecvInputsFor W aA aB st (wirePrekey :: m.bytes) rc).files)
            else
              pqxdhExpectedOutcomeFor W aA aB (pqRecvInputsFor W aA aB st (wirePrekey :: m.bytes) rc)
                (pqRecvPrekeyModelFor X W aA aB st m rc))) ∧
    (∀ (c : List (BitVec 8)) (rc : BitVec 256), c.length < 2 ^ 32 →
      c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
      OutcomeOrExcusedAbort exc run (pqRecvInputsFor W aA aB st c rc)
        (· = if c.length > stdinCapBytes then
              .exited 2 [] (filesOf (pqRecvInputsFor W aA aB st c rc).files)
            else
              .exited 1 [] (filesOf (pqRecvInputsFor W aA aB st c rc).files)))

/-- Address-parametric `CliSpecPqxdhNoMatchOrExcusedAbort` for arbitrary valid `(aA, aB)`. -/
@[expose] def CliSpecPqxdhNoMatchForOrExcusedAbort (exc : Inputs → Prop) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (aA aB : Address) : Prop :=
  ∀ st : PqParty, PqxdhPartyInSpecDomainFor W aA aB st →
    ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))), st.session = some (x, g) →
    ∀ (m : PreKeyMessageFields) (rc : BitVec 256), m.inner.length + 2048 < 2 ^ 32 →
      ¬ PqSessionMatches x g m →
      OutcomeOrExcusedAbort exc run (pqRecvInputsFor W aA aB st (wirePrekey :: m.bytes) rc)
        (fun o => if (wirePrekey :: m.bytes).length > stdinCapBytes then
            o = .exited 2 [] (filesOf (pqRecvInputsFor W aA aB st (wirePrekey :: m.bytes) rc).files)
          else
            OutcomeMatchesModelExceptPathFor W aA aB
              (pqRecvInputsFor W aA aB st (wirePrekey :: m.bytes) rc)
              (sessionFile (addrOfParty aA aB st.party.other))
              (pqRecvPrekeyModelFor X W aA aB { st with session := none } m rc) o)

end LibsignalBinary.Proofs.Cli.AddressParamDefs
