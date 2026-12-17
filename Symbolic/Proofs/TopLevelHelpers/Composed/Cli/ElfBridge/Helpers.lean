/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Cli.SpecDefs
public import LibsignalBinary.UntrustedSpecs.SignalSession.FilesExtParityDefs
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
import LibsignalBinary.UntrustedSpecs.Cli.Spec
import LibsignalBinary.UntrustedSpecs.SignalSession.FilesExtParity
import Symbolic.Proofs.Refinement.Composed.Cli.PksmParseEquiv
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg

/-!
# Parser, Bundle, and `OutcomeOrExcusedAbort` Helpers for the ELF Refinement Bridge

Connects the pure byte-level pre-key and flat-bundle parsers of `LibsignalBinary.UntrustedSpecs.Cli`
to the symbolic refinement specifications and provides `InputsEquiv` transport lemmas for
`OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf)`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers

open Arm64.Process (ElfImage)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey PublicKey SessionState SignalMessage currentVersion preKyberVersion
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives initiateTapeLen
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  CliReachesSampleNttStuck Inputs Outcome OutcomeOrExcusedAbort PqParty bundleDir cliProcessInputs
  cliRun decodeProto kyberOk kyberPayloadOf pkToE? pkVecTag? pksmParse pqInitInputs pqRecvInputs
  pqSendInputs
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PreKeyFields decodePreKey parsePreKey vec32)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot FilesVisible InputsEquiv PqFieldsMatch bundleSplitId bundleSplitSigned
  bundleU32 parseBundleFiles parseEcKey parseKyberKey pqRecvMatchingFieldsModel preKeyOfBody?
)
open LibsignalBinary.UntrustedSpecs.Cli (
  SessMatchesPm cliReachesSampleNttStuck_iff_of_inputsEquivRaw cliRun_eq_of_inputsEquivRaw
  normDjbKey normKyberKey ofLe32 parseBundleDir pqRecvMatchingPmModel pqSessionOf readU32LE splitId
  splitSigned
)
open LibsignalBinary.UntrustedSpecs.SignalSession (
  FilesVisibleRaw LoadableFile loadState_error_of_not_loadable_files
)
open Symbolic.Proofs.Refinement.Composed.Cli (
  decodePreKey_eq_map_decodeProto pksmParse_parsePreKey_cases protoToPreKeyMsg
)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  RegularFileList regularFileList_pqInitInputs regularFileList_pqRecvInputs
  regularFileList_pqSendInputs
)

/-- Default witness for `UnreachedPqxdhPrimitives` on non-`init`/non-`recvPrekey` branches. -/
def defaultExtras : UnreachedPqxdhPrimitives :=
  { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
    scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
    isValidDhTriple := fun _ _ _ => false }

/-! ## Flat-bundle directory parser equivalence -/

private theorem parseEcKey_eq_normDjbKey (bs : HwBytes) : parseEcKey bs = normDjbKey bs := by
  cases bs with
  | nil => rfl
  | cons t rest =>
    by_cases h1 : t = 5#8 <;> by_cases h2 : 32 ≤ rest.length <;>
      simp [parseEcKey, DY.Libsignal.PQXDH.Refinement.ecKeyParses, normDjbKey, h1, h2]

private theorem parseKyberKey_eq_normKyberKey (bs : HwBytes) :
    parseKyberKey bs = normKyberKey bs := by
  cases bs with
  | nil => rfl
  | cons t rest =>
    simp only [parseKyberKey, normKyberKey]
    by_cases ht : t = 8#8 ∧ rest.length = 1568 <;> [obtain ⟨rfl, _⟩ := ht; skip] <;> simp [*]

private theorem bundleU32_eq_readU32LE (bs : HwBytes) : bundleU32 bs = readU32LE bs := by
  match bs with
  | [_, _, _, _] => simp [bundleU32, readU32LE, ofLe32]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem bundleSplitId_eq_splitId (bs : HwBytes) : bundleSplitId bs = splitId bs := by
  match bs with
  | _ :: _ :: _ :: _ :: _ => simp [bundleSplitId, bundleU32, splitId, ofLe32]
  | [] | [_] | [_, _] | [_, _, _] => rfl

private theorem bundleSplitSigned_eq_splitSigned (bs : HwBytes) :
    bundleSplitSigned bs = splitSigned bs := by
  unfold bundleSplitSigned splitSigned
  rw [bundleSplitId_eq_splitId]
  cases splitId bs with
  | none => rfl
  | some p => by_cases hle : 64 ≤ p.2.length <;> simp [hle]

private def opkDirOpt (bs : HwBytes) : Option (Option (BitVec 32 × HwBytes)) :=
  if bs.isEmpty = true then some none else do
    let x ← splitId bs
    let opkKey ← normDjbKey x.2
    some (some (x.1, opkKey))

theorem parseBundleFiles_eq_parseBundleDir (d : DirectorySnapshot) :
    parseBundleFiles d = parseBundleDir d bundleDir := by
  have hopk : ∀ bs : HwBytes, (if bs.isEmpty = true then some none else do
      let x ← splitId bs; let opkKey ← normDjbKey x.2; some (some (x.1, opkKey))) =
      opkDirOpt bs := fun _ => rfl
  unfold parseBundleFiles parseBundleDir; dsimp only
  simp only [hopk, parseEcKey_eq_normDjbKey, parseKyberKey_eq_normKyberKey,
    bundleU32_eq_readU32LE, bundleSplitSigned_eq_splitSigned, bundleSplitId_eq_splitId]
  dsimp only [bind, Option.bind]
  rcases normDjbKey ((d (bundleDir ++ "/" ++ "identity-key")).getD []) with _ | _ <;>
    [rfl; dsimp only]
  rcases readU32LE ((d (bundleDir ++ "/" ++ "registration-id")).getD []) with _ | _ <;>
    [rfl; dsimp only]
  rcases splitSigned ((d (bundleDir ++ "/" ++ "signed-pre-key")).getD []) with
    _ | ⟨_, spkRaw, _⟩ <;> [rfl; dsimp only]
  rcases splitSigned ((d (bundleDir ++ "/" ++ "kyber-pre-key")).getD []) with
    _ | ⟨_, kpkRaw, _⟩ <;> [(cases normDjbKey spkRaw <;> rfl); dsimp only]
  rcases (d (bundleDir ++ "/" ++ "one-time-pre-key")).getD [] with _ | ⟨b, bs⟩
  · unfold opkDirOpt; cases normDjbKey spkRaw <;> cases normKyberKey kpkRaw <;> rfl
  · unfold opkDirOpt; dsimp only [bind, Option.bind]
    rcases splitId (b :: bs) with _ | ⟨_, r⟩
    · cases normDjbKey spkRaw <;> cases normKyberKey kpkRaw <;> rfl
    · dsimp only
      cases normDjbKey spkRaw <;> cases normKyberKey kpkRaw <;> cases normDjbKey r <;> rfl

/-! ## Pre-key parser and session-matching equivalences -/

private theorem pksmParse_some_inv {body : HwBytes} {pm : PreKeySignalMessage}
    (h : pksmParse body = some pm) :
    ∃ vb rest m,
      body = vb :: rest ∧
      ¬ ((vb >>> 4) < preKyberVersion ∨ currentVersion < (vb >>> 4)) ∧
      decodeProto rest = some m ∧
      kyberOk (vb >>> 4) m = true ∧
      pm.messageVersion = vb >>> 4 ∧
      pm.registrationId = m.registrationId.getD 0#32 ∧
      pm.kyberPayload = kyberPayloadOf m.kyberPreKeyId m.kyberCiphertext := by
  cases body with
  | nil => simp [pksmParse] at h
  | cons vb rest =>
    unfold pksmParse at h
    by_cases hver : (vb >>> 4) < preKyberVersion ∨ currentVersion < (vb >>> 4)
    · simp [hver] at h
    simp only [hver, ↓reduceIte] at h
    rcases hdec : decodeProto rest with _ | m; · simp [hdec] at h
    rw [hdec] at h
    rcases hbk : m.baseKey with _ | bk; · simp [hbk] at h
    rcases hik : m.identityKey with _ | ik; · simp [hbk, hik] at h
    rcases hmsg : m.message with _ | msg; · simp [hbk, hik, hmsg] at h
    rcases hsid : m.signedPreKeyId with _ | sid; · simp [hbk, hik, hmsg, hsid] at h
    simp only [hbk, hik, hmsg, hsid] at h
    cases hkyb : kyberOk (vb >>> 4) m; · simp [hkyb] at h
    simp only [hkyb, ↓reduceIte] at h
    rcases h1 : PublicKey.deserialize bk with _ | baseKey; · simp [h1] at h
    rcases h2 : PublicKey.deserialize ik with _ | idKey; · simp [h1, h2] at h
    rcases h3 : SignalMessage.tryFrom protoSignalCodec msg with _ | inner
    · simp [h1, h2, h3] at h
    simp only [h1, h2, h3, Option.some.injEq] at h; subst h
    exact ⟨vb, rest, m, rfl, hver, hdec, hkyb, rfl, rfl, rfl⟩

private theorem vec32_drop1_of_take33_eq {b : HwBytes} {v : List.Vector (BitVec 8) 32}
    (h : b.take 33 = 5#8 :: v.toList) : vec32 (b.drop 1) = v := by
  rcases v with ⟨l, hl⟩
  cases b with
  | nil => cases h
  | cons _ rest =>
    have hrest : rest.take 32 = l := (List.cons.inj h).2
    have hlen : 32 ≤ rest.length := by
      have := congrArg List.length hrest; rw [List.length_take, hl] at this; omega
    exact Subtype.ext (by
      change (rest ++ List.replicate 32 0#8).take 32 = l
      rw [List.take_append_of_le_length hlen, hrest])

theorem preKeyOfBody?_eq_pksmParse_bind_pkToE? (body : HwBytes) :
    preKeyOfBody? body = (pksmParse body).bind pkToE? := by
  rcases pksmParse_parsePreKey_cases body with ⟨hpm, hq⟩ | ⟨pm, q, hpm, hq, ha⟩
  · simp [preKeyOfBody?, hpm, hq]
  · obtain ⟨vb, rest, m, rfl, _, hdec, hkyb, hv_eq, hreg, hkp_eq⟩ := pksmParse_some_inv hpm
    have hraw : decodePreKey rest = some (protoToPreKeyMsg m) := by
      rw [decodePreKey_eq_map_decodeProto, hdec]; rfl
    unfold preKeyOfBody?
    rw [hq, List.drop_succ_cons, List.drop_zero, hraw, hpm]
    dsimp only [Option.bind]
    by_cases hv4 : pm.messageVersion = 4#8
    · have hqv4 : q.version = 4 := ha.version_eq.trans (by rw [hv4]; rfl)
      rw [hv_eq.symm.trans hv4] at hkyb
      have hnot3 : decide ((4#8 : BitVec 8) ≤ preKyberVersion) = false := by decide
      unfold kyberOk at hkyb
      rw [hnot3, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hkyb
      rcases hkid : m.kyberPreKeyId with _ | kid; · simp [hkid] at hkyb
      rcases hkct : m.kyberCiphertext with _ | kct; · simp [hkct] at hkyb
      have hkp : pm.kyberPayload = some { preKeyId := kid, ciphertext := kct } := by
        rw [hkp_eq, hkid, hkct]; rfl
      have hkid' : q.kyberPreKeyId = some kid := by rw [ha.kyberPreKeyId_eq, hkp]; rfl
      have hkct' : q.kyberCiphertext = some kct := by rw [ha.kyberCiphertext_eq, hkp]; rfl
      have hrhs : pkToE? pm =
          match pkVecTag? 8#8 1568 kct with
          | none => none
          | some ct =>
            some { regId := pm.registrationId, opkId := pm.preKeyId, spkId := pm.signedPreKeyId,
                   kpkId := kid, kyberCt := ct, baseKey := pm.baseKey.bytes,
                   idPub := pm.identityKey.publicKey.bytes, inner := pm.message.serialized } := by
        unfold pkToE?; rw [hv4, hkp]; rfl
      rw [hqv4, hkid', hkct', hrhs]
      simp only [↓reduceIte]
      cases kct with
      | nil => rfl
      | cons t ct =>
        dsimp only [pkVecTag?]
        have hreg' : (protoToPreKeyMsg m).registrationId.getD 0 = pm.registrationId := hreg.symm
        rw [hreg', ha.preKeyId_eq, ha.signedPreKeyId_eq,
          vec32_drop1_of_take33_eq ha.baseKey_take33_eq,
          vec32_drop1_of_take33_eq ha.identityKey_take33_eq, ha.message_serialized_eq]
        split <;> rfl
    · have hqv4 : q.version ≠ 4 := fun h =>
        hv4 (BitVec.eq_of_toNat_eq (by simpa using ha.version_eq.symm.trans h))
      unfold pkToE?; simp [hqv4, hv4]

theorem pqFieldsMatch_iff_sessMatchesPm (x : RecordExtras) (g : GhostState HwBytes)
    {body : HwBytes} {q : PreKeyFields} {pm : PreKeySignalMessage}
    (hq : parsePreKey body = some q) (hpm : pksmParse body = some pm) :
    PqFieldsMatch x g q ↔ SessMatchesPm (pqSessionOf x g) pm := by
  rcases pksmParse_parsePreKey_cases body with ⟨hnone, _⟩ | ⟨pm', q', hpm', hq', ha⟩
  · cases hpm.symm.trans hnone
  · cases hpm.symm.trans hpm'; cases hq.symm.trans hq'
    obtain ⟨_, _, _, _, hver, _, _, hv_eq, _, _⟩ := pksmParse_some_inv hpm
    have hv34 : pm.messageVersion = 3#8 ∨ pm.messageVersion = 4#8 := by
      have h1 : ¬ (pm.messageVersion).toNat < 3 := fun hlt =>
        hver (.inl (BitVec.lt_def.mpr (hv_eq ▸ hlt)))
      have h2 : ¬ 4 < (pm.messageVersion).toNat := fun hgt =>
        hver (.inr (BitVec.lt_def.mpr (hv_eq ▸ hgt)))
      have : pm.messageVersion.toNat = 3 ∨ pm.messageVersion.toNat = 4 := by omega
      rcases this with h | h <;>
        [exact .inl (BitVec.eq_of_toNat_eq (by simpa using h));
         exact .inr (BitVec.eq_of_toNat_eq (by simpa using h))]
    unfold PqFieldsMatch SessMatchesPm pqSessionOf; dsimp only
    rw [ha.baseKey_take33_eq, ha.version_eq, and_comm]
    refine and_congr_left' ?_
    rcases hv34 with hv | hv <;> (rw [hv]; unfold SessionState.version; split <;>
      [exact (by rename_i h0; rw [h0]; decide);
       exact ⟨fun h => BitVec.eq_of_toNat_eq (by simpa using h), fun h => by rw [h]; rfl⟩])

theorem pqRecvMatchingFieldsModel_eq_pqRecvMatchingPmModel (P : PEParams)
    (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
    {body : HwBytes} {q : PreKeyFields} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hq : parsePreKey body = some q) (hpm : pksmParse body = some pm) :
    pqRecvMatchingFieldsModel P st x g q rc = pqRecvMatchingPmModel P st x g pm rc := by
  rcases pksmParse_parsePreKey_cases body with ⟨hnone, _⟩ | ⟨pm', q', hpm', hq', ha⟩
  · cases hpm.symm.trans hnone
  · cases hpm.symm.trans hpm'; cases hq.symm.trans hq'
    have hik : (⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ : IdentityKey) = pm.identityKey := by
      rcases pm with ⟨_, _, _, _, _, _, ⟨⟨ikBytes⟩⟩, _, _⟩
      exact congrArg (fun v => (⟨⟨v⟩⟩ : IdentityKey))
        (vec32_drop1_of_take33_eq ha.identityKey_take33_eq)
    unfold pqRecvMatchingFieldsModel pqRecvMatchingPmModel
    rw [hik, ha.inner_eq]; rfl

/-! ## `FilesVisibleRaw`, `LoadableFile`, and `OutcomeOrExcusedAbort` transport -/

theorem filesVisibleRaw_of_filesVisible {files : List (String × HwBytes)}
    (h : FilesVisible files) : FilesVisibleRaw files :=
  fun f hf => ⟨(h f hf).1, (h f hf).2.1⟩

theorem loadableFiles_of_filesVisible {files : List (String × HwBytes)}
    (h : FilesVisible files) : ∀ f ∈ files, LoadableFile f :=
  fun f hf => ⟨⟨(h f hf).2.2.1, (h f hf).2.2.2.1⟩, (h f hf).2.2.2.2⟩

private theorem filesVisibleRaw_of_reg {files : List (String × HwBytes)}
    (h : RegularFileList files) : FilesVisibleRaw files :=
  fun f hf => ⟨(h f hf).1, (h f hf).2.1⟩

theorem filesVisibleRaw_pqInitInputs (P : PEParams) (st : PqParty)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    FilesVisibleRaw (pqInitInputs P st b t).files :=
  filesVisibleRaw_of_reg (regularFileList_pqInitInputs P st b t)

theorem filesVisibleRaw_pqSendInputs (P : PEParams) (st : PqParty) (m : HwBytes)
    (r : List.Vector (BitVec 8) 64) : FilesVisibleRaw (pqSendInputs P st m r).files :=
  filesVisibleRaw_of_reg (regularFileList_pqSendInputs P st m r)

theorem filesVisibleRaw_pqRecvInputs (P : PEParams) (st : PqParty) (c : HwBytes)
    (rc : BitVec 256) : FilesVisibleRaw (pqRecvInputs P st c rc).files :=
  filesVisibleRaw_of_reg (regularFileList_pqRecvInputs P st c rc)

private theorem loadableFiles_of_outcomeOrExcusedAbort {elf : ElfImage} {j : Inputs}
    {Pred : Outcome → Prop}
    (hup : OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) j Pred) :
    ∀ f ∈ j.files, LoadableFile f := by
  have hok : ∃ s0, elf.loadState (cliProcessInputs j) = .ok s0 := by
    rcases hup with ⟨_, hr, _⟩ | ⟨_, s0, _, hok, _⟩
    · unfold cliRun at hr; split_ifs at hr with hex
      obtain ⟨_, s0, hok, _⟩ := hex; exact ⟨s0, hok⟩
    · exact ⟨s0, hok⟩
  obtain ⟨s0, hok⟩ := hok
  by_contra hbad
  obtain ⟨_, herr⟩ := loadState_error_of_not_loadable_files (elf := elf) hbad
  rw [herr] at hok; cases hok

theorem exited_of_outcomeOrExcusedAbort_self {elf : ElfImage} {i : Inputs}
    {Pred : Outcome → Prop} {o : Outcome} (hr : cliRun elf i = some o)
    (hup : OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Pred) :
    Pred o := by
  rcases hup with ⟨_, hr', hp⟩ | ⟨hnone, _⟩
  · cases hr.symm.trans hr'; exact hp
  · cases hr.symm.trans hnone

theorem exited_of_outcomeOrExcusedAbort {elf : ElfImage} {i i₀ : Inputs}
    {Pred : Outcome → Prop} {o : Outcome} (hr : cliRun elf i = some o)
    (hup : OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₀ Pred)
    (heq : InputsEquiv i i₀) (hvis : FilesVisible i.files)
    (hvis₀ : FilesVisibleRaw i₀.files) : Pred o :=
  exited_of_outcomeOrExcusedAbort_self
    ((cliRun_eq_of_inputsEquivRaw elf heq (filesVisibleRaw_of_filesVisible hvis) hvis₀
      (loadableFiles_of_filesVisible hvis) (loadableFiles_of_outcomeOrExcusedAbort hup)).symm.trans
      hr) hup

theorem progress_of_outcomeOrExcusedAbort_self {elf : ElfImage} {i : Inputs}
    {Pred : Outcome → Prop}
    (hup : OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Pred) :
    cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i := by
  rcases hup with ⟨_, hr, _⟩ | ⟨_, hstuck⟩
  · exact .inl (by rw [hr]; exact Option.some_ne_none _)
  · exact .inr hstuck

theorem progress_of_outcomeOrExcusedAbort {elf : ElfImage} {i i₀ : Inputs}
    {Pred : Outcome → Prop}
    (hup : OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₀ Pred)
    (heq : InputsEquiv i i₀) (hvis : FilesVisible i.files)
    (hvis₀ : FilesVisibleRaw i₀.files) :
    cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i := by
  have hl₀ := loadableFiles_of_outcomeOrExcusedAbort hup
  have hv := filesVisibleRaw_of_filesVisible hvis
  have hl := loadableFiles_of_filesVisible hvis
  rcases hup with ⟨_, hr₀, _⟩ | ⟨_, hstuck₀⟩
  · exact .inl (by
      rw [cliRun_eq_of_inputsEquivRaw elf heq hv hvis₀ hl hl₀, hr₀]
      exact Option.some_ne_none _)
  · exact .inr ((cliReachesSampleNttStuck_iff_of_inputsEquivRaw elf heq hv hvis₀ hl hl₀).mpr hstuck₀)

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers
