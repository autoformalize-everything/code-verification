/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableCommon
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import Computational.Proofs.LibsignalCli.CliCapsCompleteness
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.Entry.CliPqDirRoundtrip
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import Computational.Proofs.LibsignalCli.Keygen.DirBridge
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA
import Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.SpecLemmas.Game.StatementPq
import Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256
import LibsignalBinary.UntrustedSpecs.Crypto.X25519
import LibsignalBinary.UntrustedSpecs.E2E.Pqxdh
import LibsignalBinary.UntrustedSpecs.SignalSession.FsFold
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
# Process-Boundary Well-Behavedness & Honest Roundtrip (`ProcessWellBehaved`)

**Checked by Lean.** Derives the L4-decoupled `CliProcessWellBehaved elf` property from whole-ELF
functional correctness `CliPqxdhElfCorrect elf` (`0 sorry`, `std3`-only):
1. `keygenTotal`: every `keygen <P> <n>` (`n ≤ 100`) exits `0` with empty `stdout`/`stderr`, up to
   `SampleNTT` seed divergence;
2. `gameTraceSilentAndTotal`: every trace in the support of `cliPqxdhExpFlaggedWithKeygen` satisfies
   `CliRunCallSilentAndTotal (cliRun elf) i` on every call (enforcing `cliRun elf i ≠ none`,
   `OutcomeMatchesProcess`, silence on `stderr`, empty `stdout` on non-zero exits and `keygen`/`init`
   calls, and zero OOM/faults), unless some call hits an excused `SampleNTT` abort;
3. `honestRoundtrip`: the 5-call honest flow `keygen A → keygen B → init A → send A m → recv B = m`
   exits `0` and recovers `m` verbatim (up to `SampleNTT` divergence and Kyber-1024 decapsulation
   failure).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.ProcessWellBehaved

open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey KeyPair MessageType
  OutgoingTripleRatchet PublicKey SessionState SignalMessage TripleRatchet currentVersion
  initializeInitiatorSession initializeRecipientSession rootCreateChain)
open _root_.CryptoGames.MLKEM (kyber1024KemKeyGen kyber1024KeyPair toByteVec)
open _root_.CryptoGames.Ratchet (clampScalar)
open _root_.CryptoGames.RFC7748 (x25519DecT x25519Dh x25519EncPt x25519EncT
  x25519PubFromSecretRef)
open _root_.CryptoGames.SM (GameState)
open _root_.CryptoGames.XEdDSA (realXeddsaPrims realXeddsaSign realXeddsaSignVec)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.LibsignalTripleRatchetRepr (utf8)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open CryptoVerification.E2E (
  BHDrvMode Bytes CliGameAdversary CliKeygenExcusedAbort KeygenCliDriverState KeygenCliDrvMT
  KeygenCliInst KeygenCliPartyState ModelDriverInstanceMeta PEParams PreKeyBundleFields
  PreKeyMessageFields RecordExtras ResponderPreKeySecrets UnreachedPqxdhPrimitives
  aesCbcDecrypt_aesCbcEncrypt' addrsOk_refl appendInitiateTape bhAlignTransForBob
  bhDecodePreKeyMsgE bhExpectedPreKeyMsg bhHdrOfPreKeyMsg bhMalformedPreKeyForBob bhNoExtWithSpqr cliDrvCtlKeygenM
  cliDrvImplKeygenM cliDrvKeygenAcceptNoOpkM cliDrvKeygenAcceptOpkM cliDrvKeygenInitiateM
  cliDrvKeygenKiM cliDrvKeygenStartM cliDrvSMKeygenM cliGameDrSpec cliGameSmSpec
  cliGameSpec cliKeygenAfter cliKeygenAllPaths cliKeygenConfigSpkS cliKeygenDirInputs
  cliKeygenInitInp cliKeygenInitM cliKeygenInputs cliKeygenLenOk cliKeygenPartyPaths
  cliKeygenReadBack cliKeygenReceiveM cliKeygenRecvInp cliKeygenRecvM cliKeygenRunLogged
  cliKeygenSchemeM cliKeygenSendInp cliKeygenSendM cliKeygenTapeLen cliOracleImplRM
  cliPqxdhExpFlaggedWithKeygen copyPublicBundle djbKey encodeRecordUnderExtras firstMessageBody
  honestBundle initiateInput initiateKemCoins initiateKeys_hdr_eq initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf keygenDirLookup keygenDrvGuard keygenMetaAfterSM
  keygenPartyAddress kyberKey liftQueryImplStateT2 liftStateT modelPrims modelPrimsWithKeygen
  modelPrims_aead_roundtrip modelPrims_x25519Base_ne_zero modelPrims_x25519_comm ofU8
  partyAddressName pksmRejectedAt_of_bhMalformedPreKeyForBob pqxdhSessionParams pqxdhSpqrSession realUnreachedPrims recvPrekeyState
  responderRecordExtras rootCreateChain_honest runCliKeygenDriverLogged sendWirePending
  signalMessage_new_firstMsg_length_lt signalWireShort_firstMsg toList_ne_replicate_zero toU8
  u8Vec u8Vec_vecU8 vecU8 vecU8_length vecU8_u8Vec_of_length wirePrekey wireWhisper
)
open Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas (cliReachesSampleNttStuck_imp_keygen)
open CryptoVerification.E2E.Abstract (keygenPrimitives realMathOracles)
open CryptoVerification.LibsignalCli.Readable (CliProcessWellBehaved CliRunCallSilentAndTotal
  keygenLastResortSeed)
open CryptoVerification.SignalSession (
  Address CliPqxdhElfCorrect CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen CliRun
  CliSpecDirReadEquiv CliSpecPqxdh CliSpecPqxdhKeygen CliSpecPqxdhKeygenOrExcusedAbort Cmd
  DirReadEquiv FsReadEquiv Inputs InputsFsValid KeygenPublicDir NoFiles Outcome
  OutcomeDirReadEquiv PksmRejectedAt PqKyberKey PqParty PqSessionMatches PqSignedKey PqStep
  PqxdhPartyInSpecDomain PublicBundle SameFiles addressFile baseKeysBytes baseKeysFile bundleDir
  cliProcessInputs cliRun coinsFile dirsFold encodeDir
  encodeDirForNoEmptyBaseKeys encodeKeygenOut encodeKeygenOutFor encodePublicDir fileCapBytes
  fileOfEntry filesFold filesOf fsView identityFile identityKeyPairFile isBaseKeysPath
  isPublicPath keygenTapeLen kyberRecordBytes lastResortKyberPreKeyFile lastResortUses le32
  markKyberUsed maxPlaintextBytes msgTypePreKey msgTypeWhisper observe oneTimeKyberPreKeyFile
  oneTimePreKeyFile oneTimeRecordBytes partyAddress partyDirs pqInitInputs pqInitModel
  pqKeygenExpectedOutcome pqKeygenInputs pqKeygenModel pqRecvInputs pqRecvPrekeyModel
  pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome preKeysNamedBy publicBundleOf
  publicIdentityKeyFile publicLastResortKyberPreKeyFile publicOneTimeKyberPreKeyFile
  publicOneTimePreKeyFile publicRegistrationIdFile publicSignedPreKeyFile realCrypto
  realPEParams realPEParamsWithKeygen registrationIdFile removeOpk sessionFile signedPreKeyFile
  signedRecordBytes stdinCapBytes stdioPaths stride4Bytes64 textBytes
)
open CryptoVerification.LibsignalCli.Entry (wfPq_step_r3)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_firstMessage_send_recv spqrPq_recvPanics_false_of_recv_ok
  spqrPq_sendPanics_false_of_send_some
)
open Computational.Proofs.LibsignalCli.CliCapsCompleteness (
  honest_send_ciphertext_le_stdinCap publicBundleOf_files_le_fileCap
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_commutes x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (CliSpecDirReadEquivTotal)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA (
  bhDecodePreKeyMsgE_eq_some_imp_kg bhDecodePreKeyMsgE_wirePrekey_kg norm_addressFile
  norm_baseKeysFile vecU8_u8Vec_of_len
)
open Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun (
  cliPqxdhExpFlaggedWithKeygen_agree cliSpecDirReadEquiv_patchRunWithKeygen
  cliSpecPq_patchRunWithKeygen cliSpecPqxdhKeygen_patchRunWithKeygen patchRunWithKeygen
  patchRunWithKeygen_eq_of_not
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey clampScalar_idem dh_base_ne_zero encT_injective tryFrom_new
  verifyMacWithAddresses_new
)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (x25519Ref_comm)
open LibsignalBinary.UntrustedSpecs.SignalSession (pqKeygenModel_inSpecDomain)

/-! ## 1. Directory, `FsReadEquiv`, `InputsFsValid`, and `KeygenDirInv` helpers -/

private theorem keygenDirLookup_cliKeygenReadBack_of_mem
    {paths : List String} (hnd : paths.Nodup)
    (fs : String → Option (List (BitVec 8))) {p : String} (hp : p ∈ paths) :
    keygenDirLookup (cliKeygenReadBack paths fs) p = fs p := by
  unfold cliKeygenReadBack keygenDirLookup
  have hrev_nd : paths.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hp_rev : p ∈ paths.reverse := List.mem_reverse.mpr hp
  rw [← List.filterMap_reverse]
  generalize paths.reverse = l at hrev_nd hp_rev
  induction l with
  | nil => cases hp_rev
  | cons q qs ih =>
      rw [List.nodup_cons] at hrev_nd
      rcases List.mem_cons.mp hp_rev with rfl | hmem
      · cases hfq : fs p with
        | none =>
            simp only [List.filterMap_cons, hfq, Option.map_none]
            have hnot : ∀ e ∈ qs.filterMap (fun r => (fs r).map fun bs => (r, bs)),
                (e.1 == p) = false := by
              intro e he
              rw [List.mem_filterMap] at he
              rcases he with ⟨r, hr, hmap⟩
              cases hfr : fs r with
              | none => simp [hfr] at hmap
              | some bs =>
                  simp only [hfr, Option.map_some, Option.some.injEq] at hmap
                  subst hmap
                  exact beq_eq_false_iff_ne.mpr fun h => hrev_nd.1 (h ▸ hr)
            have hfind : (qs.filterMap (fun r => (fs r).map fun bs => (r, bs))).find?
                (·.1 == p) = none := by
              rw [List.find?_eq_none]; intro e he; simp [hnot e he]
            simp [hfind]
        | some bs => simp [hfq]
      · have hne : (q == p) = false := beq_eq_false_iff_ne.mpr fun h => hrev_nd.1 (h ▸ hmem)
        cases hfq : fs q with
        | none => simp only [List.filterMap_cons, hfq, Option.map_none]; exact ih hrev_nd.2 hmem
        | some bs =>
            simp only [List.filterMap_cons, hfq, Option.map_some, List.find?_cons, hne]
            exact ih hrev_nd.2 hmem

private def kgRootNames : List String :=
  ["address", "identity-key-pair", "registration-id", "coins"]

private def kgSubDirs : List String :=
  ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

private def kgPubRootNames : List String :=
  ["identity-key", "registration-id"]

private def kgPubSubDirs : List String :=
  ["signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]

private def IsKeygenFsKey (k : Arm64.FsPath) : Prop :=
  (∃ r, k = [r] ∧ r ∈ kgRootNames) ∨
  (∃ d a, k = [d, a] ∧ d ∈ kgSubDirs) ∨
  (∃ r, k = ["public", r] ∧ r ∈ kgPubRootNames) ∨
  (∃ d a, k = ["public", d, a] ∧ d ∈ kgPubSubDirs)

private theorem isKeygenFsKey_nonEmpty {k : Arm64.FsPath} (hk : IsKeygenFsKey k) :
    k.isEmpty = false := by
  rcases hk with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl

private theorem isKeygenFsKey_not_stdio {k : Arm64.FsPath} (hk : IsKeygenFsKey k) :
    k ∉ stdioPaths.map Arm64.normalizePath := by
  have hexp : stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by
    decide
  rw [hexp]
  rcases hk with ⟨r, rfl, hr⟩ | ⟨d, a, rfl, _⟩ | ⟨r, rfl, _⟩ | ⟨d, a, rfl, _⟩
  · revert r hr; decide
  · simp
  · simp
  · simp

private theorem kgRoot_not_sub {r : String} (hr : r ∈ kgRootNames) :
    r ∉ kgSubDirs ∧ r ≠ "public" := by
  revert r hr; decide

private theorem kgPubRoot_not_pubSub {r : String} (hr : r ∈ kgPubRootNames) :
    r ∉ kgPubSubDirs := by
  revert r hr; decide

private theorem isKeygenFsKey_not_dropLast_prefix {k₁ k₂ : Arm64.FsPath}
    (hk₁ : IsKeygenFsKey k₁) (hk₂ : IsKeygenFsKey k₂) :
    k₁ ∉ (Arm64.FsPath.nonEmptyPrefixes k₂).dropLast := by
  rcases hk₂ with ⟨r₂, rfl, _⟩ | ⟨d₂, a₂, rfl, hd₂⟩ | ⟨r₂, rfl, _⟩ | ⟨d₂, a₂, rfl, hd₂⟩
  · intro hm; cases hm
  · show k₁ ∉ [[d₂]]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hk₁ with ⟨r₁, rfl, hr₁⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · intro h; injection h with h1; subst h1; exact (kgRoot_not_sub hr₁).1 hd₂
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  · show k₁ ∉ [["public"]]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hk₁ with ⟨r₁, rfl, hr₁⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · intro h; injection h with h1; exact (kgRoot_not_sub hr₁).2 h1
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  · show k₁ ∉ [["public"], ["public", d₂]]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hk₁ with ⟨r₁, rfl, hr₁⟩ | ⟨d₁, a₁, rfl, hd₁⟩ | ⟨r₁, rfl, hr₁⟩ | ⟨_, _, rfl, _⟩
    · rintro (h | h)
      · injection h with h1; exact (kgRoot_not_sub hr₁).2 h1
      · cases h
    · rintro (h | h)
      · cases h
      · injection h with h1 _; subst h1; exact absurd hd₁ (by decide)
    · rintro (h | h)
      · cases h
      · injection h with _ h2; injection h2 with h2; subst h2; exact kgPubRoot_not_pubSub hr₁ hd₂
    · rintro (h | h) <;> cases h

private theorem foldl_dir_entries_ne (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    (k : Arm64.FsPath) (hnin : k ∉ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k = fs.entries k := by
  induction prefs generalizing fs with
  | nil => rfl
  | cons p ps ih =>
      have hne : k ≠ p := fun he => hnin (by rw [he]; exact List.Mem.head _)
      rw [List.foldl_cons, ih _ (fun hm => hnin (List.Mem.tail _ hm))]
      simp only [Arm64.FsState.setEntry, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

private theorem filesFold_entries_miss_kg (suf : List (String × List (BitVec 8)))
    (fs : Arm64.FsState) (k : Arm64.FsPath) (hk : IsKeygenFsKey k)
    (hsuf : ∀ f ∈ suf, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ suf, k ≠ Arm64.normalizePath f.1) :
    (filesFold suf fs).entries k = fs.entries k := by
  induction suf generalizing fs with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨p, bs⟩
      have hp := hsuf (p, bs) (List.Mem.head _)
      have hne := hnin (p, bs) (List.Mem.head _)
      unfold filesFold at ih ⊢
      rw [List.foldl_cons,
        ih _ (fun x hx => hsuf x (List.Mem.tail _ hx)) (fun x hx => hnin x (List.Mem.tail _ hx))]
      simp only [Arm64.FsState.setFile, Arm64.FsState.setEntry, beq_false_of_ne hne,
        Bool.false_eq_true, ↓reduceIte]
      exact foldl_dir_entries_ne _ fs k (isKeygenFsKey_not_dropLast_prefix hk hp)

private theorem filesFold_entries_hit_kg (pre suf : List (String × List (BitVec 8)))
    (p : String) (bs : List (BitVec 8)) (fs : Arm64.FsState)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hsuf : ∀ f ∈ suf, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ suf, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    (filesFold (pre ++ (p, bs) :: suf) fs).entries (Arm64.normalizePath p) = some (.file bs) := by
  unfold filesFold
  rw [List.foldl_append, List.foldl_cons]
  change (filesFold suf _).entries (Arm64.normalizePath p) = some (.file bs)
  rw [filesFold_entries_miss_kg suf _ (Arm64.normalizePath p) hp hsuf hnin]
  simp [Arm64.FsState.setFile, Arm64.FsState.setEntry]

private theorem filesOf_eq_fileOfEntry_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p)) :
    filesOf files p = fileOfEntry ((filesFold files {}).entries (Arm64.normalizePath p)) := by
  unfold filesOf fsView
  simp only [isKeygenFsKey_not_stdio hp, ↓reduceIte]
  show fileOfEntry ((Arm64.Process.initFsState { files := files }).files p) = _
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, isKeygenFsKey_nonEmpty hp,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem filesOf_hit_kg (pre suf : List (String × List (BitVec 8)))
    (p : String) (bs : List (BitVec 8)) (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hsuf : ∀ f ∈ suf, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ suf, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf (pre ++ (p, bs) :: suf) p = some bs := by
  rw [filesOf_eq_fileOfEntry_kg _ p hp, filesFold_entries_hit_kg pre suf p bs {} hp hsuf hnin]
  rfl

private theorem filesOf_miss_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf files p = none := by
  rw [filesOf_eq_fileOfEntry_kg _ p hp, filesFold_entries_miss_kg files {} _ hp hfiles hnin]
  exact LibsignalBinary.UntrustedSpecs.SignalSession.NoFiles.base (Arm64.normalizePath p)

private theorem filesOf_append_kg_right (l₁ l₂ : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hl₂ : ∀ f ∈ l₂, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ l₂, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf (l₁ ++ l₂) p = filesOf l₁ p := by
  rw [filesOf_eq_fileOfEntry_kg _ p hp, filesOf_eq_fileOfEntry_kg l₁ p hp]
  unfold filesFold
  rw [List.foldl_append]
  change fileOfEntry ((filesFold l₂ (filesFold l₁ {})).entries (Arm64.normalizePath p)) = _
  rw [filesFold_entries_miss_kg l₂ _ _ hp hl₂ hnin]
  rfl

private theorem filesOf_of_not_isKeygenFsKey (files : List (String × List (BitVec 8))) (p : String)
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnot : ¬ IsKeygenFsKey (Arm64.normalizePath p)) :
    filesOf files p = none := by
  unfold filesOf fsView
  split
  · rfl
  · show fileOfEntry ((Arm64.Process.initFsState { files := files }).files p) = none
    simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
    split
    · rfl
    · change fileOfEntry ((filesFold files {}).entries (Arm64.normalizePath p)) = none
      suffices ∀ (fs : Arm64.FsState), fileOfEntry (fs.entries (Arm64.normalizePath p)) = none →
          fileOfEntry ((filesFold files fs).entries (Arm64.normalizePath p)) = none by
        exact this {} (LibsignalBinary.UntrustedSpecs.SignalSession.NoFiles.base _)
      induction files with
      | nil => intro fs hfs; exact hfs
      | cons hd tl ih =>
          intro fs hfs
          unfold filesFold at ih ⊢
          rw [List.foldl_cons]
          apply ih (fun x hx => hfiles x (List.Mem.tail _ hx))
          have hne : Arm64.normalizePath p ≠ Arm64.normalizePath hd.1 :=
            fun h => hnot (h ▸ hfiles hd (List.Mem.head _))
          simp only [Arm64.FsState.setFile, Arm64.FsState.setEntry, beq_false_of_ne hne,
            Bool.false_eq_true, ↓reduceIte]
          suffices ∀ (prefs : List Arm64.FsPath) (acc : Arm64.FsState),
              fileOfEntry (acc.entries (Arm64.normalizePath p)) = none →
              fileOfEntry ((prefs.foldl (fun a pref => a.setEntry pref (some .dir)) acc).entries
                (Arm64.normalizePath p)) = none by
            exact this _ fs hfs
          intro prefs
          induction prefs with
          | nil => intro acc hacc; exact hacc
          | cons q qs ihp =>
              intro acc hacc
              rw [List.foldl_cons]
              apply ihp
              simp only [Arm64.FsState.setEntry]
              split
              · rfl
              · exact hacc

private theorem filesOf_eq_last_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1)) :
    filesOf files p = (files.reverse.find?
      (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p)).map Prod.snd := by
  induction files using List.reverseRecOn with
  | nil =>
      rw [filesOf_miss_kg [] p hp hfiles (by simp)]; simp
  | append_singleton init e ih =>
      have hinit : ∀ f ∈ init, IsKeygenFsKey (Arm64.normalizePath f.1) :=
        fun f hf => hfiles f (List.mem_append_left _ hf)
      have he : IsKeygenFsKey (Arm64.normalizePath e.1) :=
        hfiles e (List.mem_append_right _ (List.Mem.head _))
      by_cases heq : Arm64.normalizePath e.1 = Arm64.normalizePath p
      · have h1 : filesOf (init ++ [e]) p = some e.2 := by
          rw [filesOf_eq_fileOfEntry_kg _ p hp]
          unfold filesFold
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [Arm64.FsState.setFile, Arm64.FsState.setEntry, heq, fileOfEntry]
        rw [h1]; simp [List.reverse_append, heq]
      · have h1 : filesOf (init ++ [e]) p = filesOf init p :=
          filesOf_append_kg_right init [e] p hp
            (by intro f hf; cases List.mem_singleton.mp hf; exact he)
            (by intro f hf; cases List.mem_singleton.mp hf; exact Ne.symm heq)
        rw [h1, ih hinit]; simp [List.reverse_append, beq_false_of_ne heq]

private theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
    String.toList_ofList, String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using
    congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

private theorem splitSlash_go_cons_ne {c : Char} (cur cs : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: cs) = AsmCore.splitSlash.go (c :: cur) cs := by
  conv_lhs => unfold AsmCore.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq; injection heq with hc' _; exact absurd hc' hc
  · rename_i c' cs' _ heq; injection heq with h1 h2; subst h1 h2; rfl

private theorem splitSlash_go_slash (cur cs : List Char) :
    AsmCore.splitSlash.go cur ('/' :: cs) = String.ofList cur.reverse :: AsmCore.splitSlash.go [] cs := by
  conv_lhs => unfold AsmCore.splitSlash.go
  rfl

private theorem splitSlash_go_prefix (cur pref rest : List Char) (h : ∀ c ∈ pref, c ≠ '/') :
    AsmCore.splitSlash.go cur (pref ++ rest) = AsmCore.splitSlash.go (pref.reverse ++ cur) rest := by
  induction pref generalizing cur with
  | nil => rfl
  | cons c tl ih =>
      rw [List.cons_append, splitSlash_go_cons_ne cur _ (h c List.mem_cons_self),
        ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
      simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_no_slash (cur cs : List Char) (h : ∀ c ∈ cs, c ≠ '/') :
    AsmCore.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)] := by
  induction cs generalizing cur with
  | nil => simp [AsmCore.splitSlash.go]
  | cons c tl ih =>
      rw [splitSlash_go_cons_ne cur tl (h c List.mem_cons_self),
        ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
      simp [List.reverse_cons, List.append_assoc]

private theorem toString_nat_chars_ne_slash_dot (a : Nat) :
    (∀ c ∈ (toString a).toList, c ≠ '/') ∧ (toString a).isEmpty = false ∧ toString a ≠ "." := by
  have hl : (toString a).toList = Nat.toDigits 10 a := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  have hne_nil : (toString a).toList ≠ [] := hl ▸ Nat.toDigits_ne_nil
  refine ⟨?_, ?_, ?_⟩
  · intro c hc heq; have hd := hdig c hc; subst heq; exact absurd hd (by decide)
  · cases h : (toString a).isEmpty
    · rfl
    · rw [String.isEmpty_iff] at h; exact absurd (congrArg String.toList h) hne_nil
  · intro heq
    have hdot : '.' ∈ (toString a).toList := by rw [heq]; decide
    exact absurd (hdig '.' hdot) (by decide)

private theorem norm_twoSeg_nat (dir : String)
    (hd_slash : ∀ c ∈ dir.toList, c ≠ '/') (hd_keep : (!dir.isEmpty && dir != ".") = true)
    (a : Nat) :
    Arm64.normalizePath (dir ++ "/" ++ toString a) = [dir, toString a] := by
  obtain ⟨hslash, hempty, hdot⟩ := toString_nat_chars_ne_slash_dot a
  have hgo : Arm64.splitSlash (dir ++ "/" ++ toString a) = [dir, toString a] := by
    unfold Arm64.splitSlash; simp only [String.toList_append]
    have hsl : "/".toList = ['/'] := by decide
    rw [hsl]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] dir.toList _ hd_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  unfold Arm64.normalizePath; rw [hgo]
  have hndot : (toString a != ".") = true := by rw [bne_iff_ne]; exact hdot
  simp only [List.filter_cons, List.filter_nil, hd_keep, hempty, hndot,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem norm_pubSub_nat (sub : String)
    (hs_slash : ∀ c ∈ sub.toList, c ≠ '/') (hs_keep : (!sub.isEmpty && sub != ".") = true)
    (a : Nat) :
    Arm64.normalizePath ("public/" ++ sub ++ "/" ++ toString a) = ["public", sub, toString a] := by
  obtain ⟨hslash, hempty, hdot⟩ := toString_nat_chars_ne_slash_dot a
  have hgo : Arm64.splitSlash ("public/" ++ sub ++ "/" ++ toString a) =
      ["public", sub, toString a] := by
    unfold Arm64.splitSlash; simp only [String.toList_append]
    have hpub : "public/".toList = "public".toList ++ ['/'] := by decide
    have hsl : "/".toList = ['/'] := by decide
    rw [hpub, hsl]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] "public".toList _ (fun _ hc h => absurd (h ▸ hc) (by decide)),
      splitSlash_go_slash,
      splitSlash_go_prefix [] sub.toList _ hs_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  unfold Arm64.normalizePath; rw [hgo]
  have hpub_keep : (!"public".isEmpty && "public" != ".") = true := by decide
  have hndot : (toString a != ".") = true := by rw [bne_iff_ne]; exact hdot
  simp only [List.filter_cons, List.filter_nil, hpub_keep, hs_keep, hempty, hndot,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem norm_identityKeyPairFile :
    Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] := by decide
private theorem norm_registrationIdFile :
    Arm64.normalizePath registrationIdFile = ["registration-id"] := by decide
private theorem norm_coinsFile :
    Arm64.normalizePath coinsFile = ["coins"] := by decide
private theorem norm_publicIdentityKeyFile :
    Arm64.normalizePath publicIdentityKeyFile = ["public", "identity-key"] := by decide
private theorem norm_publicRegistrationIdFile :
    Arm64.normalizePath publicRegistrationIdFile = ["public", "registration-id"] := by decide
private theorem norm_identityFile_party (P : Party) :
    Arm64.normalizePath (identityFile (partyAddressName P)) = ["identities", partyAddressName P] := by
  cases P <;> decide
private theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  have h1 : "1".toList = ['1'] := by decide
  have hd1 : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.mpr rfl
  simp [h1, hd1]
private theorem partyAddress_text (P : Party) :
    (partyAddress P).text = match P with
      | .A => "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"
      | .B => "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
  have hrepr1 : Nat.repr 1 = "1" := toString_one
  cases P <;> simp [partyAddress, Address.text, partyAddressName, hrepr1]
private theorem norm_sessionFile_party (P : Party) :
    Arm64.normalizePath (sessionFile (partyAddress P)) = ["sessions", (partyAddress P).text] := by
  unfold sessionFile; rw [partyAddress_text]; cases P <;> decide
private theorem norm_signedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
  have h : signedPreKeyFile i = "signed-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_twoSeg_nat "signed-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) i.toNat
private theorem norm_oneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
  have h : oneTimePreKeyFile i = "one-time-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_twoSeg_nat "one-time-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) i.toNat
private theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile i) = ["one-time-kyber-pre-keys", toString i.toNat] := by
  have h : oneTimeKyberPreKeyFile i = "one-time-kyber-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_twoSeg_nat "one-time-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) i.toNat
private theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat] := by
  have h : lastResortKyberPreKeyFile i = "last-resort-kyber-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_twoSeg_nat "last-resort-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) i.toNat
private theorem norm_publicSignedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicSignedPreKeyFile i) =
      ["public", "signed-pre-keys", toString i.toNat] := by
  have h : publicSignedPreKeyFile i = "public/" ++ "signed-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_pubSub_nat "signed-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) i.toNat
private theorem norm_publicOneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicOneTimePreKeyFile i) =
      ["public", "one-time-pre-keys", toString i.toNat] := by
  have h : publicOneTimePreKeyFile i = "public/" ++ "one-time-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_pubSub_nat "one-time-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) i.toNat
private theorem norm_publicOneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicOneTimeKyberPreKeyFile i) =
      ["public", "one-time-kyber-pre-keys", toString i.toNat] := by
  have h : publicOneTimeKyberPreKeyFile i =
      "public/" ++ "one-time-kyber-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_pubSub_nat "one-time-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) i.toNat
private theorem norm_publicLastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicLastResortKyberPreKeyFile i) =
      ["public", "last-resort-kyber-pre-keys", toString i.toNat] := by
  have h : publicLastResortKyberPreKeyFile i =
      "public/" ++ "last-resort-kyber-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_pubSub_nat "last-resort-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) i.toNat

private theorem toString_ne_baseKeys (a b : Nat) : toString a ≠ toString b ++ ".base-keys" := by
  intro h
  have hl := congrArg String.toList h
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true := fun c hc => by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hdot : '.' ∈ (toString b ++ ".base-keys").toList := by
    rw [String.toList_append]; exact List.mem_append_right _ (by decide)
  exact absurd (hdig '.' (hl ▸ hdot)) (by decide)

private theorem isKeygenFsKey_encodeDir (W : PEParams) (st : PqParty) :
    ∀ f ∈ encodeDir W st, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact Or.inl ⟨"identity-key-pair", norm_identityKeyPairFile, by decide⟩
    · exact Or.inl ⟨"registration-id", norm_registrationIdFile, by decide⟩
  · cases hp : st.peerId <;> simp [hp] at h2
    subst h2
    exact Or.inr (Or.inl ⟨"identities", partyAddressName st.party.other,
      norm_identityFile_party st.party.other, by decide⟩)
  · cases hs : st.session <;> simp [hs] at h3
    subst h3
    exact Or.inr (Or.inl ⟨"sessions", (partyAddress st.party.other).text,
      norm_sessionFile_party st.party.other, by decide⟩)
  · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"signed-pre-keys", toString i.toNat, norm_signedPreKeyFile i, by decide⟩)
  · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-pre-keys", toString i.toNat, norm_oneTimePreKeyFile i, by decide⟩)
  · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-kyber-pre-keys", toString i.toNat,
      norm_oneTimeKyberPreKeyFile i, by decide⟩)
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString i.toNat,
        norm_lastResortKyberPreKeyFile i, by decide⟩)
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys",
        norm_baseKeysFile i, by decide⟩)

private theorem isKeygenFsKey_encodeDirForNoEmptyBaseKeys (W : PEParams) (addr : Address)
    (st : PqParty) :
    ∀ f ∈ encodeDirForNoEmptyBaseKeys W addr st, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodeDirForNoEmptyBaseKeys at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact Or.inl ⟨"identity-key-pair", norm_identityKeyPairFile, by decide⟩
    · exact Or.inl ⟨"registration-id", norm_registrationIdFile, by decide⟩
  · cases hp : st.peerId <;> simp [hp] at h2
    subst h2
    exact Or.inr (Or.inl ⟨"identities", partyAddressName st.party.other,
      norm_identityFile_party st.party.other, by decide⟩)
  · cases hs : st.session <;> simp [hs] at h3
    subst h3
    exact Or.inr (Or.inl ⟨"sessions", (partyAddress st.party.other).text,
      norm_sessionFile_party st.party.other, by decide⟩)
  · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"signed-pre-keys", toString i.toNat, norm_signedPreKeyFile i, by decide⟩)
  · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-pre-keys", toString i.toNat, norm_oneTimePreKeyFile i, by decide⟩)
  · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-kyber-pre-keys", toString i.toNat,
      norm_oneTimeKyberPreKeyFile i, by decide⟩)
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, _, seen⟩, _, rfl⟩
    simp only [List.mem_cons] at hfl
    rcases hfl with rfl | htail
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString i.toNat,
        norm_lastResortKyberPreKeyFile i, by decide⟩)
    · split_ifs at htail with hse
      · cases htail
      · simp only [List.mem_singleton] at htail; subst htail
        exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys",
          norm_baseKeysFile i, by decide⟩)

private theorem isKeygenFsKey_encodePublicDir (pub : KeygenPublicDir) :
    ∀ f ∈ encodePublicDir pub, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodePublicDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((h1 | h2) | h3)
  · rcases h1 with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨"identity-key", norm_publicIdentityKeyFile, by decide⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨"registration-id", norm_publicRegistrationIdFile, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨"signed-pre-keys", toString pub.signedPreKey.1.toNat,
        norm_publicSignedPreKeyFile _, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨"last-resort-kyber-pre-keys", toString pub.lastResort.1.toNat,
        norm_publicLastResortKyberPreKeyFile _, by decide⟩))
  · rcases List.mem_map.mp h2 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨"one-time-pre-keys", toString i.toNat,
      norm_publicOneTimePreKeyFile i, by decide⟩))
  · rcases List.mem_map.mp h3 with ⟨⟨i, _, _⟩, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨"one-time-kyber-pre-keys", toString i.toNat,
      norm_publicOneTimeKyberPreKeyFile i, by decide⟩))

private theorem isKeygenFsKey_encodeKeygenOut (W : PEParams) (st : PqParty) (pub : KeygenPublicDir)
    (coins : List (BitVec 8)) :
    ∀ f ∈ encodeKeygenOut W st pub coins, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodeKeygenOut encodeKeygenOutFor at hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (rfl | h2) | h3
  · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  · exact isKeygenFsKey_encodeDirForNoEmptyBaseKeys W _ st f h2
  · exact isKeygenFsKey_encodePublicDir pub f h3

private theorem isKeygenFsKey_cliKeygenAllPaths (n : Nat) :
    ∀ p ∈ cliKeygenAllPaths n, IsKeygenFsKey (Arm64.normalizePath p) := by
  intro p hp
  unfold cliKeygenAllPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact Or.inl ⟨"identity-key-pair", norm_identityKeyPairFile, by decide⟩
    · exact Or.inl ⟨"registration-id", norm_registrationIdFile, by decide⟩
    · exact Or.inr (Or.inl ⟨"signed-pre-keys", toString (1#32 : BitVec 32).toNat,
        norm_signedPreKeyFile 1#32, by decide⟩)
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString (1#32 : BitVec 32).toNat,
        norm_lastResortKyberPreKeyFile 1#32, by decide⟩)
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys",
        toString (1#32 : BitVec 32).toNat ++ ".base-keys", norm_baseKeysFile 1#32, by decide⟩)
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-pre-keys", _, norm_oneTimePreKeyFile _, by decide⟩)
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-kyber-pre-keys", _, norm_oneTimeKyberPreKeyFile _, by decide⟩)
  · rcases h4 with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨"identity-key", norm_publicIdentityKeyFile, by decide⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨"registration-id", norm_publicRegistrationIdFile, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨"signed-pre-keys", _, norm_publicSignedPreKeyFile 1#32, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨"last-resort-kyber-pre-keys", _,
        norm_publicLastResortKyberPreKeyFile 1#32, by decide⟩))
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨"one-time-pre-keys", _, norm_publicOneTimePreKeyFile _, by decide⟩))
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨"one-time-kyber-pre-keys", _,
      norm_publicOneTimeKyberPreKeyFile _, by decide⟩))

private theorem isKeygenFsKey_cliKeygenPartyPaths (P : Party) (n : Nat) :
    ∀ p ∈ cliKeygenPartyPaths P n, IsKeygenFsKey (Arm64.normalizePath p) := by
  intro p hp
  unfold cliKeygenPartyPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | h3
  · exact Or.inr (Or.inl ⟨"identities", partyAddressName P.other,
      norm_identityFile_party P.other, by decide⟩)
  · exact Or.inr (Or.inl ⟨"sessions", (partyAddress P.other).text,
      norm_sessionFile_party P.other, by decide⟩)
  · exact isKeygenFsKey_cliKeygenAllPaths n p h3

private theorem cliKeygenAllPaths_norm_nodup {n : Nat} (hn : n ≤ 100) :
    ((cliKeygenAllPaths n).map Arm64.normalizePath).Nodup := by
  have hnd_append : ∀ {α : Type} (l₁ l₂ : List α),
      l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup := fun l₁ l₂ h1 h2 hd =>
    List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
  have h1 : ([addressFile, identityKeyPairFile, registrationIdFile,
      signedPreKeyFile 1#32, lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32].map
      Arm64.normalizePath).Nodup := by
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
      norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
      norm_baseKeysFile, h1n, toString_one]
    decide
  have h2 : (((List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).map
      Arm64.normalizePath).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq; rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, norm_oneTimePreKeyFile, List.cons.injEq, true_and,
      and_true] at heq
    have hto := toString_nat_inj heq; simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto; omega
  have h3 : (((List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).map
      Arm64.normalizePath).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq; rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile, List.cons.injEq, true_and,
      and_true] at heq
    have hto := toString_nat_inj heq; simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto; omega
  have h4 : ([publicIdentityKeyFile, publicRegistrationIdFile,
      publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32].map
      Arm64.normalizePath).Nodup := by
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile,
      norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
      norm_publicLastResortKyberPreKeyFile, h1n, toString_one]
    decide
  have h5 : (((List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).map
      Arm64.normalizePath).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq; rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, norm_publicOneTimePreKeyFile, List.cons.injEq, true_and,
      and_true] at heq
    have hto := toString_nat_inj heq; simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto; omega
  have h6 : (((List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).map
      Arm64.normalizePath).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq; rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, norm_publicOneTimeKyberPreKeyFile, List.cons.injEq, true_and,
      and_true] at heq
    have hto := toString_nat_inj heq; simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto; omega
  unfold cliKeygenAllPaths; simp only [List.map_append]
  refine hnd_append _ _ (hnd_append _ _ (hnd_append _ _ (hnd_append _ _ (hnd_append _ _ h1 h2 ?_) h3 ?_) h4 ?_) h5 ?_) h6 ?_
  · intro x hx hmem; rw [List.map_map, List.mem_map] at hmem; rcases hmem with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hx
    simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
      norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
      norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h <;> simp at h
  · intro x hx hmem; rw [List.map_map, List.mem_map] at hmem; rcases hmem with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with h | h | h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx2; rcases hx2 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hj; simp at hj
  · intro x hx hmem
    simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile,
      norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
      norm_publicLastResortKyberPreKeyFile, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [List.mem_append] at hx
    rcases hx with (hx1 | hx2) | hx3
    · simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hmem with h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx2; rcases hx2 with ⟨j, _, rfl⟩
      simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hmem
      rcases hmem with h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx3; rcases hx3 with ⟨j, _, rfl⟩
      simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile] at hmem
      rcases hmem with h | h | h | h <;> simp at h
  · intro x hx hmem; rw [List.map_map, List.mem_map] at hmem; rcases hmem with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, norm_publicOneTimePreKeyFile, List.mem_append] at hx
    rcases hx with ((hx1 | hx2) | hx3) | hx4
    · simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with h | h | h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx2; rcases hx2 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hj; simp at hj
    · rw [List.map_map, List.mem_map] at hx3; rcases hx3 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile] at hj; simp at hj
    · simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile,
        norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
        norm_publicLastResortKyberPreKeyFile, List.mem_cons, List.not_mem_nil, or_false] at hx4
      rcases hx4 with h | h | h | h <;> simp at h
  · intro x hx hmem; rw [List.map_map, List.mem_map] at hmem; rcases hmem with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, norm_publicOneTimeKyberPreKeyFile, List.mem_append] at hx
    rcases hx with (((hx1 | hx2) | hx3) | hx4) | hx5
    · simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with h | h | h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx2; rcases hx2 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hj; simp at hj
    · rw [List.map_map, List.mem_map] at hx3; rcases hx3 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile] at hj; simp at hj
    · simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile,
        norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
        norm_publicLastResortKyberPreKeyFile, List.mem_cons, List.not_mem_nil, or_false] at hx4
      rcases hx4 with h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx5; rcases hx5 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_publicOneTimePreKeyFile] at hj; simp at hj

private theorem cliKeygenAllPaths_nodup {n : Nat} (hn : n ≤ 100) :
    (cliKeygenAllPaths n).Nodup :=
  List.Nodup.of_map Arm64.normalizePath (cliKeygenAllPaths_norm_nodup hn)

private theorem cliKeygenPartyPaths_norm_nodup (P : Party) {n : Nat} (hn : n ≤ 100) :
    ((cliKeygenPartyPaths P n).map Arm64.normalizePath).Nodup := by
  unfold cliKeygenPartyPaths
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, cliKeygenAllPaths_norm_nodup hn, ?_⟩
  · simp only [List.map_cons, List.map_nil, norm_identityFile_party,
      show keygenPartyAddress P.other = partyAddress P.other from rfl, norm_sessionFile_party,
      partyAddress_text]
    cases P <;> decide
  · intro a ha b hb hab; subst hab
    simp only [List.map_cons, List.map_nil, norm_identityFile_party,
      show keygenPartyAddress P.other = partyAddress P.other from rfl, norm_sessionFile_party,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [List.mem_map] at hb; rcases hb with ⟨q, hq, hqeq⟩
    unfold cliKeygenAllPaths at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
          norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hqeq <;>
        rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
      rw [norm_oneTimePreKeyFile] at hqeq; rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
      rw [norm_oneTimeKyberPreKeyFile] at hqeq; rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases h4 with rfl | rfl | rfl | rfl <;>
        simp only [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
          norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hqeq <;>
        rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩
      rw [norm_publicOneTimePreKeyFile] at hqeq; rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩
      rw [norm_publicOneTimeKyberPreKeyFile] at hqeq; rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq

private theorem filesOf_cliKeygenReadBack_of_norm_nodup {paths : List String}
    (hnd : (paths.map Arm64.normalizePath).Nodup)
    (hkeys : ∀ p ∈ paths, IsKeygenFsKey (Arm64.normalizePath p))
    (fs : String → Option (List (BitVec 8))) (p : String) :
    filesOf (cliKeygenReadBack paths fs) p =
      match paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
      | some q => fs q
      | none => none := by
  have hrb_keys : ∀ f ∈ cliKeygenReadBack paths fs, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    rw [cliKeygenReadBack, List.mem_filterMap] at hf; rcases hf with ⟨q, hq, hmap⟩
    cases hfq : fs q with
    | none => simp [hfq] at hmap
    | some bs => simp only [hfq, Option.map_some, Option.some.injEq] at hmap; subst hmap; exact hkeys q hq
  by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg _ p hpk hrb_keys]
    unfold cliKeygenReadBack; rw [← List.filterMap_reverse]
    have hrev_nd : (paths.reverse.map Arm64.normalizePath).Nodup := by
      simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
    have hfind_rev :
        paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) =
        paths.reverse.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) := by
      clear hrb_keys hkeys hpk
      induction paths with
      | nil => simp
      | cons hd tl ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          simp only [List.find?_cons, List.reverse_cons, List.find?_append]
          by_cases heq : Arm64.normalizePath hd == Arm64.normalizePath p
          · simp only [heq]
            have hnone : tl.reverse.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) = none := by
              rw [List.find?_eq_none]; intro q hq hqp
              exact hnd.1 (List.mem_map.mpr ⟨q, List.mem_reverse.mp hq, (eq_of_beq hqp).trans (eq_of_beq heq).symm⟩)
            rw [hnone]; simp
          · simp only [heq]
            rw [ih hnd.2 (by simpa [List.map_reverse] using List.nodup_reverse.mpr hnd.2)]
            cases tl.reverse.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) <;> simp
    rw [hfind_rev]; generalize paths.reverse = l at hrev_nd; clear hnd hkeys hrb_keys hfind_rev
    induction l with
    | nil => simp
    | cons hd tl ih =>
        rw [List.map_cons, List.nodup_cons] at hrev_nd
        by_cases heq : Arm64.normalizePath hd == Arm64.normalizePath p
        · simp only [List.find?_cons, heq]
          cases hfh : fs hd with
          | some bs => simp [hfh, heq]
          | none =>
              simp only [List.filterMap_cons, hfh, Option.map_none]
              have hnone : (tl.filterMap (fun q => (fs q).map fun bs => (q, bs))).find?
                  (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) = none := by
                rw [List.find?_eq_none]; intro e he hmatch
                rw [List.mem_filterMap] at he; rcases he with ⟨q, hq, hmap⟩
                cases hfq : fs q with
                | none => simp [hfq] at hmap
                | some bs =>
                    simp only [hfq, Option.map_some, Option.some.injEq] at hmap; subst hmap
                    exact hrev_nd.1 (List.mem_map.mpr ⟨q, hq, (eq_of_beq hmatch).trans (eq_of_beq heq).symm⟩)
              simp [hnone]
        · simp only [List.find?_cons, heq]
          cases hfh : fs hd with
          | none => simp only [List.filterMap_cons, hfh, Option.map_none]; exact ih hrev_nd.2
          | some bs => simp only [List.filterMap_cons, hfh, Option.map_some, List.find?_cons, heq]; exact ih hrev_nd.2
  · rw [filesOf_of_not_isKeygenFsKey _ p hrb_keys hpk]
    have hnone : paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) = none := by
      rw [List.find?_eq_none]; intro q hq hmatch; exact hpk (eq_of_beq hmatch ▸ hkeys q hq)
    simp [hnone]

private theorem filesOf_mem_of_norm_nodup {files : List (String × List (BitVec 8))}
    (hkeys : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnd : (files.map (fun f => Arm64.normalizePath f.1)).Nodup)
    {p : String} {bs : List (BitVec 8)} (hmem : (p, bs) ∈ files) :
    filesOf files p = some bs := by
  have hp := hkeys (p, bs) hmem
  rw [filesOf_eq_last_kg files p hp hkeys]
  have hrev_nd : (files.reverse.map (fun f => Arm64.normalizePath f.1)).Nodup := by
    simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
  have hrev_mem : (p, bs) ∈ files.reverse := List.mem_reverse.mpr hmem
  generalize files.reverse = l at hrev_nd hrev_mem
  induction l with
  | nil => cases hrev_mem
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hrev_nd
      rcases List.mem_cons.mp hrev_mem with rfl | htl
      · simp
      · have hne : (Arm64.normalizePath hd.1 == Arm64.normalizePath p) = false :=
          beq_eq_false_iff_ne.mpr fun h => hrev_nd.1 (List.mem_map.mpr ⟨(p, bs), htl, h.symm⟩)
        simp only [List.find?_cons, hne]; exact ih hrev_nd.2 htl

private theorem encodeKeygenOut_paths_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    (encodeKeygenOut W r.1 r.2 t.toList).map Prod.fst =
      [coinsFile, addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
       publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
      (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) := by
  unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
    encodePublicDir
  simp [List.map_map, Function.comp_def, List.append_assoc]

private theorem encodeKeygenOut_norm_nodup (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    ((encodeKeygenOut W r.1 r.2 t.toList).map (fun f => Arm64.normalizePath f.1)).Nodup := by
  dsimp only
  have hmap : (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
      (pqKeygenModel W xeddsaSign P n t).2 t.toList).map (fun f => Arm64.normalizePath f.1) =
      ((encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
        (pqKeygenModel W xeddsaSign P n t).2 t.toList).map Prod.fst).map Arm64.normalizePath := by
    rw [List.map_map]; rfl
  rw [hmap, encodeKeygenOut_paths_eq]
  have hall := cliKeygenAllPaths_norm_nodup hn
  have hsub : (([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
       publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
      (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).map
      Arm64.normalizePath).Nodup := by
    have hperm :
        ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
          (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
          [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
           publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).Sublist
        ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
          (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
          [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32, publicIdentityKeyFile,
           publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
           publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _
          (List.Sublist.append_left
            (List.Sublist.append_left
              (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _) _))))
    have hperm2 :
        List.Perm
          ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
            (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
            (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
            [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32, publicIdentityKeyFile,
             publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
             publicLastResortKyberPreKeyFile 1#32] ++
            (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
            (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
          (cliKeygenAllPaths n) := by
      unfold cliKeygenAllPaths
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
      have hcomm := List.perm_append_comm
        (l₁ := (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        (l₂ := [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32])
      simpa [List.append_assoc] using List.Perm.append_right
        ([publicIdentityKeyFile, publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
          publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        hcomm
    exact (hperm.map Arm64.normalizePath).nodup ((hperm2.map Arm64.normalizePath).nodup_iff.mpr hall)
  change (Arm64.normalizePath coinsFile ::
    ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
       publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
      (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).map
      Arm64.normalizePath).Nodup
  rw [List.nodup_cons]
  refine ⟨?_, hsub⟩
  rw [norm_coinsFile, List.mem_map]; rintro ⟨q, hq, hqeq⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rcases h1 with rfl | rfl | rfl | rfl <;>
      simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
        norm_signedPreKeyFile] at hqeq
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; simp [norm_oneTimePreKeyFile] at hqeq
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile] at hqeq
  · rcases h4 with rfl | rfl | rfl | rfl | rfl <;>
      simp [norm_lastResortKyberPreKeyFile, norm_publicIdentityKeyFile,
        norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
        norm_publicLastResortKyberPreKeyFile] at hqeq
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩; simp [norm_publicOneTimePreKeyFile] at hqeq
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩; simp [norm_publicOneTimeKyberPreKeyFile] at hqeq

private theorem keygenDirLookup_readBack_encodeKeygenOut (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {p : String} {bs : List (BitVec 8)}
    (hp_all : p ∈ cliKeygenAllPaths n)
    (hmem : (p, bs) ∈ encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
      (pqKeygenModel W xeddsaSign P n t).2 t.toList) :
    keygenDirLookup
      (cliKeygenReadBack (cliKeygenAllPaths n)
        (filesOf (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
          (pqKeygenModel W xeddsaSign P n t).2 t.toList))) p = some bs := by
  rw [keygenDirLookup_cliKeygenReadBack_of_mem (cliKeygenAllPaths_nodup hn) _ hp_all]
  exact filesOf_mem_of_norm_nodup (isKeygenFsKey_encodeKeygenOut W _ _ _)
    (encodeKeygenOut_norm_nodup W xeddsaSign P hn t) hmem

private theorem pqKeygenModel_pubIdentityKey_mem (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    (publicIdentityKeyFile, djbKey (keyPairOf W.C r.1.me.idPriv).publicKey.bytes) ∈
      encodeKeygenOut W r.1 r.2 t.toList := by
  unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir; simp

private theorem pqKeygenModel_signed_pub_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {spk : PqSignedKey} (hspk : (pqKeygenModel W xeddsaSign P n t).1.signed = [(1#32, spk)]) :
    (pqKeygenModel W xeddsaSign P n t).2.signedPreKey =
      (1#32, djbKey (keyPairOf W.C spk.priv).publicKey.bytes, spk.sig.toList) ∧
    spk.timestamp = 0#64 := by
  unfold pqKeygenModel at hspk ⊢; dsimp only at hspk ⊢
  injection hspk with h1; injection h1 with _ h2; subst h2; exact ⟨rfl, rfl⟩

private theorem pqKeygenModel_lastResort_pub_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {klr : PqKyberKey}
    (hklr : (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])]) :
    (pqKeygenModel W xeddsaSign P n t).2.lastResort =
      (1#32, kyberKey klr.pub, klr.sig.toList) ∧
    klr.timestamp = 0#64 := by
  unfold pqKeygenModel at hklr ⊢; dsimp only at hklr ⊢
  injection hklr with h1; injection h1 with _ h2; injection h2 with h3 _; subst h3; exact ⟨rfl, rfl⟩

private theorem copyPublicBundle_keygen_eq_publicBundleOf (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {spk : PqSignedKey} (hspk : (pqKeygenModel W xeddsaSign P n t).1.signed = [(1#32, spk)])
    {klr : PqKyberKey}
    (hklr : (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])])
    (opkIdx? : Option (Fin n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    let opkB? := opkIdx?.map fun o =>
      let opkSk := clampScalar (toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32))
      (BitVec.ofNat 32 (o.val + 1), (keyPairOf W.C opkSk).publicKey.bytes)
    let b : PreKeyBundleFields :=
      { idPub := (keyPairOf W.C r.1.me.idPriv).publicKey.bytes
        regId := r.1.me.regId
        spkId := 1#32
        spkPub := (keyPairOf W.C spk.priv).publicKey.bytes
        spkSig := spk.sig
        kpkId := 1#32
        kpkPub := klr.pub
        kpkSig := klr.sig
        opk := opkB? }
    copyPublicBundle dir (opkIdx?.map fun o => UInt32.ofNat (o.val + 1)) =
      some ((publicBundleOf b).files bundleDir) := by
  dsimp only
  have hpub_spk := (pqKeygenModel_signed_pub_eq W xeddsaSign P n t hspk).1
  have hpub_klr := (pqKeygenModel_lastResort_pub_eq W xeddsaSign P n t hklr).1
  have hlu_ik := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp) (pqKeygenModel_pubIdentityKey_mem W xeddsaSign P n t)
  have hlu_reg := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp)
    (show (publicRegistrationIdFile, le32 (pqKeygenModel W xeddsaSign P n t).1.me.regId) ∈ _ by
      unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir; simp)
  have hlu_spk := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp)
    (show (publicSignedPreKeyFile 1#32,
        le32 1#32 ++ djbKey (keyPairOf W.C spk.priv).publicKey.bytes ++ spk.sig.toList) ∈ _ by
      unfold encodeKeygenOut encodeKeygenOutFor encodePublicDir; rw [hpub_spk]; simp)
  have hlu_klr := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp)
    (show (publicLastResortKyberPreKeyFile 1#32,
        le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList) ∈ _ by
      unfold encodeKeygenOut encodeKeygenOutFor encodePublicDir; rw [hpub_klr]; simp)
  unfold copyPublicBundle
  rw [hlu_ik, hlu_reg, hlu_spk, hlu_klr]
  cases opkIdx? with
  | none => simp [publicBundleOf, PublicBundle.files]
  | some o =>
      have hbv : (UInt32.ofNat (o.val + 1)).toBitVec = BitVec.ofNat 32 (o.val + 1) := rfl
      have hp_opk : publicOneTimePreKeyFile (BitVec.ofNat 32 (o.val + 1)) ∈ cliKeygenAllPaths n := by
        unfold cliKeygenAllPaths; simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨o.val, List.mem_range.mpr o.isLt, rfl⟩)
      have hmem_opk : (publicOneTimePreKeyFile (BitVec.ofNat 32 (o.val + 1)),
          le32 (BitVec.ofNat 32 (o.val + 1)) ++ djbKey (keyPairOf W.C (clampScalar
            (toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32)))).publicKey.bytes) ∈
          encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
            (pqKeygenModel W xeddsaSign P n t).2 t.toList := by
        unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir
        simp only [List.mem_append, List.map_map, Function.comp_def, List.mem_map]
        exact Or.inr (Or.inl (Or.inr ⟨o.val, List.mem_range.mpr o.isLt, rfl⟩))
      have hlu_opk := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp_opk hmem_opk
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hbv, hlu_opk]
      simp [publicBundleOf, PublicBundle.files]

private theorem dirsFold_entries_set_dir_mono (dirs : List String) (fs : Arm64.FsState)
    (k : Arm64.FsPath) (h : fs.entries k = some .dir) :
    (dirsFold dirs fs).entries k = some .dir := by
  suffices ∀ (prefs : List Arm64.FsPath) (a : Arm64.FsState),
      a.entries k = some .dir →
      (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries k = some .dir by
    induction dirs generalizing fs with
    | nil => exact h
    | cons d ds ih => exact ih _ (this _ fs h)
  intro prefs
  induction prefs with
  | nil => intro a ha; exact ha
  | cons p ps ihp =>
      intro a ha; rw [List.foldl_cons]; apply ihp
      simp only [Arm64.FsState.setEntry]; split <;> [rfl; exact ha]

private theorem foldl_setDir_mem (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    {k : Arm64.FsPath} (hk : k ∈ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k = some .dir := by
  induction prefs generalizing fs with
  | nil => cases hk
  | cons p ps ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hk with rfl | htail
      · have h0 : (fs.setEntry k (some .dir)).entries k = some .dir := by
          simp [Arm64.FsState.setEntry]
        suffices ∀ (l : List Arm64.FsPath) (a : Arm64.FsState), a.entries k = some .dir →
            (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries k = some .dir by
          exact this ps _ h0
        intro l
        induction l with
        | nil => intro a ha; exact ha
        | cons q qs ihl =>
            intro a ha; rw [List.foldl_cons]; apply ihl
            simp only [Arm64.FsState.setEntry]; split <;> [rfl; exact ha]
      · exact ih _ htail

private theorem dirsFold_entries_of_mem_dir (dirs : List String) (fs : Arm64.FsState)
    {d : String} (hd : d ∈ dirs) {k : Arm64.FsPath}
    (hk : k ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) :
    (dirsFold dirs fs).entries k = some .dir := by
  induction dirs generalizing fs with
  | nil => cases hd
  | cons x xs ih =>
      unfold dirsFold at ih ⊢; rw [List.foldl_cons]
      rcases List.mem_cons.mp hd with rfl | htl
      · exact dirsFold_entries_set_dir_mono xs _ k (foldl_setDir_mem _ fs hk)
      · exact ih _ htl

private theorem dirsFold_entries_none_of_not_mem (dirs : List String) (fs : Arm64.FsState)
    {k : Arm64.FsPath} (hfs : fs.entries k = none)
    (hnot : ∀ d ∈ dirs, k ∉ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) :
    (dirsFold dirs fs).entries k = none := by
  induction dirs generalizing fs with
  | nil => exact hfs
  | cons x xs ih =>
      unfold dirsFold at ih ⊢; rw [List.foldl_cons]
      refine ih _ ?_ (fun d hd => hnot d (List.mem_cons_of_mem x hd))
      rw [foldl_dir_entries_ne _ fs k (hnot x List.mem_cons_self)]; exact hfs

private theorem dirsFold_partyDirs_keygen_none {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    {k : Arm64.FsPath} (hk : IsKeygenFsKey k) :
    (dirsFold dirs {}).entries k = none := by
  have hbase : ({} : Arm64.FsState).entries k = none := by
    change (if k.isEmpty then some Arm64.FsEntry.dir else none) = none
    rw [isKeygenFsKey_nonEmpty hk]; rfl
  refine dirsFold_entries_none_of_not_mem dirs {} hbase ?_
  intro d hd hmem
  have hd_all : d ∈ partyDirs ++ [bundleDir] := by
    rcases hdirs with rfl | rfl
    · exact List.mem_append_left _ hd
    · exact hd
  have hprefs : ∀ x ∈ partyDirs ++ [bundleDir],
      ∀ p ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath x),
      p ∈ [["identities"], ["sessions"], ["signed-pre-keys"], ["one-time-pre-keys"],
           ["one-time-kyber-pre-keys"], ["last-resort-kyber-pre-keys"], ["public"],
           ["public", "signed-pre-keys"], ["public", "one-time-pre-keys"],
           ["public", "one-time-kyber-pre-keys"], ["public", "last-resort-kyber-pre-keys"],
           ["bundle"]] := by decide
  have hkin := hprefs d hd_all k hmem
  rcases hk with ⟨r, rfl, hr⟩ | ⟨dir, a, rfl, hdir⟩ | ⟨r, rfl, hr⟩ | ⟨dir, a, rfl, _⟩
  · clear hprefs hd hd_all hmem hdirs dirs hbase; revert r hr hkin; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkin
    rcases hkin with h | h | h | h | h | h | h | h | h | h | h | h <;> simp at h
    · rcases h with ⟨rfl, _⟩; exact absurd hdir (by decide)
    · rcases h with ⟨rfl, _⟩; exact absurd hdir (by decide)
    · rcases h with ⟨rfl, _⟩; exact absurd hdir (by decide)
    · rcases h with ⟨rfl, _⟩; exact absurd hdir (by decide)
  · clear hprefs hd hd_all hmem hdirs dirs hbase; revert r hr hkin; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkin
    rcases hkin with h | h | h | h | h | h | h | h | h | h | h | h <;> simp at h

private def NoBundleFiles (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files, ∀ a, Arm64.normalizePath f.1 ≠ ["bundle", a]

private theorem dirsFold_subDir_eq_dir {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    {d : String} (hd : d ∈ kgSubDirs) (hb : dirs = partyDirs → d ≠ "bundle") :
    (dirsFold dirs {}).entries [d] = some .dir := by
  have hd_mem : d ∈ dirs := by
    rcases hdirs with rfl | rfl
    · have hne := hb rfl; revert d hd hne; decide
    · revert d hd; decide
  have hnorm : Arm64.normalizePath d = [d] := by clear hdirs dirs hb hd_mem; revert d hd; decide
  refine dirsFold_entries_of_mem_dir dirs {} hd_mem ?_
  rw [hnorm]; simp [Arm64.FsPath.nonEmptyPrefixes]

private def NotPubPath : Arm64.FsPath → Prop
  | "public" :: _ => False
  | _ => True

private theorem setFile_entries_ne (fs : Arm64.FsState) (p : String) (v : Option Arm64.FsEntry)
    (k : Arm64.FsPath) (hne : k ≠ Arm64.normalizePath p) :
    (fs.setFile p v).entries k = fs.entries k := by
  simp [Arm64.FsState.setFile, Arm64.FsState.setEntry, hne]

private theorem filesFold_non_keygen_eq_dirsFold {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (files : List (String × List (BitVec 8)))
    (hkeys : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hbun : dirs = partyDirs → NoBundleFiles files)
    {k : Arm64.FsPath} (hnot_kg : ¬ IsKeygenFsKey k) (hnot_pub : NotPubPath k) :
    (filesFold files (dirsFold dirs {})).entries k = (dirsFold dirs {}).entries k := by
  suffices ∀ (fs : Arm64.FsState),
      (∀ d ∈ kgSubDirs, (dirs = partyDirs → d ≠ "bundle") → fs.entries [d] = some .dir) →
      (filesFold files fs).entries k = fs.entries k by
    exact this (dirsFold dirs {}) (fun d hd hb => dirsFold_subDir_eq_dir hdirs hd hb)
  induction files with
  | nil => intro fs _; rfl
  | cons f rest ih =>
      intro fs hfs
      unfold filesFold at ih ⊢; rw [List.foldl_cons]
      have hf_kg := hkeys f (List.Mem.head _)
      have hne_f : k ≠ Arm64.normalizePath f.1 := fun h => hnot_kg (h ▸ hf_kg)
      have hstep_k : (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast.foldl
          (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile f.1 (some (.file f.2))).entries k =
          fs.entries k := by
        rw [setFile_entries_ne _ _ _ _ hne_f]
        by_cases hmem : k ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
        · rw [foldl_setDir_mem _ fs hmem]
          rcases hf_kg with ⟨r, hr, _⟩ | ⟨d, a, hda, hd⟩ | ⟨r, hr, _⟩ | ⟨d, a, hda, _⟩
          · rw [hr] at hmem; cases hmem
          · rw [hda] at hmem; change k ∈ [[d]] at hmem
            rw [List.mem_singleton] at hmem; subst hmem
            have hnb : dirs = partyDirs → d ≠ "bundle" := fun hdp hdb => by
              subst hdb; exact hbun hdp f (List.Mem.head _) a hda
            exact (hfs d hd hnb).symm
          · rw [hr] at hmem; change k ∈ [["public"]] at hmem
            rw [List.mem_singleton] at hmem; subst hmem; cases hnot_pub
          · rw [hda] at hmem; change k ∈ [["public"], ["public", d]] at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> cases hnot_pub
        · exact foldl_dir_entries_ne _ fs k hmem
      have hstep_dirs : ∀ d ∈ kgSubDirs, (dirs = partyDirs → d ≠ "bundle") →
          (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast.foldl
            (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile f.1 (some (.file f.2))).entries [d] =
            some .dir := by
        intro d hd hnb
        have hne_d : [d] ≠ Arm64.normalizePath f.1 := by
          rcases hf_kg with ⟨r, hr, hr'⟩ | ⟨_, _, hda, _⟩ | ⟨_, hr, _⟩ | ⟨_, _, hda, _⟩
          · rw [hr]; intro h; injection h with h1; subst h1; exact (kgRoot_not_sub hr').1 hd
          · rw [hda]; simp
          · rw [hr]; simp
          · rw [hda]; simp
        rw [setFile_entries_ne _ _ _ _ hne_d]
        suffices ∀ (l : List Arm64.FsPath) (a : Arm64.FsState), a.entries [d] = some .dir →
            (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries [d] = some .dir by
          exact this _ fs (hfs d hd hnb)
        intro l
        induction l with
        | nil => intro a ha; exact ha
        | cons q qs ihl =>
            intro a ha; rw [List.foldl_cons]; apply ihl
            simp only [Arm64.FsState.setEntry]; split <;> [rfl; exact ha]
      rw [ih (fun x hx => hkeys x (List.Mem.tail _ hx))
          (fun hdp x hx => hbun hdp x (List.Mem.tail _ hx)) _ hstep_dirs, hstep_k]

private theorem filesFold_keygen_not_dir (files : List (String × List (BitVec 8)))
    (fs : Arm64.FsState) {k : Arm64.FsPath} (hk : IsKeygenFsKey k)
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hfs : fs.entries k ≠ some .dir) :
    (filesFold files fs).entries k ≠ some .dir := by
  induction files generalizing fs with
  | nil => exact hfs
  | cons f rest ih =>
      unfold filesFold at ih ⊢; rw [List.foldl_cons]
      apply ih _ (fun x hx => hfiles x (List.Mem.tail _ hx))
      have hf := hfiles f (List.Mem.head _)
      by_cases hkeq : k = Arm64.normalizePath f.1
      · rw [hkeq]; simp [Arm64.FsState.setFile, Arm64.FsState.setEntry]
      · rw [setFile_entries_ne _ _ _ _ hkeq,
          foldl_dir_entries_ne _ fs k (isKeygenFsKey_not_dropLast_prefix hk hf)]
        exact hfs

private theorem option_fsEntry_eq_map_file {e : Option Arm64.FsEntry} (hnd : e ≠ some .dir) :
    e = (fileOfEntry e).map Arm64.FsEntry.file := by
  cases e with
  | none => rfl
  | some v => cases v with | dir => exact absurd rfl hnd | file bs => rfl

private theorem initFsState_files_keygen_eq {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (i : Inputs) (hdi : i.dirs = dirs)
    (hkeys : ∀ f ∈ i.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    {p : String} (hp : IsKeygenFsKey (Arm64.normalizePath p)) :
    (Arm64.Process.initFsState (cliProcessInputs i)).files p =
      (filesOf i.files p).map Arm64.FsEntry.file := by
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, isKeygenFsKey_nonEmpty hp,
    Bool.false_eq_true, ↓reduceIte]
  have hent : (Arm64.Process.initFsState (cliProcessInputs i)).entries (Arm64.normalizePath p) =
      (filesFold i.files (dirsFold dirs {})).entries (Arm64.normalizePath p) := by
    rw [← hdi]; rfl
  rw [hent]
  have hnd : (filesFold i.files (dirsFold dirs {})).entries (Arm64.normalizePath p) ≠ some .dir :=
    filesFold_keygen_not_dir i.files _ hp hkeys
      (by rw [dirsFold_partyDirs_keygen_none hdirs hp]; simp)
  rw [option_fsEntry_eq_map_file hnd]; congr 1
  rw [filesOf_eq_fileOfEntry_kg i.files p hp]
  exact (LibsignalBinary.UntrustedSpecs.SignalSession.SameFiles.filesFold_same
    (LibsignalBinary.UntrustedSpecs.SignalSession.NoFiles.sameFiles (LibsignalBinary.UntrustedSpecs.SignalSession.NoFiles.dirsFold_none dirs) LibsignalBinary.UntrustedSpecs.SignalSession.NoFiles.base) i.files) (Arm64.normalizePath p)

private theorem fsReadEquiv_of_dirReadEquiv_kg {i₁ i₂ : Inputs}
    (hdirs : i₁.dirs = i₂.dirs)
    (hdirs_shape : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir])
    (hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeys₂ : ∀ f ∈ i₂.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hbun : i₁.dirs = partyDirs → NoBundleFiles i₁.files ∧ NoBundleFiles i₂.files)
    (hdreq : DirReadEquiv (filesOf i₁.files) (filesOf i₂.files)) :
    FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
                (Arm64.Process.initFsState (cliProcessInputs i₂)) := by
  refine ⟨?_, ?_⟩
  · intro p hnpub hnbk
    by_cases hkg : IsKeygenFsKey (Arm64.normalizePath p)
    · rw [initFsState_files_keygen_eq hdirs_shape i₁ rfl hkeys₁ hkg,
        initFsState_files_keygen_eq hdirs_shape i₂ hdirs.symm hkeys₂ hkg,
        hdreq.1 p hnpub hnbk]
    · simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
      split
      · rfl
      · have hnot_pub : NotPubPath (Arm64.normalizePath p) := by
          unfold isPublicPath at hnpub
          cases h : Arm64.normalizePath p with
          | nil => trivial
          | cons hd tl =>
              rw [h] at hnpub
              by_cases heq : hd = "public"
              · subst heq; simp at hnpub
              · unfold NotPubPath; split
                · rename_i h'; injection h' with h1; exact absurd h1 heq
                · trivial
        change (filesFold i₁.files (dirsFold i₁.dirs {})).entries (Arm64.normalizePath p) =
          (filesFold i₂.files (dirsFold i₂.dirs {})).entries (Arm64.normalizePath p)
        rw [← hdirs,
          filesFold_non_keygen_eq_dirsFold hdirs_shape i₁.files hkeys₁ (fun h => (hbun h).1) hkg hnot_pub,
          filesFold_non_keygen_eq_dirsFold hdirs_shape i₂.files hkeys₂ (fun h => (hbun h).2) hkg hnot_pub]
  · intro idx
    have hkg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
      Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys",
        norm_baseKeysFile idx, by decide⟩)
    rw [initFsState_files_keygen_eq hdirs_shape i₁ rfl hkeys₁ hkg,
      initFsState_files_keygen_eq hdirs_shape i₂ hdirs.symm hkeys₂ hkg]
    have hbk := hdreq.2 idx
    cases h1 : filesOf i₁.files (baseKeysFile idx) <;>
      cases h2 : filesOf i₂.files (baseKeysFile idx) <;>
      simp only [h1, h2, Option.getD_none, Option.getD_some, Option.map_none, Option.map_some] at hbk ⊢
    · simp
    · exact Or.inr ⟨Or.inl trivial, Or.inr (by rw [← hbk])⟩
    · exact Or.inr ⟨Or.inr (by rw [hbk]), Or.inl trivial⟩
    · exact Or.inl (by rw [hbk])

private theorem hasLeadingSlash_append_nat (pre : String) (a : Nat)
    (hpre : pre.isEmpty = false) (hsl : Arm64.hasLeadingSlash pre = false) :
    Arm64.hasLeadingSlash (pre ++ toString a) = false := by
  unfold Arm64.hasLeadingSlash at hsl ⊢; rw [String.toList_append]
  cases hp : pre.toList with
  | nil =>
      have : pre.isEmpty = true := String.isEmpty_iff.mpr (by
        have := congrArg String.ofList hp; simpa using this)
      rw [this] at hpre; cases hpre
  | cons c cs => rw [hp] at hsl; simpa using hsl

private theorem append_slash_nonempty (s : String) : (s ++ "/").isEmpty = false := by
  cases h : (s ++ "/").isEmpty
  · rfl
  · rw [String.isEmpty_iff] at h
    have hlen := congrArg (fun x => x.toList.length) h
    have h1 : "/".toList.length = 1 := by decide
    rw [String.toList_append, List.length_append, h1] at hlen; simp at hlen

private theorem hasDotDot_false_of_no_dotdot_split {s : String}
    (h : ∀ seg ∈ Arm64.splitSlash s, seg ≠ "..") :
    Arm64.hasDotDot s = false := by
  unfold Arm64.hasDotDot; simp only [List.contains_eq_mem, decide_eq_false_iff_not]
  intro hmem; exact h ".." hmem rfl

private theorem loadable_twoSeg_nat (dir : String)
    (hd_slash : ∀ c ∈ dir.toList, c ≠ '/') (hd_ne : dir ≠ "..")
    (hd_lead : Arm64.hasLeadingSlash (dir ++ "/") = false) (a : Nat) :
    Arm64.hasLeadingSlash (dir ++ "/" ++ toString a) = false ∧
    Arm64.hasDotDot (dir ++ "/" ++ toString a) = false := by
  obtain ⟨hslash, _, _⟩ := toString_nat_chars_ne_slash_dot a
  refine ⟨hasLeadingSlash_append_nat (dir ++ "/") a (append_slash_nonempty dir) hd_lead, ?_⟩
  apply hasDotDot_false_of_no_dotdot_split
  have hgo : Arm64.splitSlash (dir ++ "/" ++ toString a) = [dir, toString a] := by
    unfold Arm64.splitSlash; simp only [String.toList_append]
    have hsl : "/".toList = ['/'] := by decide
    rw [hsl]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] dir.toList _ hd_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  rw [hgo]; intro seg hseg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl | rfl
  · exact hd_ne
  · intro heq
    have hdot : '.' ∈ (toString a).toList := by rw [heq]; decide
    have hl : (toString a).toList = Nat.toDigits 10 a := by
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
    exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hdot)) (by decide)

private theorem loadable_pubSub_nat (sub : String)
    (hs_slash : ∀ c ∈ sub.toList, c ≠ '/') (hs_ne : sub ≠ "..") (a : Nat) :
    Arm64.hasLeadingSlash ("public/" ++ sub ++ "/" ++ toString a) = false ∧
    Arm64.hasDotDot ("public/" ++ sub ++ "/" ++ toString a) = false := by
  obtain ⟨hslash, _, _⟩ := toString_nat_chars_ne_slash_dot a
  have hlead : Arm64.hasLeadingSlash ("public/" ++ sub ++ "/") = false := by
    unfold Arm64.hasLeadingSlash
    have hp : "public/".toList = 'p' :: "ublic/".toList := by decide
    simp only [String.toList_append, hp, List.cons_append]; rfl
  refine ⟨hasLeadingSlash_append_nat ("public/" ++ sub ++ "/") a
    (append_slash_nonempty ("public/" ++ sub)) hlead, ?_⟩
  apply hasDotDot_false_of_no_dotdot_split
  have hgo : Arm64.splitSlash ("public/" ++ sub ++ "/" ++ toString a) =
      ["public", sub, toString a] := by
    unfold Arm64.splitSlash; simp only [String.toList_append]
    have hpub : "public/".toList = "public".toList ++ ['/'] := by decide
    have hsl : "/".toList = ['/'] := by decide
    rw [hpub, hsl]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] "public".toList _ (fun _ hc h => absurd (h ▸ hc) (by decide)),
      splitSlash_go_slash,
      splitSlash_go_prefix [] sub.toList _ hs_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  rw [hgo]; intro seg hseg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl | rfl | rfl
  · decide
  · exact hs_ne
  · intro heq
    have hdot : '.' ∈ (toString a).toList := by rw [heq]; decide
    have hl : (toString a).toList = Nat.toDigits 10 a := by
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
    exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hdot)) (by decide)

private theorem loadable_cliKeygenPartyPaths (P : Party) (n : Nat) :
    ∀ p ∈ cliKeygenPartyPaths P n,
      Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  intro p hp
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · cases P <;> decide
  · change Arm64.hasLeadingSlash (sessionFile (partyAddress P.other)) = false ∧
      Arm64.hasDotDot (sessionFile (partyAddress P.other)) = false
    unfold sessionFile; rw [partyAddress_text]; cases P <;> decide
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact loadable_twoSeg_nat "signed-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) (by decide) _
    · exact loadable_twoSeg_nat "last-resort-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) (by decide) _
    · have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
      unfold baseKeysFile; rw [h1n, toString_one]; decide
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
    exact loadable_twoSeg_nat "one-time-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) (by decide) _
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
    exact loadable_twoSeg_nat "one-time-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) (by decide) _
  · rcases h4 with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact loadable_pubSub_nat "signed-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) _
    · exact loadable_pubSub_nat "last-resort-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) _
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩
    exact loadable_pubSub_nat "one-time-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) _
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩
    exact loadable_pubSub_nat "one-time-kyber-pre-keys" (fun _ hc h => absurd (h ▸ hc) (by decide)) (by decide) _

private theorem fileCapBytes_le_maxLfs : fileCapBytes ≤ Arm64.MAX_LFS_FILESIZE := by decide

private theorem inputsFsValid_of_keygenDir {P : Party} {n : Nat}
    {dir extra : List (String × List (BitVec 8))} {cmd : Cmd}
    {coins stdin : List (BitVec 8)}
    (hdir : ∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n ∧ f.2.length ≤ fileCapBytes)
    (hextra : ∀ f ∈ extra,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧
      f.2.length ≤ fileCapBytes)
    (hcmd : ∀ a d, cmd = .init a d → d = bundleDir)
    (hcoins : coins.length ≤ fileCapBytes) :
    InputsFsValid (cliKeygenDirInputs dir cmd extra coins stdin) := by
  unfold InputsFsValid cliKeygenDirInputs
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]; intro d hd; simp only [List.mem_append] at hd
    rcases hd with hpd | hcd
    · have hok : ∀ x ∈ partyDirs, (Arm64.hasLeadingSlash x || Arm64.hasDotDot x) = false := by
        decide
      simp [hok d hpd]
    · cases cmd with
      | init a dirB => simp only [List.mem_singleton] at hcd; rw [hcd, hcmd a dirB rfl]; decide
      | _ => simp at hcd
  · rw [List.any_eq_false]; intro f hf; simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with (h1 | h2) | rfl
    · obtain ⟨hp, hlen⟩ := hdir f h1
      obtain ⟨hL, hD⟩ := loadable_cliKeygenPartyPaths P n f.1 hp
      have hmax : f.2.length ≤ Arm64.MAX_LFS_FILESIZE := le_trans hlen fileCapBytes_le_maxLfs
      simp [hL, hD, hmax]
    · obtain ⟨hL, hD, hlen⟩ := hextra f h2
      have hmax : f.2.length ≤ Arm64.MAX_LFS_FILESIZE := le_trans hlen fileCapBytes_le_maxLfs
      simp [hL, hD, hmax]
    · have hL : Arm64.hasLeadingSlash coinsFile = false := by decide
      have hD : Arm64.hasDotDot coinsFile = false := by decide
      have hmax : coins.length ≤ Arm64.MAX_LFS_FILESIZE := le_trans hcoins fileCapBytes_le_maxLfs
      simp [hL, hD, hmax]

private def KeygenPartyShape (P : Party) (n : Nat) (st : PqParty) : Prop :=
  st.party = P ∧
  st.signed.map Prod.fst = [1#32] ∧
  st.oneTime.map Prod.fst = (List.range n).map (fun k => BitVec.ofNat 32 (k + 1)) ∧
  st.kyberOneTime.map Prod.fst = (List.range n).map (fun k => BitVec.ofNat 32 (k + 2)) ∧
  st.kyberLastResort.map Prod.fst = [1#32]

private def KeygenDirInv (W : PEParams) (P : Party) (n : Nat) (st : PqParty)
    (dir : List (String × List (BitVec 8))) : Prop :=
  KeygenPartyShape P n st ∧
  PqxdhPartyInSpecDomain W st ∧
  (∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n ∧ f.2.length ≤ fileCapBytes) ∧
  DirReadEquiv (filesOf (encodeDir W st)) (filesOf dir)

private theorem encodeDir_path_mem_partyPaths {W : PEParams} {P : Party} {n : Nat} {st : PqParty}
    (hsh : KeygenPartyShape P n st) :
    ∀ f ∈ encodeDir W st, f.1 ∈ cliKeygenPartyPaths P n := by
  obtain ⟨hP, hsig, hot, hkot, hklr⟩ := hsh
  intro f hf; unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  unfold cliKeygenPartyPaths cliKeygenAllPaths
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl <;> simp
  · cases hp : st.peerId <;> simp [hp] at h2; subst h2; rw [hP]; simp
  · cases hs : st.session <;> simp [hs] at h3; subst h3; rw [hP]
    exact List.mem_append_left _ (by simp [keygenPartyAddress, partyAddress])
  · rcases List.mem_map.mp h4 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi : i ∈ st.signed.map Prod.fst := List.mem_map.mpr ⟨(i, k), hmem, rfl⟩
    rw [hsig, List.mem_singleton] at hi; subst hi; simp
  · rcases List.mem_map.mp h5 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi : i ∈ st.oneTime.map Prod.fst := List.mem_map.mpr ⟨(i, k), hmem, rfl⟩
    rw [hot, List.mem_map] at hi; rcases hi with ⟨j, hj, rfl⟩
    simp only [List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))))
  · rcases List.mem_map.mp h6 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi : i ∈ st.kyberOneTime.map Prod.fst := List.mem_map.mpr ⟨(i, k), hmem, rfl⟩
    rw [hkot, List.mem_map] at hi; rcases hi with ⟨j, hj, rfl⟩
    simp only [List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))))
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, k, s⟩, hmem, rfl⟩
    have hi : i ∈ st.kyberLastResort.map Prod.fst := List.mem_map.mpr ⟨(i, k, s), hmem, rfl⟩
    rw [hklr, List.mem_singleton] at hi; subst hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl <;> simp

private theorem encodeDir_noBundle (W : PEParams) (st : PqParty) : NoBundleFiles (encodeDir W st) := by
  intro f hf a hbun; unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl <;>
      simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile] at hbun
  · cases hp : st.peerId <;> simp [hp] at h2; subst h2; simp [norm_identityFile_party] at hbun
  · cases hs : st.session <;> simp [hs] at h3; subst h3; simp [norm_sessionFile_party] at hbun
  · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_signedPreKeyFile] at hbun
  · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimePreKeyFile] at hbun
  · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile] at hbun
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl <;> simp [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hbun

private theorem partyPaths_noBundle (P : Party) (n : Nat)
    {dir : List (String × List (BitVec 8))}
    (hdir : ∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n) : NoBundleFiles dir := by
  intro f hf a hbun
  have hp := hdir f hf
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (h1 | h2) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rw [h1] at hbun; simp [norm_identityFile_party] at hbun
  · rw [h2] at hbun
    change Arm64.normalizePath (sessionFile (partyAddress P.other)) = _ at hbun
    simp [norm_sessionFile_party] at hbun
  · rcases h1 with h | h | h | h | h | h <;> rw [h] at hbun <;>
      simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
        norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hbun
  · rcases List.mem_map.mp h2 with ⟨k, _, h⟩; rw [← h] at hbun; simp [norm_oneTimePreKeyFile] at hbun
  · rcases List.mem_map.mp h3 with ⟨k, _, h⟩; rw [← h] at hbun; simp [norm_oneTimeKyberPreKeyFile] at hbun
  · rcases h4 with h | h | h | h <;> rw [h] at hbun <;>
      simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hbun
  · rcases List.mem_map.mp h5 with ⟨k, _, h⟩; rw [← h] at hbun; simp [norm_publicOneTimePreKeyFile] at hbun
  · rcases List.mem_map.mp h6 with ⟨k, _, h⟩; rw [← h] at hbun; simp [norm_publicOneTimeKyberPreKeyFile] at hbun

private theorem dirReadEquiv_append_right {l₁ l₂ extra : List (String × List (BitVec 8))}
    (hkeys₁ : ∀ f ∈ l₁, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeys₂ : ∀ f ∈ l₂, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeysE : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hdreq : DirReadEquiv (filesOf l₁) (filesOf l₂)) :
    DirReadEquiv (filesOf (l₁ ++ extra)) (filesOf (l₂ ++ extra)) := by
  have hpoint : ∀ (l : List (String × List (BitVec 8)))
      (_ : ∀ f ∈ l, IsKeygenFsKey (Arm64.normalizePath f.1)) (p : String),
      filesOf (l ++ extra) p =
        match (extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p)).map Prod.snd with
        | some bs => some bs
        | none => filesOf l p := by
    intro l hkeys p
    by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
    · rw [filesOf_eq_last_kg (l ++ extra) p hp
            (fun f hf => (List.mem_append.mp hf).elim (hkeys f) (hkeysE f)),
          filesOf_eq_last_kg l p hp hkeys, List.reverse_append, List.find?_append]
      cases extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) <;> rfl
    · rw [filesOf_of_not_isKeygenFsKey (l ++ extra) p
            (fun f hf => (List.mem_append.mp hf).elim (hkeys f) (hkeysE f)) hp,
          filesOf_of_not_isKeygenFsKey l p hkeys hp]
      have hnone : extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) = none := by
        rw [List.find?_eq_none]; intro e he hmatch
        exact hp (eq_of_beq hmatch ▸ hkeysE e (List.mem_reverse.mp he))
      simp [hnone]
  refine ⟨?_, ?_⟩
  · intro p hnpub hnbk
    rw [hpoint l₁ hkeys₁ p, hpoint l₂ hkeys₂ p, hdreq.1 p hnpub hnbk]
  · intro idx
    rw [hpoint l₁ hkeys₁ (baseKeysFile idx), hpoint l₂ hkeys₂ (baseKeysFile idx)]
    cases (extra.reverse.find?
      (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath (baseKeysFile idx))).map Prod.snd with
    | some bs => rfl
    | none => exact hdreq.2 idx

private theorem isPublicPath_encodePublicDir (pub : KeygenPublicDir) :
    ∀ f ∈ encodePublicDir pub, isPublicPath f.1 = true := by
  intro f hf; unfold encodePublicDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  unfold isPublicPath
  rcases hf with ((h1 | h2) | h3)
  · rcases h1 with rfl | rfl | rfl | rfl <;>
      simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile]
  · rcases List.mem_map.mp h2 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_publicOneTimePreKeyFile]
  · rcases List.mem_map.mp h3 with ⟨⟨i, _, _⟩, _, rfl⟩; simp [norm_publicOneTimeKyberPreKeyFile]

private theorem baseKeys_norm_inj {i j : BitVec 32}
    (h : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath (baseKeysFile j)) : i = j := by
  rw [norm_baseKeysFile, norm_baseKeysFile] at h
  injection h with _ h2; injection h2 with h3
  have hst := congrArg String.toList h3
  simp only [String.toList_append, List.append_cancel_right_eq] at hst
  exact BitVec.eq_of_toNat_eq (toString_nat_inj (String.ext hst))

private theorem filesOf_encodeDir_eq_encodeKeygenOut_of_nonPublic (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    DirReadEquiv (filesOf (encodeDir W r.1)) (filesOf dir) := by
  dsimp only
  set r := pqKeygenModel W xeddsaSign P n t
  set encOut := encodeKeygenOut W r.1 r.2 t.toList
  have hkeys_out := isKeygenFsKey_encodeKeygenOut W r.1 r.2 t.toList
  have hnd_out := encodeKeygenOut_norm_nodup W xeddsaSign P hn t
  have hkeys_dir := isKeygenFsKey_encodeDir W r.1
  have hnd_all := cliKeygenAllPaths_norm_nodup hn
  have hkeys_all := isKeygenFsKey_cliKeygenAllPaths n
  have hst_shape : KeygenPartyShape P n r.1 := by
    unfold KeygenPartyShape r pqKeygenModel; simp [List.map_map, Function.comp_def]
  have hmem_iff : ∀ (p : String) (bs : List (BitVec 8)),
      isPublicPath p = false → ¬ isBaseKeysPath p →
      Arm64.normalizePath p ≠ Arm64.normalizePath coinsFile →
      ((p, bs) ∈ encodeDir W r.1 ↔ (p, bs) ∈ encOut) := by
    intro p bs hnpub hnbk hncoins
    have hpub_no : (p, bs) ∉ encodePublicDir r.2 := fun hm => by
      have htr := isPublicPath_encodePublicDir r.2 (p, bs) hm; rw [htr] at hnpub; cases hnpub
    have hcoins_no : (p, bs) ≠ (coinsFile, t.toList) := fun h =>
      hncoins (congrArg Arm64.normalizePath (congrArg Prod.fst h))
    obtain ⟨klr, hklr⟩ : ∃ klr, r.1.kyberLastResort = [(1#32, klr, [])] := ⟨_, rfl⟩
    have hbk_no : p ≠ baseKeysFile 1#32 := fun h => hnbk ⟨1#32, congrArg Arm64.normalizePath h⟩
    unfold encOut encodeKeygenOut encodeKeygenOutFor encodeDir encodeDirForNoEmptyBaseKeys
    rw [hklr]
    simp only [List.mem_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.isEmpty_nil, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false, hpub_no, hcoins_no, false_or,
      Prod.mk.injEq, hbk_no, false_and]
  have henc_paths : ((encodeDir W r.1).map Prod.fst) =
      [addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32] := by
    unfold r pqKeygenModel encodeDir; simp [List.map_map, Function.comp_def, List.append_assoc]
  have hencDir_nd : ((encodeDir W r.1).map (fun f => Arm64.normalizePath f.1)).Nodup := by
    have hsub2 : ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
        (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
        (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
        [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32]).Sublist
        ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
          (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
          [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32, publicIdentityKeyFile,
           publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
           publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.append_left
          (List.Sublist.append_left (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
            (List.nil_sublist _))) _) _))))
    have hperm2 : List.Perm
        ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
          (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
          [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32, publicIdentityKeyFile,
           publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
           publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        (cliKeygenAllPaths n) := by
      unfold cliKeygenAllPaths; simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
      have hcomm := List.perm_append_comm
        (l₁ := (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        (l₂ := [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32])
      simpa [List.append_assoc] using List.Perm.append_right
        ([publicIdentityKeyFile, publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
          publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        hcomm
    have hmap : (encodeDir W r.1).map (fun f => Arm64.normalizePath f.1) =
        ((encodeDir W r.1).map Prod.fst).map Arm64.normalizePath := by rw [List.map_map]; rfl
    rw [hmap, henc_paths]
    exact (hsub2.map Arm64.normalizePath).nodup ((hperm2.map Arm64.normalizePath).nodup_iff.mpr hnd_all)
  refine ⟨?_, ?_⟩
  · intro p hnpub hnbk
    rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd_all hkeys_all]
    cases hfind : (cliKeygenAllPaths n).find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
    | some q =>
        have hq_mem : q ∈ cliKeygenAllPaths n := List.mem_of_find?_eq_some hfind
        have hqp : Arm64.normalizePath q = Arm64.normalizePath p := by
          have h := List.find?_some hfind; exact beq_iff_eq.mp h
        have hq_npub : isPublicPath q = false := by unfold isPublicPath at hnpub ⊢; rw [hqp]; exact hnpub
        have hq_nbk : ¬ isBaseKeysPath q := fun ⟨i, hi⟩ => hnbk ⟨i, hqp ▸ hi⟩
        have hq_ncoins : Arm64.normalizePath q ≠ Arm64.normalizePath coinsFile := by
          intro hqeq; rw [norm_coinsFile] at hqeq
          unfold cliKeygenAllPaths at hq_mem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
          rcases hq_mem with (((((h1 | h2) | h3) | h4) | h5) | h6)
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
                norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hqeq
          · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; simp [norm_oneTimePreKeyFile] at hqeq
          · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile] at hqeq
          · rcases h4 with rfl | rfl | rfl | rfl <;>
              simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
                norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hqeq
          · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩; simp [norm_publicOneTimePreKeyFile] at hqeq
          · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩; simp [norm_publicOneTimeKyberPreKeyFile] at hqeq
        have hpk := hqp ▸ hkeys_all q hq_mem
        have hfiles_p_eq_q : filesOf (encodeDir W r.1) p = filesOf (encodeDir W r.1) q := by
          rw [filesOf_eq_last_kg _ p hpk hkeys_dir, filesOf_eq_last_kg _ q (hkeys_all q hq_mem) hkeys_dir, hqp]
        rw [hfiles_p_eq_q]; dsimp only
        cases hres : filesOf encOut q with
        | some bs =>
            have hres' := hres
            rw [filesOf_eq_last_kg encOut q (hkeys_all q hq_mem) hkeys_out] at hres'
            cases hf2 : encOut.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
            | none => simp [hf2] at hres'
            | some e =>
                simp only [hf2, Option.map_some, Option.some.injEq] at hres'; subst hres'
                have he_mem : e ∈ encOut := List.mem_reverse.mp (List.mem_of_find?_eq_some hf2)
                have he_eq : Arm64.normalizePath e.1 = Arm64.normalizePath q := by
                  have h := List.find?_some hf2; exact beq_iff_eq.mp h
                have he_npub : isPublicPath e.1 = false := by unfold isPublicPath at hq_npub ⊢; rw [he_eq]; exact hq_npub
                have he_nbk : ¬ isBaseKeysPath e.1 := fun ⟨i, hi⟩ => hq_nbk ⟨i, he_eq ▸ hi⟩
                have he_ncoins : Arm64.normalizePath e.1 ≠ Arm64.normalizePath coinsFile := he_eq ▸ hq_ncoins
                have he_dir : e ∈ encodeDir W r.1 := (hmem_iff e.1 e.2 he_npub he_nbk he_ncoins).mpr he_mem
                have hfe := filesOf_mem_of_norm_nodup hkeys_dir hencDir_nd he_dir
                rw [filesOf_eq_last_kg _ q (hkeys_all q hq_mem) hkeys_dir, ← he_eq,
                  ← filesOf_eq_last_kg _ e.1 (hkeys_dir e he_dir) hkeys_dir, hfe]
        | none =>
            by_contra hne
            cases h2 : filesOf (encodeDir W r.1) q with
            | none => exact hne h2
            | some bs =>
                rw [filesOf_eq_last_kg _ q (hkeys_all q hq_mem) hkeys_dir] at h2
                cases hf2 : (encodeDir W r.1).reverse.find?
                    (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
                | none => simp [hf2] at h2
                | some e =>
                    have he_mem : e ∈ encodeDir W r.1 := List.mem_reverse.mp (List.mem_of_find?_eq_some hf2)
                    have he_eq : Arm64.normalizePath e.1 = Arm64.normalizePath q := by
                      have h := List.find?_some hf2; exact beq_iff_eq.mp h
                    have he_npub : isPublicPath e.1 = false := by unfold isPublicPath at hq_npub ⊢; rw [he_eq]; exact hq_npub
                    have he_nbk : ¬ isBaseKeysPath e.1 := fun ⟨i, hi⟩ => hq_nbk ⟨i, he_eq ▸ hi⟩
                    have he_ncoins : Arm64.normalizePath e.1 ≠ Arm64.normalizePath coinsFile := he_eq ▸ hq_ncoins
                    have he_out : e ∈ encOut := (hmem_iff e.1 e.2 he_npub he_nbk he_ncoins).mp he_mem
                    have hfe := filesOf_mem_of_norm_nodup hkeys_out hnd_out he_out
                    rw [filesOf_eq_last_kg encOut q (hkeys_all q hq_mem) hkeys_out, ← he_eq,
                      ← filesOf_eq_last_kg encOut e.1 (hkeys_out e he_out) hkeys_out, hfe] at hres
                    cases hres
    | none =>
        have hnot_all : ∀ q ∈ cliKeygenAllPaths n, Arm64.normalizePath q ≠ Arm64.normalizePath p := by
          intro q hq heq; exact List.find?_eq_none.mp hfind q hq (beq_iff_eq.mpr heq)
        by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
        · refine filesOf_miss_kg (encodeDir W r.1) p hpk hkeys_dir ?_
          intro f hf heq
          have hf_fst : f.1 ∈ (encodeDir W r.1).map Prod.fst := List.mem_map_of_mem hf
          rw [henc_paths] at hf_fst
          have hf_in_all : f.1 ∈ cliKeygenAllPaths n := by
            unfold cliKeygenAllPaths
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf_fst ⊢
            rcases hf_fst with (((h1 | h2) | h3) | h4)
            · rcases h1 with h | h | h | h <;> rw [h] <;> simp
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
            · rcases h4 with h | h <;> rw [h] <;> simp
          exact hnot_all f.1 hf_in_all heq.symm
        · exact filesOf_of_not_isKeygenFsKey (encodeDir W r.1) p hkeys_dir hpk
  · intro idx
    rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd_all hkeys_all]
    have hbk_kg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
      Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys",
        norm_baseKeysFile idx, by decide⟩)
    by_cases h1 : idx = 1#32
    · subst h1
      have hdir_bk : filesOf (encodeDir W r.1) (baseKeysFile 1#32) = some [] := by
        have hmem : (baseKeysFile 1#32, ([] : List (BitVec 8))) ∈ encodeDir W r.1 := by
          unfold encodeDir r pqKeygenModel; simp [baseKeysBytes]
        exact filesOf_mem_of_norm_nodup hkeys_dir hencDir_nd hmem
      have hout_bk : filesOf encOut (baseKeysFile 1#32) = none := by
        refine filesOf_miss_kg encOut (baseKeysFile 1#32) hbk_kg hkeys_out ?_
        intro f hf heq
        have hmem_fst : f.1 ∈ encOut.map Prod.fst := List.mem_map_of_mem hf
        rw [show encOut.map Prod.fst = _ from encodeKeygenOut_paths_eq W xeddsaSign P n t] at hmem_fst
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_fst
        rcases hmem_fst with (((((ha | hb) | hc) | hd) | he) | hg)
        · rcases ha with h | h | h | h | h <;> rw [h] at heq <;>
            simp [norm_baseKeysFile, norm_coinsFile, norm_addressFile, norm_identityKeyPairFile,
              norm_registrationIdFile, norm_signedPreKeyFile] at heq
        · rcases List.mem_map.mp hb with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_baseKeysFile, norm_oneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hc with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_baseKeysFile, norm_oneTimeKyberPreKeyFile] at heq
        · rcases hd with h | h | h | h | h <;> rw [h] at heq
          · rw [norm_baseKeysFile, norm_lastResortKyberPreKeyFile] at heq
            injection heq with _ heq2; injection heq2 with heq3; exact toString_ne_baseKeys _ _ heq3.symm
          · simp [norm_baseKeysFile, norm_publicIdentityKeyFile] at heq
          · simp [norm_baseKeysFile, norm_publicRegistrationIdFile] at heq
          · simp [norm_baseKeysFile, norm_publicSignedPreKeyFile] at heq
          · simp [norm_baseKeysFile, norm_publicLastResortKyberPreKeyFile] at heq
        · rcases List.mem_map.mp he with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_baseKeysFile, norm_publicOneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hg with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_baseKeysFile, norm_publicOneTimeKyberPreKeyFile] at heq
      rw [hdir_bk]
      cases hfind : (cliKeygenAllPaths n).find?
          (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile 1#32)) with
      | none => rfl
      | some q =>
          have hqp : Arm64.normalizePath q = Arm64.normalizePath (baseKeysFile 1#32) := by
            have h := List.find?_some hfind; exact beq_iff_eq.mp h
          have hfq : filesOf encOut q = none := by
            rw [filesOf_eq_last_kg encOut q (hqp ▸ hbk_kg) hkeys_out, hqp,
              ← filesOf_eq_last_kg encOut (baseKeysFile 1#32) hbk_kg hkeys_out, hout_bk]
          dsimp only; rw [hfq]; rfl
    · have hdir_none : filesOf (encodeDir W r.1) (baseKeysFile idx) = none := by
        refine filesOf_miss_kg (encodeDir W r.1) (baseKeysFile idx) hbk_kg hkeys_dir ?_
        intro f hf heq
        have hmem_fst := encodeDir_path_mem_partyPaths hst_shape f hf
        unfold cliKeygenPartyPaths cliKeygenAllPaths at hmem_fst
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_fst
        rcases hmem_fst with (h | h) | (((((ha | hb) | hc) | hd) | he) | hg)
        · rw [h] at heq; simp [norm_baseKeysFile, norm_identityFile_party] at heq
        · rw [h] at heq
          change Arm64.normalizePath (baseKeysFile idx) = Arm64.normalizePath (sessionFile (partyAddress P.other)) at heq
          simp [norm_baseKeysFile, norm_sessionFile_party] at heq
        · rcases ha with h | h | h | h | h | h <;> rw [h] at heq
          · simp [norm_baseKeysFile, norm_addressFile] at heq
          · simp [norm_baseKeysFile, norm_identityKeyPairFile] at heq
          · simp [norm_baseKeysFile, norm_registrationIdFile] at heq
          · simp [norm_baseKeysFile, norm_signedPreKeyFile] at heq
          · rw [norm_baseKeysFile, norm_lastResortKyberPreKeyFile] at heq
            injection heq with _ heq2; injection heq2 with heq3; exact toString_ne_baseKeys _ _ heq3.symm
          · exact h1 (baseKeys_norm_inj heq)
        · rcases List.mem_map.mp hb with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_baseKeysFile, norm_oneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hc with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_baseKeysFile, norm_oneTimeKyberPreKeyFile] at heq
        · rcases hd with h | h | h | h <;> rw [h] at heq <;>
            simp [norm_baseKeysFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
              norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at heq
        · rcases List.mem_map.mp he with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_baseKeysFile, norm_publicOneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hg with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_baseKeysFile, norm_publicOneTimeKyberPreKeyFile] at heq
      have hfind_none : (cliKeygenAllPaths n).find?
          (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile idx)) = none := by
        rw [List.find?_eq_none]; intro q hq hmatch; have heq := eq_of_beq hmatch
        unfold cliKeygenAllPaths at hq
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with (((((ha | hb) | hc) | hd) | he) | hg)
        · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [norm_baseKeysFile, norm_addressFile] at heq
          · simp [norm_baseKeysFile, norm_identityKeyPairFile] at heq
          · simp [norm_baseKeysFile, norm_registrationIdFile] at heq
          · simp [norm_baseKeysFile, norm_signedPreKeyFile] at heq
          · rw [norm_baseKeysFile, norm_lastResortKyberPreKeyFile] at heq
            injection heq with _ heq2; injection heq2 with heq3; exact toString_ne_baseKeys _ _ heq3
          · exact h1 (baseKeys_norm_inj heq.symm)
        · rcases List.mem_map.mp hb with ⟨k, _, rfl⟩; simp [norm_baseKeysFile, norm_oneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hc with ⟨k, _, rfl⟩; simp [norm_baseKeysFile, norm_oneTimeKyberPreKeyFile] at heq
        · rcases hd with rfl | rfl | rfl | rfl <;>
            simp [norm_baseKeysFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
              norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at heq
        · rcases List.mem_map.mp he with ⟨k, _, rfl⟩; simp [norm_baseKeysFile, norm_publicOneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hg with ⟨k, _, rfl⟩; simp [norm_baseKeysFile, norm_publicOneTimeKyberPreKeyFile] at heq
      rw [hdir_none, hfind_none]

private theorem encodePublicDir_len_le (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    ∀ f ∈ encodePublicDir (pqKeygenModel W xeddsaSign P n t).2, f.2.length ≤ fileCapBytes := by
  intro f hf; unfold pqKeygenModel encodePublicDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.map_map, Function.comp_def] at hf
  unfold fileCapBytes
  rcases hf with ((h1 | h2) | h3)
  · rcases h1 with rfl | rfl | rfl | rfl <;> simp [djbKey, kyberKey, le32]
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; simp [le32, djbKey]
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩; simp [le32, kyberKey]

private theorem encodeKeygenOut_len_le (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    ∀ f ∈ encodeKeygenOut W r.1 r.2 t.toList, f.2.length ≤ fileCapBytes := by
  dsimp only
  have hwf := pqKeygenModel_inSpecDomain W xeddsaSign P n hn t
  intro f hf; unfold encodeKeygenOut encodeKeygenOutFor at hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (rfl | hdir) | hpub
  · have ht : t.toList.length = keygenTapeLen n := t.2
    dsimp only; rw [ht]; unfold keygenTapeLen fileCapBytes; omega
  · have hmem_enc : f ∈ encodeDir W (pqKeygenModel W xeddsaSign P n t).1 ∧
        ∀ i, f.1 ≠ baseKeysFile i := by
      unfold encodeDirForNoEmptyBaseKeys at hdir
      obtain ⟨klr, hklr⟩ : ∃ klr, (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])] := ⟨_, rfl⟩
      have hpeer_none : (pqKeygenModel W xeddsaSign P n t).1.peerId = none := rfl
      have hsess_none : (pqKeygenModel W xeddsaSign P n t).1.session = none := rfl
      rw [hklr, hpeer_none, hsess_none] at hdir
      simp only [List.mem_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.isEmpty_nil, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hdir
      refine ⟨?_, ?_⟩
      · unfold encodeDir; rw [hklr, hpeer_none, hsess_none]
        simp only [List.mem_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        rcases hdir with ((((h1 | h4) | h5) | h6) | rfl)
        · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6)
        · exact Or.inr (Or.inl rfl)
      · intro idx heq; have heq_n := congrArg Arm64.normalizePath heq
        rcases hdir with ((((h1 | h4) | h5) | h6) | rfl)
        · rcases h1 with rfl | rfl | rfl <;>
            simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile, norm_baseKeysFile] at heq_n
        · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_signedPreKeyFile, norm_baseKeysFile] at heq_n
        · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimePreKeyFile, norm_baseKeysFile] at heq_n
        · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile, norm_baseKeysFile] at heq_n
        · rw [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at heq_n
          injection heq_n with _ h2; injection h2 with h3; exact toString_ne_baseKeys _ _ h3
    exact (hwf.2.1 f hmem_enc.1).2 hmem_enc.2
  · exact encodePublicDir_len_le W xeddsaSign P n t f hpub

private theorem keygenDirInv_after_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    KeygenDirInv W P n r.1 dir := by
  dsimp only
  refine ⟨?_, pqKeygenModel_inSpecDomain W xeddsaSign P n hn t, ?_,
    filesOf_encodeDir_eq_encodeKeygenOut_of_nonPublic W xeddsaSign P hn t⟩
  · unfold KeygenPartyShape pqKeygenModel; simp [List.map_map, Function.comp_def]
  · intro f hf
    rw [cliKeygenReadBack, List.mem_filterMap] at hf; rcases hf with ⟨q, hq, hmap⟩
    cases hfq : filesOf (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
        (pqKeygenModel W xeddsaSign P n t).2 t.toList) q with
    | none => simp [hfq] at hmap
    | some bs =>
        simp only [hfq, Option.map_some, Option.some.injEq] at hmap; subst hmap
        refine ⟨by unfold cliKeygenPartyPaths; exact List.mem_append_right _ hq, ?_⟩
        have hkg := isKeygenFsKey_cliKeygenAllPaths n q hq
        rw [filesOf_eq_last_kg _ q hkg (isKeygenFsKey_encodeKeygenOut W _ _ _)] at hfq
        cases hf2 : (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
            (pqKeygenModel W xeddsaSign P n t).2 t.toList).reverse.find?
            (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
        | none => simp [hf2] at hfq
        | some e =>
            simp only [hf2, Option.map_some, Option.some.injEq] at hfq; rw [← hfq]
            exact encodeKeygenOut_len_le W xeddsaSign P hn t e
              (List.mem_reverse.mp (List.mem_of_find?_eq_some hf2))

private theorem filesOf_filter_ne_addr {dir : List (String × List (BitVec 8))}
    (hkeys : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1))
    {p : String} (hnp : Arm64.normalizePath p ≠ Arm64.normalizePath addressFile)
    (hdir_addr : ∀ f ∈ dir, Arm64.normalizePath f.1 = Arm64.normalizePath addressFile → f.1 = addressFile) :
    filesOf (dir.filter (·.1 != addressFile)) p = filesOf dir p := by
  have hkeys_f : ∀ f ∈ dir.filter (·.1 != addressFile), IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => hkeys f (List.mem_of_mem_filter hf)
  by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg _ p hp hkeys_f, filesOf_eq_last_kg _ p hp hkeys, ← List.filter_reverse]
    have hrev_addr : ∀ f ∈ dir.reverse,
        Arm64.normalizePath f.1 = Arm64.normalizePath addressFile → f.1 = addressFile :=
      fun f hf => hdir_addr f (List.mem_reverse.mp hf)
    generalize dir.reverse = l at hrev_addr
    induction l with
    | nil => simp
    | cons hd tl ih =>
        rw [List.filter_cons]
        by_cases hha : (hd.1 != addressFile) = true
        · simp only [hha, ↓reduceIte, List.find?_cons]
          by_cases hmatch : (Arm64.normalizePath hd.1 == Arm64.normalizePath p) = true
          · simp [hmatch]
          · simp only [Bool.not_eq_true] at hmatch; simp only [hmatch]
            exact ih (fun f hf => hrev_addr f (List.Mem.tail _ hf))
        · simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hha
          have hne : (Arm64.normalizePath addressFile == Arm64.normalizePath p) = false :=
            beq_eq_false_iff_ne.mpr (Ne.symm hnp)
          simp only [hha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hne]
          exact ih (fun f hf => hrev_addr f (List.Mem.tail _ hf))
  · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_f hp, filesOf_of_not_isKeygenFsKey _ p hkeys hp]

private theorem textBytes_partyAddressA_len_le :
    (textBytes (keygenPartyAddress .A).text).length ≤ fileCapBytes := by
  have hwf := pqKeygenModel_inSpecDomain realPEParams realXeddsaSignVec .A 0 (by omega)
    (List.Vector.replicate (keygenTapeLen 0) 0#8)
  have hmem : (addressFile, textBytes (partyAddress .A).text) ∈
      encodeDir realPEParams (pqKeygenModel realPEParams realXeddsaSignVec .A 0
        (List.Vector.replicate (keygenTapeLen 0) 0#8)).1 := by
    unfold encodeDir pqKeygenModel; simp
  have hne : ∀ i, addressFile ≠ baseKeysFile i := fun i h => by
    have h' := congrArg Arm64.normalizePath h; simp [norm_addressFile, norm_baseKeysFile] at h'
  exact (hwf.2.1 _ hmem).2 hne

private theorem keygenDirInv_dirA_init {W : PEParams} {n : Nat}
    {st : PqParty} {dir : List (String × List (BitVec 8))}
    (hInv : KeygenDirInv W .B n st dir)
    (hpeer : st.peerId = none) (hsess : st.session = none)
    (hdir_all : ∀ f ∈ dir, f.1 ∈ cliKeygenAllPaths n)
    (ikB : List.Vector (BitVec 8) 32) :
    let stA : PqParty := { st with party := .A, peerId := some ⟨⟨ikB⟩⟩ }
    let dirA : List (String × List (BitVec 8)) :=
      dir.filter (·.1 != addressFile) ++
        [(addressFile, textBytes (keygenPartyAddress .A).text),
         (identityFile (partyAddressName .B), djbKey ikB)]
    KeygenDirInv W .A n stA dirA := by
  dsimp only
  obtain ⟨hsh, hwf, hmem_dir, hdreq⟩ := hInv
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenAllPaths n f.1 (hdir_all f hf)
  have hkeys_st := isKeygenFsKey_encodeDir W st
  set stA : PqParty := { st with party := .A, peerId := some ⟨⟨ikB⟩⟩ }
  set extra : List (String × List (BitVec 8)) :=
    [(addressFile, textBytes (keygenPartyAddress .A).text),
     (identityFile (partyAddressName .B), djbKey ikB)]
  set dirA := dir.filter (·.1 != addressFile) ++ extra
  have hkeys_stA := isKeygenFsKey_encodeDir W stA
  have hkeys_extra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf; simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact Or.inr (Or.inl ⟨"identities", partyAddressName .B, norm_identityFile_party .B, by decide⟩)
  have hkeys_dirA : ∀ f ∈ dirA, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (fun h => hkeys_dir f (List.mem_of_mem_filter h)) (hkeys_extra f)
  have haddr_len := textBytes_partyAddressA_len_le
  have hid_len : (djbKey ikB).length ≤ fileCapBytes := by simp [djbKey, fileCapBytes]
  have hser_ikB : (IdentityKey.mk ⟨ikB⟩).serialize = djbKey ikB := rfl
  refine ⟨⟨rfl, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2⟩, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ h => by simp [stA, hsess] at h, ?_, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
    intro f hf; unfold encodeDir at hf
    simp only [stA, hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((((h1 | h4) | h5) | h6) | h7)
    · rcases h1 with (rfl | rfl | rfl) | rfl
      · exact ⟨lt_of_le_of_lt haddr_len (by unfold fileCapBytes; omega), fun _ => haddr_len⟩
      · exact hwf.2.1 _ (by unfold encodeDir; simp)
      · exact hwf.2.1 _ (by unfold encodeDir; simp)
      · change (IdentityKey.mk ⟨ikB⟩).serialize.length < 2 ^ 31 ∧
          ((∀ i, identityFile (partyAddressName Party.A.other) ≠ baseKeysFile i) →
            (IdentityKey.mk ⟨ikB⟩).serialize.length ≤ fileCapBytes)
        rw [hser_ikB]
        exact ⟨lt_of_le_of_lt hid_len (by unfold fileCapBytes; omega), fun _ => hid_len⟩
    · exact hwf.2.1 f (by unfold encodeDir; simp [h4])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h5])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h6])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h7])
  · intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · have hm := List.mem_of_mem_filter h1
      exact ⟨by unfold cliKeygenPartyPaths; exact List.mem_append_right _ (hdir_all f hm), (hmem_dir f hm).2⟩
    · simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact ⟨by unfold cliKeygenPartyPaths cliKeygenAllPaths; simp, haddr_len⟩
      · exact ⟨by unfold cliKeygenPartyPaths; simp [Party.other], hid_len⟩
  · have hdir_addr_eq : ∀ f ∈ dir,
        Arm64.normalizePath f.1 = Arm64.normalizePath addressFile → f.1 = addressFile := by
      intro f hf heq; have hp := hdir_all f hf; unfold cliKeygenAllPaths at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · rcases h1 with h | h | h | h | h | h
        · exact h
        · rw [h] at heq; simp [norm_addressFile, norm_identityKeyPairFile] at heq
        · rw [h] at heq; simp [norm_addressFile, norm_registrationIdFile] at heq
        · rw [h] at heq; simp [norm_addressFile, norm_signedPreKeyFile] at heq
        · rw [h] at heq; simp [norm_addressFile, norm_lastResortKyberPreKeyFile] at heq
        · rw [h] at heq; simp [norm_addressFile, norm_baseKeysFile] at heq
      · rcases List.mem_map.mp h2 with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_addressFile, norm_oneTimePreKeyFile] at heq
      · rcases List.mem_map.mp h3 with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_addressFile, norm_oneTimeKyberPreKeyFile] at heq
      · rcases h4 with h | h | h | h <;> rw [h] at heq <;>
          simp [norm_addressFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
            norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at heq
      · rcases List.mem_map.mp h5 with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_addressFile, norm_publicOneTimePreKeyFile] at heq
      · rcases List.mem_map.mp h6 with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_addressFile, norm_publicOneTimeKyberPreKeyFile] at heq
    set tailFiles :=
      st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)) ++
      st.oneTime.map (fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])) ++
      st.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
      (st.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
    have hst_eq : encodeDir W st =
        (addressFile, textBytes (partyAddress st.party).text) ::
          (identityKeyPairFile, IdentityKeyPairStructure.encode
              ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ::
          (registrationIdFile, le32 st.me.regId) :: tailFiles := by
      unfold encodeDir; rw [hpeer, hsess]; simp only [tailFiles, List.append_nil, List.cons_append,
        List.nil_append, List.append_assoc]; rfl
    have hstA_eq : encodeDir W stA =
        (addressFile, textBytes (keygenPartyAddress .A).text) ::
          (identityKeyPairFile, IdentityKeyPairStructure.encode
              ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ::
          (registrationIdFile, le32 st.me.regId) ::
          (identityFile (partyAddressName .B), djbKey ikB) :: tailFiles := by
      unfold encodeDir
      simp only [stA, hsess, Party.other, List.append_nil, List.cons_append, List.nil_append,
        List.append_assoc, tailFiles]; rfl
    have htail_ne : ∀ f ∈ tailFiles,
        Arm64.normalizePath addressFile ≠ Arm64.normalizePath f.1 ∧
        Arm64.normalizePath (identityFile (partyAddressName .B)) ≠ Arm64.normalizePath f.1 := by
      intro f hf; simp only [tailFiles, List.mem_append] at hf
      rcases hf with (((h4 | h5) | h6) | h7)
      · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
        exact ⟨by simp [norm_addressFile, norm_signedPreKeyFile], by simp [norm_identityFile_party, norm_signedPreKeyFile]⟩
      · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
        exact ⟨by simp [norm_addressFile, norm_oneTimePreKeyFile], by simp [norm_identityFile_party, norm_oneTimePreKeyFile]⟩
      · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
        exact ⟨by simp [norm_addressFile, norm_oneTimeKyberPreKeyFile], by simp [norm_identityFile_party, norm_oneTimeKyberPreKeyFile]⟩
      · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
        rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
        rcases hfl with rfl | rfl
        · exact ⟨by simp [norm_addressFile, norm_lastResortKyberPreKeyFile], by simp [norm_identityFile_party, norm_lastResortKyberPreKeyFile]⟩
        · exact ⟨by simp [norm_addressFile, norm_baseKeysFile], by simp [norm_identityFile_party, norm_baseKeysFile]⟩
    have hpoint : ∀ p : String,
        (Arm64.normalizePath p = Arm64.normalizePath addressFile →
          filesOf (encodeDir W stA) p = some (textBytes (keygenPartyAddress .A).text) ∧
          filesOf dirA p = some (textBytes (keygenPartyAddress .A).text)) ∧
        (Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName .B)) →
          filesOf (encodeDir W stA) p = some (djbKey ikB) ∧
          filesOf dirA p = some (djbKey ikB)) ∧
        (Arm64.normalizePath p ≠ Arm64.normalizePath addressFile →
          Arm64.normalizePath p ≠ Arm64.normalizePath (identityFile (partyAddressName .B)) →
          filesOf (encodeDir W stA) p = filesOf (encodeDir W st) p ∧
          filesOf dirA p = filesOf dir p) := by
      intro p; refine ⟨?_, ?_, ?_⟩
      · intro hpa
        have hpk : IsKeygenFsKey (Arm64.normalizePath p) := by rw [hpa]; exact Or.inl ⟨"address", norm_addressFile, by decide⟩
        refine ⟨?_, ?_⟩
        · have hstA_addr : filesOf (encodeDir W stA) addressFile = some (textBytes (keygenPartyAddress .A).text) := by
            rw [hstA_eq]
            refine filesOf_hit_kg [] _ addressFile _ (Or.inl ⟨"address", norm_addressFile, by decide⟩)
              (fun f hf => hkeys_stA f (by rw [hstA_eq]; exact List.Mem.tail _ hf)) ?_
            intro f hf; simp only [List.mem_cons] at hf
            rcases hf with rfl | rfl | rfl | ht
            · simp [norm_addressFile, norm_identityKeyPairFile]
            · simp [norm_addressFile, norm_registrationIdFile]
            · simp [norm_addressFile, norm_identityFile_party]
            · exact (htail_ne f ht).1
          rw [filesOf_eq_last_kg _ p hpk hkeys_stA, hpa,
            ← filesOf_eq_last_kg _ addressFile (hpa ▸ hpk) hkeys_stA, hstA_addr]
        · have hdirA_addr : filesOf dirA addressFile = some (textBytes (keygenPartyAddress .A).text) :=
            filesOf_hit_kg (dir.filter (·.1 != addressFile)) [(identityFile (partyAddressName .B), djbKey ikB)]
              addressFile _ (Or.inl ⟨"address", norm_addressFile, by decide⟩)
              (by intro f hf; rw [List.mem_singleton] at hf; subst hf
                  exact Or.inr (Or.inl ⟨"identities", partyAddressName .B, norm_identityFile_party .B, by decide⟩))
              (by intro f hf; rw [List.mem_singleton] at hf; subst hf; simp [norm_addressFile, norm_identityFile_party])
          rw [filesOf_eq_last_kg _ p hpk hkeys_dirA, hpa,
            ← filesOf_eq_last_kg _ addressFile (hpa ▸ hpk) hkeys_dirA, hdirA_addr]
      · intro hpi
        have hpk : IsKeygenFsKey (Arm64.normalizePath p) := by
          rw [hpi]; exact Or.inr (Or.inl ⟨"identities", partyAddressName .B, norm_identityFile_party .B, by decide⟩)
        refine ⟨?_, ?_⟩
        · have hstA_id : filesOf (encodeDir W stA) (identityFile (partyAddressName .B)) = some (djbKey ikB) := by
            have heq : encodeDir W stA =
                [(addressFile, textBytes (keygenPartyAddress .A).text),
                 (identityKeyPairFile, IdentityKeyPairStructure.encode
                    ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
                 (registrationIdFile, le32 st.me.regId)] ++
                (identityFile (partyAddressName .B), djbKey ikB) :: tailFiles := hstA_eq
            rw [heq]
            exact filesOf_hit_kg _ tailFiles _ _ (hpi ▸ hpk)
              (fun f hf => hkeys_stA f (by rw [heq]; exact List.mem_append_right _ (List.Mem.tail _ hf)))
              (fun f hf => (htail_ne f hf).2)
          rw [filesOf_eq_last_kg _ p hpk hkeys_stA, hpi,
            ← filesOf_eq_last_kg _ (identityFile (partyAddressName .B)) (hpi ▸ hpk) hkeys_stA, hstA_id]
        · have hdirA_id : filesOf dirA (identityFile (partyAddressName .B)) = some (djbKey ikB) := by
            have heq : dirA = (dir.filter (·.1 != addressFile) ++
                [(addressFile, textBytes (keygenPartyAddress .A).text)]) ++
                (identityFile (partyAddressName .B), djbKey ikB) :: [] := by simp [dirA, extra, List.append_assoc]
            rw [heq]; exact filesOf_hit_kg _ [] _ _ (hpi ▸ hpk) (by simp) (by simp)
          rw [filesOf_eq_last_kg _ p hpk hkeys_dirA, hpi,
            ← filesOf_eq_last_kg _ (identityFile (partyAddressName .B)) (hpi ▸ hpk) hkeys_dirA, hdirA_id]
      · intro hna hni; refine ⟨?_, ?_⟩
        · by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
          · rw [filesOf_eq_last_kg _ p hp hkeys_stA, filesOf_eq_last_kg _ p hp hkeys_st, hstA_eq, hst_eq]
            have ha_f : (Arm64.normalizePath addressFile == Arm64.normalizePath p) = false :=
              beq_eq_false_iff_ne.mpr (Ne.symm hna)
            have hi_f : (Arm64.normalizePath (identityFile (partyAddressName .B)) == Arm64.normalizePath p) = false :=
              beq_eq_false_iff_ne.mpr (Ne.symm hni)
            simp only [List.reverse_cons, List.find?_append, List.find?_cons, List.find?_nil,
              ha_f, hi_f, Option.or_none]
          · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_stA hp, filesOf_of_not_isKeygenFsKey _ p hkeys_st hp]
        · by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
          · rw [filesOf_append_kg_right (dir.filter (·.1 != addressFile)) extra p hp hkeys_extra
              (by intro f hf; simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hf
                  rcases hf with rfl | rfl; exact hna; exact hni)]
            exact filesOf_filter_ne_addr hkeys_dir hna hdir_addr_eq
          · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_dirA hp, filesOf_of_not_isKeygenFsKey _ p hkeys_dir hp]
    refine ⟨?_, ?_⟩
    · intro p hnpub hnbk
      by_cases hpa : Arm64.normalizePath p = Arm64.normalizePath addressFile
      · obtain ⟨h1, h2⟩ := (hpoint p).1 hpa; rw [h1, h2]
      · by_cases hpi : Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName .B))
        · obtain ⟨h1, h2⟩ := (hpoint p).2.1 hpi; rw [h1, h2]
        · obtain ⟨h1, h2⟩ := (hpoint p).2.2 hpa hpi; rw [h1, h2, hdreq.1 p hnpub hnbk]
    · intro idx
      have hna : Arm64.normalizePath (baseKeysFile idx) ≠ Arm64.normalizePath addressFile := by
        simp [norm_baseKeysFile, norm_addressFile]
      have hni : Arm64.normalizePath (baseKeysFile idx) ≠
          Arm64.normalizePath (identityFile (partyAddressName .B)) := by
        simp [norm_baseKeysFile, norm_identityFile_party]
      obtain ⟨h1, h2⟩ := (hpoint (baseKeysFile idx)).2.2 hna hni
      rw [h1, h2, hdreq.2 idx]

private theorem keygenDirInv_pin_peer {W : PEParams} {P : Party} {n : Nat}
    {st : PqParty} {dir : List (String × List (BitVec 8))}
    (hInv : KeygenDirInv W P n st dir)
    (hpeer : st.peerId = none) (hsess : st.session = none)
    (ikPeer : List.Vector (BitVec 8) 32) :
    let st' : PqParty := { st with peerId := some ⟨⟨ikPeer⟩⟩ }
    let dir' : List (String × List (BitVec 8)) :=
      dir ++ [(identityFile (partyAddressName P.other), djbKey ikPeer)]
    KeygenDirInv W P n st' dir' := by
  dsimp only
  obtain ⟨hsh, hwf, hmem_dir, hdreq⟩ := hInv
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hmem_dir f hf).1
  have hkeys_st := isKeygenFsKey_encodeDir W st
  set st' : PqParty := { st with peerId := some ⟨⟨ikPeer⟩⟩ }
  set extra : List (String × List (BitVec 8)) := [(identityFile (partyAddressName P.other), djbKey ikPeer)]
  set dir' := dir ++ extra
  have hkeys_st' := isKeygenFsKey_encodeDir W st'
  have hkeys_extra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf; rw [List.mem_singleton] at hf; subst hf
    exact Or.inr (Or.inl ⟨"identities", partyAddressName P.other, norm_identityFile_party P.other, by decide⟩)
  have hkeys_dir' : ∀ f ∈ dir', IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_extra f)
  have hid_len : (djbKey ikPeer).length ≤ fileCapBytes := by simp [djbKey, fileCapBytes]
  have hser : (IdentityKey.mk ⟨ikPeer⟩).serialize = djbKey ikPeer := rfl
  refine ⟨⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2⟩, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ h => by simp [st', hsess] at h, ?_, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
    intro f hf; unfold encodeDir at hf
    simp only [st', hsess, hsh.1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((((h1 | h4) | h5) | h6) | h7)
    · rcases h1 with (rfl | rfl | rfl) | rfl
      · exact hwf.2.1 _ (by unfold encodeDir; rw [hsh.1]; simp)
      · exact hwf.2.1 _ (by unfold encodeDir; rw [hsh.1]; simp)
      · exact hwf.2.1 _ (by unfold encodeDir; rw [hsh.1]; simp)
      · change (IdentityKey.mk ⟨ikPeer⟩).serialize.length < 2 ^ 31 ∧
          ((∀ i, identityFile (partyAddressName P.other) ≠ baseKeysFile i) →
            (IdentityKey.mk ⟨ikPeer⟩).serialize.length ≤ fileCapBytes)
        rw [hser]
        exact ⟨lt_of_le_of_lt hid_len (by unfold fileCapBytes; omega), fun _ => hid_len⟩
    · exact hwf.2.1 f (by unfold encodeDir; simp [h4])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h5])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h6])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h7])
  · intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hmem_dir f h1
    · rw [List.mem_singleton] at h2; subst h2
      exact ⟨by unfold cliKeygenPartyPaths; simp, hid_len⟩
  · set tailFiles :=
      st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)) ++
      st.oneTime.map (fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])) ++
      st.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
      (st.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
    have hst_eq : encodeDir W st =
        (addressFile, textBytes (partyAddress P).text) ::
          (identityKeyPairFile, IdentityKeyPairStructure.encode
              ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ::
          (registrationIdFile, le32 st.me.regId) :: tailFiles := by
      unfold encodeDir; rw [hpeer, hsess, hsh.1]; simp only [tailFiles, List.append_nil,
        List.cons_append, List.nil_append, List.append_assoc]; rfl
    have hst'_eq : encodeDir W st' =
        (addressFile, textBytes (partyAddress P).text) ::
          (identityKeyPairFile, IdentityKeyPairStructure.encode
              ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ::
          (registrationIdFile, le32 st.me.regId) ::
          (identityFile (partyAddressName P.other), djbKey ikPeer) :: tailFiles := by
      unfold encodeDir
      simp only [st', hsess, hsh.1, List.append_nil, List.cons_append, List.nil_append,
        List.append_assoc, tailFiles]; rfl
    have htail_ne : ∀ f ∈ tailFiles,
        Arm64.normalizePath (identityFile (partyAddressName P.other)) ≠ Arm64.normalizePath f.1 := by
      intro f hf; simp only [tailFiles, List.mem_append] at hf
      rcases hf with (((h4 | h5) | h6) | h7)
      · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_identityFile_party, norm_signedPreKeyFile]
      · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_identityFile_party, norm_oneTimePreKeyFile]
      · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_identityFile_party, norm_oneTimeKyberPreKeyFile]
      · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
        rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
        rcases hfl with rfl | rfl <;>
          simp [norm_identityFile_party, norm_lastResortKyberPreKeyFile, norm_baseKeysFile]
    have hpoint : ∀ p : String,
        (Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName P.other)) →
          filesOf (encodeDir W st') p = some (djbKey ikPeer) ∧
          filesOf dir' p = some (djbKey ikPeer)) ∧
        (Arm64.normalizePath p ≠ Arm64.normalizePath (identityFile (partyAddressName P.other)) →
          filesOf (encodeDir W st') p = filesOf (encodeDir W st) p ∧
          filesOf dir' p = filesOf dir p) := by
      intro p; refine ⟨?_, ?_⟩
      · intro hpi
        have hpk : IsKeygenFsKey (Arm64.normalizePath p) := by
          rw [hpi]; exact Or.inr (Or.inl ⟨"identities", partyAddressName P.other, norm_identityFile_party P.other, by decide⟩)
        refine ⟨?_, ?_⟩
        · have hst'_id : filesOf (encodeDir W st') (identityFile (partyAddressName P.other)) = some (djbKey ikPeer) := by
            have heq : encodeDir W st' =
                [(addressFile, textBytes (partyAddress P).text),
                 (identityKeyPairFile, IdentityKeyPairStructure.encode
                    ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
                 (registrationIdFile, le32 st.me.regId)] ++
                (identityFile (partyAddressName P.other), djbKey ikPeer) :: tailFiles := hst'_eq
            rw [heq]
            exact filesOf_hit_kg _ tailFiles _ _ (hpi ▸ hpk)
              (fun f hf => hkeys_st' f (by rw [heq]; exact List.mem_append_right _ (List.Mem.tail _ hf)))
              htail_ne
          rw [filesOf_eq_last_kg _ p hpk hkeys_st', hpi,
            ← filesOf_eq_last_kg _ (identityFile (partyAddressName P.other)) (hpi ▸ hpk) hkeys_st', hst'_id]
        · have hdir'_id : filesOf dir' (identityFile (partyAddressName P.other)) = some (djbKey ikPeer) :=
            filesOf_hit_kg dir [] _ _ (hpi ▸ hpk) (by simp) (by simp)
          rw [filesOf_eq_last_kg _ p hpk hkeys_dir', hpi,
            ← filesOf_eq_last_kg _ (identityFile (partyAddressName P.other)) (hpi ▸ hpk) hkeys_dir', hdir'_id]
      · intro hni; refine ⟨?_, ?_⟩
        · by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
          · rw [filesOf_eq_last_kg _ p hp hkeys_st', filesOf_eq_last_kg _ p hp hkeys_st, hst'_eq, hst_eq]
            have hi_f : (Arm64.normalizePath (identityFile (partyAddressName P.other)) == Arm64.normalizePath p) = false :=
              beq_eq_false_iff_ne.mpr (Ne.symm hni)
            simp only [List.reverse_cons, List.find?_append, List.find?_cons, List.find?_nil,
              hi_f, Option.or_none]
          · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_st' hp, filesOf_of_not_isKeygenFsKey _ p hkeys_st hp]
        · by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
          · exact filesOf_append_kg_right dir extra p hp hkeys_extra
              (by intro f hf; rw [List.mem_singleton] at hf; subst hf; exact hni)
          · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_dir' hp, filesOf_of_not_isKeygenFsKey _ p hkeys_dir hp]
    refine ⟨?_, ?_⟩
    · intro p hnpub hnbk
      by_cases hpi : Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName P.other))
      · obtain ⟨h1, h2⟩ := (hpoint p).1 hpi; rw [h1, h2]
      · obtain ⟨h1, h2⟩ := (hpoint p).2 hpi; rw [h1, h2, hdreq.1 p hnpub hnbk]
    · intro idx
      have hni : Arm64.normalizePath (baseKeysFile idx) ≠
          Arm64.normalizePath (identityFile (partyAddressName P.other)) := by
        simp [norm_baseKeysFile, norm_identityFile_party]
      obtain ⟨h1, h2⟩ := (hpoint (baseKeysFile idx)).2 hni
      rw [h1, h2, hdreq.2 idx]

private theorem encodeDir_full_covers_nonPublic {W : PEParams} {P : Party} {n : Nat} {st' : PqParty}
    (hsh : KeygenPartyShape P n st')
    (hpeer : st'.peerId.isSome = true) (hsess : st'.session.isSome = true)
    {q : String} (hq : q ∈ cliKeygenPartyPaths P n) (hnpub : isPublicPath q = false) :
    ∃ bs, (q, bs) ∈ encodeDir W st' := by
  obtain ⟨hP, hsig, hot, hkot, hklr⟩ := hsh
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  unfold encodeDir
  rcases hq with (rfl | rfl) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · cases hp : st'.peerId with
    | none => simp [hp] at hpeer
    | some k => exact ⟨k.serialize, by rw [hP]; simp⟩
  · cases hs : st'.session with
    | none => simp [hs] at hsess
    | some xg =>
        rcases xg with ⟨x, g⟩
        exact ⟨encodeRecordUnderExtras (fun _ => x) g, by rw [hP]; simp [keygenPartyAddress, partyAddress]⟩
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨textBytes (partyAddress st'.party).text, by simp⟩
    · exact ⟨IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st'.me.idPriv).publicKey.bytes,
        st'.me.idPriv.toList⟩, by simp⟩
    · exact ⟨le32 st'.me.regId, by simp⟩
    · cases hs : st'.signed with
      | nil => simp [hs] at hsig
      | cons e rest =>
          rcases e with ⟨i, k⟩; simp only [hs, List.map_cons, List.cons.injEq] at hsig
          rcases hsig with ⟨rfl, _⟩; exact ⟨signedRecordBytes W.C 1#32 k, by simp⟩
    · cases hk : st'.kyberLastResort with
      | nil => simp [hk] at hklr
      | cons e rest =>
          rcases e with ⟨i, k, s⟩; simp only [hk, List.map_cons, List.cons.injEq] at hklr
          rcases hklr with ⟨rfl, _⟩; exact ⟨kyberRecordBytes 1#32 k, by simp⟩
    · cases hk : st'.kyberLastResort with
      | nil => simp [hk] at hklr
      | cons e rest =>
          rcases e with ⟨i, k, s⟩; simp only [hk, List.map_cons, List.cons.injEq] at hklr
          rcases hklr with ⟨rfl, _⟩; exact ⟨baseKeysBytes s, by simp⟩
  · rcases List.mem_map.mp h2 with ⟨k, hk, rfl⟩
    have hmem_id : BitVec.ofNat 32 (k + 1) ∈ st'.oneTime.map Prod.fst := by
      rw [hot]; exact List.mem_map.mpr ⟨k, hk, rfl⟩
    rcases List.mem_map.mp hmem_id with ⟨⟨i, opt⟩, hmem, hi⟩
    dsimp only at hi; subst hi
    cases opt with
    | none =>
        exact ⟨[], by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr
            (List.mem_map.mpr ⟨(BitVec.ofNat 32 (k + 1), none), hmem, rfl⟩)))⟩
    | some sk =>
        exact ⟨oneTimeRecordBytes W.C (BitVec.ofNat 32 (k + 1)) sk,
          by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr
              (List.mem_map.mpr ⟨(BitVec.ofNat 32 (k + 1), some sk), hmem, rfl⟩)))⟩
  · rcases List.mem_map.mp h3 with ⟨k, hk, rfl⟩
    have hmem_id : BitVec.ofNat 32 (k + 2) ∈ st'.kyberOneTime.map Prod.fst := by
      rw [hkot]; exact List.mem_map.mpr ⟨k, hk, rfl⟩
    rcases List.mem_map.mp hmem_id with ⟨⟨i, opt⟩, hmem, hi⟩
    dsimp only at hi; subst hi
    cases opt with
    | none =>
        exact ⟨[], by simp only [List.mem_append]; exact Or.inl (Or.inr
            (List.mem_map.mpr ⟨(BitVec.ofNat 32 (k + 2), none), hmem, rfl⟩))⟩
    | some kk =>
        exact ⟨kyberRecordBytes (BitVec.ofNat 32 (k + 2)) kk,
          by simp only [List.mem_append]; exact Or.inl (Or.inr
              (List.mem_map.mpr ⟨(BitVec.ofNat 32 (k + 2), some kk), hmem, rfl⟩))⟩
  · rcases h4 with rfl | rfl | rfl | rfl <;>
      simp [isPublicPath, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hnpub
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩; simp [isPublicPath, norm_publicOneTimePreKeyFile] at hnpub
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩; simp [isPublicPath, norm_publicOneTimeKyberPreKeyFile] at hnpub

private theorem eq_baseKeys1_of_mem_partyPaths {P : Party} {n : Nat} {q : String}
    (hq : q ∈ cliKeygenPartyPaths P n) {idx : BitVec 32}
    (hidx : Arm64.normalizePath q = Arm64.normalizePath (baseKeysFile idx)) :
    q = baseKeysFile 1#32 ∧ idx = 1#32 := by
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · simp [norm_identityFile_party, norm_baseKeysFile] at hidx
  · change Arm64.normalizePath (sessionFile (partyAddress P.other)) = _ at hidx
    simp [norm_sessionFile_party, norm_baseKeysFile] at hidx
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [norm_addressFile, norm_baseKeysFile] at hidx
    · simp [norm_identityKeyPairFile, norm_baseKeysFile] at hidx
    · simp [norm_registrationIdFile, norm_baseKeysFile] at hidx
    · simp [norm_signedPreKeyFile, norm_baseKeysFile] at hidx
    · rw [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hidx
      injection hidx with _ h2; injection h2 with h3; exact absurd h3 (toString_ne_baseKeys _ _)
    · exact ⟨rfl, (baseKeys_norm_inj hidx).symm⟩
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; simp [norm_oneTimePreKeyFile, norm_baseKeysFile] at hidx
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile, norm_baseKeysFile] at hidx
  · rcases h4 with rfl | rfl | rfl | rfl <;>
      simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile, norm_baseKeysFile] at hidx
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩; simp [norm_publicOneTimePreKeyFile, norm_baseKeysFile] at hidx
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩; simp [norm_publicOneTimeKyberPreKeyFile, norm_baseKeysFile] at hidx

private theorem baseKeysBytes_length_eq (s : List (BitVec 32 × List.Vector (BitVec 8) 32)) :
    (baseKeysBytes s).length = 37 * s.length := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
      unfold baseKeysBytes at ih ⊢
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      rw [ih]
      have h1 : (le32 hd.1).length = 4 := rfl
      have h2 : (djbKey hd.2).length = 33 := by simp [djbKey]
      omega

private theorem encodeDir_len_le_fileCap {W : PEParams} {st : PqParty}
    (hwf : PqxdhPartyInSpecDomain W st) (hlr : lastResortUses st ≤ 50000)
    {e : String × List (BitVec 8)} (he : e ∈ encodeDir W st) :
    e.2.length ≤ fileCapBytes := by
  by_cases hbk : ∀ i, e.1 ≠ baseKeysFile i
  · exact (hwf.2.1 e he).2 hbk
  · push Not at hbk; rcases hbk with ⟨idx, hidx⟩
    unfold encodeDir at he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h1 with rfl | rfl | rfl <;>
        (have := congrArg Arm64.normalizePath hidx;
         simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile, norm_baseKeysFile] at this)
    · cases hp : st.peerId <;> simp [hp] at h2
      subst h2; have := congrArg Arm64.normalizePath hidx; simp [norm_identityFile_party, norm_baseKeysFile] at this
    · cases hs : st.session <;> simp [hs] at h3
      subst h3; have := congrArg Arm64.normalizePath hidx; simp [norm_sessionFile_party, norm_baseKeysFile] at this
    · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
      have := congrArg Arm64.normalizePath hidx; simp [norm_signedPreKeyFile, norm_baseKeysFile] at this
    · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
      have := congrArg Arm64.normalizePath hidx; simp [norm_oneTimePreKeyFile, norm_baseKeysFile] at this
    · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
      have := congrArg Arm64.normalizePath hidx; simp [norm_oneTimeKyberPreKeyFile, norm_baseKeysFile] at this
    · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
      rcases List.mem_map.mp hl with ⟨⟨i, k, s⟩, hmem, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
      rcases hfl with rfl | rfl
      · have := congrArg Arm64.normalizePath hidx
        rw [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at this
        injection this with _ h2; injection h2 with h3; exact absurd h3 (toString_ne_baseKeys _ _)
      · rw [baseKeysBytes_length_eq]
        have hsle : s.length ≤ lastResortUses st := by
          unfold lastResortUses; exact List.le_sum_of_mem (List.mem_map.mpr ⟨(i, k, s), hmem, rfl⟩)
        unfold fileCapBytes; omega

private theorem cliKeygenAfter_of_pqStep {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {P : Party} {n : Nat} (hn : n ≤ 100)
    {st st' : PqParty} {dir : List (String × List (BitVec 8))}
    {i₁ i₂ : Inputs} {out : List (BitVec 8)} {o₂ : Outcome}
    (hInv : KeygenDirInv W P n st dir)
    (hstep : PqStep X W st st')
    (hlr : lastResortUses st' ≤ 50000)
    (hi₁_keys : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hi₂_pub : ∀ p, isPublicPath p = true → filesOf i₂.files p = filesOf dir p)
    (hODRE : OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
      (.exited 0 out (filesOf (i₁.files ++ encodeDir W st'))) o₂) :
    ∃ (dir' : List (String × List (BitVec 8))) (x' : RecordExtras) (g' : GhostState Bytes),
      st'.session = some (x', g') ∧
      cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) =
        some (dir', encodeRecordUnderExtras (fun _ => x') g', out) ∧
      KeygenDirInv W P n st' dir' := by
  obtain ⟨hsh, hwf, hmem_dir, _⟩ := hInv
  obtain ⟨hP', _, hsig', hot', hkot', hklr', _, _, hpeer', hsess'⟩ :=
    CryptoVerification.SignalSession.pqStep_preserves_shape hstep
  have hsh' : KeygenPartyShape P n st' := ⟨hP'.trans hsh.1, hsig'.trans hsh.2.1,
    hot'.trans hsh.2.2.1, hkot'.trans hsh.2.2.2.1, hklr'.trans hsh.2.2.2.2⟩
  have hwf' : PqxdhPartyInSpecDomain W st' := (wfPq_step_r3 hwf hstep (by omega)).1
  cases hs' : st'.session with
  | none => simp [hs'] at hsess'
  | some xg =>
      rcases xg with ⟨x', g'⟩
      cases o₂ with
      | aborted => cases hODRE
      | exited c₂ out₂ fs₂ =>
          obtain ⟨hc, hout, hdreq₂, hpub₂⟩ := hODRE; subst hc; subst hout
          have hkeys_st' := isKeygenFsKey_encodeDir W st'
          have hkeys_all₁ : ∀ f ∈ i₁.files ++ encodeDir W st', IsKeygenFsKey (Arm64.normalizePath f.1) :=
            fun f hf => (List.mem_append.mp hf).elim (hi₁_keys f) (hkeys_st' f)
          have hkeys_pp := isKeygenFsKey_cliKeygenPartyPaths P n
          have hnd_pp := cliKeygenPartyPaths_norm_nodup P hn
          have hkeys_dir := fun f hf => hkeys_pp f.1 (hmem_dir f hf).1
          have hcov : ∀ q ∈ cliKeygenPartyPaths P n, isPublicPath q = false →
              filesOf (i₁.files ++ encodeDir W st') q = filesOf (encodeDir W st') q := by
            intro q hq hnpub
            obtain ⟨bs, hbs⟩ := encodeDir_full_covers_nonPublic hsh' hpeer' hsess' hq hnpub
            have hqk := hkeys_pp q hq
            rw [filesOf_eq_last_kg _ q hqk hkeys_all₁, filesOf_eq_last_kg _ q hqk hkeys_st',
              List.reverse_append, List.find?_append]
            have hne_none : (encodeDir W st').reverse.find?
                (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) ≠ none := fun hno =>
              List.find?_eq_none.mp hno (q, bs) (List.mem_reverse.mpr hbs) (beq_self_eq_true _)
            cases hf : (encodeDir W st').reverse.find?
                (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
            | none => exact absurd hf hne_none
            | some e => rfl
          have hsess_fs₂ : fs₂ (sessionFile (keygenPartyAddress P.other)) =
              some (encodeRecordUnderExtras (fun _ => x') g') := by
            have hnpub : isPublicPath (sessionFile (keygenPartyAddress P.other)) = false := by
              unfold isPublicPath
              change (match Arm64.normalizePath (sessionFile (partyAddress P.other)) with
                | "public" :: _ => true | _ => false) = false
              rw [norm_sessionFile_party]; rfl
            have hnbk : ¬ isBaseKeysPath (sessionFile (keygenPartyAddress P.other)) := by
              rintro ⟨i, hi⟩; change Arm64.normalizePath (sessionFile (partyAddress P.other)) = _ at hi
              rw [norm_sessionFile_party, norm_baseKeysFile] at hi; simp at hi
            rw [← hdreq₂.1 _ hnpub hnbk]
            change filesOf (i₁.files ++ encodeDir W st') (sessionFile (partyAddress P.other)) = _
            rw [← hsh'.1]
            exact CryptoVerification.SignalSession.filesOf_append_encodeDir_sessionFile_eq
              W i₁.files st' x' g' hs'
          refine ⟨cliKeygenReadBack (cliKeygenPartyPaths P n) fs₂, x', g', rfl, ?_, ?_⟩
          · change some (cliKeygenReadBack (cliKeygenPartyPaths P n) fs₂,
                (fs₂ (sessionFile (keygenPartyAddress P.other))).getD [], out) = _
            rw [hsess_fs₂]; rfl
          · refine ⟨hsh', hwf', ?_, ?_⟩
            · intro f hf
              rw [cliKeygenReadBack, List.mem_filterMap] at hf; rcases hf with ⟨q, hq, hmap⟩
              cases hfq : fs₂ q with
              | none => simp [hfq] at hmap
              | some bs =>
                  simp only [hfq, Option.map_some, Option.some.injEq] at hmap; subst hmap
                  refine ⟨hq, ?_⟩
                  by_cases hpub : isPublicPath q = true
                  · have hfq' : filesOf dir q = some bs := by
                      rw [← hi₂_pub q hpub, ← (hpub₂ q hpub).2, hfq]
                    rw [filesOf_eq_last_kg dir q (hkeys_pp q hq) hkeys_dir] at hfq'
                    cases hf2 : dir.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
                    | none => simp [hf2] at hfq'
                    | some e =>
                        simp only [hf2, Option.map_some, Option.some.injEq] at hfq'; rw [← hfq']
                        exact (hmem_dir e (List.mem_reverse.mp (List.mem_of_find?_eq_some hf2))).2
                  · simp only [Bool.not_eq_true] at hpub
                    by_cases hbk : isBaseKeysPath q
                    · rcases hbk with ⟨idx, hidx⟩
                      obtain ⟨hq1, hidx1⟩ := eq_baseKeys1_of_mem_partyPaths hq hidx
                      subst hq1; subst hidx1
                      have hgd : bs = (filesOf (encodeDir W st') (baseKeysFile 1#32)).getD [] := by
                        have h1 := hdreq₂.2 1#32; rw [hfq, hcov (baseKeysFile 1#32) hq hpub] at h1; exact h1.symm
                      rw [hgd]
                      cases hf_enc : filesOf (encodeDir W st') (baseKeysFile 1#32) with
                      | none => simp
                      | some bs' =>
                          simp only [Option.getD_some]
                          rw [filesOf_eq_last_kg _ (baseKeysFile 1#32) (hkeys_pp _ hq) hkeys_st'] at hf_enc
                          cases hf2 : (encodeDir W st').reverse.find?
                              (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath (baseKeysFile 1#32)) with
                          | none => simp [hf2] at hf_enc
                          | some e =>
                              simp only [hf2, Option.map_some, Option.some.injEq] at hf_enc; rw [← hf_enc]
                              exact encodeDir_len_le_fileCap hwf' hlr
                                (List.mem_reverse.mp (List.mem_of_find?_eq_some hf2))
                    · have hfq' : filesOf (encodeDir W st') q = some bs := by
                        rw [← hcov q hq hpub, hdreq₂.1 q hpub hbk, hfq]
                      rw [filesOf_eq_last_kg _ q (hkeys_pp q hq) hkeys_st'] at hfq'
                      cases hf2 : (encodeDir W st').reverse.find?
                          (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
                      | none => simp [hf2] at hfq'
                      | some e =>
                          simp only [hf2, Option.map_some, Option.some.injEq] at hfq'; rw [← hfq']
                          have he_mem : e ∈ encodeDir W st' := List.mem_reverse.mp (List.mem_of_find?_eq_some hf2)
                          change e.2.length ≤ fileCapBytes
                          exact encodeDir_len_le_fileCap hwf' hlr he_mem
            · refine ⟨?_, ?_⟩
              · intro p hnpub hnbk
                rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd_pp hkeys_pp]
                cases hfind : (cliKeygenPartyPaths P n).find?
                    (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
                | some q =>
                    have hq_mem : q ∈ cliKeygenPartyPaths P n := List.mem_of_find?_eq_some hfind
                    have hqp : Arm64.normalizePath q = Arm64.normalizePath p := by
                      have h := List.find?_some hfind; exact beq_iff_eq.mp h
                    have hq_npub : isPublicPath q = false := by unfold isPublicPath at hnpub ⊢; rw [hqp]; exact hnpub
                    have hq_nbk : ¬ isBaseKeysPath q := fun ⟨i, hi⟩ => hnbk ⟨i, hqp ▸ hi⟩
                    dsimp only
                    rw [← hdreq₂.1 q hq_npub hq_nbk, hcov q hq_mem hq_npub,
                      filesOf_eq_last_kg _ p (hqp ▸ hkeys_pp q hq_mem) hkeys_st',
                      filesOf_eq_last_kg _ q (hkeys_pp q hq_mem) hkeys_st', hqp]
                | none =>
                    have hnot_pp : ∀ q ∈ cliKeygenPartyPaths P n, Arm64.normalizePath q ≠ Arm64.normalizePath p :=
                      fun q hq heq => List.find?_eq_none.mp hfind q hq (beq_iff_eq.mpr heq)
                    by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
                    · refine filesOf_miss_kg (encodeDir W st') p hpk hkeys_st' ?_
                      intro f hf heq; exact hnot_pp f.1 (encodeDir_path_mem_partyPaths hsh' f hf) heq.symm
                    · exact filesOf_of_not_isKeygenFsKey (encodeDir W st') p hkeys_st' hpk
              · intro idx
                rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd_pp hkeys_pp]
                have hbk_kg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
                  Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys",
                    norm_baseKeysFile idx, by decide⟩)
                by_cases h1 : idx = 1#32
                · subst h1
                  have hq1_mem : baseKeysFile 1#32 ∈ cliKeygenPartyPaths P n := by
                    unfold cliKeygenPartyPaths cliKeygenAllPaths; simp
                  have hne_none : (cliKeygenPartyPaths P n).find?
                      (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile 1#32)) ≠ none :=
                    fun hno => List.find?_eq_none.mp hno (baseKeysFile 1#32) hq1_mem (beq_self_eq_true _)
                  cases hfind : (cliKeygenPartyPaths P n).find?
                      (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile 1#32)) with
                  | none => exact absurd hfind hne_none
                  | some q =>
                      have hq_mem : q ∈ cliKeygenPartyPaths P n := List.mem_of_find?_eq_some hfind
                      have hqp : Arm64.normalizePath q = Arm64.normalizePath (baseKeysFile 1#32) := by
                        have h := List.find?_some hfind; exact beq_iff_eq.mp h
                      have hq_eq : q = baseKeysFile 1#32 := (eq_baseKeys1_of_mem_partyPaths hq_mem hqp).1
                      subst hq_eq; dsimp only
                      have hnpub : isPublicPath (baseKeysFile 1#32) = false := by
                        unfold isPublicPath; rw [norm_baseKeysFile]; rfl
                      rw [← hcov (baseKeysFile 1#32) hq1_mem hnpub, hdreq₂.2 1#32]
                · have hfind_none : (cliKeygenPartyPaths P n).find?
                      (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile idx)) = none := by
                    rw [List.find?_eq_none]; intro q hq hmatch
                    exact h1 (eq_baseKeys1_of_mem_partyPaths hq (eq_of_beq hmatch)).2
                  have hdir_none : filesOf (encodeDir W st') (baseKeysFile idx) = none := by
                    refine filesOf_miss_kg (encodeDir W st') (baseKeysFile idx) hbk_kg hkeys_st' ?_
                    intro f hf heq
                    exact List.find?_eq_none.mp hfind_none f.1 (encodeDir_path_mem_partyPaths hsh' f hf)
                      (beq_iff_eq.mpr heq.symm)
                  rw [hdir_none, hfind_none]

private theorem cliKeygenAfter_of_nonZero_outcome {P : Party} {n : Nat}
    {f₁ f₂ : String → Option (List (BitVec 8))} {o₁ o₂ : Outcome}
    (hODRE : OutcomeDirReadEquiv f₁ f₂ o₁ o₂)
    (hnz : ∀ out fs, o₁ ≠ .exited 0 out fs) :
    cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) = none := by
  cases o₁ with
  | aborted => cases o₂ <;> simp [OutcomeDirReadEquiv] at hODRE ⊢; rfl
  | exited c out fs =>
      cases o₂ with
      | aborted => cases hODRE
      | exited c₂ out₂ fs₂ =>
          obtain ⟨hc, _, _, _⟩ := hODRE; subst hc
          have hcne : c ≠ 0 := fun h => hnz out fs (by rw [h])
          unfold cliKeygenAfter
          cases c with
          | zero => exact absurd rfl hcne
          | succ _ => rfl

private theorem keygenRun_via_hDir {run₀ : CliRun} {W : PEParams}
    {P : Party} {n : Nat} {st : PqParty} {dir extra : List (String × List (BitVec 8))}
    {cmd : Cmd} {coins stdin : List (BitVec 8)} {i₁ : Inputs}
    (hDir : CliSpecDirReadEquivTotal run₀ W)
    (hInv : KeygenDirInv W P n st dir)
    (hDom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain W st₀ ∧
      ((st₀.session = none ∧
          ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
            i₁ = pqInitInputs W st₀ b t) ∨
        (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
          m.length < 2 ^ 32 ∧ i₁ = pqSendInputs W st₀ m r) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ i₁ = pqRecvInputs W st₀ (wireWhisper :: c) rc) ∨
        (∃ (m : PreKeyMessageFields) (rc : BitVec 256),
          m.inner.length + 2048 < 2 ^ 32 ∧
          (∀ x g, st₀.session = some (x, g) → PqSessionMatches x g m) ∧
          i₁ = pqRecvInputs W st₀ (wirePrekey :: m.bytes) rc) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ c.head? ≠ some wireWhisper ∧
          c.head? ≠ some wirePrekey ∧ i₁ = pqRecvInputs W st₀ c rc) ∨
        (∃ (body : List (BitVec 8)) (rc : BitVec 256),
          body.length < 2 ^ 32 ∧ PksmRejectedAt st₀ body ∧
          i₁ = pqRecvInputs W st₀ (wirePrekey :: body) rc)))
    (hargv : i₁.argv = cmd.argv) (hstdin : i₁.stdin = stdin)
    (hdirs : i₁.dirs = (cliKeygenDirInputs dir cmd extra coins stdin).dirs)
    (hcmd : ∀ a d, cmd = .init a d → d = bundleDir)
    (hfiles : i₁.files = encodeDir W st ++ extra ++ [(coinsFile, coins)])
    (hextra_kg : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hextra_load : ∀ f ∈ extra,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧
      f.2.length ≤ fileCapBytes)
    (hextra_nbun : i₁.dirs = partyDirs → NoBundleFiles extra)
    (hcoins : coins.length ≤ fileCapBytes) :
    let i₂ := cliKeygenDirInputs dir cmd extra coins stdin
    ∃ o₁ o₂, run₀ i₁ = some o₁ ∧ run₀ i₂ = some o₂ ∧
      OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂ := by
  dsimp only
  obtain ⟨_, _, hmem_dir, hdreq⟩ := hInv
  set i₂ := cliKeygenDirInputs dir cmd extra coins stdin
  have hvalid : InputsFsValid i₂ := inputsFsValid_of_keygenDir hmem_dir hextra_load hcmd hcoins
  have hdirs_shape : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir] := by
    rw [hdirs]; dsimp only [i₂, cliKeygenDirInputs]
    cases hcmd' : cmd with
    | init a d => exact Or.inr (by rw [hcmd a d hcmd'])
    | _ => exact Or.inl (by simp)
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hmem_dir f hf).1
  have hkeys_extra_c : ∀ f ∈ extra ++ [(coinsFile, coins)], IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hextra_kg f h1
    · rw [List.mem_singleton] at h2; subst h2; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  have hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    rw [hfiles, List.append_assoc]; intro f hf
    exact (List.mem_append.mp hf).elim (isKeygenFsKey_encodeDir W st f) (hkeys_extra_c f)
  have hkeys₂ : ∀ f ∈ i₂.files, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    change ∀ f ∈ dir ++ extra ++ [(coinsFile, coins)], _; rw [List.append_assoc]; intro f hf
    exact (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_extra_c f)
  have hnbun_coins : NoBundleFiles [(coinsFile, coins)] := by
    intro f hf a hbun; rw [List.mem_singleton] at hf; subst hf; simp [norm_coinsFile] at hbun
  have hbun : i₁.dirs = partyDirs → NoBundleFiles i₁.files ∧ NoBundleFiles i₂.files := by
    intro hpd; have he := hextra_nbun hpd; refine ⟨?_, ?_⟩
    · rw [hfiles]; intro f hf a h; simp only [List.mem_append] at hf
      rcases hf with (h1 | h2) | h3
      · exact encodeDir_noBundle W st f h1 a h
      · exact he f h2 a h
      · exact hnbun_coins f h3 a h
    · change NoBundleFiles (dir ++ extra ++ [(coinsFile, coins)])
      intro f hf a h; simp only [List.mem_append] at hf
      rcases hf with (h1 | h2) | h3
      · exact partyPaths_noBundle P n (fun x hx => (hmem_dir x hx).1) f h1 a h
      · exact he f h2 a h
      · exact hnbun_coins f h3 a h
  have hdreq_all : DirReadEquiv (filesOf i₁.files) (filesOf i₂.files) := by
    rw [hfiles, List.append_assoc]
    change DirReadEquiv (filesOf (encodeDir W st ++ (extra ++ [(coinsFile, coins)])))
      (filesOf (dir ++ extra ++ [(coinsFile, coins)]))
    rw [List.append_assoc]
    exact dirReadEquiv_append_right (isKeygenFsKey_encodeDir W st) hkeys_dir hkeys_extra_c hdreq
  have hfs := fsReadEquiv_of_dirReadEquiv_kg hdirs hdirs_shape hkeys₁ hkeys₂ hbun hdreq_all
  exact hDir i₁ i₂ hDom hvalid hargv hstdin hfs

private theorem publicBundleOf_files_props (b : PreKeyBundleFields) :
    (∀ f ∈ (publicBundleOf b).files bundleDir, IsKeygenFsKey (Arm64.normalizePath f.1)) ∧
    (∀ f ∈ (publicBundleOf b).files bundleDir,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧
      f.2.length ≤ fileCapBytes) ∧
    (∀ f ∈ (publicBundleOf b).files bundleDir, isPublicPath f.1 = false) := by
  have hcap := (publicBundleOf_files_le_fileCap b bundleDir).1
  have hpaths : ∀ f ∈ (publicBundleOf b).files bundleDir,
      f.1 = "bundle/identity-key" ∨ f.1 = "bundle/registration-id" ∨
      f.1 = "bundle/signed-pre-key" ∨ f.1 = "bundle/kyber-pre-key" ∨
      f.1 = "bundle/one-time-pre-key" := by
    intro f hf; unfold PublicBundle.files publicBundleOf bundleDir at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl | rfl) | hopk
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · cases hb : b.opk with
      | none => simp [hb] at hopk
      | some ik =>
          simp only [hb, Option.map_some, List.mem_singleton] at hopk
          subst hopk; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rcases hpaths f hf with h | h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inl ⟨"bundle", "identity-key", by decide, by decide⟩)
    · exact Or.inr (Or.inl ⟨"bundle", "registration-id", by decide, by decide⟩)
    · exact Or.inr (Or.inl ⟨"bundle", "signed-pre-key", by decide, by decide⟩)
    · exact Or.inr (Or.inl ⟨"bundle", "kyber-pre-key", by decide, by decide⟩)
    · exact Or.inr (Or.inl ⟨"bundle", "one-time-pre-key", by decide, by decide⟩)
  · intro f hf
    have hlen := (hcap f.1 f.2 hf).2
    rcases hpaths f hf with h | h | h | h | h <;>
      exact ⟨by rw [h]; decide, by rw [h]; decide, hlen⟩
  · intro f hf
    rcases hpaths f hf with h | h | h | h | h <;> (rw [h]; decide)

private theorem filesOf_append_nonPublic_eq {dir extra : List (String × List (BitVec 8))}
    {coins : List (BitVec 8)}
    (hkeysD : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeysE : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnpubE : ∀ f ∈ extra, isPublicPath f.1 = false)
    {p : String} (hp : isPublicPath p = true) :
    filesOf (dir ++ extra ++ [(coinsFile, coins)]) p = filesOf dir p := by
  have hkeysEC : ∀ f ∈ extra ++ [(coinsFile, coins)], IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hkeysE f h1
    · rw [List.mem_singleton] at h2; subst h2; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  by_cases hkg : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [List.append_assoc]
    refine filesOf_append_kg_right dir (extra ++ [(coinsFile, coins)]) p hkg hkeysEC ?_
    intro f hf heq
    rcases List.mem_append.mp hf with h1 | h2
    · have hf_np := hnpubE f h1
      unfold isPublicPath at hp hf_np; rw [heq] at hp; rw [hp] at hf_np; cases hf_np
    · rw [List.mem_singleton] at h2; subst h2
      dsimp only at heq; unfold isPublicPath at hp; rw [heq, norm_coinsFile] at hp; cases hp
  · rw [List.append_assoc,
        filesOf_of_not_isKeygenFsKey _ p
          (fun f hf => (List.mem_append.mp hf).elim (hkeysD f) (hkeysEC f)) hkg,
        filesOf_of_not_isKeygenFsKey _ p hkeysD hkg]

/-! ## 2. Clause 1: `keygenTotal` -/

private theorem keygenTotal_of_elfCorrect {elf : ElfImage} (hCorr : CliPqxdhElfCorrect elf) :
    ∀ (P : Party) (n : ℕ), n ≤ 100 →
      ∀ (t : List.Vector (BitVec 8) (cliKeygenTapeLen n)),
        let i := cliKeygenInputs (keygenPartyAddress P) n t
        (∃ fs, cliRun elf i = some (.exited 0 [] fs)) ∨
          CliReachesSampleNttStuckKeygen elf i := by
  intro P n hn t
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  rcases (hCorr X).2.2.1 P n hn t with ⟨o, hrun, rfl⟩ | ⟨_, hexc⟩
  · exact Or.inl ⟨_, hrun⟩
  · exact Or.inr hexc

/-! ## 3. Clause 2: `gameTraceSilentAndTotal` -/

private theorem mem_support_map_iff {α β : Type} {f : α → β} {oa : ProbComp α} {y : β} :
    y ∈ support (f <$> oa) ↔ ∃ x ∈ support oa, f x = y := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, eq_comm]

/-- Monadic support invariant for `WriterT (List Inputs) ProbComp`: every trace in the support
satisfies postcondition `P` and calls `run₀` only on inputs satisfying
`CliRunCallSilentAndTotal run₀ i`. -/
private def LogTotal {α : Type} (run₀ : CliRun) (P : α → Prop)
    (m : WriterT (List Inputs) ProbComp α) : Prop :=
  ∀ z ∈ support (WriterT.run m), P z.1 ∧ ∀ i ∈ z.2, CliRunCallSilentAndTotal run₀ i

private theorem cliRunCallSilentAndTotal_of_odre {run₀ : CliRun} {i : Inputs}
    {f₁ f₂ : String → Option (List (BitVec 8))} {o₁ o₂ : Outcome}
    (hrun : run₀ i = some o₂) (hODRE : OutcomeDirReadEquiv f₁ f₂ o₁ o₂)
    (hOut : ∀ c out fs, o₁ = .exited c out fs →
      (c ≠ 0 → out = []) ∧
      (i.argv.head? = some "keygen" ∨ i.argv.head? = some "init" → out = [])) :
    CliRunCallSilentAndTotal run₀ i := by
  unfold CliRunCallSilentAndTotal
  rw [hrun]
  cases o₁ with
  | aborted =>
      cases o₂ with
      | aborted => trivial
      | exited _ _ _ => cases hODRE
  | exited c₁ out₁ fs₁ =>
      cases o₂ with
      | aborted => cases hODRE
      | exited c₂ out₂ fs₂ =>
          obtain ⟨rfl, rfl, _, _⟩ := hODRE
          exact hOut c₁ out₁ fs₁ rfl

private theorem pqxdhExpectedOutcome_nonZero_nil {W : PEParams} {i : Inputs}
    {r : Option (Option (PqParty × List (BitVec 8)))} {c : Nat} {out : List (BitVec 8)}
    {fs : String → Option (List (BitVec 8))}
    (h : pqxdhExpectedOutcome W i r = .exited c out fs) (hc : c ≠ 0) : out = [] := by
  rcases r with _ | (_ | ⟨st', out'⟩) <;>
    simp only [pqxdhExpectedOutcome, observe, Option.map_none, Option.map_some] at h
  · cases h
  · cases h; rfl
  · cases h; exact absurd rfl hc

private theorem pqxdhExpectedOutcome_pqInitModel_stdout_nil {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {i : Inputs} {st : PqParty} {b : PreKeyBundleFields}
    {t : List.Vector (BitVec 8) initiateTapeLen} {c : Nat} {out : List (BitVec 8)}
    {fs : String → Option (List (BitVec 8))}
    (h : pqxdhExpectedOutcome W i (pqInitModel X W st b t) = .exited c out fs) : out = [] := by
  unfold pqInitModel at h
  split_ifs at h
  · simp only [pqxdhExpectedOutcome, observe, Option.map_some, Option.map_none] at h
    cases h; rfl
  · cases hi : initiateState X W st.party st.me b t <;> rw [hi] at h <;>
      simp only [pqxdhExpectedOutcome, observe, Option.map_some, Option.map_none] at h <;>
      cases h <;> rfl

private theorem LogTotal.pure {α : Type} {run₀ : CliRun} {P : α → Prop} {a : α} (ha : P a) :
    LogTotal run₀ P (Pure.pure a : WriterT (List Inputs) ProbComp α) := by
  intro z hz
  change z ∈ support (Pure.pure (a, ([] : List Inputs)) : ProbComp (α × List Inputs)) at hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨ha, fun _ h => nomatch h⟩

private theorem LogTotal.bind {α β : Type} {run₀ : CliRun} {P : α → Prop} {Q : β → Prop}
    {m : WriterT (List Inputs) ProbComp α} {f : α → WriterT (List Inputs) ProbComp β}
    (hm : LogTotal run₀ P m) (hf : ∀ a, P a → LogTotal run₀ Q (f a)) :
    LogTotal run₀ Q (m >>= f) := by
  intro z hz
  rw [WriterT.run_bind, mem_support_bind_iff] at hz
  rcases hz with ⟨⟨a, w₁⟩, h1, h2⟩
  rw [mem_support_map_iff] at h2
  rcases h2 with ⟨⟨b, w₂⟩, h2', h3⟩
  subst h3
  obtain ⟨ha, hw₁⟩ := hm (a, w₁) h1
  obtain ⟨hb, hw₂⟩ := hf a ha (b, w₂) h2'
  exact ⟨hb, fun i hi => (List.mem_append.mp hi).elim (hw₁ i) (hw₂ i)⟩

private theorem LogTotal.liftM {α : Type} {run₀ : CliRun} {P : α → Prop} {p : ProbComp α}
    (hp : ∀ a ∈ support p, P a) :
    LogTotal run₀ P (MonadLift.monadLift p : WriterT (List Inputs) ProbComp α) := by
  intro z hz
  have hrun : WriterT.run (MonadLift.monadLift p : WriterT (List Inputs) ProbComp α) =
      (fun a => (a, ([] : List Inputs))) <$> p := rfl
  rw [hrun, mem_support_map_iff] at hz
  rcases hz with ⟨a, ha, rfl⟩
  exact ⟨hp a ha, fun _ h => nomatch h⟩

private theorem LogTotal.cliKeygenRunLogged {run₀ : CliRun} {P : Option Outcome → Prop}
    {i : Inputs} (hsil : CliRunCallSilentAndTotal run₀ i) (hp : P (run₀ i)) :
    LogTotal run₀ P (CryptoVerification.E2E.cliKeygenRunLogged run₀ i) := by
  intro z hz
  have hrun : WriterT.run (CryptoVerification.E2E.cliKeygenRunLogged run₀ i) =
      (Pure.pure (run₀ i, [i]) : ProbComp (Option Outcome × List Inputs)) := by
    unfold CryptoVerification.E2E.cliKeygenRunLogged
    rw [WriterT.run_bind]
    change (Pure.pure (PUnit.unit, [i]) >>= fun x => (fun y => (y.1, x.2 ++ y.2)) <$> Pure.pure (run₀ i, [])) = _
    simp [map_pure]
  rw [hrun, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  refine ⟨hp, fun j hj => ?_⟩
  rw [List.mem_singleton] at hj; subst hj; exact hsil

private def S2Total {σ τ α : Type} (run₀ : CliRun) (Inv : σ → Prop)
    (m : StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) α) : Prop :=
  ∀ ds st, Inv ds → LogTotal run₀ (fun r => Inv r.1.2) ((m.run ds).run st)

private theorem S2Total.pure {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop} (a : α) :
    S2Total run₀ Inv (Pure.pure a : StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) α) :=
  fun _ _ h => LogTotal.pure h

private theorem S2Total.ite {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop}
    (c : Prop) [Decidable c]
    {t e : StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) α}
    (ht : c → S2Total run₀ Inv t) (he : ¬ c → S2Total run₀ Inv e) :
    S2Total run₀ Inv (if c then t else e) := by
  split_ifs with hc
  · exact ht hc
  · exact he hc

private theorem S2Total.bind {σ τ α β : Type} {run₀ : CliRun} {Inv : σ → Prop}
    {m : StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) α}
    {f : α → StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) β}
    (hm : S2Total run₀ Inv m) (hf : ∀ a, S2Total run₀ Inv (f a)) :
    S2Total run₀ Inv (m >>= f) := by
  intro ds st h
  simp only [StateT.run_bind]
  exact LogTotal.bind (hm ds st h) fun ⟨⟨a, ds'⟩, st'⟩ h' => hf a ds' st' h'

private theorem S2Total.get {σ τ : Type} {run₀ : CliRun} {Inv : σ → Prop} :
    S2Total run₀ Inv (MonadState.get : StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) σ) :=
  fun _ _ h => LogTotal.pure h

private theorem S2Total.get_bind {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop}
    {f : σ → StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) α}
    (hf : ∀ ds, Inv ds → S2Total run₀ Inv (f ds)) :
    S2Total run₀ Inv (MonadState.get >>= f) := by
  intro ds st hInv
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  exact hf ds hInv ds st hInv

private theorem S2Total.set {σ τ : Type} {run₀ : CliRun} {Inv : σ → Prop} {ds' : σ} (h' : Inv ds') :
    S2Total run₀ Inv (MonadStateOf.set ds' : StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) PUnit) :=
  fun _ _ _ => LogTotal.pure h'

private theorem S2Total.modify {σ τ : Type} {run₀ : CliRun} {Inv : σ → Prop}
    (f : σ → σ) (hf : ∀ ds, Inv ds → Inv (f ds)) :
    S2Total run₀ Inv (modify f : StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) PUnit) :=
  fun ds _ h => LogTotal.pure (hf ds h)

private theorem S2Total.lift_get {σ τ : Type} {run₀ : CliRun} {Inv : σ → Prop} :
    S2Total run₀ Inv
      (StateT.lift (MonadState.get : StateT τ (WriterT (List Inputs) ProbComp) τ) :
        StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) τ) :=
  fun _ _ h => LogTotal.pure h

private theorem S2Total.lift_set {σ τ : Type} {run₀ : CliRun} {Inv : σ → Prop} (st' : τ) :
    S2Total run₀ Inv
      (StateT.lift (MonadStateOf.set st' : StateT τ (WriterT (List Inputs) ProbComp) PUnit) :
        StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) PUnit) :=
  fun _ _ h => LogTotal.pure h

private theorem S2Total.lift_prob {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop}
    (p : ProbComp α) :
    S2Total run₀ Inv
      (StateT.lift (liftM p : StateT τ (WriterT (List Inputs) ProbComp) α) :
        StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) α) := by
  intro ds st h
  have hrun : (((StateT.lift (liftM p : StateT τ (WriterT (List Inputs) ProbComp) α)).run ds).run st) =
      (MonadLift.monadLift p : WriterT (List Inputs) ProbComp α) >>= fun a => Pure.pure ((a, ds), st) := by
    simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure]
    change ((MonadLift.monadLift p : WriterT (List Inputs) ProbComp α) >>= fun a => Pure.pure (a, st)) >>= _ = _
    simp only [bind_assoc, pure_bind]
  rw [hrun]
  exact LogTotal.bind (LogTotal.liftM (P := fun _ => True) fun _ _ => trivial) fun _ _ =>
    LogTotal.pure (P := fun r : (α × σ) × τ => Inv r.1.2) h

private theorem S2Total.lift_liftStateT {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop}
    (m : StateT τ ProbComp α) :
    S2Total run₀ Inv
      (StateT.lift (liftStateT m) : StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) α) := by
  intro ds st h
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure]
  exact LogTotal.bind (LogTotal.liftM (P := fun _ => True) fun _ _ => trivial) fun _ _ =>
    LogTotal.pure (P := fun r : (α × σ) × τ => Inv r.1.2) h

private theorem S2Total.bind_lift2 {σ τ α β : Type} {run₀ : CliRun} {Inv : σ → Prop} {P : α → Prop}
    {m : WriterT (List Inputs) ProbComp α} (hm : LogTotal run₀ P m)
    {f : α → StateT σ (StateT τ (WriterT (List Inputs) ProbComp)) β}
    (hf : ∀ a, P a → S2Total run₀ Inv (f a)) :
    S2Total run₀ Inv (StateT.lift (StateT.lift m) >>= f) := by
  intro ds st hInv
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact LogTotal.bind hm fun a ha => hf a ha ds st hInv

private theorem S2Total.of_prob {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop}
    (m : StateT σ (StateT τ ProbComp) α)
    (hpres : ∀ ds st, Inv ds → ∀ r ∈ support ((m.run ds).run st), Inv r.1.2) :
    S2Total run₀ Inv (fun ds st => MonadLift.monadLift ((m.run ds).run st)) :=
  fun ds st hInv => LogTotal.liftM (hpres ds st hInv)

private theorem S2Total.simulateQ {ι σ τ α : Type} {spec : OracleSpec ι}
    {run₀ : CliRun} {Inv : σ → Prop}
    (impl : QueryImpl spec (StateT σ (StateT τ (WriterT (List Inputs) ProbComp))))
    (himpl : ∀ q, S2Total run₀ Inv (impl q))
    (oa : OracleComp spec α) :
    S2Total run₀ Inv (_root_.simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro ds st hInv
      exact LogTotal.pure hInv
  | query_bind q k ih =>
      intro ds st hInv
      have hrun : ((_root_.simulateQ impl (liftM (OracleSpec.query q) >>= k)).run ds).run st =
          ((impl q).run ds).run st >>= fun ((a, ds'), st') => ((_root_.simulateQ impl (k a)).run ds').run st' := by
        simp [simulateQ_bind, simulateQ_query, StateT.run_bind]
      rw [hrun]
      exact LogTotal.bind (himpl q ds st hInv) fun ⟨⟨a, ds'⟩, st'⟩ hInv' => ih a ds' st' hInv'

private theorem sessionVersion_of_messageEncrypt {PQ PQC : Type} [Inhabited PQ]
    {C : Crypto} {codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec}
    {spqr : CryptoGames.LibsignalSession.Spqr PQ PQC} {addrs : Option Bytes}
    {ptext : Bytes} {coins : PQC} {s s' : SessionState PQ} {msg : SignalMessage}
    (h : SessionState.messageEncrypt C codec spqr addrs ptext coins s = (.ok msg, s')) :
    s'.sessionVersion = s.sessionVersion := by
  unfold SessionState.messageEncrypt at h
  rcases hf : CryptoGames.LibsignalSession.Mut.exec OutgoingTripleRatchet.fromSessionState s with ⟨_ | o, s1⟩
  · rw [hf] at h; cases h
  · rw [hf] at h; dsimp only at h
    rcases he : CryptoGames.LibsignalSession.Mut.exec
        (OutgoingTripleRatchet.encrypt C codec spqr ptext (s.encryptAddresses addrs) coins) o with ⟨_ | _, o'⟩
    · rw [he] at h; cases h
    · rw [he] at h; simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨-, rfl⟩
      have hs1v : s1.sessionVersion = s.sessionVersion := by
        unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hf
        simp only [CryptoGames.LibsignalSession.Mut.exec, ExceptT.run, StateT.run,
          bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure, ExceptT.pure,
          get, getThe, MonadStateOf.get, StateT.get, modifyGet, MonadStateOf.modifyGet,
          ExceptT.lift, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
          liftM, Functor.map, StateT.map] at hf
        cases hsc : s.senderChain with
        | none =>
            simp [hsc, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, Pure.pure, StateT.pure] at hf
        | some sc =>
            simp only [hsc, StateT.bind, StateT.map, StateT.modifyGet, StateT.get,
              ExceptT.bindCont, pure_bind] at hf
            split_ifs at hf
            · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, Pure.pure, StateT.pure,
                StateT.bind, ExceptT.bindCont] at hf
              cases hf
            · cases hrem : s.remoteIdentity with
              | none =>
                  simp [hrem, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, Pure.pure, StateT.pure] at hf
              | some rem =>
                  simp only [hrem, StateT.pure, Pure.pure, Prod.mk.injEq, Except.ok.injEq] at hf
                  rcases hf with ⟨-, rfl⟩; rfl
      exact hs1v

private theorem sessionVersion_of_tryDecryptFromRecord {PQ PQC : Type} [Inhabited PQ]
    {C : Crypto} {spqr : CryptoGames.LibsignalSession.Spqr PQ PQC} {expected : Option Bytes}
    {m : SignalMessage} {ty : MessageType} {coins : BitVec 256} {s s' : SessionState PQ} {pt : Bytes}
    (h : SessionState.tryDecryptFromRecord C spqr expected m ty coins s = (.ok pt, s')) :
    s'.sessionVersion = s.sessionVersion := by
  unfold SessionState.tryDecryptFromRecord at h
  split_ifs at h
  · cases h
  · rcases hd : CryptoGames.LibsignalSession.Mut.exec
        (SessionState.tryDecryptWithState C spqr expected m ty coins) s with ⟨_ | _, _⟩
    · rw [hd] at h; cases h
    · rw [hd] at h; simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨-, rfl⟩
      unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
        SessionState.takeRatchetState SessionState.takePqRatchetState at hd
      simp only [CryptoGames.LibsignalSession.Mut.exec, ExceptT.run, StateT.run,
        bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure, ExceptT.pure,
        get, getThe, MonadStateOf.get, StateT.get, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, CryptoGames.LibsignalSession.liftE, ExceptT.lift, monadLift,
        MonadLift.monadLift, MonadLiftT.monadLift, liftM, Functor.map, StateT.map, modify] at hd
      cases hrem : s.remoteIdentity with
      | none =>
          simp [hrem, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, Pure.pure, StateT.pure] at hd
      | some rem =>
          simp only [hrem, StateT.pure, Pure.pure] at hd
          rcases hdec : TripleRatchet.decrypt C spqr expected m ty coins
              ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
                CryptoGames.LibsignalSession.maxForwardJumps⟩,
               s.pqRatchetState, s.localIdentity, rem⟩ with ⟨_ | _, _⟩
          · rw [hdec] at hd
            simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, Pure.pure] at hd
            cases hd
          · rw [hdec] at hd
            cases hd; rfl

private theorem pqSendModel_preserves_lastResort_and_sess {W : PEParams} {st st' : PqParty}
    {m r out : List (BitVec 8)}
    (h : pqSendModel W st m r = some (some (st', out))) :
    lastResortUses st' = lastResortUses st ∧
    (∀ x g, st'.session = some (x, g) →
      ∃ g₀, st.session = some (x, g₀) ∧ g.session.sessionVersion = g₀.session.sessionVersion) := by
  unfold pqSendModel at h
  cases hs : st.session with
  | none => rw [hs] at h; cases h
  | some xg =>
      rcases xg with ⟨x, g⟩; rw [hs] at h; dsimp only at h
      rcases he : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
          ((pqxdhSessionParams W).sendAddrs g.party) m r g.session with ⟨e | msg, s'⟩
      · rw [he] at h; cases e <;> simp at h
      · rw [he] at h; dsimp only at h
        cases hr : g.session.remoteIdentity with
        | none => rw [hr] at h; cases h
        | some k =>
            rw [hr] at h; dsimp only at h
            by_cases ht : st.trusts k
            · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              refine ⟨rfl, fun x' g' h' => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h'
              rcases h' with ⟨rfl, rfl⟩
              exact ⟨g, rfl, sessionVersion_of_messageEncrypt he⟩
            · simp [ht] at h

private theorem pqRecvWhisperModel_preserves_lastResort_and_sess {W : PEParams} {st st' : PqParty}
    {c out : List (BitVec 8)} {rc : BitVec 256}
    (h : pqRecvWhisperModel W st c rc = some (some (st', out))) :
    lastResortUses st' = lastResortUses st ∧
    (∀ x g, st'.session = some (x, g) →
      ∃ g₀, st.session = some (x, g₀) ∧ g.session.sessionVersion = g₀.session.sessionVersion) := by
  unfold pqRecvWhisperModel at h
  cases hs : st.session with
  | none => rw [hs] at h; cases h
  | some xg =>
      rcases xg with ⟨x, g⟩; rw [hs] at h; dsimp only at h
      cases ht : SignalMessage.tryFrom protoSignalCodec c with
      | error _ => rw [ht] at h; cases h
      | ok msg =>
          rw [ht] at h; dsimp only at h; unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel at h
          rcases hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
              ((pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session with ⟨e | pt, s'⟩
          · rw [hd] at h; cases e <;> simp at h
          · rw [hd] at h; dsimp only at h
            cases hr : s'.remoteIdentity with
            | none => rw [hr] at h; cases h
            | some k =>
                rw [hr] at h; dsimp only at h
                by_cases htr : st.trusts k
                · simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  refine ⟨rfl, fun x' g' h' => ?_⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at h'
                  rcases h' with ⟨rfl, rfl⟩
                  exact ⟨g, rfl, sessionVersion_of_tryDecryptFromRecord hd⟩
                · simp [htr] at h

private theorem sum_map_append_seen_le
    (l : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)))
    (k : BitVec 32) (u : BitVec 32 × List.Vector (BitVec 8) 32)
    (hnd : (l.map Prod.fst).Nodup) :
    ((l.map fun (i, kk, s) => if i = k then (i, kk, s ++ [u]) else (i, kk, s)).map
        (fun x => x.2.2.length)).sum ≤
      (l.map (fun x => x.2.2.length)).sum + 1 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      rcases hd with ⟨i, kk, s⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte, List.length_append, List.length_singleton]
        have htl_id : (tl.map fun (j, kk', s') => if j = i then (j, kk', s' ++ [u]) else (j, kk', s')) = tl := by
          have hnot : ∀ e ∈ tl, e.1 ≠ i := fun e he h => hnd.1 (List.mem_map.mpr ⟨e, he, h⟩)
          clear ih hnd
          induction tl with
          | nil => rfl
          | cons e es ihes =>
              rcases e with ⟨j, kk', s'⟩
              have hne : j ≠ i := hnot (j, kk', s') (List.mem_cons_self ..)
              simp only [List.map_cons, hne, ↓reduceIte]
              exact congrArg _ (ihes fun x hx => hnot x (List.mem_cons_of_mem _ hx))
        rw [htl_id]; omega
      · simp only [hik, ↓reduceIte]
        have h := ih hnd.2
        exact Nat.add_le_add_left h s.length

private theorem lastResortUses_markKyberUsed_le {st st1 : PqParty} {m : PreKeyMessageFields}
    (hnd : (st.kyberLastResort.map Prod.fst).Nodup)
    (hm : markKyberUsed st m = some st1) :
    lastResortUses st1 ≤ lastResortUses st + 1 := by
  unfold markKyberUsed at hm
  split at hm
  · injection hm with h; subst h; unfold lastResortUses; dsimp only; omega
  · split at hm
    · cases hm
    · split_ifs at hm
      injection hm with h; subst h
      exact sum_map_append_seen_le st.kyberLastResort m.kpkId (m.spkId, m.baseKey) hnd

private theorem recvPrekeyState_aliceBase_and_version {X : UnreachedPqxdhPrimitives} {W : PEParams}
    {P : Party} {me : CryptoVerification.E2E.LocalIdentity} {k : ResponderPreKeySecrets}
    {m : PreKeyMessageFields} {rc : BitVec 256}
    {x : RecordExtras} {g : GhostState Bytes} {pt : List (BitVec 8)}
    (h : recvPrekeyState X W P me k m rc = some (some (x, g, pt))) :
    x.aliceBaseKey = djbKey m.baseKey ∧ g.session.sessionVersion = 4 := by
  unfold recvPrekeyState at h
  cases htf : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => rw [htf] at h; cases h
  | ok inner =>
      rw [htf] at h; dsimp only at h
      split_ifs at h
      · cases h
      · cases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X W)
            (CryptoVerification.E2E.acceptInput W me k m) with
        | none => rw [hacc] at h; cases h
        | some dk =>
            rw [hacc] at h; dsimp only at h
            rcases hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
                ((pqxdhSessionParams W).expectedAddrs P) inner .preKey rc _ with ⟨e | pt', s'⟩
            · rw [hd] at h; cases e <;> simp at h
            · rw [hd] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, -⟩
              refine ⟨rfl, ?_⟩
              have hv := sessionVersion_of_tryDecryptFromRecord hd
              exact hv

private theorem pqRecvPrekeyModel_preserves_bob {X : UnreachedPqxdhPrimitives} {W : PEParams}
    {st st' : PqParty} {m : PreKeyMessageFields} {rc : BitVec 256} {out : List (BitVec 8)}
    (hnd : (st.kyberLastResort.map Prod.fst).Nodup)
    (h : pqRecvPrekeyModel X W st m rc = some (some (st', out))) :
    (st.session = none → lastResortUses st' ≤ lastResortUses st + 1 ∧
      ∀ x g, st'.session = some (x, g) → x.aliceBaseKey = djbKey m.baseKey ∧ g.session.sessionVersion = 4) ∧
    (∀ x₀ g₀, st.session = some (x₀, g₀) →
      lastResortUses st' = lastResortUses st ∧
      ∀ x g, st'.session = some (x, g) → x = x₀ ∧ g.session.sessionVersion = g₀.session.sessionVersion) := by
  unfold pqRecvPrekeyModel at h
  cases htf : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => rw [htf] at h; cases h
  | ok inner =>
      rw [htf] at h; dsimp only at h
      by_cases htr : st.trusts ⟨⟨m.idPub⟩⟩
      · simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : st.session with
        | none =>
            rw [hs] at h; dsimp only at h
            refine ⟨fun _ => ?_, fun _ _ h' => by cases h'⟩
            cases hpk : preKeysNamedBy st m with
            | none => rw [hpk] at h; cases h
            | some k =>
                rw [hpk] at h; dsimp only at h
                cases hr : recvPrekeyState X W st.party st.me k m rc with
                | none => rw [hr] at h; cases h
                | some opt =>
                    rw [hr] at h
                    cases opt with
                    | none => cases h
                    | some triple =>
                        rcases triple with ⟨x, g, pt⟩
                        cases hmk : markKyberUsed st m with
                        | none => rw [hmk] at h; cases h
                        | some st1 =>
                            rw [hmk] at h
                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, -⟩
                            have hlr : lastResortUses { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x, g) } =
                                lastResortUses st1 := by
                              unfold removeOpk; cases m.opkId <;> rfl
                            refine ⟨hlr ▸ lastResortUses_markKyberUsed_le hnd hmk, fun x' g' h' => ?_⟩
                            simp only [Option.some.injEq, Prod.mk.injEq] at h'
                            rcases h' with ⟨rfl, rfl⟩
                            exact recvPrekeyState_aliceBase_and_version hr
        | some xg =>
            rcases xg with ⟨x₀, g₀⟩; rw [hs] at h; dsimp only at h
            refine ⟨fun h' => by { cases h' }, fun x₁ g₁ h1 => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
            split_ifs at h with hpm hrem
            · cases h
            · rcases hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
                  ((pqxdhSessionParams W).expectedAddrs g₀.party) inner .preKey rc g₀.session with ⟨e | pt, s'⟩
              · rw [hd] at h; cases e <;> simp at h
              · rw [hd] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, -⟩
                refine ⟨rfl, fun x' g' h' => ?_⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at h'
                rcases h' with ⟨rfl, rfl⟩
                exact ⟨rfl, sessionVersion_of_tryDecryptFromRecord hd⟩
            · cases h
      · simp [htr] at h

private theorem opkId_fin_of_copyPublicBundle_some {W : PEParams}
    {xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64}
    {P : Party} {n : Nat} (hn : n ≤ 100) {t : List.Vector (BitVec 8) (keygenTapeLen n)}
    {opkId? : Option UInt32} {bundleFiles : List (String × List (BitVec 8))}
    (hcb : copyPublicBundle
      (cliKeygenReadBack (cliKeygenAllPaths n)
        (filesOf (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
          (pqKeygenModel W xeddsaSign P n t).2 t.toList))) opkId? = some bundleFiles) :
    ∃ opkIdx? : Option (Fin n),
      (opkIdx?.map fun o => UInt32.ofNat (o.val + 1)) = opkId? := by
  cases opkId? with
  | none => exact ⟨none, rfl⟩
  | some id =>
      set d := cliKeygenReadBack (cliKeygenAllPaths n)
        (filesOf (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
          (pqKeygenModel W xeddsaSign P n t).2 t.toList))
      unfold copyPublicBundle at hcb
      simp only [Option.bind_eq_bind] at hcb
      cases h1 : keygenDirLookup d publicIdentityKeyFile with
      | none => simp [h1] at hcb
      | some _ =>
          simp only [h1, Option.bind_some] at hcb
          cases h2 : keygenDirLookup d publicRegistrationIdFile with
          | none => simp [h2] at hcb
          | some _ =>
              simp only [h2, Option.bind_some] at hcb
              cases h3 : keygenDirLookup d (publicSignedPreKeyFile 1#32) with
              | none => simp [h3] at hcb
              | some _ =>
                  simp only [h3, Option.bind_some] at hcb
                  cases h4 : keygenDirLookup d (publicLastResortKyberPreKeyFile 1#32) with
                  | none => simp [h4] at hcb
                  | some _ =>
                      simp only [h4, Option.bind_some] at hcb
                      cases h5 : keygenDirLookup d (publicOneTimePreKeyFile id.toBitVec) with
                      | none => simp [h5] at hcb
                      | some opkBs =>
          unfold keygenDirLookup at h5
          cases hf : d.reverse.find? (·.1 == publicOneTimePreKeyFile id.toBitVec) with
          | none => simp [hf] at h5
          | some e =>
              have hmem_rb : e ∈ d := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
              have hbeq := List.find?_some hf
              have heq_p : e.1 = publicOneTimePreKeyFile id.toBitVec := beq_iff_eq.mp hbeq
              dsimp only [d] at hmem_rb
              rw [cliKeygenReadBack, List.mem_filterMap] at hmem_rb
              rcases hmem_rb with ⟨q, hq, hmap⟩
              rcases Option.map_eq_some_iff.mp hmap with ⟨bs, _, he_eq⟩
              have hqp : q = publicOneTimePreKeyFile id.toBitVec := (congrArg Prod.fst he_eq).trans heq_p
              subst hqp
              unfold cliKeygenAllPaths at hq
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (((((ha | hb) | hc) | hd) | he) | hg)
              · rcases ha with h | h | h | h | h | h <;>
                  (have := congrArg Arm64.normalizePath h;
                   simp [norm_publicOneTimePreKeyFile, norm_addressFile, norm_identityKeyPairFile,
                     norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
                     norm_baseKeysFile] at this)
              · rcases List.mem_map.mp hb with ⟨k, _, h⟩
                have := congrArg Arm64.normalizePath h; simp [norm_publicOneTimePreKeyFile, norm_oneTimePreKeyFile] at this
              · rcases List.mem_map.mp hc with ⟨k, _, h⟩
                have := congrArg Arm64.normalizePath h; simp [norm_publicOneTimePreKeyFile, norm_oneTimeKyberPreKeyFile] at this
              · rcases hd with h | h | h | h <;>
                  (have := congrArg Arm64.normalizePath h;
                   simp [norm_publicOneTimePreKeyFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
                     norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at this)
              · rcases List.mem_map.mp he with ⟨k, hk, h⟩
                have hk_lt : k < n := List.mem_range.mp hk
                have hn' := congrArg Arm64.normalizePath h
                simp only [norm_publicOneTimePreKeyFile, List.cons.injEq, true_and, and_true] at hn'
                have hnat := toString_nat_inj hn'
                simp only [BitVec.toNat_ofNat] at hnat
                rw [Nat.mod_eq_of_lt (by omega)] at hnat
                refine ⟨some ⟨k, hk_lt⟩, ?_⟩
                simp only [Option.map_some, Option.some.injEq]
                apply UInt32.eq_of_toBitVec_eq
                apply BitVec.eq_of_toNat_eq
                change (BitVec.ofNat 32 (k + 1)).toNat = id.toBitVec.toNat
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hnat]
              · rcases List.mem_map.mp hg with ⟨k, _, h⟩
                have := congrArg Arm64.normalizePath h; simp [norm_publicOneTimePreKeyFile, norm_publicOneTimeKyberPreKeyFile] at this

private def PartyTotInv (P : Party) (n : Nat) (ekAPk : SignalPqxdh.Bytes) (s : KeygenCliPartyState) : Prop :=
  s.bin.party = P ∧
  s.paths = cliKeygenPartyPaths P n ∧
  ∃ st : PqParty,
    KeygenDirInv realPEParams P n st s.dir ∧
    (st.session = none → lastResortUses st = 0) ∧
    lastResortUses st ≤ 1 ∧
    (P = .B → s.bin.bytes.isEmpty = true → st.session = none) ∧
    (P = .B → ∀ x g, st.session = some (x, g) →
      x.aliceBaseKey = djbKey (u8Vec 32 ekAPk) ∧ g.session.sessionVersion = 4)

private def TotalInv (S : SignalPqxdh.Setup) (l : Nat) (ds : KeygenCliDriverState S l) : Prop :=
  (∀ u dir_u, (u, dir_u) ∈ ds.prinDirs →
    ∃ t : List.Vector (BitVec 8) (keygenTapeLen S.N_opk),
      let r := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk t
      dir_u = cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
        (filesOf (encodeKeygenOut realPEParams r.1 r.2 t.toList))) ∧
  (∀ bi ∈ ds.insts, ∀ gs, bi.gs = some gs →
    PartyTotInv .A S.N_opk bi.hdr.ekAPk (gs.st .A) ∧
    PartyTotInv .B S.N_opk bi.hdr.ekAPk (gs.st .B))

private theorem logTotal_cliKeygenSendM {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {P : Party} {n ℓ : Nat} {ekAPk : SignalPqxdh.Bytes}
    (hn : n ≤ 100) (hℓ : ℓ < 10 ^ 6)
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    {s : KeygenCliPartyState} (hs : PartyTotInv P n ekAPk s)
    (m : Plain ℓ) (rs : BitVec 512) :
    LogTotal run₀ (fun out => PartyTotInv P n ekAPk out.1)
      (cliKeygenSendM (cliKeygenRunLogged run₀) s m.toList rs) := by
  obtain ⟨hparty, hpaths, st, hInv, hlr0, hlr1, hempB, hbob⟩ := hs
  let rVec : List.Vector (BitVec 8) 64 := ⟨coinBytes rs, CryptoVerification.LibsignalSpqrV1.coinBytes_length rs⟩
  let i₁ := pqSendInputs realPEParams st m.toList rVec
  have hmlt : m.toList.length < 2 ^ 32 := by rw [m.toList_length]; omega
  have hDom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
      ((st₀.session = none ∧
          ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
            i₁ = pqInitInputs realPEParams st₀ b t) ∨
        (∃ (m' : List (BitVec 8)) (r' : List.Vector (BitVec 8) 64),
          m'.length < 2 ^ 32 ∧ i₁ = pqSendInputs realPEParams st₀ m' r') ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ i₁ = pqRecvInputs realPEParams st₀ (wireWhisper :: c) rc) ∨
        (∃ (m' : PreKeyMessageFields) (rc : BitVec 256),
          m'.inner.length + 2048 < 2 ^ 32 ∧
          (∀ x g, st₀.session = some (x, g) → PqSessionMatches x g m') ∧
          i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: m'.bytes) rc) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ c.head? ≠ some wireWhisper ∧
          c.head? ≠ some wirePrekey ∧ i₁ = pqRecvInputs realPEParams st₀ c rc) ∨
        (∃ (body : List (BitVec 8)) (rc : BitVec 256),
          body.length < 2 ^ 32 ∧ PksmRejectedAt st₀ body ∧
          i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: body) rc)) :=
    ⟨st, hInv.2.1, Or.inr (Or.inl ⟨m.toList, rVec, hmlt, rfl⟩)⟩
  have hstP : st.party = P := hInv.1.1
  have hcoins : (coinBytes rs).length ≤ fileCapBytes := by
    rw [CryptoVerification.LibsignalSpqrV1.coinBytes_length]; unfold fileCapBytes; omega
  obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_via_hDir
    (cmd := .send (keygenPartyAddress s.bin.party.other)) (extra := []) (coins := coinBytes rs)
    (stdin := m.toList) hDir hInv hDom
    (by simp [i₁, pqSendInputs, CryptoVerification.SignalSession.pqInputs, hstP, hparty,
              keygenPartyAddress, partyAddress])
    rfl rfl (fun _ _ h => nomatch h) rfl (by simp) (by simp) (fun _ => by simp [NoBundleFiles])
    hcoins
  have hspec_eq := (hSpec st hInv.2.1).2.1 m.toList rVec hmlt
  have hm_cap : ¬ (m.toList.length > stdinCapBytes) := by
    rw [m.toList_length]; unfold stdinCapBytes; omega
  have hm_max : ¬ (m.toList.length > maxPlaintextBytes) := by
    rw [m.toList_length]; unfold maxPlaintextBytes; omega
  simp only [hm_cap, hm_max, ↓reduceIte] at hspec_eq
  have ho₁_eq : o₁ = pqxdhExpectedOutcome realPEParams i₁ (pqSendModel realPEParams st m.toList rVec.toList) := by
    apply Option.some.inj; rw [← ho₁]; exact hspec_eq
  have ho₂' : run₀ (cliKeygenSendInp s m.toList rs) = some o₂ := ho₂
  have hsil : CliRunCallSilentAndTotal run₀ (cliKeygenSendInp s m.toList rs) :=
    cliRunCallSilentAndTotal_of_odre ho₂' hODRE fun c out fs h =>
      ⟨fun hc => pqxdhExpectedOutcome_nonZero_nil (ho₁_eq.symm.trans h) hc,
       fun hcmd => by
         simp only [cliKeygenSendInp, cliKeygenDirInputs, Cmd.argv, List.head?_cons,
           Option.some.injEq] at hcmd
         rcases hcmd with h1 | h1 <;> exact absurd h1 (by decide)⟩
  unfold cliKeygenSendM
  rw [map_eq_pure_bind]
  refine LogTotal.bind (LogTotal.cliKeygenRunLogged (P := fun out => out = some o₂) hsil ho₂') fun out hout => ?_
  refine LogTotal.pure ?_
  rw [hout]
  have hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf; simp only [i₁, pqSendInputs, CryptoVerification.SignalSession.pqInputs,
      List.append_nil, List.mem_append, List.mem_singleton] at hf
    rcases hf with h1 | rfl
    · exact isKeygenFsKey_encodeDir realPEParams st f h1
    · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  have hkeysD : ∀ f ∈ s.dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hInv.2.2.1 f hf).1
  have hi₂_pub : ∀ p, isPublicPath p = true →
      filesOf (cliKeygenSendInp s m.toList rs).files p = filesOf s.dir p :=
    fun p hp => filesOf_append_nonPublic_eq hkeysD (by simp) (by simp) hp
  cases hmod : pqSendModel realPEParams st m.toList rVec.toList with
  | none =>
      rw [hmod] at ho₁_eq; subst ho₁_eq
      have hnone := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE (fun _ _ h => nomatch h)
      rw [hparty, hpaths, hnone]
      exact ⟨hparty, hpaths, st, hInv, hlr0, hlr1, hempB, hbob⟩
  | some opt =>
      cases opt with
      | none =>
          rw [hmod] at ho₁_eq; subst ho₁_eq
          have hnone := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE (fun _ _ h => by cases h)
          rw [hparty, hpaths, hnone]
          exact ⟨hparty, hpaths, st, hInv, hlr0, hlr1, hempB, hbob⟩
      | some stOut =>
          rcases stOut with ⟨st', wire⟩
          rw [hmod] at ho₁_eq; subst ho₁_eq
          have hstep : PqStep X realPEParams st st' := PqStep.send m.toList rVec st' wire hmlt hmod
          obtain ⟨hlr_eq, hsess_pres⟩ := pqSendModel_preserves_lastResort_and_sess hmod
          obtain ⟨dir', x', g', hs', hafter, hInv'⟩ :=
            cliKeygenAfter_of_pqStep hn hInv hstep (by omega) hkeys₁ hi₂_pub hODRE
          rw [hparty, hpaths, hafter]
          refine ⟨rfl, rfl, st', hInv', fun h' => by simp [hs'] at h', by omega,
            (fun _ he => by
              rw [CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at he; cases he),
            fun hB x g hg => ?_⟩
          obtain ⟨g₀, hg₀, hv⟩ := hsess_pres x g hg
          obtain ⟨hb1, hb2⟩ := hbob hB x g₀ hg₀
          exact ⟨hb1, hv.trans hb2⟩

private theorem logTotal_cliKeygenReceiveM {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {P : Party} {n ℓ : Nat}
    (hn : n ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    {s : KeygenCliPartyState} (hs : PartyTotInv P n hdr.ekAPk s)
    (c : List (BitVec 8)) (rc : BitVec 256) :
    LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv P n hdr.ekAPk res.1)
      (cliKeygenReceiveM (cliKeygenRunLogged run₀) ℓ regIdA hdr s c rc) := by
  obtain ⟨hparty, hpaths, st, hInv, hlr0, hlr1, hempB, hbob⟩ := hs
  have hstP : st.party = P := hInv.1.1
  have hcoins : (keyToBytes32 rc).length ≤ fileCapBytes := by
    simp [keyToBytes32, fileCapBytes]
  have hkeysD : ∀ f ∈ s.dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hInv.2.2.1 f hf).1
  have hi₂_pub : ∀ p, isPublicPath p = true →
      filesOf (cliKeygenRecvInp s c rc).files p = filesOf s.dir p :=
    fun p hp => filesOf_append_nonPublic_eq hkeysD (by simp) (by simp) hp
  have hcall_whisper : ∀ (body : List (BitVec 8)), c = wireWhisper :: body → body.length < 2 ^ 32 →
      LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv P n hdr.ekAPk res.1)
        ((fun r => r.map fun x => (x.1, x.2.1, x.2.2.1, CryptoGames.Ratchet.padOrTruncatePlain ℓ x.2.2.2)) <$>
          cliKeygenRecvM (cliKeygenRunLogged run₀) s c rc) := by
    intro body hc hblt
    let i₁ := pqRecvInputs realPEParams st (wireWhisper :: body) rc
    have hDom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
        ((st₀.session = none ∧ ∃ b t, i₁ = pqInitInputs realPEParams st₀ b t) ∨
         (∃ m' r', m'.length < 2 ^ 32 ∧ i₁ = pqSendInputs realPEParams st₀ m' r') ∨
         (∃ c' rc', c'.length < 2 ^ 32 ∧ i₁ = pqRecvInputs realPEParams st₀ (wireWhisper :: c') rc') ∨
         (∃ m' rc', m'.inner.length + 2048 < 2 ^ 32 ∧
           (∀ x g, st₀.session = some (x, g) → PqSessionMatches x g m') ∧
           i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: m'.bytes) rc') ∨
         (∃ c' rc', c'.length < 2 ^ 32 ∧ c'.head? ≠ some wireWhisper ∧
           c'.head? ≠ some wirePrekey ∧ i₁ = pqRecvInputs realPEParams st₀ c' rc') ∨
         (∃ body' rc', body'.length < 2 ^ 32 ∧ PksmRejectedAt st₀ body' ∧
           i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: body') rc')) :=
      ⟨st, hInv.2.1, Or.inr (Or.inr (Or.inl ⟨body, rc, hblt, rfl⟩))⟩
    obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_via_hDir
      (cmd := .recv (keygenPartyAddress s.bin.party.other)) (extra := []) (coins := keyToBytes32 rc)
      (stdin := c) hDir hInv hDom
      (by simp [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, hstP, hparty,
                keygenPartyAddress, partyAddress])
      (by simp [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, hc])
      rfl (fun _ _ h => nomatch h) rfl (by simp) (by simp) (fun _ => by simp [NoBundleFiles])
      hcoins
    have hspec_eq := (hSpec st hInv.2.1).2.2.1 body rc hblt
    have ho₁_eq : o₁ =
        if (wireWhisper :: body).length > stdinCapBytes then .exited 2 [] (filesOf i₁.files)
        else pqxdhExpectedOutcome realPEParams i₁ (pqRecvWhisperModel realPEParams st body rc) := by
      apply Option.some.inj; rw [← ho₁]; split_ifs at hspec_eq ⊢ <;> exact hspec_eq
    have ho₂' : run₀ (cliKeygenRecvInp s c rc) = some o₂ := ho₂
    have hsil : CliRunCallSilentAndTotal run₀ (cliKeygenRecvInp s c rc) :=
      cliRunCallSilentAndTotal_of_odre ho₂' hODRE fun c' out fs h =>
        ⟨fun hc' => by
          rw [ho₁_eq] at h
          split_ifs at h
          · cases h; rfl
          · exact pqxdhExpectedOutcome_nonZero_nil h hc',
         fun hcmd => by
          simp only [cliKeygenRecvInp, cliKeygenDirInputs, Cmd.argv, List.head?_cons,
            Option.some.injEq] at hcmd
          rcases hcmd with h1 | h1 <;> exact absurd h1 (by decide)⟩
    have hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1) := by
      intro f hf; simp only [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs,
        List.append_nil, List.mem_append, List.mem_singleton] at hf
      rcases hf with h1 | rfl
      · exact isKeygenFsKey_encodeDir realPEParams st f h1
      · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
    unfold cliKeygenRecvM
    rw [map_eq_pure_bind, map_eq_pure_bind, bind_assoc]
    refine LogTotal.bind (LogTotal.cliKeygenRunLogged (P := fun out => out = some o₂) hsil ho₂') fun out hout => by
      simp only [pure_bind]
      refine LogTotal.pure ?_
      rw [hout]
      by_cases hcap : (wireWhisper :: body).length > stdinCapBytes
      · simp only [hcap, ↓reduceIte] at ho₁_eq; subst ho₁_eq
        have hnone := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE (fun _ _ h => by cases h)
        rw [hparty, hpaths, hnone]; intro res h; cases h
      · simp only [hcap, ↓reduceIte] at ho₁_eq
        cases hmod : pqRecvWhisperModel realPEParams st body rc with
        | none =>
            rw [hmod] at ho₁_eq; subst ho₁_eq
            have hnone := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE (fun _ _ h => nomatch h)
            rw [hparty, hpaths, hnone]; intro res h; cases h
        | some opt =>
            cases opt with
            | none =>
                rw [hmod] at ho₁_eq; subst ho₁_eq
                have hnone := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE (fun _ _ h => by cases h)
                rw [hparty, hpaths, hnone]; intro res h; cases h
            | some stOut =>
                rcases stOut with ⟨st', pt⟩; rw [hmod] at ho₁_eq; subst ho₁_eq
                have hstep : PqStep X realPEParams st st' := PqStep.recvWhisper body rc st' pt hblt hmod
                obtain ⟨hlr_eq, hsess_pres⟩ := pqRecvWhisperModel_preserves_lastResort_and_sess hmod
                obtain ⟨dir', x', g', hs', hafter, hInv'⟩ :=
                  cliKeygenAfter_of_pqStep hn hInv hstep (by omega) hkeys₁ hi₂_pub hODRE
                rw [hparty, hpaths, hafter]
                intro res hres
                simp only [Option.map_some, Option.some.injEq] at hres
                cases hmsg : (CryptoVerification.E2E.bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with
                | none =>
                    rw [hmsg] at hres; subst hres
                    refine ⟨rfl, rfl, st', hInv', fun h' => by simp [hs'] at h', by omega,
                      (fun _ he => by
                        rw [CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at he; cases he),
                      fun hB x g hg => ?_⟩
                    obtain ⟨g₀, hg₀, hv⟩ := hsess_pres x g hg
                    obtain ⟨hb1, hb2⟩ := hbob hB x g₀ hg₀; exact ⟨hb1, hv.trans hb2⟩
                | some rmsg =>
                    cases rmsg with
                    | error _ =>
                        rw [hmsg] at hres; subst hres
                        refine ⟨rfl, rfl, st', hInv', fun h' => by simp [hs'] at h', by omega,
                          (fun _ he => by
                            rw [CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at he; cases he),
                          fun hB x g hg => ?_⟩
                        obtain ⟨g₀, hg₀, hv⟩ := hsess_pres x g hg
                        obtain ⟨hb1, hb2⟩ := hbob hB x g₀ hg₀; exact ⟨hb1, hv.trans hb2⟩
                    | ok msg =>
                        rw [hmsg] at hres; subst hres
                        refine ⟨rfl, rfl, st', hInv', fun h' => by simp [hs'] at h', by omega,
                          (fun _ he => by
                            rw [CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at he; cases he),
                          fun hB x g hg => ?_⟩
                        obtain ⟨g₀, hg₀, hv⟩ := hsess_pres x g hg
                        obtain ⟨hb1, hb2⟩ := hbob hB x g₀ hg₀; exact ⟨hb1, hv.trans hb2⟩
  have hcall_other : c.length < 2 ^ 32 → c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
      LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv P n hdr.ekAPk res.1)
        ((fun r => r.map fun x => (x.1, x.2.1, x.2.2.1, CryptoGames.Ratchet.padOrTruncatePlain ℓ x.2.2.2)) <$>
          cliKeygenRecvM (cliKeygenRunLogged run₀) s c rc) := by
    intro hclt hnw hnp
    let i₁ := pqRecvInputs realPEParams st c rc
    have hDom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
        ((st₀.session = none ∧ ∃ b t, i₁ = pqInitInputs realPEParams st₀ b t) ∨
         (∃ m' r', m'.length < 2 ^ 32 ∧ i₁ = pqSendInputs realPEParams st₀ m' r') ∨
         (∃ c' rc', c'.length < 2 ^ 32 ∧ i₁ = pqRecvInputs realPEParams st₀ (wireWhisper :: c') rc') ∨
         (∃ m' rc', m'.inner.length + 2048 < 2 ^ 32 ∧
           (∀ x g, st₀.session = some (x, g) → PqSessionMatches x g m') ∧
           i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: m'.bytes) rc') ∨
         (∃ c' rc', c'.length < 2 ^ 32 ∧ c'.head? ≠ some wireWhisper ∧
           c'.head? ≠ some wirePrekey ∧ i₁ = pqRecvInputs realPEParams st₀ c' rc') ∨
         (∃ body' rc', body'.length < 2 ^ 32 ∧ PksmRejectedAt st₀ body' ∧
           i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: body') rc')) :=
      ⟨st, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rc, hclt, hnw, hnp, rfl⟩))))⟩
    obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_via_hDir
      (cmd := .recv (keygenPartyAddress s.bin.party.other)) (extra := []) (coins := keyToBytes32 rc)
      (stdin := c) hDir hInv hDom
      (by simp [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, hstP, hparty,
                keygenPartyAddress, partyAddress])
      rfl rfl (fun _ _ h => nomatch h) rfl (by simp) (by simp) (fun _ => by simp [NoBundleFiles])
      hcoins
    have hspec_eq := (hSpec st hInv.2.1).2.2.2.2.1 c rc hclt hnw hnp
    have ho₁_eq : o₁ =
        if c.length > stdinCapBytes then .exited 2 [] (filesOf i₁.files)
        else .exited 1 [] (filesOf i₁.files) := by
      apply Option.some.inj; rw [← ho₁]; split_ifs at hspec_eq ⊢ <;> exact hspec_eq
    have ho₂' : run₀ (cliKeygenRecvInp s c rc) = some o₂ := ho₂
    have hsil : CliRunCallSilentAndTotal run₀ (cliKeygenRecvInp s c rc) :=
      cliRunCallSilentAndTotal_of_odre ho₂' hODRE fun c' out fs h =>
        ⟨fun _ => by rw [ho₁_eq] at h; split_ifs at h <;> cases h <;> rfl,
         fun _ => by rw [ho₁_eq] at h; split_ifs at h <;> cases h <;> rfl⟩
    unfold cliKeygenRecvM
    rw [map_eq_pure_bind, map_eq_pure_bind, bind_assoc]
    refine LogTotal.bind (LogTotal.cliKeygenRunLogged (P := fun out => out = some o₂) hsil ho₂') fun out hout => by
      simp only [pure_bind]
      refine LogTotal.pure ?_
      rw [hout]
      have hnz : ∀ out' fs', o₁ ≠ .exited 0 out' fs' := by
        rw [ho₁_eq]; split_ifs <;> intro _ _ h <;> cases h
      have hnone := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE hnz
      rw [hparty, hpaths, hnone]; intro res h; cases h
  have hcall_pksm_reject : ∀ (body : List (BitVec 8)), c = wirePrekey :: body →
      body.length < 2 ^ 32 → PksmRejectedAt st body →
      LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv P n hdr.ekAPk res.1)
        ((fun r => r.map fun x => (x.1, x.2.1, x.2.2.1, CryptoGames.Ratchet.padOrTruncatePlain ℓ x.2.2.2)) <$>
          cliKeygenRecvM (cliKeygenRunLogged run₀) s c rc) := by
    intro body hc hblt hrej
    let i₁ := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    have hDom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
        ((st₀.session = none ∧ ∃ b t, i₁ = pqInitInputs realPEParams st₀ b t) ∨
         (∃ m' r', m'.length < 2 ^ 32 ∧ i₁ = pqSendInputs realPEParams st₀ m' r') ∨
         (∃ c' rc', c'.length < 2 ^ 32 ∧ i₁ = pqRecvInputs realPEParams st₀ (wireWhisper :: c') rc') ∨
         (∃ m' rc', m'.inner.length + 2048 < 2 ^ 32 ∧
           (∀ x g, st₀.session = some (x, g) → PqSessionMatches x g m') ∧
           i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: m'.bytes) rc') ∨
         (∃ c' rc', c'.length < 2 ^ 32 ∧ c'.head? ≠ some wireWhisper ∧
           c'.head? ≠ some wirePrekey ∧ i₁ = pqRecvInputs realPEParams st₀ c' rc') ∨
         (∃ body' rc', body'.length < 2 ^ 32 ∧ PksmRejectedAt st₀ body' ∧
           i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: body') rc')) :=
      ⟨st, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨body, rc, hblt, hrej, rfl⟩))))⟩
    obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_via_hDir
      (cmd := .recv (keygenPartyAddress s.bin.party.other)) (extra := []) (coins := keyToBytes32 rc)
      (stdin := c) hDir hInv hDom
      (by simp [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, hstP, hparty,
                keygenPartyAddress, partyAddress])
      (by simp [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, hc])
      rfl (fun _ _ h => nomatch h) rfl (by simp) (by simp) (fun _ => by simp [NoBundleFiles])
      hcoins
    have hspec_eq := (hSpec st hInv.2.1).2.2.2.2.2 body rc hblt hrej
    have ho₁_eq : o₁ =
        if (wirePrekey :: body).length > stdinCapBytes then .exited 2 [] (filesOf i₁.files)
        else .exited 1 [] (filesOf i₁.files) := by
      apply Option.some.inj; rw [← ho₁]; split_ifs at hspec_eq ⊢ <;> exact hspec_eq
    have ho₂' : run₀ (cliKeygenRecvInp s c rc) = some o₂ := ho₂
    have hsil : CliRunCallSilentAndTotal run₀ (cliKeygenRecvInp s c rc) :=
      cliRunCallSilentAndTotal_of_odre ho₂' hODRE fun c' out fs h =>
        ⟨fun _ => by rw [ho₁_eq] at h; split_ifs at h <;> cases h <;> rfl,
         fun _ => by rw [ho₁_eq] at h; split_ifs at h <;> cases h <;> rfl⟩
    unfold cliKeygenRecvM
    rw [map_eq_pure_bind, map_eq_pure_bind, bind_assoc]
    refine LogTotal.bind (LogTotal.cliKeygenRunLogged (P := fun out => out = some o₂) hsil ho₂') fun out hout => by
      simp only [pure_bind]
      refine LogTotal.pure ?_
      rw [hout]
      have hnz : ∀ out' fs', o₁ ≠ .exited 0 out' fs' := by
        rw [ho₁_eq]; split_ifs <;> intro _ _ h <;> cases h
      have hnone := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE hnz
      rw [hparty, hpaths, hnone]; intro res h; cases h
  unfold cliKeygenReceiveM
  by_cases hlen : cliKeygenLenOk c = true
  · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hshort : c.length < 2 ^ 32 := by
      unfold cliKeygenLenOk CryptoVerification.E2E.shortCiphertext at hlen
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).1
    cases hP : s.bin.party with
    | A =>
        have hPA : P = .A := hparty.symm.trans hP; subst hPA
        by_cases hpre : (c.head? == some msgTypePreKey) = true
        · simp only [hpre, ↓reduceIte]; exact LogTotal.pure (fun _ h => nomatch h)
        · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
          have hnp : c.head? ≠ some wirePrekey := fun h => hpre (beq_iff_eq.mpr h)
          rcases hc : c with _ | ⟨hd, tl⟩
          · rw [← hc]; exact hcall_other hshort (by rw [hc]; simp) hnp
          · by_cases hw : hd = wireWhisper
            · rw [← hc]; exact hcall_whisper tl (by rw [hc, hw]) (by rw [hc] at hshort; simp at hshort; omega)
            · rw [← hc]; exact hcall_other hshort (by rw [hc]; simp [hw]) hnp
    | B =>
        have hPB : P = .B := hparty.symm.trans hP; subst hPB
        cases hdec : bhDecodePreKeyMsgE c with
        | none =>
            dsimp only
            split_ifs with hmal h1 h2
            · obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob (st := st)
                hmal (fun he => hempB rfl (by simpa using he)) (fun _ => hbob rfl)
              exact hcall_pksm_reject body hc_eq (by rw [hc_eq] at hshort; simp at hshort; omega) hrej
            · exact LogTotal.pure (fun _ h => nomatch h)
            · rcases hc : c with _ | ⟨hd, tl⟩
              · simp [hc] at h2
              · rw [hc] at h2; simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at h2
                rw [← hc]
                exact hcall_whisper tl (by rw [hc, h2]; rfl) (by rw [hc] at hshort; simp at hshort; omega)
            · exact LogTotal.pure (fun _ h => nomatch h)
        | some m =>
            dsimp only
            have hm_c : c = wirePrekey :: m.bytes := (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1
            have hm_len : m.inner.length + 2048 < 2 ^ 32 := by
              unfold cliKeygenLenOk at hlen; rw [hdec] at hlen
              exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).2
            have hcall_prekey : m.baseKey = u8Vec 32 hdr.ekAPk →
                LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv .B n hdr.ekAPk res.1)
                  ((fun r => r.map fun x => (x.1, x.2.1, x.2.2.1, CryptoGames.Ratchet.padOrTruncatePlain ℓ x.2.2.2)) <$>
                    cliKeygenRecvM (cliKeygenRunLogged run₀) s c rc) := by
              intro hbk
              have hmatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m := by
                intro x g hs
                obtain ⟨hb1, hb2⟩ := hbob rfl x g hs
                exact ⟨hb1.trans (congrArg djbKey hbk.symm), hb2⟩
              let i₁ := pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc
              have hDom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
                  ((st₀.session = none ∧ ∃ b t, i₁ = pqInitInputs realPEParams st₀ b t) ∨
                   (∃ m' r', m'.length < 2 ^ 32 ∧ i₁ = pqSendInputs realPEParams st₀ m' r') ∨
                   (∃ c' rc', c'.length < 2 ^ 32 ∧ i₁ = pqRecvInputs realPEParams st₀ (wireWhisper :: c') rc') ∨
                   (∃ m' rc', m'.inner.length + 2048 < 2 ^ 32 ∧
                     (∀ x g, st₀.session = some (x, g) → PqSessionMatches x g m') ∧
                     i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: m'.bytes) rc') ∨
                   (∃ c' rc', c'.length < 2 ^ 32 ∧ c'.head? ≠ some wireWhisper ∧
                     c'.head? ≠ some wirePrekey ∧ i₁ = pqRecvInputs realPEParams st₀ c' rc') ∨
                   (∃ body' rc', body'.length < 2 ^ 32 ∧ PksmRejectedAt st₀ body' ∧
                     i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: body') rc')) :=
                ⟨st, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rc, hm_len, hmatch, rfl⟩)))⟩
              obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_via_hDir
                (cmd := .recv (keygenPartyAddress s.bin.party.other)) (extra := []) (coins := keyToBytes32 rc)
                (stdin := c) hDir hInv hDom
                (by simp [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, hstP, hparty,
                          keygenPartyAddress, partyAddress])
                (by simp [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, hm_c])
                rfl (fun _ _ h => nomatch h) rfl (by simp) (by simp) (fun _ => by simp [NoBundleFiles])
                hcoins
              have hspec_eq := (hSpec st hInv.2.1).2.2.2.1 m rc hm_len hmatch
              have ho₁_eq : o₁ =
                  if (wirePrekey :: m.bytes).length > stdinCapBytes then .exited 2 [] (filesOf i₁.files)
                  else pqxdhExpectedOutcome realPEParams i₁ (pqRecvPrekeyModel X realPEParams st m rc) := by
                apply Option.some.inj; rw [← ho₁]; split_ifs at hspec_eq ⊢ <;> exact hspec_eq
              have ho₂' : run₀ (cliKeygenRecvInp s c rc) = some o₂ := ho₂
              have hsil : CliRunCallSilentAndTotal run₀ (cliKeygenRecvInp s c rc) :=
                cliRunCallSilentAndTotal_of_odre ho₂' hODRE fun c' out fs h =>
                  ⟨fun hc' => by
                    rw [ho₁_eq] at h
                    split_ifs at h
                    · cases h; rfl
                    · exact pqxdhExpectedOutcome_nonZero_nil h hc',
                   fun hcmd => by
                    simp only [cliKeygenRecvInp, cliKeygenDirInputs, Cmd.argv, List.head?_cons,
                      Option.some.injEq] at hcmd
                    rcases hcmd with h1 | h1 <;> exact absurd h1 (by decide)⟩
              have hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1) := by
                intro f hf; simp only [i₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs,
                  List.append_nil, List.mem_append, List.mem_singleton] at hf
                rcases hf with h1 | rfl
                · exact isKeygenFsKey_encodeDir realPEParams st f h1
                · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
              unfold cliKeygenRecvM
              rw [map_eq_pure_bind, map_eq_pure_bind, bind_assoc]
              refine LogTotal.bind (LogTotal.cliKeygenRunLogged (P := fun out => out = some o₂) hsil ho₂') fun out hout => by
                simp only [pure_bind]
                refine LogTotal.pure ?_
                rw [hout]
                by_cases hcap : (wirePrekey :: m.bytes).length > stdinCapBytes
                · simp only [hcap, ↓reduceIte] at ho₁_eq; subst ho₁_eq
                  have hnone := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE (fun _ _ h => by cases h)
                  rw [hparty, hpaths, hnone]; intro res h; cases h
                · simp only [hcap, ↓reduceIte] at ho₁_eq
                  cases hmod : pqRecvPrekeyModel X realPEParams st m rc with
                  | none =>
                      rw [hmod] at ho₁_eq; subst ho₁_eq
                      have hnone := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE (fun _ _ h => nomatch h)
                      rw [hparty, hpaths, hnone]; intro res h; cases h
                  | some opt =>
                      cases opt with
                      | none =>
                          rw [hmod] at ho₁_eq; subst ho₁_eq
                          have hnone := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE (fun _ _ h => by cases h)
                          rw [hparty, hpaths, hnone]; intro res h; cases h
                      | some stOut =>
                          rcases stOut with ⟨st', pt⟩; rw [hmod] at ho₁_eq; subst ho₁_eq
                          have hstep : PqStep X realPEParams st st' := PqStep.recvPrekey m rc st' pt hm_len hmatch hmod
                          obtain ⟨hpres0, hpres1⟩ := pqRecvPrekeyModel_preserves_bob hInv.2.1.2.2.2.2.2 hmod
                          have hlr' : lastResortUses st' ≤ 1 := by
                            cases hs0 : st.session with
                            | none => have := (hpres0 hs0).1; have := hlr0 hs0; omega
                            | some xg => rcases xg with ⟨x0, g0⟩; rw [(hpres1 x0 g0 hs0).1]; exact hlr1
                          have hbob' : ∀ x g, st'.session = some (x, g) →
                              x.aliceBaseKey = djbKey (u8Vec 32 hdr.ekAPk) ∧ g.session.sessionVersion = 4 := by
                            intro x g hg
                            cases hs0 : st.session with
                            | none =>
                                obtain ⟨h1, h2⟩ := (hpres0 hs0).2 x g hg
                                exact ⟨h1.trans (congrArg djbKey hbk), h2⟩
                            | some xg =>
                                rcases xg with ⟨x0, g0⟩
                                obtain ⟨rfl, hv⟩ := (hpres1 x0 g0 hs0).2 x g hg
                                obtain ⟨hb1, hb2⟩ := hbob rfl x g0 hs0
                                exact ⟨hb1, hv.trans hb2⟩
                          obtain ⟨dir', x', g', hs', hafter, hInv'⟩ :=
                            cliKeygenAfter_of_pqStep hn hInv hstep (by omega) hkeys₁ hi₂_pub hODRE
                          rw [hparty, hpaths, hafter]
                          intro res hres
                          simp only [Option.map_some, Option.some.injEq] at hres
                          cases hmsg : (CryptoVerification.E2E.bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with
                          | none =>
                              rw [hmsg] at hres; subst hres
                              exact ⟨rfl, rfl, st', hInv', fun h' => by simp [hs'] at h', hlr',
                                (fun _ he => by
                                  rw [CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at he; cases he),
                                fun _ => hbob'⟩
                          | some rmsg =>
                              cases rmsg with
                              | error _ =>
                                  rw [hmsg] at hres; subst hres
                                  exact ⟨rfl, rfl, st', hInv', fun h' => by simp [hs'] at h', hlr',
                                    (fun _ he => by
                                      rw [CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at he; cases he),
                                    fun _ => hbob'⟩
                              | ok msg =>
                                  rw [hmsg] at hres; subst hres
                                  exact ⟨rfl, rfl, st', hInv', fun h' => by simp [hs'] at h', hlr',
                                    (fun _ he => by
                                      rw [CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at he; cases he),
                                    fun _ => hbob'⟩
            split_ifs with h1 h2 h3
            · have heq_c : c = wirePrekey :: (bhExpectedPreKeyMsg regIdA hdr m.inner).bytes := eq_of_beq h2
              rw [heq_c, bhDecodePreKeyMsgE_wirePrekey_kg] at hdec
              have hm_eq : bhExpectedPreKeyMsg regIdA hdr m.inner = m := Option.some.inj hdec
              exact hcall_prekey (by rw [← hm_eq]; rfl)
            · exact LogTotal.pure (fun _ h => nomatch h)
            · have hhdr : bhHdrOfPreKeyMsg m = hdr := eq_of_beq h3
              have hek : vecU8 m.baseKey = hdr.ekAPk := congrArg SignalPqxdh.HandshakeHdr.ekAPk hhdr
              exact hcall_prekey (by rw [← hek, u8Vec_vecU8])
            · exact LogTotal.pure (fun _ h => nomatch h)
  · simp only [Bool.not_eq_true] at hlen
    simp only [hlen, Bool.not_false, ↓reduceIte]
    exact LogTotal.pure (fun _ h => nomatch h)

private theorem logTotal_cliOracleImplRM {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {n ℓ qep : Nat} {Pt : Type}
    (hn : n ≤ 100) (hℓ : ℓ < 10 ^ 6)
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (gs : GameState KeygenCliPartyState (Plain ℓ) Bytes)
    (hA : PartyTotInv .A n hdr.ekAPk (gs.st .A))
    (hB : PartyTotInv .B n hdr.ekAPk (gs.st .B))
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let scheme := cliKeygenSchemeM (cliKeygenRunLogged run₀) ℓ regIdA hdr (gs.st .A) (gs.st .B)
    let cfg := cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT
    LogTotal run₀ (fun r => PartyTotInv .A n hdr.ekAPk (r.2.st .A) ∧ PartyTotInv .B n hdr.ekAPk (r.2.st .B))
      ((cliOracleImplRM KeygenCliPartyState.bin scheme (2 + 1) qep cfg q).run gs) := by
  dsimp only
  have hP_inv : ∀ P : Party, PartyTotInv P n hdr.ekAPk (gs.st P) := fun P => by
    cases P with | A => exact hA | B => exact hB
  have hrecord : ∀ (s : GameState KeygenCliPartyState (Plain ℓ) Bytes) (P : Party) (st' : KeygenCliPartyState)
      (rec) (fl : Bool),
      PartyTotInv .A n hdr.ekAPk (s.st .A) → PartyTotInv .B n hdr.ekAPk (s.st .B) →
      PartyTotInv P n hdr.ekAPk st' →
      PartyTotInv .A n hdr.ekAPk ((s.record (2 + 1) P st' rec fl).st .A) ∧
      PartyTotInv .B n hdr.ekAPk ((s.record (2 + 1) P st' rec fl).st .B) := by
    intro s P st' rec fl ha hb hp
    cases P with
    | A => exact ⟨by simpa [CryptoGames.SM.GameState.record] using hp, by simpa [CryptoGames.SM.GameState.record] using hb⟩
    | B => exact ⟨by simpa [CryptoGames.SM.GameState.record] using ha, by simpa [CryptoGames.SM.GameState.record] using hp⟩
  have haccept : ∀ (s : GameState KeygenCliPartyState (Plain ℓ) Bytes) (P : Party) (st' : KeygenCliPartyState) (pos),
      PartyTotInv .A n hdr.ekAPk (s.st .A) → PartyTotInv .B n hdr.ekAPk (s.st .B) →
      PartyTotInv P n hdr.ekAPk st' →
      PartyTotInv .A n hdr.ekAPk ((s.accept P st' pos).st .A) ∧
      PartyTotInv .B n hdr.ekAPk ((s.accept P st' pos).st .B) := by
    intro s P st' pos ha hb hp
    cases P with
    | A => exact ⟨by simpa [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete] using hp,
                  by simpa [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete] using hb⟩
    | B => exact ⟨by simpa [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete] using ha,
                  by simpa [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete] using hp⟩
  have hep_st : ∀ (s s₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes) (P : Party) (bad : Bool),
      s.epMgmt (2 + 1) qep P bad = some s₁ → s₁.st = s.st := by
    intro s s₁ P bad h; unfold CryptoGames.SM.GameState.epMgmt at h
    split_ifs at h <;> simp at h <;> (cases h; rfl)
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · -- transmitRM
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, CryptoVerification.E2E.transmitRM]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact LogTotal.pure ⟨hA, hB⟩
    · split
      · exact LogTotal.pure ⟨hA, hB⟩
      · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine LogTotal.bind (LogTotal.liftM (P := fun _ => True) (fun _ _ => trivial)) fun x _ => ?_
        cases hep : gs.epMgmt (2 + 1) qep P x.2 with
        | none => exact LogTotal.pure ⟨hA, hB⟩
        | some s₁ =>
            have hst : s₁.st = gs.st := hep_st gs s₁ P x.2 hep
            have hP1 : PartyTotInv P n hdr.ekAPk (s₁.st P) := hst ▸ hP_inv P
            have hA1 : PartyTotInv .A n hdr.ekAPk (s₁.st .A) := hst ▸ hA
            have hB1 : PartyTotInv .B n hdr.ekAPk (s₁.st .B) := hst ▸ hB
            simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
            refine LogTotal.bind (logTotal_cliKeygenSendM hn hℓ hSpec hDir hP1 m x.1) fun out hout => ?_
            exact LogTotal.pure (hrecord s₁ P out.1 _ false hA1 hB1 hout)
  · -- challRM
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, CryptoVerification.E2E.challRM]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact LogTotal.pure ⟨hA, hB⟩
    · split
      · exact LogTotal.pure ⟨hA, hB⟩
      · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine LogTotal.bind (LogTotal.liftM (P := fun _ => True) (fun _ _ => trivial)) fun x _ => ?_
        cases hep : gs.epMgmt (2 + 1) qep P x.2 with
        | none => exact LogTotal.pure ⟨hA, hB⟩
        | some s₁ =>
            by_cases hch : (!(s₁.safeCh (2 + 1) P) || !(cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT).base.challAllowedIn (s₁.epoch P)) = true
            · simp only [hch, ↓reduceIte, StateT.run_pure]; exact LogTotal.pure ⟨hA, hB⟩
            · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
              have hst : s₁.st = gs.st := hep_st gs s₁ P x.2 hep
              have hP1 : PartyTotInv P n hdr.ekAPk (s₁.st P) := hst ▸ hP_inv P
              have hA1 : PartyTotInv .A n hdr.ekAPk (s₁.st .A) := hst ▸ hA
              have hB1 : PartyTotInv .B n hdr.ekAPk (s₁.st .B) := hst ▸ hB
              refine LogTotal.bind (logTotal_cliKeygenSendM hn hℓ hSpec hDir hP1 _ x.1) fun out hout => ?_
              exact LogTotal.pure (hrecord s₁ P out.1 _ true hA1 hB1 hout)
  · -- deliverRM
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, CryptoVerification.E2E.deliverRM]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact LogTotal.pure ⟨hA, hB⟩
    · cases htr : gs.inTransit P.other c with
      | none => exact LogTotal.pure ⟨hA, hB⟩
      | some r =>
          simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          refine LogTotal.bind (LogTotal.liftM (P := fun _ => True) (fun _ _ => trivial)) fun rc _ => ?_
          refine LogTotal.bind (logTotal_cliKeygenReceiveM hn hSpec hDir regIdA hdr (hP_inv P) c rc) fun opt hopt => ?_
          cases opt with
          | none =>
              by_cases hm : ((cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT).base.deliverWin &&
                  (cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT).must gs P r) = true <;>
                (simp only [hm, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind];
                 exact LogTotal.pure ⟨hA, hB⟩)
          | some res =>
              rcases res with ⟨st', t', i', m'⟩
              have hp' := hopt _ rfl
              by_cases hm : (((cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT).base.deliverWin &&
                  (cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT).must gs P r) &&
                  !decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg))) = true <;>
                (simp only [hm, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind];
                 exact LogTotal.pure (haccept gs P st' r.pos hA hB hp'))
  · -- injectRM
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, CryptoVerification.E2E.injectRM]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact LogTotal.pure ⟨hA, hB⟩
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine LogTotal.bind (LogTotal.liftM (P := fun _ => True) (fun _ _ => trivial)) fun rc _ => ?_
      refine LogTotal.bind (logTotal_cliKeygenReceiveM hn hSpec hDir regIdA hdr (hP_inv P) c rc) fun opt hopt => ?_
      cases opt with
      | none => exact LogTotal.pure ⟨hA, hB⟩
      | some res =>
          rcases res with ⟨st', t', i', m'⟩
          have hp' := hopt _ rfl
          by_cases hq : qep + 1 < t'
          · simp only [hq, ↓reduceIte, StateT.run_pure]; exact LogTotal.pure ⟨hA, hB⟩
          · simp only [hq, ↓reduceIte]
            by_cases htriv : gs.trivial (2 + 1) ⟨P.other, t', i'⟩
            · simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
              exact LogTotal.pure (haccept gs P st' ⟨P.other, t', i'⟩ hA hB hp')
            · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;>
                (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact LogTotal.pure ⟨hA, hB⟩)
  · -- corrR
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, liftStateT]
    refine LogTotal.liftM fun ⟨_, gs'⟩ hmem => ?_
    change (_, gs') ∈ support ((Option.map KeygenCliPartyState.bin <$> CryptoGames.SM.corrR _ P).run gs) at hmem
    rw [StateT.run_map, mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨_, gs''⟩, h1, h2⟩
    injection h2 with _ hgs_eq; subst hgs_eq
    unfold CryptoGames.SM.corrR at h1
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
    split_ifs at h1
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
      rcases h1 with ⟨-, rfl⟩; exact ⟨hA, hB⟩
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
      rcases h1 with ⟨-, rfl⟩; exact ⟨hA, hB⟩

private theorem s2Total_cliDrvKeygenStartM {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {S : SignalPqxdh.Setup} {ℓ : Nat}
    (hNopk : S.N_opk ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (P : SignalPqxdh.Primitives) (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S) :
    S2Total run₀ (TotalInv S ℓ) (cliDrvKeygenStartM S ℓ P (cliKeygenRunLogged run₀) mode sid) := by
  unfold cliDrvKeygenStartM
  refine S2Total.get_bind fun ds hInv => ?_
  cases hguard : CryptoVerification.E2E.keygenDrvGuard ds sid with
  | none => exact S2Total.pure _
  | some g =>
      rcases g with ⟨hdr, bnd, u_resp, j_resp⟩
      dsimp only
      refine S2Total.bind S2Total.lift_get fun st0 => ?_
      refine S2Total.bind (S2Total.lift_prob _) fun r1 => ?_
      rcases r1 with ⟨resp1, st1⟩
      cases resp1 <;> try exact S2Total.pure _
      dsimp only
      refine S2Total.bind (S2Total.lift_prob _) fun r2 => ?_
      rcases r2 with ⟨resp2, st⟩
      cases resp2 <;> try exact S2Total.pure _
      rename_i spkSk
      dsimp only
      refine S2Total.bind (S2Total.lift_prob _) fun t_dr => ?_
      cases hinit : ds.initTapes.find? (fun x => x.1 == sid) with
      | none => exact S2Total.pure _
      | some initRec =>
          rcases initRec with ⟨_, u_init, _, t_init⟩
          dsimp only
          cases hA_find : ds.prinDirs.find? (fun x => x.1 == u_init) with
          | none => exact S2Total.pure _
          | some pA =>
              rcases pA with ⟨uA', dirA_raw⟩
              dsimp only
              cases hB_find : ds.prinDirs.find? (fun x => x.1 == u_resp) with
              | none => exact S2Total.pure _
              | some pB =>
                  rcases pB with ⟨uB', dirB_raw⟩
                  dsimp only
                  refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
                  cases ds.prinRegIds.find? (fun x => x.1 == u_init) with
                  | none => exact S2Total.pure _
                  | some pRegA =>
                      dsimp only
                      cases ds.prinRegIds.find? (fun x => x.1 == u_resp) with
                      | none => exact S2Total.pure _
                      | some pRegB =>
                          dsimp only
                          cases hikA : keygenDirLookup dirA_raw publicIdentityKeyFile with
                          | none => exact S2Total.pure _
                          | some ikA_pubFile =>
                              dsimp only
                              cases hikB : keygenDirLookup dirB_raw publicIdentityKeyFile with
                              | none => exact S2Total.pure _
                              | some ikB_pubFile =>
                                  dsimp only
                                  cases CryptoVerification.E2E.keygenPubSignedPreKey? dirB_raw with
                                  | none => exact S2Total.pure _
                                  | some spkTriple =>
                                      dsimp only
                                      cases hcb : copyPublicBundle dirB_raw hdr.opkId? with
                                      | none => exact S2Total.pure _
                                      | some bundleFiles =>
  dsimp only
  obtain ⟨tA, htA⟩ := hInv.1 uA' dirA_raw (List.mem_of_find?_eq_some hA_find)
  obtain ⟨tB, htB⟩ := hInv.1 uB' dirB_raw (List.mem_of_find?_eq_some hB_find)
  set rA := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tA
  set rB := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tB
  have hikA_eq : ikA_pubFile = djbKey (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes := by
    have hlu := keygenDirLookup_readBack_encodeKeygenOut realPEParams realXeddsaSignVec .B hNopk tA
      (by unfold cliKeygenAllPaths; simp) (pqKeygenModel_pubIdentityKey_mem realPEParams realXeddsaSignVec .B S.N_opk tA)
    rw [htA] at hikA; exact Option.some.inj (hikA.symm.trans hlu)
  have hikB_eq : ikB_pubFile = djbKey (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes := by
    have hlu := keygenDirLookup_readBack_encodeKeygenOut realPEParams realXeddsaSignVec .B hNopk tB
      (by unfold cliKeygenAllPaths; simp) (pqKeygenModel_pubIdentityKey_mem realPEParams realXeddsaSignVec .B S.N_opk tB)
    rw [htB] at hikB; exact Option.some.inj (hikB.symm.trans hlu)
  obtain ⟨opkIdx?, hopk_eq⟩ := opkId_fin_of_copyPublicBundle_some hNopk (htB ▸ hcb)
  obtain ⟨spkB, hspkB⟩ : ∃ spkB, rB.1.signed = [(1#32, spkB)] := ⟨_, rfl⟩
  obtain ⟨klrB, hklrB⟩ : ∃ klrB, rB.1.kyberLastResort = [(1#32, klrB, [])] := ⟨_, rfl⟩
  let opkB? := opkIdx?.map fun o =>
    let opkSk := clampScalar (toByteVec 32 ((tB.toList.drop (452 + 352 * o.val)).take 32))
    (BitVec.ofNat 32 (o.val + 1), (keyPairOf realPEParams.C opkSk).publicKey.bytes)
  let bB : PreKeyBundleFields :=
    { idPub := (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes
      regId := rB.1.me.regId, spkId := 1#32
      spkPub := (keyPairOf realPEParams.C spkB.priv).publicKey.bytes
      spkSig := spkB.sig, kpkId := 1#32
      kpkPub := klrB.pub, kpkSig := klrB.sig, opk := opkB? }
  have hbundle_eq : bundleFiles = (publicBundleOf bB).files bundleDir := by
    have hcb2 := copyPublicBundle_keygen_eq_publicBundleOf realPEParams realXeddsaSignVec .B hNopk tB hspkB hklrB opkIdx?
    rw [hopk_eq] at hcb2; rw [htB] at hcb
    exact Option.some.inj (hcb.symm.trans hcb2)
  have hInvA_raw : KeygenDirInv realPEParams .B S.N_opk rA.1 dirA_raw := by
    rw [htA]; exact keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B hNopk tA
  have hInvB_raw : KeygenDirInv realPEParams .B S.N_opk rB.1 dirB_raw := by
    rw [htB]; exact keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B hNopk tB
  have hdirA_all : ∀ f ∈ dirA_raw, f.1 ∈ cliKeygenAllPaths S.N_opk := by
    intro f hf; rw [htA, cliKeygenReadBack, List.mem_filterMap] at hf
    rcases hf with ⟨q, hq, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨_, _, rfl⟩
    exact hq
  have hInvA0 := keygenDirInv_dirA_init hInvA_raw rfl rfl hdirA_all
    (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes
  have hInvB0 := keygenDirInv_pin_peer hInvB_raw rfl rfl
    (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes
  set stA0_pq : PqParty := { rA.1 with party := .A, peerId := some ⟨⟨(keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes⟩⟩ }
  set stB0_pq : PqParty := { rB.1 with peerId := some ⟨⟨(keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes⟩⟩ }
  set dirA_init := dirA_raw.filter (·.1 != addressFile) ++
    [(addressFile, utf8 (keygenPartyAddress .A).text),
     (identityFile (partyAddressName .B), ikB_pubFile)]
  have hInvA0' : KeygenDirInv realPEParams .A S.N_opk stA0_pq dirA_init := by
    simpa [dirA_init, hikB_eq, utf8, textBytes] using hInvA0
  let tFull := appendInitiateTape t_init t_dr
  let i₁ := pqInitInputs realPEParams stA0_pq bB tFull
  have hDom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
      ((st₀.session = none ∧ ∃ b t, i₁ = pqInitInputs realPEParams st₀ b t) ∨
       (∃ m' r', m'.length < 2 ^ 32 ∧ i₁ = pqSendInputs realPEParams st₀ m' r') ∨
       (∃ c' rc', c'.length < 2 ^ 32 ∧ i₁ = pqRecvInputs realPEParams st₀ (wireWhisper :: c') rc') ∨
       (∃ m' rc', m'.inner.length + 2048 < 2 ^ 32 ∧
         (∀ x g, st₀.session = some (x, g) → PqSessionMatches x g m') ∧
         i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: m'.bytes) rc') ∨
       (∃ c' rc', c'.length < 2 ^ 32 ∧ c'.head? ≠ some wireWhisper ∧
         c'.head? ≠ some wirePrekey ∧ i₁ = pqRecvInputs realPEParams st₀ c' rc') ∨
       (∃ body' rc', body'.length < 2 ^ 32 ∧ PksmRejectedAt st₀ body' ∧
         i₁ = pqRecvInputs realPEParams st₀ (wirePrekey :: body') rc')) :=
    ⟨stA0_pq, hInvA0'.2.1, Or.inl ⟨rfl, bB, tFull, rfl⟩⟩
  obtain ⟨hB_kg, hB_load, hB_npub⟩ := publicBundleOf_files_props bB
  have hcoins_init : tFull.toList.length ≤ fileCapBytes := by
    rw [tFull.toList_length]; unfold initiateTapeLen fileCapBytes; omega
  obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_via_hDir
    (cmd := .init (keygenPartyAddress .B) bundleDir) (extra := bundleFiles) (coins := tFull.toList)
    (stdin := []) hDir hInvA0' hDom
    (by simp [i₁, pqInitInputs, CryptoVerification.SignalSession.pqInputs, stA0_pq,
              keygenPartyAddress, partyAddress])
    rfl rfl (fun _ _ h => by injection h with _ h2; exact h2.symm)
    (by simp [i₁, pqInitInputs, CryptoVerification.SignalSession.pqInputs, hbundle_eq])
    (by rw [hbundle_eq]; exact hB_kg)
    (by rw [hbundle_eq]; exact hB_load)
    (fun hpd => by simp [i₁, pqInitInputs, CryptoVerification.SignalSession.pqInputs] at hpd)
    hcoins_init
  have ho₁_eq : o₁ = pqxdhExpectedOutcome realPEParams i₁ (pqInitModel X realPEParams stA0_pq bB tFull) := by
    apply Option.some.inj; rw [← ho₁]; exact (hSpec stA0_pq hInvA0'.2.1).1 bB tFull rfl
  have ho₂' : run₀ (cliKeygenInitInp dirA_init bundleFiles tFull) = some o₂ := ho₂
  have hsil : CliRunCallSilentAndTotal run₀ (cliKeygenInitInp dirA_init bundleFiles tFull) :=
    cliRunCallSilentAndTotal_of_odre ho₂' hODRE fun c out fs h =>
      have hout : out = [] := pqxdhExpectedOutcome_pqInitModel_stdout_nil (ho₁_eq.symm.trans h)
      ⟨fun _ => hout, fun _ => hout⟩
  have hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf; simp only [i₁, pqInitInputs, CryptoVerification.SignalSession.pqInputs,
      List.mem_append, List.mem_singleton] at hf
    rcases hf with (h1 | h2) | rfl
    · exact isKeygenFsKey_encodeDir realPEParams stA0_pq f h1
    · exact hB_kg f h2
    · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  have hkeysDA : ∀ f ∈ dirA_init, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths .A S.N_opk f.1 (hInvA0'.2.2.1 f hf).1
  have hi₂_pub : ∀ p, isPublicPath p = true →
      filesOf (cliKeygenInitInp dirA_init bundleFiles tFull).files p = filesOf dirA_init p :=
    fun p hp => filesOf_append_nonPublic_eq hkeysDA (hbundle_eq ▸ hB_kg) (hbundle_eq ▸ hB_npub) hp
  have hInitLog : LogTotal run₀
      (fun opt => ∀ stA0, opt = some stA0 → PartyTotInv .A S.N_opk hdr.ekAPk stA0)
      (cliKeygenInitM (cliKeygenRunLogged run₀) (cliKeygenPartyPaths .A S.N_opk) dirA_init bundleFiles
        (u8Vec 32 spkTriple.2.1) tFull) := by
    unfold cliKeygenInitM
    rw [map_eq_pure_bind]
    refine LogTotal.bind (LogTotal.cliKeygenRunLogged (P := fun out => out = some o₂) hsil ho₂') fun out hout => LogTotal.pure ?_
    rw [hout]
    cases hmod : pqInitModel X realPEParams stA0_pq bB tFull with
    | none =>
        rw [hmod] at ho₁_eq; subst ho₁_eq
        have hnone := cliKeygenAfter_of_nonZero_outcome (P := .A) (n := S.N_opk) hODRE (fun _ _ h => nomatch h)
        rw [hnone]; intro _ h; cases h
    | some opt =>
        cases opt with
        | none =>
            rw [hmod] at ho₁_eq; subst ho₁_eq
            have hnone := cliKeygenAfter_of_nonZero_outcome (P := .A) (n := S.N_opk) hODRE (fun _ _ h => by cases h)
            rw [hnone]; intro _ h; cases h
        | some stOut =>
            rcases stOut with ⟨stA1, out1⟩; rw [hmod] at ho₁_eq; subst ho₁_eq
            have hstep : PqStep X realPEParams stA0_pq stA1 :=
              PqStep.init bB tFull stA1 out1 rfl hmod
            have hlrA1 : lastResortUses stA1 = 0 := by
              unfold pqInitModel at hmod; split_ifs at hmod
              · cases hmod
              · cases hi : initiateState X realPEParams stA0_pq.party stA0_pq.me bB tFull with
                | none => rw [hi] at hmod; cases hmod
                | some xg =>
                    rw [hi] at hmod; simp only [Option.some.injEq, Prod.mk.injEq] at hmod
                    rcases hmod with ⟨rfl, -⟩; rfl
            obtain ⟨dirA1, xA1, gA1, hsA1, hafter, hInvA1⟩ :=
              cliKeygenAfter_of_pqStep hNopk hInvA0' hstep (by omega) hkeys₁ hi₂_pub hODRE
            rw [hafter]; intro stA0 hstA0
            simp only [Option.map_some, Option.some.injEq] at hstA0; subst hstA0
            exact ⟨rfl, rfl, stA1, hInvA1, fun _ => hlrA1, by omega,
              (fun h => nomatch h), (fun h => nomatch h)⟩
  refine S2Total.bind_lift2 hInitLog fun opt hopt => ?_
  cases opt with
  | none => exact S2Total.pure _
  | some stA0 =>
      have hInvA0_res := hopt stA0 rfl
      refine S2Total.bind (S2Total.lift_set _) fun _ => ?_
      refine S2Total.bind (S2Total.set ?_) fun _ => S2Total.pure _
      refine ⟨hInv.1, fun bi hbi gs hgs => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hbi
      rcases hbi with hbi_old | rfl
      · exact hInv.2 bi hbi_old gs hgs
      · cases hmode : mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk with
        | none => simp [hmode] at hgs
        | some bch =>
            simp only [hmode, Option.map_some, Option.some.injEq] at hgs
            subst hgs
            have hlrB0 : lastResortUses stB0_pq = 0 := by
              unfold lastResortUses
              change (rB.1.kyberLastResort.map (fun x => x.2.2.length)).sum = 0
              rw [hklrB]; simp
            refine ⟨hInvA0_res, ⟨rfl, rfl, stB0_pq, ?_, fun _ => hlrB0, by omega, fun _ _ => rfl, fun _ _ _ h => by cases h⟩⟩
            dsimp only [cliKeygenSchemeM, CryptoVerification.E2E.SMSchemeRM.initState]
            simpa [hikA_eq] using hInvB0

private theorem s2Total_cliDrvKeygenInitiateM {run₀ : CliRun} {S : SignalPqxdh.Setup} {ℓ : Nat}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bnd : SignalPqxdh.PreKeyBundleInput) :
    S2Total run₀ (TotalInv S ℓ)
      (cliDrvKeygenInitiateM (M := WriterT (List Inputs) ProbComp) S P sid u bnd) := by
  unfold cliDrvKeygenInitiateM
  refine S2Total.bind S2Total.lift_get fun st => ?_
  refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
  cases st.principals.find? (fun p => p.1 == u.val) with
  | none => exact S2Total.pure _
  | some p =>
      dsimp only
      refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
      refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
      refine S2Total.bind (S2Total.lift_prob _) fun t_init => ?_
      refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
      cases P.kemEncaps bnd.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) with
      | none => exact S2Total.pure _
      | some kemPair =>
          dsimp only
          refine S2Total.bind (S2Total.lift_prob _) fun dkro => ?_
          rcases dkro with ⟨drKeyReal, roCache'⟩
          dsimp only
          split
          · refine S2Total.bind (S2Total.pure _) fun _ => ?_
            refine S2Total.bind (S2Total.lift_set _) fun _ => ?_
            refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => ?_
            split <;> exact S2Total.pure _
          · refine S2Total.bind (S2Total.lift_prob _) fun _ => ?_
            refine S2Total.bind (S2Total.lift_set _) fun _ => ?_
            refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => ?_
            split <;> exact S2Total.pure _

private theorem s2Total_cliDrvKeygenAcceptOpkM {run₀ : CliRun} {S : SignalPqxdh.Setup} {ℓ : Nat}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr) :
    S2Total run₀ (TotalInv S ℓ)
      (cliDrvKeygenAcceptOpkM (M := WriterT (List Inputs) ProbComp) S P k j o hdr) := by
  unfold cliDrvKeygenAcceptOpkM
  refine S2Total.bind S2Total.lift_get fun st => ?_
  refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
  refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
  refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
  cases st.principals.find? (fun p => p.1 == k.val) with
  | none => exact S2Total.pure _
  | some kPair =>
      dsimp only
      cases st.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
      | none => exact S2Total.pure _
      | some bPair =>
          dsimp only
          cases st.opkEntries.find? (fun p => p.1 == (k.val, j.val, o.val)) with
          | none => exact S2Total.pure _
          | some oPair =>
              dsimp only
              refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
              cases SignalPqxdh.Model.acceptKeys P _ with
              | none => exact S2Total.pure _
              | some _ =>
                  dsimp only
                  cases P.kemDecaps bPair.2.pqspkSk hdr.kemCt with
                  | none => exact S2Total.pure _
                  | some _ =>
                      dsimp only
                      refine S2Total.bind (S2Total.lift_prob _) fun dkro => ?_
                      rcases dkro with ⟨drKey, roCache'⟩
                      dsimp only
                      refine S2Total.bind (S2Total.lift_set _) fun _ => ?_
                      refine S2Total.bind (S2Total.lift_liftStateT _) fun _ => ?_
                      split <;> exact S2Total.pure _

private theorem s2Total_cliDrvKeygenAcceptNoOpkM {run₀ : CliRun} {S : SignalPqxdh.Setup} {ℓ : Nat}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk)
    (hdr : SignalPqxdh.HandshakeHdr) :
    S2Total run₀ (TotalInv S ℓ)
      (cliDrvKeygenAcceptNoOpkM (M := WriterT (List Inputs) ProbComp) S P k j rIdx hdr) := by
  unfold cliDrvKeygenAcceptNoOpkM
  refine S2Total.bind S2Total.lift_get fun st => ?_
  refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
  refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
  refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
  cases st.principals.find? (fun p => p.1 == k.val) with
  | none => exact S2Total.pure _
  | some kPair =>
      dsimp only
      cases st.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
      | none => exact S2Total.pure _
      | some bPair =>
          dsimp only
          cases SignalPqxdh.Model.acceptKeys P _ with
          | none => exact S2Total.pure _
          | some _ =>
              dsimp only
              cases P.kemDecaps bPair.2.pqspkSk hdr.kemCt with
              | none => exact S2Total.pure _
              | some _ =>
                  dsimp only
                  refine S2Total.bind (S2Total.lift_prob _) fun dkro => ?_
                  rcases dkro with ⟨drKey, roCache'⟩
                  dsimp only
                  refine S2Total.bind (S2Total.lift_set _) fun _ => ?_
                  refine S2Total.bind (S2Total.lift_liftStateT _) fun _ => ?_
                  split <;> exact S2Total.pure _

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (realXeddsaPrims.scalarAdd a b).length = 32 := realScalarAdd_len
  unfold realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (realXeddsaSignVec sk m r) = realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

private theorem modelPrims_realPEParamsWithKeygen_eq :
    modelPrims (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams =
      modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams := rfl

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

private theorem s2Total_cliDrvImplKeygenM {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {S : SignalPqxdh.Setup} {ℓ qep : Nat} {Pt : Type}
    (hSetup : CryptoVerification.E2E.SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (P : SignalPqxdh.Primitives) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S) (q : (cliGameSpec S ℓ (BitVec 512)).Domain) :
    S2Total run₀ (TotalInv S ℓ)
      (cliDrvImplKeygenM (M := WriterT (List Inputs) ProbComp) S ℓ P (cliKeygenRunLogged run₀)
        qep decT encT
        (liftQueryImplStateT2 (m := ProbComp) (n := WriterT (List Inputs) ProbComp) bhNoExtWithSpqr)
        mode q) := by
  have hNopk : S.N_opk ≤ 100 := hSetup.2.2
  rcases q with ((qu | qki) | qctl) | ⟨i, sq⟩
  · -- unifSpec
    unfold cliDrvImplKeygenM
    simp only [QueryImpl.add_apply, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
    exact S2Total.lift_prob _
  · -- KeyInd
    unfold cliDrvImplKeygenM
    simp only [QueryImpl.add_apply, cliDrvKeygenKiM]
    cases qki with
    | initPrin u =>
        refine S2Total.bind S2Total.lift_get fun st => ?_
        refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
        refine S2Total.bind (S2Total.lift_prob _) fun tape => ?_
        have hkg := hKg .B S.N_opk hNopk tape
        have hsil : CliRunCallSilentAndTotal run₀ (cliKeygenInputs (keygenPartyAddress .B) S.N_opk tape) := by
          change CliRunCallSilentAndTotal run₀ (pqKeygenInputs .B S.N_opk tape)
          unfold CliRunCallSilentAndTotal
          rw [hkg]
          simp [pqKeygenExpectedOutcome]
        refine S2Total.bind_lift2
          (LogTotal.cliKeygenRunLogged (P := fun out => out = some _) hsil hkg) fun out hout => ?_
        rw [hout]
        dsimp only [pqKeygenExpectedOutcome]
        have hkg_body : ∀ dir_u : List (String × List (BitVec 8)),
            dir_u = cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
              (filesOf (encodeKeygenOut realPEParams
                (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tape).1
                (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tape).2 tape.toList)) →
            S2Total run₀ (TotalInv S ℓ) ((do
              let some ikPk := CryptoVerification.E2E.keygenPubIdentityKey? dir_u
                | pure SignalPqxdh.KeyIndResponse.noneResp
              let some regId := CryptoVerification.E2E.keygenPubRegId? dir_u
                | pure SignalPqxdh.KeyIndResponse.noneResp
              let some ikSk := CryptoVerification.E2E.keygenPrivIdentitySk? dir_u
                | pure SignalPqxdh.KeyIndResponse.noneResp
              let entry : SignalPqxdh.PrincipalEntry :=
                { secIKA0 := ikSk, ikAPk := ikPk, secIKAsign := ikSk, ikSignPk := ikPk, corrupted := false }
              StateT.lift (MonadStateOf.set { st with principals := (u.val, entry) :: st.principals })
              modify fun ds =>
                { CryptoVerification.E2E.keygenDrvMirror ds (.initPrin u) (.initPrinResp ikPk ikPk) with
                  prinDirs := (u, dir_u) :: ds.prinDirs
                  prinRegIds := (u, regId) :: ds.prinRegIds }
              pure (.initPrinResp ikPk ikPk)) :
                CryptoVerification.E2E.KeygenCliDrvMT S ℓ (WriterT (List Inputs) ProbComp)
                  SignalPqxdh.KeyIndResponse) := by
          intro dir_u hdir_eq
          cases CryptoVerification.E2E.keygenPubIdentityKey? dir_u with
          | none => exact S2Total.pure _
          | some ikPk =>
              dsimp only
              cases CryptoVerification.E2E.keygenPubRegId? dir_u with
              | none => exact S2Total.pure _
              | some regId =>
                  dsimp only
                  cases CryptoVerification.E2E.keygenPrivIdentitySk? dir_u with
                  | none => exact S2Total.pure _
                  | some ikSk =>
                      dsimp only
                      refine S2Total.bind (S2Total.lift_set _) fun _ => ?_
                      refine S2Total.bind (S2Total.modify _ fun ds hInv => ?_) fun _ => S2Total.pure _
                      refine ⟨fun u' dir' hm => ?_, hInv.2⟩
                      rcases List.mem_cons.mp hm with h1 | h2
                      · rcases Prod.mk.inj h1 with ⟨_, hdir'⟩; subst hdir'; exact ⟨tape, hdir_eq⟩
                      · exact hInv.1 u' dir' h2
        exact hkg_body _ rfl
    | testSession _ | revealDhSecrets =>
        exact S2Total.pure _
    | genSPK u j =>
        refine S2Total.bind S2Total.lift_get fun st => ?_
        refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
        cases st.principals.find? (fun p => p.1 == u.val) with
        | none => exact S2Total.pure _
        | some uPair =>
            dsimp only
            refine S2Total.bind S2Total.get fun ds => ?_
            cases ds.prinDirs.find? (fun p => p.1 == u) with
            | none => exact S2Total.pure _
            | some dPair =>
                dsimp only
                cases CryptoVerification.E2E.keygenPubSignedPreKey? dPair.2 with
                | none => exact S2Total.pure _
                | some _ =>
                    dsimp only
                    cases CryptoVerification.E2E.keygenPubLastResortKyber? dPair.2 with
                    | none => exact S2Total.pure _
                    | some _ =>
                        dsimp only
                        cases CryptoVerification.E2E.keygenPrivSignedPreKeySk? dPair.2 with
                        | none => exact S2Total.pure _
                        | some _ =>
                            dsimp only
                            cases CryptoVerification.E2E.keygenPrivLastResortKyberSk? dPair.2 with
                            | none => exact S2Total.pure _
                            | some _ =>
                                dsimp only
                                refine S2Total.bind (S2Total.lift_set _) fun _ => ?_
                                refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => S2Total.pure _
    | genOPK u j o =>
        refine S2Total.bind S2Total.lift_get fun st => ?_
        refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
        refine S2Total.bind S2Total.get fun ds => ?_
        cases ds.prinDirs.find? (fun p => p.1 == u) with
        | none => exact S2Total.pure _
        | some dPair =>
            dsimp only
            cases CryptoVerification.E2E.keygenPubOneTimePreKey? dPair.2 (o.val + 1) with
            | none => exact S2Total.pure _
            | some _ =>
                dsimp only
                cases CryptoVerification.E2E.keygenPrivOneTimePreKeySk? dPair.2 (o.val + 1) with
                | none => exact S2Total.pure _
                | some _ =>
                    dsimp only
                    refine S2Total.bind (S2Total.lift_set _) fun _ => ?_
                    refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => S2Total.pure _
    | initiateOPK u idx bnd =>
        refine S2Total.bind S2Total.get fun ds => ?_
        refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
        refine S2Total.bind (s2Total_cliDrvKeygenInitiateM P (.sendOPK u idx) u bnd) fun r => ?_
        refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => S2Total.pure _
    | initiateNoOPK u idx bnd =>
        refine S2Total.bind S2Total.get fun ds => ?_
        refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
        refine S2Total.bind (s2Total_cliDrvKeygenInitiateM P (.sendNoOPK u idx) u bnd) fun r => ?_
        refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => S2Total.pure _
    | acceptOPK k j o hdr =>
        refine S2Total.bind S2Total.get fun ds => ?_
        refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
        refine S2Total.bind (s2Total_cliDrvKeygenAcceptOpkM P k j o hdr) fun r => ?_
        refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => S2Total.pure _
    | acceptNoOPK k j rIdx hdr =>
        refine S2Total.bind S2Total.get fun ds => ?_
        refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
        refine S2Total.bind (s2Total_cliDrvKeygenAcceptNoOpkM P k j rIdx hdr) fun r => ?_
        refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => S2Total.pure _
    | roQuery secrets =>
        refine S2Total.bind S2Total.lift_get fun st => ?_
        refine S2Total.bind (S2Total.lift_prob _) fun _ => ?_
        refine S2Total.bind (S2Total.lift_set _) fun _ => S2Total.pure _
    | corruptIK u =>
        refine S2Total.bind S2Total.get fun ds => ?_
        refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
        refine S2Total.bind (S2Total.lift_liftStateT _) fun r => ?_
        refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => S2Total.pure _
    | registerKey _ | revealSpkSk _ _ | revealSessionKey _ =>
        refine S2Total.bind (S2Total.lift_liftStateT _) fun r => ?_
        refine S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => S2Total.pure _
  · -- startDR
    cases qctl with
    | startDR sid => exact s2Total_cliDrvKeygenStartM hNopk hSpec hDir P mode sid
  · -- SM
    unfold cliDrvImplKeygenM
    simp only [QueryImpl.add_apply, cliDrvSMKeygenM]
    refine S2Total.get_bind fun ds hInv => ?_
    refine S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => ?_)
    cases hi : ds.insts[i]? with
    | none => exact S2Total.pure _
    | some bi =>
        cases hm : ds.instMeta[i]? with
        | none => exact S2Total.pure _
        | some im =>
            dsimp only
            refine S2Total.ite _
              (fun _ => S2Total.bind (S2Total.set ⟨hInv.1, hInv.2⟩) fun _ => S2Total.pure _)
              (fun _ => ?_)
            cases hgs : bi.gs with
            | none =>
                have hExt : S2Total (τ := SignalPqxdh.KeyIndState S) run₀ (TotalInv S ℓ)
                    (liftQueryImplStateT2 (σ₁ := KeygenCliDriverState S ℓ) (σ₂ := SignalPqxdh.KeyIndState S)
                      (m := ProbComp) (n := WriterT (List Inputs) ProbComp) bhNoExtWithSpqr sq) := by
                  intro ds' st' hInv'
                  change LogTotal run₀ (fun r => TotalInv S ℓ r.1.2)
                    (MonadLift.monadLift (Pure.pure ((CryptoVerification.E2E.bhSmDefaultWithSpqr sq, ds'), st') : ProbComp _) :
                      WriterT (List Inputs) ProbComp _)
                  refine LogTotal.liftM fun r hr => ?_
                  rw [support_pure, Set.mem_singleton_iff] at hr
                  subst hr
                  exact hInv'
                refine S2Total.bind hExt fun r => ?_
                refine S2Total.bind (S2Total.set ⟨hInv.1, hInv.2⟩) fun _ => S2Total.pure _
            | some gs =>
                obtain ⟨hA, hB⟩ := hInv.2 bi (List.mem_of_getElem? hi) gs hgs
                have hRunStd : ∀ sq',
                    S2Total run₀ (TotalInv S ℓ)
                      (CryptoVerification.E2E.cliRunStdSMKeygenM S ℓ (cliKeygenRunLogged run₀) qep
                          decT encT ds i bi im gs sq') := by
                  intro sq'
                  unfold CryptoVerification.E2E.cliRunStdSMKeygenM
                  set gsIn := match sq' with
                    | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
                    | _ => gs
                  have hgsIn_st : gsIn.st = gs.st := by
                    dsimp only [gsIn]
                    split <;> try rfl
                    unfold bhAlignTransForBob
                    split_ifs
                    · rfl
                    · cases CryptoVerification.E2E.bhPartneredInnerBytes true bi.regIdA bi.hdr _ <;> rfl
                  have hA' : PartyTotInv .A S.N_opk bi.hdr.ekAPk (gsIn.st .A) := hgsIn_st ▸ hA
                  have hB' : PartyTotInv .B S.N_opk bi.hdr.ekAPk (gsIn.st .B) := hgsIn_st ▸ hB
                  have hsch_eq :
                      cliKeygenSchemeM (cliKeygenRunLogged run₀) ℓ bi.regIdA bi.hdr (gs.st .A) (gs.st .B) =
                      cliKeygenSchemeM (cliKeygenRunLogged run₀) ℓ bi.regIdA bi.hdr (gsIn.st .A) (gsIn.st .B) := by
                    rw [hgsIn_st]
                  have hOr : LogTotal run₀
                      (fun r => PartyTotInv .A S.N_opk bi.hdr.ekAPk (r.2.st .A) ∧
                        PartyTotInv .B S.N_opk bi.hdr.ekAPk (r.2.st .B))
                      ((cliOracleImplRM KeygenCliPartyState.bin
                          (cliKeygenSchemeM (cliKeygenRunLogged run₀) ℓ bi.regIdA bi.hdr (gs.st .A) (gs.st .B))
                          (2 + 1) qep (cliKeygenConfigSpkS decT encT) sq').run gsIn) := by
                    rw [hsch_eq]
                    exact logTotal_cliOracleImplRM hNopk hℓ hSpec hDir decT encT bi.regIdA bi.hdr gsIn hA' hB' sq'
                  refine S2Total.bind_lift2 hOr fun ⟨rOut, gsOut⟩ ⟨hA_out, hB_out⟩ => ?_
                  refine S2Total.bind (S2Total.set ?_) fun _ => S2Total.pure _
                  refine ⟨hInv.1, fun bi' hbi' gs' hgs' => ?_⟩
                  have hmem_set : ∀ {α : Type} {l : List α} {idx : Nat} {a x : α}, x ∈ l.set idx a → x ∈ l ∨ x = a := by
                    intro α l idx a x hx
                    induction l generalizing idx with
                    | nil => cases hx
                    | cons hd tl ih =>
                        cases idx with
                        | zero =>
                            rcases List.mem_cons.mp hx with rfl | h
                            · exact Or.inr rfl
                            · exact Or.inl (List.mem_cons_of_mem _ h)
                        | succ idx' =>
                            rcases List.mem_cons.mp hx with rfl | h
                            · exact Or.inl (List.mem_cons_self ..)
                            · exact (ih h).elim (fun h' => Or.inl (List.mem_cons_of_mem _ h')) Or.inr
                  rcases hmem_set hbi' with hbi_old | rfl
                  · exact hInv.2 bi' hbi_old gs' hgs'
                  · simp only [Option.some.injEq] at hgs'; subst hgs'
                    dsimp only
                    split
                    · split <;> exact ⟨hA_out, hB_out⟩
                    · exact ⟨hA_out, hB_out⟩
                    · exact ⟨hA_out, hB_out⟩
                unfold CryptoVerification.E2E.cliStepLocalSMKeygenM
                cases sq with
                | inl q1 =>
                    cases q1 with
                    | inl q2 =>
                        cases q2 with
                        | inl q3 => exact hRunStd (.inl (.inl (.inl q3)))
                        | inr p =>
                            rcases p with ⟨P', c⟩
                            cases P' with
                            | A => exact S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => hRunStd _)
                            | B => exact S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => hRunStd _)
                    | inr p =>
                        rcases p with ⟨P', c⟩
                        cases P' with
                        | A => exact S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => hRunStd _)
                        | B =>
                            exact S2Total.ite _
                              (fun _ => S2Total.bind (hRunStd _) fun _ => S2Total.pure _)
                              (fun _ => S2Total.ite _ (fun _ => S2Total.pure _)
                                (fun _ => S2Total.ite _ (fun _ => S2Total.pure _) (fun _ => hRunStd _)))
                | inr P' => exact hRunStd (.inr P')

private theorem gameTraceSilentAndTotal_of_elfCorrect {elf : ElfImage}
    (hCorr : CliPqxdhElfCorrect elf) :
    ∀ (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (A : CliGameAdversary S ℓ (BitVec 512)),
      CryptoVerification.E2E.SetupMatchesKeygen S →
      ℓ < 10 ^ 6 →
      ∀ z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
          realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A),
        (∃ i ∈ z.2, CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i) ∨
          ∀ i ∈ z.2, CliRunCallSilentAndTotal (cliRun elf) i := by
  intro S ℓ qep A hSetup hℓ z hz
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let exc := CliReachesSampleNttStuckKeygen elf
  let bad := CliKeygenExcusedAbort exc (cliRun elf)
  let run₀ := patchRunWithKeygen exc (cliRun elf) X realPEParams
  have hSpec : CliSpecPqxdh run₀ X realPEParams :=
    cliSpecPq_patchRunWithKeygen (fun _ h => cliReachesSampleNttStuck_imp_keygen h) (hCorr X).1
  have hKg : CliSpecPqxdhKeygen run₀ realPEParams :=
    cliSpecPqxdhKeygen_patchRunWithKeygen (hCorr X).2.2.1
  have hDir : CliSpecDirReadEquivTotal run₀ realPEParams :=
    cliSpecDirReadEquiv_patchRunWithKeygen (fun _ h => cliReachesSampleNttStuck_imp_keygen h)
      (hCorr X).1 (hCorr X).2.2.2
  have hSuppTot : ∀ z₀ ∈ support (cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A),
      ∀ i ∈ z₀.2, CliRunCallSilentAndTotal run₀ i := by
    have hlog : LogTotal run₀ (fun _ => True) (do
        let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
        let b ← liftM ($ᵗ Bool : ProbComp Bool)
        let ((b', ds), st) ←
          (runCliKeygenDriverLogged S ℓ P run₀ qep x25519DecT x25519EncT bhNoExtWithSpqr
            (fun _ _ _ _ _ => some b) A).run (SignalPqxdh.KeyIndState.empty S true)
        if !CryptoVerification.E2E.allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (b' == b || CryptoVerification.E2E.keygenDriverSomeInstanceWon ds b)) := by
      refine LogTotal.bind (LogTotal.liftM (P := fun _ => True) (fun _ _ => trivial)) fun b _ => ?_
      have hdrv := S2Total.simulateQ
        (cliDrvImplKeygenM S ℓ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)
          (cliKeygenRunLogged run₀) qep x25519DecT x25519EncT
          (liftQueryImplStateT2 (n := WriterT (List Inputs) ProbComp) bhNoExtWithSpqr)
          (fun _ _ _ _ _ => some b))
        (s2Total_cliDrvImplKeygenM hSetup hℓ hSpec hKg hDir _ x25519DecT x25519EncT _)
        A.run {} (SignalPqxdh.KeyIndState.empty S true) ⟨by simp, by simp⟩
      refine LogTotal.bind hdrv fun ⟨⟨b', ds⟩, st⟩ _ => ?_
      dsimp only
      split_ifs
      · exact LogTotal.liftM (fun _ _ => trivial)
      · exact LogTotal.pure trivial
    intro z₀ hz₀
    exact (hlog z₀ hz₀).2
  by_cases hbad : ∃ i ∈ z.2, bad i
  · exact Or.inl hbad
  · right
    have hpos : Pr{let z' ← (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
        realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A)}[z' = z ∧ ¬ (∃ i ∈ z'.2, bad i)] ≠ 0 := by
      have heq : Pr{let z' ← (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
          realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A)}[z' = z ∧ ¬ (∃ i ∈ z'.2, bad i)] =
          Pr{let z' ← (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
          realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A)}[z' = z] :=
        prEvent_congr _ _ _ fun z' => ⟨And.left, fun h => ⟨h, h ▸ hbad⟩⟩
      rw [heq]
      exact prEvent_ne_zero_of_mem_support hz
    rw [cliPqxdhExpFlaggedWithKeygen_agree S realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A (fun i hi => (patchRunWithKeygen_eq_of_not hi).symm)
          (fun z' => z' = z)] at hpos
    have hpos0 : 0 < Pr{let z' ← (cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles
        realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A)}[z' = z ∧ ¬ (∃ i ∈ z'.2, bad i)] :=
      pos_iff_ne_zero.mpr hpos
    obtain ⟨z', hz', rfl, _⟩ := (prEvent_pos_iff _ _).mp hpos0
    intro i hi
    have hnb : ¬ bad i := fun hb => hbad ⟨i, hi, hb⟩
    have htot := hSuppTot z' hz' i hi
    unfold CliRunCallSilentAndTotal at htot ⊢
    rwa [← patchRunWithKeygen_eq_of_not hnb]

/-! ## 4. Clause 3: `honestRoundtrip` -/

private theorem realCrypto_x25519_comm (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) =
      realPEParams.C.X (clampScalar b) (realPEParams.C.pubKey (clampScalar a)) :=
  x25519Ref_comm (clampScalar a) (clampScalar b)

private theorem keyToBytes32_bytesToKey32_local (bs : List (BitVec 8)) (h : bs.length = 32) :
    keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs := by
  have hex : ∀ (l : List (BitVec 8)) (hl : l.length ≤ 32) (j : Nat) (hj : j < l.length),
      (l.foldr (fun (b : BitVec 8) (acc : BitVec 256) => (acc <<< 8) ||| b.zeroExtend 256) (0#256)).extractLsb' (8 * j) 8 = l[j]'hj := by
    intro l
    induction l with
    | nil => intro _ j hj; cases hj
    | cons b tl ih =>
        intro hl j hj
        cases j with
        | zero =>
            apply BitVec.eq_of_getLsbD_eq
            intro k hk
            simp only [List.foldr_cons, List.getElem_cons_zero, BitVec.getLsbD_extractLsb',
              BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
              BitVec.getLsbD_setWidth, hk, Nat.mul_zero, Nat.zero_add, decide_true, Bool.true_and]
            have hlt256 : k < 256 := by omega
            simp [hlt256]
        | succ j' =>
            have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
            have h1 := ih (by simp at hl; omega) j' hj'
            simp only [List.getElem_cons_succ]
            rw [← h1]
            apply BitVec.eq_of_getLsbD_eq
            intro k hk
            simp only [List.foldr_cons, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
              BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk,
              decide_true, Bool.true_and]
            have hge : 8 ≤ 8 * (j' + 1) + k := by omega
            have hlt8 : ¬ (8 * (j' + 1) + k < 8) := by omega
            have hlt256 : 8 * (j' + 1) + k < 256 := by simp at hl; omega
            have hsub : 8 * (j' + 1) + k - 8 = 8 * j' + k := by omega
            simp [hge, hlt8, hlt256, hsub]
  apply List.ext_getElem
  · simp [keyToBytes32, h]
  · intro j _ h2
    simp only [keyToBytes32, List.getElem_ofFn]
    exact hex bs (by omega) j h2

private theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := CryptoGames.HKDF.bytesToKey32 (clampScalar a).toList
  let kB := CryptoGames.HKDF.bytesToKey32 b.toList
  have hkv : ∀ v : List.Vector (BitVec 8) 32,
      CryptoGames.Ratchet.keyToBytesVec32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v := by
    intro v; apply List.Vector.eq
    change keyToBytes32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v.toList
    exact keyToBytes32_bytesToKey32_local v.toList v.2
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ : PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a) (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 : ∀ v : List.Vector (BitVec 8) 32,
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      intro v; apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2
        simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      rw [keyToBytes32_bytesToKey32_local (clampScalar a).toList (clampScalar a).2]
      exact hvec32 (clampScalar a)
    have hkb_enc : x25519EncPt (x25519Dh.dh kB x25519Dh.base) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes.toList := rfl
    have hkab_enc : x25519EncPt (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes.toList := rfl
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32 (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
      rw [hkb_enc]; exact hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2, hkab_enc]
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 := by
    apply congrArg PublicKey.mk; exact heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  have hB0 := x25519Dh_inj kA h0
  exact dh_base_ne_zero hX kB hB0

private theorem stride4Bytes64_eq_keygenLastResortSeed
    (tB : List.Vector (BitVec 8) (cliKeygenTapeLen 0)) :
    stride4Bytes64 tB.toList 132 = keygenLastResortSeed tB := by
  apply List.Vector.eq
  unfold stride4Bytes64 keygenLastResortSeed
  simp only [List.Vector.toList_ofFn]
  congr 1; funext j
  have hlt : 132 + 4 * j.val < tB.toList.length := by rw [tB.toList_length]; unfold cliKeygenTapeLen; omega
  simp only [List.getD, List.Vector.get]
  rw [List.getElem?_eq_getElem hlt]; rfl

private theorem pqKeygenModel_signed_and_klr (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let idPriv := clampScalar (toByteVec 32 (t.toList.take 32))
    let spkPriv := clampScalar (toByteVec 32 ((t.toList.drop 36).take 32))
    let spkSig := xeddsaSign idPriv (djbKey (keyPairOf W.C spkPriv).publicKey.bytes)
      (toByteVec 64 ((t.toList.drop 68).take 64))
    let klrPair := kyber1024KeyPair (stride4Bytes64 t.toList 132).toList
    let klrPub := toByteVec 1568 klrPair.1
    let klrSec := toByteVec 3168 klrPair.2
    let klrSig := xeddsaSign idPriv (kyberKey klrPub)
      (toByteVec 64 ((t.toList.drop 388).take 64))
    r.1.party = P ∧
    r.1.me.idPriv = idPriv ∧
    r.1.signed = [(1#32, ⟨spkPriv, spkSig, 0#64⟩)] ∧
    r.1.kyberLastResort = [(1#32, ⟨klrPub, klrSec, klrSig, 0#64⟩, [])] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem kemHonestExchangeFails_eq_false_imp {P : SignalPqxdh.Primitives}
    {kgSeed encCoins pk sk ss ct : SignalPqxdh.Bytes}
    (hkg : P.kemKeyGen kgSeed = (pk, sk))
    (henc : P.kemEncaps pk encCoins = some (ss, ct))
    (hf : SignalPqxdh.kemHonestExchangeFails P kgSeed encCoins = false) :
    P.kemDecaps sk ct = some ss := by
  unfold SignalPqxdh.kemHonestExchangeFails at hf
  rw [hkg] at hf
  dsimp only at hf
  rw [henc] at hf
  simpa using hf

private theorem kyber_decaps_of_not_fails
    (tB : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (hok : SignalPqxdh.kemHonestExchangeFails keygenPrimitives
        (vecU8 (keygenLastResortSeed tB)) (vecU8 (initiateKemCoins tInit)) = false) :
    let (klrPkRaw, klrSkRaw) := kyber1024KeyPair (stride4Bytes64 tB.toList 132).toList
    let klrPub := toByteVec 1568 klrPkRaw
    let klrSec := toByteVec 3168 klrSkRaw
    realPEParams.Q.decaps klrSec (realPEParams.Q.encaps klrPub (initiateKemCoins tInit)).1 =
      (realPEParams.Q.encaps klrPub (initiateKemCoins tInit)).2 := by
  dsimp only
  have hseed : stride4Bytes64 tB.toList 132 = keygenLastResortSeed tB :=
    stride4Bytes64_eq_keygenLastResortSeed tB
  rw [hseed]
  set klrPair := kyber1024KeyPair (keygenLastResortSeed tB).toList
  have hkg_len : klrPair.1.length = 1568 ∧ klrPair.2.length = 3168 := by
    dsimp only [klrPair]; unfold kyber1024KeyPair; simp
  have htv : ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = n → (toByteVec n bs).toList = bs := by
    intro n bs h
    apply List.ext_getElem
    · unfold toByteVec; simp [h]
    · intro i hi1 hi2
      unfold toByteVec; simp [hi2]
  let klrPub := toByteVec 1568 klrPair.1
  let klrSec := toByteVec 3168 klrPair.2
  let encRes := realPEParams.Q.encaps klrPub (initiateKemCoins tInit)
  have hkg_eq : keygenPrimitives.kemKeyGen (vecU8 (keygenLastResortSeed tB)) =
      (vecU8 klrPub, vecU8 klrSec) := by
    dsimp only [keygenPrimitives, modelPrimsWithKeygen, modelPrims,
      CryptoVerification.E2E.blockLevelPrims,
      CryptoVerification.E2E.PEParamsWithKeygen.toUnreachedPrims, realPEParamsWithKeygen]
    unfold kyber1024KemKeyGen
    have hmap_s : (vecU8 (keygenLastResortSeed tB)).map UInt8.toBitVec = (keygenLastResortSeed tB).toList := by
      unfold vecU8 toU8; rw [List.map_map]
      have hid : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := funext UInt8.toBitVec_ofBitVec
      rw [hid, List.map_id]
    rw [hmap_s]
    change (toU8 klrPair.1, toU8 klrPair.2) = _
    unfold vecU8
    rw [htv 1568 _ hkg_len.1, htv 3168 _ hkg_len.2]
  have henc : keygenPrimitives.kemEncaps (vecU8 klrPub) (vecU8 (initiateKemCoins tInit)) =
      some (vecU8 encRes.2, vecU8 encRes.1) := by
    dsimp only [keygenPrimitives, modelPrimsWithKeygen, modelPrims,
      CryptoVerification.E2E.blockLevelPrims, realPEParamsWithKeygen, SignalPqxdh.kyberPkLen]
    rw [vecU8_length, u8Vec_vecU8, u8Vec_vecU8]; rfl
  have hdec : keygenPrimitives.kemDecaps (vecU8 klrSec) (vecU8 encRes.1) =
      some (vecU8 (realPEParams.Q.decaps klrSec encRes.1)) := by
    dsimp only [keygenPrimitives, modelPrimsWithKeygen, modelPrims,
      CryptoVerification.E2E.blockLevelPrims, realPEParamsWithKeygen, SignalPqxdh.kyberCtLen]
    rw [vecU8_length, u8Vec_vecU8, u8Vec_vecU8]; rfl
  have hres := kemHonestExchangeFails_eq_false_imp hkg_eq henc hok
  rw [hdec] at hres
  have := congrArg (u8Vec 32) (Option.some.inj hres)
  rwa [u8Vec_vecU8, u8Vec_vecU8] at this

private theorem cliKeygenReadBack_partyPaths_keygen_eq_allPaths (W : PEParams) (P : Party)
    (t : List.Vector (BitVec 8) (keygenTapeLen 0)) :
    let r := pqKeygenModel W realXeddsaSignVec P 0 t
    let fs := filesOf (encodeKeygenOut W r.1 r.2 t.toList)
    cliKeygenReadBack (cliKeygenPartyPaths P 0) fs =
      cliKeygenReadBack (cliKeygenAllPaths 0) fs := by
  dsimp only
  set r := pqKeygenModel W realXeddsaSignVec P 0 t
  set encOut := encodeKeygenOut W r.1 r.2 t.toList
  have hkeys := isKeygenFsKey_encodeKeygenOut W r.1 r.2 t.toList
  have hmiss : ∀ p, IsKeygenFsKey (Arm64.normalizePath p) →
      (∀ q ∈ [coinsFile, addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32,
              lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
              publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32],
        Arm64.normalizePath p ≠ Arm64.normalizePath q) →
      filesOf encOut p = none := by
    intro p hpk hne
    refine filesOf_miss_kg encOut p hpk hkeys ?_
    intro f hf
    have hf1 : f.1 ∈ encOut.map Prod.fst := List.mem_map_of_mem hf
    rw [show encOut.map Prod.fst = _ from encodeKeygenOut_paths_eq W realXeddsaSignVec P 0 t] at hf1
    simp only [List.range_zero, List.map_nil, List.append_nil] at hf1
    exact hne f.1 hf1
  have hfs_id : filesOf encOut (identityFile (partyAddressName P.other)) = none := by
    refine hmiss _ (Or.inr (Or.inl ⟨"identities", partyAddressName P.other, norm_identityFile_party P.other, by decide⟩)) ?_
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [norm_identityFile_party, norm_coinsFile, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_publicIdentityKeyFile, norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
        norm_publicLastResortKyberPreKeyFile]
  have hfs_sess : filesOf encOut (sessionFile (keygenPartyAddress P.other)) = none := by
    change filesOf encOut (sessionFile (partyAddress P.other)) = none
    refine hmiss _ (Or.inr (Or.inl ⟨"sessions", (partyAddress P.other).text, norm_sessionFile_party P.other, by decide⟩)) ?_
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [norm_sessionFile_party, norm_coinsFile, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_publicIdentityKeyFile, norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
        norm_publicLastResortKyberPreKeyFile]
  unfold cliKeygenPartyPaths cliKeygenReadBack
  simp [hfs_id, hfs_sess]

private theorem firstMessage_encrypt_ok (C : Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr Bytes Bytes)
    (idA_key idB_key : IdentityKey) (spkPub : PublicKey)
    (ck0 : CryptoGames.Ratchet.ChainKey)
    (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
    (ephA : KeyPair) (stA_pq0 stA_pq1 : Bytes) (salt1 : CryptoGames.HKDF.Salt)
    (pqMsg1 m rSend : Bytes) (addrs : Option Bytes)
    (hSpqrSend : spqr.send stA_pq0 rSend = some (stA_pq1, salt1, pqMsg1))
    (hSpqrSendPan : spqr.sendPanics stA_pq0 rSend = false) :
    let sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ⟨ck0, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
    let mk := ((⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).messageKeys
      C.F).generateKeys C.F salt1
    let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt C.E mk.cipherKey mk.iv m
    let msg := SignalMessage.new C.F codec currentVersion mk.macKey addrs
      ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
    let sA1 := { (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ⟨ck0, 0#32⟩).setSenderChain
      ephA ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac C.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := stA_pq1 }
    SessionState.messageEncrypt C codec spqr addrs m rSend sA0 = (.ok msg, sA1) := by
  intro sA0 mk ctext msg sA1
  have hFrom : CryptoGames.LibsignalSession.Mut.exec OutgoingTripleRatchet.fromSessionState sA0 =
      (.ok ⟨ephA, ⟨pA.2, 0#32⟩, 0, stA_pq0, currentVersion, idA_key, idB_key⟩,
       { sA0 with pqRatchetState := [] }) := rfl
  unfold SessionState.messageEncrypt; rw [hFrom]
  dsimp only [OutgoingTripleRatchet.encrypt, CryptoGames.LibsignalSession.Mut.exec,
    ExceptT.run, StateT.run, Id.run, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, liftM, ExceptT.lift, Functor.map, StateT.map,
    bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, Pure.pure, ExceptT.pure, StateT.bind, StateT.pure,
    get, getThe, MonadStateOf.get, StateT.get]
  simp only [hSpqrSendPan, Bool.false_eq_true, ↓reduceIte]
  rw [hSpqrSend]; rfl

private theorem firstMessage_decrypt_ok (C : Crypto)
    (spqr : CryptoGames.LibsignalSession.Spqr Bytes Bytes)
    (idA_key idB_key : IdentityKey) (spkPair : KeyPair)
    (rk0 : CryptoGames.Ratchet.RootKey) (ck0 : CryptoGames.Ratchet.ChainKey)
    (pqr0 : CryptoGames.Ratchet.RootKey)
    (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
    (ephA_pk : PublicKey) (rc : BitVec 256)
    (stB_pq0 stB_pq1 : Bytes) (salt1 : CryptoGames.HKDF.Salt)
    (pqMsg1 m : Bytes) (expected : Option Bytes) (msg : SignalMessage)
    (hstB_pq0 : spqr.init .b2a pqr0 = stB_pq0)
    (hSpqrRecv : spqr.recv stB_pq0 pqMsg1 = .ok (stB_pq1, salt1))
    (hSpqrRecvPan : spqr.recvPanics stB_pq0 pqMsg1 = false)
    (hmsg_ver : msg.messageVersion = currentVersion)
    (hmsg_rk : msg.senderRatchetKey = ephA_pk)
    (hmsg_cnt : msg.counter = 0#32)
    (hmsg_pq : msg.pqRatchet = pqMsg1)
    (hrc1 : rootCreateChain C rk0 ephA_pk spkPair.privateKey = .ok (pA.1, ⟨pA.2, 0#32⟩))
    (hrc2 : ∃ r2 c2, rootCreateChain C pA.1 ephA_pk (KeyPair.generate C rc).privateKey = .ok (r2, c2))
    (hmac : msg.verifyMacWithAddresses C.F expected idA_key idB_key
      (((⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).messageKeys C.F).generateKeys C.F salt1).macKey = true)
    (hcbc : CryptoGames.LibsignalSession.aesCbcDecrypt C.D
      (((⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).messageKeys C.F).generateKeys C.F salt1).cipherKey
      (((⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).messageKeys C.F).generateKeys C.F salt1).iv
      msg.ciphertext = some m) :
    let st0 : SessionState Bytes :=
      initializeRecipientSession spqr idB_key idA_key spkPair rk0 ck0 pqr0
    ∃ s', SessionState.tryDecryptFromRecord C spqr expected msg .preKey rc st0 = (.ok m, s') := by
  intro st0
  rcases hrc2 with ⟨r2, c2, hrc2⟩
  have hver : ¬ (st0.version.toNat ≠ msg.messageVersion.toNat) := by
    rw [hmsg_ver]; exact fun h => h rfl
  have hcnt : ¬ (msg.counter < (0#32 : BitVec 32)) := by rw [hmsg_cnt]; decide
  have hsub0 : (msg.counter - 0#32).toNat = 0 := by rw [hmsg_cnt]; decide
  have hdrop : (1 - 5 : Nat) = 0 := rfl
  have hnext : (⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).nextChainKey C.F =
      .ok ⟨CryptoGames.HKDF.bytesToKey32 (CryptoGames.Ratchet.chainHmac C.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := rfl
  unfold SessionState.tryDecryptFromRecord; simp only [hver, ↓reduceIte]
  dsimp only [st0, initializeRecipientSession]; rw [hstB_pq0]
  dsimp only [SessionState.tryDecryptWithState, TripleRatchet.fromSessionState,
    SessionState.takeRatchetState, SessionState.takePqRatchetState,
    TripleRatchet.decrypt, TripleRatchet.onRatchet, CryptoGames.LibsignalSession.zoom,
    CryptoGames.LibsignalSession.RatchetState.ensureReceiverChain,
    CryptoGames.LibsignalSession.RatchetState.findReceiverChainKey,
    CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex,
    List.findIdx?, List.findIdx?.go,
    CryptoGames.LibsignalSession.RatchetState.dhRatchetStep,
    CryptoGames.LibsignalSession.RatchetState.takeRootKey,
    CryptoGames.LibsignalSession.RatchetState.evictReceiverChains,
    CryptoGames.LibsignalSession.maxReceiverChains,
    CryptoGames.LibsignalSession.RatchetState.consumeMessageKey,
    CryptoGames.LibsignalSession.RatchetState.advanceChain,
    CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey,
    SessionState.new, SessionState.setSenderChain,
    CryptoGames.LibsignalSession.Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM,
    ExceptT.lift, Functor.map, StateT.map, bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, pure, ExceptT.pure, StateT.bind, StateT.pure, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, CryptoGames.LibsignalSession.liftE]
  rw [hmsg_rk, hrc1]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, StateT.map, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hrc2]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, StateT.map, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.nil_append, List.length_singleton]
  simp only [hdrop, List.drop_zero, hcnt, hsub0, CryptoGames.LibsignalSession.maxForwardJumps,
    Nat.not_lt_zero, CryptoGames.LibsignalSession.RatchetState.advanceChain, ↓reduceIte]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, StateT.map, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hnext]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, StateT.map, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.findIdx?.go]
  simp only [beq_self_eq_true, ↓reduceIte]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, StateT.map, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.getElem?_cons_zero, List.set]
  rw [hmsg_pq]
  simp only [hSpqrRecvPan, Bool.false_eq_true, ↓reduceIte]
  rw [hSpqrRecv]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, StateT.map, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set]
  rw [hmac, hcbc]; exact ⟨_, rfl⟩

private theorem prost_varint_len_le {n : ℕ} (h : n < 2 ^ 35) :
    (CryptoGames.LibsignalSessionApi.Prost.varint n).length ≤ 5 := by
  unfold CryptoGames.LibsignalSessionApi.Prost.varint; split_ifs; · simp
  unfold CryptoGames.LibsignalSessionApi.Prost.varint; split_ifs; · simp
  unfold CryptoGames.LibsignalSessionApi.Prost.varint; split_ifs; · simp
  unfold CryptoGames.LibsignalSessionApi.Prost.varint; split_ifs; · simp
  unfold CryptoGames.LibsignalSessionApi.Prost.varint; split_ifs; · simp
  omega

private theorem firstMessage_wire_length_le
    (macKey cipherKey : BitVec 256) (iv : BitVec 128) (ephPub : PublicKey)
    (idA idB : IdentityKey) (regId : BitVec 32) (kyberCt : List.Vector (BitVec 8) 1568)
    (baseKey idPub : List.Vector (BitVec 8) 32) (m pqMsg : List (BitVec 8))
    (hm : m.length < 10 ^ 6) (hpq : pqMsg.length ≤ 64) :
    let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt realPEParams.C.E cipherKey iv m
    let msg := SignalMessage.new realPEParams.C.F protoSignalCodec currentVersion macKey
      (CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
      ephPub 0#32 0#32 ctext idA idB pqMsg
    let preMsg : PreKeyMessageFields :=
      { regId := regId, opkId := none, spkId := 1#32, kpkId := 1#32,
        kyberCt := kyberCt, baseKey := baseKey, idPub := idPub, inner := msg.serialized }
    (wirePrekey :: preMsg.bytes).length ≤ stdinCapBytes := by
  dsimp only
  set ctext := CryptoGames.LibsignalSession.aesCbcEncrypt realPEParams.C.E cipherKey iv m
  set msg := SignalMessage.new realPEParams.C.F protoSignalCodec currentVersion macKey
    (CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
    ephPub 0#32 0#32 ctext idA idB pqMsg
  set preMsg : PreKeyMessageFields :=
    { regId := regId, opkId := none, spkId := 1#32, kpkId := 1#32,
      kyberCt := kyberCt, baseKey := baseKey, idPub := idPub, inner := msg.serialized }
  have hinner_le : msg.serialized.length ≤ m.length + 256 := by
    dsimp only [msg, SignalMessage.new]
    rw [List.length_append, CryptoGames.LibsignalSM.Proofs.Correctness.computeMac_length]
    dsimp only [CryptoGames.LibsignalSession.serializeContent, protoSignalCodec,
      CryptoVerification.LibsignalProtoCodec.encode]
    have hrk : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 1 (some ephPub.serialize)).length = 35 := by
      have hser : ephPub.serialize.length = 33 := by simp [PublicKey.serialize, List.Vector.toList_length]
      have hk : (CryptoVerification.LibsignalProtoCodec.encodeKey 1 .lengthDelimited).length = 1 := by decide
      have hv : (CryptoVerification.LibsignalProtoCodec.encodeVarint 33#64).length = 1 := by decide
      simp only [CryptoVerification.LibsignalProtoCodec.encodeBytesField, List.length_append, hk, hser]
      rw [show BitVec.ofNat 64 33 = 33#64 from rfl, hv]
    have h2 : (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 2 (some 0#32)).length = 2 := by decide
    have h3 : (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 3 (some 0#32)).length = 2 := by decide
    have h4 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 4 (some ctext)).length ≤ m.length + 27 := by
      have hk : (CryptoVerification.LibsignalProtoCodec.encodeKey 4 .lengthDelimited).length = 1 := by decide
      have hv := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 ctext.length)
      have hct : ctext.length ≤ m.length + 16 :=
        CryptoVerification.E2E.aesCbcEncrypt_length_le realPEParams.C.E cipherKey iv m
      simp only [CryptoVerification.LibsignalProtoCodec.encodeBytesField, List.length_append, hk]; omega
    have h5 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 5
        (if pqMsg.isEmpty then none else some pqMsg)).length ≤ 75 := by
      split
      · simp [CryptoVerification.LibsignalProtoCodec.encodeBytesField]
      · have hk : (CryptoVerification.LibsignalProtoCodec.encodeKey 5 .lengthDelimited).length = 1 := by decide
        have hv := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 pqMsg.length)
        simp only [CryptoVerification.LibsignalProtoCodec.encodeBytesField, List.length_append, hk]; omega
    have h6 := CryptoVerification.E2E.encodeBytesField_addrsE_length_le
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
    simp only [List.length_cons, List.length_append, hrk, h2, h3,
      CryptoGames.LibsignalSession.macLength]
    omega
  have hpre_le : preMsg.bytes.length ≤ msg.serialized.length + 2048 := by
    unfold PreKeyMessageFields.bytes CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
    simp only [preMsg, CryptoGames.LibsignalSessionApi.Prost.uint32Field,
      CryptoGames.LibsignalSessionApi.Prost.bytesField, List.length_cons, List.length_append,
      List.length_nil]
    have hkey : ∀ t w, t ≤ 8 → w ≤ 2 → (CryptoGames.LibsignalSessionApi.Prost.key t w).length ≤ 5 :=
      fun t w ht hw => prost_varint_len_le (by omega)
    have hk2 := hkey 2 2 (by omega) (by omega)
    have hk3 := hkey 3 2 (by omega) (by omega)
    have hk4 := hkey 4 2 (by omega) (by omega)
    have hk5 := hkey 5 0 (by omega) (by omega)
    have hk6 := hkey 6 0 (by omega) (by omega)
    have hk7 := hkey 7 0 (by omega) (by omega)
    have hk8 := hkey 8 2 (by omega) (by omega)
    have hdjb : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := fun v => by
      simp [djbKey, List.Vector.toList_length]
    have hkyb_len : (kyberKey kyberCt).length = 1569 := by
      simp [kyberKey, List.Vector.toList_length]
    rw [hdjb baseKey, hdjb idPub, hkyb_len]
    have hv33 := prost_varint_len_le (n := 33) (by omega)
    have hv4 := prost_varint_len_le (n := msg.serialized.length) (by omega)
    have hv5 := prost_varint_len_le (n := regId.toNat) (by have := regId.isLt; omega)
    have hv1 := prost_varint_len_le (n := (1#32 : BitVec 32).toNat) (by decide)
    have hv1569 := prost_varint_len_le (n := 1569) (by omega)
    omega
  simp only [List.length_cons]; unfold stdinCapBytes; omega

private theorem honestFirstMsg_models
    (X : UnreachedPqxdhPrimitives)
    (stA0 stB0 : PqParty) (spkPriv : List.Vector (BitVec 8) 32)
    (spkSig : List.Vector (BitVec 8) 64)
    (klrPub : List.Vector (BitVec 8) 1568) (klrSec : List.Vector (BitVec 8) 3168)
    (klrSig : List.Vector (BitVec 8) 64)
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (rSend : List.Vector (BitVec 8) 64) (rc : BitVec 256) (m : List (BitVec 8))
    (hm_len : m.length < 10 ^ 6)
    (hpA : stA0.party = .A) (hpB : stB0.party = .B)
    (hpeerA : stA0.peerId = some ⟨⟨(keyPairOf realPEParams.C stB0.me.idPriv).publicKey.bytes⟩⟩)
    (hpeerB : stB0.peerId = some ⟨⟨(keyPairOf realPEParams.C stA0.me.idPriv).publicKey.bytes⟩⟩)
    (hsessB : stB0.session = none)
    (hkotB : stB0.kyberOneTime = [])
    (hspkB : stB0.signed = [(1#32, ⟨spkPriv, spkSig, 0#64⟩)])
    (hklrB : stB0.kyberLastResort = [(1#32, ⟨klrPub, klrSec, klrSig, 0#64⟩, [])])
    (hsigs : (honestBundle realPEParams.C stB0.me
        { spkId := 1#32, spkPriv := spkPriv, kpkId := 1#32, kpkPub := klrPub,
          kpkSec := klrSec, opk := none } spkSig klrSig).signaturesVerify X realPEParams = true) :
    let kB : ResponderPreKeySecrets :=
      { spkId := 1#32, spkPriv := spkPriv, kpkId := 1#32, kpkPub := klrPub,
        kpkSec := klrSec, opk := none }
    let bB := honestBundle realPEParams.C stB0.me kB spkSig klrSig
    ∃ (stA1 stA2 : PqParty) (preMsg : PreKeyMessageFields),
      pqInitModel X realPEParams stA0 bB tInit = some (some (stA1, [])) ∧
      stA1.kyberLastResort = stA0.kyberLastResort ∧
      stA1.party = .A ∧
      pqSendModel realPEParams stA1 m rSend.toList = some (some (stA2, wirePrekey :: preMsg.bytes)) ∧
      preMsg.opkId = none ∧
      preMsg.inner.length + 2048 < 2 ^ 32 ∧
      (wirePrekey :: preMsg.bytes).length ≤ stdinCapBytes ∧
      (realPEParams.Q.decaps kB.kpkSec (realPEParams.Q.encaps kB.kpkPub (initiateKemCoins tInit)).1 =
          (realPEParams.Q.encaps kB.kpkPub (initiateKemCoins tInit)).2 →
        ∃ stB1, pqRecvPrekeyModel X realPEParams stB0 preMsg rc = some (some (stB1, m))) := by
  let kB : ResponderPreKeySecrets :=
    { spkId := 1#32, spkPriv := spkPriv, kpkId := 1#32, kpkPub := klrPub,
      kpkSec := klrSec, opk := none }
  let bB : PreKeyBundleFields := honestBundle realPEParams.C stB0.me kB spkSig klrSig
  have hCanon : ∀ a, (modelPrims X realPEParams).isCanonical
      (vecU8 (realPEParams.C.pubKey (clampScalar a))) = true := fun a => by
    have h1 := realX25519_canon_base X (vecU8 a) (vecU8_length a)
    have h2 : (modelPrims X realPEParams).x25519Base (vecU8 a) =
        vecU8 (realPEParams.C.pubKey (clampScalar a)) := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]; rw [u8Vec_vecU8]
    rw [h2] at h1; exact h1
  have hIK_ex : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims X realPEParams)
      (initiateInput realPEParams stA0.me bB tInit) = some (dk, hdr) := by
    set P := modelPrims X realPEParams
    set inp := initiateInput realPEParams stA0.me bB tInit
    have hsigs' := (Bool.and_eq_true _ _).mp hsigs
    have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB) inp.bundle.spkSig = true := hsigs'.1
    have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true := hsigs'.2
    have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
        some (vecU8 (realPEParams.Q.encaps klrPub (initiateKemCoins tInit)).2,
              vecU8 (realPEParams.Q.encaps klrPub (initiateKemCoins tInit)).1) := by
      dsimp only [P, inp, initiateInput, bB, honestBundle, kB, modelPrims,
        CryptoVerification.E2E.blockLevelPrims]
      simp only [vecU8_length, SignalPqxdh.kyberPkLen, beq_self_eq_true, ↓reduceIte, u8Vec_vecU8]
    have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
        (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) != List.replicate 32 0) = true := by
      intro a b
      apply bne_iff_ne.mpr
      intro h0
      have h1 : P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) =
          vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 a)) (realPEParams.C.pubKey (clampScalar b))) := by
        dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]; rw [u8Vec_vecU8]
      rw [h1] at h0
      have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
        have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) = List.replicate 32 0 := by decide
        rw [← hrep, u8Vec_vecU8]
      have hv := congrArg (u8Vec 32) h0; rw [u8Vec_vecU8, h0'] at hv
      exact realCrypto_x25519_ne_zero (u8Vec 32 a) b hv
    have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true := hnz inp.ikASk spkPriv
    have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true := hnz inp.ekASk stB0.me.idPriv
    have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true := hnz inp.ekASk spkPriv
    have htrust : inp.trustedPeer = true := rfl
    have hopk_nz : SignalPqxdh.dhOptNonZero (Option.map (fun x => P.x25519 inp.ekASk x.2) inp.bundle.opkB?) = true := rfl
    unfold SignalPqxdh.Model.initiateKeys
    simp only [bind, Option.bind, guard, Pure.pure, htrust, hsig1, hsig2, henc, hdh1, hdh2, hdh3,
      hopk_nz, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  obtain ⟨dk, hdr, hIK⟩ := hIK_ex
  set rk0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)
  set coinsA := CryptoGames.HKDF.bytesToKey32 ((tInit.toList.drop 160).take 32)
  set ephA := KeyPair.generate realPEParams.C coinsA
  obtain ⟨stA_pq1, salt1, pqMsg1, stB_pq1, hSpqrSend, hpqLen, hSpqrRecv⟩ :=
    spqrPq_firstMessage_send_recv realPEParams pqr0 rSend
  obtain ⟨stA_pq0, hstA_pq0⟩ : ∃ s, (pqxdhSpqrSession realPEParams).init .a2b pqr0 = s := ⟨_, rfl⟩
  obtain ⟨stB_pq0, hstB_pq0⟩ : ∃ s, (pqxdhSpqrSession realPEParams).init .b2a pqr0 = s := ⟨_, rfl⟩
  rw [hstA_pq0] at hSpqrSend; rw [hstB_pq0] at hSpqrRecv
  set pA := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (realPEParams.C.pubKey (clampScalar spkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C stA0.me.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bB.idPub⟩⟩
  set sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
    stA_pq0).addReceiverChain ⟨bB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  let xA := initiatorRecordExtras stA0.me bB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  let gA : GhostState Bytes := ⟨.A, sA0, 0, [0]⟩
  have hinitState : initiateState X realPEParams .A stA0.me bB tInit = some (xA, gA) := by
    unfold initiateState; rw [hIK]; dsimp only
    have hInitSess :
        initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams) idA_key idB_key
          ⟨bB.spkPub⟩ rk0 ck0 pqr0 coinsA =
        .ok (((SessionState.new currentVersion idA_key idB_key pA.1
          stA_pq0).addReceiverChain ⟨bB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩) := by
      dsimp only [initializeInitiatorSession, KeyPair.generate, bB, honestBundle, kB, keyPairOf, pA]
      rw [hstA_pq0, rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0
        (CryptoGames.Ratchet.keyToBytesVec32 coinsA) spkPriv]
      rfl
    rw [hInitSess]
  set stA1 : PqParty := { stA0 with peerId := some idB_key, session := some (xA, gA) }
  have hInitMod : pqInitModel X realPEParams stA0 bB tInit = some (some (stA1, [])) := by
    unfold pqInitModel
    have htr : stA0.trusts idB_key = true := by
      simp [PqParty.trusts, hpeerA, idB_key, bB, honestBundle]
    rw [htr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hpA, hinitState]; dsimp only; rw [← hpA]
  have hpqLe : pqMsg1.length ≤ 64 := by omega
  set mk := ((⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).messageKeys
    realPEParams.C.F).generateKeys realPEParams.C.F salt1
  set ctext := CryptoGames.LibsignalSession.aesCbcEncrypt realPEParams.C.E mk.cipherKey mk.iv m
  set msg := SignalMessage.new realPEParams.C.F protoSignalCodec currentVersion mk.macKey
    (CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
    ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
  set sA1 := { (((SessionState.new currentVersion idA_key idB_key pA.1
    stA_pq0).addReceiverChain ⟨bB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ⟨CryptoGames.HKDF.bytesToKey32
      (CryptoGames.Ratchet.chainHmac realPEParams.C.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
    ).setUnacknowledgedPreKeyMessage with pqRatchetState := stA_pq1 }
  have hEnc : SessionState.messageEncrypt realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParams realPEParams).sendAddrs .A) m rSend.toList sA0 = (.ok msg, sA1) :=
    firstMessage_encrypt_ok realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
      idA_key idB_key ⟨bB.spkPub⟩ ck0 pA ephA stA_pq0 stA_pq1 salt1 pqMsg1 m rSend.toList
      ((pqxdhSessionParams realPEParams).sendAddrs .A) hSpqrSend
      (spqrPq_sendPanics_false_of_send_some realPEParams stA_pq0 rSend.toList hSpqrSend)
  let preMsg : PreKeyMessageFields :=
    { regId := stA0.me.regId, opkId := none, spkId := 1#32, kpkId := 1#32,
      kyberCt := u8Vec 1568 hdr.kemCt, baseKey := u8Vec 32 hdr.ekAPk,
      idPub := (keyPairOf realPEParams.C stA0.me.idPriv).publicKey.bytes,
      inner := msg.serialized }
  set stA2 : PqParty := { stA1 with peerId := some idB_key, session := some (xA, { gA with session := sA1 }) }
  have hSendMod : pqSendModel realPEParams stA1 m rSend.toList = some (some (stA2, wirePrekey :: preMsg.bytes)) := by
    unfold pqSendModel
    have hs1 : stA1.session = some (xA, gA) := rfl
    rw [hs1]; dsimp only
    rw [hEnc]; dsimp only
    have hrem : gA.session.remoteIdentity = some idB_key := rfl
    have htr : stA1.trusts idB_key = true := by simp [stA1, PqParty.trusts]
    rw [hrem]; dsimp only
    rw [htr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpend : gA.session.pendingPreKey = true := rfl
    rw [hpend]; rfl
  have hinner_lt : preMsg.inner.length + 2048 < 2 ^ 32 :=
    signalMessage_new_firstMsg_length_lt realPEParams.C.F
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
      mk.macKey ephA.publicKey realPEParams.C.E mk.cipherKey mk.iv m idA_key idB_key pqMsg1
      (by omega) hpqLe
  have hwire_cap : (wirePrekey :: preMsg.bytes).length ≤ stdinCapBytes :=
    firstMessage_wire_length_le mk.macKey mk.cipherKey mk.iv ephA.publicKey idA_key idB_key
      stA0.me.regId (u8Vec 1568 hdr.kemCt) (u8Vec 32 hdr.ekAPk)
      (keyPairOf realPEParams.C stA0.me.idPriv).publicKey.bytes m pqMsg1 hm_len hpqLe
  refine ⟨stA1, stA2, preMsg, hInitMod, rfl, hpA, hSendMod, rfl, hinner_lt, hwire_cap, fun hKyber1 => ?_⟩
  have hAcc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams)
      (CryptoVerification.E2E.acceptInput realPEParams stB0.me kB preMsg) = some dk := by
    set P := modelPrims X realPEParams
    set i := initiateInput realPEParams stA0.me bB tInit
    set initInp : SignalPqxdh.InitiateInput :=
      { toInitiateKeysInput := i, ephASk := [], spqrCoins := [], plaintext := [] }
    set accInp := CryptoVerification.E2E.acceptInput realPEParams stB0.me kB preMsg
    have hsigs' := (Bool.and_eq_true _ _).mp hsigs
    have hIkA : initInp.ikAPk = P.x25519Base initInp.ikASk := by
      dsimp only [initInp, i, initiateInput, keyPairOf, P, modelPrims,
        CryptoVerification.E2E.blockLevelPrims]; rw [u8Vec_vecU8, clampScalar_idem]
    have hIkB : initInp.bundle.ikB = P.x25519Base accInp.ikBSk ∧ accInp.ikBPk = initInp.bundle.ikB := by
      refine ⟨?_, rfl⟩
      dsimp only [initInp, i, initiateInput, accInp, CryptoVerification.E2E.acceptInput,
        bB, honestBundle, keyPairOf, P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [u8Vec_vecU8, clampScalar_idem]
    have hSpkB : initInp.bundle.spkB = P.x25519Base accInp.spkBSk ∧ accInp.spkBPk = initInp.bundle.spkB := by
      refine ⟨?_, rfl⟩
      dsimp only [initInp, i, initiateInput, accInp, CryptoVerification.E2E.acceptInput,
        bB, honestBundle, keyPairOf, P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [u8Vec_vecU8, clampScalar_idem]
    have hOpkB : initInp.bundle.opkB?.map Prod.snd = accInp.opkBSk?.map P.x25519Base ∧
        initInp.bundle.opkB?.isSome = accInp.opkBSk?.isSome := ⟨rfl, rfl⟩
    set coins := initiateKemCoins tInit
    set ss := vecU8 (realPEParams.Q.encaps kB.kpkPub coins).2
    set kemCt := vecU8 (realPEParams.Q.encaps kB.kpkPub coins).1
    have hEncaps : P.kemEncaps initInp.bundle.pqspkB initInp.kemCoins = some (ss, kemCt) := by
      dsimp only [initInp, i, initiateInput, bB, honestBundle, P, modelPrims,
        CryptoVerification.E2E.blockLevelPrims, ss, kemCt, coins]
      simp only [vecU8_length, SignalPqxdh.kyberPkLen, beq_self_eq_true, ↓reduceIte, u8Vec_vecU8]
    have hDecaps : P.kemDecaps accInp.pqspkBSk kemCt = some ss := by
      dsimp only [accInp, CryptoVerification.E2E.acceptInput, P, modelPrims,
        CryptoVerification.E2E.blockLevelPrims, ss, kemCt]
      simp only [vecU8_length, SignalPqxdh.kyberCtLen, beq_self_eq_true, ↓reduceIte, u8Vec_vecU8]
      rw [hKyber1]
    have hCanonP : ∀ e, P.isCanonical (P.x25519Base e) = true := fun e => hCanon (u8Vec 32 e)
    obtain ⟨drKey, hdr', _, _, _, hInit', hAcc', -, -⟩ :=
      LibsignalBinary.UntrustedSpecs.E2E.Pqxdh.pqxdh_handshake_roundtrip P
        (modelPrims_x25519_comm X realPEParams realCrypto_x25519_comm)
        hCanonP (fun _ => vecU8_length _)
        (modelPrims_x25519Base_ne_zero X realPEParams realCrypto_x25519_ne_zero)
        (modelPrims_aead_roundtrip X realPEParams aes256Dec_aes256Enc)
        initInp accInp rfl rfl rfl hsigs'.1 hsigs'.2 hIkA hIkB hSpkB hOpkB ss kemCt hEncaps hDecaps
        (vecU8_length _)
        (fun _ _ _ _ h => by
          injection h with h; rcases Prod.mk.inj h with ⟨_, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨[], rfl⟩) rfl
    have hEq : some (drKey, hdr') = some (dk, hdr) := hInit'.symm.trans hIK
    injection hEq with hPair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    obtain ⟨hikA, hekLen, hspkId, hopkId, hpqId, hctLen⟩ := initiateKeys_hdr_eq X realPEParams i drKey hdr' hIK
    have hHdrEq : hdr' = accInp.hdr := by
      rcases hdr' with ⟨hik, hek, hspk, hopk, hpq, hct⟩
      dsimp only at hikA hekLen hspkId hopkId hpqId hctLen
      dsimp only [accInp, CryptoVerification.E2E.acceptInput, preMsg, i, initiateInput,
        bB, honestBundle, kB] at hikA hspkId hopkId hpqId ⊢
      have hek' : hek = vecU8 (u8Vec 32 hek) := (vecU8_u8Vec_of_length hek hekLen).symm
      have hct' : hct = vecU8 (u8Vec 1568 hct) := (vecU8_u8Vec_of_length hct hctLen).symm
      rw [hikA, hspkId, hopkId, hpqId, ← hek', ← hct']; rfl
    rw [hHdrEq] at hAcc'; exact hAcc'
  have hrt : (CryptoGames.LibsignalSession.signalWireCodec protoSignalCodec).parse
      ((CryptoGames.LibsignalSession.signalWireCodec protoSignalCodec).encode
        ⟨currentVersion, ephA.publicKey, 0#32, 0#32, pqMsg1,
          CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B⟩ ctext) =
      some (⟨currentVersion, ephA.publicKey, 0#32, 0#32, pqMsg1,
        CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B⟩, ctext) :=
    CryptoVerification.LibsignalSession.signalRoundTripShort_proto _ ctext
      (signalWireShort_firstMsg CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
        ephA.publicKey realPEParams.C.E mk.cipherKey mk.iv m pqMsg1 (by omega) hpqLe)
  have htf : SignalMessage.tryFrom protoSignalCodec preMsg.inner = .ok msg :=
    tryFrom_new realPEParams.C.F currentVersion mk.macKey _ ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1 hrt
  have hRecvState : ∃ xB gB, recvPrekeyState X realPEParams .B stB0.me kB preMsg rc = some (some (xB, gB, m)) := by
    unfold recvPrekeyState; rw [htf]; simp only [preMsg, kB, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
    rw [hAcc]; dsimp only
    have hrc1 : rootCreateChain realPEParams.C rk0 ephA.publicKey
        (keyPairOf realPEParams.C kB.spkPriv).privateKey = .ok (pA.1, ⟨pA.2, 0#32⟩) := by
      change rootCreateChain realPEParams.C rk0
        ⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))⟩
        ⟨clampScalar kB.spkPriv⟩ = .ok (pA.1, ⟨pA.2, 0#32⟩)
      rw [rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0 kB.spkPriv
            (CryptoGames.Ratchet.keyToBytesVec32 coinsA),
          realCrypto_x25519_comm kB.spkPriv (CryptoGames.Ratchet.keyToBytesVec32 coinsA)]
    have hrc2 : ∃ r2 c2, rootCreateChain realPEParams.C pA.1 ephA.publicKey
        (KeyPair.generate realPEParams.C rc).privateKey = .ok (r2, c2) := by
      have h := rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero pA.1
        (CryptoGames.Ratchet.keyToBytesVec32 rc) (CryptoGames.Ratchet.keyToBytesVec32 coinsA)
      exact ⟨_, _, h⟩
    have hmac : msg.verifyMacWithAddresses realPEParams.C.F ((pqxdhSessionParams realPEParams).expectedAddrs .B)
        idA_key ⟨(keyPairOf realPEParams.C stB0.me.idPriv).publicKey⟩ mk.macKey = true := by
      change msg.verifyMacWithAddresses realPEParams.C.F
        (CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
        idA_key idB_key mk.macKey = true
      exact verifyMacWithAddresses_new realPEParams.C.F protoSignalCodec currentVersion mk.macKey
        _ _ ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1 (addrsOk_refl _)
    have hcbc : CryptoGames.LibsignalSession.aesCbcDecrypt realPEParams.C.D mk.cipherKey mk.iv msg.ciphertext = some m :=
      aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc mk.cipherKey mk.iv m
    obtain ⟨sB', hDecOk⟩ := firstMessage_decrypt_ok realPEParams.C (pqxdhSpqrSession realPEParams)
      idA_key ⟨(keyPairOf realPEParams.C stB0.me.idPriv).publicKey⟩ (keyPairOf realPEParams.C kB.spkPriv)
      rk0 ck0 pqr0 pA ephA.publicKey rc stB_pq0 stB_pq1 salt1 pqMsg1 m
      ((pqxdhSessionParams realPEParams).expectedAddrs .B) msg
      hstB_pq0 hSpqrRecv (spqrPq_recvPanics_false_of_recv_ok realPEParams stB_pq0 pqMsg1 hSpqrRecv)
      rfl rfl rfl rfl hrc1 hrc2 hmac hcbc
    rw [hDecOk]; exact ⟨_, _, rfl⟩
  obtain ⟨xB, gB, hRS⟩ := hRecvState
  unfold pqRecvPrekeyModel; rw [htf]; dsimp only
  have htr : stB0.trusts idA_key = true := by simp [PqParty.trusts, hpeerB, idA_key]
  rw [htr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hpkB : preKeysNamedBy stB0 preMsg = some kB := by
    unfold preKeysNamedBy; simp [hspkB, hkotB, hklrB, preMsg, kB]
  have hmkB : ∃ st1, markKyberUsed stB0 preMsg = some st1 := by
    unfold markKyberUsed; simp [hkotB, hklrB, preMsg, fileCapBytes]
  obtain ⟨st1, hmk⟩ := hmkB
  rw [hsessB, hpkB]; dsimp only
  rw [hpB, hRS, hmk]
  exact ⟨_, rfl⟩

private theorem honestRoundtrip_of_elfCorrect {elf : ElfImage} (hCorr : CliPqxdhElfCorrect elf) :
    ∀ (tA tB : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
      (tInit : List.Vector (BitVec 8) initiateTapeLen)
      (rSend : List.Vector (BitVec 8) 64) (rc : BitVec 256)
      (m : List (BitVec 8)),
      m.length < 10 ^ 6 →
      let iKgA := cliKeygenInputs (keygenPartyAddress .A) 0 tA
      let iKgB := cliKeygenInputs (keygenPartyAddress .B) 0 tB
      CliReachesSampleNttStuckKeygen elf iKgA ∨
      CliReachesSampleNttStuckKeygen elf iKgB ∨
      ∃ fsA fsB,
        cliRun elf iKgA = some (.exited 0 [] fsA) ∧
        cliRun elf iKgB = some (.exited 0 [] fsB) ∧
        let dirA := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA
        let dirB := cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB
        ∃ ikA ikB bundleFiles,
          keygenDirLookup dirA publicIdentityKeyFile = some ikA ∧
          keygenDirLookup dirB publicIdentityKeyFile = some ikB ∧
          copyPublicBundle dirB none = some bundleFiles ∧
          let dirA0 := dirA ++ [(identityFile (partyAddressName .B), ikB)]
          let dirB0 := dirB ++ [(identityFile (partyAddressName .A), ikA)]
          let iInit := cliKeygenInitInp dirA0 bundleFiles tInit
          CliReachesSampleNttStuckKeygen elf iInit ∨
          ∃ fsInit,
            cliRun elf iInit = some (.exited 0 [] fsInit) ∧
            let dirA1 := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit
            let iSend := cliKeygenDirInputs dirA1 (.send (keygenPartyAddress .B)) [] rSend.toList m
            CliReachesSampleNttStuckKeygen elf iSend ∨
            ∃ wire fsSend,
              cliRun elf iSend = some (.exited 0 wire fsSend) ∧
              let iRecv := cliKeygenDirInputs dirB0 (.recv (keygenPartyAddress .A)) []
                (keyToBytes32 rc) wire
              CliReachesSampleNttStuckKeygen elf iRecv ∨
              (SignalPqxdh.kemHonestExchangeFails keygenPrimitives
                  (vecU8 (keygenLastResortSeed tB)) (vecU8 (initiateKemCoins tInit)) = false →
                ∃ fsRecv, cliRun elf iRecv = some (.exited 0 m fsRecv)) := by
  intro tA tB tInit rSend rc m hm_len
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let hKg := (hCorr X).2.2.1
  let hDirEq := (hCorr X).2.2.2
  rcases hKg .A 0 (by omega) tA with ⟨oA, hrunA, rfl⟩ | ⟨_, hstA⟩
  · rcases hKg .B 0 (by omega) tB with ⟨oB, hrunB, rfl⟩ | ⟨_, hstB⟩
    · right; right
      set rA := pqKeygenModel realPEParams realXeddsaSignVec .A 0 tA
      set rB := pqKeygenModel realPEParams realXeddsaSignVec .B 0 tB
      set fsA := filesOf (encodeKeygenOut realPEParams rA.1 rA.2 tA.toList)
      set fsB := filesOf (encodeKeygenOut realPEParams rB.1 rB.2 tB.toList)
      refine ⟨fsA, fsB, hrunA, hrunB, ?_⟩
      dsimp only
      have hdirA_eq : cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA =
          cliKeygenReadBack (cliKeygenAllPaths 0) fsA :=
        cliKeygenReadBack_partyPaths_keygen_eq_allPaths realPEParams .A tA
      have hdirB_eq : cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB =
          cliKeygenReadBack (cliKeygenAllPaths 0) fsB :=
        cliKeygenReadBack_partyPaths_keygen_eq_allPaths realPEParams .B tB
      set dirA := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA
      set dirB := cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB
      let ikA := djbKey (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes
      let ikB := djbKey (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes
      have hrA_props := pqKeygenModel_signed_and_klr realPEParams realXeddsaSignVec .A 0 tA
      have hrB_props := pqKeygenModel_signed_and_klr realPEParams realXeddsaSignVec .B 0 tB
      set spkPrivB := clampScalar (toByteVec 32 ((tB.toList.drop 36).take 32))
      set spkSigB := realXeddsaSignVec (clampScalar (toByteVec 32 (tB.toList.take 32)))
        (djbKey (keyPairOf realPEParams.C spkPrivB).publicKey.bytes) (toByteVec 64 ((tB.toList.drop 68).take 64))
      set klrPairB := kyber1024KeyPair (stride4Bytes64 tB.toList 132).toList
      set klrPubB := toByteVec 1568 klrPairB.1
      set klrSecB := toByteVec 3168 klrPairB.2
      set klrSigB := realXeddsaSignVec (clampScalar (toByteVec 32 (tB.toList.take 32)))
        (kyberKey klrPubB) (toByteVec 64 ((tB.toList.drop 388).take 64))
      let spkB : CryptoVerification.SignalSession.PqSignedKey := ⟨spkPrivB, spkSigB, 0#64⟩
      let klrB : PqKyberKey := ⟨klrPubB, klrSecB, klrSigB, 0#64⟩
      have hspkB : rB.1.signed = [(1#32, spkB)] := hrB_props.2.2.1
      have hklrB : rB.1.kyberLastResort = [(1#32, klrB, [])] := hrB_props.2.2.2
      let kB : ResponderPreKeySecrets :=
        { spkId := 1#32, spkPriv := spkB.priv, kpkId := 1#32, kpkPub := klrB.pub,
          kpkSec := klrB.sec, opk := none }
      let bB : PreKeyBundleFields := honestBundle realPEParams.C rB.1.me kB spkB.sig klrB.sig
      let bundleFiles := (publicBundleOf bB).files bundleDir
      have hikA_lu : keygenDirLookup dirA publicIdentityKeyFile = some ikA := by
        rw [show dirA = cliKeygenReadBack (cliKeygenAllPaths 0) fsA from hdirA_eq]
        exact keygenDirLookup_readBack_encodeKeygenOut realPEParams realXeddsaSignVec .A (by omega) tA
          (by unfold cliKeygenAllPaths; simp) (pqKeygenModel_pubIdentityKey_mem realPEParams realXeddsaSignVec .A 0 tA)
      have hikB_lu : keygenDirLookup dirB publicIdentityKeyFile = some ikB := by
        rw [show dirB = cliKeygenReadBack (cliKeygenAllPaths 0) fsB from hdirB_eq]
        exact keygenDirLookup_readBack_encodeKeygenOut realPEParams realXeddsaSignVec .B (by omega) tB
          (by unfold cliKeygenAllPaths; simp) (pqKeygenModel_pubIdentityKey_mem realPEParams realXeddsaSignVec .B 0 tB)
      have hcb : copyPublicBundle dirB none = some bundleFiles := by
        rw [show dirB = cliKeygenReadBack (cliKeygenAllPaths 0) fsB from hdirB_eq]
        exact copyPublicBundle_keygen_eq_publicBundleOf realPEParams realXeddsaSignVec .B (by omega) tB hspkB hklrB none
      refine ⟨ikA, ikB, bundleFiles, hikA_lu, hikB_lu, hcb, ?_⟩
      set stA0 : PqParty := { rA.1 with peerId := some ⟨⟨(keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes⟩⟩ }
      set stB0 : PqParty := { rB.1 with peerId := some ⟨⟨(keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes⟩⟩ }
      have hInvA0 : KeygenDirInv realPEParams .A 0 stA0 (dirA ++ [(identityFile (partyAddressName .B), ikB)]) :=
        keygenDirInv_pin_peer (hdirA_eq ▸ keygenDirInv_after_keygen realPEParams realXeddsaSignVec .A (by omega) tA)
          rfl rfl (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes
      have hInvB0 : KeygenDirInv realPEParams .B 0 stB0 (dirB ++ [(identityFile (partyAddressName .A), ikA)]) :=
        keygenDirInv_pin_peer (hdirB_eq ▸ keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B (by omega) tB)
          rfl rfl (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes
      have hsigs : bB.signaturesVerify X realPEParams = true := by
        have hspk_eq : spkB.sig = realXeddsaSignVec rB.1.me.idPriv (djbKey (keyPairOf realPEParams.C spkB.priv).publicKey.bytes)
            (toByteVec 64 ((tB.toList.drop 68).take 64)) := by rw [hrB_props.2.1]; rfl
        have hklr_eq : klrB.sig = realXeddsaSignVec rB.1.me.idPriv (kyberKey klrB.pub)
            (toByteVec 64 ((tB.toList.drop 388).take 64)) := by rw [hrB_props.2.1]; rfl
        have hik_pk : vecU8 (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes =
            (realUnreachedPrims kyber1024KemKeyGen).sigPkGen (vecU8 rB.1.me.idPriv) := by
          change vecU8 (x25519PubFromSecretRef (clampScalar rB.1.me.idPriv)) =
            vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 rB.1.me.idPriv))))
          rw [u8Vec_vecU8]
        unfold PreKeyBundleFields.signaturesVerify
        rw [modelPrims_realPEParamsWithKeygen_eq, Bool.and_eq_true]
        dsimp only [bB, honestBundle, kB, initiateInput]
        rw [hspk_eq, hklr_eq, vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
        have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C spkB.priv).publicKey.bytes) =
            toU8 (djbKey (keyPairOf realPEParams.C spkB.priv).publicKey.bytes) := rfl
        have hkem : SignalPqxdh.encodeKEM (vecU8 klrB.pub) = toU8 (kyberKey klrB.pub) := rfl
        rw [hec, hkem]
        exact ⟨realXeddsaSign_correct kyber1024KemKeyGen _ _ _, realXeddsaSign_correct kyber1024KemKeyGen _ _ _⟩
      have hkotB : stB0.kyberOneTime = [] := rfl
      have hrA_party : rA.1.party = .A := hrA_props.1
      have hrB_party : rB.1.party = .B := hrB_props.1
      obtain ⟨stA1, stA2, preMsg, hInitMod, hstA1_klr, hstA1_party, hSendMod, _,
          hinner_lt, hwire_cap, hRecvMod_of_kem⟩ :=
        honestFirstMsg_models X stA0 stB0 spkPrivB spkSigB klrPubB klrSecB klrSigB tInit rSend rc m
          hm_len hrA_party hrB_party rfl rfl rfl hkotB hspkB hklrB hsigs
      -- Step 3: Alice's `init` via `hDirEq`
      set dirA0 := dirA ++ [(identityFile (partyAddressName .B), ikB)]
      let iInit₁ := pqInitInputs realPEParams stA0 bB tInit
      let iInit₂ := cliKeygenInitInp dirA0 bundleFiles tInit
      obtain ⟨hB_kg, hB_load, hB_npub⟩ := publicBundleOf_files_props bB
      have hvalid_init : InputsFsValid iInit₂ :=
        inputsFsValid_of_keygenDir hInvA0.2.2.1 hB_load (fun _ _ h => by injection h with _ h2; exact h2.symm)
          (by rw [tInit.toList_length]; unfold initiateTapeLen fileCapBytes; omega)
      have hkeys_dirA0 : ∀ f ∈ dirA0, IsKeygenFsKey (Arm64.normalizePath f.1) :=
        fun f hf => isKeygenFsKey_cliKeygenPartyPaths .A 0 f.1 (hInvA0.2.2.1 f hf).1
      have hkeys_ec_init : ∀ f ∈ bundleFiles ++ [(coinsFile, tInit.toList)],
          IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
        (List.mem_append.mp hf).elim (hB_kg f) (fun h => by rw [List.mem_singleton] at h; subst h; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩)
      have hfs_init : FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs iInit₁))
          (Arm64.Process.initFsState (cliProcessInputs iInit₂)) :=
        fsReadEquiv_of_dirReadEquiv_kg rfl (Or.inr rfl)
          (fun f hf => by
            simp only [iInit₁, pqInitInputs, CryptoVerification.SignalSession.pqInputs, List.append_assoc] at hf
            exact (List.mem_append.mp hf).elim (isKeygenFsKey_encodeDir realPEParams stA0 f) (hkeys_ec_init f))
          (fun f hf => by
            change f ∈ dirA0 ++ bundleFiles ++ [(coinsFile, tInit.toList)] at hf
            rw [List.append_assoc] at hf
            exact (List.mem_append.mp hf).elim (hkeys_dirA0 f) (hkeys_ec_init f))
          (fun h => by simp [iInit₁, pqInitInputs, CryptoVerification.SignalSession.pqInputs] at h)
          (by
            change DirReadEquiv (filesOf (encodeDir realPEParams stA0 ++ bundleFiles ++ [(coinsFile, tInit.toList)]))
              (filesOf (dirA0 ++ bundleFiles ++ [(coinsFile, tInit.toList)]))
            rw [List.append_assoc, List.append_assoc]
            exact dirReadEquiv_append_right (isKeygenFsKey_encodeDir realPEParams stA0) hkeys_dirA0 hkeys_ec_init hInvA0.2.2.2)
      rcases (hDirEq stA0 hInvA0.2.1).1 bB tInit iInit₂ rfl hvalid_init
          (by simp [iInit₂, pqInitInputs, cliKeygenDirInputs, CryptoVerification.SignalSession.pqInputs,
                    stA0, hrA_party, keygenPartyAddress, partyAddress])
          rfl hfs_init with ⟨oInit, hrunInit, hODRE_init⟩ | ⟨_, hstInit⟩
      · right
        rw [hInitMod] at hODRE_init
        have hstepInit : PqStep X realPEParams stA0 stA1 := PqStep.init bB tInit stA1 [] rfl hInitMod
        have hkeys₁_init : ∀ f ∈ iInit₁.files, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf => by
          simp only [iInit₁, pqInitInputs, CryptoVerification.SignalSession.pqInputs, List.append_assoc] at hf
          exact (List.mem_append.mp hf).elim (isKeygenFsKey_encodeDir realPEParams stA0 f) (hkeys_ec_init f)
        have hi₂_pub_init : ∀ p, isPublicPath p = true →
            filesOf iInit₂.files p = filesOf dirA0 p :=
          fun p hp => filesOf_append_nonPublic_eq hkeys_dirA0 hB_kg hB_npub hp
        have hlrA1_le : lastResortUses stA1 ≤ 50000 := by
          unfold lastResortUses; rw [hstA1_klr]
          change (rA.1.kyberLastResort.map (fun x => x.2.2.length)).sum ≤ 50000
          rw [hrA_props.2.2.2]; simp
        cases oInit with
        | aborted => cases hODRE_init
        | exited cInit outInit fsInit =>
            have hcInit : cInit = 0 := hODRE_init.1.symm
            have houtInit : outInit = [] := hODRE_init.2.1.symm
            subst hcInit; subst houtInit
            obtain ⟨dirA1, _, _, _, hafterInit, hInvA1⟩ :=
              cliKeygenAfter_of_pqStep (by omega) hInvA0 hstepInit hlrA1_le hkeys₁_init hi₂_pub_init hODRE_init
            refine ⟨fsInit, hrunInit, ?_⟩
            have hdirA1_eq : cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit = dirA1 := by
              unfold cliKeygenAfter at hafterInit
              simp only [Option.some.injEq, Prod.mk.injEq] at hafterInit
              exact hafterInit.1
            -- Step 4: Alice's `send` via `hDirEq`
            let wire := wirePrekey :: preMsg.bytes
            let iSend₁ := pqSendInputs realPEParams stA1 m rSend
            let iSend₂ := cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit)
              (.send (keygenPartyAddress .B)) [] rSend.toList m
            have hInvA1' : KeygenDirInv realPEParams .A 0 stA1
                (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit) := hdirA1_eq ▸ hInvA1
            have hvalid_send : InputsFsValid iSend₂ :=
              inputsFsValid_of_keygenDir hInvA1'.2.2.1 (by simp) (fun _ _ h => nomatch h)
                (by rw [rSend.toList_length]; unfold fileCapBytes; omega)
            have hkeys_dirA1 : ∀ f ∈ cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit,
                IsKeygenFsKey (Arm64.normalizePath f.1) :=
              fun f hf => isKeygenFsKey_cliKeygenPartyPaths .A 0 f.1 (hInvA1'.2.2.1 f hf).1
            have hkeys_c_send : ∀ f ∈ [(coinsFile, rSend.toList)], IsKeygenFsKey (Arm64.normalizePath f.1) := by
              intro f hf; rw [List.mem_singleton] at hf; subst hf; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
            have hnbun_c_send : NoBundleFiles [(coinsFile, rSend.toList)] := by
              intro f hf a h; rw [List.mem_singleton] at hf; subst hf; simp [norm_coinsFile] at h
            have hfs_send : FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs iSend₁))
                (Arm64.Process.initFsState (cliProcessInputs iSend₂)) :=
              fsReadEquiv_of_dirReadEquiv_kg rfl (Or.inl rfl)
                (fun f hf => by
                  simp only [iSend₁, pqSendInputs, CryptoVerification.SignalSession.pqInputs, List.append_nil] at hf
                  exact (List.mem_append.mp hf).elim (isKeygenFsKey_encodeDir realPEParams stA1 f) (hkeys_c_send f))
                (fun f hf => by
                  simp only [iSend₂, cliKeygenDirInputs, List.append_nil] at hf
                  exact (List.mem_append.mp hf).elim (hkeys_dirA1 f) (hkeys_c_send f))
                (fun _ => ⟨fun f hf a h => by
                    simp only [iSend₁, pqSendInputs, CryptoVerification.SignalSession.pqInputs, List.append_nil] at hf
                    exact (List.mem_append.mp hf).elim (fun h1 => encodeDir_noBundle realPEParams stA1 f h1 a h)
                      (fun h2 => hnbun_c_send f h2 a h),
                  fun f hf a h => by
                    simp only [iSend₂, cliKeygenDirInputs, List.append_nil] at hf
                    exact (List.mem_append.mp hf).elim
                      (fun h1 => partyPaths_noBundle .A 0 (fun x hx => (hInvA1'.2.2.1 x hx).1) f h1 a h)
                      (fun h2 => hnbun_c_send f h2 a h)⟩)
                (by
                  simp only [iSend₁, iSend₂, pqSendInputs, cliKeygenDirInputs,
                    CryptoVerification.SignalSession.pqInputs, List.append_nil]
                  exact dirReadEquiv_append_right (isKeygenFsKey_encodeDir realPEParams stA1) hkeys_dirA1 hkeys_c_send hInvA1'.2.2.2)
            rcases (hDirEq stA1 hInvA1'.2.1).2.1 m rSend iSend₂ (by omega) hvalid_send
                (by simp [iSend₂, pqSendInputs, cliKeygenDirInputs,
                          CryptoVerification.SignalSession.pqInputs, hstA1_party,
                          keygenPartyAddress, partyAddress])
                rfl hfs_send with ⟨oSend, hrunSend, hODRE_send⟩ | ⟨_, hstSend⟩
            · right
              have hm_cap : ¬ (m.length > stdinCapBytes) := by unfold stdinCapBytes; omega
              have hm_max : ¬ (m.length > maxPlaintextBytes) := by unfold maxPlaintextBytes; omega
              simp only [hm_cap, hm_max, ↓reduceIte, hSendMod] at hODRE_send
              cases oSend with
              | aborted => cases hODRE_send
              | exited cSend outSend fsSend =>
                  obtain ⟨rfl, rfl, _, _⟩ := hODRE_send
                  refine ⟨wire, fsSend, hrunSend, ?_⟩
                  -- Step 5: Bob's `recv` via `hDirEq`
                  let iRecv₁ := pqRecvInputs realPEParams stB0 wire rc
                  let iRecv₂ := cliKeygenDirInputs (dirB ++ [(identityFile (partyAddressName .A), ikA)])
                    (.recv (keygenPartyAddress .A)) [] (keyToBytes32 rc) wire
                  have hvalid_recv : InputsFsValid iRecv₂ :=
                    inputsFsValid_of_keygenDir hInvB0.2.2.1 (by simp) (fun _ _ h => nomatch h)
                      (by simp [keyToBytes32, fileCapBytes])
                  have hkeys_dirB0 : ∀ f ∈ dirB ++ [(identityFile (partyAddressName .A), ikA)],
                      IsKeygenFsKey (Arm64.normalizePath f.1) :=
                    fun f hf => isKeygenFsKey_cliKeygenPartyPaths .B 0 f.1 (hInvB0.2.2.1 f hf).1
                  have hkeys_c_recv : ∀ f ∈ [(coinsFile, keyToBytes32 rc)], IsKeygenFsKey (Arm64.normalizePath f.1) := by
                    intro f hf; rw [List.mem_singleton] at hf; subst hf; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
                  have hnbun_c_recv : NoBundleFiles [(coinsFile, keyToBytes32 rc)] := by
                    intro f hf a h; rw [List.mem_singleton] at hf; subst hf; simp [norm_coinsFile] at h
                  have hfs_recv : FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs iRecv₁))
                      (Arm64.Process.initFsState (cliProcessInputs iRecv₂)) :=
                    fsReadEquiv_of_dirReadEquiv_kg rfl (Or.inl rfl)
                      (fun f hf => by
                        simp only [iRecv₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, List.append_nil] at hf
                        exact (List.mem_append.mp hf).elim (isKeygenFsKey_encodeDir realPEParams stB0 f) (hkeys_c_recv f))
                      (fun f hf => by
                        simp only [iRecv₂, cliKeygenDirInputs, List.append_nil] at hf
                        exact (List.mem_append.mp hf).elim (hkeys_dirB0 f) (hkeys_c_recv f))
                      (fun _ => ⟨fun f hf a h => by
                          simp only [iRecv₁, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, List.append_nil] at hf
                          exact (List.mem_append.mp hf).elim (fun h1 => encodeDir_noBundle realPEParams stB0 f h1 a h)
                            (fun h2 => hnbun_c_recv f h2 a h),
                        fun f hf a h => by
                          simp only [iRecv₂, cliKeygenDirInputs, List.append_nil] at hf
                          exact (List.mem_append.mp hf).elim
                            (fun h1 => partyPaths_noBundle .B 0 (fun x hx => (hInvB0.2.2.1 x hx).1) f h1 a h)
                            (fun h2 => hnbun_c_recv f h2 a h)⟩)
                      (by
                        simp only [iRecv₁, iRecv₂, pqRecvInputs, cliKeygenDirInputs,
                          CryptoVerification.SignalSession.pqInputs, List.append_nil]
                        exact dirReadEquiv_append_right (isKeygenFsKey_encodeDir realPEParams stB0) hkeys_dirB0 hkeys_c_recv hInvB0.2.2.2)
                  rcases (hDirEq stB0 hInvB0.2.1).2.2.2.1 preMsg rc iRecv₂ hinner_lt
                      (fun _ _ h => by cases h)
                      hvalid_recv
                      (by simp [iRecv₂, pqRecvInputs, cliKeygenDirInputs,
                                CryptoVerification.SignalSession.pqInputs, stB0, hrB_party,
                                keygenPartyAddress, partyAddress])
                      rfl hfs_recv with ⟨oRecv, hrunRecv, hODRE_recv⟩ | ⟨_, hstRecv⟩
                  · right
                    intro hkemOk
                    obtain ⟨stB1, hRM⟩ := hRecvMod_of_kem (kyber_decaps_of_not_fails tB tInit hkemOk)
                    have hwire_not_gt : ¬ (wire.length > stdinCapBytes) := Nat.not_lt.mpr hwire_cap
                    simp only [show (wirePrekey :: preMsg.bytes) = wire from rfl, hwire_not_gt, ↓reduceIte, hRM] at hODRE_recv
                    cases oRecv with
                    | aborted => cases hODRE_recv
                    | exited cRecv outRecv fsRecv =>
                        obtain ⟨rfl, rfl, _, _⟩ := hODRE_recv
                        exact ⟨fsRecv, hrunRecv⟩
                  · exact Or.inl (cliReachesSampleNttStuck_imp_keygen hstRecv)
            · exact Or.inl (cliReachesSampleNttStuck_imp_keygen hstSend)
      · exact Or.inl (cliReachesSampleNttStuck_imp_keygen hstInit)
    · exact Or.inr (Or.inl hstB)
  · exact Or.inl hstA

/-! ## 5. Main theorem -/

/-- Whole-ELF functional correctness `CliPqxdhElfCorrect elf` implies the L4-decoupled
process-boundary well-behavedness and honest roundtrip property `CliProcessWellBehaved elf`. -/
theorem cliProcessWellBehaved_of_elfCorrect {elf : ElfImage} (hCorr : CliPqxdhElfCorrect elf) :
    CliProcessWellBehaved elf where
  keygenTotal := keygenTotal_of_elfCorrect hCorr
  gameTraceSilentAndTotal := gameTraceSilentAndTotal_of_elfCorrect hCorr
  honestRoundtrip := honestRoundtrip_of_elfCorrect hCorr

end Computational.Proofs.LibsignalCli.ProcessWellBehaved
