/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipRam
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.E2E.ComposedKeyIndHop
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA
import Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.SpecLemmas.FsFold
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.EvalDist.ProbabilityNotation

/-!
# Tier 2 Security-Game Advantage Proof for `Synthetic/Bug05` (`verify-mac-skip`)

Proves unconditionally (zero cryptographic hardness assumptions, zero `KyberNoiseGap` /
`MlKem.CorrectWith`) that `verifyMacSkipAdv 1` breaks `cliPqExpWithKeygen` on any runner
satisfying `MutantVerifyMacSkipTotalSpec` with distinguishing/forgery advantage
`≥ 1 - 27/64 - 3/2^250 = 37/64 - 3/2^250 > 1/4 = benchmarkEpsTarget`, and lifts this bound
to any ELF satisfying `MutantVerifyMacSkipSpec elf` and `BenchmarkSampleNttRare`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory OracleComp OracleSpec

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipGame

open Arm64 (FsEntry FsPath FsState MAX_LFS_FILESIZE hasDotDot hasLeadingSlash normalizePath)
open Arm64.Process (ElfImage initFsState)
open BugInjection.Computational
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipAdv
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipRam (verifyMacSkipAdv_admissible)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
open Computational.Proofs.GameHop.Advantage (evalDist_bind_mono_prob evalDist_bind_mono_prob_of_support)
open Computational.Proofs.GameHop.Rnd (evalDistEq_uniformSample_bind_of_bijective evalDistEq_uniformSample_prod)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (isCanonicalX25519_basepoint x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realPow8_of_isCanonicalX25519 realX25519_ec_coll_bound_ennreal)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (realScalarAdd_len realXeddsaSign_correct)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA (evalDistEq_vecU8_32_sampleScalar32 norm_baseKeysFile)
open Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun (cliPqWithKeygenAdvantage_le_add_badProb cliPqxdhExpFlaggedWithKeygen_agree)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSM.Proofs.Correctness (KeyPair_generate_publicKey dh_base_ne_zero encT_injective)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey KeyPair PublicKey SignalMessage djbType)
open CryptoGames.MLKEM (toByteVec)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet (clampScalar keyToBytesVec32 padOrTruncatePlain)
open CryptoGames.RFC7748 (x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.SM (GameState healedBy)
open CryptoGames.XEdDSA (realXeddsaPrims realXeddsaSignVec)
open CryptoVerification.E2E
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.LibsignalCli.Benchmark
open CryptoVerification.LibsignalCli.Entry (wfPq_step_r3)
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.LibsignalTripleRatchetRepr (utf8)
open CryptoVerification.RecordCodecs
open CryptoVerification.SignalSession
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (isCanonicalX25519_x25519)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (isCanonicalX25519 x25519PubFromSecretRef_toList)
open LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv (pqKeygenModel_inSpecDomain)
open MainSecurity (BitCodec)
open SignalPqxdh (DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndQuery KeyIndResponse KeyIndState
  PreKeyBundleInput PrincipalEntry SpkBundleEntry buildSecrets checkBundleProvenance encodeEC
  encodeKEM evalHkdfOrRo findHonestPrincipal isHonestUncorruptedPeer isKeyIndInitStillFresh
  isKeyIndSessionTestable keyIndInitCorruptionClause keyIndPartnerRandKey? koskBundleOk
  pqxdhKeyIndImpl resolveSigPk sampleDRKey96 sampleScalar32)

private abbrev Vec8 (n : Nat) := List.Vector (BitVec 8) n
private abbrev FList := List (String × Bytes)
private abbrev SBytes := SignalPqxdh.Bytes
private abbrev N0 := benchmarkSetup.N_send_no_opk
private abbrev wonB (ds : KeygenCliDriverState benchmarkSetup 1) (b : Bool) : Bool := keygenDriverSomeInstanceWon ds b
private abbrev kgAllP := cliKeygenAllPaths 8
private abbrev kgPathsA := cliKeygenPartyPaths .A 8

private theorem vec8_eq {n : Nat} {a b : Vec8 n} (h : a.toList = b.toList) : a = b :=
  List.Vector.eq a b h

private theorem vec8_ne_nil {n : Nat} (v : Vec8 (n + 1)) : v.toList ≠ [] := fun h => by
  have hv := v.toList_length; rw [h] at hv; cases hv

/-! ## 1. Fixed-`n = 8` Directory, `filesOf`, and `FsReadEquiv` Infrastructure -/

private theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
    String.toList_ofList, String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using
    congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

private theorem toString_digit_str {d : Nat} (hd : d < 10) (c : Char) (s : String)
    (hc : Nat.digitChar d = c) (hs : String.ofList [c] = s) : toString d = s := by
  rw [Nat.toString_eq_ofList_toDigits, Nat.toDigits_eq_ite (by decide), ite_eq_left hd, hc, hs]

private theorem toString_1 : toString (1 : Nat) = "1" :=
  toString_digit_str (by decide) '1' "1" (Nat.digitChar_eq_one.mpr rfl) (by decide)

private abbrev addrAText : String := "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"
private abbrev addrBText : String := "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"

private theorem partyAddress_A_text : (partyAddress .A).text = addrAText := by
  unfold partyAddress Address.text partyAddressName; rw [toString_1]; rfl
private theorem partyAddress_B_text : (partyAddress .B).text = addrBText := by
  unfold partyAddress Address.text partyAddressName; rw [toString_1]; rfl
private theorem keygenPartyAddress_A_text : (keygenPartyAddress .A).text = addrAText := partyAddress_A_text
private theorem sessionFile_B_eq : sessionFile (partyAddress .B) = "sessions/" ++ addrBText := by
  unfold sessionFile; rw [partyAddress_B_text]
private theorem signedPreKeyFile_1_eq : signedPreKeyFile 1#32 = "signed-pre-keys/1" := by
  unfold signedPreKeyFile; change "signed-pre-keys/" ++ toString (1 : Nat) = _; rw [toString_1]; rfl
private theorem lastResortKyberPreKeyFile_1_eq : lastResortKyberPreKeyFile 1#32 = "last-resort-kyber-pre-keys/1" := by
  unfold lastResortKyberPreKeyFile; change "last-resort-kyber-pre-keys/" ++ toString (1 : Nat) = _; rw [toString_1]; rfl
private theorem baseKeysFile_1_eq : baseKeysFile 1#32 = "last-resort-kyber-pre-keys/1.base-keys" := by
  unfold baseKeysFile; change "last-resort-kyber-pre-keys/" ++ toString (1 : Nat) ++ ".base-keys" = _; rw [toString_1]; rfl
private theorem publicSignedPreKeyFile_1_eq : publicSignedPreKeyFile 1#32 = "public/signed-pre-keys/1" := by
  unfold publicSignedPreKeyFile; change "public/signed-pre-keys/" ++ toString (1 : Nat) = _; rw [toString_1]; rfl
private theorem publicLastResortKyberPreKeyFile_1_eq :
    publicLastResortKyberPreKeyFile 1#32 = "public/last-resort-kyber-pre-keys/1" := by
  unfold publicLastResortKyberPreKeyFile; change "public/last-resort-kyber-pre-keys/" ++ toString (1 : Nat) = _; rw [toString_1]; rfl

private def digits18 : List String := ["1", "2", "3", "4", "5", "6", "7", "8"]
private def digits29 : List String := ["2", "3", "4", "5", "6", "7", "8", "9"]

private def otpkPaths8 : List String := digits18.map ("one-time-pre-keys/" ++ ·)
private def otKyberPaths8 : List String := digits29.map ("one-time-kyber-pre-keys/" ++ ·)
private def pubOtpkPaths8 : List String := digits18.map ("public/one-time-pre-keys/" ++ ·)
private def pubOtKyberPaths8 : List String := digits29.map ("public/one-time-kyber-pre-keys/" ++ ·)

private theorem map_range8_pref (pref : String) (off : Nat) (h : off = 1 ∨ off = 2) :
    (List.range 8).map (fun k => pref ++ toString (BitVec.ofNat 32 (k + off)).toNat) =
      (if off = 1 then digits18 else digits29).map (pref ++ ·) := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hd : ∀ (n : Nat) (c : Char) (s : String), n < 10 →
      Nat.digitChar n = c → String.ofList [c] = s →
      toString (BitVec.ofNat 32 n).toNat = s := fun n c s hn hc hs => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact toString_digit_str hn c s hc hs
  have d1 := hd 1 '1' "1" (by decide) (Nat.digitChar_eq_one.mpr rfl) (by decide)
  have d2 := hd 2 '2' "2" (by decide) (Nat.digitChar_eq_two.mpr rfl) (by decide)
  have d3 := hd 3 '3' "3" (by decide) (Nat.digitChar_eq_three.mpr rfl) (by decide)
  have d4 := hd 4 '4' "4" (by decide) (Nat.digitChar_eq_four.mpr rfl) (by decide)
  have d5 := hd 5 '5' "5" (by decide) (Nat.digitChar_eq_five.mpr rfl) (by decide)
  have d6 := hd 6 '6' "6" (by decide) (Nat.digitChar_eq_six.mpr rfl) (by decide)
  have d7 := hd 7 '7' "7" (by decide) (Nat.digitChar_eq_seven.mpr rfl) (by decide)
  have d8 := hd 8 '8' "8" (by decide) (Nat.digitChar_eq_eight.mpr rfl) (by decide)
  have d9 := hd 9 '9' "9" (by decide) (Nat.digitChar_eq_nine.mpr rfl) (by decide)
  rcases h with rfl | rfl
  · rw [hr]; simp only [digits18, ↓reduceIte, List.map_cons, List.map_nil, Nat.reduceAdd,
      d1, d2, d3, d4, d5, d6, d7, d8]
  · rw [hr]; simp only [digits29, show (2 = 1) = False by decide, ↓reduceIte, List.map_cons,
      List.map_nil, Nat.reduceAdd, d2, d3, d4, d5, d6, d7, d8, d9]

private theorem otpkPaths8_eq :
    (List.range 8).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) = otpkPaths8 :=
  map_range8_pref "one-time-pre-keys/" 1 (Or.inl rfl)

private theorem otKyberPaths8_eq :
    (List.range 8).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) =
      otKyberPaths8 :=
  map_range8_pref "one-time-kyber-pre-keys/" 2 (Or.inr rfl)

private theorem pubOtpkPaths8_eq :
    (List.range 8).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) =
      pubOtpkPaths8 :=
  map_range8_pref "public/one-time-pre-keys/" 1 (Or.inl rfl)

private theorem pubOtKyberPaths8_eq :
    (List.range 8).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) =
      pubOtKyberPaths8 :=
  map_range8_pref "public/one-time-kyber-pre-keys/" 2 (Or.inr rfl)

private def allPaths8Lit : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile,
   "signed-pre-keys/1", "last-resort-kyber-pre-keys/1",
   "last-resort-kyber-pre-keys/1.base-keys"] ++
  otpkPaths8 ++ otKyberPaths8 ++
  [publicIdentityKeyFile, publicRegistrationIdFile,
   "public/signed-pre-keys/1", "public/last-resort-kyber-pre-keys/1"] ++
  pubOtpkPaths8 ++ pubOtKyberPaths8

private def partyPathsA8Lit : List String :=
  [identityFile (partyAddressName .B), "sessions/" ++ addrBText] ++ allPaths8Lit

private theorem cliKeygenAllPaths_8_eq : kgAllP = allPaths8Lit := by
  unfold kgAllP cliKeygenAllPaths allPaths8Lit
  rw [signedPreKeyFile_1_eq, lastResortKyberPreKeyFile_1_eq, baseKeysFile_1_eq,
    otpkPaths8_eq, otKyberPaths8_eq, publicSignedPreKeyFile_1_eq,
    publicLastResortKyberPreKeyFile_1_eq, pubOtpkPaths8_eq, pubOtKyberPaths8_eq]

private theorem cliKeygenPartyPaths_A_8_eq : kgPathsA = partyPathsA8Lit := by
  unfold kgPathsA cliKeygenPartyPaths partyPathsA8Lit
  change [identityFile (partyAddressName .B), sessionFile (partyAddress .B)] ++ kgAllP = _
  rw [sessionFile_B_eq, cliKeygenAllPaths_8_eq]

private def vPaths8 : List String :=
  partyPathsA8Lit ++
  [identityFile (partyAddressName .A), "sessions/" ++ addrAText,
   bundleDir ++ "/identity-key", bundleDir ++ "/registration-id",
   bundleDir ++ "/signed-pre-key", bundleDir ++ "/kyber-pre-key",
   coinsFile]

private def vNorm8 : List FsPath :=
  vPaths8.map normalizePath

private theorem initFsState_files_entries (dirs : List String)
    (files : List (String × Bytes)) :
    (initFsState { dirs := dirs, files := files }).entries =
      (filesFold files (dirsFold dirs {})).entries := rfl

private theorem setFile_entries_eq (fs : FsState) (p : String) (v : Option FsEntry) :
    (fs.setFile p v).entries (normalizePath p) = v := by
  simp [FsState.setFile, FsState.setEntry]

private theorem setFile_entries_ne (fs : FsState) {p : String} {q : FsPath}
    (v : Option FsEntry) (hne : q ≠ normalizePath p) :
    (fs.setFile p v).entries q = fs.entries q := by
  simp [FsState.setFile, FsState.setEntry, hne]

private theorem foldl_setEntry_entries_ne (prefs : List FsPath)
    (v : Option FsEntry) (np : FsPath) (fs : FsState) (hnot : np ∉ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref v) fs).entries np = fs.entries np := by
  induction prefs generalizing fs with
  | nil => rfl
  | cons hd tl ih =>
      have hne : np ≠ hd := fun h => hnot (by simp [h])
      have htl : np ∉ tl := fun h => hnot (List.mem_cons_of_mem hd h)
      rw [List.foldl_cons, ih _ htl]
      simp [FsState.setEntry, hne]

private def vNorm8Lit : List FsPath :=
  [["identities", partyAddressName .B], ["sessions", addrBText],
   ["address"], ["identity-key-pair"], ["registration-id"],
   ["signed-pre-keys", "1"], ["last-resort-kyber-pre-keys", "1"],
   ["last-resort-kyber-pre-keys", "1.base-keys"]] ++
  digits18.map (["one-time-pre-keys", ·]) ++ digits29.map (["one-time-kyber-pre-keys", ·]) ++
  [["public", "identity-key"], ["public", "registration-id"],
   ["public", "signed-pre-keys", "1"], ["public", "last-resort-kyber-pre-keys", "1"]] ++
  digits18.map (["public", "one-time-pre-keys", ·]) ++ digits29.map (["public", "one-time-kyber-pre-keys", ·]) ++
  [["identities", partyAddressName .A], ["sessions", addrAText],
   ["bundle", "identity-key"], ["bundle", "registration-id"],
   ["bundle", "signed-pre-key"], ["bundle", "kyber-pre-key"], ["coins"]]

private theorem validNormPaths8_eq : vNorm8 = vNorm8Lit := by decide
private theorem validNormPaths8_nodup : vNorm8.Nodup := by rw [validNormPaths8_eq]; decide

private theorem validPaths8_all_checks :
    vPaths8.all (fun p => !hasLeadingSlash p && !hasDotDot p) = true ∧
    vNorm8Lit.all (fun np => !np.isEmpty && !(stdioPaths.map normalizePath).contains np) = true ∧
    vNorm8Lit.all (fun np => vNorm8Lit.all (fun nq =>
      !(FsPath.nonEmptyPrefixes nq).dropLast.contains np)) = true ∧
    vNorm8Lit.all (fun np => (FsPath.nonEmptyPrefixes np).dropLast.all (fun anc =>
      ((partyDirs ++ [bundleDir]).map normalizePath).contains anc)) = true ∧
    vNorm8Lit.all (fun np => np.head? == some "bundle" ||
      (FsPath.nonEmptyPrefixes np).dropLast.all (fun anc =>
        (partyDirs.map normalizePath).contains anc)) = true := by decide

private def isSomeDir : Option FsEntry → Bool
  | some .dir => true
  | _ => false

private theorem isSomeDir_eq_true {e : Option FsEntry} (h : isSomeDir e = true) :
    e = some .dir := by cases e with | none => cases h | some x => cases x with | dir => rfl | file _ => cases h

private theorem dirsFold_partyDirs_has_all_dirs :
    (partyDirs.map normalizePath).all (fun anc => isSomeDir ((dirsFold partyDirs {}).entries anc)) = true ∧
    ((partyDirs ++ [bundleDir]).map normalizePath).all (fun anc =>
      isSomeDir ((dirsFold (partyDirs ++ [bundleDir]) {}).entries anc)) = true := by decide

private def dirAllPrefixes (ds : List String) : List FsPath :=
  ds.flatMap fun d => (normalizePath d).nonEmptyPrefixes

private theorem dirsFold_entries_none (ds : List String) {np : FsPath}
    (hne : np.isEmpty = false) (hnot : np ∉ dirAllPrefixes ds) :
    (dirsFold ds {}).entries np = none := by
  have hgo : ∀ (l : List String) (fs : FsState),
      np ∉ dirAllPrefixes l → fs.entries np = none → (dirsFold l fs).entries np = none := fun l => by
    induction l with
    | nil => intro fs _ hfs; exact hfs
    | cons d tl ih =>
        intro fs hnot' hfs; unfold dirsFold at ih ⊢; rw [List.foldl_cons]
        refine ih _ (fun hm => hnot' (by unfold dirAllPrefixes at hm ⊢; simp [hm])) ?_
        rw [foldl_setEntry_entries_ne _ _ np fs (fun hm => hnot' (by unfold dirAllPrefixes; simp [hm]))]
        exact hfs
  exact hgo ds {} hnot (by change (if np.isEmpty then some FsEntry.dir else none) = none; simp [hne])

private theorem validNormPaths8_disj_bundleDirPrefs :
    vNorm8Lit.all (fun np => !(dirAllPrefixes (partyDirs ++ [bundleDir])).contains np) = true := by decide

private theorem v8_norm_mem {p : String} (hp : p ∈ vPaths8) :
    normalizePath p ∈ vNorm8Lit := validNormPaths8_eq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (heq : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (h.1 (List.mem_map.mpr ⟨b, hb', heq.symm⟩))
      · exact False.elim (h.1 (List.mem_map.mpr ⟨a, ha', heq⟩))
      · exact ih h.2 ha' hb'

private theorem validPaths8_norm_inj {p q : String} (hp : p ∈ vPaths8) (hq : q ∈ vPaths8)
    (h : normalizePath p = normalizePath q) : p = q := nodup_map_inj validNormPaths8_nodup hp hq h

private theorem validPaths8_not_empty {p : String} (hp : p ∈ vPaths8) :
    (normalizePath p).isEmpty = false := by
  have h := List.all_eq_true.mp validPaths8_all_checks.2.1 _ (v8_norm_mem hp)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

private theorem validPaths8_not_stdio {p : String} (hp : p ∈ vPaths8) :
    normalizePath p ∉ stdioPaths.map normalizePath := by
  have h := List.all_eq_true.mp validPaths8_all_checks.2.1 _ (v8_norm_mem hp)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; simpa [List.contains_eq_mem] using h.2

private theorem validPaths8_no_slash_dotdot {p : String} (hp : p ∈ vPaths8) :
    hasLeadingSlash p = false ∧ hasDotDot p = false := by
  simpa [Bool.and_eq_true] using List.all_eq_true.mp validPaths8_all_checks.1 p hp

private theorem validPaths8_not_anc {p q : String} (hp : p ∈ vPaths8) (hq : q ∈ vPaths8) :
    normalizePath p ∉ (FsPath.nonEmptyPrefixes (normalizePath q)).dropLast := by
  have h1 := List.all_eq_true.mp validPaths8_all_checks.2.2.1 _ (v8_norm_mem hp)
  simpa [List.contains_eq_mem] using List.all_eq_true.mp h1 _ (v8_norm_mem hq)

private theorem dirsFold_empty_entries_valid8 {ds : List String}
    (hds : ds = [] ∨ ds = partyDirs ∨ ds = partyDirs ++ [bundleDir])
    {p : String} (hp : p ∈ vPaths8) :
    (dirsFold ds {}).entries (normalizePath p) = none := by
  have hnot_all : normalizePath p ∉ dirAllPrefixes (partyDirs ++ [bundleDir]) := by
    have h := List.all_eq_true.mp validNormPaths8_disj_bundleDirPrefs _ (v8_norm_mem hp)
    simpa [List.contains_eq_mem] using h
  refine dirsFold_entries_none ds (validPaths8_not_empty hp) ?_
  rcases hds with rfl | rfl | rfl
  · simp [dirAllPrefixes]
  · intro hm; apply hnot_all; unfold dirAllPrefixes at hm ⊢; rw [List.flatMap_append]
    exact List.mem_append_left _ hm
  · exact hnot_all

private theorem filesFold_valid8_at_valid (fs0 : FsState) (files : FList)
    (hfiles : ∀ f ∈ files, f.1 ∈ vPaths8) {p : String} (hp : p ∈ vPaths8) :
    (filesFold files fs0).entries (normalizePath p) =
      match files.reverse.find? (fun e => e.1 == p) with
      | some e => some (.file e.2)
      | none => fs0.entries (normalizePath p) := by
  induction files generalizing fs0 with
  | nil => simp [filesFold]
  | cons hd tl ih =>
      rcases hd with ⟨hp0, bs0⟩
      have hhd : hp0 ∈ vPaths8 := hfiles (hp0, bs0) List.mem_cons_self
      unfold filesFold at ih ⊢
      rw [List.foldl_cons, ih _ (fun f hf => hfiles f (List.mem_cons_of_mem _ hf)),
        List.reverse_cons, List.find?_append]
      cases tl.reverse.find? (fun e => e.1 == p) with
      | some e => rfl
      | none =>
          simp only [List.find?_cons, List.find?_nil]
          by_cases heq : hp0 = p
          · subst heq; simp only [beq_self_eq_true, Option.none_or]; exact setFile_entries_eq _ hp0 _
          · simp only [beq_eq_false_iff_ne.mpr heq, Option.none_or]
            rw [setFile_entries_ne _ _ (fun h => heq (validPaths8_norm_inj hhd hp h.symm))]
            exact foldl_setEntry_entries_ne _ (some .dir) _ fs0 (validPaths8_not_anc hp hhd)

private theorem filesOf_at {files : FList}
    (hfiles : ∀ f ∈ files, f.1 ∈ vPaths8) {p : String} (hp : p ∈ vPaths8) :
    filesOf files p = (files.reverse.find? (fun e => e.1 == p)).map Prod.snd := by
  unfold filesOf fsView
  simp only [validPaths8_not_stdio hp, ↓reduceIte, FsState.files, FsState.getEntry,
    validPaths8_not_empty hp, Bool.false_eq_true]
  change (match (filesFold files (dirsFold [] {})).entries (normalizePath p) with
    | some (.file bs) => some bs | _ => none) = _
  rw [filesFold_valid8_at_valid _ files hfiles hp, dirsFold_empty_entries_valid8 (Or.inl rfl) hp]
  cases files.reverse.find? (fun e => e.1 == p) <;> rfl

private theorem filesOf_congr_norm (fl : FList) {p q : String}
    (h : normalizePath p = normalizePath q) : filesOf fl p = filesOf fl q := by
  unfold filesOf fsView; simp [FsState.files, FsState.getEntry, h]

private theorem fs_files_congr_norm (fs : FsState) {p q : String}
    (h : normalizePath p = normalizePath q) : fs.files p = fs.files q := by
  simp [FsState.files, FsState.getEntry, h]

private theorem reverse_find?_eq_some_of_nodup {files : FList} (hnd : (files.map Prod.fst).Nodup)
    {p : String} {bs : Bytes} (hmem : (p, bs) ∈ files) :
    files.reverse.find? (fun e => e.1 == p) = some (p, bs) := by
  have hrev_nd : (files.reverse.map Prod.fst).Nodup := by simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
  have hrev_mem : (p, bs) ∈ files.reverse := List.mem_reverse.mpr hmem
  generalize files.reverse = l at hrev_nd hrev_mem
  induction l with
  | nil => cases hrev_mem
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hrev_nd
      rcases List.mem_cons.mp hrev_mem with rfl | htl
      · simp
      · have hne : (hd.1 == p) = false := beq_eq_false_iff_ne.mpr fun h =>
          hrev_nd.1 (List.mem_map.mpr ⟨(p, bs), htl, h.symm⟩)
        simp only [List.find?_cons, hne]; exact ih hrev_nd.2 htl

private theorem reverse_find?_eq_none_of_not_mem {files : FList} {p : String} (hnot : p ∉ files.map Prod.fst) :
    files.reverse.find? (fun e => e.1 == p) = none :=
  List.find?_eq_none.mpr fun e he hbeq => hnot (List.mem_map.mpr ⟨e, List.mem_reverse.mp he, beq_iff_eq.mp hbeq⟩)

private theorem filesOf_mem_nodup {files : FList} (hfiles : ∀ f ∈ files, f.1 ∈ vPaths8)
    (hnd : (files.map Prod.fst).Nodup) {p : String} {bs : Bytes} (hmem : (p, bs) ∈ files) :
    filesOf files p = some bs := by
  rw [filesOf_at hfiles (hfiles (p, bs) hmem), reverse_find?_eq_some_of_nodup hnd hmem]; rfl

private theorem filesOf_none_not_mem {files : FList} (hfiles : ∀ f ∈ files, f.1 ∈ vPaths8)
    {p : String} (hp : p ∈ vPaths8) (hnot : p ∉ files.map Prod.fst) : filesOf files p = none := by
  rw [filesOf_at hfiles hp, reverse_find?_eq_none_of_not_mem hnot]; rfl

private theorem filesOf_valid8_mem_of_some {files : FList} (hfiles : ∀ f ∈ files, f.1 ∈ vPaths8)
    {p : String} {bs : Bytes} (hp : p ∈ vPaths8) (h : filesOf files p = some bs) :
    ∃ e ∈ files, e.1 = p ∧ e.2 = bs := by
  rw [filesOf_at hfiles hp] at h
  cases hfi : files.reverse.find? (fun e => e.1 == p) with
  | none => simp [hfi] at h
  | some e =>
      simp only [hfi, Option.map_some, Option.some.injEq] at h
      exact ⟨e, List.mem_reverse.mp (List.mem_of_find?_eq_some hfi),
        beq_iff_eq.mp (List.find?_some (p := fun e : String × Bytes => e.1 == p) hfi), h⟩

private theorem valid8_append {a b : FList} (ha : ∀ f ∈ a, f.1 ∈ vPaths8) (hb : ∀ f ∈ b, f.1 ∈ vPaths8) :
    ∀ f ∈ a ++ b, f.1 ∈ vPaths8 := fun f hf => (List.mem_append.mp hf).elim (ha f) (hb f)

private theorem filesOf_app_nodup {a b : FList} (ha : ∀ f ∈ a, f.1 ∈ vPaths8)
    (hb : ∀ f ∈ b, f.1 ∈ vPaths8) (hnd : (b.map Prod.fst).Nodup) {p : String} {bs : Bytes} (hmem : (p, bs) ∈ b) :
    filesOf (a ++ b) p = some bs := by
  rw [filesOf_at (valid8_append ha hb) (hb (p, bs) hmem),
    List.reverse_append, List.find?_append, reverse_find?_eq_some_of_nodup hnd hmem]; rfl

private theorem filesOf_app_mem {a b : FList} (ha : ∀ f ∈ a, f.1 ∈ vPaths8)
    (hb : ∀ f ∈ b, f.1 ∈ vPaths8) {p : String} (hp : p ∈ vPaths8) (hmem : p ∈ b.map Prod.fst) :
    filesOf (a ++ b) p = filesOf b p := by
  rw [filesOf_at (valid8_append ha hb) hp, filesOf_at hb hp,
    List.reverse_append, List.find?_append]
  cases hf : b.reverse.find? (fun e => e.1 == p) with
  | some _ => rfl
  | none =>
      rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
      exact absurd (beq_iff_eq.mpr heq) (List.find?_eq_none.mp hf e (List.mem_reverse.mpr he))

private theorem filesOf_app_not_mem {a b : FList} (ha : ∀ f ∈ a, f.1 ∈ vPaths8)
    (hb : ∀ f ∈ b, f.1 ∈ vPaths8) {p : String} (hp : p ∈ vPaths8) (hnot : p ∉ b.map Prod.fst) :
    filesOf (a ++ b) p = filesOf a p := by
  rw [filesOf_at (valid8_append ha hb) hp, filesOf_at ha hp,
    List.reverse_append, List.find?_append, reverse_find?_eq_none_of_not_mem hnot]; rfl

private theorem foldl_setEntry_dir_not_file (prefs : List FsPath) (np : FsPath)
    (fs : FsState) (h : ∀ bs, fs.entries np ≠ some (.file bs)) :
    ∀ bs, (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries np ≠ some (.file bs) := by
  induction prefs generalizing fs with
  | nil => exact h
  | cons _ _ ih =>
      refine fun bs => ih _ (fun bs' h' => ?_) bs
      simp only [FsState.setEntry] at h'; split_ifs at h'
      · cases h'
      · exact h bs' h'

private theorem foldl_setEntry_dir_eq (prefs : List FsPath) (fs : FsState) (q : FsPath)
    (h : ∀ pr ∈ prefs, fs.entries pr = some .dir) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries q = fs.entries q := by
  induction prefs generalizing fs with
  | nil => rfl
  | cons pr _ ih =>
      have ha_eq : ∀ x, (fs.setEntry pr (some .dir)).entries x = fs.entries x := fun x => by
        simp only [FsState.setEntry]; split_ifs with hx
        · rw [beq_iff_eq.mp hx, h pr List.mem_cons_self]
        · rfl
      rw [List.foldl_cons, ih _ (fun pr' hpr' => by rw [ha_eq]; exact h pr' (List.mem_cons_of_mem pr hpr')), ha_eq]

private theorem filesOf_not_norm {files : FList} (hfiles : ∀ f ∈ files, f.1 ∈ vPaths8)
    {p : String} (hnot : normalizePath p ∉ vNorm8) : filesOf files p = none := by
  unfold filesOf fsView
  by_cases hst : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hst]
  · simp only [hst, ↓reduceIte, FsState.files, FsState.getEntry]
    by_cases hemp : (normalizePath p).isEmpty = true
    · simp [hemp]
    · simp only [hemp]
      have hnf : ∀ (l : FList) (fs : FsState), (∀ f ∈ l, f.1 ∈ vPaths8) →
          (∀ bs, fs.entries (normalizePath p) ≠ some (.file bs)) →
          ∀ bs, (filesFold l fs).entries (normalizePath p) ≠ some (.file bs) := fun l => by
        induction l with
        | nil => exact fun _ _ hfs => hfs
        | cons hd tl ih =>
            intro fs hl hfs
            refine ih _ (fun f hf => hl f (List.mem_cons_of_mem _ hf)) fun bs hEq => ?_
            rw [setFile_entries_ne _ _ (fun h => hnot (List.mem_map.mpr ⟨hd.1, hl hd List.mem_cons_self, h.symm⟩))] at hEq
            exact foldl_setEntry_dir_not_file _ _ fs hfs bs hEq
      have h0 := hnf files (dirsFold [] {}) hfiles fun _ h => by
        change (if (normalizePath p).isEmpty then some FsEntry.dir else none) = _ at h; simp [hemp] at h
      change (match (filesFold files (dirsFold [] {})).entries (normalizePath p) with
        | some (.file bs) => some bs | _ => none) = none
      cases hent : (filesFold files (dirsFold [] {})).entries (normalizePath p) with
      | none => rfl
      | some e => cases e with | dir => rfl | file bs => exact (h0 bs hent).elim

private theorem kgLookup_rb {paths : List String} (hnd : paths.Nodup)
    (fs : String → Option Bytes) {p : String} (hp : p ∈ paths) :
    keygenDirLookup (cliKeygenReadBack paths fs) p = fs p := by
  unfold keygenDirLookup cliKeygenReadBack; rw [← List.filterMap_reverse]
  have hrev_nd := List.nodup_reverse.mpr hnd; have hrev_mem := List.mem_reverse.mpr hp
  generalize paths.reverse = l at hrev_nd hrev_mem
  induction l with
  | nil => cases hrev_mem
  | cons hd tl ih =>
      rw [List.nodup_cons] at hrev_nd
      rcases List.mem_cons.mp hrev_mem with rfl | htl
      · cases hfp : fs p with
        | none =>
            simp only [List.filterMap_cons, hfp, Option.map_none]
            rw [List.find?_eq_none.mpr fun e he hbeq => by
              rcases List.mem_filterMap.mp he with ⟨q, hq, hmap⟩
              cases hfq : fs q with
              | none => simp [hfq] at hmap
              | some _ => simp only [hfq, Option.map_some, Option.some.injEq] at hmap; subst hmap; exact hrev_nd.1 ((beq_iff_eq.mp hbeq) ▸ hq)]; rfl
        | some _ => simp only [List.filterMap_cons, hfp, Option.map_some, List.find?_cons, beq_self_eq_true]
      · have hne : hd ≠ p := fun h => hrev_nd.1 (h ▸ htl)
        cases hfh : fs hd with
        | none => simp only [List.filterMap_cons, hfh, Option.map_none]; exact ih hrev_nd.2 htl
        | some _ => simp only [List.filterMap_cons, hfh, Option.map_some, List.find?_cons, beq_eq_false_iff_ne.mpr hne]; exact ih hrev_nd.2 htl

private theorem readBack_mem_iff {paths : List String} {fs : String → Option Bytes} {f : String × Bytes} :
    f ∈ cliKeygenReadBack paths fs ↔ f.1 ∈ paths ∧ fs f.1 = some f.2 := by
  rw [cliKeygenReadBack, List.mem_filterMap]
  refine ⟨fun ⟨q, hq, hmap⟩ => ?_, fun ⟨hq, hfq⟩ => ⟨f.1, hq, by simp [hfq]⟩⟩
  cases hfq : fs q with
  | none => simp [hfq] at hmap
  | some _ => simp only [hfq, Option.map_some, Option.some.injEq] at hmap; subst hmap; exact ⟨hq, hfq⟩

private theorem readBack_valid8 {paths : List String} (hsub : ∀ q ∈ paths, q ∈ vPaths8) (fs : String → Option Bytes) :
    ∀ f ∈ cliKeygenReadBack paths fs, f.1 ∈ vPaths8 := fun f hf => hsub f.1 (readBack_mem_iff.mp hf).1

private theorem filesOf_readBack_valid8 {paths : List String} (hsub : ∀ q ∈ paths, q ∈ vPaths8)
    (hnd : paths.Nodup) (fs : String → Option Bytes) {p : String} (hp : p ∈ paths) :
    filesOf (cliKeygenReadBack paths fs) p = fs p := by
  rw [filesOf_at (readBack_valid8 hsub fs) (hsub p hp)]
  exact kgLookup_rb hnd fs hp

private theorem filesOf_readBack_valid8_not_mem {paths : List String} (hsub : ∀ q ∈ paths, q ∈ vPaths8)
    (fs : String → Option Bytes) {p : String} (hp : p ∈ vPaths8) (hnot : p ∉ paths) :
    filesOf (cliKeygenReadBack paths fs) p = none :=
  filesOf_none_not_mem (readBack_valid8 hsub fs) hp fun hmem =>
    let ⟨_, hf, hfp⟩ := List.mem_map.mp hmem; hnot (hfp ▸ (readBack_mem_iff.mp hf).1)

private theorem initFsState_valid8_files_at_valid {ds : List String}
    (hds : ds = partyDirs ∨ ds = partyDirs ++ [bundleDir]) {files : FList}
    (hfiles : ∀ f ∈ files, f.1 ∈ vPaths8) {p : String} (hp : p ∈ vPaths8) :
    (initFsState { dirs := ds, files := files }).files p = (filesOf files p).map FsEntry.file := by
  simp only [FsState.files, FsState.getEntry, validPaths8_not_empty hp, Bool.false_eq_true, ↓reduceIte]
  rw [initFsState_files_entries ds files, filesFold_valid8_at_valid _ files hfiles hp,
    dirsFold_empty_entries_valid8 (Or.inr hds) hp, filesOf_at hfiles hp]
  cases files.reverse.find? (fun e => e.1 == p) <;> rfl

private theorem validPaths8_no_dir_collision :
    vNorm8Lit.all (fun np => !((partyDirs ++ [bundleDir]).map normalizePath).contains np) = true := by decide

private theorem initFsState_valid8_files_outside {ds : List String}
    (hds : ds = partyDirs ∨ ds = partyDirs ++ [bundleDir]) {files : FList}
    (hfiles : ∀ f ∈ files, f.1 ∈ vPaths8)
    (hanc : ∀ f ∈ files, ∀ anc ∈ (FsPath.nonEmptyPrefixes (normalizePath f.1)).dropLast,
      anc ∈ ds.map normalizePath)
    {p : String} (hnot : normalizePath p ∉ vNorm8) :
    (initFsState { dirs := ds, files := files }).files p = (initFsState { dirs := ds, files := [] }).files p := by
  simp only [FsState.files, FsState.getEntry]
  by_cases hemp : (normalizePath p).isEmpty = true
  · simp [hemp]
  · simp only [hemp]; rw [initFsState_files_entries ds files, initFsState_files_entries ds []]
    have hdir_in_init : ∀ anc ∈ ds.map normalizePath, (dirsFold ds {}).entries anc = some .dir := fun anc ha => by
      rcases hds with rfl | rfl
      · exact isSomeDir_eq_true (List.all_eq_true.mp dirsFold_partyDirs_has_all_dirs.1 anc ha)
      · exact isSomeDir_eq_true (List.all_eq_true.mp dirsFold_partyDirs_has_all_dirs.2 anc ha)
    have hpres : ∀ (l : FList) (fs : FsState), (∀ f ∈ l, f.1 ∈ vPaths8) →
        (∀ f ∈ l, ∀ anc ∈ (FsPath.nonEmptyPrefixes (normalizePath f.1)).dropLast, anc ∈ ds.map normalizePath) →
        (∀ anc ∈ ds.map normalizePath, fs.entries anc = some .dir) →
        (filesFold l fs).entries (normalizePath p) = fs.entries (normalizePath p) := fun l => by
      induction l with
      | nil => exact fun _ _ _ _ => rfl
      | cons hd tl ih =>
          intro fs hl ha hfs_dir
          have hhd := hl hd List.mem_cons_self
          have hprefs := fun pr hpr => hfs_dir pr (ha hd List.mem_cons_self pr hpr)
          let fs1 : FsState :=
            (((FsPath.nonEmptyPrefixes (normalizePath hd.1)).dropLast).foldl
              (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile hd.1 (some (.file hd.2))
          have hadd_p : fs1.entries (normalizePath p) = fs.entries (normalizePath p) := by
            dsimp only [fs1]
            rw [setFile_entries_ne _ _ (fun h => hnot (List.mem_map.mpr ⟨hd.1, hhd, h.symm⟩)),
              foldl_setEntry_dir_eq _ fs _ hprefs]
          have hadd_dir : ∀ anc ∈ ds.map normalizePath, fs1.entries anc = some .dir := fun anc hanc_m => by
            have hne_anc : anc ≠ normalizePath hd.1 := fun heq => by
              have hq := List.all_eq_true.mp validPaths8_no_dir_collision _ (v8_norm_mem hhd)
              simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hq
              apply hq; rw [← heq]
              rcases hds with rfl | rfl
              · rw [List.map_append, List.mem_append]; exact Or.inl hanc_m
              · exact hanc_m
            dsimp only [fs1]; rw [setFile_entries_ne _ _ hne_anc, foldl_setEntry_dir_eq _ fs anc hprefs]
            exact hfs_dir anc hanc_m
          change (filesFold tl fs1).entries (normalizePath p) = _
          rw [ih fs1 (fun f hf => hl f (List.mem_cons_of_mem _ hf)) (fun f hf => ha f (List.mem_cons_of_mem _ hf)) hadd_dir, hadd_p]
    exact hpres files (dirsFold ds {}) hfiles hanc hdir_in_init

private theorem bk_not_norm_ne1 {idx : BitVec 32} (hne : idx ≠ 1#32) :
    normalizePath (baseKeysFile idx) ∉ vNorm8 := by
  intro hm; rw [norm_baseKeysFile, validNormPaths8_eq] at hm
  have hc := List.all_eq_true.mp (by decide : vNorm8Lit.all (fun p =>
    match p with | ["last-resort-kyber-pre-keys", s] => s == "1" || s == "1.base-keys" | _ => true) = true) _ hm
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with h1 | h2
  · have hl := congrArg String.length h1; rw [String.length_append] at hl
    have : ".base-keys".length = 10 := by decide
    have : "1".length = 1 := by decide
    omega
  · have hsub : (toString idx.toNat ++ ".base-keys").toList = ("1" ++ ".base-keys").toList := by
      simpa using congrArg String.toList h2
    simp only [String.toList_append, List.append_cancel_right_eq] at hsub
    exact hne (BitVec.eq_of_toNat_eq (by simpa using toString_nat_inj ((String.ext hsub).trans toString_1.symm)))

private theorem fsReadEquiv_of_dirReadEquiv_valid8 {i₁ i₂ : Inputs} (hdirs : i₁.dirs = i₂.dirs)
    (hds : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir])
    (hf1 : ∀ f ∈ i₁.files, f.1 ∈ vPaths8) (hf2 : ∀ f ∈ i₂.files, f.1 ∈ vPaths8)
    (hnb : i₁.dirs = partyDirs →
      (∀ f ∈ i₁.files, (normalizePath f.1).head? ≠ some "bundle") ∧
      (∀ f ∈ i₂.files, (normalizePath f.1).head? ≠ some "bundle"))
    (hdir : DirReadEquiv (filesOf i₁.files) (filesOf i₂.files)) :
    FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) := by
  have hanc_of : ∀ {fs : FList}, (∀ f ∈ fs, f.1 ∈ vPaths8) →
      (i₁.dirs = partyDirs → ∀ f ∈ fs, (normalizePath f.1).head? ≠ some "bundle") →
      ∀ f ∈ fs, ∀ anc ∈ (FsPath.nonEmptyPrefixes (normalizePath f.1)).dropLast,
        anc ∈ i₁.dirs.map normalizePath := fun hfs hnb' f hf anc hanc' => by
    rcases hds with hd1 | hd2
    · rw [hd1]
      have h1 := List.all_eq_true.mp validPaths8_all_checks.2.2.2.2 _ (v8_norm_mem (hfs f hf))
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with hbun | hok
      · exact False.elim (hnb' hd1 f hf hbun)
      · simpa [List.contains_eq_mem] using List.all_eq_true.mp hok anc hanc'
    · rw [hd2]
      simpa [List.contains_eq_mem] using List.all_eq_true.mp
        (List.all_eq_true.mp validPaths8_all_checks.2.2.2.1 _ (v8_norm_mem (hfs f hf))) anc hanc'
  have hanc1 := hanc_of hf1 (fun h => (hnb h).1)
  have hanc2 := hdirs ▸ hanc_of hf2 (fun h => (hnb h).2)
  have hds2 : i₂.dirs = partyDirs ∨ i₂.dirs = partyDirs ++ [bundleDir] := hdirs ▸ hds
  have hproc : ∀ (i : Inputs) (p : String), (initFsState (cliProcessInputs i)).files p =
      (initFsState { dirs := i.dirs, files := i.files }).files p := fun _ _ => rfl
  refine ⟨fun p hpub hbk => ?_, fun idx => ?_⟩
  · rw [hproc, hproc]
    by_cases hmem : normalizePath p ∈ vNorm8
    · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
      rw [fs_files_congr_norm _ hqp.symm, fs_files_congr_norm _ hqp.symm,
        initFsState_valid8_files_at_valid hds hf1 hq, initFsState_valid8_files_at_valid hds2 hf2 hq,
        hdir.1 q (by unfold isPublicPath at hpub ⊢; rwa [hqp]) (fun ⟨j, hj⟩ => hbk ⟨j, hqp.symm.trans hj⟩)]
    · rw [initFsState_valid8_files_outside hds hf1 hanc1 hmem, initFsState_valid8_files_outside hds2 hf2 hanc2 hmem, hdirs]
  · rw [hproc, hproc]
    by_cases hmem : normalizePath (baseKeysFile idx) ∈ vNorm8
    · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
      rw [fs_files_congr_norm _ hqp.symm, fs_files_congr_norm _ hqp.symm,
        initFsState_valid8_files_at_valid hds hf1 hq, initFsState_valid8_files_at_valid hds2 hf2 hq,
        filesOf_congr_norm _ hqp, filesOf_congr_norm _ hqp]
      have hgd := hdir.2 idx
      cases h1 : filesOf i₁.files (baseKeysFile idx) <;> cases h2 : filesOf i₂.files (baseKeysFile idx) <;> simp_all [Option.getD]
    · rw [initFsState_valid8_files_outside hds hf1 hanc1 hmem, initFsState_valid8_files_outside hds2 hf2 hanc2 hmem, hdirs]
      exact Or.inl rfl

private theorem dirReadEquiv_of_valid8 {fl₁ fl₂ : FList}
    (h1 : ∀ f ∈ fl₁, f.1 ∈ vPaths8) (h2 : ∀ f ∈ fl₂, f.1 ∈ vPaths8)
    (hvalid : ∀ q ∈ vPaths8, isPublicPath q = false → ¬ isBaseKeysPath q → filesOf fl₁ q = filesOf fl₂ q)
    (hbk1 : (filesOf fl₁ (baseKeysFile 1#32)).getD [] = (filesOf fl₂ (baseKeysFile 1#32)).getD []) :
    DirReadEquiv (filesOf fl₁) (filesOf fl₂) := by
  refine ⟨fun p hpub hbk => ?_, fun idx => ?_⟩
  · by_cases hmem : normalizePath p ∈ vNorm8
    · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
      rw [filesOf_congr_norm _ hqp.symm, filesOf_congr_norm _ hqp.symm]
      exact hvalid q hq (by unfold isPublicPath at hpub ⊢; rwa [hqp]) (fun ⟨j, hj⟩ => hbk ⟨j, hqp.symm.trans hj⟩)
    · rw [filesOf_not_norm h1 hmem, filesOf_not_norm h2 hmem]
  · by_cases h1eq : idx = 1#32
    · exact h1eq ▸ hbk1
    · have hnot := bk_not_norm_ne1 h1eq
      rw [filesOf_not_norm h1 hnot, filesOf_not_norm h2 hnot]

private theorem inputsFsValid_of_valid8 {i : Inputs}
    (hds : i.dirs = partyDirs ∨ i.dirs = partyDirs ++ [bundleDir])
    (hfiles : ∀ f ∈ i.files, f.1 ∈ vPaths8 ∧ f.2.length ≤ MAX_LFS_FILESIZE) : InputsFsValid i :=
  ⟨List.any_eq_false.mpr fun d hd => by
    have hd' : d ∈ partyDirs ++ [bundleDir] := hds.elim (fun h => List.mem_append_left _ (h ▸ hd)) (fun h => h ▸ hd)
    simpa using List.all_eq_true.mp (by decide : (partyDirs ++ [bundleDir]).all
      (fun d => !(hasLeadingSlash d || hasDotDot d)) = true) d hd',
   List.any_eq_false.mpr fun f hf => by
    obtain ⟨hL, hD⟩ := validPaths8_no_slash_dotdot (hfiles f hf).1; simp [hL, hD, (hfiles f hf).2]⟩

/-! ## 2. Fixed-`n = 8` `keygen` Readback, Bundle Size, and `init` Model Lemmas -/

private abbrev KeygenTape8 := Vec8 (cliKeygenTapeLen 8)

private noncomputable abbrev kgModel8 (t : KeygenTape8) : PqParty × KeygenPublicDir :=
  pqKeygenModel realPEParams realXeddsaSignVec .B 8 t

private noncomputable abbrev kgOut8 (t : KeygenTape8) : FList :=
  encodeKeygenOut realPEParams (kgModel8 t).1 (kgModel8 t).2 t.toList

private noncomputable abbrev kgDir8 (t : KeygenTape8) : FList :=
  cliKeygenReadBack kgAllP (filesOf (kgOut8 t))

private def kgOutPaths8 : List String :=
  [coinsFile, addressFile, identityKeyPairFile, registrationIdFile, "signed-pre-keys/1"] ++
  otpkPaths8 ++ otKyberPaths8 ++
  ["last-resort-kyber-pre-keys/1", publicIdentityKeyFile, publicRegistrationIdFile,
   "public/signed-pre-keys/1", "public/last-resort-kyber-pre-keys/1"] ++
  pubOtpkPaths8 ++ pubOtKyberPaths8

private def stA0Paths8 : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile,
   identityFile (partyAddressName .B), "signed-pre-keys/1"] ++
  otpkPaths8 ++ otKyberPaths8 ++
  ["last-resort-kyber-pre-keys/1", "last-resort-kyber-pre-keys/1.base-keys"]

private def stA1Paths8 : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile,
   identityFile (partyAddressName .B), "sessions/" ++ addrBText, "signed-pre-keys/1"] ++
  otpkPaths8 ++ otKyberPaths8 ++
  ["last-resort-kyber-pre-keys/1", "last-resort-kyber-pre-keys/1.base-keys"]

private def pqInitPaths8 : List String :=
  stA0Paths8 ++
  [bundleDir ++ "/identity-key", bundleDir ++ "/registration-id",
   bundleDir ++ "/signed-pre-key", bundleDir ++ "/kyber-pre-key", coinsFile]

private theorem kgOut8_map_fst (t : KeygenTape8) :
    (kgOut8 t).map Prod.fst = kgOutPaths8 := by
  unfold kgOut8 kgModel8 pqKeygenModel encodeKeygenOut encodeKeygenOutFor
    encodeDirForNoEmptyBaseKeys encodePublicDir kgOutPaths8
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.append_assoc, List.nil_append, List.cons_append, List.flatten_cons, List.flatten_nil,
    List.isEmpty_nil, ↓reduceIte]
  rw [signedPreKeyFile_1_eq, lastResortKyberPreKeyFile_1_eq, otpkPaths8_eq, otKyberPaths8_eq,
    publicSignedPreKeyFile_1_eq, publicLastResortKyberPreKeyFile_1_eq, pubOtpkPaths8_eq,
    pubOtKyberPaths8_eq]

private theorem kgOutPaths8_props :
    kgOutPaths8.Nodup ∧
    kgOutPaths8.all (fun p => vPaths8.contains p) = true ∧
    kgAllP.Nodup ∧
    kgAllP.all (fun p => vPaths8.contains p) = true ∧
    kgPathsA.Nodup ∧
    kgPathsA.all (fun p => vPaths8.contains p) = true := by
  rw [cliKeygenAllPaths_8_eq, cliKeygenPartyPaths_A_8_eq]
  decide

private theorem mem_all_of_map_fst {l : FList} {ps : List String} {P : String → Bool}
    (hm : l.map Prod.fst = ps) (hall : ps.all P = true) : ∀ f ∈ l, P f.1 = true := fun f hf =>
  List.all_eq_true.mp hall f.1 (hm ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)

private theorem kgOut8_valid (t : KeygenTape8) : ∀ f ∈ kgOut8 t, f.1 ∈ vPaths8 := fun f hf => by
  simpa [List.contains_eq_mem] using mem_all_of_map_fst (kgOut8_map_fst t) kgOutPaths8_props.2.1 f hf

private theorem kgOut8_nodup (t : KeygenTape8) : ((kgOut8 t).map Prod.fst).Nodup := by
  rw [kgOut8_map_fst t]; exact kgOutPaths8_props.1

private theorem kgLookup8 (t : KeygenTape8) {p : String} {bs : Bytes}
    (hp : p ∈ kgAllP) (hmem : (p, bs) ∈ kgOut8 t) : keygenDirLookup (kgDir8 t) p = some bs := by
  rw [kgLookup_rb kgOutPaths8_props.2.2.1 _ hp]
  exact filesOf_mem_nodup (kgOut8_valid t) (kgOut8_nodup t) hmem

private theorem keygenLe32ToBitVec32_le32 (v : BitVec 32) : keygenLe32ToBitVec32 (le32 v) = some v := by
  unfold le32 keygenLe32ToBitVec32; dsimp only; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]; have := v.isLt; omega

private theorem keygenLe32ToUInt32_le32_one : keygenLe32ToUInt32 (le32 1#32) = some 1 := by decide

private theorem proto_enc_consts :
    encodeKey 1 .varint = [0x08#8] ∧ encodeKey 1 .lengthDelimited = [0x0a#8] ∧
    encodeKey 2 .lengthDelimited = [0x12#8] ∧ encodeKey 3 .lengthDelimited = [0x1a#8] ∧
    encodeKey 4 .lengthDelimited = [0x22#8] ∧
    encodeVarint ((1#32 : BitVec 32).setWidth 64) = [0x01#8] ∧
    encodeVarint (BitVec.ofNat 64 32) = [0x20#8] ∧ encodeVarint (BitVec.ofNat 64 33) = [0x21#8] ∧
    encodeVarint (BitVec.ofNat 64 64) = [0x40#8] ∧
    encodeVarint (BitVec.ofNat 64 1569) = [0xa1#8, 0x0c#8] ∧
    encodeVarint (BitVec.ofNat 64 3169) = [0xe1#8, 0x18#8] := by decide

private theorem identityKeyPair_encode_form (pk sk : Vec8 32) :
    IdentityKeyPairStructure.encode ⟨djbKey pk, sk.toList⟩ =
      [0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8] ++ sk.toList := by
  have ⟨_, k1b, k2b, _, _, _, v32, v33, _, _, _⟩ := proto_enc_consts
  unfold IdentityKeyPairStructure.encode encodeProto3BytesField
  simp only [djbKey, reduceCtorEq, vec8_ne_nil sk, ↓reduceIte, encodeBytesField, List.length_cons,
    List.Vector.toList_length, k1b, k2b, v32, v33, List.append_assoc, List.cons_append, List.nil_append]

private theorem signedPreKeyRecord_encode_form (C : Crypto) (priv : Vec8 32) (sig : Vec8 64) :
    signedRecordBytes C 1#32 ⟨priv, sig, 0#64⟩ =
      [0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ (keyPairOf C priv).publicKey.bytes.toList ++
        [0x1a#8, 0x20#8] ++ priv.toList ++ [0x22#8, 0x40#8] ++ sig.toList := by
  have ⟨k1v, _, k2b, k3b, k4b, v1, v32, v33, v64, _, _⟩ := proto_enc_consts
  unfold signedRecordBytes SignedPreKeyRecordStructure.encode
    encodeProto3Uint32Field encodeProto3BytesField encodeProto3Fixed64Field
  simp only [djbKey, show (1#32 : BitVec 32) ≠ 0 by decide, show (0#64 : BitVec 64) = 0 from rfl,
    vec8_ne_nil priv, vec8_ne_nil sig, reduceCtorEq, ↓reduceIte, encodeUint32Field, encodeBytesField,
    List.length_cons, List.Vector.toList_length, k1v, k2b, k3b, k4b, v1, v32, v33, v64,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

private theorem kyberRecord_encode_form (pub : Vec8 1568) (sec : Vec8 3168) (sig : Vec8 64) :
    kyberRecordBytes 1#32 ⟨pub, sec, sig, 0#64⟩ =
      [0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ pub.toList ++
        [0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ sec.toList ++ [0x22#8, 0x40#8] ++ sig.toList := by
  have ⟨k1v, _, k2b, k3b, k4b, v1, _, _, v64, v1569, v3169⟩ := proto_enc_consts
  unfold kyberRecordBytes SignedPreKeyRecordStructure.encode
    encodeProto3Uint32Field encodeProto3BytesField encodeProto3Fixed64Field
  simp only [kyberKey, show (1#32 : BitVec 32) ≠ 0 by decide, show (0#64 : BitVec 64) = 0 from rfl,
    reduceCtorEq, vec8_ne_nil sig, ↓reduceIte, encodeUint32Field, encodeBytesField, List.length_cons,
    List.Vector.toList_length, k1v, k2b, k3b, k4b, v1, v64, v1569, v3169, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]

private noncomputable def kgIdPriv8 (t : KeygenTape8) : Vec8 32 := (kgModel8 t).1.me.idPriv
private noncomputable def idPub8 (t : KeygenTape8) : Vec8 32 := (keyPairOf realPEParams.C (kgIdPriv8 t)).publicKey.bytes
private noncomputable def kgRegId8 (t : KeygenTape8) : BitVec 32 := (kgModel8 t).1.me.regId
private noncomputable def kgSpkPriv8 (t : KeygenTape8) : Vec8 32 := clampScalar (toByteVec 32 ((t.toList.drop 36).take 32))
private noncomputable def kgSpkPubVec8 (t : KeygenTape8) : Vec8 32 := (keyPairOf realPEParams.C (kgSpkPriv8 t)).publicKey.bytes
private noncomputable def kgSpkSig8 (t : KeygenTape8) : Vec8 64 :=
  realXeddsaSignVec (kgIdPriv8 t) (djbKey (kgSpkPubVec8 t)) (toByteVec 64 ((t.toList.drop 68).take 64))
private noncomputable def kgKlrPubVec8 (t : KeygenTape8) : Vec8 1568 :=
  toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair (stride4Bytes64 t.toList 132).toList).1
private noncomputable def kgKlrSecVec8 (t : KeygenTape8) : Vec8 3168 :=
  toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair (stride4Bytes64 t.toList 132).toList).2
private noncomputable def kgKlrSig8 (t : KeygenTape8) : Vec8 64 :=
  realXeddsaSignVec (kgIdPriv8 t) (kyberKey (kgKlrPubVec8 t)) (toByteVec 64 ((t.toList.drop 388).take 64))

private noncomputable def kgBnd (t : KeygenTape8) : PreKeyBundleInput where
  ikB := toU8 (idPub8 t).toList
  spkId := 1
  spkB := toU8 (kgSpkPubVec8 t).toList
  spkSig := toU8 (kgSpkSig8 t).toList
  opkB? := none
  pqspkId := 1
  pqspkB := toU8 (kgKlrPubVec8 t).toList
  pqspkSig := toU8 (kgKlrSig8 t).toList

private noncomputable def kgFlds (t : KeygenTape8) : PreKeyBundleFields where
  regId := kgRegId8 t
  idPub := idPub8 t
  spkId := 1#32
  spkPub := kgSpkPubVec8 t
  spkSig := kgSpkSig8 t
  kpkId := 1#32
  kpkPub := kgKlrPubVec8 t
  kpkSig := kgKlrSig8 t
  opk := none

private theorem keygenDirLookup_pubId_kgDir8 (t : KeygenTape8) :
    keygenDirLookup (kgDir8 t) publicIdentityKeyFile = some (djbKey (idPub8 t)) :=
  kgLookup8 t (by rw [cliKeygenAllPaths_8_eq]; decide)
    (by unfold kgOut8 idPub8 kgIdPriv8 kgModel8 pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir; simp)

private theorem keygenDirLookup_pubReg_kgDir8 (t : KeygenTape8) :
    keygenDirLookup (kgDir8 t) publicRegistrationIdFile = some (le32 (kgRegId8 t)) :=
  kgLookup8 t (by rw [cliKeygenAllPaths_8_eq]; decide)
    (by unfold kgOut8 kgRegId8 kgModel8 pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir; simp)

private theorem keygenPubIdentityKey?_kgDir8 (t : KeygenTape8) :
    keygenPubIdentityKey? (kgDir8 t) = some (toU8 (idPub8 t).toList) := by
  unfold keygenPubIdentityKey?; rw [keygenDirLookup_pubId_kgDir8 t]; simp [djbKey]

private theorem keygenPubRegId?_kgDir8 (t : KeygenTape8) :
    keygenPubRegId? (kgDir8 t) = some (kgRegId8 t) := by
  unfold keygenPubRegId?; rw [keygenDirLookup_pubReg_kgDir8 t]; exact keygenLe32ToBitVec32_le32 _

private theorem kgModel8_klr_eq (t : KeygenTape8) :
    (kgModel8 t).1.kyberLastResort = [(1#32, ⟨kgKlrPubVec8 t, kgKlrSecVec8 t, kgKlrSig8 t, 0#64⟩, [])] ∧
    (kgModel8 t).2.lastResort = (1#32, kyberKey (kgKlrPubVec8 t), (kgKlrSig8 t).toList) := by
  have hid : kgIdPriv8 t = clampScalar (toByteVec 32 ((t.toList.drop 0).take 32)) := rfl
  unfold kgModel8 pqKeygenModel kgKlrSig8 kgKlrPubVec8 kgKlrSecVec8
  have htl : List.Vector.toList (n := keygenTapeLen 8) t = List.Vector.toList (n := cliKeygenTapeLen 8) t := rfl
  rw [hid, htl]; dsimp only
  generalize CryptoGames.MLKEM.kyber1024KeyPair (stride4Bytes64 (List.Vector.toList (n := cliKeygenTapeLen 8) t) 132).toList = kp
  rcases kp with ⟨_, _⟩; exact ⟨rfl, rfl⟩

private theorem keygenDirLookup_pubSpk_kgDir8 (t : KeygenTape8) :
    keygenDirLookup (kgDir8 t) (publicSignedPreKeyFile 1#32) =
      some (le32 1#32 ++ djbKey (kgSpkPubVec8 t) ++ (kgSpkSig8 t).toList) :=
  kgLookup8 t (by rw [cliKeygenAllPaths_8_eq, publicSignedPreKeyFile_1_eq]; decide)
    (by unfold kgOut8 encodeKeygenOut encodeKeygenOutFor encodePublicDir
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

private theorem keygenDirLookup_pubKlr_kgDir8 (t : KeygenTape8) :
    keygenDirLookup (kgDir8 t) (publicLastResortKyberPreKeyFile 1#32) =
      some (le32 1#32 ++ kyberKey (kgKlrPubVec8 t) ++ (kgKlrSig8 t).toList) :=
  kgLookup8 t (by rw [cliKeygenAllPaths_8_eq, publicLastResortKyberPreKeyFile_1_eq]; decide)
    (by unfold kgOut8 encodeKeygenOut encodeKeygenOutFor encodePublicDir; rw [(kgModel8_klr_eq t).2]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))

private theorem list_drop_append_exact {α : Type} {a b : List α} {m : Nat} (ha : a.length = m) :
    (a ++ b).drop m = b := by
  rw [List.drop_append_of_le_length (le_of_eq ha.symm), List.drop_of_length_le (le_of_eq ha), List.nil_append]

private theorem list_take_append_exact {α : Type} {a b : List α} {m : Nat} (ha : a.length = m) :
    (a ++ b).take m = a := by
  rw [List.take_append_of_le_length (le_of_eq ha.symm), List.take_of_length_le (le_of_eq ha)]

private theorem list_drop_take_append {α : Type} {a b c : List α} {m n : Nat}
    (ha : a.length = m) (hb : b.length = n) : ((a ++ b ++ c).drop m).take n = b := by
  rw [List.append_assoc, list_drop_append_exact ha, list_take_append_exact hb]

private theorem list_getElem?_append_at {α : Type} {a b : List α} {m k : Nat}
    (ha : a.length = m) : (a ++ b)[m + k]? = b[k]? := by
  rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left]

private theorem pubPreKey_parts {n : Nat} (tag : BitVec 8) (pk : Vec8 n) (sig : Vec8 64) :
    let bs := le32 1#32 ++ (tag :: pk.toList) ++ sig.toList
    bs.length = n + 69 ∧ bs[4]? = some tag ∧ bs.take 4 = le32 1#32 ∧
      (bs.drop 5).take n = pk.toList ∧ bs.drop (n + 5) = sig.toList := by
  intro bs
  have heq : bs = (le32 1#32 ++ [tag]) ++ pk.toList ++ sig.toList := by simp [bs, List.append_assoc]
  refine ⟨by simp [bs, le32],
    by rw [show bs = le32 1#32 ++ ((tag :: pk.toList) ++ sig.toList) from List.append_assoc ..]
       exact list_getElem?_append_at (k := 0) (show (le32 1#32).length = 4 from rfl),
    by rw [show bs = le32 1#32 ++ ((tag :: pk.toList) ++ sig.toList) from List.append_assoc ..]
       exact list_take_append_exact rfl,
    by rw [heq]; exact list_drop_take_append rfl pk.2,
    list_drop_append_exact (by simp [le32])⟩

private theorem keygenPubSignedPreKey?_kgDir8 (t : KeygenTape8) :
    keygenPubSignedPreKey? (kgDir8 t) = some (1, toU8 (kgSpkPubVec8 t).toList, toU8 (kgSpkSig8 t).toList) := by
  unfold keygenPubSignedPreKey?; rw [keygenDirLookup_pubSpk_kgDir8 t]
  have hp := pubPreKey_parts 0x05#8 (kgSpkPubVec8 t) (kgSpkSig8 t)
  simp only [Option.bind_eq_bind, Option.bind_some, djbKey, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, keygenLe32ToUInt32_le32_one]

private theorem keygenPubLastResortKyber?_kgDir8 (t : KeygenTape8) :
    keygenPubLastResortKyber? (kgDir8 t) = some (1, toU8 (kgKlrPubVec8 t).toList, toU8 (kgKlrSig8 t).toList) := by
  unfold keygenPubLastResortKyber?; rw [keygenDirLookup_pubKlr_kgDir8 t]
  have hp := pubPreKey_parts 0x08#8 (kgKlrPubVec8 t) (kgKlrSig8 t)
  simp only [Option.bind_eq_bind, Option.bind_some, kyberKey, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, keygenLe32ToUInt32_le32_one]

private theorem list_getElem?_append2 {α : Type} {a b c : List α} {m k : Nat} (ha : a.length = m) :
    (a ++ b ++ c)[m + k]? = (b ++ c)[k]? := by
  rw [List.append_assoc]; exact list_getElem?_append_at ha

private theorem keygenPrivIdentitySk?_kgDir8 (t : KeygenTape8) :
    keygenPrivIdentitySk? (kgDir8 t) = some (toU8 (kgIdPriv8 t).toList) := by
  have hlu : keygenDirLookup (kgDir8 t) identityKeyPairFile =
      some (IdentityKeyPairStructure.encode ⟨djbKey (idPub8 t), (kgIdPriv8 t).toList⟩) :=
    kgLookup8 t (by rw [cliKeygenAllPaths_8_eq]; decide)
      (by unfold kgOut8 idPub8 kgIdPriv8 kgModel8 pqKeygenModel encodeKeygenOut
            encodeKeygenOutFor encodeDirForNoEmptyBaseKeys; simp)
  unfold keygenPrivIdentitySk?; rw [hlu, identityKeyPair_encode_form]
  set pre := [0x0a#8, 0x21#8, 0x05#8] ++ (idPub8 t).toList
  set bs := pre ++ [0x12#8, 0x20#8] ++ (kgIdPriv8 t).toList
  have hpre : pre.length = 35 := by simp [pre]
  simp only [Option.bind_eq_bind, Option.bind_some, show bs.length = 69 by simp [bs, pre],
    show bs[0]? = some 0x0a#8 from rfl, show bs[1]? = some 0x21#8 from rfl,
    show bs[35]? = some 0x12#8 from list_getElem?_append2 (k := 0) hpre,
    show bs[36]? = some 0x20#8 from list_getElem?_append2 (k := 1) hpre,
    show (bs.drop 37).take 32 = (kgIdPriv8 t).toList by rw [show bs = (pre ++ [0x12#8, 0x20#8]) ++ (kgIdPriv8 t).toList from rfl, list_drop_append_exact (by simp [pre])]; simp,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem keygenPrivSignedPreKeySk?_kgDir8 (t : KeygenTape8) :
    keygenPrivSignedPreKeySk? (kgDir8 t) = some (toU8 (kgSpkPriv8 t).toList) := by
  have hlu : keygenDirLookup (kgDir8 t) (signedPreKeyFile 1#32) =
      some (signedRecordBytes realPEParams.C 1#32 ⟨kgSpkPriv8 t, kgSpkSig8 t, 0#64⟩) :=
    kgLookup8 t (by rw [cliKeygenAllPaths_8_eq, signedPreKeyFile_1_eq]; decide) (by
      unfold kgOut8 encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))))))
  unfold keygenPrivSignedPreKeySk?; rw [hlu, signedPreKeyRecord_encode_form]
  set pre := [0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ (keyPairOf realPEParams.C (kgSpkPriv8 t)).publicKey.bytes.toList
  set bs := pre ++ ([0x1a#8, 0x20#8] ++ (kgSpkPriv8 t).toList ++ ([0x22#8, 0x40#8] ++ (kgSpkSig8 t).toList))
  have hpre : pre.length = 37 := by simp [pre]
  rw [show pre ++ [0x1a#8, 0x20#8] ++ (kgSpkPriv8 t).toList ++ [0x22#8, 0x40#8] ++ (kgSpkSig8 t).toList = bs by simp [bs, List.append_assoc]]
  simp only [Option.bind_eq_bind, Option.bind_some, show bs.length = 137 by simp [bs, pre],
    show bs[0]? = some 0x08#8 from rfl, show bs[1]? = some 0x01#8 from rfl,
    show bs[37]? = some 0x1a#8 from list_getElem?_append_at (k := 0) hpre,
    show bs[38]? = some 0x20#8 from list_getElem?_append_at (k := 1) hpre,
    show (bs.drop 39).take 32 = (kgSpkPriv8 t).toList by
      rw [show bs = (pre ++ [0x1a#8, 0x20#8]) ++ (kgSpkPriv8 t).toList ++ ([0x22#8, 0x40#8] ++ (kgSpkSig8 t).toList) by simp [bs, List.append_assoc]]
      exact list_drop_take_append (by simp [pre]) (kgSpkPriv8 t).2,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem keygenPrivLastResortKyberSk?_kgDir8 (t : KeygenTape8) :
    keygenPrivLastResortKyberSk? (kgDir8 t) = some (toU8 (kgKlrSecVec8 t).toList) := by
  have hlu : keygenDirLookup (kgDir8 t) (lastResortKyberPreKeyFile 1#32) =
      some (kyberRecordBytes 1#32 ⟨kgKlrPubVec8 t, kgKlrSecVec8 t, kgKlrSig8 t, 0#64⟩) :=
    kgLookup8 t (by rw [cliKeygenAllPaths_8_eq, lastResortKyberPreKeyFile_1_eq]; decide) (by
      unfold kgOut8 encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ ?_))
      rw [(kgModel8_klr_eq t).1]; exact List.mem_cons_self ..)
  unfold keygenPrivLastResortKyberSk?; rw [hlu, kyberRecord_encode_form]
  set pre := [0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ (kgKlrPubVec8 t).toList
  set bs := pre ++ ([0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ (kgKlrSecVec8 t).toList ++ ([0x22#8, 0x40#8] ++ (kgKlrSig8 t).toList))
  have hpre : pre.length = 1574 := by simp [pre]
  rw [show pre ++ [0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ (kgKlrSecVec8 t).toList ++ [0x22#8, 0x40#8] ++ (kgKlrSig8 t).toList = bs by simp [bs, List.append_assoc]]
  simp only [Option.bind_eq_bind, Option.bind_some, show bs.length = 4812 by simp [bs, pre],
    show bs[0]? = some 0x08#8 from rfl, show bs[1]? = some 0x01#8 from rfl,
    show bs[1574]? = some 0x1a#8 from list_getElem?_append_at (k := 0) hpre,
    show bs[1575]? = some 0xe1#8 from list_getElem?_append_at (k := 1) hpre,
    show bs[1576]? = some 0x18#8 from list_getElem?_append_at (k := 2) hpre,
    show bs[1577]? = some 0x08#8 from list_getElem?_append_at (k := 3) hpre,
    show (bs.drop 1578).take 3168 = (kgKlrSecVec8 t).toList by
      rw [show bs = (pre ++ [0x1a#8, 0xe1#8, 0x18#8, 0x08#8]) ++ (kgKlrSecVec8 t).toList ++ ([0x22#8, 0x40#8] ++ (kgKlrSig8 t).toList) by simp [bs, List.append_assoc]]
      exact list_drop_take_append (by simp [pre]) (kgKlrSecVec8 t).2,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem copyPublicBundle_kgDir8_none (t : KeygenTape8) :
    copyPublicBundle (kgDir8 t) none = some ((publicBundleOf (kgFlds t)).files bundleDir) := by
  unfold copyPublicBundle publicBundleOf kgFlds PublicBundle.files
  rw [keygenDirLookup_pubId_kgDir8 t, keygenDirLookup_pubReg_kgDir8 t,
    keygenDirLookup_pubSpk_kgDir8 t, keygenDirLookup_pubKlr_kgDir8 t]; simp

private theorem enc_list_u8_len (bs : List UInt8) : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = _
      have hb : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
      simp [hb, ih]; omega

private theorem kgBundleInput8_encode_len_le (t : KeygenTape8) :
    (BitCodec.encode (kgBnd t)).length + 22 ≤ maxBundleRespBits := by
  change (BitCodec.encode (kgBnd t).ikB ++ BitCodec.encode (kgBnd t).spkId ++
    BitCodec.encode (kgBnd t).spkB ++ BitCodec.encode (kgBnd t).spkSig ++
    BitCodec.encode (kgBnd t).opkB? ++ BitCodec.encode (kgBnd t).pqspkId ++
    BitCodec.encode (kgBnd t).pqspkB ++ BitCodec.encode (kgBnd t).pqspkSig).length + 22 ≤
    maxBundleRespBits
  have h32 : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun x => by
    change (BitCodec.encode x.toBitVec).length = 32; simp [BitCodec.encode]
  simp only [List.length_append, enc_list_u8_len, h32,
    show (BitCodec.encode (none : Option (UInt32 × SBytes))).length = 1 from rfl,
    kgBnd, toU8, List.length_map, List.Vector.toList_length]; unfold maxBundleRespBits; omega

private noncomputable abbrev X0 : UnreachedPqxdhPrimitives :=
  realPEParamsWithKeygen.toUnreachedPrims realMathOracles

private noncomputable abbrev P0 : SignalPqxdh.Primitives :=
  modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen

private theorem ofU8_toU8_eq (bs : Bytes) : ofU8 (toU8 bs) = bs := by simp [ofU8, toU8, Function.comp_def]
private theorem toU8_ofU8_eq (bs : SBytes) : toU8 (ofU8 bs) = bs := by simp [toU8, ofU8, Function.comp_def]

private theorem u8Vec_toU8_eq {n : Nat} (v : Vec8 n) : u8Vec n (toU8 v.toList) = v :=
  vec8_eq (by change (ofU8 (toU8 v.toList) ++ List.replicate n 0#8).take n = v.toList
              rw [ofU8_toU8_eq, list_take_append_exact v.toList_length])

private theorem realXeddsaSign_length_64 (sk m rand : SBytes) : (realXeddsaSign sk m rand).length = 64 := by
  have hcomp : ∀ pt : VerifiedLibraries.Common.EdPoint, (realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (realXeddsaPrims.scalarAdd a b).length = 32 := realScalarAdd_len
  unfold realXeddsaSign CryptoGames.XEdDSA.realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem toU8_realXeddsaSignVec (sk : Vec8 32) (m : Bytes) (r : Vec8 64) :
    toU8 (realXeddsaSignVec sk m r).toList = realXeddsaSign (toU8 sk.toList) (toU8 m) (toU8 r.toList) := by
  unfold realXeddsaSignVec
  have hlen : (ofU8 (realXeddsaSign (toU8 sk.toList) (toU8 m) (toU8 r.toList))).length = 64 := by
    simpa [ofU8] using realXeddsaSign_length_64 (toU8 sk.toList) (toU8 m) (toU8 r.toList)
  change toU8 ((ofU8 (realXeddsaSign (toU8 sk.toList) (toU8 m) (toU8 r.toList)) ++ List.replicate 64 0#8).take 64) = _
  rw [list_take_append_exact hlen, toU8_ofU8_eq]

private theorem realPow8_keyPairOf (sk : Vec8 32) :
    realPow8 (toU8 (keyPairOf realPEParams.C sk).publicKey.bytes.toList) =
      toU8 (keyPairOf realPEParams.C sk).publicKey.bytes.toList := by
  refine realPow8_of_isCanonicalX25519 ?_
  rw [ofU8_toU8_eq]
  change isCanonicalX25519
    (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef (clampScalar sk)).toList = true
  rw [x25519PubFromSecretRef_toList]; exact isCanonicalX25519_x25519 isCanonicalX25519_basepoint

private theorem realPow8_kgIdPub8 (t : KeygenTape8) :
    realPow8 (toU8 (idPub8 t).toList) = toU8 (idPub8 t).toList := realPow8_keyPairOf _

private theorem P0_pow8_eq (pk : SBytes) : P0.pow8 pk = realPow8 pk := rfl

private theorem P0_sigVerify_kg_gen (t : KeygenTape8) (m : Bytes) (r : Vec8 64) :
    P0.sigVerify (toU8 (idPub8 t).toList) (toU8 m) (toU8 (realXeddsaSignVec (kgIdPriv8 t) m r).toList) = true := by
  have h := realXeddsaSign_correct realPEParamsWithKeygen.kemKeyGen (toU8 (kgIdPriv8 t).toList) (toU8 m) (toU8 r.toList)
  have hpk : (realUnreachedPrims realPEParamsWithKeygen.kemKeyGen).sigPkGen (toU8 (kgIdPriv8 t).toList) =
      toU8 (idPub8 t).toList := by
    change toU8 (realPEParams.C.pubKey (clampScalar (u8Vec 32 (toU8 (kgIdPriv8 t).toList)))).toList =
      toU8 (realPEParams.C.pubKey (clampScalar (kgIdPriv8 t))).toList
    rw [u8Vec_toU8_eq]
  rw [hpk, ← toU8_realXeddsaSignVec] at h; exact h

private theorem P0_sigVerify_kgSpk (t : KeygenTape8) :
    P0.sigVerify (toU8 (idPub8 t).toList) (encodeEC (toU8 (kgSpkPubVec8 t).toList))
      (toU8 (kgSpkSig8 t).toList) = true := by
  rw [show encodeEC (toU8 (kgSpkPubVec8 t).toList) = toU8 (djbKey (kgSpkPubVec8 t)) by
    unfold encodeEC djbKey toU8; rfl]
  exact P0_sigVerify_kg_gen t (djbKey (kgSpkPubVec8 t)) (toByteVec 64 ((t.toList.drop 68).take 64))

private theorem P0_sigVerify_kgKlr (t : KeygenTape8) :
    P0.sigVerify (toU8 (idPub8 t).toList) (encodeKEM (toU8 (kgKlrPubVec8 t).toList))
      (toU8 (kgKlrSig8 t).toList) = true := by
  rw [show encodeKEM (toU8 (kgKlrPubVec8 t).toList) = toU8 (kyberKey (kgKlrPubVec8 t)) by
    unfold encodeKEM kyberKey toU8; rfl]
  exact P0_sigVerify_kg_gen t (kyberKey (kgKlrPubVec8 t)) (toByteVec 64 ((t.toList.drop 388).take 64))

private theorem P0_kemEncaps_of_len (pk coins : SBytes) (h : pk.length = SignalPqxdh.kyberPkLen) :
    P0.kemEncaps pk coins =
      some (vecU8 (realPEParams.Q.encaps (u8Vec 1568 pk) (u8Vec 32 coins)).2,
            vecU8 (realPEParams.Q.encaps (u8Vec 1568 pk) (u8Vec 32 coins)).1) := by
  change (if pk.length == SignalPqxdh.kyberPkLen then _ else none) = _; rw [h, beq_self_eq_true]; rfl

private theorem P0_kemEncaps_kgKlr (t : KeygenTape8) (coins : SBytes) :
    P0.kemEncaps (toU8 (kgKlrPubVec8 t).toList) coins =
      some (vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 t) (u8Vec 32 coins)).2,
            vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 t) (u8Vec 32 coins)).1) := by
  rw [P0_kemEncaps_of_len _ _ (by simp [toU8, SignalPqxdh.kyberPkLen]), u8Vec_toU8_eq]

private theorem realCrypto_x25519_ne_zero (a b : Vec8 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠ List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := bytesToKey32 (clampScalar a).toList; let kB := bytesToKey32 b.toList
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) = (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (keyToBytesVec32 kB))⟩ : PublicKey) = _ at h1
    rw [show keyToBytesVec32 kB = b from vec8_eq (keyToBytes32_bytesToKey32 b.toList b.2)] at h1
    exact congrArg PublicKey.bytes h1
  have hvec32 : ∀ v : Vec8 32, CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := fun v =>
    vec8_eq (List.ext_getElem (by simp [CryptoGames.Ratchet.LibsignalInst.vec32])
      fun _ _ _ => by simp [CryptoGames.Ratchet.LibsignalInst.vec32])
  have hdh : realPEParams.C.X (clampScalar a) (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      rw [keyToBytes32_bytesToKey32 (clampScalar a).toList (clampScalar a).2]; exact hvec32 _
    have hkb : CryptoGames.Ratchet.LibsignalInst.vec32 (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    exact vec8_eq (by rw [← hka, ← hkb, hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)]; rfl)
  rw [hpub, hdh] at heq
  have hpk : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT (0 : CryptoGames.RFC7748.X25519Pt) := by
    change x25519EncT _ = ⟨List.Vector.replicate 32 0#8⟩
    cases hp : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))
    rw [hp] at heq; exact congrArg PublicKey.mk heq
  have h0 := encT_injective hX hpk
  rw [← x25519Dh_zero kA] at h0; exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

private noncomputable def stA0Of (tA tB : KeygenTape8) : PqParty :=
  { (kgModel8 tA).1 with party := .A, peerId := some ⟨⟨idPub8 tB⟩⟩ }

private theorem byteArray_loop_len (bs : ByteArray) (i : Nat) (acc : List UInt8) (hi : i ≤ bs.size) :
    (ByteArray.toList.loop bs i acc).length = acc.length + (bs.size - i) := by
  unfold ByteArray.toList.loop; split
  · rw [byteArray_loop_len bs (i + 1) _ (by omega)]; simp; omega
  · simp; omega
termination_by bs.size - i
decreasing_by have : i < bs.size := ‹_›; omega

private theorem utf8_addrAText_len : (utf8 addrAText).length = 38 := by
  unfold utf8 ByteArray.toList
  rw [List.length_map, byteArray_loop_len _ 0 [] (Nat.zero_le _), String.toUTF8_eq_toByteArray, String.size_toByteArray]
  have : addrAText.utf8ByteSize = 38 := by decide
  simp [this]

private theorem stA0Of_inSpecDomain (tA tB : KeygenTape8) : PqxdhPartyInSpecDomain realPEParams (stA0Of tA tB) := by
  have hwf := pqKeygenModel_inSpecDomain realPEParams realXeddsaSignVec .B 8 (by decide) tA
  refine ⟨(fun _ _ hs => by cases hs), fun f hf => ?_, hwf.2.2⟩
  unfold encodeDir at hf
  simp only [stA0Of, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl
    · have hl : (textBytes (partyAddress .A).text).length = 38 := by rw [partyAddress_A_text]; exact utf8_addrAText_len
      exact ⟨by rw [hl]; omega, fun _ => by rw [hl]; unfold fileCapBytes; omega⟩
    · exact hwf.2.1 _ (by unfold encodeDir; simp)
    · exact hwf.2.1 _ (by unfold encodeDir; simp)
  · subst h2
    have hl : (IdentityKey.serialize ⟨⟨idPub8 tB⟩⟩).length = 33 := by simp [IdentityKey.serialize, PublicKey.serialize]
    exact ⟨by rw [hl]; omega, fun _ => by rw [hl]; unfold fileCapBytes; omega⟩
  · have : (kgModel8 tA).1.session = none := rfl; simp [this] at h3
  · exact hwf.2.1 _ (by unfold encodeDir; simp [h4])
  · exact hwf.2.1 _ (by unfold encodeDir; simp [h5])
  · exact hwf.2.1 _ (by unfold encodeDir; simp [h6])
  · exact hwf.2.1 _ (by unfold encodeDir; simp [h7])

private theorem initiateKeys_eq_some_of (inp : SignalPqxdh.InitiateKeysInput)
    (htrust : inp.trustedPeer = true)
    (h4 : P0.sigVerify inp.bundle.ikB (encodeEC inp.bundle.spkB) inp.bundle.spkSig = true)
    (h5 : P0.sigVerify inp.bundle.ikB (encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true)
    {ss ct : SBytes} (hkem : P0.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, ct))
    (hdh1 : P0.x25519 inp.ikASk inp.bundle.spkB ≠ List.replicate 32 0)
    (hdh2 : P0.x25519 inp.ekASk inp.bundle.ikB ≠ List.replicate 32 0)
    (hdh3 : P0.x25519 inp.ekASk inp.bundle.spkB ≠ List.replicate 32 0)
    (hdho : SignalPqxdh.dhOptNonZero (inp.bundle.opkB?.map fun (_, opk) => P0.x25519 inp.ekASk opk) = true) :
    ∃ dk hdr, SignalPqxdh.Model.initiateKeys P0 inp = some (dk, hdr) := by
  have hbne : ∀ a b : SBytes, a ≠ b → (a != b) = true := fun a b h => by
    change (!(a == b)) = true; rw [beq_eq_false_iff_ne.mpr h]; rfl
  unfold SignalPqxdh.Model.initiateKeys
  simp only [htrust, h4, h5, hkem, hbne _ _ hdh1, hbne _ _ hdh2, hbne _ _ hdh3, hdho, guard, ↓reduceIte, Bind.bind, Option.bind]
  exact ⟨_, _, rfl⟩

private theorem initiateKeys_kg8_eq_some (tA tB : KeygenTape8) (t_init : Vec8 160) (t_dr : Vec8 32) :
    ∃ dk hdr, SignalPqxdh.Model.initiateKeys P0
      (initiateInput realPEParams (stA0Of tA tB).me (kgFlds tB) (appendInitiateTape t_init t_dr)) = some (dk, hdr) := by
  have hne0 : ∀ a b : SBytes, P0.x25519 a (P0.x25519Base b) ≠ List.replicate 32 (0 : UInt8) := fun a b hzero => by
    apply realCrypto_x25519_ne_zero (u8Vec 32 a) (u8Vec 32 b); apply List.Vector.eq
    have hof := congrArg ofU8 hzero
    change ofU8 (toU8 (realPEParams.C.X (clampScalar (u8Vec 32 a)) (realPEParams.C.pubKey (clampScalar (u8Vec 32 b)))).toList) =
      ofU8 (List.replicate 32 (0 : UInt8)) at hof
    rw [ofU8_toU8_eq] at hof; simpa [ofU8, List.Vector.replicate] using hof
  have hbase : ∀ v : Vec8 32, toU8 (keyPairOf realPEParams.C v).publicKey.bytes.toList = P0.x25519Base (toU8 v.toList) := fun v => by
    change toU8 (realPEParams.C.pubKey (clampScalar v)).toList =
      toU8 (realPEParams.C.pubKey (clampScalar (u8Vec 32 (toU8 v.toList)))).toList
    rw [u8Vec_toU8_eq]
  let inp := initiateInput realPEParams (stA0Of tA tB).me (kgFlds tB) (appendInitiateTape t_init t_dr)
  refine initiateKeys_eq_some_of inp rfl
    (by dsimp only [inp, initiateInput, kgFlds, stA0Of, idPub8, kgIdPriv8]; exact P0_sigVerify_kgSpk tB)
    (by dsimp only [inp, initiateInput, kgFlds, stA0Of, idPub8, kgIdPriv8]; exact P0_sigVerify_kgKlr tB)
    (by dsimp only [inp, initiateInput, kgFlds]; exact P0_kemEncaps_kgKlr tB _) ?_ ?_ ?_ rfl
  · change P0.x25519 _ (toU8 (kgSpkPubVec8 tB).toList) ≠ _; rw [kgSpkPubVec8, hbase]; exact hne0 _ _
  · change P0.x25519 _ (toU8 (idPub8 tB).toList) ≠ _; rw [idPub8, hbase]; exact hne0 _ _
  · change P0.x25519 _ (toU8 (kgSpkPubVec8 tB).toList) ≠ _; rw [kgSpkPubVec8, hbase]; exact hne0 _ _

private theorem stA0Of_init_model_of_state (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen)
    {x : RecordExtras} {g : GhostState Bytes}
    (hinitS : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgFlds tB) t = some (x, g)) :
    pqInitModel X0 realPEParams (stA0Of tA tB) (kgFlds tB) t =
      some (some ({ stA0Of tA tB with session := some (x, g) }, [])) := by
  have htrust : (stA0Of tA tB).trusts ⟨⟨(kgFlds tB).idPub⟩⟩ = true := by simp [PqParty.trusts, stA0Of, kgFlds]
  unfold pqInitModel; rw [htrust, show (stA0Of tA tB).party = .A from rfl, hinitS]; rfl

private theorem pqInitModel_kg8_eq_some (tA tB : KeygenTape8) (t_init : Vec8 160) (t_dr : Vec8 32) :
    ∃ x g,
      initiateState X0 realPEParams .A (stA0Of tA tB).me (kgFlds tB) (appendInitiateTape t_init t_dr) = some (x, g) ∧
      pqInitModel X0 realPEParams (stA0Of tA tB) (kgFlds tB) (appendInitiateTape t_init t_dr) =
        some (some ({ stA0Of tA tB with session := some (x, g) }, [])) := by
  obtain ⟨dk, hdr, hIK⟩ := initiateKeys_kg8_eq_some tA tB t_init t_dr
  let spkCoins : BitVec 256 := bytesToKey32 (kgSpkPriv8 tB).toList
  have hspk : (⟨(kgFlds tB).spkPub⟩ : PublicKey) = (KeyPair.generate realPEParams.C spkCoins).publicKey := by
    unfold KeyPair.generate; dsimp only [kgFlds, kgSpkPubVec8, keyPairOf]
    rw [show keyToBytesVec32 spkCoins = kgSpkPriv8 tB from
      vec8_eq (keyToBytes32_bytesToKey32 (kgSpkPriv8 tB).toList (kgSpkPriv8 tB).2)]
  have hinit := initiateState_of_initiateKeys_eq_some X0 realPEParams (stA0Of tA tB).me (kgFlds tB)
    (appendInitiateTape t_init t_dr) dk hdr spkCoins hIK hspk realCrypto_x25519_ne_zero
  rcases hinit_eq : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgFlds tB)
      (appendInitiateTape t_init t_dr) with _ | ⟨x0, g0⟩
  · simp [hinit_eq] at hinit
  · exact ⟨x0, g0, rfl, stA0Of_init_model_of_state tA tB _ hinit_eq⟩

private noncomputable def dirAInitOf (tA tB : KeygenTape8) : FList :=
  (kgDir8 tA).filter (·.1 != addressFile) ++
    [(addressFile, utf8 (keygenPartyAddress .A).text), (identityFile (partyAddressName .B), djbKey (idPub8 tB))]

private noncomputable abbrev pqInitInp8 (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) : Inputs :=
  pqInitInputs realPEParams (stA0Of tA tB) (kgFlds tB) t

private noncomputable abbrev cliInitInp8 (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) : Inputs :=
  cliKeygenInitInp (dirAInitOf tA tB) ((publicBundleOf (kgFlds tB)).files bundleDir) t

private noncomputable abbrev initOutcomeEquiv (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) (o₂ : Outcome) : Prop :=
  OutcomeDirReadEquiv (filesOf (pqInitInp8 tA tB t).files) (filesOf (cliInitInp8 tA tB t).files)
    (pqxdhExpectedOutcome realPEParams (pqInitInp8 tA tB t)
      (pqInitModel X0 realPEParams (stA0Of tA tB) (kgFlds tB) t)) o₂

private noncomputable abbrev cliRecvInp8 (fsInit : String → Option Bytes) (rc : BitVec 256) (c : Bytes) : Inputs :=
  cliKeygenDirInputs (cliKeygenReadBack kgPathsA fsInit)
    (.recv (keygenPartyAddress .B)) [] (keyToBytes32 rc) c

private theorem encodeDir_stA0Of_map_fst (tA tB : KeygenTape8) :
    (encodeDir realPEParams (stA0Of tA tB)).map Prod.fst = stA0Paths8 := by
  unfold encodeDir stA0Of kgModel8 pqKeygenModel stA0Paths8
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.append_assoc, List.nil_append, List.cons_append, List.flatten_cons, List.flatten_nil]
  rw [signedPreKeyFile_1_eq, lastResortKyberPreKeyFile_1_eq, baseKeysFile_1_eq, otpkPaths8_eq, otKyberPaths8_eq]; rfl

private theorem encodeDir_stA0Of_nodup (tA tB : KeygenTape8) :
    ((encodeDir realPEParams (stA0Of tA tB)).map Prod.fst).Nodup := by rw [encodeDir_stA0Of_map_fst]; decide

private theorem encodeDir_stA1_map_fst (tA tB : KeygenTape8) (x : RecordExtras) (g : GhostState Bytes) :
    (encodeDir realPEParams { stA0Of tA tB with session := some (x, g) }).map Prod.fst = stA1Paths8 := by
  unfold encodeDir stA0Of kgModel8 pqKeygenModel stA1Paths8
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.append_assoc, List.nil_append, List.cons_append, List.flatten_cons, List.flatten_nil]
  rw [show Party.A.other = .B from rfl, sessionFile_B_eq, signedPreKeyFile_1_eq, lastResortKyberPreKeyFile_1_eq,
    baseKeysFile_1_eq, otpkPaths8_eq, otKyberPaths8_eq]

private theorem encodeDir_stA1_nodup (tA tB : KeygenTape8) (x : RecordExtras) (g : GhostState Bytes) :
    ((encodeDir realPEParams { stA0Of tA tB with session := some (x, g) }).map Prod.fst).Nodup := by
  rw [encodeDir_stA1_map_fst]; decide

private theorem pqInitInputs_nodup (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) :
    ((pqInitInp8 tA tB t).files.map Prod.fst).Nodup := by
  have hm : (pqInitInp8 tA tB t).files.map Prod.fst = pqInitPaths8 := by
    unfold pqInitInp8 pqInitInputs pqInputs publicBundleOf kgFlds PublicBundle.files pqInitPaths8
    dsimp only [Option.map_none]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil, List.append_assoc]
    rw [encodeDir_stA0Of_map_fst]; rfl
  rw [hm]; decide

private theorem bk1_in_v8 : baseKeysFile 1#32 ∈ vPaths8 := by rw [baseKeysFile_1_eq]; decide
private theorem bk1_in_pA8 : baseKeysFile 1#32 ∈ kgPathsA := by
  rw [baseKeysFile_1_eq, cliKeygenPartyPaths_A_8_eq]; decide

private theorem encodeDir_stA0Of_paths_valid (tA tB : KeygenTape8) :
    ∀ f ∈ encodeDir realPEParams (stA0Of tA tB), f.1 ∈ vPaths8 ∧ (normalizePath f.1).head? ≠ some "bundle" := fun f hf => by
  simpa [List.contains_eq_mem, beq_eq_false_iff_ne] using mem_all_of_map_fst (encodeDir_stA0Of_map_fst tA tB)
    (by decide : stA0Paths8.all (fun p => vPaths8.contains p && !((normalizePath p).head? == some "bundle")) = true) f hf

private theorem encodeDir_stA1_paths_valid (tA tB : KeygenTape8) (x : RecordExtras) (g : GhostState Bytes) :
    ∀ f ∈ encodeDir realPEParams { stA0Of tA tB with session := some (x, g) },
      f.1 ∈ vPaths8 ∧ (normalizePath f.1).head? ≠ some "bundle" := fun f hf => by
  simpa [List.contains_eq_mem, beq_eq_false_iff_ne] using mem_all_of_map_fst (encodeDir_stA1_map_fst tA tB x g)
    (by decide : stA1Paths8.all (fun p => vPaths8.contains p && !((normalizePath p).head? == some "bundle")) = true) f hf

private theorem encodePublicDir_kgModel8_map_fst (t : KeygenTape8) :
    (encodePublicDir (kgModel8 t).2).map Prod.fst =
      [publicIdentityKeyFile, publicRegistrationIdFile, "public/signed-pre-keys/1",
       "public/last-resort-kyber-pre-keys/1"] ++ pubOtpkPaths8 ++ pubOtKyberPaths8 := by
  unfold encodePublicDir kgModel8 pqKeygenModel
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.append_assoc]
  rw [publicSignedPreKeyFile_1_eq, publicLastResortKyberPreKeyFile_1_eq, pubOtpkPaths8_eq, pubOtKyberPaths8_eq]

private theorem kgDir8_mem_allPaths_and_len (t : KeygenTape8) :
    ∀ f ∈ kgDir8 t, f.1 ∈ kgAllP ∧ f.2.length ≤ fileCapBytes := fun f hf => by
  obtain ⟨hq, hfq⟩ := readBack_mem_iff.mp hf; refine ⟨hq, ?_⟩
  have hqv : f.1 ∈ vPaths8 := by simpa [List.contains_eq_mem] using List.all_eq_true.mp kgOutPaths8_props.2.2.2.1 f.1 hq
  rw [filesOf_at (kgOut8_valid t) hqv] at hfq
  cases hfind : (kgOut8 t).reverse.find? (fun e => e.1 == f.1) with
  | none => simp [hfind] at hfq
  | some e =>
      simp only [hfind, Option.map_some, Option.some.injEq] at hfq; rw [← hfq]
      have hmem : e ∈ kgOut8 t := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
      have hwf := pqKeygenModel_inSpecDomain realPEParams realXeddsaSignVec .B 8 (by decide) t
      unfold kgOut8 encodeKeygenOut encodeKeygenOutFor at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (rfl | hpriv) | hpub
      · rw [t.toList_length]; unfold cliKeygenTapeLen fileCapBytes; omega
      · have hmem_enc : e ∈ encodeDir realPEParams (kgModel8 t).1 := by
          unfold encodeDirForNoEmptyBaseKeys at hpriv; unfold encodeDir
          simp only [List.mem_append, List.mem_flatten, List.mem_map] at hpriv ⊢
          rcases hpriv with h6 | ⟨_, ⟨⟨i, k, seen⟩, hm, rfl⟩, hel⟩
          · exact Or.inl h6
          · exact Or.inr ⟨_, ⟨(i, k, seen), hm, rfl⟩, by split_ifs at hel <;> simp_all⟩
        refine (hwf.2.1 e hmem_enc).2 fun i hEq => ?_
        have hmem_kg : e.1 ∈ kgOutPaths8 := kgOut8_map_fst t ▸ List.mem_map.mpr ⟨e, List.mem_reverse.mp (List.mem_of_find?_eq_some hfind), rfl⟩
        by_cases hi1 : i = 1#32
        · subst hi1; rw [hEq, baseKeysFile_1_eq] at hmem_kg; exact absurd hmem_kg (by decide)
        · exact bk_not_norm_ne1 hi1
            (hEq ▸ List.mem_map.mpr ⟨e.1, kgOut8_valid t e (List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)), rfl⟩)
      · unfold kgModel8 pqKeygenModel encodePublicDir at hpub
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.map_map, Function.comp_def, List.mem_map] at hpub
        rcases hpub with ((rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
          (simp only [List.length_append, le32, djbKey, kyberKey, List.length_cons, List.length_nil,
            List.Vector.toList_length]; unfold fileCapBytes; omega)

private theorem fileCapBytes_le_maxLfs : fileCapBytes ≤ MAX_LFS_FILESIZE := by
  unfold fileCapBytes MAX_LFS_FILESIZE; omega

private theorem allPaths8_valid8 {q : String} (hq : q ∈ kgAllP) : q ∈ vPaths8 := by
  simpa [List.contains_eq_mem] using List.all_eq_true.mp kgOutPaths8_props.2.2.2.1 q hq

private theorem partyPathsA8_valid8 {q : String} (hq : q ∈ kgPathsA) : q ∈ vPaths8 := by
  simpa [List.contains_eq_mem] using List.all_eq_true.mp kgOutPaths8_props.2.2.2.2.2 q hq

private theorem publicBundle_kg8_files_valid (tB : KeygenTape8) :
    ∀ f ∈ (publicBundleOf (kgFlds tB)).files bundleDir, f.1 ∈ vPaths8 ∧ f.2.length ≤ fileCapBytes := fun f hf => by
  unfold publicBundleOf kgFlds PublicBundle.files at hf; dsimp only [Option.map_none] at hf
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by dsimp only; decide, by simp [djbKey, fileCapBytes]⟩
  · exact ⟨by dsimp only; decide, by simp [le32, fileCapBytes]⟩
  · exact ⟨by dsimp only; decide, by simp [le32, djbKey, fileCapBytes]⟩
  · exact ⟨by dsimp only; decide, by simp [le32, kyberKey, fileCapBytes]⟩

private theorem dirAInit_valid (tA tB : KeygenTape8) :
    ∀ f ∈ dirAInitOf tA tB, f.1 ∈ vPaths8 ∧ f.2.length ≤ fileCapBytes := fun f hf => by
  unfold dirAInitOf at hf; simp only [List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ⟨hf1, _⟩ | rfl | rfl
  · obtain ⟨ha, hl⟩ := kgDir8_mem_allPaths_and_len tA f hf1; exact ⟨allPaths8_valid8 ha, hl⟩
  · exact ⟨by dsimp only; decide, by dsimp only; rw [keygenPartyAddress_A_text, utf8_addrAText_len]; unfold fileCapBytes; omega⟩
  · exact ⟨by dsimp only; decide, by simp [djbKey, fileCapBytes]⟩

private theorem cliInit_v8_len (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) :
    ∀ f ∈ (cliInitInp8 tA tB t).files, f.1 ∈ vPaths8 ∧ f.2.length ≤ MAX_LFS_FILESIZE := fun f hf => by
  simp only [cliKeygenDirInputs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (h1 | h2) | rfl
  · exact ⟨(dirAInit_valid tA tB f h1).1, le_trans (dirAInit_valid tA tB f h1).2 fileCapBytes_le_maxLfs⟩
  · exact ⟨(publicBundle_kg8_files_valid tB f h2).1, le_trans (publicBundle_kg8_files_valid tB f h2).2 fileCapBytes_le_maxLfs⟩
  · exact ⟨by dsimp only; decide, by simp [initiateTapeLen, MAX_LFS_FILESIZE]⟩

private theorem cliInit_v8 (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) :
    ∀ f ∈ (cliInitInp8 tA tB t).files, f.1 ∈ vPaths8 := fun f hf => (cliInit_v8_len tA tB t f hf).1

private theorem pqInit_v8 (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) :
    ∀ f ∈ (pqInitInp8 tA tB t).files, f.1 ∈ vPaths8 := fun f hf => by
  simp only [pqInitInputs, pqInputs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (h1 | h2) | rfl
  · exact (encodeDir_stA0Of_paths_valid tA tB f h1).1
  · exact (publicBundle_kg8_files_valid tB f h2).1
  · dsimp only; decide

private theorem procInp_at_v8 {i : Inputs}
    (hdirs : i.dirs = partyDirs ∨ i.dirs = partyDirs ++ [bundleDir])
    (hval : ∀ f ∈ i.files, f.1 ∈ vPaths8) {p : String} (hp : p ∈ vPaths8) :
    (initFsState (cliProcessInputs i)).files p = (filesOf i.files p).map FsEntry.file :=
  initFsState_valid8_files_at_valid hdirs hval hp

private theorem encodeDir_stA1_baseKeys_mem (tA tB : KeygenTape8) (x : RecordExtras) (g : GhostState Bytes) :
    (baseKeysFile 1#32, []) ∈ encodeDir realPEParams { stA0Of tA tB with session := some (x, g) } := by
  unfold encodeDir stA0Of kgModel8 pqKeygenModel; simp [baseKeysBytes]

private theorem reverse_find?_filter_ne (l : FList) {a q : String} (hne : (a == q) = false) :
    (l.filter (fun x => x.1 != a)).find? (fun e => e.1 == q) = l.find? (fun e => e.1 == q) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      rw [List.filter_cons]
      cases ha : (hd.1 != a) with
      | true => simp only [List.find?_cons]; cases hq : (hd.1 == q) <;> simp [hq, ih]
      | false =>
          have hhd : hd.1 = a := by simpa [bne] using ha
          simp only [List.find?_cons, hhd, hne]; exact ih

private theorem filesOf_eq_of_fsReadEquiv {i₁ i₂ : Inputs}
    (hd1 : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir])
    (hd2 : i₂.dirs = partyDirs ∨ i₂.dirs = partyDirs ++ [bundleDir])
    (hv1 : ∀ f ∈ i₁.files, f.1 ∈ vPaths8) (hv2 : ∀ f ∈ i₂.files, f.1 ∈ vPaths8)
    {q : String} (hq : q ∈ vPaths8)
    (heq : (initFsState (cliProcessInputs i₁)).files q = (initFsState (cliProcessInputs i₂)).files q) :
    filesOf i₁.files q = filesOf i₂.files q := by
  rw [procInp_at_v8 hd1 hv1 hq, procInp_at_v8 hd2 hv2 hq] at heq
  cases hL : filesOf i₁.files q with
  | none => cases hR : filesOf i₂.files q with
    | none => rfl
    | some _ => rw [hL, hR] at heq; cases heq
  | some _ => cases hR : filesOf i₂.files q with
    | none => rw [hL, hR] at heq; cases heq
    | some _ => rw [hL, hR] at heq; exact congrArg some (FsEntry.file.inj (Option.some.inj heq))

private theorem dirAInit_equiv (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) :
    InputsFsValid (cliInitInp8 tA tB t) ∧
    (pqInitInp8 tA tB t).argv = (cliInitInp8 tA tB t).argv ∧
    (pqInitInp8 tA tB t).stdin = (cliInitInp8 tA tB t).stdin ∧
    FsReadEquiv (initFsState (cliProcessInputs (pqInitInp8 tA tB t)))
      (initFsState (cliProcessInputs (cliInitInp8 tA tB t))) := by
  set bfiles := (publicBundleOf (kgFlds tB)).files bundleDir
  have hi₁_v := pqInit_v8 tA tB t; have hi₂_v := cliInit_v8 tA tB t
  have hst0_v := fun f hf => (encodeDir_stA0Of_paths_valid tA tB f hf).1
  refine ⟨inputsFsValid_of_valid8 (Or.inr rfl) (cliInit_v8_len tA tB t), rfl, rfl,
    fsReadEquiv_of_dirReadEquiv_valid8 rfl (Or.inr rfl) hi₁_v hi₂_v
      (fun h => by have := congrArg List.length h; simp [pqInitInputs, pqInputs, partyDirs] at this)
      (dirReadEquiv_of_valid8 hi₁_v hi₂_v (fun q hq hpubq hbkq => ?_) ?_)⟩
  · have hbk1 : q ≠ baseKeysFile 1#32 := fun heq => hbkq ⟨1#32, congrArg normalizePath heq⟩
    rw [filesOf_at hi₁_v hq, filesOf_at hi₂_v hq]
    change ((encodeDir realPEParams (stA0Of tA tB) ++ bfiles ++ [(coinsFile, t.toList)]).reverse.find?
        (fun e => e.1 == q)).map Prod.snd =
      ((dirAInitOf tA tB ++ bfiles ++ [(coinsFile, t.toList)]).reverse.find? (fun e => e.1 == q)).map Prod.snd
    simp only [List.reverse_append, List.find?_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.find?_cons, List.find?_nil]
    by_cases hqc : coinsFile = q
    · simp [hqc]
    · have hnc : (coinsFile == q) = false := beq_eq_false_iff_ne.mpr hqc
      simp only [hnc, Option.none_or]
      cases bfiles.reverse.find? (fun e => e.1 == q) with
      | some _ => simp only [Option.some_or]
      | none =>
        simp only [Option.none_or]; unfold dirAInitOf; simp only [List.reverse_append, List.find?_append]
        by_cases hq_id : q = identityFile (partyAddressName .B)
        · subst hq_id
          have h1 := reverse_find?_eq_some_of_nodup (encodeDir_stA0Of_nodup tA tB)
            (p := identityFile (partyAddressName .B)) (bs := djbKey (idPub8 tB)) (by
              unfold encodeDir stA0Of; simp [IdentityKey.serialize, PublicKey.serialize, djbKey, djbType])
          simp [h1]
        · by_cases hq_addr : q = addressFile
          · subst hq_addr
            have h1 := reverse_find?_eq_some_of_nodup (encodeDir_stA0Of_nodup tA tB)
              (p := addressFile) (bs := textBytes (partyAddress .A).text) (by unfold encodeDir stA0Of; simp)
            simp [h1, show (identityFile (partyAddressName .B) == addressFile) = false by decide]; rfl
          · have hne1 : (identityFile (partyAddressName .B) == q) = false := beq_eq_false_iff_ne.mpr (Ne.symm hq_id)
            have hne2 : (addressFile == q) = false := beq_eq_false_iff_ne.mpr (Ne.symm hq_addr)
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.find?_cons, List.find?_nil, hne1, hne2]
            rw [← List.filter_reverse, reverse_find?_filter_ne _ hne2]
            change ((encodeDir realPEParams (stA0Of tA tB)).reverse.find? (fun e => e.1 == q)).map Prod.snd =
              keygenDirLookup (kgDir8 tA) q
            by_cases hq_all : q ∈ kgAllP
            · rw [kgLookup_rb kgOutPaths8_props.2.2.1 _ hq_all, filesOf_at (kgOut8_valid tA) hq]
              have hpub_none : (encodePublicDir (kgModel8 tA).2).reverse.find? (fun e => e.1 == q) = none :=
                reverse_find?_eq_none_of_not_mem fun hm => by
                  rw [encodePublicDir_kgModel8_map_fst tA] at hm
                  have ht := List.all_eq_true.mp (by decide : ([publicIdentityKeyFile, publicRegistrationIdFile,
                      "public/signed-pre-keys/1", "public/last-resort-kyber-pre-keys/1"] ++
                      pubOtpkPaths8 ++ pubOtKyberPaths8).all isPublicPath = true) q hm
                  rw [hpubq] at ht; cases ht
              unfold kgOut8 encodeKeygenOut encodeKeygenOutFor
              simp only [List.reverse_append, List.find?_append, hpub_none, Option.none_or]
              unfold encodeDir encodeDirForNoEmptyBaseKeys stA0Of
              simp only [show (kgModel8 tA).1.session = none from rfl, show (kgModel8 tA).1.peerId = none from rfl,
                (kgModel8_klr_eq tA).1, show Party.A.other = .B from rfl, List.append_nil, List.map_cons,
                List.map_nil, List.flatten_cons, List.flatten_nil, List.isEmpty_nil, ↓reduceIte,
                List.reverse_append, List.find?_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.cons_append, List.find?_cons, List.find?_nil, hnc, hne1, hne2,
                beq_eq_false_iff_ne.mpr (Ne.symm hbk1), Option.or_none]
            · rw [← filesOf_at hst0_v hq,
                show keygenDirLookup (kgDir8 tA) q = filesOf (kgDir8 tA) q from
                  (filesOf_at (readBack_valid8 (fun _ => allPaths8_valid8) _) hq).symm,
                filesOf_readBack_valid8_not_mem (fun _ => allPaths8_valid8) _ hq hq_all]
              refine filesOf_none_not_mem hst0_v hq fun hm => ?_
              rw [encodeDir_stA0Of_map_fst] at hm
              have hdisj := List.all_eq_true.mp (by decide : stA0Paths8.all
                (fun s => s == identityFile (partyAddressName .B) || allPaths8Lit.contains s) = true) q hm
              simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, ← cliKeygenAllPaths_8_eq] at hdisj
              exact hdisj.elim hq_id hq_all
  · have h1_eq : filesOf (pqInitInp8 tA tB t).files (baseKeysFile 1#32) = some [] :=
      filesOf_mem_nodup hi₁_v (pqInitInputs_nodup tA tB t) (by
        unfold pqInitInp8 pqInitInputs pqInputs encodeDir stA0Of kgModel8 pqKeygenModel; simp [baseKeysBytes])
    have h2_eq : filesOf (cliInitInp8 tA tB t).files (baseKeysFile 1#32) = none :=
      filesOf_none_not_mem hi₂_v bk1_in_v8 fun hm => by
        rcases List.mem_map.mp hm with ⟨f, hf, hfeq⟩
        simp only [cliKeygenDirInputs, dirAInitOf, List.mem_append, List.mem_filter,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with ((⟨hf1, _⟩ | rfl | rfl) | hbf) | rfl
        · obtain ⟨_, hfq⟩ := readBack_mem_iff.mp hf1
          rw [hfeq, filesOf_none_not_mem (kgOut8_valid tA) bk1_in_v8
            (by rw [kgOut8_map_fst, baseKeysFile_1_eq]; decide)] at hfq; cases hfq
        · rw [baseKeysFile_1_eq] at hfeq; exact absurd hfeq (by dsimp only; decide)
        · rw [baseKeysFile_1_eq] at hfeq; exact absurd hfeq (by dsimp only; decide)
        · simp only [publicBundleOf, kgFlds, PublicBundle.files, Option.map_none,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hbf
          rw [baseKeysFile_1_eq] at hfeq; rcases hbf with rfl | rfl | rfl | rfl <;> exact absurd hfeq (by dsimp only; decide)
        · rw [baseKeysFile_1_eq] at hfeq; exact absurd hfeq (by dsimp only; decide)
    rw [h1_eq, h2_eq]; rfl

/-! ## 3. Post-`init` Directory Equivalence -/

private theorem dirA1_equiv (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen)
    (x : RecordExtras) (g : GhostState Bytes)
    (hinit : pqInitModel X0 realPEParams (stA0Of tA tB) (kgFlds tB) t =
      some (some ({ stA0Of tA tB with session := some (x, g) }, [])))
    (hinitState : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgFlds tB) t = some (x, g))
    {o₂ : Outcome} (ho₂ : initOutcomeEquiv tA tB t o₂) :
    ∃ fsInit, o₂ = .exited 0 [] fsInit ∧
      ∀ (c : Bytes) (rc : BitVec 256),
        let stA1 : PqParty := { stA0Of tA tB with session := some (x, g) }
        let i₁ := pqRecvInputs realPEParams stA1 c rc
        let i₂ := cliRecvInp8 fsInit rc c
        InputsFsValid i₂ ∧ i₁.argv = i₂.argv ∧ i₁.stdin = i₂.stdin ∧
        FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) := by
  unfold initOutcomeEquiv at ho₂; rw [hinit] at ho₂; unfold pqxdhExpectedOutcome observe at ho₂; dsimp only at ho₂
  cases o₂ with
  | aborted => cases ho₂
  | exited code out fsInit =>
      rcases ho₂ with ⟨rfl, rfl, hdir, hpub⟩; refine ⟨fsInit, rfl, fun c rc => ?_⟩; dsimp only
      set stA1 : PqParty := { stA0Of tA tB with session := some (x, g) }
      set dirA1 := cliKeygenReadBack kgPathsA fsInit
      have hst1_v : ∀ f ∈ encodeDir realPEParams stA1, f.1 ∈ vPaths8 :=
        fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1
      have hi1p_v := pqInit_v8 tA tB t
      have hstep : PqStep X0 realPEParams (stA0Of tA tB) stA1 :=
        (pqStep_of_initiateState_eq_some (stA0Of tA tB) rfl rfl (kgFlds tB)
          (by simp [PqParty.trusts, stA0Of, kgFlds]) t x g hinitState).1
      have hwf1 : PqxdhPartyInSpecDomain realPEParams stA1 :=
        (wfPq_step_r3 (stA0Of_inSpecDomain tA tB) hstep (by
          change (stA1.kyberLastResort.map (fun e => e.2.2.length)).sum < 2 ^ 25
          simp [stA1, stA0Of, kgModel8, pqKeygenModel])).1
      have hparty_in_st1 : ∀ {q}, q ∈ kgPathsA → isPublicPath q = false →
          q ∈ (encodeDir realPEParams stA1).map Prod.fst := fun {q} hq hpq => by
        rw [encodeDir_stA1_map_fst]; rw [cliKeygenPartyPaths_A_8_eq] at hq
        simpa [hpq, List.contains_eq_mem] using List.all_eq_true.mp
          (by decide : partyPathsA8Lit.all (fun s => isPublicPath s || stA1Paths8.contains s) = true) q hq
      have hdirA1_valid : ∀ f ∈ dirA1,
          f.1 ∈ vPaths8 ∧ (normalizePath f.1).head? ≠ some "bundle" ∧ f.2.length ≤ MAX_LFS_FILESIZE := fun f hf => by
        obtain ⟨hq, hfq⟩ := readBack_mem_iff.mp hf; have hqv := partyPathsA8_valid8 hq
        refine ⟨hqv, by
          rw [cliKeygenPartyPaths_A_8_eq] at hq
          simpa [beq_eq_false_iff_ne] using List.all_eq_true.mp (by decide : partyPathsA8Lit.all
            (fun p => !((normalizePath p).head? == some "bundle")) = true) f.1 hq, ?_⟩
        by_cases hpq : isPublicPath f.1 = true
        · have hp2 := (hpub f.1 hpq).2; rw [hfq] at hp2
          obtain ⟨e, he, _, he2⟩ := filesOf_valid8_mem_of_some (cliInit_v8 tA tB t) hqv hp2.symm
          exact he2 ▸ (cliInit_v8_len tA tB t e he).2
        · have hpq_f : isPublicPath f.1 = false := by cases h : isPublicPath f.1 <;> simp_all
          by_cases hbk : f.1 = baseKeysFile 1#32
          · have h2 := hdir.2 1#32
            rw [← hbk, hfq, hbk, filesOf_app_nodup hi1p_v hst1_v (encodeDir_stA1_nodup tA tB x g)
              (encodeDir_stA1_baseKeys_mem tA tB x g)] at h2
            simp only [Option.getD_some] at h2; rw [← h2]; simp
          · have hnotbk : ¬ isBaseKeysPath f.1 := fun ⟨j, hj⟩ =>
              if hj1 : j = 1#32 then hbk (validPaths8_norm_inj hqv bk1_in_v8 (hj1 ▸ hj))
              else bk_not_norm_ne1 hj1 (hj ▸ List.mem_map.mpr ⟨f.1, hqv, rfl⟩)
            have h1 := hdir.1 f.1 hpq_f hnotbk
            rw [hfq, filesOf_app_mem hi1p_v hst1_v hqv (hparty_in_st1 hq hpq_f)] at h1
            obtain ⟨e, he, he1, he2⟩ := filesOf_valid8_mem_of_some hst1_v hqv h1
            exact he2 ▸ le_trans ((hwf1.2.1 e he).2 fun j hEq => hnotbk ⟨j, by rw [← he1, hEq]⟩) fileCapBytes_le_maxLfs
      have hi₂_valid : ∀ f ∈ (cliRecvInp8 fsInit rc c).files,
          f.1 ∈ vPaths8 ∧ (normalizePath f.1).head? ≠ some "bundle" ∧ f.2.length ≤ MAX_LFS_FILESIZE := fun f hf => by
        simp only [cliRecvInp8, cliKeygenDirInputs, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with h1 | rfl
        · exact hdirA1_valid f h1
        · exact ⟨by dsimp only; decide, by dsimp only; decide, by simp [keyToBytes32, MAX_LFS_FILESIZE]⟩
      have hi₁_valid : ∀ f ∈ (pqRecvInputs realPEParams stA1 c rc).files,
          f.1 ∈ vPaths8 ∧ (normalizePath f.1).head? ≠ some "bundle" := fun f hf => by
        simp only [pqRecvInputs, pqInputs, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with h1 | rfl
        · exact encodeDir_stA1_paths_valid tA tB x g f h1
        · exact ⟨by dsimp only; decide, by dsimp only; decide⟩
      have hcoins_v : ∀ f ∈ [(coinsFile, keyToBytes32 rc)], f.1 ∈ vPaths8 := fun f hf => by
        rcases List.mem_singleton.mp hf with rfl; dsimp only; decide
      refine ⟨inputsFsValid_of_valid8 (Or.inl rfl) (fun f hf => ⟨(hi₂_valid f hf).1, (hi₂_valid f hf).2.2⟩), rfl, rfl,
        fsReadEquiv_of_dirReadEquiv_valid8 rfl (Or.inl rfl) (fun f hf => (hi₁_valid f hf).1) (fun f hf => (hi₂_valid f hf).1)
          (fun _ => ⟨fun f hf => (hi₁_valid f hf).2, fun f hf => (hi₂_valid f hf).2.1⟩)
          (dirReadEquiv_of_valid8 (fun f hf => (hi₁_valid f hf).1) (fun f hf => (hi₂_valid f hf).1)
            (fun q hq hpubq hbkq => ?_) ?_)⟩
      · simp only [pqRecvInputs, pqInputs, cliKeygenDirInputs, List.append_nil]
        by_cases hqc : q = coinsFile
        · subst hqc
          rw [filesOf_app_nodup hst1_v hcoins_v (List.nodup_singleton _) List.mem_cons_self,
            filesOf_app_nodup (fun f hf => (hdirA1_valid f hf).1) hcoins_v (List.nodup_singleton _) List.mem_cons_self]
        · have hnc : q ∉ ([(coinsFile, keyToBytes32 rc)] : FList).map Prod.fst := by simp [hqc]
          rw [filesOf_app_not_mem hst1_v hcoins_v hq hnc,
            filesOf_app_not_mem (fun f hf => (hdirA1_valid f hf).1) hcoins_v hq hnc]
          by_cases hqp_mem : q ∈ kgPathsA
          · rw [filesOf_readBack_valid8 (fun _ => partyPathsA8_valid8) kgOutPaths8_props.2.2.2.2.1 fsInit hqp_mem,
              ← hdir.1 q hpubq hbkq, filesOf_app_mem hi1p_v hst1_v hq (hparty_in_st1 hqp_mem hpubq)]
          · rw [filesOf_readBack_valid8_not_mem (fun _ => partyPathsA8_valid8) fsInit hq hqp_mem]
            refine filesOf_none_not_mem hst1_v hq fun hm => hqp_mem ?_
            rw [encodeDir_stA1_map_fst] at hm; rw [cliKeygenPartyPaths_A_8_eq]
            simpa [List.contains_eq_mem] using List.all_eq_true.mp
              (by decide : stA1Paths8.all (fun s => partyPathsA8Lit.contains s) = true) q hm
      · have hnc : baseKeysFile 1#32 ∉ ([(coinsFile, keyToBytes32 rc)] : FList).map Prod.fst := by
          simp only [List.map_cons, List.map_nil, List.mem_singleton, baseKeysFile_1_eq]; decide
        simp only [pqRecvInputs, pqInputs, cliKeygenDirInputs, List.append_nil]
        rw [filesOf_app_not_mem hst1_v hcoins_v bk1_in_v8 hnc,
          filesOf_app_not_mem (fun f hf => (hdirA1_valid f hf).1) hcoins_v bk1_in_v8 hnc,
          filesOf_readBack_valid8 (fun _ => partyPathsA8_valid8) kgOutPaths8_props.2.2.2.2.1 fsInit bk1_in_pA8,
          ← hdir.2 1#32, filesOf_mem_nodup hst1_v (encodeDir_stA1_nodup tA tB x g) (encodeDir_stA1_baseKeys_mem tA tB x g),
          filesOf_app_nodup hi1p_v hst1_v (encodeDir_stA1_nodup tA tB x g) (encodeDir_stA1_baseKeys_mem tA tB x g)]

/-! ## 4. Probability Helpers: Uniform Byte Sweep & X25519 Collision Bound -/

private theorem uniform_fin256_miss_bound (v : BitVec 8) (q : ℝ≥0∞)
    (g : Fin 256 → ProbComp Bool)
    (hHit : ∀ r : Fin 256, (∃ j < 64, BitVec.ofNat 8 ((r.val + j) % 256) = v) →
      𝒟[g r] {false} = 0)
    (hLe : ∀ r : Fin 256, 𝒟[g r] {false} ≤ q) :
    𝒟[(query (spec := unifSpec) 255 : ProbComp (Fin 256)) >>= g] {false} ≤ (3 / 4 : ℝ≥0∞) * q := by
  have hunif : (query (spec := unifSpec) 255 : ProbComp (Fin 256)) = ($ᵗ Fin 256) := rfl
  let : MeasurableSpace (Fin 256) := ⊤
  rw [hunif, evalDist_bind_of_discrete,
    Measure.bind_apply (MeasurableSet.singleton false) Measurable.of_discrete.aemeasurable,
    lintegral_fintype]
  let hit : Fin 256 → Bool := fun r =>
    (List.range 64).any fun j => BitVec.ofNat 8 ((r.val + j) % 256) == v
  have hhit_iff : ∀ r : Fin 256,
      hit r = true ↔ ∃ j < 64, BitVec.ofNat 8 ((r.val + j) % 256) = v := fun r => by
    simp only [hit, List.any_eq_true, List.mem_range, beq_iff_eq]
  have hterm : ∀ r : Fin 256,
      𝒟[g r] {false} * 𝒟[($ᵗ Fin 256 : ProbComp (Fin 256))] {r} ≤
        if hit r = true then 0 else (1 / 256 : ℝ≥0∞) * q := fun r => by
    split_ifs with hh
    · rw [hHit r ((hhit_iff r).mp hh), zero_mul]
    · have hp : 𝒟[($ᵗ Fin 256 : ProbComp (Fin 256))] {r} = 1 / 256 := by simp [Fintype.card_fin, one_div]
      rw [hp, mul_comm]; exact mul_le_mul_of_nonneg_left (hLe r) zero_le
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hge : ∀ r : Fin 256, (¬ ∃ j < 64, BitVec.ofNat 8 ((r.val + j) % 256) = v) →
      64 ≤ (v.toNat + 256 - r.val) % 256 := fun r hr => by
    by_contra hlt; push Not at hlt; apply hr
    refine ⟨(v.toNat + 256 - r.val) % 256, hlt, BitVec.eq_of_toNat_eq ?_⟩
    have hv := v.isLt; have hrlt := r.isLt; simp only [BitVec.toNat_ofNat]; omega
  have hcard : (Finset.univ.filter fun r : Fin 256 => ¬ hit r = true).card = 192 := by
    have hbij : (Finset.univ.filter fun r : Fin 256 => ¬ hit r = true).card =
        (Finset.univ : Finset (Fin 192)).card := by
      refine Finset.card_bij
        (fun r hr => ⟨(v.toNat + 256 - r.val) % 256 - 64, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff] at hr
          have := hge r hr; omega⟩)
        (fun _ _ => Finset.mem_univ _) (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun k _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff] at hr₁ hr₂
        have h1 := hge r₁ hr₁; have h2 := hge r₂ hr₂
        have hval := congrArg Fin.val h; dsimp only at hval
        apply Fin.ext; have hv := v.isLt; have hr1 := r₁.isLt; have hr2 := r₂.isLt; omega
      · refine ⟨⟨(v.toNat + 256 - (k.val + 64)) % 256, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff]
          rintro ⟨j, hj, heq⟩; have htn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at htn; have hv := v.isLt; have hk := k.isLt; omega
        · apply Fin.ext; have hv := v.isLt; have hk := k.isLt; dsimp only; omega
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← mul_assoc, Nat.cast_ofNat,
    show (192 : ℝ≥0∞) * (1 / 256 : ℝ≥0∞) = 3 / 4 by
      rw [mul_one_div, show (192 : ℝ≥0∞) = 3 * 64 by norm_num,
        show (256 : ℝ≥0∞) = 4 * 64 by norm_num,
        ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]]

private def splitVec160 (t : Vec8 160) : Vec8 32 × Vec8 128 :=
  (⟨t.toList.take 32, by simp⟩, ⟨t.toList.drop 32, by simp⟩)

private def joinVec160 (p : Vec8 32 × Vec8 128) : Vec8 160 := ⟨p.1.toList ++ p.2.toList, by simp⟩

private theorem bijective_splitVec160 : Function.Bijective splitVec160 :=
  Function.bijective_iff_has_inverse.mpr ⟨joinVec160,
    fun _ => Subtype.ext (by simp [joinVec160, splitVec160]),
    fun ⟨_, _⟩ => Prod.ext (Subtype.ext (by simp [splitVec160, joinVec160])) (Subtype.ext (by simp [splitVec160, joinVec160]))⟩

private theorem evalDist_bind_bool_le_add {α : Type} (m : ProbComp α) (b b₁ b₂ : Bool)
    (f g₁ g₂ : α → ProbComp Bool) (h : ∀ x, 𝒟[f x] {b} ≤ 𝒟[g₁ x] {b₁} + 𝒟[g₂ x] {b₂}) :
    𝒟[m >>= f] {b} ≤ 𝒟[m >>= g₁] {b₁} + 𝒟[m >>= g₂] {b₂} := by
  let : MeasurableSpace α := ⊤
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    Measure.bind_apply (MeasurableSet.singleton b) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (MeasurableSet.singleton b₁) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (MeasurableSet.singleton b₂) Measurable.of_discrete.aemeasurable,
    ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono h

private theorem evalDist_bind_bool_le_add_const {α : Type} (m : ProbComp α) (b b₁ : Bool)
    (f g : α → ProbComp Bool) (c : ℝ≥0∞) (h : ∀ x, 𝒟[f x] {b} ≤ 𝒟[g x] {b₁} + c) :
    𝒟[m >>= f] {b} ≤ 𝒟[m >>= g] {b₁} + c := by
  let : MeasurableSpace α := ⊤
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    Measure.bind_apply (MeasurableSet.singleton b) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (MeasurableSet.singleton b₁) Measurable.of_discrete.aemeasurable]
  calc ∫⁻ x, 𝒟[f x] {b} ∂𝒟[m] ≤ ∫⁻ x, (𝒟[g x] {b₁} + c) ∂𝒟[m] := lintegral_mono h
    _ = (∫⁻ x, 𝒟[g x] {b₁} ∂𝒟[m]) + c * 𝒟[m] Set.univ := by rw [lintegral_add_left Measurable.of_discrete, lintegral_const]
    _ ≤ (∫⁻ x, 𝒟[g x] {b₁} ∂𝒟[m]) + c := add_le_add le_rfl ((mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one c))

private theorem tapeEkASk_coll_one (target : SBytes) :
    𝒟[do let t ← ($ᵗ Vec8 160 : ProbComp _); pure (P0.x25519Base (tapeEkASk t) == target)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 250 := by
  have h1 : (do let t ← ($ᵗ Vec8 160 : ProbComp _); pure (P0.x25519Base (tapeEkASk t) == target)) =ᵈ
      (do let sk ← sampleScalar32; pure (P0.x25519Base sk == target)) := by
    have hb1 := evalDistEq_uniformSample_bind_of_bijective bijective_splitVec160
      (fun p => (pure (P0.x25519Base (vecU8 p.1) == target) : ProbComp Bool))
    have hb2 := EvalDistEq.bind_left (evalDistEq_uniformSample_prod (α := Vec8 32) (β := Vec8 128))
      (fun p => (pure (P0.x25519Base (vecU8 p.1) == target) : ProbComp Bool))
    simp only [bind_assoc, pure_bind] at hb2
    have hb3 : (($ᵗ Vec8 32 : ProbComp _) >>= fun a => ($ᵗ Vec8 128 : ProbComp _) >>= fun _ =>
          pure (P0.x25519Base (vecU8 a) == target)) =ᵈ
        (($ᵗ Vec8 32 : ProbComp _) >>= fun a => pure (P0.x25519Base (vecU8 a) == target)) :=
      EvalDistEq.bind_right _ fun _ => EvalDistEq.of_evalDist_eq (by simp)
    exact hb1.trans (hb2.trans (hb3.trans (evalDistEq_vecU8_32_sampleScalar32 (fun sk => pure (P0.x25519Base sk == target)))))
  rw [h1.evalDist_eq]
  exact (evalDist_bind_mono_prob _ _ (fun sk => (pure (realPow8 (P0.x25519Base sk) == realPow8 target) : ProbComp Bool))
    (MeasurableSet.singleton true) fun sk => by
      by_cases he : P0.x25519Base sk = target <;> simp [he]).trans (realX25519_ec_coll_bound_ennreal X0 target)

private theorem tapeEkASk_coll_list (targets : List SBytes) :
    𝒟[do let t ← ($ᵗ Vec8 160 : ProbComp _); pure (targets.any (fun y => y == P0.x25519Base (tapeEkASk t)))] {true} ≤
      (targets.length : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) := by
  induction targets with
  | nil => simp
  | cons hd tl ih =>
      refine (evalDist_bind_bool_le_add ($ᵗ Vec8 160 : ProbComp _) true true true _ _ _ fun t => ?_).trans
        ((add_le_add (tapeEkASk_coll_one hd) ih).trans_eq (by simp [add_mul, add_comm]))
      simp only [List.any_cons]
      by_cases h1 : hd = P0.x25519Base (tapeEkASk t)
      · simp [h1.symm]
      · simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr (Ne.symm h1)]

private theorem bind_tape160_miss_bound (targets : List SBytes) (q : ℝ≥0∞) (f : Vec8 160 → ProbComp Bool)
    (hGood : ∀ t, targets.any (fun y => y == P0.x25519Base (tapeEkASk t)) = false → 𝒟[f t] {false} ≤ q) :
    𝒟[($ᵗ Vec8 160 : ProbComp _) >>= f] {false} ≤ (targets.length : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) + q := by
  refine (evalDist_bind_bool_le_add_const ($ᵗ Vec8 160 : ProbComp _) false true f
    (fun t => pure (targets.any (fun y => y == P0.x25519Base (tapeEkASk t)))) q fun t => ?_).trans
    (add_le_add (tapeEkASk_coll_list targets) le_rfl)
  cases h : targets.any (fun y => y == P0.x25519Base (tapeEkASk t)) with
  | true => simp only [evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true),
      Set.indicator_of_mem (Set.mem_singleton true), Pi.one_apply]; exact le_trans prob_le_one le_self_add
  | false => simp only [evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)), zero_add]; exact hGood t h

private theorem evalDist_bind_le_of_support {α : Type} (m : ProbComp α) (f : α → ProbComp Bool) (q : ℝ≥0∞)
    (h : ∀ x ∈ support m, 𝒟[f x] {false} ≤ q) : 𝒟[m >>= f] {false} ≤ q := by
  classical
  let f' : α → ProbComp Bool := fun x => if x ∈ support m then f x else pure true
  rw [bind_congr_of_forall_mem_support m (g := f') fun x hx => by dsimp only [f']; simp [hx]]
  have h0 := evalDist_bind_bool_le_add_const m false true f' (fun _ => (pure false : ProbComp Bool)) q fun x => by
    dsimp only [f']; split_ifs with hx
    · exact (h x hx).trans le_add_self
    · simp
  have hzero : 𝒟[m >>= fun _ => (pure false : ProbComp Bool)] {true} = 0 := by
    rw [OracleComp.evalDist_bind_const, evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true)]; simp
  simpa [hzero] using h0

private theorem evalDist_bind_eq_zero_of_support {α : Type} (m : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ x ∈ support m, 𝒟[f x] {false} = 0) : 𝒟[m >>= f] {false} = 0 :=
  le_antisymm (evalDist_bind_le_of_support m f 0 fun x hx => le_of_eq (h x hx)) zero_le

/-! ## 5. Game State Invariant, 3-Session Execution & Advantage Lower Bound -/

private def MutantVerifyMacSkipGameRun (run : CliRun) : Prop :=
  (∀ t : KeygenTape8, run (pqKeygenInputs .B 8 t) = some (pqKeygenExpectedOutcome realPEParams .B 8 t)) ∧
  (∀ (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen),
    ∃ o₂, run (cliInitInp8 tA tB t) = some o₂ ∧ initOutcomeEquiv tA tB t o₂) ∧
  (∀ (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) (x : RecordExtras) (g : GhostState Bytes)
      (fsInit : String → Option Bytes) (rc : BitVec 256),
    initiateState X0 realPEParams .A (stA0Of tA tB).me (kgFlds tB) t = some (x, g) →
    initOutcomeEquiv tA tB t (.exited 0 [] fsInit) →
    ∃ pt fs', run (cliRecvInp8 fsInit rc (forgedWhisper (forgedWhisperWinByte g.session))) = some (.exited 0 pt fs'))

private theorem gameRun_of_totalSpec {run : CliRun} (h : MutantVerifyMacSkipTotalSpec run) :
    MutantVerifyMacSkipGameRun run := by
  refine ⟨h.1, fun tA tB t => ?_, fun tA tB t x g fsInit rc hinitS ho => ?_⟩
  · have hv := dirAInit_equiv tA tB t
    exact h.2.1 X0 (stA0Of tA tB) (stA0Of_inSpecDomain tA tB) rfl rfl (kgFlds tB) t
      _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  · have hmod := stA0Of_init_model_of_state tA tB t hinitS
    obtain ⟨fs', hEq, hrecv⟩ := dirA1_equiv tA tB t x g hmod hinitS ho
    injection hEq with _ _ hfsEq; subst hfsEq
    have hr := hrecv (forgedWhisper (forgedWhisperWinByte g.session)) rc
    exact h.2.2 X0 (stA0Of tA tB) { stA0Of tA tB with session := some (x, g) } x g
      (kgFlds tB) t (stA0Of_inSpecDomain tA tB) rfl rfl hmod rfl rc _
      hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

private abbrev GameDS := KeygenCliDriverState benchmarkSetup 1
private abbrev GameST := KeyIndState benchmarkSetup
private abbrev GameInstMeta := ModelDriverInstanceMeta benchmarkSetup
private abbrev GameStateCli := GameState KeygenCliPartyState (Plain 1) Bytes

private theorem stateT_run_lift {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem stateT_run_liftM {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (liftM x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private noncomputable abbrev implOf (run : CliRun) (b : Bool) :=
  cliDrvImplKeygenM benchmarkSetup 1 P0 (cliKeygenRunPure run) benchmarkQep x25519DecT x25519EncT
    bhNoExtWithSpqr (fun _ _ _ _ _ => some b)

private noncomputable abbrev expRunB (run : CliRun) (b : Bool) : ProbComp Bool := do
  let ((b', ds), st) ← ((simulateQ (implOf run b) (verifyMacSkipRun 1)).run {}).run
    (KeyIndState.empty benchmarkSetup true)
  if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
  else pure (b' == b || wonB ds b)

private noncomputable def prinEntry8 (t : KeygenTape8) : PrincipalEntry :=
  { secIKA0 := toU8 (kgIdPriv8 t).toList, ikAPk := toU8 (idPub8 t).toList,
    secIKAsign := toU8 (kgIdPriv8 t).toList, ikSignPk := toU8 (idPub8 t).toList, corrupted := false }

private noncomputable def spkEntry8 (t : KeygenTape8) (rev : Bool := false) : SpkBundleEntry :=
  { spkSk := toU8 (kgSpkPriv8 t).toList, spkPk := toU8 (kgSpkPubVec8 t).toList,
    spkSig := toU8 (kgSpkSig8 t).toList, pqspkSk := toU8 (kgKlrSecVec8 t).toList,
    pqspkPk := toU8 (kgKlrPubVec8 t).toList, pqspkSig := toU8 (kgKlrSig8 t).toList, revealed := rev }

private noncomputable def dsInit8 (tA tB : KeygenTape8) : GameDS :=
  { prins := [(prin1, toU8 (idPub8 tB).toList), (prin0, toU8 (idPub8 tA).toList)]
    bundles := [((prin1, spkIdx0), (toU8 (kgSpkPubVec8 tB).toList, toU8 (kgKlrPubVec8 tB).toList))]
    prinDirs := [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
    prinRegIds := [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)] }

private noncomputable def stInit8 (tA tB : KeygenTape8) : GameST :=
  { KeyIndState.empty benchmarkSetup true with
    principals := [(1, prinEntry8 tB), (0, prinEntry8 tA)]
    spkBundles := [((1, 0), spkEntry8 tB false)] }

private noncomputable def stA0Party (tB : KeygenTape8) (recA : Bytes) (dir' : List (String × Bytes)) : KeygenCliPartyState :=
  { bin := { party := .A, bytes := recA, epochs := { epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } }
    paths := kgPathsA, dir := dir' }

private noncomputable def stB0Party (tA tB : KeygenTape8) : KeygenCliPartyState :=
  { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
    paths := cliKeygenPartyPaths .B 8
    dir := kgDir8 tB ++ [(identityFile (partyAddressName .A), djbKey (idPub8 tA))] }

private noncomputable def sessHdr8 (tA tB : KeygenTape8) (t_init : Vec8 160) : HandshakeHdr :=
  let p := realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 (tapeKemCoins t_init))
  { ikAPk := toU8 (idPub8 tA).toList, ekAPk := P0.x25519Base (tapeEkASk t_init),
    spkId := 1, opkId? := none, pqspkId := 1, kemCt := vecU8 p.1 }

private noncomputable def sessDrKeyReal8 (tA tB : KeygenTape8) (t_init : Vec8 160) : DRKey :=
  let ekASk := tapeEkASk t_init
  let p := realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 (tapeKemCoins t_init))
  P0.hkdfDerive96 (buildSecrets
    (P0.x25519 (toU8 (kgIdPriv8 tA).toList) (kgBnd tB).spkB)
    (P0.x25519 ekASk (kgBnd tB).ikB)
    (P0.x25519 ekASk (kgBnd tB).spkB) none (vecU8 p.2))

private noncomputable def sessEntry8 (tA tB : KeygenTape8) (s : Fin N0)
    (t_init : Vec8 160) (drKeyRand : DRKey) : KeyIndInitiatorEntry benchmarkSetup :=
  { sid := .sendNoOPK prin0 s, honestPeer := some 1,
    peerIkPk := (kgBnd tB).ikB, peerSpkPk := (kgBnd tB).spkB,
    peerOpkPk? := none, peerPqspkPk := (kgBnd tB).pqspkB,
    spkHonest := true, opkHonest := false, pqspkHonest := true,
    ekASk := tapeEkASk t_init, fresh := true, drKeyReal := sessDrKeyReal8 tA tB t_init,
    drKeyRand := drKeyRand, hdr := sessHdr8 tA tB t_init, tested := false }

private noncomputable def sessDs1 (tA tB : KeygenTape8) (s : Fin N0)
    (ds : GameDS) (t_init : Vec8 160) : GameDS :=
  keygenDrvMirror
    { ds with initTapes := (.sendNoOPK prin0 s, prin0, kgBnd tB, t_init) :: ds.initTapes }
    (.initiateNoOPK prin0 s (kgBnd tB)) (.hdrResp (sessHdr8 tA tB t_init))

private noncomputable def sessInst2 (run : CliRun) (tA tB : KeygenTape8)
    (s : Fin N0) (hdr : HandshakeHdr)
    (recA : Bytes) (dir' : List (String × Bytes)) : KeygenCliInst benchmarkSetup 1 :=
  let scheme := cliKeygenSchemeM (cliKeygenRunPure run) 1 (kgRegId8 tA) hdr (stA0Party tB recA dir') (stB0Party tA tB)
  { sid := .sendNoOPK prin0 s, hdr, idBBytes := (kgBnd tB).ikB,
    respSlot := (prin1, spkIdx0), regIdA := kgRegId8 tA, regIdB := kgRegId8 tB,
    gs := some (scheme.initState () true) }

private def sessIm0 : GameInstMeta :=
  { respPrin := some prin1, respSpkIdx := some spkIdx0, instOpkId? := none }

private noncomputable def sessSt2 (st1 : GameST) (s : Fin N0) : GameST :=
  { st1 with
    sessions := st1.sessions.map (fun e => if e.sid == .sendNoOPK prin0 s then { e with tested := true } else e),
    spkBundles := st1.spkBundles.map (fun (k, b') => if k == (1, 0) then (k, { b' with revealed := true }) else (k, b')) }

private theorem list_set_eq_self_of_getElem? {α : Type} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) :
    l.set i x = l := by
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  apply List.ext_getElem (by simp); intro j hj1 hj2
  by_cases hje : j = i
  · subst hje; rw [List.getElem_set_self]
    have h1 := List.getElem?_eq_getElem hj2; rw [h] at h1; exact Option.some.inj h1
  · exact List.getElem_set_of_ne (Ne.symm hje) x hj1

private structure SessionInv (tA tB : KeygenTape8) (nSess : ℕ) (ds : GameDS) (st : GameST) : Prop where
  prins_eq : ds.prins = [(prin1, toU8 (idPub8 tB).toList), (prin0, toU8 (idPub8 tA).toList)]
  bundles_eq : ds.bundles = [((prin1, spkIdx0), (toU8 (kgSpkPubVec8 tB).toList, toU8 (kgKlrPubVec8 tB).toList))]
  prinDirs_eq : ds.prinDirs = [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
  prinRegIds_eq : ds.prinRegIds = [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)]
  corrPrins_nil : ds.corrPrins = []
  revealedSpks_nil : ds.revealedSpks = []
  consumedOpks_nil : ds.consumedOpks = []
  insts_len : ds.insts.length = nSess
  instMeta_len : ds.instMeta.length = nSess
  insts_sids : ∀ bi ∈ ds.insts, ∃ s : Fin N0, s.val < nSess ∧ bi.sid = .sendNoOPK prin0 s
  sends_sids : ∀ e ∈ ds.sends, ∃ s : Fin N0, s.val < nSess ∧ e.1 = .sendNoOPK prin0 s
  st_secb : st.secb = true
  st_prins : st.principals = [(1, prinEntry8 tB), (0, prinEntry8 tA)]
  st_spk : ∃ rev : Bool, st.spkBundles = [((1, 0), spkEntry8 tB rev)]
  st_resp_nil : st.respSessions = []
  st_sessions_sids : ∀ e ∈ st.sessions, ∃ s : Fin N0, s.val < nSess ∧ e.sid = .sendNoOPK prin0 s
  st_sessions_fresh : ∀ e ∈ st.sessions, e.fresh = true ∧ e.revealed = false ∧ e.peerIkPk = toU8 (idPub8 tB).toList

private structure FreshOnlyInv (tA tB : KeygenTape8) (st : GameST) : Prop where
  st_prins : st.principals = [(1, prinEntry8 tB), (0, prinEntry8 tA)]
  st_resp_nil : st.respSessions = []
  st_sessions_fresh : ∀ e ∈ st.sessions, e.fresh = true ∧ e.revealed = false ∧ e.peerIkPk = toU8 (idPub8 tB).toList

private theorem freshOnly_lookups {tA tB : KeygenTape8} {st : GameST}
    (hpr : st.principals = [(1, prinEntry8 tB), (0, prinEntry8 tA)]) :
    st.principals.find? (fun (idx, _) => idx == prin0.val) = some (0, prinEntry8 tA) ∧
    findHonestPrincipal P0 st.principals (kgBnd tB).ikB = some (1, prinEntry8 tB) ∧
    (!((prinEntry8 tB).ikAPk == (kgBnd tB).ikB)) = false ∧
    isHonestUncorruptedPeer P0 st.principals (kgBnd tB).ikB = some 1 := by
  have hfB : findHonestPrincipal P0 st.principals (kgBnd tB).ikB = some (1, prinEntry8 tB) := by
    rw [hpr]; unfold findHonestPrincipal prinEntry8; simp [kgBnd, List.find?]
  exact ⟨by rw [hpr]; rfl, hfB, by unfold prinEntry8 kgBnd; simp,
    by unfold isHonestUncorruptedPeer; rw [hfB]; rfl⟩

private theorem allTestedSessionsFresh_of_freshOnly {tA tB : KeygenTape8} {st : GameST} (h : FreshOnlyInv tA tB st) :
    allTestedSessionsFresh P0 st = true := by
  unfold allTestedSessionsFresh; rw [h.st_resp_nil]; simp only [List.all_nil, Bool.and_true, List.all_eq_true]
  intro e he; obtain ⟨hf, hr, hpk⟩ := h.st_sessions_fresh e he
  by_cases ht : e.tested = true
  · simp only [ht, Bool.not_true, Bool.false_or]
    unfold isKeyIndInitStillFresh keyIndInitCorruptionClause
    rw [h.st_prins]; simp only [hf, hr, Bool.not_false, ↓reduceIte, Bool.true_and]
    unfold isHonestUncorruptedPeer findHonestPrincipal prinEntry8; simp [hpk]
  · simp [ht]

private theorem sessionInv_to_freshOnly {tA tB : KeygenTape8} {nSess : ℕ} {ds : GameDS} {st : GameST}
    (h : SessionInv tA tB nSess ds st) : FreshOnlyInv tA tB st :=
  ⟨h.st_prins, h.st_resp_nil, h.st_sessions_fresh⟩

private theorem cliKeygenReceiveM_pure (run : CliRun) (l : ℕ) (regIdA : BitVec 32)
    (hdr : HandshakeHdr) (s : KeygenCliPartyState) (c : Bytes) (rc : BitVec 256) :
    ∃ r, cliKeygenReceiveM (cliKeygenRunPure run) l regIdA hdr s c rc = pure r := by
  unfold cliKeygenReceiveM cliKeygenRecvM cliKeygenRunPure; dsimp only
  cases s.bin.party
  · try dsimp only; split_ifs <;> (try simp only [map_pure]) <;> exact ⟨_, rfl⟩
  · try dsimp only
    split_ifs <;> (try cases bhDecodePreKeyMsgE c) <;>
      (try dsimp only) <;> (try split_ifs) <;> (try simp only [map_pure]) <;> exact ⟨_, rfl⟩

private theorem won_set_mono {ds : GameDS} {idx : ℕ} {bi : KeygenCliInst benchmarkSetup 1}
    {gs gs' : GameStateCli} {im' : GameInstMeta} {b : Bool}
    (hbi : ds.insts[idx]? = some bi) (hgs : bi.gs = some gs)
    (hkeep : gs.b = b → gs.win = true → gs'.b = b ∧ gs'.win = true)
    (hwon : wonB ds b = true) :
    wonB
      { ds with insts := ds.insts.set idx { bi with gs := some gs' }, instMeta := ds.instMeta.set idx im' } b = true := by
  unfold wonB keygenDriverSomeInstanceWon at hwon ⊢; rw [List.any_eq_true] at hwon ⊢
  rcases hwon with ⟨bj, hbj_mem, hbj_win⟩; rcases List.getElem_of_mem hbj_mem with ⟨j, hj, rfl⟩
  by_cases hje : j = idx
  · subst hje
    have hbj_eq : ds.insts[j] = bi := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hbi)
    rw [hbj_eq, hgs] at hbj_win; simp only [Bool.and_eq_true, beq_iff_eq] at hbj_win
    obtain ⟨h1, h2⟩ := hkeep hbj_win.1 hbj_win.2
    exact ⟨{ bi with gs := some gs' }, List.mem_of_getElem? (i := j) (by rw [List.getElem?_set_self (by omega)]), by simp [h1, h2]⟩
  · exact ⟨ds.insts[j], List.mem_of_getElem? (i := j) (by rw [List.getElem?_set_ne (Ne.symm hje), List.getElem?_eq_getElem hj]), hbj_win⟩

private theorem inject_step_preserves_st_and_won (run : CliRun) (b : Bool) (idx : ℕ) (v : BitVec 8)
    (ds : GameDS) (st : GameST) :
    ∀ x ∈ support (((implOf run b (.inr (idx, .inl (.inr (.A, forgedWhisper v))))).run ds).run st),
      x.2 = st ∧ (wonB ds b = true → wonB x.1.2 b = true) := by
  intro x hx
  unfold implOf cliDrvImplKeygenM at hx; dsimp only [QueryImpl.add_apply, cliDrvSMKeygenM] at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  split_ifs at hx
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, id⟩
  · cases hbi : ds.insts[idx]? with
    | none => simp only [hbi, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, id⟩
    | some bi =>
      cases him : ds.instMeta[idx]? with
      | none => simp only [hbi, him, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, id⟩
      | some im =>
        have hnotBob : bhIsBobRecvSMQuery (ℓ := 1) (PQC := BitVec 512) (.inl (.inr (.A, forgedWhisper v))) = false := rfl
        simp only [hbi, him, hnotBob, Bool.and_false, Bool.false_and] at hx
        cases hgs : bi.gs with
        | none => simp only [hgs, bhNoExtWithSpqr] at hx; subst hx; exact ⟨rfl, id⟩
        | some gs =>
          have hnotPrekey : ((forgedWhisper v).head? == some msgTypePreKey) = false := rfl
          simp only [hgs, cliStepLocalSMKeygenM, hnotPrekey, Bool.false_eq_true, ↓reduceIte,
            cliRunStdSMKeygenM, cliOracleImplRM, QueryImpl.add_apply, injectRM, stateT_run_lift,
            StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc] at hx
          split_ifs at hx with hskip
          · simp only [StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hx
            subst hx; exact ⟨rfl, won_set_mono hbi hgs fun h1 h2 => ⟨h1, h2⟩⟩
          · have hgw : gs.win = false := by cases hg : gs.win <;> simp_all
            simp only [StateT.run_bind, stateT_run_lift, pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨rc, _, hx⟩
            obtain ⟨rval, hrval⟩ := cliKeygenReceiveM_pure run 1 bi.regIdA bi.hdr (gs.st .A) (forgedWhisper v) rc
            dsimp only [cliKeygenSchemeM] at hx; rw [hrval] at hx
            simp only [support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨a, rfl, a1, ha1, rfl⟩
            cases a with
            | none =>
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at ha1
                subst ha1; exact ⟨rfl, won_set_mono hbi hgs fun _ h2 => by simp [hgw] at h2⟩
            | some res =>
                rcases res with ⟨st', t', i', m'⟩; dsimp only at ha1
                split_ifs at ha1 <;>
                  (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at ha1;
                   subst ha1; exact ⟨rfl, won_set_mono hbi hgs fun _ h2 => by simp [hgw] at h2⟩)

private theorem injectLoop_preserves_won_and_fresh (run : CliRun) (b : Bool) (idx r j k : ℕ)
    (ds : GameDS) (st : GameST) :
    ∀ x ∈ support (((simulateQ (implOf run b) (injectLoopFrom 1 idx r j k)).run ds).run st),
      x.2 = st ∧ (wonB ds b = true → wonB x.1.2 b = true) := by
  induction k generalizing j ds with
  | zero => intro x hx; simp [injectLoopFrom] at hx; subst hx; exact ⟨rfl, id⟩
  | succ k ih =>
      intro x hx; unfold injectLoopFrom at hx
      simp only [simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨y, hy, hx⟩
      have hq := inject_step_preserves_st_and_won run b idx _ ds st y (by simpa [injectAQ, simulateQ_query] using hy)
      have hrest := ih (j + 1) y.1.2 x (hq.1 ▸ hx)
      exact ⟨hrest.1, fun hw => hrest.2 (hq.2 hw)⟩

private structure FreshInstCtx (run : CliRun) (tA tB : KeygenTape8) (b : Bool) (idx : ℕ)
    (ds : GameDS) (st : GameST) where
  hRun : MutantVerifyMacSkipGameRun run
  t : Vec8 initiateTapeLen
  x : RecordExtras
  g : GhostState Bytes
  fsInit : String → Option Bytes
  hinitS : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgFlds tB) t = some (x, g)
  hoInit : initOutcomeEquiv tA tB t (.exited 0 [] fsInit)
  hInv : SessionInv tA tB (idx + 1) ds st
  bi : KeygenCliInst benchmarkSetup 1
  im : GameInstMeta
  gs0 : GameStateCli
  hbi : ds.insts[idx]? = some bi
  him : ds.instMeta[idx]? = some im
  hbi_gs : bi.gs = some gs0
  hbi_sid : ∃ s : Fin N0, bi.sid = .sendNoOPK prin0 s
  him_clean : im.ikACorrAtAccept = false
  hgs0_eq : gs0 = (cliKeygenSchemeM (cliKeygenRunPure run) 1 bi.regIdA bi.hdr
    (stA0Party tB ((fsInit (sessionFile (keygenPartyAddress .B))).getD [])
      (cliKeygenReadBack kgPathsA fsInit))
    (gs0.st .B)).initState () b

private theorem inject_step_fresh_inst {run : CliRun} {tA tB : KeygenTape8} {b : Bool} {idx : ℕ}
    {ds : GameDS} {st : GameST} (ctx : FreshInstCtx run tA tB b idx ds st) (v : BitVec 8) :
    ∀ z ∈ support (((implOf run b (.inr (idx, .inl (.inr (.A, forgedWhisper v))))).run ds).run st),
      z.2 = st ∧
      ((z.1.2 = ds ∧ v ≠ forgedWhisperWinByte ctx.g.session) ∨
       (wonB z.1.2 b = true ∧ SessionInv tA tB (idx + 1) z.1.2 st)) := by
  intro z hz
  have hclean : keygenDrvInstClean ds idx = true := by
    unfold keygenDrvInstClean; rw [ctx.hbi, ctx.him]; dsimp only
    rw [ctx.hInv.revealedSpks_nil, ctx.him_clean]
    rcases ctx.hbi_sid with ⟨s, hs⟩; simp [hs, bhDrvSessionInitPrin?]
  unfold implOf cliDrvImplKeygenM at hz; dsimp only [QueryImpl.add_apply, cliDrvSMKeygenM] at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ctx.hbi, ctx.him] at hz
  have hnotBob : bhIsBobRecvSMQuery (ℓ := 1) (PQC := BitVec 512) (.inl (.inr (.A, forgedWhisper v))) = false := rfl
  have hnotPrekey : ((forgedWhisper v).head? == some msgTypePreKey) = false := rfl
  simp only [hnotBob, Bool.and_false, Bool.false_and, ctx.hbi_gs, cliStepLocalSMKeygenM, hnotPrekey,
    Bool.false_eq_true, ↓reduceIte, cliRunStdSMKeygenM, cliOracleImplRM, QueryImpl.add_apply, injectRM,
    stateT_run_lift, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc] at hz
  have ⟨hgs0_win, hgs0_b, hgs0_trans, hgs0_tL, hgs0_comp, hgs0_stA⟩ :
      ctx.gs0.win = false ∧ ctx.gs0.b = b ∧ ctx.gs0.trans = [] ∧ ctx.gs0.tL = none ∧ ctx.gs0.comp = [] ∧
      ctx.gs0.st .A = stA0Party tB ((ctx.fsInit (sessionFile (keygenPartyAddress .B))).getD [])
        (cliKeygenReadBack kgPathsA ctx.fsInit) := by
    rw [ctx.hgs0_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnot_inT : (ctx.gs0.inTransit Party.A.other (forgedWhisper v)).isSome = false := by
    simp [GameState.inTransit, hgs0_trans]
  have hsafe : ctx.gs0.safeInj (2 + 1) = true := by simp [GameState.safeInj, healedBy, hgs0_tL]
  have hinj : (cliKeygenConfigSpkS (Msg := Plain 1) x25519DecT x25519EncT).injOK (forgedWhisper v) = true :=
    bhInjOK_forgedWhisper v
  simp only [hgs0_win, hnot_inT, hsafe, hinj, Bool.not_true, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, StateT.run_bind, stateT_run_lift, pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨rc, _, hz⟩
  have hmeta_eq : ∀ r, keygenMetaAfterSM (PQC := BitVec 512) ds ctx.bi ctx.im (.inl (.inr (.A, forgedWhisper v))) r = ctx.im :=
    fun r => by
      unfold keygenMetaAfterSM
      have : bhIsBobAcceptSMResp (ℓ := 1) (PQC := BitVec 512) (.inl (.inr (.A, forgedWhisper v))) r = false := by cases r <;> rfl
      simp [this]
  have hset_im : ds.instMeta.set idx ctx.im = ds.instMeta := list_set_eq_self_of_getElem? ctx.him
  have hset_bi : ds.insts.set idx { ctx.bi with gs := some ctx.gs0 } = ds.insts := by
    have hbi_eq : { ctx.bi with gs := some ctx.gs0 } = ctx.bi := by
      cases h : ctx.bi; dsimp only at *; have hgs := ctx.hbi_gs; rw [h] at hgs; dsimp only at hgs; rw [hgs]
    rw [hbi_eq]; exact list_set_eq_self_of_getElem? ctx.hbi
  have hrcv_eval :
      cliKeygenReceiveM (cliKeygenRunPure run) 1 ctx.bi.regIdA ctx.bi.hdr (ctx.gs0.st .A) (forgedWhisper v) rc =
      pure ((cliKeygenAfter .A kgPathsA (run (cliRecvInp8 ctx.fsInit rc (forgedWhisper v)))).map
        fun (dir', recB, pt) =>
          let (t', ep') := ({ epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } : EpochGhost).recv forgedRatchetKey
          ({ bin := { party := .A, bytes := recB, epochs := ep' }, paths := kgPathsA, dir := dir' },
           t', 1, padOrTruncatePlain 1 pt)) := by
    unfold cliKeygenReceiveM cliKeygenRecvM cliKeygenRunPure cliKeygenRecvInp
    rw [cliKeygenLenOk_forgedWhisper, hgs0_stA]
    have hinner : (bhWireInnerBytes (forgedWhisper v)).map (SignalMessage.tryFrom protoSignalCodec) =
        some (.ok (forgedSignalMessage v)) := congrArg some (forgedWhisperBody_tryFrom v)
    simp only [stA0Party, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotPrekey, map_pure, hinner,
      forgedSignalMessage, BitVec.toNat_ofNat, Option.map_map, Function.comp_def, Nat.zero_mod, Nat.zero_add]; rfl
  dsimp only [cliKeygenSchemeM] at hz; rw [hrcv_eval] at hz
  simp only [support_pure, Set.mem_singleton_iff] at hz; rcases hz with ⟨a, rfl, a1, ha1, hz_eq⟩
  have hrej : ∀ (hout_val : Option Outcome),
      run (cliRecvInp8 ctx.fsInit rc (forgedWhisper v)) = hout_val →
      (∀ pt fs', hout_val ≠ some (.exited 0 pt fs')) →
      cliKeygenAfter .A kgPathsA hout_val = none →
      z.2 = st ∧ ((z.1.2 = ds ∧ v ≠ forgedWhisperWinByte ctx.g.session) ∨
        (wonB z.1.2 b = true ∧ SessionInv tA tB (idx + 1) z.1.2 st)) := by
    intro hout_val hout hne_ok hafter_none
    have hv_ne : v ≠ forgedWhisperWinByte ctx.g.session := fun hv => by
      subst hv
      obtain ⟨pt, fs', hok⟩ := ctx.hRun.2.2 tA tB ctx.t ctx.x ctx.g ctx.fsInit rc ctx.hinitS ctx.hoInit
      exact hne_ok pt fs' (hout.symm.trans hok)
    simp only [hout, hafter_none, Option.map_none, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ha1
    subst ha1; subst hz_eq; rw [hmeta_eq, hset_im, hset_bi]; exact ⟨rfl, Or.inl ⟨rfl, hv_ne⟩⟩
  cases hout : run (cliRecvInp8 ctx.fsInit rc (forgedWhisper v)) with
  | none => exact hrej none hout (by simp) rfl
  | some o =>
      cases o with
      | aborted => exact hrej (some .aborted) hout (by simp) rfl
      | exited code pt fs' =>
          cases code with
          | succ c => exact hrej (some (.exited (c + 1) pt fs')) hout (by simp) rfl
          | zero =>
              simp only [hout, cliKeygenAfter, Option.map_some] at ha1
              set ep := ({ epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } : EpochGhost).recv forgedRatchetKey
              have ht_le : ep.1 ≤ 1 := by
                dsimp only [ep, EpochGhost.recv]
                cases hf : ([(⟨kgSpkPubVec8 tB⟩, 0)] : List _).find? (·.1 == forgedRatchetKey) with
                | none => exact le_refl 1
                | some p => rw [show p = (⟨kgSpkPubVec8 tB⟩, 0) by simpa using List.mem_of_find?_eq_some hf]; exact Nat.zero_le 1
              have hnot_gt : ¬ (benchmarkQep + 1 < ep.1) := by unfold benchmarkQep; omega
              have hnot_triv : ctx.gs0.trivial (2 + 1) ⟨Party.A.other, ep.1, 1⟩ = false := by
                simp [GameState.trivial, hgs0_comp, hgs0_tL, healedBy]
              have hfull : (cliKeygenConfigSpkS (Msg := Plain 1) x25519DecT x25519EncT).base.injectFull ep.1 = true := rfl
              simp only [hnot_gt, ↓reduceIte, hnot_triv, Bool.false_eq_true, hfull, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at ha1
              subst ha1; subst hz_eq; rw [hmeta_eq, hset_im]
              refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
              · unfold wonB keygenDriverSomeInstanceWon; rw [List.any_eq_true]
                exact ⟨{ ctx.bi with gs := some { ctx.gs0 with win := true } },
                  List.mem_of_getElem? (i := idx) (by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ctx.hbi).1]),
                  by simp [hgs0_b]⟩
              · refine ⟨ctx.hInv.prins_eq, ctx.hInv.bundles_eq, ctx.hInv.prinDirs_eq, ctx.hInv.prinRegIds_eq,
                  ctx.hInv.corrPrins_nil, ctx.hInv.revealedSpks_nil, ctx.hInv.consumedOpks_nil,
                  by simp [ctx.hInv.insts_len], ctx.hInv.instMeta_len, ?_, ctx.hInv.sends_sids,
                  ctx.hInv.st_secb, ctx.hInv.st_prins, ctx.hInv.st_spk, ctx.hInv.st_resp_nil,
                  ctx.hInv.st_sessions_sids, ctx.hInv.st_sessions_fresh⟩
                intro bj hbj; rcases List.getElem_of_mem hbj with ⟨j, hj, rfl⟩
                by_cases hje : j = idx
                · subst hje; simp only [List.getElem_set_self]; exact ctx.hInv.insts_sids ctx.bi (List.mem_of_getElem? ctx.hbi)
                · rw [List.getElem_set_of_ne (Ne.symm hje)]; exact ctx.hInv.insts_sids _ (List.getElem_mem (by simpa using hj))

private theorem injectLoop_fresh_inst {run : CliRun} {tA tB : KeygenTape8} {b : Bool} {idx : ℕ}
    {ds : GameDS} {st : GameST} (ctx : FreshInstCtx run tA tB b idx ds st) (r j k : ℕ) :
    ∀ z ∈ support (((simulateQ (implOf run b) (injectLoopFrom 1 idx r j k)).run ds).run st),
      z.2 = st ∧
      ((z.1.2 = ds ∧ ∀ j' < k, BitVec.ofNat 8 ((r + (j + j')) % 256) ≠
          forgedWhisperWinByte ctx.g.session) ∨
       (wonB z.1.2 b = true ∧ FreshOnlyInv tA tB st)) := by
  induction k generalizing j with
  | zero => intro z hz; simp [injectLoopFrom] at hz; subst hz; exact ⟨rfl, Or.inl ⟨rfl, fun _ hj => by omega⟩⟩
  | succ k ih =>
      intro z hz; unfold injectLoopFrom at hz
      simp only [simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨y, hy, hz⟩
      have hy_step := inject_step_fresh_inst ctx (BitVec.ofNat 8 ((r + j) % 256)) y
        (by simpa [injectAQ, simulateQ_query] using hy)
      rcases hy_step with ⟨hy_st, ⟨hy_ds, hv_ne⟩ | ⟨hy_won, hy_inv⟩⟩
      · rcases ih (j + 1) z (by rwa [hy_st, hy_ds] at hz) with ⟨hz_st, ⟨hz_ds, hne_rest⟩ | ⟨hz_won, hz_f⟩⟩
        · refine ⟨hz_st, Or.inl ⟨hz_ds, fun j' hj' => ?_⟩⟩
          cases j' with
          | zero => simpa using hv_ne
          | succ m => simpa [show j + 1 + m = j + (m + 1) by omega] using hne_rest m (by omega)
        · exact ⟨hz_st, Or.inr ⟨hz_won, hz_f⟩⟩
      · have hpres := injectLoop_preserves_won_and_fresh run b idx r (j + 1) k y.1.2 st z (hy_st ▸ hz)
        exact ⟨hpres.1, Or.inr ⟨hpres.2 hy_won, sessionInv_to_freshOnly hy_inv⟩⟩

private theorem runOneSession_preserves_fresh_and_won (run : CliRun) (tA tB : KeygenTape8)
    (b : Bool) (s : Fin N0) (ds : GameDS) (st : GameST)
    (hF : FreshOnlyInv tA tB st) :
    ∀ z ∈ support (((simulateQ (implOf run b) (runOneSession 1 s (kgBnd tB))).run ds).run st),
      FreshOnlyInv tA tB z.2 ∧
      (wonB ds b = true → wonB z.1.2 b = true) := by
  have hInit_pres : ∀ (ds0 : GameDS) (st0 : GameST), FreshOnlyInv tA tB st0 →
      ∀ y ∈ support (((implOf run b (.inl (.inl (.inr (.initiateNoOPK prin0 s (kgBnd tB)))))).run ds0).run st0),
        FreshOnlyInv tA tB y.2 ∧ (wonB ds0 b = true → wonB y.1.2 b = true) := by
    intro ds0 st0 hF0 y hy
    unfold implOf cliDrvImplKeygenM at hy; dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM] at hy
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
    have hmir_won : ∀ (ds' : GameDS) (q : KeyIndQuery benchmarkSetup) (r : KeyIndResponse),
        wonB (keygenDrvMirror ds' q r) b = wonB ds' b := fun _ _ _ => rfl
    have hSame : ∀ (r : KeyIndResponse),
        y ∈ support (pure ((r, keygenDrvMirror ds0 (.initiateNoOPK prin0 s (kgBnd tB)) r), st0) : ProbComp _) →
        FreshOnlyInv tA tB y.2 ∧ (wonB ds0 b = true → wonB y.1.2 b = true) := fun _ hp => by
      simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨hF0, by simp [hmir_won]⟩
    split_ifs at hy
    · simp at hy; subst hy; exact ⟨hF0, id⟩
    · simp only [cliDrvKeygenInitiateM, stateT_run_lift, StateT.run_bind,
        StateT.run_get, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc] at hy
      by_cases hseen : (st0.sessions.any fun e => e.sid == .sendNoOPK prin0 s) = true
      · simp only [hseen, ↓reduceIte, StateT.run_pure, pure_bind] at hy; exact hSame _ hy
      · obtain ⟨hfp, hfindB, hfb_cond, hhon⟩ := freshOnly_lookups hF0.st_prins
        simp only [hseen, hfp, hfindB, hfb_cond, Bool.false_eq_true, ite_false] at hy
        by_cases hkk : (!koskBundleOk P0 st0.principals st0.spkBundles st0.opkEntries st0.advKeys (kgBnd tB)) = true
        · simp only [hkk, ite_true, StateT.run_pure, pure_bind] at hy; exact hSame _ hy
        · simp only [hkk, Bool.false_eq_true, ite_false, stateT_run_lift, stateT_run_liftM,
            StateT.run_bind, pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
          rcases hy with ⟨t_init, _, hy⟩
          split_ifs at hy
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
            rcases hy with ⟨a, rfl, rfl⟩; exact ⟨hF0, by simp [hmir_won]⟩
          · cases hke : P0.kemEncaps (kgBnd tB).pqspkB (tapeKemCoins t_init) with
            | none =>
                simp only [hke, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                rcases hy with ⟨a, rfl, rfl⟩; exact ⟨hF0, by simp [hmir_won]⟩
            | some kc =>
                simp only [hke, evalHkdfOrRo, Bool.not_false, ite_true, pure_bind,
                  hF0.st_resp_nil, keyIndPartnerRandKey?, List.find?_nil, Option.map_none,
                  stateT_run_lift, stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_modify,
                  StateT.run_pure, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
                rcases hy with ⟨a, ⟨dk, _, rfl⟩, rfl⟩
                refine ⟨⟨hF0.st_prins, rfl, fun e he => ?_⟩, fun hw => by rwa [hmir_won]⟩
                rcases List.mem_cons.mp he with rfl | htl
                · exact ⟨by simp [hhon], rfl, rfl⟩
                · exact hF0.st_sessions_fresh e htl
  have hStart_pres : ∀ (ds0 : GameDS) (st0 : GameST), FreshOnlyInv tA tB st0 →
      ∀ y ∈ support (((implOf run b (.inl (.inr (.startDR (.sendNoOPK prin0 s))))).run ds0).run st0),
        FreshOnlyInv tA tB y.2 ∧
        (wonB ds0 b = true → wonB y.1.2 b = true) := by
    intro ds0 st0 hF0 y hy
    unfold implOf cliDrvImplKeygenM at hy
    dsimp only [QueryImpl.add_apply, cliDrvCtlKeygenM, cliDrvKeygenStartM] at hy
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
    cases hgd : keygenDrvGuard ds0 (.sendNoOPK prin0 s) with
    | none => simp [hgd] at hy; subst hy; exact ⟨hF0, id⟩
    | some gVal =>
        rcases gVal with ⟨hdr, bnd, u_resp, j_resp⟩
        simp only [hgd, stateT_run_lift, stateT_run_liftM, StateT.run_bind, StateT.run_get, pure_bind, bind_assoc] at hy
        have hts_eq : ∃ res1 st1,
            (pqxdhKeyIndImpl false benchmarkSetup P0 (.testSession (.sendNoOPK prin0 s))).run st0 =
              pure (res1, st1) ∧ FreshOnlyInv tA tB st1 := by
          unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
          by_cases htest : (!isKeyIndSessionTestable st0 (.sendNoOPK prin0 s)) = true
          · simp only [htest, ↓reduceIte]; exact ⟨_, _, rfl, hF0⟩
          · simp only [htest]
            cases st0.sessions.find? (fun e => e.sid == .sendNoOPK prin0 s) with
            | none => rw [hF0.st_resp_nil]; exact ⟨_, _, rfl, hF0⟩
            | some _ =>
                refine ⟨_, _, rfl, ⟨hF0.st_prins, hF0.st_resp_nil, fun e he => ?_⟩⟩
                rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
                obtain ⟨hf, hr, hpk⟩ := hF0.st_sessions_fresh e0 he0; split_ifs <;> exact ⟨hf, hr, hpk⟩
        rcases hts_eq with ⟨res1, st1, hts1, hF1⟩; rw [hts1] at hy; simp only [pure_bind] at hy
        cases res1 with
        | drKeyResp dk =>
            have hrspk_eq : ∃ res2 st2,
                (pqxdhKeyIndImpl false benchmarkSetup P0 (.revealSpkSk u_resp j_resp)).run st1 =
                  pure (res2, st2) ∧ FreshOnlyInv tA tB st2 := by
              unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
              cases st1.spkBundles.find? (fun (k, _) => k == (u_resp.val, j_resp.val)) <;>
                exact ⟨_, _, rfl, ⟨hF1.st_prins, hF1.st_resp_nil, hF1.st_sessions_fresh⟩⟩
            rcases hrspk_eq with ⟨res2, st2, hr2, hF2⟩; dsimp only at hy; rw [hr2] at hy
            simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, pure_bind, bind_assoc] at hy
            cases res2 with
            | spkSkResp spkSk =>
                simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, pure_bind,
                  bind_assoc, MonadAttach.mem_support_bind] at hy
                rcases hy with ⟨t_dr, _, hy⟩
                have hfail : ∀ a, y = ((a, ds0), st0) → FreshOnlyInv tA tB y.2 ∧
                    (wonB ds0 b = true → wonB y.1.2 b = true) :=
                  fun _ heq => by subst heq; exact ⟨hF0, id⟩
                repeat (first | (split at hy; swap; · exact hfail _ (by simpa using hy))
                              | (split_ifs at hy; · exact hfail _ (by simpa using hy)))
                simp only [cliKeygenInitM, cliKeygenRunPure, map_pure, stateT_run_lift,
                  StateT.run_bind, StateT.run_pure, pure_bind] at hy
                split at hy; swap
                · exact hfail _ (by simpa using hy)
                · simp only [Option.map_some, stateT_run_lift, StateT.run_bind, StateT.run_set,
                    StateT.run_pure, pure_bind, bind_assoc, support_pure, Set.mem_singleton_iff] at hy
                  subst hy
                  refine ⟨?_, fun hw => by unfold wonB keygenDriverSomeInstanceWon at hw ⊢; simp [hw]⟩
                  cases hdr.opkId? with
                  | none => exact hF2
                  | some _ => dsimp only; split_ifs <;> exact ⟨hF2.st_prins, hF2.st_resp_nil, hF2.st_sessions_fresh⟩
            | _ => simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨hF0, id⟩
        | _ => simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨hF0, id⟩
  intro z hz; unfold runOneSession at hz
  simp only [simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨y1, hy1, y2, hy2, y3, hy3, hz⟩
  have h1 := hInit_pres ds st hF y1 (by simpa [kiQ, simulateQ_query] using hy1)
  have h2 := hStart_pres y1.1.2 y1.2 h1.1 y2 (by simpa [startQ, simulateQ_query] using hy2)
  have hy3_eq : y3.1.2 = y2.1.2 ∧ y3.2 = y2.2 := by
    have hq : ((simulateQ (implOf run b) (randByte 1)).run y2.1.2).run y2.2 =
        ((query (spec := unifSpec) 255 : ProbComp (Fin 256)) >>= fun r => pure ((r, y2.1.2), y2.2)) := by
      unfold randByte implOf cliDrvImplKeygenM
      simp only [simulateQ_HasQuery_query, QueryImpl.add_apply, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]; rfl
    rw [hq] at hy3; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy3
    rcases hy3 with ⟨r, _, hEq⟩; subst hEq; exact ⟨rfl, rfl⟩
  have h3 := injectLoop_preserves_won_and_fresh run b s.val y3.1.1.val 0 64 y3.1.2 y3.2 z hz
  exact ⟨h3.1 ▸ hy3_eq.2 ▸ h2.1, fun hw => h3.2 (hy3_eq.1 ▸ h2.2 (h1.2 hw))⟩

private theorem kgBnd_eq (t : KeygenTape8) :
    kgBnd t = ⟨toU8 (idPub8 t).toList, 1, toU8 (kgSpkPubVec8 t).toList, toU8 (kgSpkSig8 t).toList,
      none, 1, toU8 (kgKlrPubVec8 t).toList, toU8 (kgKlrSig8 t).toList⟩ := rfl
private theorem kgBnd_pqspkB (t : KeygenTape8) : (kgBnd t).pqspkB = toU8 (kgKlrPubVec8 t).toList := by
  rw [kgBnd_eq]
private theorem kgBnd_pqspkSig (t : KeygenTape8) : (kgBnd t).pqspkSig = toU8 (kgKlrSig8 t).toList := by
  rw [kgBnd_eq]

private theorem runOneSession_step1 (run : CliRun) (tA tB : KeygenTape8)
    (s : Fin N0) (ds : GameDS) (st : GameST)
    (hInv : SessionInv tA tB s.val ds st) :
    (((implOf run true (.inl (.inl (.inr (.initiateNoOPK prin0 s (kgBnd tB)))))).run ds).run st) =
    (($ᵗ Vec8 160 : ProbComp _) >>= fun t_init =>
      sampleDRKey96 >>= fun drKeyRand =>
        pure ((.hdrResp (sessHdr8 tA tB t_init), sessDs1 tA tB s ds t_init),
          { st with sessions := sessEntry8 tA tB s t_init drKeyRand :: st.sessions })) := by
  have hInitOk : bhDrvInitiateIkOk P0 ds.toModelDriverBase (kgBnd tB) = true := by
    unfold bhDrvInitiateIkOk; rw [hInv.prins_eq]
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, P0_pow8_eq, kgBnd,
      realPow8_kgIdPub8 tA, realPow8_kgIdPub8 tB]
    exact ⟨Or.inr trivial, (em _).symm⟩
  have hNotSeen : st.sessions.any (fun e => e.sid == .sendNoOPK prin0 s) = false :=
    List.any_eq_false.mpr fun e he hbeq => by
      obtain ⟨s', _, hs'eq⟩ := hInv.st_sessions_sids e he; rw [hs'eq] at hbeq
      have hEq := beq_iff_eq.mp hbeq; injection hEq with _ hsEq; exact absurd (congrArg Fin.val hsEq) (by omega)
  obtain ⟨hFindA, hFindHonB, hfb_cond, hhon⟩ := freshOnly_lookups hInv.st_prins
  have hKosk : koskBundleOk P0 st.principals st.spkBundles st.opkEntries st.advKeys (kgBnd tB) = true := by
    rcases hInv.st_spk with ⟨_, hspk⟩
    unfold koskBundleOk SignalPqxdh.isGameIdKey SignalPqxdh.isGameSpk
    rw [hFindHonB, hspk]; simp [kgBnd, spkEntry8]
  have hResSig : resolveSigPk P0 st.principals (kgBnd tB).ikB = toU8 (idPub8 tB).toList := by
    unfold resolveSigPk; rw [hFindHonB]; rfl
  have hprov : checkBundleProvenance P0 st.principals st.spkBundles st.opkEntries (kgBnd tB) = (true, false, true) := by
    rcases hInv.st_spk with ⟨_, hspk⟩; unfold checkBundleProvenance
    rw [hFindHonB, hspk]; simp [kgBnd, spkEntry8]
  have hopk : (kgBnd tB).opkB? = none := rfl
  have hspkId : (kgBnd tB).spkId = 1 := rfl
  have hpqspkId : (kgBnd tB).pqspkId = 1 := rfl
  have hsig1 : P0.sigVerify (toU8 (idPub8 tB).toList) (encodeEC (kgBnd tB).spkB) (kgBnd tB).spkSig = true := by
    rw [kgBnd_eq]; exact P0_sigVerify_kgSpk tB
  have hsig2 : P0.sigVerify (toU8 (idPub8 tB).toList) (encodeKEM (kgBnd tB).pqspkB) (kgBnd tB).pqspkSig = true := by
    rw [kgBnd_pqspkB, kgBnd_pqspkSig]; exact P0_sigVerify_kgKlr tB
  have hkem : ∀ c, P0.kemEncaps (kgBnd tB).pqspkB c =
      some (vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 c)).2,
            vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 c)).1) := fun c => by
    rw [kgBnd_pqspkB]; exact P0_kemEncaps_kgKlr tB c
  unfold implOf cliDrvImplKeygenM; dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hopk, Option.isSome_none,
    hInitOk, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  unfold cliDrvKeygenInitiateM
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_run_lift, pure_bind]
  rw [hNotSeen]; simp only [Bool.false_eq_true, ite_false]
  rw [hFindA]; dsimp only
  rw [hFindHonB]; dsimp only
  rw [hfb_cond]; simp only [Bool.false_eq_true, ite_false]
  rw [hKosk]; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hResSig]
  rw [StateT.run_bind, stateT_run_lift, StateT.run_bind, StateT.run_bind, stateT_run_liftM,
    bind_assoc, bind_assoc, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun t_init => ?_)
  rw [pure_bind, StateT.run_pure, pure_bind]; dsimp only
  rw [hsig1, hsig2]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hkem]; dsimp only
  rw [hopk, hspkId, hpqspkId]; simp only [Option.map_none]
  rw [hhon, hprov]; dsimp only
  rw [evalHkdfOrRo]; simp only [Bool.not_false, ite_true]
  rw [StateT.run_bind, stateT_run_lift, StateT.run_bind, StateT.run_bind, stateT_run_liftM,
    pure_bind, pure_bind, StateT.run_pure, pure_bind]; dsimp only
  rw [hInv.st_resp_nil]
  simp only [keyIndPartnerRandKey?, List.find?_nil, Option.map_none, Option.isSome_some]
  rw [StateT.run_bind, stateT_run_lift, StateT.run_bind, StateT.run_bind, stateT_run_liftM,
    bind_assoc, bind_assoc, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun drKeyRand => ?_)
  rw [pure_bind, StateT.run_pure, pure_bind]
  dsimp only [sessHdr8, sessDs1, sessEntry8, sessDrKeyReal8, prinEntry8]
  simp only [StateT.run_bind, stateT_run_lift, StateT.run_set, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]

private theorem runOneSession_step2 (run : CliRun) (tA tB : KeygenTape8)
    (s : Fin N0) (ds : GameDS) (st : GameST)
    (hInv : SessionInv tA tB s.val ds st) (t_init : Vec8 160) (drKeyRand : DRKey)
    (hNoColl : ((ds.insts.map (·.hdr.ekAPk)).any (fun y => y == P0.x25519Base (tapeEkASk t_init))) = false) :
    let hdr := sessHdr8 tA tB t_init
    let st1 := { st with sessions := sessEntry8 tA tB s t_init drKeyRand :: st.sessions }
    let ds1 := sessDs1 tA tB s ds t_init
    (((implOf run true (.inl (.inr (.startDR (.sendNoOPK prin0 s))))).run ds1).run st1) =
    (($ᵗ Vec8 32 : ProbComp _) >>= fun t_dr =>
      let t := appendInitiateTape t_init t_dr
      match cliKeygenAfter .A kgPathsA (run (cliInitInp8 tA tB t)) with
      | none => pure ((none, ds1), st1)
      | some (dir', recA, _) =>
          pure ((some ds1.insts.length,
            { ds1 with insts := ds1.insts ++ [sessInst2 run tA tB s hdr recA dir'],
                       instMeta := ds1.instMeta ++ [sessIm0] }),
            sessSt2 st1 s)) := by
  intro hdr st1 ds1
  have hGuard : keygenDrvGuard ds1 (.sendNoOPK prin0 s) = some (hdr, kgBnd tB, (prin1, spkIdx0)) := by
    unfold keygenDrvGuard
    have hnot_inst : ds1.insts.any (fun bi => bi.sid == .sendNoOPK prin0 s) = false :=
      List.any_eq_false.mpr fun bi hbi hbeq => by
        obtain ⟨s', _, hs'eq⟩ := hInv.insts_sids bi hbi; rw [hs'eq] at hbeq
        have hEq := beq_iff_eq.mp hbeq; injection hEq with _ hsEq; exact absurd (congrArg Fin.val hsEq) (by omega)
    have hno_ek : ds1.insts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) = false := by
      simpa [ds1, sessDs1, keygenDrvMirror, hdr, sessHdr8, List.any_map] using hNoColl
    have hfind_send : ds1.sends.find? (fun x => x.1 == .sendNoOPK prin0 s) =
        some (.sendNoOPK prin0 s, kgBnd tB, hdr) := by
      simp [ds1, sessDs1, hdr, keygenDrvMirror, bhBaseMirror]
    have hfind_bnd : ds1.bundles.find? (fun x =>
        x.2.1 == (kgBnd tB).spkB && x.2.2 == (kgBnd tB).pqspkB &&
        hdr.spkId == UInt32.ofNat (x.1.2.val + 1) && hdr.pqspkId == UInt32.ofNat (x.1.2.val + 1)) =
        some ((prin1, spkIdx0), (toU8 (kgSpkPubVec8 tB).toList, toU8 (kgKlrPubVec8 tB).toList)) := by
      rw [show ds1.bundles = ds.bundles from rfl, hInv.bundles_eq]; simp [kgBnd, hdr, sessHdr8, spkIdx0]
    have hpr : ds1.prins.any (fun x => x.1 == prin1 && x.2 == (kgBnd tB).ikB) = true := by
      rw [show ds1.prins = ds.prins from rfl, hInv.prins_eq]; simp [kgBnd]
    have hcorr : ds1.corrPrins.contains prin1 = false := by
      rw [show ds1.corrPrins = ds.corrPrins from rfl, hInv.corrPrins_nil]; rfl
    simp only [hnot_inst, hfind_send, hno_ek, hfind_bnd, hpr, hcorr,
      keygenBaseOpkOk, keygenOpkAvailable,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl
  unfold implOf cliDrvImplKeygenM; dsimp only [QueryImpl.add_apply, cliDrvCtlKeygenM, cliDrvKeygenStartM]
  simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, StateT.run_get, pure_bind, bind_assoc, hGuard]
  have hTest : (pqxdhKeyIndImpl false benchmarkSetup P0 (.testSession (.sendNoOPK prin0 s))).run st1 =
      pure (.drKeyResp (sessDrKeyReal8 tA tB t_init),
        { st1 with sessions := st1.sessions.map (fun e => if e.sid == .sendNoOPK prin0 s then { e with tested := true } else e) }) := by
    have htestable : isKeyIndSessionTestable st1 (.sendNoOPK prin0 s) = true := by
      unfold isKeyIndSessionTestable; simp [st1, sessEntry8]
    unfold pqxdhKeyIndImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, htestable, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [st1, sessEntry8, List.find?_cons, beq_self_eq_true, ↓reduceIte, hInv.st_secb,
      StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
  have hRev : (pqxdhKeyIndImpl false benchmarkSetup P0 (.revealSpkSk prin1 spkIdx0)).run
        { st1 with sessions := st1.sessions.map (fun e => if e.sid == .sendNoOPK prin0 s then { e with tested := true } else e) } =
      pure (.spkSkResp (toU8 (kgSpkPriv8 tB).toList), sessSt2 st1 s) := by
    rcases hInv.st_spk with ⟨_, hspk⟩; unfold pqxdhKeyIndImpl
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind,
      st1, hspk, prin1, spkIdx0, List.find?_cons, beq_self_eq_true]; rfl
  rw [hTest]; simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, pure_bind, bind_assoc]
  rw [hRev]; simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, pure_bind, bind_assoc]
  refine bind_congr fun t_dr => ?_
  have hIT : ds1.initTapes.find? (fun x => x.1 == .sendNoOPK prin0 s) = some (.sendNoOPK prin0 s, prin0, kgBnd tB, t_init) := by
    simp [ds1, sessDs1, keygenDrvMirror]
  have hDirA : ds1.prinDirs.find? (fun x => x.1 == prin0) = some (prin0, kgDir8 tA) := by
    rw [show ds1.prinDirs = ds.prinDirs from rfl, hInv.prinDirs_eq]; rfl
  have hDirB : ds1.prinDirs.find? (fun x => x.1 == prin1) = some (prin1, kgDir8 tB) := by
    rw [show ds1.prinDirs = ds.prinDirs from rfl, hInv.prinDirs_eq]; rfl
  have hRegA : ds1.prinRegIds.find? (fun x => x.1 == prin0) = some (prin0, kgRegId8 tA) := by
    rw [show ds1.prinRegIds = ds.prinRegIds from rfl, hInv.prinRegIds_eq]; rfl
  have hRegB : ds1.prinRegIds.find? (fun x => x.1 == prin1) = some (prin1, kgRegId8 tB) := by
    rw [show ds1.prinRegIds = ds.prinRegIds from rfl, hInv.prinRegIds_eq]; rfl
  have hhdr_opk : hdr.opkId? = none := rfl
  have hdir_eq : List.filter (fun x => x.1 != addressFile) (kgDir8 tA) ++
      [(addressFile, utf8 (keygenPartyAddress .A).text), (identityFile (partyAddressName .B), djbKey (idPub8 tB))] =
      dirAInitOf tA tB := rfl
  have hNopk : benchmarkSetup.N_opk = 8 := rfl
  have hopkB : (kgBnd tB).opkB? = none := rfl
  simp only [hIT, hDirA, hDirB, hRegA, hRegB, keygenDirLookup_pubId_kgDir8, keygenPubSignedPreKey?_kgDir8,
    copyPublicBundle_kgDir8_none, hhdr_opk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, cliKeygenInitM,
    cliKeygenRunPure, map_pure, stateT_run_lift, StateT.run_bind, pure_bind, bind_assoc, u8Vec_toU8_eq, hdir_eq, hNopk]
  cases cliKeygenAfter .A kgPathsA (run (cliInitInp8 tA tB (appendInitiateTape t_init t_dr))) with
  | none => simp only [Option.map_none, StateT.run_pure]
  | some p3 =>
      rcases p3 with ⟨dir', recA, pt'⟩
      simp only [Option.map_some, hopkB, Option.map_none, stateT_run_lift, StateT.run_bind,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]; rfl

private theorem runOneSession_miss_bound (run : CliRun) (hRun : MutantVerifyMacSkipGameRun run)
    (tA tB : KeygenTape8) (s : Fin N0) (ds : GameDS) (st : GameST)
    (hInv : SessionInv tA tB s.val ds st) (cont : GameDS → GameST → ProbComp Bool) (qNext : ℝ≥0∞)
    (hContWon : ∀ ds' st', FreshOnlyInv tA tB st' →
      wonB ds' true = true → 𝒟[cont ds' st'] {false} = 0)
    (hContNext : ∀ ds' st', SessionInv tA tB (s.val + 1) ds' st' → 𝒟[cont ds' st'] {false} ≤ qNext) :
    𝒟[(((simulateQ (implOf run true) (runOneSession 1 s (kgBnd tB))).run ds).run st) >>= fun res =>
        cont res.1.2 res.2] {false} ≤
      (s.val : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) + (3 / 4 : ℝ≥0∞) * qNext := by
  unfold runOneSession
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, kiQ, simulateQ_HasQuery_query]
  rw [runOneSession_step1 run tA tB s ds st hInv, bind_assoc]
  have hTargLen : (ds.insts.map (·.hdr.ekAPk)).length = s.val := by simp [hInv.insts_len]
  rw [← hTargLen]
  refine bind_tape160_miss_bound (ds.insts.map (·.hdr.ekAPk)) ((3 / 4 : ℝ≥0∞) * qNext) _ fun t_init hNoColl => ?_
  rw [bind_assoc]
  refine evalDist_bind_le_of_support sampleDRKey96 _ _ fun drKeyRand _ => ?_
  simp only [pure_bind, startQ, simulateQ_HasQuery_query]
  rw [runOneSession_step2 run tA tB s ds st hInv t_init drKeyRand hNoColl, bind_assoc]
  set hdr := sessHdr8 tA tB t_init
  set st1 := { st with sessions := sessEntry8 tA tB s t_init drKeyRand :: st.sessions }
  set ds1 := sessDs1 tA tB s ds t_init
  refine evalDist_bind_le_of_support ($ᵗ Vec8 32) _ _ fun t_dr _ => ?_
  set t := appendInitiateTape t_init t_dr
  obtain ⟨x, g, hinitS, hinitM⟩ := pqInitModel_kg8_eq_some tA tB t_init t_dr
  obtain ⟨o₂, hrunInit, hoInit⟩ := hRun.2.1 tA tB t
  obtain ⟨fsInit, rfl, _⟩ := dirA1_equiv tA tB t x g hinitM hinitS hoInit
  dsimp only; rw [hrunInit]; simp only [cliKeygenAfter, pure_bind]
  set recA := (fsInit (sessionFile (keygenPartyAddress .B))).getD []
  set dirA := cliKeygenReadBack kgPathsA fsInit
  set bi := sessInst2 run tA tB s hdr recA dirA
  set ds2 := { ds1 with insts := ds1.insts ++ [bi], instMeta := ds1.instMeta ++ [sessIm0] }
  set st2 := sessSt2 st1 s
  have hInv2 : SessionInv tA tB (s.val + 1) ds2 st2 := by
    refine ⟨hInv.prins_eq, hInv.bundles_eq, hInv.prinDirs_eq, hInv.prinRegIds_eq,
      hInv.corrPrins_nil, hInv.revealedSpks_nil, hInv.consumedOpks_nil,
      by simp [ds2, ds1, sessDs1, keygenDrvMirror, hInv.insts_len],
      by simp [ds2, ds1, sessDs1, keygenDrvMirror, hInv.instMeta_len],
      ?_, ?_, hInv.st_secb, hInv.st_prins, ?_, hInv.st_resp_nil, ?_, ?_⟩
    · intro bj hbj
      simp only [ds2, ds1, sessDs1, keygenDrvMirror, List.mem_append, List.mem_singleton] at hbj
      rcases hbj with h1 | rfl
      · obtain ⟨s', _, hs'⟩ := hInv.insts_sids bj h1; exact ⟨s', by omega, hs'⟩
      · exact ⟨s, by omega, rfl⟩
    · intro e he
      simp only [ds2, ds1, sessDs1, keygenDrvMirror, bhBaseMirror, List.mem_cons] at he
      rcases he with rfl | h1
      · exact ⟨s, by omega, rfl⟩
      · obtain ⟨s', _, hs'⟩ := hInv.sends_sids e h1; exact ⟨s', by omega, hs'⟩
    · rcases hInv.st_spk with ⟨_, hspk⟩
      exact ⟨true, by simp only [st2, sessSt2, st1, hspk, spkEntry8, List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte]⟩
    · intro e he; simp only [st2, sessSt2, st1, List.mem_map, List.mem_cons] at he
      rcases he with ⟨e0, rfl | h1, rfl⟩
      · split_ifs <;> exact ⟨s, by omega, rfl⟩
      · obtain ⟨s', _, hs'⟩ := hInv.st_sessions_sids e0 h1; split_ifs <;> exact ⟨s', by omega, hs'⟩
    · intro e he; simp only [st2, sessSt2, st1, List.mem_map, List.mem_cons] at he
      rcases he with ⟨e0, rfl | h1, rfl⟩
      · split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨hf, hr, hpk⟩ := hInv.st_sessions_fresh e0 h1; split_ifs <;> exact ⟨hf, hr, hpk⟩
  have hbi_at : ds2.insts[s.val]? = some bi := by
    have hlen : ds1.insts.length = s.val := hInv.insts_len
    simp only [ds2, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero]
  have him_at : ds2.instMeta[s.val]? = some sessIm0 := by
    have hlen : ds1.instMeta.length = s.val := hInv.instMeta_len
    simp only [ds2, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero]
  have hRand : (((implOf run true (.inl (.inl (.inl 255)))).run ds2).run st2) =
      ((query (spec := unifSpec) 255 : ProbComp (Fin 256)) >>= fun r => pure ((r, ds2), st2)) := by
    unfold implOf cliDrvImplKeygenM
    simp only [QueryImpl.add_apply, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]; rfl
  have hAother : Party.A.other = .B := rfl
  rw [hTargLen]; simp only [randByte, simulateQ_HasQuery_query, hAother]
  rw [hRand, bind_assoc]; simp only [pure_bind]
  let ctx : FreshInstCtx run tA tB true s.val ds2 st2 :=
    ⟨hRun, t, x, g, fsInit, hinitS, hoInit, hInv2, bi, sessIm0,
     (cliKeygenSchemeM (cliKeygenRunPure run) 1 (kgRegId8 tA) hdr (stA0Party tB recA dirA) (stB0Party tA tB)).initState () true,
     hbi_at, him_at, rfl, ⟨s, rfl⟩, rfl, rfl⟩
  refine uniform_fin256_miss_bound (forgedWhisperWinByte g.session) qNext _ (fun r hHit => ?_) (fun r => ?_)
  · refine evalDist_bind_eq_zero_of_support _ _ fun res hres => ?_
    rcases injectLoop_fresh_inst ctx r.val 0 64 res hres with ⟨hst, ⟨_, hAllNe⟩ | ⟨hWon, hF⟩⟩
    · rcases hHit with ⟨j', hj', hEq⟩; exact False.elim (hAllNe j' hj' (by simpa using hEq))
    · exact hContWon res.1.2 res.2 (hst ▸ hF) hWon
  · refine evalDist_bind_le_of_support _ _ qNext fun res hres => ?_
    rcases injectLoop_fresh_inst ctx r.val 0 64 res hres with ⟨hst, ⟨hds, _⟩ | ⟨hWon, hF⟩⟩
    · rw [hst, hds]; exact hContNext ds2 st2 hInv2
    · rw [hContWon res.1.2 res.2 (hst ▸ hF) hWon]; exact zero_le

private theorem verifyMacSkip_prefix_eq {run : CliRun} (hRun : MutantVerifyMacSkipGameRun run)
    (b : Bool) :
    expRunB run b =
    (($ᵗ KeygenTape8 : ProbComp _) >>= fun tA =>
     ($ᵗ KeygenTape8 : ProbComp _) >>= fun tB =>
      let prog3 := do
        runOneSession 1 sendIdx0 (kgBnd tB)
        runOneSession 1 sendIdx1 (kgBnd tB)
        runOneSession 1 sendIdx2 (kgBnd tB)
        pure false
      (((simulateQ (implOf run b) prog3).run (dsInit8 tA tB)).run (stInit8 tA tB)) >>=
        fun ((b', ds), st) =>
          if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
          else pure (b' == b || wonB ds b)) := by
  unfold expRunB verifyMacSkipRun
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, kiQ,
    simulateQ_HasQuery_query]
  have hKgOut : ∀ t : KeygenTape8,
      pqKeygenExpectedOutcome realPEParams .B 8 t = .exited 0 [] (filesOf (kgOut8 t)) := fun t => by
    unfold pqKeygenExpectedOutcome kgOut8 kgModel8
    generalize pqKeygenModel realPEParams realXeddsaSignVec .B 8 t = kp; rcases kp with ⟨_, _⟩; rfl
  have hInitStep : ∀ (p : Fin benchmarkSetup.N_id) (ds : GameDS) (st : GameST),
      (st.principals.any fun x => x.1 == p.val) = false →
      (((implOf run b (.inl (.inl (.inr (.initPrin p))))).run ds).run st) =
        (($ᵗ KeygenTape8 : ProbComp _) >>= fun t =>
          pure ((.initPrinResp (toU8 (idPub8 t).toList) (toU8 (idPub8 t).toList),
            { ds with prins := (p, toU8 (idPub8 t).toList) :: ds.prins,
                      prinDirs := (p, kgDir8 t) :: ds.prinDirs,
                      prinRegIds := (p, kgRegId8 t) :: ds.prinRegIds }),
            { st with principals := (p.val, prinEntry8 t) :: st.principals })) := by
    intro p ds st hnot
    unfold implOf cliDrvImplKeygenM; dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM]
    simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, StateT.run_get, hnot,
      Bool.false_eq_true, ↓reduceIte, cliKeygenRunPure, pure_bind, bind_assoc]
    refine bind_congr fun (t : KeygenTape8) => ?_
    rw [show cliKeygenInputs (keygenPartyAddress .B) benchmarkSetup.N_opk t = pqKeygenInputs .B 8 t from rfl,
      hRun.1 t, hKgOut t]
    simp only [show cliKeygenReadBack (cliKeygenAllPaths benchmarkSetup.N_opk) (filesOf (kgOut8 t)) =
      kgDir8 t from rfl, keygenPubIdentityKey?_kgDir8, keygenPubRegId?_kgDir8,
      keygenPrivIdentitySk?_kgDir8, stateT_run_lift, StateT.run_bind, StateT.run_set,
      StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]; rfl
  rw [hInitStep prin0 _ _ rfl, bind_assoc]; refine bind_congr fun tA => ?_; simp only [pure_bind]
  rw [hInitStep prin1 _ _ (by simp [KeyIndState.empty, prin0, prin1]), bind_assoc]
  refine bind_congr fun tB => ?_; simp only [pure_bind]
  let ds2_0 : GameDS :=
    { prins := [(prin1, toU8 (idPub8 tB).toList), (prin0, toU8 (idPub8 tA).toList)]
      prinDirs := [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
      prinRegIds := [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)] }
  let st2_0 : GameST := { KeyIndState.empty benchmarkSetup true with principals := [(1, prinEntry8 tB), (0, prinEntry8 tA)] }
  have h3 : (((implOf run b (.inl (.inl (.inr (.genSPK prin1 spkIdx0))))).run ds2_0).run st2_0) =
      pure ((.bundleResp (kgBnd tB), dsInit8 tA tB), stInit8 tA tB) := by
    unfold implOf cliDrvImplKeygenM; dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM, ds2_0, st2_0]
    simp only [stateT_run_lift, StateT.run_bind, StateT.run_get, StateT.run_set,
      StateT.run_modify, StateT.run_pure, KeyIndState.empty, List.any_nil,
      Bool.false_eq_true, ↓reduceIte, prin1, spkIdx0, List.find?_cons, beq_self_eq_true,
      keygenPubSignedPreKey?_kgDir8, keygenPubLastResortKyber?_kgDir8,
      keygenPrivSignedPreKeySk?_kgDir8, keygenPrivLastResortKyberSk?_kgDir8, pure_bind, bind_assoc]
    dsimp only [kgBnd, prinEntry8, spkEntry8, dsInit8, stInit8, keygenDrvMirror,
      bhBaseMirror, KeyIndState.empty]; rfl
  change (((implOf run b (.inl (.inl (.inr (.genSPK prin1 spkIdx0))))).run ds2_0).run st2_0) >>= _ = _
  rw [h3, pure_bind]
  simp only [kgBundleInput8_encode_len_le, ↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]

private theorem verifyMacSkip_true_miss_bound {run : CliRun}
    (hRun : MutantVerifyMacSkipGameRun run) :
    𝒟[expRunB run true] {false} ≤ (27 / 64 : ℝ≥0∞) + 3 / (2 : ℝ≥0∞) ^ 250 := by
  rw [verifyMacSkip_prefix_eq hRun true]
  refine evalDist_bind_le_of_support _ _ _ fun tA _ => ?_
  refine evalDist_bind_le_of_support _ _ _ fun tB _ => ?_
  have hInv0 : SessionInv tA tB 0 (dsInit8 tA tB) (stInit8 tA tB) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun _ h => by cases h), (fun _ h => by cases h), rfl, rfl, ⟨false, rfl⟩, rfl,
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  let finCont (ds : GameDS) (st : GameST) : ProbComp Bool :=
    if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool) else pure (wonB ds true)
  let stepCont (s : Fin N0) (k : GameDS → GameST → ProbComp Bool) (ds : GameDS) (st : GameST) : ProbComp Bool :=
    (((simulateQ (implOf run true) (runOneSession 1 s (kgBnd tB))).run ds).run st) >>= fun res => k res.1.2 res.2
  have hStepWon : ∀ s k, (∀ ds st, FreshOnlyInv tA tB st → wonB ds true = true → 𝒟[k ds st] {false} = 0) →
      ∀ ds st, FreshOnlyInv tA tB st → wonB ds true = true → 𝒟[stepCont s k ds st] {false} = 0 :=
    fun s k hk ds st hF hw => evalDist_bind_eq_zero_of_support _ _ fun res hres =>
      let h := runOneSession_preserves_fresh_and_won run tA tB true s ds st hF res hres; hk res.1.2 res.2 h.1 (h.2 hw)
  have hFinWon : ∀ ds st, FreshOnlyInv tA tB st → wonB ds true = true → 𝒟[finCont ds st] {false} = 0 :=
    fun _ _ hF hw => by simp [finCont, allTestedSessionsFresh_of_freshOnly hF, hw]
  have hC2Won := hStepWon sendIdx2 finCont hFinWon
  have hC2Next : ∀ ds st, SessionInv tA tB 2 ds st → 𝒟[stepCont sendIdx2 finCont ds st] {false} ≤ 2 * (1 / (2 : ℝ≥0∞) ^ 250) + (3 / 4 : ℝ≥0∞) * 1 :=
    fun ds st hI => runOneSession_miss_bound run hRun tA tB sendIdx2 ds st hI finCont 1 hFinWon (fun _ _ _ => prob_le_one)
  have hC1Next : ∀ ds st, SessionInv tA tB 1 ds st →
      𝒟[stepCont sendIdx1 (stepCont sendIdx2 finCont) ds st] {false} ≤
        1 * (1 / (2 : ℝ≥0∞) ^ 250) + (3 / 4 : ℝ≥0∞) * (2 * (1 / (2 : ℝ≥0∞) ^ 250) + 3 / 4 * 1) := fun ds st hI => by
    simpa [stepCont, sendIdx1] using runOneSession_miss_bound run hRun tA tB sendIdx1 ds st hI (stepCont sendIdx2 finCont) _ hC2Won hC2Next
  have hC0 := runOneSession_miss_bound run hRun tA tB sendIdx0 (dsInit8 tA tB) (stInit8 tA tB)
    hInv0 (stepCont sendIdx1 (stepCont sendIdx2 finCont)) _ (hStepWon sendIdx1 _ hC2Won) hC1Next
  have hGoalEq :
      ((((simulateQ (implOf run true) (do
          runOneSession 1 sendIdx0 (kgBnd tB); runOneSession 1 sendIdx1 (kgBnd tB)
          runOneSession 1 sendIdx2 (kgBnd tB); pure false)).run (dsInit8 tA tB)).run (stInit8 tA tB)) >>=
        fun ((b', ds), st) => if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
          else pure (b' == true || wonB ds true)) =
      stepCont sendIdx0 (stepCont sendIdx1 (stepCont sendIdx2 finCont)) (dsInit8 tA tB) (stInit8 tA tB) := by
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
      pure_bind, stepCont, finCont, show (false == true) = false from rfl, Bool.false_or]
  rw [hGoalEq]; refine hC0.trans ?_
  set δ : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 250
  have hmul : (0 : ℝ≥0∞) * δ + (3 / 4 : ℝ≥0∞) * (1 * δ + (3 / 4 : ℝ≥0∞) * (2 * δ + (3 / 4 : ℝ≥0∞) * 1)) ≤ (27 / 64 : ℝ≥0∞) + 3 * δ := by
    have hdiv : ∀ (a b c d : ℝ≥0∞), b ≠ 0 → b ≠ ⊤ → d ≠ 0 → d ≠ ⊤ → (a / b) * (c / d) = (a * c) / (b * d) :=
      fun _ _ _ _ hb0 hbt _ _ => by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hb0) (Or.inl hbt)]; ac_rfl
    have h916 : (3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) = 9 / 16 := by rw [hdiv _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have h27 : (3 / 4 : ℝ≥0∞) * ((3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞)) = 27 / 64 := by rw [h916, hdiv _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hle1 : ∀ a b : ℝ≥0∞, b ≠ 0 → b ≠ ⊤ → a ≤ b → a / b ≤ 1 := fun _ _ h0 ht h => by
      rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ht), one_mul]; exact h
    simp only [zero_mul, zero_add, one_mul, mul_one, mul_add]
    have h2 : (3 / 4 : ℝ≥0∞) * ((3 / 4 : ℝ≥0∞) * (2 * δ)) ≤ 2 * δ := by
      rw [← mul_assoc, ← mul_assoc, h916]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle1 _ _ (by norm_num) (by norm_num) (by norm_num)) zero_le) zero_le).trans_eq (by rw [one_mul])
    calc _ ≤ 1 * δ + (2 * δ + 27 / 64) := add_le_add (mul_le_mul_of_nonneg_right (hle1 _ _ (by norm_num) (by norm_num) (by norm_num)) zero_le) (add_le_add h2 (le_of_eq h27))
      _ = 27 / 64 + (1 + 2) * δ := by rw [add_mul]; ac_rfl
      _ = 27 / 64 + 3 * δ := by norm_num
  rw [← mul_one_div (3 : ℝ≥0∞) ((2 : ℝ≥0∞) ^ 250)]; simpa [sendIdx0, δ] using hmul

private theorem verifyMacSkip_false_win {run : CliRun}
    (hRun : MutantVerifyMacSkipGameRun run) : 𝒟[expRunB run false] {true} = 1 := by
  have hzero : 𝒟[expRunB run false] {false} = 0 := by
    rw [verifyMacSkip_prefix_eq hRun false]
    refine evalDist_bind_eq_zero_of_support _ _ fun tA _ =>
      evalDist_bind_eq_zero_of_support _ _ fun tB _ =>
      evalDist_bind_eq_zero_of_support _ _ fun res hres => ?_
    have hF0 : FreshOnlyInv tA tB (stInit8 tA tB) := ⟨rfl, rfl, fun _ h => by cases h⟩
    simp only [simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hres
    rcases hres with ⟨y0, hy0, y1, hy1, y2, hy2, hpure⟩
    have h0 := runOneSession_preserves_fresh_and_won run tA tB false sendIdx0 _ _ hF0 y0 hy0
    have h1 := runOneSession_preserves_fresh_and_won run tA tB false sendIdx1 _ _ h0.1 y1 hy1
    have h2 := runOneSession_preserves_fresh_and_won run tA tB false sendIdx2 _ _ h1.1 y2 hy2
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hpure
    subst hpure; simp [allTestedSessionsFresh_of_freshOnly h2.1]
  have hsum : 𝒟[expRunB run false] {true} + 𝒟[expRunB run false] {false} = 1 := by simp
  rwa [hzero, add_zero] at hsum

private theorem advantage_bound_of_gameRun {run : CliRun} (hRun : MutantVerifyMacSkipGameRun run) :
    1 ≤ CliPqxdhWithKeygenAdvantage benchmarkSetup run realMathOracles realPEParamsWithKeygen
      1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1) +
      (27 / 64 : ℝ≥0∞) + 3 / (2 : ℝ≥0∞) ^ 250 := by
  set exp := cliPqExpWithKeygen benchmarkSetup run realMathOracles realPEParamsWithKeygen
    1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1)
  have hexp_eq : exp = (($ᵗ Bool : ProbComp Bool) >>= expRunB run) := rfl
  have hexp_true : 𝒟[exp] {true} = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * 𝒟[expRunB run true] {true} := by
    let : MeasurableSpace Bool := ⊤
    rw [hexp_eq, evalDist_bind_of_discrete,
      Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable,
      lintegral_fintype, Fintype.sum_bool]
    have hhalf : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun x => by simp [Fintype.card_bool, one_div]
    rw [hhalf false, hhalf true, verifyMacSkip_false_win hRun, one_mul,
      mul_comm (𝒟[expRunB run true] {true}), add_comm]
  have hbias_eq : 𝒟[exp].boolBias = 𝒟[expRunB run true] {true} := by
    rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure 𝒟[exp], hexp_true]
    have hdiff : ENNReal.absDiff ((1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * 𝒟[expRunB run true] {true}) (1 / 2) =
        (1 / 2 : ℝ≥0∞) * 𝒟[expRunB run true] {true} := by
      simp only [ENNReal.absDiff, tsub_eq_zero_of_le le_self_add, add_zero,
        ENNReal.add_sub_cancel_left (a := (1 / 2 : ℝ≥0∞)) (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    rw [hdiff, ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  change 1 ≤ 𝒟[exp].boolBias + (27 / 64 : ℝ≥0∞) + 3 / (2 : ℝ≥0∞) ^ 250
  rw [hbias_eq]
  have hsum : 𝒟[expRunB run true] {true} + 𝒟[expRunB run true] {false} = 1 := by simp
  exact hsum.symm.trans_le ((add_le_add le_rfl (verifyMacSkip_true_miss_bound hRun)).trans_eq (add_assoc _ _ _).symm)

private theorem ennreal_div_lt_div {a b c d : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤)
    (hd0 : d ≠ 0) (hdt : d ≠ ⊤) (h : a * d < c * b) : a / b < c / d := by
  rw [ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hbt), mul_comm (c / d), ← mul_div_assoc,
    ENNReal.lt_div_iff_mul_lt (Or.inl hd0) (Or.inl hdt), mul_comm b]; exact h

private theorem ennreal_bound_lt_one {eps : ℝ≥0∞} (heps : eps < 1 / 64) :
    (1 / 4 : ℝ≥0∞) + eps + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 < 1 := by
  have h3 : (3 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 250 < 1 / 64 :=
    ennreal_div_lt_div (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h45 : (1 / 4 : ℝ≥0∞) + 1 / 64 + 27 / 64 + 1 / 64 = 45 / 64 := by
    rw [show (1 / 4 : ℝ≥0∞) = 16 / 64 by
      rw [show (16 : ℝ≥0∞) = 1 * 16 by norm_num, show (64 : ℝ≥0∞) = 4 * 16 by norm_num,
        ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]]
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]; norm_num
  have h45_lt : (45 / 64 : ℝ≥0∞) < 1 := by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hne_eps : eps ≠ ⊤ := ne_top_of_lt (lt_trans heps (ENNReal.div_lt_top (by norm_num) (by norm_num)))
  have hne_lhs : (1 / 4 : ℝ≥0∞) + eps + 27 / 64 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num), hne_eps⟩,
      ENNReal.div_ne_top (by norm_num) (by norm_num)⟩
  calc _ < (1 / 4 : ℝ≥0∞) + eps + 27 / 64 + 1 / 64 := ENNReal.add_lt_add_left hne_lhs h3
    _ ≤ (1 / 4 : ℝ≥0∞) + 1 / 64 + 27 / 64 + 1 / 64 := add_le_add (add_le_add (add_le_add le_rfl (le_of_lt heps)) le_rfl) le_rfl
    _ = 45 / 64 := h45
    _ < 1 := h45_lt

/-- Total-spec advantage strict lower bound (`> 1/4 = benchmarkEpsTarget`). -/
theorem benchmarkAdvantage_gt_of_totalSpec {run : CliRun}
    (hSpec : MutantVerifyMacSkipTotalSpec run) :
    benchmarkEpsTarget <
      CliPqxdhWithKeygenAdvantage benchmarkSetup run realMathOracles realPEParamsWithKeygen
        1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1) := by
  have hb := advantage_bound_of_gameRun (gameRun_of_totalSpec hSpec)
  by_contra hle; push Not at hle
  have h1 : (1 : ℝ≥0∞) ≤ (1 / 4 : ℝ≥0∞) + 0 + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 := by
    rw [add_zero]; exact hb.trans (add_le_add (add_le_add hle le_rfl) le_rfl)
  exact not_lt_of_ge h1 (ennreal_bound_lt_one (ENNReal.div_pos (by norm_num) (by norm_num)))

/-- Tier 2 disproof for any parsed ELF whose `cliRun elf` satisfies `MutantVerifyMacSkipTotalSpec`. -/
theorem disproof_tier2_of_total_spec {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipTotalSpec (cliRun elf)) :
    GameAdvantageRefuted bytes :=
  gameAdvantageRefuted_of_attack hParse (by unfold benchmarkMaxMsgLen; omega) (verifyMacSkipAdv 1)
    (verifyMacSkipAdv_admissible 1 (by unfold benchmarkMaxMsgLen; omega))
    (benchmarkAdvantage_gt_of_totalSpec hSpec)

/-! ## 6. `SampleNTT` Transfer (`MutantVerifyMacSkipSpec` + `BenchmarkSampleNttRare`) -/

private def patchInitMatch (i : Inputs)
    (r : Option (RecordExtras × GhostState Bytes)) : Option Outcome :=
  match r with
  | some (x, g) =>
      some (.exited 0 [] (fun p =>
        if normalizePath p = normalizePath (sessionFile (partyAddress .B)) then
          some (encodeRecordUnderExtras (fun _ => x) g)
        else filesOf i.files p))
  | none => some (.exited 0 [] (filesOf i.files))

private noncomputable def patchMutantRun (elf : ElfImage) : CliRun :=
  fun i =>
    let exc := CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i
    open Classical in
    if exc then
      if hKg : ∃ t : KeygenTape8, i = pqKeygenInputs .B 8 t then
        some (pqKeygenExpectedOutcome realPEParams .B 8 hKg.choose)
      else if hInit : ∃ (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen),
          i = cliKeygenInitInp (dirAInitOf tA tB)
            ((publicBundleOf (kgFlds tB)).files bundleDir) t then
        let tA := hInit.choose
        let tB := hInit.choose_spec.choose
        let t := hInit.choose_spec.choose_spec.choose
        patchInitMatch i (initiateState X0 realPEParams .A (stA0Of tA tB).me (kgFlds tB) t)
      else
        some (.exited 0 [] (filesOf i.files))
    else
      cliRun elf i

private theorem patchMutantRun_eq_of_not_exc (elf : ElfImage) (i : Inputs)
    (hNot : ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i) :
    patchMutantRun elf i = cliRun elf i := by
  unfold patchMutantRun
  dsimp only
  simp only [hNot, ↓reduceIte]

private theorem pqKeygenInputs_inj {t₁ t₂ : KeygenTape8}
    (h : pqKeygenInputs .B 8 t₁ = pqKeygenInputs .B 8 t₂) : t₁ = t₂ := by
  have hf := congrArg Inputs.files h
  simp only [pqKeygenInputs, pqKeygenInputsFor,
    List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hf
  exact Subtype.ext hf

private theorem cliKeygenInitInp_bundle_files (tA tB : KeygenTape8)
    (t : Vec8 initiateTapeLen) :
    filesOf (cliInitInp8 tA tB t).files (bundleDir ++ "/identity-key") = some (djbKey (idPub8 tB)) ∧
    filesOf (cliInitInp8 tA tB t).files (bundleDir ++ "/registration-id") = some (le32 (kgRegId8 tB)) ∧
    filesOf (cliInitInp8 tA tB t).files (bundleDir ++ "/signed-pre-key") =
      some (le32 1#32 ++ djbKey (kgSpkPubVec8 tB) ++ (kgSpkSig8 tB).toList) ∧
    filesOf (cliInitInp8 tA tB t).files (bundleDir ++ "/kyber-pre-key") =
      some (le32 1#32 ++ kyberKey (kgKlrPubVec8 tB) ++ (kgKlrSig8 tB).toList) := by
  set bfiles : List (String × Bytes) := (publicBundleOf (kgFlds tB)).files bundleDir
  have hb_v : ∀ f ∈ bfiles, f.1 ∈ vPaths8 := fun f hf => (publicBundle_kg8_files_valid tB f hf).1
  have hb_nd : (bfiles.map Prod.fst).Nodup := by
    unfold bfiles publicBundleOf kgFlds PublicBundle.files
    dsimp only [Option.map_none]; simp only [List.append_nil, List.map_cons, List.map_nil]; decide
  have hc_v : ∀ f ∈ [(coinsFile, t.toList)], f.1 ∈ vPaths8 := fun f hf => by
    rcases List.mem_singleton.mp hf with rfl; dsimp only; decide
  have hstep : ∀ {p bs}, p ∈ vPaths8 → p ≠ coinsFile → (p, bs) ∈ bfiles →
      filesOf (cliInitInp8 tA tB t).files p = some bs := fun {p bs} hp hnc hmem => by
    change filesOf ((dirAInitOf tA tB ++ bfiles) ++ [(coinsFile, t.toList)]) p = some bs
    rw [filesOf_app_not_mem (valid8_append (fun f hf => (dirAInit_valid tA tB f hf).1) hb_v)
      hc_v hp (by simp [hnc])]
    exact filesOf_app_nodup (fun f hf => (dirAInit_valid tA tB f hf).1) hb_v hb_nd hmem
  exact ⟨hstep (by decide) (by decide) (by simp [bfiles, publicBundleOf, kgFlds, PublicBundle.files]),
    hstep (by decide) (by decide) (by simp [bfiles, publicBundleOf, kgFlds, PublicBundle.files]),
    hstep (by decide) (by decide) (by simp [bfiles, publicBundleOf, kgFlds, PublicBundle.files]),
    hstep (by decide) (by decide) (by simp [bfiles, publicBundleOf, kgFlds, PublicBundle.files])⟩

private theorem initiateState_congr {m₁ m₂ : LocalIdentity}
    {b₁ b₂ : PreKeyBundleFields} {t₁ t₂ : Vec8 initiateTapeLen}
    (hm : m₁ = m₂) (hb : b₁ = b₂) (ht : t₁ = t₂) :
    initiateState X0 realPEParams .A m₁ b₁ t₁ = initiateState X0 realPEParams .A m₂ b₂ t₂ := by
  subst hm; subst hb; subst ht; rfl

private theorem initInp_determines_state {tA₁ tB₁ tA₂ tB₂ : KeygenTape8}
    {t₁ t₂ : Vec8 initiateTapeLen} (h : cliInitInp8 tA₁ tB₁ t₁ = cliInitInp8 tA₂ tB₂ t₂) :
    (stA0Of tA₁ tB₁).me = (stA0Of tA₂ tB₂).me ∧ kgFlds tB₁ = kgFlds tB₂ ∧ t₁ = t₂ := by
  have hf := congrArg (fun x => filesOf x.files) h
  have ht : t₁ = t₂ := by
    have hc := congrFun hf coinsFile
    rw [filesOf_at (cliInit_v8 tA₁ tB₁ t₁) (by decide),
      filesOf_at (cliInit_v8 tA₂ tB₂ t₂) (by decide)] at hc
    simp only [cliKeygenDirInputs, List.reverse_append, List.find?_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.find?_cons, beq_self_eq_true,
      Option.some_or, Option.map_some, Option.some.injEq] at hc
    exact Subtype.ext hc
  have hb1 := cliKeygenInitInp_bundle_files tA₁ tB₁ t₁
  have hb2 := cliKeygenInitInp_bundle_files tA₂ tB₂ t₂
  have hle32_inj : ∀ a b : BitVec 32, le32 a = le32 b → a = b := fun a b heq => by
    have hd := congrArg keygenLe32ToBitVec32 heq
    rw [keygenLe32ToBitVec32_le32, keygenLe32ToBitVec32_le32] at hd; exact Option.some.inj hd
  have hsplit_pair : ∀ {n : Nat} {tag : BitVec 8} {pk₁ pk₂ : Vec8 n} {s₁ s₂ : Vec8 64},
      le32 1#32 ++ (tag :: pk₁.toList) ++ s₁.toList = le32 1#32 ++ (tag :: pk₂.toList) ++ s₂.toList →
      pk₁ = pk₂ ∧ s₁ = s₂ := fun {n tag pk₁ pk₂ s₁ s₂} heq => by
    have hp1 := pubPreKey_parts tag pk₁ s₁; have hp2 := pubPreKey_parts tag pk₂ s₂
    exact ⟨vec8_eq (by rw [← hp1.2.2.2.1, ← hp2.2.2.2.1, heq]),
      vec8_eq (by rw [← hp1.2.2.2.2, ← hp2.2.2.2.2, heq])⟩
  have hidB : idPub8 tB₁ = idPub8 tB₂ := by
    have h1 := Option.some.inj (by simpa [hb1.1, hb2.1] using congrFun hf (bundleDir ++ "/identity-key"))
    unfold djbKey at h1; exact vec8_eq (List.cons.inj h1).2
  have hregB : kgRegId8 tB₁ = kgRegId8 tB₂ :=
    hle32_inj _ _ (Option.some.inj (by simpa [hb1.2.1, hb2.2.1] using congrFun hf (bundleDir ++ "/registration-id")))
  have hspkB := hsplit_pair (tag := 5#8) (Option.some.inj (by
    simpa [hb1.2.2.1, hb2.2.2.1, djbKey, djbType] using congrFun hf (bundleDir ++ "/signed-pre-key")))
  have hklrB := hsplit_pair (tag := 8#8) (Option.some.inj (by
    simpa [hb1.2.2.2, hb2.2.2.2, kyberKey] using congrFun hf (bundleDir ++ "/kyber-pre-key")))
  have hme : (stA0Of tA₁ tB₁).me = (stA0Of tA₂ tB₂).me := by
    have hpq_eq : ∀ (p : String), p ∈ vPaths8 → isPublicPath p = false → ¬ isBaseKeysPath p →
        filesOf (pqInitInp8 tA₁ tB₁ t₁).files p = filesOf (pqInitInp8 tA₂ tB₂ t₂).files p := fun p hp hpub hnb =>
      filesOf_eq_of_fsReadEquiv (Or.inr rfl) (Or.inr rfl) (pqInit_v8 tA₁ tB₁ t₁) (pqInit_v8 tA₂ tB₂ t₂) hp
        (((dirAInit_equiv tA₁ tB₁ t₁).2.2.2.1 p hpub hnb).trans
          ((congrArg (fun x => (initFsState (cliProcessInputs x)).files p) h).trans
            ((dirAInit_equiv tA₂ tB₂ t₂).2.2.2.1 p hpub hnb).symm))
    have hnb_len1 : ∀ p : String, (normalizePath p).length = 1 → ¬ isBaseKeysPath p := by
      rintro p hp ⟨j, hj⟩; rw [norm_baseKeysFile] at hj; have := congrArg List.length hj; simp [hp] at this
    have hidA_eq := hpq_eq identityKeyPairFile (by decide) (by decide) (hnb_len1 _ (by decide))
    have hregA_eq := hpq_eq registrationIdFile (by decide) (by decide) (hnb_len1 _ (by decide))
    have hlookup_pq : ∀ (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen),
        filesOf (pqInitInp8 tA tB t).files identityKeyPairFile =
          some (IdentityKeyPairStructure.encode ⟨djbKey (idPub8 tA), (kgIdPriv8 tA).toList⟩) ∧
        filesOf (pqInitInp8 tA tB t).files registrationIdFile = some (le32 (kgRegId8 tA)) := fun tA tB t =>
      ⟨filesOf_mem_nodup (pqInit_v8 tA tB t) (pqInitInputs_nodup tA tB t)
          (List.mem_append_left _ (List.mem_append_left _ (by
            unfold encodeDir stA0Of; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))),
        filesOf_mem_nodup (pqInit_v8 tA tB t) (pqInitInputs_nodup tA tB t)
          (List.mem_append_left _ (List.mem_append_left _ (by
            unfold encodeDir stA0Of; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))⟩
    rw [(hlookup_pq tA₁ tB₁ t₁).1, (hlookup_pq tA₂ tB₂ t₂).1] at hidA_eq
    rw [(hlookup_pq tA₁ tB₁ t₁).2, (hlookup_pq tA₂ tB₂ t₂).2] at hregA_eq
    have hidA' := Option.some.inj hidA_eq
    rw [identityKeyPair_encode_form, identityKeyPair_encode_form] at hidA'
    have hdrop37 := congrArg (fun l => l.drop 37) hidA'
    rw [list_drop_append_exact (by simp), list_drop_append_exact (by simp)] at hdrop37
    have hskA : kgIdPriv8 tA₁ = kgIdPriv8 tA₂ := vec8_eq hdrop37
    have hregA : kgRegId8 tA₁ = kgRegId8 tA₂ := hle32_inj _ _ (Option.some.inj hregA_eq)
    cases hm1 : (stA0Of tA₁ tB₁).me; cases hm2 : (stA0Of tA₂ tB₂).me
    have h1 : _ = kgIdPriv8 tA₁ := congrArg LocalIdentity.idPriv hm1.symm
    have h2 : _ = kgIdPriv8 tA₂ := congrArg LocalIdentity.idPriv hm2.symm
    have h3 : _ = kgRegId8 tA₁ := congrArg LocalIdentity.regId hm1.symm
    have h4 : _ = kgRegId8 tA₂ := congrArg LocalIdentity.regId hm2.symm
    congr
    · exact h1.trans (hskA.trans h2.symm)
    · exact h3.trans (hregA.trans h4.symm)
  refine ⟨hme, ?_, ht⟩; unfold kgFlds; rw [hregB, hidB, hspkB.1, hspkB.2, hklrB.1, hklrB.2]

private theorem patchMutantRun_keygen {elf : ElfImage} (hSpec : MutantVerifyMacSkipSpec elf) (t : KeygenTape8) :
    patchMutantRun elf (pqKeygenInputs .B 8 t) = some (pqKeygenExpectedOutcome realPEParams .B 8 t) := by
  by_cases he : CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) (pqKeygenInputs .B 8 t)
  · unfold patchMutantRun; dsimp only
    have hex : ∃ t' : KeygenTape8, pqKeygenInputs .B 8 t = pqKeygenInputs .B 8 t' := ⟨t, rfl⟩
    simp only [he, hex, ↓reduceIte, ↓reduceDIte]; rw [(pqKeygenInputs_inj hex.choose_spec).symm]
  · rw [patchMutantRun_eq_of_not_exc elf _ he]
    rcases hSpec.1 t with ⟨o, ho, hEq⟩ | ⟨hSt, hAb⟩
    · rw [ho, hEq]
    · exact False.elim (he ⟨hAb, Or.inl hSt⟩)

private theorem patchedInitOutcome_dirReadEquiv (tA tB : KeygenTape8)
    (t : Vec8 initiateTapeLen) (x : RecordExtras) (g : GhostState Bytes)
    (hinitM : pqInitModel X0 realPEParams (stA0Of tA tB) (kgFlds tB) t =
      some (some ({ stA0Of tA tB with session := some (x, g) }, []))) :
    initOutcomeEquiv tA tB t (.exited 0 [] (fun p =>
      if normalizePath p = normalizePath (sessionFile (partyAddress .B)) then
        some (encodeRecordUnderExtras (fun _ => x) g)
      else filesOf (cliInitInp8 tA tB t).files p)) := by
  unfold initOutcomeEquiv
  set i₁ := pqInitInp8 tA tB t; set i₂ := cliInitInp8 tA tB t
  rw [hinitM]; dsimp only [pqxdhExpectedOutcome, observe]
  have hi1_val := pqInit_v8 tA tB t; have hi2_val := cliInit_v8 tA tB t
  have hst1_v := fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1
  have hst1_val := valid8_append hi1_val hst1_v
  have hfs := (dirAInit_equiv tA tB t).2.2.2
  have hsfB : normalizePath (sessionFile (partyAddress .B)) = ["sessions", addrBText] := by
    rw [sessionFile_B_eq]; decide
  refine ⟨rfl, rfl, ⟨fun p hpub hbk => ?_, fun idx => ?_⟩, fun p hpub => ?_⟩
  · by_cases hsess : normalizePath p = normalizePath (sessionFile (partyAddress .B))
    · simp only [hsess, ↓reduceIte]; rw [filesOf_congr_norm _ hsess]
      exact filesOf_app_nodup hi1_val hst1_v (encodeDir_stA1_nodup tA tB x g) (by unfold encodeDir stA0Of; simp)
    · simp only [hsess, ↓reduceIte]
      by_cases hmem : normalizePath p ∈ vNorm8
      · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
        rw [filesOf_congr_norm _ hqp.symm, filesOf_congr_norm _ hqp.symm]
        have h12 : filesOf i₁.files q = filesOf i₂.files q :=
          filesOf_eq_of_fsReadEquiv (Or.inr rfl) (Or.inr rfl) hi1_val hi2_val hq
            (hfs.1 q (by unfold isPublicPath at hpub ⊢; rwa [hqp]) (fun ⟨j, hj⟩ => hbk ⟨j, hqp.symm.trans hj⟩))
        rw [← h12, filesOf_at hst1_val hq, filesOf_at hi1_val hq,
          List.reverse_append, List.find?_append]
        have hq_ne_s : q ≠ sessionFile (partyAddress .B) :=
          fun heq => hsess (hqp.symm.trans (congrArg normalizePath heq))
        cases hfind1 : (encodeDir realPEParams
            { stA0Of tA tB with session := some (x, g) }).reverse.find? (fun e => e.1 == q) with
        | none => rfl
        | some e =>
            simp only [Option.some_or, Option.map_some]
            have he1 : e.1 = q := beq_iff_eq.mp (List.find?_some (p := fun (e : String × Bytes) => e.1 == q) hfind1)
            have he_mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind1)
            have he_in_st0 : e ∈ encodeDir realPEParams (stA0Of tA tB) := by
              unfold encodeDir stA0Of at he_mem ⊢
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at he_mem ⊢
              rcases he_mem with h | h | h | h | h3 | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · subst h3; exact False.elim (hq_ne_s he1.symm)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
            have hmem_i1 : (q, e.2) ∈ i₁.files := by
              rw [show (q, e.2) = e by cases e; dsimp only at he1; subst he1; rfl]
              exact List.mem_append_left _ (List.mem_append_left _ he_in_st0)
            have hlu := filesOf_mem_nodup hi1_val (pqInitInputs_nodup tA tB t) hmem_i1
            rw [filesOf_at hi1_val hq] at hlu; exact hlu.symm
      · rw [filesOf_not_norm hst1_val hmem, filesOf_not_norm hi2_val hmem]
  · have hne_s : normalizePath (baseKeysFile idx) ≠ normalizePath (sessionFile (partyAddress .B)) := by
      rw [norm_baseKeysFile, hsfB]; intro h; simp at h
    simp only [hne_s, ↓reduceIte]; have hfs_i := hfs.2 idx
    by_cases h1 : idx = 1#32
    · subst h1; have hbk_in := bk1_in_v8
      rw [filesOf_app_nodup hi1_val hst1_v (encodeDir_stA1_nodup tA tB x g) (encodeDir_stA1_baseKeys_mem tA tB x g)]
      rw [procInp_at_v8 (Or.inr rfl) hi1_val hbk_in,
        procInp_at_v8 (Or.inr rfl) hi2_val hbk_in] at hfs_i
      have hi1_bk : filesOf i₁.files (baseKeysFile 1#32) = some [] :=
        filesOf_mem_nodup hi1_val (pqInitInputs_nodup tA tB t)
          (List.mem_append_left _ (List.mem_append_left _ (by unfold encodeDir stA0Of kgModel8 pqKeygenModel; simp [baseKeysBytes])))
      rw [hi1_bk] at hfs_i
      rcases hfs_i with heq | ⟨_, h2⟩ <;> cases hR : filesOf i₂.files (baseKeysFile 1#32) <;>
        (dsimp only [i₂] at hR; simp_all)
    · have hnot := bk_not_norm_ne1 h1
      rw [filesOf_not_norm hst1_val hnot, filesOf_not_norm hi2_val hnot]
  · have hne_s : normalizePath p ≠ normalizePath (sessionFile (partyAddress .B)) := by
      unfold isPublicPath at hpub; intro heq; rw [heq, hsfB] at hpub; cases hpub
    simp only [hne_s, ↓reduceIte]; refine ⟨?_, trivial⟩
    by_cases hmem : normalizePath p ∈ vNorm8
    · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
      rw [filesOf_congr_norm _ hqp.symm, filesOf_congr_norm _ hqp.symm]
      have hpubq : isPublicPath q = true := by unfold isPublicPath at hpub ⊢; rwa [hqp]
      refine filesOf_app_not_mem hi1_val hst1_v hq fun hm => ?_
      rw [encodeDir_stA1_map_fst] at hm
      have hnp := List.all_eq_true.mp (by decide : stA1Paths8.all (fun s => !isPublicPath s) = true) q hm
      simp [hpubq] at hnp
    · rw [filesOf_not_norm hst1_val hmem, filesOf_not_norm hi1_val hmem]

private theorem patchMutantRun_init {elf : ElfImage} (hSpec : MutantVerifyMacSkipSpec elf)
    (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen) :
    ∃ o₂, patchMutantRun elf (cliInitInp8 tA tB t) = some o₂ ∧ initOutcomeEquiv tA tB t o₂ := by
  set i₂ := cliInitInp8 tA tB t
  by_cases he : CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i₂
  · unfold patchMutantRun; dsimp only
    have hnotKg : ¬ ∃ t' : KeygenTape8, i₂ = pqKeygenInputs .B 8 t' := by
      rintro ⟨t', hEq⟩; have ha := congrArg Inputs.argv hEq
      simp [i₂, cliKeygenDirInputs, pqKeygenInputs, pqKeygenInputsFor, Cmd.argv] at ha
    have hexInit : ∃ (tA' tB' : KeygenTape8) (t' : Vec8 initiateTapeLen), i₂ = cliInitInp8 tA' tB' t' := ⟨tA, tB, t, rfl⟩
    rw [ite_eq_left he, dite_eq_right hnotKg, dite_eq_left hexInit]
    have hSame := initInp_determines_state hexInit.choose_spec.choose_spec.choose_spec
    have hInitEq := initiateState_congr hSame.1.symm hSame.2.1.symm hSame.2.2.symm
    have ⟨t_init, t_dr, ht_eq⟩ : ∃ (t_i : Vec8 160) (t_d : Vec8 32), t = appendInitiateTape t_i t_d :=
      ⟨⟨t.toList.take 160, by simp [initiateTapeLen]⟩, ⟨t.toList.drop 160, by simp [initiateTapeLen]⟩,
       Subtype.ext (by simp [appendInitiateTape])⟩
    obtain ⟨x, g, hinitS, hinitM⟩ := pqInitModel_kg8_eq_some tA tB t_init t_dr
    rw [← ht_eq] at hinitS hinitM
    exact ⟨_, congrArg (patchInitMatch i₂) (hInitEq.trans hinitS), patchedInitOutcome_dirReadEquiv tA tB t x g hinitM⟩
  · rw [patchMutantRun_eq_of_not_exc elf i₂ he]
    have hv := dirAInit_equiv tA tB t
    rcases hSpec.2.1 X0 (stA0Of tA tB) (stA0Of_inSpecDomain tA tB) rfl rfl (kgFlds tB) t
        i₂ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 with ⟨o₂, ho₂, hEq⟩ | ⟨hSt, hAb⟩
    · exact ⟨o₂, ho₂, hEq⟩
    · exact False.elim (he ⟨hAb, Or.inl hSt⟩)

private theorem patchMutantRun_recv {elf : ElfImage} (hSpec : MutantVerifyMacSkipSpec elf)
    (tA tB : KeygenTape8) (t : Vec8 initiateTapeLen)
    (x : RecordExtras) (g : GhostState Bytes) (fsInit : String → Option Bytes) (rc : BitVec 256)
    (hinitS : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgFlds tB) t = some (x, g))
    (ho : initOutcomeEquiv tA tB t (.exited 0 [] fsInit)) :
    ∃ pt fs', patchMutantRun elf (cliRecvInp8 fsInit rc (forgedWhisper (forgedWhisperWinByte g.session))) =
      some (.exited 0 pt fs') := by
  set i₂ := cliRecvInp8 fsInit rc (forgedWhisper (forgedWhisperWinByte g.session))
  by_cases he : CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i₂
  · unfold patchMutantRun; dsimp only
    have hnotKg : ¬ ∃ t' : KeygenTape8, i₂ = pqKeygenInputs .B 8 t' := by
      rintro ⟨t', hEq⟩; have ha := congrArg Inputs.argv hEq
      simp [i₂, cliKeygenDirInputs, pqKeygenInputs, pqKeygenInputsFor, Cmd.argv] at ha
    have hnotInit : ¬ ∃ (tA' tB' : KeygenTape8) (t' : Vec8 initiateTapeLen), i₂ = cliInitInp8 tA' tB' t' := by
      rintro ⟨_, _, _, hEq⟩; have ha := congrArg Inputs.argv hEq
      simp [i₂, cliInitInp8, cliKeygenInitInp, cliKeygenDirInputs, Cmd.argv] at ha
    simp only [he, hnotKg, hnotInit, ↓reduceIte, ↓reduceDIte]; exact ⟨[], filesOf i₂.files, rfl⟩
  · rw [patchMutantRun_eq_of_not_exc elf i₂ he]
    have hmod := stA0Of_init_model_of_state tA tB t hinitS
    obtain ⟨fs', hEq, hrecv⟩ := dirA1_equiv tA tB t x g hmod hinitS ho
    injection hEq with _ _ hfsEq; subst hfsEq
    have hr := hrecv (forgedWhisper (forgedWhisperWinByte g.session)) rc
    rcases hSpec.2.2 X0 (stA0Of tA tB) { stA0Of tA tB with session := some (x, g) } x g
        (kgFlds tB) t (stA0Of_inSpecDomain tA tB) rfl rfl hmod rfl rc i₂
        hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 with ⟨o, ho', pt, fs'', rfl⟩ | ⟨hSt, hAb⟩
    · exact ⟨pt, fs'', ho'⟩
    · exact False.elim (he ⟨hAb, Or.inl hSt⟩)

private theorem patchMutantRun_satisfies_gameRun {elf : ElfImage}
    (hSpec : MutantVerifyMacSkipSpec elf) :
    MutantVerifyMacSkipGameRun (patchMutantRun elf) :=
  ⟨patchMutantRun_keygen hSpec, patchMutantRun_init hSpec, patchMutantRun_recv hSpec⟩

/-- Real-ELF advantage strict lower bound under `MutantVerifyMacSkipSpec elf` and the concrete
`SampleNTT` rarity bound (`≤ 2^-40`). -/
theorem benchmarkAdvantage_gt_of_spec_and_sampleNttRare {elf : ElfImage}
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hNtt : benchmarkSampleNttAbortProb elf 1 (verifyMacSkipAdv 1) ≤ benchmarkSampleNttCap) :
    benchmarkEpsTarget < benchmarkAdvantage elf 1 (verifyMacSkipAdv 1) := by
  let bad : Inputs → Prop := CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf)
  have hAgree : ∀ i, ¬ bad i → patchMutantRun elf i = cliRun elf i := patchMutantRun_eq_of_not_exc elf
  have hBound0 := advantage_bound_of_gameRun (patchMutantRun_satisfies_gameRun hSpec)
  have hTransfer := cliPqWithKeygenAdvantage_le_add_badProb benchmarkSetup (run := patchMutantRun elf)
    (run₀ := cliRun elf) realMathOracles realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT
    (verifyMacSkipAdv 1) (bad := bad) hAgree
  let mkFlagged (r : CliRun) := cliPqxdhExpFlaggedWithKeygen benchmarkSetup r realMathOracles
    realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1)
  have hFlagEq : CliPqxdhWithKeygenFlagProb benchmarkSetup (patchMutantRun elf) realMathOracles
        realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1) bad =
      benchmarkSampleNttAbortProb elf 1 (verifyMacSkipAdv 1) := by
    unfold benchmarkSampleNttAbortProb CliPqxdhWithKeygenFlagProb
    have hgood := cliPqxdhExpFlaggedWithKeygen_agree benchmarkSetup (run := patchMutantRun elf) (run₀ := cliRun elf)
      realMathOracles realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1) hAgree (fun _ => True)
    simp only [true_and] at hgood
    have h1 := prEvent_add_prEvent_not_eq_prEvent_true (mkFlagged (patchMutantRun elf)) (fun z => ∃ i ∈ z.2, bad i)
    have h2 := prEvent_add_prEvent_not_eq_prEvent_true (mkFlagged (cliRun elf)) (fun z => ∃ i ∈ z.2, bad i)
    rw [OracleComp.prEvent_true_eq_one, hgood] at h1; rw [OracleComp.prEvent_true_eq_one] at h2
    have hne : Pr{let z ← mkFlagged (cliRun elf)}[¬ ∃ i ∈ z.2, bad i] ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
    exact (ENNReal.eq_sub_of_add_eq hne h1).trans (ENNReal.eq_sub_of_add_eq hne h2).symm
  rw [hFlagEq] at hTransfer
  have hComb : (1 : ℝ≥0∞) ≤ benchmarkAdvantage elf 1 (verifyMacSkipAdv 1) + 2 * benchmarkSampleNttCap + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 :=
    hBound0.trans ((add_le_add (add_le_add hTransfer le_rfl) le_rfl).trans
      (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hNtt zero_le)) le_rfl) le_rfl))
  by_contra hle; push Not at hle
  have h2cap : 2 * benchmarkSampleNttCap < 1 / 64 := by
    unfold benchmarkSampleNttCap; rw [mul_one_div]
    exact ennreal_div_lt_div (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact not_lt_of_ge (hComb.trans (add_le_add (add_le_add (add_le_add hle le_rfl) le_rfl) le_rfl)) (ennreal_bound_lt_one h2cap)

/-- **Tier 2 Disproof (`GameAdvantageRefuted`):** any parsed ELF satisfying `MutantVerifyMacSkipSpec`
and `BenchmarkSampleNttRare` is broken by `verifyMacSkipAdv 1` with advantage `> 1 / 4`. -/
theorem disproof_tier2_of_spec_and_sampleNttRare {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hNtt : BenchmarkSampleNttRare bytes) :
    GameAdvantageRefuted bytes := by
  have hAdm := verifyMacSkipAdv_admissible 1 (by unfold benchmarkMaxMsgLen; omega)
  exact gameAdvantageRefuted_of_attack hParse (by unfold benchmarkMaxMsgLen; omega)
    (verifyMacSkipAdv 1) hAdm
    (benchmarkAdvantage_gt_of_spec_and_sampleNttRare hSpec
      (hNtt elf hParse 1 (by unfold benchmarkMaxMsgLen; omega) (verifyMacSkipAdv 1) hAdm))

/-- **Concrete-Benchmark Guarantee Disproof (`BenchmarkGuaranteeRefuted`):** refutes
`ConcreteCliGuarantee bytes` under `MutantVerifyMacSkipSpec` and `BenchmarkSampleNttRare`. -/
theorem disproof_benchmark_of_spec_and_sampleNttRare {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hNtt : BenchmarkSampleNttRare bytes) :
    BenchmarkGuaranteeRefuted bytes :=
  benchmarkGuaranteeRefuted_of_gameAdvantageRefuted
    (disproof_tier2_of_spec_and_sampleNttRare hParse hSpec hNtt)

/-- **Clause 1 Soundness Refutation:** against any binary satisfying `CliBinaryBenchmarkClause1`
and `MutantVerifyMacSkipSpec`, `BenchmarkSampleNttRare` refutes `BenchmarkClause1Assumptions`. -/
theorem disproof_refutes_clause1_of_spec {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hC1 : CliBinaryBenchmarkClause1 bytes)
    (hNtt : BenchmarkSampleNttRare bytes) :
    ¬ BenchmarkClause1Assumptions :=
  benchmarkGuaranteeRefuted_refutes_clause1 hC1 hNtt
    (disproof_benchmark_of_spec_and_sampleNttRare hParse hSpec hNtt)

/-- **Clause 2 Soundness Refutation:** against any binary satisfying `CliBinaryBenchmarkClause2`
and `MutantVerifyMacSkipSpec`, `BenchmarkSampleNttRare` refutes `BenchmarkClause2Assumptions`. -/
theorem disproof_refutes_clause2_of_spec {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hC2 : CliBinaryBenchmarkClause2 bytes)
    (hNtt : BenchmarkSampleNttRare bytes) :
    ¬ BenchmarkClause2Assumptions :=
  benchmarkGuaranteeRefuted_refutes_clause2 hC2 hNtt
    (disproof_benchmark_of_spec_and_sampleNttRare hParse hSpec hNtt)

/-- Non-vacuous initiated Alice `PqParty` in `PqxdhPartyInSpecDomain realPEParams` (`0` kernel
crypto evaluation, derived from `stA0Of_inSpecDomain` and `pqInitModel_kg8_eq_some`). -/
theorem exists_initiated_pqParty_realPEParams :
    ∃ (X : UnreachedPqxdhPrimitives) (st0 : PqParty)
      (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
      (x : RecordExtras) (g : GhostState CryptoVerification.E2E.Bytes),
      PqxdhPartyInSpecDomain realPEParams st0 ∧
      st0.party = .A ∧
      st0.peerId = some ⟨⟨b.idPub⟩⟩ ∧
      st0.session = none ∧
      initiateState X realPEParams .A st0.me b t = some (x, g) ∧
      pqInitModel X realPEParams st0 b t =
        some (some ({ st0 with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) }, [])) := by
  let t0 : KeygenTape8 := List.Vector.replicate (cliKeygenTapeLen 8) 0#8
  let tInit : Vec8 160 := List.Vector.replicate 160 0#8
  let tDr : Vec8 32 := List.Vector.replicate 32 0#8
  obtain ⟨x, g, hinit, hpq⟩ := pqInitModel_kg8_eq_some t0 t0 tInit tDr
  have hst_eq : { stA0Of t0 t0 with session := some (x, g) } =
      { stA0Of t0 t0 with peerId := some ⟨⟨(kgFlds t0).idPub⟩⟩, session := some (x, g) } := rfl
  rw [hst_eq] at hpq
  exact ⟨X0, stA0Of t0 t0, kgFlds t0, appendInitiateTape tInit tDr, x, g,
    stA0Of_inSpecDomain t0 t0, rfl, rfl, rfl, hinit, hpq⟩

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipGame
