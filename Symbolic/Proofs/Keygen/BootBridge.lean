/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg
import Symbolic.Proofs.SpecLemmas.CliPureBytes

/-!
# `KeygenBoot` to `PqDirInvN` & `PartyPublicMatches` Bridge (`S02`)

Bridges directory-opaque `KeygenBoot` execution of `keygen` from `emptyDirs` + raw byte-copy
out-of-band identity pinning (`pinPeerIdentity`) into `PqDirInvN`, `KeygenPublicMatches`, and
`bundleFromPublic` = `publicBundleOf` equivalence (`A01`).

Proof strategy:
1. Establish byte-level identities aligning `pqKeygenModel` (vector clamping, `le32Val`,
   `stride4Bytes64`, `realXeddsaSignVec`, `djbKey`, `kyberKey`) with `StatementKeygen` /
   `realOpaqueSem` (`clamp`, `decodeLe32`, `stride4Bytes`, `realXeddsaSignSym`, `ecKey`, `kyberKey`).
2. Prove a general `FlatFsEntries` → `optFold` algebra for `filesOf` covering 1-, 2-, and 3-level
   paths (including `public/*` and arbitrary valid ACI UUID `identities/<peer>`).
3. Project `public/*` entries for `keygenBoot_publicMatches` and `keygenBoot_bundleFromPublic_eq`,
   and combine `scrubDir` + `pinPeerIdentity` with `encodeDirForAddrs` for
   `keygenBoot_establishes_pqDirInv`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.BootBridge

open CryptoGames (Party)
open CryptoGames.LibsignalSession (IdentityKey)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.XEdDSA (realXeddsaPrims realXeddsaPrimsBase realXeddsaSign realXeddsaSignVec u8Vec)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (clamp clampByte ecKey pubBytes)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot ValidCliAddress addrOfPair emptyDir peerOfPair
)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  FlatFsEntries filesOf_append_flat filesOf_eq_pFold_flat filesOf_none_of_forall_ne
  norm_baseKeysFile norm_lastResortKyberPreKeyFile norm_oneTimeKyberPreKeyFile
  norm_oneTimePreKeyFile norm_signedPreKeyFile normalizePath_dir_nat_suf
  pFold pFold_append_none pFold_eq_none_of_forall_ne pFold_or toString_nat_inj
)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliTurnKg ExternContractsHoldKeygen KeygenBoot KeygenPublicMatches KeygenSetup KeygenSetupWF
  PartyPublicMatches RealPrimsMatchKg ValidBundleChoice bundleFromPublic keygenCoinsLen
  keygenIkSec keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce
  keygenOtKyberSeed keygenRegId keygenSpkNonce keygenSpkSec realKemPk realOpaqueSem
  realXeddsaSignSym samePath scrubDir pinPeerIdentity stride4Bytes
)
open DY.Libsignal.PQXDH.Refinement (bundleU32 decodeLe32)
open DY.Libsignal.Refinement (slice)
open CryptoVerification.E2E (PreKeyBundleFields djbKey keyPairOf)
open CryptoVerification.SignalSession
  (Address Inputs Outcome PqParty addressFile baseKeysBytes baseKeysFile bundleDir coinsFile
   encodeDirForNoEmptyBaseKeys encodeKeygenOutFor encodePublicDir filesOf identityFile
   identityKeyPairFile isPublicPath keygenTapeLen kyberRecordBytes lastResortKyberPreKeyFile le32 le32Val
   oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes pqKeygenModel publicBundleOf
   publicIdentityKeyFile publicLastResortKyberPreKeyFile publicOneTimeKyberPreKeyFile
   publicOneTimePreKeyFile publicRegistrationIdFile publicSignedPreKeyFile realPEParams
   registrationIdFile signedPreKeyFile signedRecordBytes stdioPaths stride4Bytes64)
open LibsignalBinary.UntrustedSpecs.SignalSession (
  keygen_public_bundle_eq_publicBundleOf
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  PartyInvFor coinsOfParty encodeDirForAddrs expectedKyberKey
  normalizePath_identityFile_of_valid normalizePath_public_slash
  partyPublicMatches_of_agree_public partyTagOf peerIkSecOf
)
open Symbolic.Proofs.SpecLemmas.CliPureBytes (clampScalar_idem)

/-! ## 1. Byte-Level Equivalences (`pqKeygenModel` ↔ `StatementKeygen` / `realOpaqueSem`) -/

theorem toByteVec_toList_of_len {n : Nat} {bs : HwBytes} (h : bs.length = n) :
    (toByteVec n bs).toList = bs :=
  List.ext_getElem (by simp [toByteVec, h]) fun _ _ h2 => by
    simp [toByteVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private theorem drop_take_length {bs : HwBytes} {off len : Nat}
    (h : off + len ≤ bs.length) :
    ((bs.drop off).take len).length = len := by
  simp only [List.length_take, List.length_drop]; omega

private theorem clampScalar_toList_eq_clamp (v : List.Vector (BitVec 8) 32) :
    (clampScalar v).toList = clamp v.toList := by
  rcases v with ⟨l, hl⟩
  change ((l.set 0 (l[0] &&& 0xf8#8)).set 31 ((l[31] &&& 0x7f#8) ||| 0x40#8)) = clamp l
  refine List.ext_getElem (by simp [clamp, hl]) fun i _ _ => ?_
  simp only [clamp, hl, ↓reduceIte, List.getElem_mapIdx, List.getElem_set, clampByte]
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases h31 : i = 31
    · subst h31; simp
    · split_ifs <;> first | rfl | omega

private theorem clamp_length_32 {bs : HwBytes} (h : bs.length = 32) :
    (clamp bs).length = 32 := by
  simp [clamp, h]

private theorem keygenIkSec_len {coins : HwBytes} (h : 32 ≤ coins.length) :
    (keygenIkSec coins).length = 32 :=
  clamp_length_32 (drop_take_length (off := 0) (by omega))

private theorem clampScalar_toByteVec_eq {bs : HwBytes} (h : bs.length = 32) :
    clampScalar (toByteVec 32 bs) = toByteVec 32 (clamp bs) :=
  Subtype.ext <| (clampScalar_toList_eq_clamp _).trans <|
    (congrArg clamp (toByteVec_toList_of_len h)).trans (toByteVec_toList_of_len (clamp_length_32 h)).symm

private theorem keyPairOf_pubKey_eq_pubBytes {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {bs : HwBytes} (h : bs.length = 32) :
    (keyPairOf realPEParams.C (toByteVec 32 (clamp bs))).publicKey.bytes.toList = pubBytes interp (clamp bs) := by
  have hcl : clampScalar (toByteVec 32 (clamp bs)) = toByteVec 32 (clamp bs) := by
    rw [← clampScalar_toByteVec_eq h, clampScalar_idem]
  have hcc : clamp (clamp bs) = clamp bs := by
    have h2 := congrArg List.Vector.toList hcl
    rwa [clampScalar_toList_eq_clamp, toByteVec_toList_of_len (clamp_length_32 h)] at h2
  have hpk := hmatch.2.2.2.2.1 (toByteVec 32 (clamp bs))
  unfold keyPairOf pubBytes; simp only [hcl, hcc]
  rw [← toByteVec_toList_of_len (clamp_length_32 h), hpk]; rfl

private theorem djbKey_keyPairOf_eq_ecKey {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {bs : HwBytes} (h : bs.length = 32) :
    djbKey (keyPairOf realPEParams.C (toByteVec 32 (clamp bs))).publicKey.bytes =
      ecKey (pubBytes interp (clamp bs)) := by
  unfold djbKey ecKey; rw [keyPairOf_pubKey_eq_pubBytes hmatch h]

private theorem le32Val_eq_decodeLe32 {bs : HwBytes} (h : bs.length = 4) :
    le32Val bs = decodeLe32 bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  unfold le32Val decodeLe32 bundleU32
  simp only [List.getD_cons_zero, List.getD_cons_succ, Option.getD_some]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have hg := @BitVec.getLsbD_of_ge 8
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, hi, show i - 8 < 32 by omega, show i - 16 < 32 by omega,
    show i - 24 < 32 by omega, decide_true, Bool.true_and]
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with
    h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · simp [h1, show i < 16 by omega, show i < 24 by omega]
  · simp [show ¬i < 8 by omega, h2, show i < 24 by omega, show i - 8 < 8 by omega, hg b0 i h1]
  · simp [show ¬i < 8 by omega, show ¬i < 16 by omega, h2, show ¬i - 8 < 8 by omega,
      show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega,
      hg b0 i (by omega), hg b1 (i - 8) (by omega)]
  · simp [show ¬i < 8 by omega, show ¬i < 16 by omega, show ¬i < 24 by omega,
      show ¬i - 8 < 8 by omega, show i - 8 - 8 = i - 16 by omega, show ¬i - 16 < 8 by omega,
      show i - 16 - 8 = i - 24 by omega, hg b0 i (by omega), hg b1 (i - 8) (by omega),
      hg b2 (i - 16) (by omega)]

private theorem stride4Bytes64_toList (bs : HwBytes) (off : Nat) :
    (stride4Bytes64 bs off).toList = stride4Bytes bs off 64 :=
  List.ext_getElem (by simp [stride4Bytes64, stride4Bytes]) fun _ _ _ => by
    simp only [stride4Bytes64, stride4Bytes, List.Vector.toList_ofFn, List.getElem_ofFn,
      List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]

private theorem realXeddsaSign_length (sk m rand : List UInt8) : (realXeddsaSign sk m rand).length = 64 := by
  have hc : ∀ P, (realXeddsaPrims.compress P).length = 32 := fun _ => by
    simp [realXeddsaPrims, realXeddsaPrimsBase, VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have ha : ∀ a b, (realXeddsaPrims.scalarAdd a b).length = 32 := fun _ _ => by
    simp [realXeddsaPrims, realXeddsaPrimsBase, CryptoGames.XEdDSA.realScalarAdd, VerifiedLibraries.Common.natToLeBytes]
  unfold realXeddsaSign; dsimp only; simp only [List.length_append, List.length_take, List.length_singleton, hc, ha]; omega

private theorem realXeddsaSignVec_toList_eq {sk m rand : HwBytes} (hsk : sk.length = 32) (hrand : rand.length = 64) :
    (realXeddsaSignVec (toByteVec 32 sk) m (toByteVec 64 rand)).toList = realXeddsaSignSym sk rand m := by
  unfold realXeddsaSignVec u8Vec realXeddsaSignSym
  simp only [List.Vector.toList_mk, toByteVec_toList_of_len hsk, toByteVec_toList_of_len hrand]
  have hlen : ((realXeddsaSign (sk.map UInt8.ofBitVec) (m.map UInt8.ofBitVec)
      (rand.map UInt8.ofBitVec)).map UInt8.toBitVec).length = 64 := by rw [List.length_map, realXeddsaSign_length]
  rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm), List.take_of_length_le (Nat.le_of_eq hlen)]

private theorem realXeddsaSignVec_eq_toByteVec {sk m rand : HwBytes}
    (hsk : sk.length = 32) (hrand : rand.length = 64) :
    realXeddsaSignVec (toByteVec 32 sk) m (toByteVec 64 rand) = toByteVec 64 (realXeddsaSignSym sk rand m) :=
  Subtype.ext <| (realXeddsaSignVec_toList_eq hsk hrand).trans
    (toByteVec_toList_of_len (by unfold realXeddsaSignSym; rw [List.length_map, realXeddsaSign_length])).symm

private theorem kyberKey_toByteVec_eq (seed : HwBytes) :
    CryptoVerification.E2E.kyberKey (toByteVec 1568 (kyber1024KeyPair seed).1) =
      DY.Libsignal.Composed.Refinement.kyberKey (realKemPk seed) := by
  unfold CryptoVerification.E2E.kyberKey DY.Libsignal.Composed.Refinement.kyberKey realKemPk
  rw [toByteVec_toList_of_len (by simp [kyber1024KeyPair])]

private theorem cliTextBytes_eq_signalTextBytes (s : String) :
    DY.Libsignal.Composed.Refinement.Cli.textBytes s = CryptoVerification.SignalSession.textBytes s :=
  List.map_congr_left fun _ _ => BitVec.eq_of_toNat_eq (by simp)

/-! ## 2. Path Normalization & `FlatFsEntries` for `keygen` Directories -/

private theorem normalizePath_pub_sub_nat (sub : String) (a : Nat)
    (h1 : '/' ∉ sub.toList := by decide) (h2 : sub.isEmpty = false := by decide)
    (h3 : (sub != ".") = true := by decide) :
    Arm64.normalizePath ("public/" ++ sub ++ "/" ++ toString a) = ["public", sub, toString a] := by
  rw [String.append_assoc, String.append_assoc, normalizePath_public_slash, ← String.append_assoc]
  simpa using congrArg ("public" :: ·)
    (normalizePath_dir_nat_suf (d := sub) (suf := "") a h1 h2 h3 (by decide))

private theorem normalizePath_stdio :
    stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide
private theorem normalizePath_coins : Arm64.normalizePath coinsFile = ["coins"] := by decide
private theorem normalizePath_address : Arm64.normalizePath addressFile = ["address"] := by decide
private theorem normalizePath_idkp :
    Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] := by decide
private theorem normalizePath_regid :
    Arm64.normalizePath registrationIdFile = ["registration-id"] := by decide
private theorem normalizePath_pub_id :
    Arm64.normalizePath publicIdentityKeyFile = ["public", "identity-key"] := by decide
private theorem normalizePath_pub_reg :
    Arm64.normalizePath publicRegistrationIdFile = ["public", "registration-id"] := by decide
private theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  simp [show "1".toList = ['1'] by decide, Nat.digitChar_eq_one.mpr rfl]

private theorem normalizePath_pub_spk1 :
    Arm64.normalizePath (publicSignedPreKeyFile 1#32) = ["public", "signed-pre-keys", "1"] := by
  change Arm64.normalizePath ("public/" ++ "signed-pre-keys" ++ "/" ++ toString (1 : Nat)) = _
  rw [normalizePath_pub_sub_nat "signed-pre-keys" 1, toString_one]

private theorem normalizePath_pub_klr1 :
    Arm64.normalizePath (publicLastResortKyberPreKeyFile 1#32) =
      ["public", "last-resort-kyber-pre-keys", "1"] := by
  change Arm64.normalizePath ("public/" ++ "last-resort-kyber-pre-keys" ++ "/" ++ toString (1 : Nat)) = _
  rw [normalizePath_pub_sub_nat "last-resort-kyber-pre-keys" 1, toString_one]

private theorem normalizePath_pub_opk (id : BitVec 32) :
    Arm64.normalizePath (publicOneTimePreKeyFile id) =
      ["public", "one-time-pre-keys", toString id.toNat] :=
  normalizePath_pub_sub_nat "one-time-pre-keys" id.toNat

private theorem normalizePath_pub_kot (id : BitVec 32) :
    Arm64.normalizePath (publicOneTimeKyberPreKeyFile id) =
      ["public", "one-time-kyber-pre-keys", toString id.toNat] :=
  normalizePath_pub_sub_nat "one-time-kyber-pre-keys" id.toNat

private def keygenDirs : List Arm64.FsPath :=
  [["identities"], ["signed-pre-keys"], ["one-time-pre-keys"], ["one-time-kyber-pre-keys"],
   ["last-resort-kyber-pre-keys"], ["public"], ["public", "signed-pre-keys"],
   ["public", "last-resort-kyber-pre-keys"], ["public", "one-time-pre-keys"],
   ["public", "one-time-kyber-pre-keys"]]

private def IsKeygenPathShape (np : Arm64.FsPath) : Prop :=
  np ≠ [] ∧ np ∉ stdioPaths.map Arm64.normalizePath ∧ np ∉ keygenDirs ∧
  ∀ p ∈ (Arm64.FsPath.nonEmptyPrefixes np).dropLast, p ∈ keygenDirs

private theorem flatFsEntries_of_keygenShape {files : List (String × HwBytes)}
    (h : ∀ f ∈ files, IsKeygenPathShape (Arm64.normalizePath f.1)) : FlatFsEntries files :=
  ⟨fun f hf => ⟨(h f hf).1, (h f hf).2.1⟩, fun f hf g hg hm => (h f hf).2.2.1 ((h g hg).2.2.2 _ hm)⟩

private theorem keygenModel_priv_shape {P : Party} {addr : Address} {n : Nat}
    {t : List.Vector (BitVec 8) (keygenTapeLen n)} :
    let st := (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
    ∀ f ∈ encodeDirForNoEmptyBaseKeys realPEParams addr st, IsKeygenPathShape (Arm64.normalizePath f.1) ∧
      isPublicPath f.1 = false ∧ samePath f.1 coinsFile = false ∧
      (Arm64.normalizePath f.1).head? ≠ some bundleDir ∧ (Arm64.normalizePath f.1).head? ≠ some "identities" := by
  intro st f hf; unfold encodeDirForNoEmptyBaseKeys at hf
  rw [show st.peerId = none from rfl, show st.session = none from rfl] at hf
  simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ | ⟨_, ⟨⟨i, k, seen⟩, hm, rfl⟩, hl⟩
  case inr.inr.inr.inr.inr.inr =>
    change (i, k, seen) ∈ [(1#32, _, [])] at hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, rfl⟩
    simp only [List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hl
    subst hl
    simp [norm_lastResortKyberPreKeyFile, IsKeygenPathShape, keygenDirs, normalizePath_stdio,
      Arm64.FsPath.nonEmptyPrefixes, isPublicPath, samePath, normalizePath_coins, bundleDir]
  all_goals simp [normalizePath_address, normalizePath_idkp, normalizePath_regid,
    norm_signedPreKeyFile, norm_oneTimePreKeyFile, norm_oneTimeKyberPreKeyFile, IsKeygenPathShape,
    keygenDirs, normalizePath_stdio, Arm64.FsPath.nonEmptyPrefixes, isPublicPath, samePath,
    normalizePath_coins, bundleDir]

private theorem keygenModel_pub_shape {P : Party} {n : Nat} {t : List.Vector (BitVec 8) (keygenTapeLen n)} :
    let pub := (pqKeygenModel realPEParams realXeddsaSignVec P n t).2
    ∀ f ∈ encodePublicDir pub, IsKeygenPathShape (Arm64.normalizePath f.1) ∧ isPublicPath f.1 = true := by
  intro pub f hf; unfold encodePublicDir at hf
  rw [show pub.signedPreKey.1 = 1#32 from rfl, show pub.lastResort.1 = 1#32 from rfl] at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | rfl | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _, _⟩, _, rfl⟩ <;>
    simp [normalizePath_pub_id, normalizePath_pub_reg, normalizePath_pub_spk1, normalizePath_pub_klr1,
      normalizePath_pub_opk, normalizePath_pub_kot, IsKeygenPathShape, keygenDirs, normalizePath_stdio, Arm64.FsPath.nonEmptyPrefixes, isPublicPath]

private theorem keygenOut_flat {P : Party} {addr : Address} {n : Nat}
    {t : List.Vector (BitVec 8) (keygenTapeLen n)} (coins : HwBytes) :
    FlatFsEntries (encodeKeygenOutFor realPEParams addr (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
      (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 coins) :=
  flatFsEntries_of_keygenShape fun f hf => by
    unfold encodeKeygenOutFor at hf; simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with (rfl | hpriv) | hpub
    · simp [normalizePath_coins, IsKeygenPathShape, keygenDirs, normalizePath_stdio, Arm64.FsPath.nonEmptyPrefixes]
    · exact (keygenModel_priv_shape (P := P) (addr := addr) (n := n) (t := t) f hpriv).1
    · exact (keygenModel_pub_shape (P := P) (n := n) (t := t) f hpub).1

private theorem keygenOut_public_eq {P : Party} {addr : Address} {n : Nat}
    {t : List.Vector (BitVec 8) (keygenTapeLen n)} (coins : HwBytes) {p : String} (hp : isPublicPath p = true) :
    filesOf (encodeKeygenOutFor realPEParams addr (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
      (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 coins) p =
      filesOf (encodePublicDir (pqKeygenModel realPEParams realXeddsaSignVec P n t).2) p := by
  have hflat := keygenOut_flat (P := P) (addr := addr) (n := n) (t := t) coins
  unfold encodeKeygenOutFor at hflat ⊢; rw [filesOf_append_flat hflat]
  have hnone : filesOf ([(coinsFile, coins)] ++ encodeDirForNoEmptyBaseKeys realPEParams addr
      (pqKeygenModel realPEParams realXeddsaSignVec P n t).1) p = none :=
    filesOf_none_of_forall_ne (hflat.sublist fun _ hf => List.mem_append_left _ hf) fun f hf heq => by
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with rfl | hpriv
      · dsimp only at heq; unfold isPublicPath at hp; rw [heq, normalizePath_coins] at hp; cases hp
      · have hnp := (keygenModel_priv_shape (P := P) (addr := addr) (n := n) (t := t) f hpriv).2.1
        unfold isPublicPath at hp hnp; rw [heq] at hp; rw [hp] at hnp; cases hnp
  rw [hnone, Option.or_none]

/-! ## 4. Public Directory Lookup Lemmas (`PartyPublicMatches`) -/

private theorem pFold_range_map_hit {f : Nat → String × HwBytes} {q : Arm64.FsPath} :
    ∀ {n k : Nat}, k < n → q = Arm64.normalizePath (f k).1 →
      (∀ j, k < j → j < n → q ≠ Arm64.normalizePath (f j).1) →
      pFold q ((List.range n).map f) none = some (f k).2
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, hq, hinj => by
    rw [List.range_succ, List.map_append, List.map_singleton, pFold_append_none]
    by_cases hkn : k = n
    · subst hkn; simp [pFold, hq]
    · have hne := hinj n (by omega) (Nat.lt_succ_self n)
      rw [show pFold q [f n] none = none by simp [pFold, hne], Option.none_or]
      exact pFold_range_map_hit (by omega) hq fun j h1 h2 => hinj j h1 (by omega)

private theorem keygenModel_core_crypto {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp)
    {coins : HwBytes} (hge : 452 ≤ coins.length) :
    clampScalar (toByteVec 32 ((coins.drop 0).take 32)) = toByteVec 32 (keygenIkSec coins) ∧
    clampScalar (toByteVec 32 ((coins.drop 36).take 32)) = toByteVec 32 (keygenSpkSec coins) ∧
    le32Val ((coins.drop 32).take 4) = keygenRegId coins ∧
    djbKey (keyPairOf realPEParams.C (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))).publicKey.bytes =
      ecKey (pubBytes interp (keygenIkSec coins)) ∧
    djbKey (keyPairOf realPEParams.C (clampScalar (toByteVec 32 ((coins.drop 36).take 32)))).publicKey.bytes =
      ecKey (pubBytes interp (keygenSpkSec coins)) ∧
    realXeddsaSignVec (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
        (djbKey (keyPairOf realPEParams.C (clampScalar (toByteVec 32 ((coins.drop 36).take 32)))).publicKey.bytes)
        (toByteVec 64 ((coins.drop 68).take 64)) =
      toByteVec 64 (realXeddsaSignSym (keygenIkSec coins) (keygenSpkNonce coins)
        (ecKey (pubBytes interp (keygenSpkSec coins)))) ∧
    CryptoVerification.E2E.kyberKey (toByteVec 1568 (kyber1024KeyPair (stride4Bytes64 coins 132).toList).1) =
      DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenLrKyberSeed coins)) ∧
    (realXeddsaSignVec (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
        (CryptoVerification.E2E.kyberKey (toByteVec 1568 (kyber1024KeyPair (stride4Bytes64 coins 132).toList).1))
        (toByteVec 64 ((coins.drop 388).take 64))).toList =
      realXeddsaSignSym (keygenIkSec coins) (keygenLrKyberNonce coins)
        (DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenLrKyberSeed coins))) := by
  have hlen_ik : ((coins.drop 0).take 32).length = 32 := drop_take_length (by omega)
  have hlen_spk : ((coins.drop 36).take 32).length = 32 := drop_take_length (by omega)
  have hik := clampScalar_toByteVec_eq hlen_ik
  have hspk := clampScalar_toByteVec_eq hlen_spk
  have hspkPub :
      djbKey (keyPairOf realPEParams.C (clampScalar (toByteVec 32 ((coins.drop 36).take 32)))).publicKey.bytes =
      ecKey (pubBytes interp (keygenSpkSec coins)) := by
    rw [hspk]; exact djbKey_keyPairOf_eq_ecKey hmatch hlen_spk
  have hlrPub :
      CryptoVerification.E2E.kyberKey (toByteVec 1568 (kyber1024KeyPair (stride4Bytes64 coins 132).toList).1) =
      DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenLrKyberSeed coins)) := by
    rw [stride4Bytes64_toList]; exact kyberKey_toByteVec_eq _
  exact ⟨hik, hspk, le32Val_eq_decodeLe32 (drop_take_length (by omega)),
    by rw [hik]; exact djbKey_keyPairOf_eq_ecKey hmatch hlen_ik, hspkPub,
    by rw [hik, hspkPub]
       exact realXeddsaSignVec_eq_toByteVec (keygenIkSec_len (by omega)) (drop_take_length (by omega)),
    hlrPub,
    by rw [hik, hlrPub]
       exact realXeddsaSignVec_toList_eq (keygenIkSec_len (by omega)) (drop_take_length (by omega))⟩

private theorem partyPublicMatches_of_keygenModel (interp : ExternInterpretation)
    (hmatch : RealPrimsMatchKg interp) (P : Party) (addr : Address) (n : Nat) (hn : n ≤ 100)
    (coins : HwBytes) (hlen : coins.length = keygenTapeLen n) :
    PartyPublicMatches interp (realOpaqueSem interp) coins n
      (filesOf (encodeKeygenOutFor realPEParams addr
        (pqKeygenModel realPEParams realXeddsaSignVec P n ⟨coins, hlen⟩).1
        (pqKeygenModel realPEParams realXeddsaSignVec P n ⟨coins, hlen⟩).2 coins)) := by
  set res := pqKeygenModel realPEParams realXeddsaSignVec P n ⟨coins, hlen⟩
  set st := res.1; set pub := res.2
  have hcoins_ge : 452 ≤ coins.length := by rw [hlen]; unfold keygenTapeLen; omega
  have hflat_pub := flatFsEntries_of_keygenShape fun f hf =>
    (keygenModel_pub_shape (P := P) (n := n) (t := ⟨coins, hlen⟩) f hf).1
  let hdrPub : List (String × HwBytes) :=
    [(publicIdentityKeyFile, pub.identityKey), (publicRegistrationIdFile, le32 pub.regId),
     (publicSignedPreKeyFile 1#32, le32 1#32 ++ pub.signedPreKey.2.1 ++ pub.signedPreKey.2.2),
     (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ pub.lastResort.2.1 ++ pub.lastResort.2.2)]
  let opkL := pub.oneTime.map fun (id, pk) => (publicOneTimePreKeyFile id, le32 id ++ pk)
  let kotL := pub.kyberOneTime.map fun (id, pk, sig) =>
    (publicOneTimeKyberPreKeyFile id, le32 id ++ pk ++ sig)
  have hpub_split : encodePublicDir pub = hdrPub ++ opkL ++ kotL := by
    unfold encodePublicDir; simp only [hdrPub, opkL, kotL, show pub.signedPreKey.1 = 1#32 from rfl,
      show pub.lastResort.1 = 1#32 from rfl, List.cons_append, List.nil_append, List.append_assoc]
  have hpub_eq : ∀ p, isPublicPath p = true →
      filesOf (encodeKeygenOutFor realPEParams addr st pub coins) p =
        (pFold (Arm64.normalizePath p) kotL none).or
          ((pFold (Arm64.normalizePath p) opkL none).or
            (pFold (Arm64.normalizePath p) hdrPub none)) := fun p hp => by
    rw [keygenOut_public_eq (P := P) (addr := addr) (n := n) (t := ⟨coins, hlen⟩) coins hp,
      filesOf_eq_pFold_flat hflat_pub, hpub_split, pFold_append_none, pFold_append_none]
  obtain ⟨hik, _, hreg, hidPub, hspkPub, hspkSigV, hlrPub, hlrSig⟩ :=
    keygenModel_core_crypto hmatch hcoins_ge
  have hspkSig := (congrArg List.Vector.toList hspkSigV).trans (toByteVec_toList_of_len
    (by unfold realXeddsaSignSym; rw [List.length_map, realXeddsaSign_length]))
  have hsub_none : ∀ {sub : String} {l : List (String × HwBytes)} {q : Arm64.FsPath},
      (∀ f ∈ l, (Arm64.normalizePath f.1)[1]? = some sub) → q[1]? ≠ some sub → pFold q l none = none :=
    fun hl hq => pFold_eq_none_of_forall_ne fun f hf heq => hq ((congrArg (·[1]?) heq).trans (hl f hf))
  have hopk_none : ∀ {q : Arm64.FsPath}, q[1]? ≠ some "one-time-pre-keys" → pFold q opkL none = none :=
    hsub_none fun f hf => let ⟨⟨_, _⟩, _, h⟩ := List.mem_map.mp hf; h ▸ by rw [normalizePath_pub_opk]; rfl
  have hkot_none : ∀ {q : Arm64.FsPath}, q[1]? ≠ some "one-time-kyber-pre-keys" → pFold q kotL none = none :=
    hsub_none fun f hf => let ⟨⟨_, _, _⟩, _, h⟩ := List.mem_map.mp hf; h ▸ by rw [normalizePath_pub_kot]; rfl
  have hhdr_eq : ∀ p, isPublicPath p = true →
      (Arm64.normalizePath p)[1]? ≠ some "one-time-pre-keys" →
      (Arm64.normalizePath p)[1]? ≠ some "one-time-kyber-pre-keys" →
      filesOf (encodeKeygenOutFor realPEParams addr st pub coins) p =
        pFold (Arm64.normalizePath p) hdrPub none := fun p hp ho hk => by
    rw [hpub_eq p hp, hkot_none hk, hopk_none ho]; rfl
  have hhdr_norm : Arm64.normalizePath "public/identity-key" = ["public", "identity-key"] ∧
      Arm64.normalizePath "public/registration-id" = ["public", "registration-id"] ∧
      Arm64.normalizePath "public/signed-pre-keys/1" = ["public", "signed-pre-keys", "1"] ∧
      Arm64.normalizePath "public/last-resort-kyber-pre-keys/1" =
        ["public", "last-resort-kyber-pre-keys", "1"] := by decide
  have hhdr4 :
      pFold (Arm64.normalizePath "public/identity-key") hdrPub none = some pub.identityKey ∧
      pFold (Arm64.normalizePath "public/registration-id") hdrPub none = some (le32 pub.regId) ∧
      pFold (Arm64.normalizePath "public/signed-pre-keys/1") hdrPub none =
        some (le32 1#32 ++ pub.signedPreKey.2.1 ++ pub.signedPreKey.2.2) ∧
      pFold (Arm64.normalizePath "public/last-resort-kyber-pre-keys/1") hdrPub none =
        some (le32 1#32 ++ pub.lastResort.2.1 ++ pub.lastResort.2.2) := by
    simp [pFold, hdrPub, hhdr_norm, normalizePath_pub_id, normalizePath_pub_reg,
      normalizePath_pub_spk1, normalizePath_pub_klr1]
  unfold PartyPublicMatches; dsimp only [realOpaqueSem]
  refine ⟨
    (hhdr_eq _ (by decide) (by decide) (by decide)).trans
      (by rw [hhdr4.1]; simp only [pub, res, pqKeygenModel, List.Vector.toList_mk, hidPub]),
    (hhdr_eq _ (by decide) (by decide) (by decide)).trans
      (by rw [hhdr4.2.1]; simp only [pub, res, pqKeygenModel, List.Vector.toList_mk, hreg]),
    (hhdr_eq _ (by decide) (by decide) (by decide)).trans
      (by rw [hhdr4.2.2.1]; simp only [pub, res, pqKeygenModel, List.Vector.toList_mk]; rw [hspkSig, hspkPub]),
    (hhdr_eq _ (by decide) (by decide) (by decide)).trans
      (by rw [hhdr4.2.2.2]; simp only [pub, res, pqKeygenModel, List.Vector.toList_mk]; rw [hlrSig, hlrPub]), ?_⟩
  · intro k hk
    have hlen_opk : ((coins.drop (452 + 352 * k)).take 32).length = 32 :=
      drop_take_length (by rw [hlen]; unfold keygenTapeLen; omega)
    have hlen_otN : ((coins.drop (452 + 352 * k + 288)).take 64).length = 64 :=
      drop_take_length (by rw [hlen]; unfold keygenTapeLen; omega)
    have hopkPub := (clampScalar_toByteVec_eq hlen_opk ▸ djbKey_keyPairOf_eq_ecKey hmatch hlen_opk :
      djbKey (keyPairOf realPEParams.C
        (clampScalar (toByteVec 32 ((coins.drop (452 + 352 * k)).take 32)))).publicKey.bytes =
      ecKey (pubBytes interp (keygenOpkSec coins k)))
    have hotPub :
        CryptoVerification.E2E.kyberKey
          (toByteVec 1568 (kyber1024KeyPair (stride4Bytes64 coins (452 + 352 * k + 32)).toList).1) =
        DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenOtKyberSeed coins k)) := by
      rw [stride4Bytes64_toList]; exact kyberKey_toByteVec_eq _
    have hotSig :
        (realXeddsaSignVec (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
          (CryptoVerification.E2E.kyberKey
            (toByteVec 1568 (kyber1024KeyPair (stride4Bytes64 coins (452 + 352 * k + 32)).toList).1))
          (toByteVec 64 ((coins.drop (452 + 352 * k + 288)).take 64))).toList =
        realXeddsaSignSym (keygenIkSec coins) (keygenOtKyberNonce coins k)
          (DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenOtKyberSeed coins k))) := by
      rw [hik, hotPub]; exact realXeddsaSignVec_toList_eq (keygenIkSec_len (by omega)) hlen_otN
    have hslot_hit : ∀ (sub : String) (base : Nat) (p : String) (f : Nat → String × HwBytes),
        base ≤ 2 → Arm64.normalizePath p = ["public", sub, toString (k + base)] →
        (∀ j, Arm64.normalizePath (f j).1 = ["public", sub, toString (BitVec.ofNat 32 (j + base)).toNat]) →
        pFold (Arm64.normalizePath p) ((List.range n).map f) none = some (f k).2 :=
      fun sub base p f hbase hp hfn =>
        pFold_range_map_hit hk
          (by rw [hp, hfn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (fun j hkj hjn heq => by
            rw [hp, hfn] at heq
            have hnum := toString_nat_inj (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).1
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnum; omega)
    let fOpk (j : Nat) : String × HwBytes :=
      (publicOneTimePreKeyFile (BitVec.ofNat 32 (j + 1)), le32 (BitVec.ofNat 32 (j + 1)) ++
        djbKey (keyPairOf realPEParams.C
          (clampScalar (toByteVec 32 ((coins.drop (452 + 352 * j)).take 32)))).publicKey.bytes)
    let fKot (j : Nat) : String × HwBytes :=
      let off := 452 + 352 * j; let kotId := BitVec.ofNat 32 (j + 2)
      let kotPub := toByteVec 1568 (kyber1024KeyPair (stride4Bytes64 coins (off + 32)).toList).1
      (publicOneTimeKyberPreKeyFile kotId, le32 kotId ++ CryptoVerification.E2E.kyberKey kotPub ++
        (realXeddsaSignVec (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
          (CryptoVerification.E2E.kyberKey kotPub)
          (toByteVec 64 ((coins.drop (off + 288)).take 64))).toList)
    have hmap_opk : opkL = (List.range n).map fOpk := by
      simp only [opkL, pub, res, pqKeygenModel, List.map_map]; rfl
    have hmap_kot : kotL = (List.range n).map fKot := by
      simp only [kotL, pub, res, pqKeygenModel, List.map_map]; rfl
    have hopk_np : Arm64.normalizePath ("public/one-time-pre-keys/" ++ toString (k + 1)) =
        ["public", "one-time-pre-keys", toString (k + 1)] :=
      normalizePath_pub_sub_nat "one-time-pre-keys" (k + 1)
    have hkot_np : Arm64.normalizePath ("public/one-time-kyber-pre-keys/" ++ toString (k + 2)) =
        ["public", "one-time-kyber-pre-keys", toString (k + 2)] :=
      normalizePath_pub_sub_nat "one-time-kyber-pre-keys" (k + 2)
    constructor
    · rw [hpub_eq _ (by unfold isPublicPath; rw [hopk_np]; rfl),
        hkot_none (by rw [hopk_np]; simp), Option.none_or, hmap_opk,
        hslot_hit "one-time-pre-keys" 1 _ fOpk (by omega) hopk_np (fun j => normalizePath_pub_opk _)]
      simp only [Option.some_or, fOpk, hopkPub]
    · rw [hpub_eq _ (by unfold isPublicPath; rw [hkot_np]; rfl), hmap_kot,
        hslot_hit "one-time-kyber-pre-keys" 2 _ fKot (by omega) hkot_np (fun j => normalizePath_pub_kot _)]
      simp only [Option.some_or, fKot]; rw [hotSig, hotPub]

/-! ## 5. Single-Party `PartyInvFor` Bridge (`scrubDir` + `pinPeerIdentity`) -/

private theorem partyInvFor_of_keygen_boot (interp : ExternInterpretation) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (p : Participant) (myTag : Party) (myAddr peerAddr : Address) (n : Nat) (hn : n ≤ 100)
    (coins peerCoins : HwBytes) (hlen : coins.length = keygenTapeLen n) (hpeer_len : 32 ≤ peerCoins.length)
    (hpeer_valid : ValidCliAddress peerAddr) (hTag : partyTagOf ks p = myTag)
    (hCoins : coinsOfParty ks p = (coins, n)) (hPeerIk : peerIkSecOf ks p = keygenIkSec peerCoins)
    (hMyAddr : addrOfPair ks.alice ks.aliceAddr ks.bobAddr p = myAddr)
    (hPeerAddr : peerOfPair ks.alice ks.aliceAddr ks.bobAddr p = peerAddr) (myRawDir peerRawDir : DirectorySnapshot)
    (hmy_eq : myRawDir = filesOf (encodeKeygenOutFor realPEParams myAddr
      (pqKeygenModel realPEParams realXeddsaSignVec myTag n ⟨coins, hlen⟩).1
      (pqKeygenModel realPEParams realXeddsaSignVec myTag n ⟨coins, hlen⟩).2 coins))
    (hpeer_pub : peerRawDir "public/identity-key" = some (ecKey (pubBytes interp (keygenIkSec peerCoins)))) :
    ∃ st : PqParty, PartyInvFor interp realPEParams ks [] p st
      (pinPeerIdentity peerAddr.name (scrubDir peerRawDir) (scrubDir myRawDir)) ∧ st.session = none := by
  set res := pqKeygenModel realPEParams realXeddsaSignVec myTag n ⟨coins, hlen⟩
  set st0 := res.1; set pub := res.2
  have hcoins_ge : 452 ≤ coins.length := by rw [hlen]; unfold keygenTapeLen; omega
  have hpeer_pk_len : (pubBytes interp (keygenIkSec peerCoins)).length = 32 := by
    unfold keygenIkSec slice
    rw [← keyPairOf_pubKey_eq_pubBytes hmatch (drop_take_length (by omega))]
    exact (keyPairOf _ _).publicKey.bytes.2
  obtain ⟨hik, hspk, hreg, _, _, hspkSig, _, _⟩ := keygenModel_core_crypto hmatch hcoins_ge
  let peerIdKey : IdentityKey := ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec peerCoins))⟩⟩
  let st : PqParty := { st0 with peerId := some peerIdKey }
  refine ⟨st,
    { party_eq := by rw [hTag]; rfl
      me_eq := by rw [hCoins]; show st0.me = _; simp only [st0, res, pqKeygenModel, List.Vector.toList_mk, hik, hreg]
      peerId_eq := by rw [hPeerIk]
      signed_eq := by
        rw [hCoins]; show st0.signed = _
        simp only [st0, res, pqKeygenModel, List.Vector.toList_mk]
        rw [hspkSig, hspk]; rfl
      oneTime_len := by
        rw [hCoins]; show st0.oneTime.length = n; simp [st0, res, pqKeygenModel]
      oneTime_entries := by
        rw [hCoins]; intro k hk; left
        have hopk : clampScalar (toByteVec 32 ((coins.drop (452 + 352 * k)).take 32)) =
            toByteVec 32 (keygenOpkSec coins k) :=
          clampScalar_toByteVec_eq (drop_take_length (bs := coins) (off := 452 + 352 * k) (len := 32)
            (by rw [hlen]; unfold keygenTapeLen; omega))
        show st0.oneTime[k]? = _
        simp only [st0, res, pqKeygenModel, List.Vector.toList_mk, List.map_map, List.getElem?_map,
          List.getElem?_range hk, Option.map_some, Function.comp_apply, hopk]
      kyberOneTime_len := by
        rw [hCoins]; show st0.kyberOneTime.length = n; simp [st0, res, pqKeygenModel]
      kyberOneTime_entries := by
        rw [hCoins]; intro k hk; left
        have hlen_otN : ((coins.drop (452 + 352 * k + 288)).take 64).length = 64 :=
          drop_take_length (by rw [hlen]; unfold keygenTapeLen; omega)
        show st0.kyberOneTime[k]? = _
        simp only [st0, res, pqKeygenModel, expectedKyberKey, List.Vector.toList_mk, List.map_map,
          List.getElem?_map, List.getElem?_range hk, Option.map_some, Function.comp_apply, stride4Bytes64_toList, hik]
        unfold CryptoVerification.E2E.kyberKey
        rw [realXeddsaSignVec_eq_toByteVec (keygenIkSec_len (by omega)) hlen_otN]; rfl
      kyberLastResort_inv := by
        rw [hCoins]; dsimp only
        refine ⟨[], ?_, (fun _ h => nomatch h), fun _ _ => Iff.intro (fun h => nomatch h) (fun ⟨_, _, h⟩ => nomatch h)⟩
        show st0.kyberLastResort = _
        simp only [st0, res, pqKeygenModel, expectedKyberKey, List.Vector.toList_mk, stride4Bytes64_toList, hik]
        unfold CryptoVerification.E2E.kyberKey
        rw [realXeddsaSignVec_eq_toByteVec (keygenIkSec_len (by omega))
          (drop_take_length (off := 388) (len := 64) (by omega))]; rfl
      session_reach := fun _ _ hs => nomatch hs
      dir_read_equiv := ?_
      public_matches := ?_ }, rfl⟩
  · rw [hMyAddr, hPeerAddr]
    let eDir := encodeDirForAddrs realPEParams myAddr peerAddr st
    let ePriv := encodeDirForNoEmptyBaseKeys realPEParams myAddr st0
    have hflat_out := keygenOut_flat (P := myTag) (addr := myAddr) (n := n) (t := ⟨coins, hlen⟩) coins
    have hpriv_shape := keygenModel_priv_shape (P := myTag) (addr := myAddr) (n := n) (t := ⟨coins, hlen⟩)
    have hpub_shape := keygenModel_pub_shape (P := myTag) (n := n) (t := ⟨coins, hlen⟩)
    have hflat_priv : FlatFsEntries ePriv :=
      hflat_out.sublist fun _ hf => List.mem_append_left _ (List.mem_append_right _ hf)
    let hdr := [(addressFile, CryptoVerification.SignalSession.textBytes myAddr.text),
      (identityKeyPairFile, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf realPEParams.C st0.me.idPriv).publicKey.bytes, st0.me.idPriv.toList⟩),
      (registrationIdFile, le32 st0.me.regId)]
    let tail := st0.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes realPEParams.C i k)) ++
      st0.oneTime.map (fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes realPEParams.C i sk | none => [])) ++
      st0.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
      (st0.kyberLastResort.map fun (i, k, seen) => (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
        if seen.isEmpty then [] else [(baseKeysFile i, baseKeysBytes seen)]).flatten
    have hpriv_split : ePriv = hdr ++ tail := by
      unfold ePriv encodeDirForNoEmptyBaseKeys
      rw [show st0.peerId = none from rfl, show st0.session = none from rfl]
      simp only [hdr, tail, List.append_nil, List.append_assoc]; rfl
    have haddrs_split : eDir = hdr ++ (identityFile peerAddr.name, peerIdKey.serialize) :: tail := by
      unfold eDir encodeDirForAddrs; rw [show st.session = none from rfl]
      simp only [st, hdr, tail, cliTextBytes_eq_signalTextBytes, List.append_nil,
        List.append_assoc, List.cons_append]; rfl
    have hflat_addrs : FlatFsEntries eDir :=
      flatFsEntries_of_keygenShape fun f hf => by
        simp only [haddrs_split, List.mem_append, List.mem_cons] at hf
        rcases hf with h1 | rfl | h2
        · exact (hpriv_shape f (by change f ∈ ePriv; rw [hpriv_split]; exact List.mem_append_left tail h1)).1
        · dsimp only
          simp [normalizePath_identityFile_of_valid hpeer_valid, IsKeygenPathShape, keygenDirs,
            normalizePath_stdio, Arm64.FsPath.nonEmptyPrefixes]
        · exact (hpriv_shape f (by change f ∈ ePriv; rw [hpriv_split]; exact List.mem_append_right hdr h2)).1
    have haddrs_eq : ∀ q : String, filesOf eDir q =
          if samePath q (identityFile peerAddr.name) then some peerIdKey.serialize
          else filesOf ePriv q := fun q => by
      rw [filesOf_eq_pFold_flat hflat_addrs, filesOf_eq_pFold_flat hflat_priv,
        haddrs_split, hpriv_split, pFold_append_none, pFold_append_none]
      cases hsp : samePath q (identityFile peerAddr.name)
      · change (pFold _ tail (if samePath q (identityFile peerAddr.name)
          then some peerIdKey.serialize else none)).or _ = _
        simp [hsp]
      · have heq : Arm64.normalizePath q = Arm64.normalizePath (identityFile peerAddr.name) := by
          simpa [samePath] using hsp
        have htail_none : pFold (Arm64.normalizePath q) tail none = none :=
          pFold_eq_none_of_forall_ne fun f hf h => by
            have hhd := (hpriv_shape f (by change f ∈ ePriv; rw [hpriv_split]; exact List.mem_append_right hdr hf)).2.2.2.2
            rw [← h, heq, normalizePath_identityFile_of_valid hpeer_valid] at hhd; exact hhd rfl
        have hcons : pFold (Arm64.normalizePath q) ((identityFile peerAddr.name, peerIdKey.serialize) :: tail) none =
            some peerIdKey.serialize := by
          change pFold _ tail (if Arm64.normalizePath q == Arm64.normalizePath (identityFile peerAddr.name)
            then some peerIdKey.serialize else none) = _
          simp only [heq, beq_self_eq_true, ↓reduceIte]; rw [pFold_or, ← heq, htail_none]; rfl
        simp [hcons]
    have hnonpub_eq : ∀ q : String, isPublicPath q = false →
        pinPeerIdentity peerAddr.name (scrubDir peerRawDir) (scrubDir myRawDir) q = filesOf eDir q := fun q hnp => by
      rw [haddrs_eq q]; unfold pinPeerIdentity
      cases hsp : samePath q (identityFile peerAddr.name)
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold scrubDir
        by_cases hsc : (samePath q coinsFile || (Arm64.normalizePath q).head? == some bundleDir) = true
        · simp only [hsc, ↓reduceIte]; symm
          exact filesOf_none_of_forall_ne hflat_priv fun f hf heq => by
            rcases (Bool.or_eq_true _ _).mp hsc with hc | hb
            · have hfc := (hpriv_shape f hf).2.2.1; unfold samePath at hc hfc; rw [heq] at hc; rw [hc] at hfc; cases hfc
            · exact (hpriv_shape f hf).2.2.2.1 (beq_iff_eq.mp (heq ▸ hb))
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
          have hnc : samePath q coinsFile = false := by cases h1 : samePath q coinsFile; rfl; exact absurd (by simp [h1]) hsc
          rw [hmy_eq]; unfold encodeKeygenOutFor; rw [filesOf_append_flat hflat_out]
          have hpub_none : filesOf (encodePublicDir pub) q = none :=
            filesOf_none_of_forall_ne (hflat_out.sublist fun _ hf => List.mem_append_right _ hf) fun f hf heq => by
              have hfp := (hpub_shape f hf).2; unfold isPublicPath at hnp hfp; rw [heq] at hnp; rw [hnp] at hfp; cases hfp
          have hflat_pre := hflat_out.sublist fun _ hf => List.mem_append_left _ hf
          rw [hpub_none, Option.none_or, filesOf_append_flat hflat_pre]
          have hcoins_none : filesOf [(coinsFile, coins)] q = none :=
            filesOf_none_of_forall_ne (hflat_pre.sublist fun _ hf => List.mem_append_left _ hf) fun f hf heq => by
              rw [List.mem_singleton] at hf; subst hf; unfold samePath at hnc; dsimp only at heq; rw [heq] at hnc; simp at hnc
          rw [hcoins_none, Option.or_none]
      · simp only [↓reduceIte]
        have hscr_pub : scrubDir peerRawDir "public/identity-key" = peerRawDir "public/identity-key" := by
          unfold scrubDir samePath; simp [show Arm64.normalizePath "public/identity-key" = ["public", "identity-key"] by decide, normalizePath_coins, bundleDir]
        rw [hscr_pub, hpeer_pub]; congr 1
        unfold ecKey peerIdKey IdentityKey.serialize CryptoGames.LibsignalSession.PublicKey.serialize CryptoGames.LibsignalSession.djbType
        rw [toByteVec_toList_of_len hpeer_pk_len]; rfl
    exact ⟨fun q hnp _ => hnonpub_eq q hnp, fun i => congrArg (·.getD []) (hnonpub_eq (baseKeysFile i) (by
      unfold isPublicPath; rw [norm_baseKeysFile]; rfl))⟩
  · rw [hCoins]
    have hpm_raw := partyPublicMatches_of_keygenModel interp hmatch myTag myAddr n hn coins hlen
    rw [← hmy_eq] at hpm_raw
    exact (partyPublicMatches_of_agree_public fun q hqp => by
      unfold isPublicPath at hqp
      rcases hq : Arm64.normalizePath q with _ | ⟨hd, _⟩; · simp [hq] at hqp
      rw [hq] at hqp
      have hhd : hd = "public" := by by_cases hp : hd = "public"; exact hp; simp [hp] at hqp
      subst hhd; unfold pinPeerIdentity scrubDir
      simp [show samePath q (identityFile peerAddr.name) = false by
          unfold samePath; rw [hq, normalizePath_identityFile_of_valid hpeer_valid]; simp,
        show samePath q coinsFile = false by unfold samePath; rw [hq, normalizePath_coins]; simp,
        show ((Arm64.normalizePath q).head? == some bundleDir) = false by rw [hq]; simp [bundleDir]]).mpr hpm_raw

/-! ## 6. Public Exported Bridge Theorems (`S02`) -/

@[expose] def KeygenRunMatchesModel (Rel : Inputs → Option Outcome → Prop) : Prop :=
  ∀ (P : CryptoGames.Party) (addr : Address) (n : Nat) (coins : HwBytes)
    (i : Inputs) (rawDir : String → Option HwBytes),
    ValidCliAddress addr → n ≤ 100 → (hlen : coins.length = keygenTapeLen n) →
    DY.Libsignal.Composed.Refinement.Keygen.KeygenInputsFor addr n coins i →
    Rel i (some (.exited 0 [] rawDir)) →
    let (st, pub) := pqKeygenModel realPEParams realXeddsaSignVec P n ⟨coins, hlen⟩
    rawDir = filesOf (encodeKeygenOutFor realPEParams addr st pub coins)

theorem keygenBoot_publicMatches {Rel : Inputs → Option Outcome → Prop} (hmod : KeygenRunMatchesModel Rel)
    (interp : ExternInterpretation) (_hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks) :
    KeygenPublicMatches interp ks (realOpaqueSem interp) kb :=
  ⟨by rw [hmod .A ks.aliceAddr ks.nA ks.coinsA kb.inA kb.rawDirA hwf.2.1.1 hwf.2.2.1 hwf.2.2.2.2.1 kb.inputsA kb.runA]
      exact partyPublicMatches_of_keygenModel interp hmatch .A ks.aliceAddr ks.nA hwf.2.2.1 ks.coinsA hwf.2.2.2.2.1,
   by rw [hmod .B ks.bobAddr ks.nB ks.coinsB kb.inB kb.rawDirB hwf.2.1.2.1 hwf.2.2.2.1 hwf.2.2.2.2.2 kb.inputsB kb.runB]
      exact partyPublicMatches_of_keygenModel interp hmatch .B ks.bobAddr ks.nB hwf.2.2.2.1 ks.coinsB hwf.2.2.2.2.2⟩

theorem keygenBoot_establishes_pqDirInv_session_none {Rel : Inputs → Option Outcome → Prop} (hmod : KeygenRunMatchesModel Rel)
    (interp : ExternInterpretation) (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks) :
    (∃ stA, PartyInvFor interp realPEParams ks [] ks.alice stA ((CliTurnKg.init kb.initDirs).dirs ks.alice) ∧ stA.session = none) ∧
    (∃ stB, PartyInvFor interp realPEParams ks [] ks.bob stB ((CliTurnKg.init kb.initDirs).dirs ks.bob) ∧ stB.session = none) ∧
    (∀ p, p ≠ ks.alice → p ≠ ks.bob → (CliTurnKg.init kb.initDirs).dirs p = emptyDir) := by
  have hpub := keygenBoot_publicMatches hmod interp hcontracts hmatch ks hwf kb
  have hrawA := hmod .A ks.aliceAddr ks.nA ks.coinsA kb.inA kb.rawDirA hwf.2.1.1 hwf.2.2.1 hwf.2.2.2.2.1 kb.inputsA kb.runA
  have hrawB := hmod .B ks.bobAddr ks.nB ks.coinsB kb.inB kb.rawDirB hwf.2.1.2.1 hwf.2.2.2.1 hwf.2.2.2.2.2 kb.inputsB kb.runB
  have hne : ks.bob ≠ ks.alice := Ne.symm hwf.1
  refine ⟨?_, ?_, fun p hpA hpB => by simp [CliTurnKg.init, KeygenBoot.initDirs, hpA, hpB]⟩
  · simpa only [CliTurnKg.init, KeygenBoot.initDirs, ↓reduceIte] using
      partyInvFor_of_keygen_boot interp hmatch ks ks.alice .A ks.aliceAddr ks.bobAddr ks.nA hwf.2.2.1 ks.coinsA ks.coinsB
        hwf.2.2.2.2.1 (by rw [hwf.2.2.2.2.2]; unfold keygenCoinsLen; omega) hwf.2.1.2.1
        (by simp [partyTagOf]) (by simp [coinsOfParty]) (by simp [peerIkSecOf])
        (by simp [addrOfPair]) (by simp [peerOfPair]) kb.rawDirA kb.rawDirB hrawA hpub.2.1
  · simpa only [CliTurnKg.init, KeygenBoot.initDirs, hne, ↓reduceIte] using
      partyInvFor_of_keygen_boot interp hmatch ks ks.bob .B ks.bobAddr ks.aliceAddr ks.nB hwf.2.2.2.1 ks.coinsB ks.coinsA
        hwf.2.2.2.2.2 (by rw [hwf.2.2.2.2.1]; unfold keygenCoinsLen; omega) hwf.2.1.1
        (by simp [partyTagOf, hne]) (by simp [coinsOfParty, hne]) (by simp [peerIkSecOf, hne])
        (by simp [addrOfPair, hne]) (by simp [peerOfPair, hne]) kb.rawDirB kb.rawDirA hrawB hpub.1.1

theorem keygenBoot_bundleFromPublic_eq {Rel : Inputs → Option Outcome → Prop} (hmod : KeygenRunMatchesModel Rel)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) :
    ∃ b : PreKeyBundleFields, filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) =
        filesOf ((publicBundleOf b).files "bundle") := by
  have hrawB := hmod .B ks.bobAddr ks.nB ks.coinsB kb.inB kb.rawDirB hwf.2.1.2.1 hwf.2.2.2.1 hwf.2.2.2.2.2 kb.inputsB kb.runB
  dsimp only at hrawB
  have hpub_eq : ∀ p, isPublicPath p = true → kb.rawDirB p = filesOf (encodePublicDir
      (pqKeygenModel realPEParams realXeddsaSignVec .B ks.nB ⟨ks.coinsB, hwf.2.2.2.2.2⟩).2) p := fun p hp => by
    rw [hrawB]
    exact keygenOut_public_eq (P := .B) (addr := ks.bobAddr) (n := ks.nB) (t := ⟨ks.coinsB, hwf.2.2.2.2.2⟩) ks.coinsB hp
  have hid := hpub_eq "public/identity-key" (by decide)
  have hreg := hpub_eq "public/registration-id" (by decide)
  have hspk := hpub_eq "public/signed-pre-keys/1" (by decide)
  have hklr := hpub_eq "public/last-resort-kyber-pre-keys/1" (by decide)
  have hkot : ∀ id : Nat, kb.rawDirB ("public/one-time-kyber-pre-keys/" ++ toString id) = _ := fun id =>
    hpub_eq _ (by
      change isPublicPath ("public/" ++ "one-time-kyber-pre-keys" ++ "/" ++ toString id) = true
      unfold isPublicPath; rw [normalizePath_pub_sub_nat "one-time-kyber-pre-keys" id]; rfl)
  have hopk : ∀ id : Nat, kb.rawDirB ("public/one-time-pre-keys/" ++ toString id) = _ := fun id =>
    hpub_eq _ (by
      change isPublicPath ("public/" ++ "one-time-pre-keys" ++ "/" ++ toString id) = true
      unfold isPublicPath; rw [normalizePath_pub_sub_nat "one-time-pre-keys" id]; rfl)
  have hso : ∀ oid, 1 ≤ oid → s!"public/one-time-pre-keys/{oid - 1 + 1}" =
      "public/one-time-pre-keys/" ++ toString oid := fun oid h => by rw [show oid - 1 + 1 = oid by omega]; rfl
  have hsk : ∀ kid, 2 ≤ kid → s!"public/one-time-kyber-pre-keys/{kid - 2 + 2}" =
      "public/one-time-kyber-pre-keys/" ++ toString kid := fun kid h => by rw [show kid - 2 + 2 = kid by omega]; rfl
  let runCase (kOpt oOpt : Option (Fin ks.nB)) :=
    keygen_public_bundle_eq_publicBundleOf realPEParams realXeddsaSignVec .B ks.nB
      hwf.2.2.2.1 ⟨ks.coinsB, hwf.2.2.2.2.2⟩ kOpt oOpt
  rcases kpkChoice with ⟨⟩ | kid <;> rcases opkChoice with _ | oid
  · have hA := runCase none none; dsimp only [runCase] at hA; obtain ⟨b, hb, _⟩ := hA
    exact ⟨b, by rw [← hb]; congr 1; simp only [bundleFromPublic, hid, hreg, hspk, hklr]; rfl⟩
  · have := hchoice.2; have hA := runCase none (some ⟨oid - 1, by omega⟩)
    dsimp only [runCase] at hA; obtain ⟨b, hb, _⟩ := hA
    exact ⟨b, by rw [← hb]; congr 1; simp only [bundleFromPublic, hid, hreg, hspk, hklr, hopk, hso oid (by omega)]; rfl⟩
  · have := hchoice.1; have hA := runCase (some ⟨kid - 2, by omega⟩) none
    dsimp only [runCase] at hA; obtain ⟨b, hb, _⟩ := hA
    exact ⟨b, by rw [← hb]; congr 1; simp only [bundleFromPublic, hid, hreg, hspk, hkot, hsk kid (by omega)]; rfl⟩
  · have := hchoice.1; have := hchoice.2
    have hA := runCase (some ⟨kid - 2, by omega⟩) (some ⟨oid - 1, by omega⟩)
    dsimp only [runCase] at hA; obtain ⟨b, hb, _⟩ := hA
    exact ⟨b, by rw [← hb]; congr 1; simp only [bundleFromPublic, hid, hreg, hspk, hkot, hopk, hsk kid (by omega), hso oid (by omega)]; rfl⟩

end Symbolic.Proofs.Keygen.BootBridge
