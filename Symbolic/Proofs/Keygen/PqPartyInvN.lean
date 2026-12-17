/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Cli.AddressParams -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge

/-!
# Generalized Multi-Key Directory Invariant (`PqPartyInvN`, `S05`)

Generalizes `PqPartyInv` to `0 ≤ nA, nB ≤ 100`, arbitrary valid `(aliceAddr, bobAddr)`,
untouched `public/*` files, `DirReadEquiv`, `nB` one-time X25519/Kyber-1024 pre-keys, and
`encodeDirForAddrs` path nodup/regularity.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.PqPartyInvN

open CryptoGames (Party)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (pubBytes)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot ValidCliAddress addrOfPair isAciUuid peerOfPair textBytes
)
open DY.Libsignal.Composed.Refinement.Keygen (
  KeygenSetup KeygenSetupWF PartyPublicMatches keygenIkSec
  keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed
  keygenRegId keygenSpkNonce keygenSpkSec realOpaqueSem realXeddsaSignSym
)
open CryptoVerification.E2E (
  PEParams djbKey encodeRecordUnderExtras keyPairOf kyberKey
)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure encodeProto3BytesField
)
open CryptoVerification.SignalSession (
  Address DirReadEquiv PqKyberKey PqParty addressFile baseKeysBytes
  baseKeysFile identityFile identityKeyPairFile isBaseKeysPath isPublicPath
  kyberRecordBytes lastResortKyberPreKeyFile le32 oneTimeKyberPreKeyFile
  oneTimePreKeyFile oneTimeRecordBytes registrationIdFile sessionFile
  signedPreKeyFile signedRecordBytes filesOf
)
open LibsignalBinary.UntrustedSpecs.Cli (ReachablePqxdhSessionFor)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList baseKeysFile_norm_ne_lr head_norm_dir_nat_suf normalizePath_dir_nat_suf
  normalizePath_two regularFile_root regularFile_two toString_nat_seg
)

/-- Maps participant `p` in `ks` to the binary 2-party tag (`Party.A` for Alice, `Party.B` for Bob). -/
@[expose] def partyTagOf (ks : KeygenSetup) (p : Participant) : Party :=
  if p = ks.alice then .A else .B

/-- Coin tape and pre-key count `(coins, n)` belonging to participant `p` in `ks`. -/
@[expose] def coinsOfParty (ks : KeygenSetup) (p : Participant) : HwBytes × Nat :=
  if p = ks.alice then (ks.coinsA, ks.nA) else (ks.coinsB, ks.nB)

/-- Peer identity secret belonging to `p`'s counterparty in `ks`. -/
@[expose] def peerIkSecOf (ks : KeygenSetup) (p : Participant) : HwBytes :=
  if p = ks.alice then keygenIkSec ks.coinsB else keygenIkSec ks.coinsA

/-- Private-store file encoding for arbitrary `(myAddr, peerAddr)` pair, omitting empty
`.base-keys` files (generalizing `PqDir.encodeDirForNoEmptyBaseKeys` from hardcoded 2-party
UUIDs to arbitrary valid `(aliceAddr, bobAddr)`). -/
@[expose] def encodeDirForAddrs (W : PEParams) (myAddr peerAddr : Address) (st : PqParty) :
    List (String × HwBytes) :=
  [(addressFile, textBytes myAddr.text),
   (identityKeyPairFile, IdentityKeyPairStructure.encode
      ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
   (registrationIdFile, le32 st.me.regId)] ++
  (match st.peerId with
   | some k => [(identityFile peerAddr.name, k.serialize)]
   | none => []) ++
  (match st.session with
   | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)]
   | none => []) ++
  st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)) ++
  st.oneTime.map (fun (i, k) =>
    (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])) ++
  st.kyberOneTime.map (fun (i, k) =>
    (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
  (st.kyberLastResort.map fun (i, k, seen) =>
    (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
      if seen.isEmpty then [] else [(baseKeysFile i, CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten

/-- Expected `PqKyberKey` record generated from `(ikSec, seed, nonce)`. -/
@[expose] noncomputable def expectedKyberKey (ikSec seed nonce : HwBytes) : PqKyberKey :=
  let (pkRaw, skRaw) := kyber1024KeyPair seed
  let pkVec := toByteVec 1568 pkRaw
  let skVec := toByteVec 3168 skRaw
  let sigVec := toByteVec 64 (realXeddsaSignSym ikSec nonce (0x08#8 :: pkVec.toList))
  ⟨pkVec, skVec, sigVec, 0#64⟩

/-- Address-parametric per-party directory invariant for `keygen`-bootstrapped runs (`0 ≤ nA, nB ≤ 100`,
arbitrary valid `(aliceAddr, bobAddr)`, untouched `public/*`, `DirReadEquiv` bridging absent vs
empty `1.base-keys`, and exact tracking of `n` OPKs + `n` one-time Kyber pre-keys). -/
structure PartyInvFor (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (accepted : List HwBytes) (p : Participant) (st : PqParty) (d : DirectorySnapshot) : Prop where
  party_eq : st.party = partyTagOf ks p
  me_eq :
    let (coins, _) := coinsOfParty ks p
    st.me = ⟨toByteVec 32 (keygenIkSec coins), keygenRegId coins⟩
  peerId_eq :
    st.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (peerIkSecOf ks p))⟩⟩
  signed_eq :
    let (coins, _) := coinsOfParty ks p
    let spkSec := keygenSpkSec coins
    let spkSig := realXeddsaSignSym (keygenIkSec coins) (keygenSpkNonce coins)
      (0x05#8 :: pubBytes interp spkSec)
    st.signed = [(1#32, ⟨toByteVec 32 spkSec, toByteVec 64 spkSig, 0#64⟩)]
  oneTime_len :
    let (_, n) := coinsOfParty ks p
    st.oneTime.length = n
  oneTime_entries :
    let (coins, n) := coinsOfParty ks p
    ∀ k, k < n →
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec coins k))) ∨
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none)
  kyberOneTime_len :
    let (_, n) := coinsOfParty ks p
    st.kyberOneTime.length = n
  kyberOneTime_entries :
    let (coins, n) := coinsOfParty ks p
    ∀ k, k < n →
      st.kyberOneTime[k]? =
        some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
            (keygenOtKyberNonce coins k))) ∨
      st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none)
  kyberLastResort_inv :
    let (coins, _) := coinsOfParty ks p
    ∃ seen,
      st.kyberLastResort =
        [(1#32, expectedKyberKey (keygenIkSec coins) (keygenLrKyberSeed coins)
          (keygenLrKyberNonce coins), seen)] ∧
      (∀ q ∈ seen, q.1 = 1#32) ∧
      (p = ks.bob →
        ∀ bk : HwBytes, bk ∈ accepted ↔
          ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (1#32, v) ∈ seen)
  session_reach : ∀ x g, st.session = some (x, g) →
    (∃ g₀, ReachablePqxdhSessionFor P ks.aliceAddr ks.bobAddr st.me x g₀ ∧
      g₀.party = g.party ∧ g₀.session = g.session) ∧
    g.party = st.party
  dir_read_equiv :
    DirReadEquiv d
      (filesOf (encodeDirForAddrs P
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st))
  public_matches :
    let (coins, n) := coinsOfParty ks p
    PartyPublicMatches interp (realOpaqueSem interp) coins n d

/-! ## 1. `DirReadEquiv`, `ValidCliAddress` Path Normalization, and `encodeDirForAddrs` Algebra -/

theorem dirReadEquiv_symm {f₁ f₂ : DirectorySnapshot} (h : DirReadEquiv f₁ f₂) : DirReadEquiv f₂ f₁ :=
  ⟨fun p hp hb => (h.1 p hp hb).symm, fun i => (h.2 i).symm⟩
theorem dirReadEquiv_trans {f₁ f₂ f₃ : DirectorySnapshot}
    (h₁₂ : DirReadEquiv f₁ f₂) (h₂₃ : DirReadEquiv f₂ f₃) : DirReadEquiv f₁ f₃ :=
  ⟨fun p hp hb => (h₁₂.1 p hp hb).trans (h₂₃.1 p hp hb), fun i => (h₁₂.2 i).trans (h₂₃.2 i)⟩

theorem partyTagOf_bob {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) : partyTagOf ks ks.bob = .B := by
  simp [partyTagOf, hne.symm]
theorem coinsOfParty_bob {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    coinsOfParty ks ks.bob = (ks.coinsB, ks.nB) := by simp [coinsOfParty, hne.symm]
theorem peerIkSecOf_bob {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    peerIkSecOf ks ks.bob = keygenIkSec ks.coinsA := by simp [peerIkSecOf, hne.symm]

theorem validCliAddress_of_peerOfPair {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (p : Participant) : ValidCliAddress (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) := by
  unfold peerOfPair; split_ifs; exact hwf.2.1.2.1; exact hwf.2.1.1

theorem n_le_100_of_coinsOfParty {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (p : Participant) :
    (coinsOfParty ks p).2 ≤ 100 := by
  unfold coinsOfParty; split_ifs; exact hwf.2.2.1; exact hwf.2.2.2.1

theorem isPublicPath_false_of_head_ne {p h : String}
    (hh : (Arm64.normalizePath p).head? = some h) (hne : h ≠ "public") : isPublicPath p = false := by
  unfold isPublicPath; cases hn : Arm64.normalizePath p with
  | nil => rfl
  | cons _ _ =>
    rw [hn] at hh; rcases Option.some.inj hh with rfl; split
    · rename_i _ heq; exact absurd (List.cons.inj heq).1 hne
    · rfl

private theorem norm_dir_nat {d suf : String} (n : Nat)
    (h1 : '/' ∉ d.toList := by decide) (h2 : d.isEmpty = false := by decide)
    (h3 : (d != ".") = true := by decide) (h4 : '/' ∉ suf.toList := by decide) :
    Arm64.normalizePath (d ++ "/" ++ toString n ++ suf) = [d, toString n ++ suf] :=
  normalizePath_dir_nat_suf n h1 h2 h3 h4

private theorem head_dir_nat {d suf : String} (n : Nat)
    (h1 : '/' ∉ d.toList := by decide) (h2 : d.isEmpty = false := by decide)
    (h3 : (d != ".") = true := by decide) (h4 : '/' ∉ suf.toList := by decide) :
    (Arm64.normalizePath (d ++ "/" ++ toString n ++ suf)).head? = some d :=
  head_norm_dir_nat_suf d suf n h1 h2 h3 h4

theorem not_isBaseKeysPath_of_head_ne {p h : String}
    (hh : (Arm64.normalizePath p).head? = some h) (hne : h ≠ "last-resort-kyber-pre-keys") :
    ¬ isBaseKeysPath p := by
  rintro ⟨i, hi⟩
  have hbi : (Arm64.normalizePath (baseKeysFile i)).head? = some "last-resort-kyber-pre-keys" :=
    head_dir_nat (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
  rw [hi, hbi] at hh; exact hne (Option.some.inj hh).symm

theorem normalizePath_public_slash (s : String) :
    Arm64.normalizePath ("public/" ++ s) = "public" :: Arm64.normalizePath s := by
  unfold Arm64.normalizePath Arm64.splitSlash
  rw [String.toList_append, show ("public/" : String).toList = ['p', 'u', 'b', 'l', 'i', 'c', '/'] by decide]
  simp [AsmCore.splitSlash.go]

theorem isPublicPath_public_slash (s : String) : isPublicPath ("public/" ++ s) = true := by
  unfold isPublicPath; rw [normalizePath_public_slash]; rfl

theorem partyPublicMatches_of_agree_public {interp : ExternInterpretation}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {coins : HwBytes} {n : Nat} {d₁ d₂ : DirectorySnapshot}
    (hag : ∀ p, isPublicPath p = true → d₁ p = d₂ p) :
    PartyPublicMatches interp S coins n d₁ ↔ PartyPublicMatches interp S coins n d₂ := by
  have hcat : ∀ a b, d₁ ("public/" ++ a ++ b) = d₂ ("public/" ++ a ++ b) := fun a b => by
    rw [String.append_assoc]; exact hag _ (isPublicPath_public_slash _)
  unfold PartyPublicMatches
  simp only [hag "public/identity-key" (by decide), hag "public/registration-id" (by decide),
    hag "public/signed-pre-keys/1" (by decide), hag "public/last-resort-kyber-pre-keys/1" (by decide),
    show ∀ k, d₁ ("public/one-time-pre-keys/" ++ toString (k + 1)) =
      d₂ ("public/one-time-pre-keys/" ++ toString (k + 1)) from fun k => hcat "one-time-pre-keys/" _,
    show ∀ k, d₁ ("public/one-time-kyber-pre-keys/" ++ toString (k + 2)) =
      d₂ ("public/one-time-kyber-pre-keys/" ++ toString (k + 2)) from fun k => hcat "one-time-kyber-pre-keys/" _]

private theorem seg_props_of_len_ge_two {s : String} (hlen : 2 ≤ s.toList.length) :
    s.isEmpty = false ∧ (s != ".") = true := by
  refine ⟨?_, by rw [bne_iff_ne]; intro he; rw [he] at hlen; exact absurd hlen (by decide)⟩
  cases he : s.isEmpty; · rfl
  have h0 := congrArg String.toList (String.isEmpty_iff.mp he); rw [h0] at hlen; simp at hlen

private theorem isAciUuid_seg_props {s : String} (h : isAciUuid s = true) :
    '/' ∉ s.toList ∧ s.isEmpty = false ∧ (s != ".") = true ∧ s.toList.length = 36 := by
  unfold isAciUuid at h; rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have ⟨he, hd⟩ := seg_props_of_len_ge_two (by omega : 2 ≤ s.toList.length)
  refine ⟨fun hm => ?_, he, hd, hlen⟩
  obtain ⟨i, hi, hg⟩ := List.getElem_of_mem hm
  have hci := hall i (List.mem_range.mpr (hlen ▸ hi)); dsimp only at hci
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hg] at hci
  split_ifs at hci <;> exact absurd hci (by decide)

theorem normalizePath_identityFile_of_valid {a : Address} (ha : ValidCliAddress a) :
    Arm64.normalizePath (identityFile a.name) = ["identities", a.name] :=
  let ⟨h1, h2, h3, _⟩ := isAciUuid_seg_props ha.1
  normalizePath_two (d := "identities") (s := a.name) (by decide) (by decide) (by decide) h1 h2 h3

theorem normalizePath_sessionFile_of_valid {a : Address} (ha : ValidCliAddress a) :
    Arm64.normalizePath (sessionFile a) = ["sessions", a.text] := by
  obtain ⟨hnsl, _, _, hlen⟩ := isAciUuid_seg_props ha.1
  have htext_len : 2 ≤ a.text.toList.length := by
    unfold Address.text; simp only [String.toList_append, List.length_append, hlen]; omega
  obtain ⟨he, hd⟩ := seg_props_of_len_ge_two htext_len
  refine normalizePath_two (d := "sessions") (s := a.text) (by decide) (by decide) (by decide) ?_ he hd
  unfold Address.text; simp only [String.toList_append]; intro hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact (List.mem_append.mp h1).elim hnsl (absurd · (by decide))
  · exact (toString_nat_seg a.device).1 h2

private theorem toString_bv32_inj {a b : BitVec 32} (h : toString a.toNat = toString b.toNat) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList, String.toList_ofList] at hl
  exact BitVec.eq_of_toNat_eq (by simpa only [Nat.ofDigitChars_ten_toDigits] using congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl)

private theorem baseKeysFile_norm_inj {i j : BitVec 32}
    (h : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath (baseKeysFile j)) : i = j := by
  have h1 := norm_dir_nat (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
  have h2 := norm_dir_nat (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") j.toNat
  have hs : toString i.toNat ++ ".base-keys" = toString j.toNat ++ ".base-keys" :=
    (List.cons.inj ((List.cons.inj (h1.symm.trans (h.trans h2))).2)).1
  have hl : (toString i.toNat).toList ++ (".base-keys" : String).toList =
      (toString j.toNat).toList ++ (".base-keys" : String).toList := by
    simpa only [String.toList_append] using congrArg String.toList hs
  exact toString_bv32_inj (by rw [← String.ofList_toList (s := toString i.toNat),
    ← String.ofList_toList (s := toString j.toNat), List.append_cancel_right hl])

private theorem regularFile_two_entry {p : String} {bs : HwBytes} {d s : String}
    (hnp : Arm64.normalizePath p = [d, s])
    (hd : d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs := by decide) :
    Arm64.normalizePath (p, bs).1 ≠ [] ∧
    Arm64.normalizePath (p, bs).1 ∉ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath ∧
    (∀ d' ∈ Symbolic.Swarm.CREF.Cli.topFileDirs, Arm64.normalizePath (p, bs).1 ≠ [d']) ∧
    ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath (p, bs).1)).dropLast,
      ∃ d' ∈ Symbolic.Swarm.CREF.Cli.topFileDirs, pref = [d'] :=
  regularFile_two (v := bs) hnp hd (p, bs) (List.mem_singleton.mpr rfl)

theorem regularFileList_encodeDirForAddrs (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty) :
    RegularFileList (encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf; unfold encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ |
      ⟨⟨i, _⟩, _, rfl⟩ | ⟨_, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hp : st.peerId <;> simp [hp] at h; subst h
    exact regularFile_two_entry (normalizePath_identityFile_of_valid hpeer)
  · cases hs : st.session <;> simp [hs] at h; subst h
    exact regularFile_two_entry (normalizePath_sessionFile_of_valid hpeer)
  · exact regularFile_two_entry (by simpa [signedPreKeyFile] using norm_dir_nat (d := "signed-pre-keys") (suf := "") i.toNat)
  · exact regularFile_two_entry (by simpa [oneTimePreKeyFile] using norm_dir_nat (d := "one-time-pre-keys") (suf := "") i.toNat)
  · exact regularFile_two_entry (by simpa [oneTimeKyberPreKeyFile] using norm_dir_nat (d := "one-time-kyber-pre-keys") (suf := "") i.toNat)
  · rcases List.mem_cons.mp hl with rfl | hl'
    · exact regularFile_two_entry (by simpa [lastResortKyberPreKeyFile] using norm_dir_nat (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat)
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        exact regularFile_two_entry (norm_dir_nat (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat)

private theorem nodup_append_of_head_in {l₁ l₂ : List Arm64.FsPath} {s₁ s₂ : List String}
    (h₁ : l₁.Nodup ∧ ∀ p ∈ l₁, ∃ t ∈ s₁, p.head? = some t)
    (h₂ : l₂.Nodup ∧ ∀ q ∈ l₂, ∃ t ∈ s₂, q.head? = some t)
    (hdisj : ∀ t ∈ s₁, t ∉ s₂) :
    (l₁ ++ l₂).Nodup ∧ ∀ p ∈ l₁ ++ l₂, ∃ t ∈ s₁ ++ s₂, p.head? = some t :=
  ⟨List.nodup_append.mpr ⟨h₁.1, h₂.1, fun p hp q hq heq => by
      obtain ⟨t₁, ht₁, hp₁⟩ := h₁.2 p hp; obtain ⟨t₂, ht₂, hq₂⟩ := h₂.2 q hq
      rw [heq, hq₂] at hp₁; exact hdisj t₁ ht₁ ((Option.some.inj hp₁) ▸ ht₂)⟩,
   fun p hp => (List.mem_append.mp hp).elim
      (fun h => let ⟨t, ht, hp'⟩ := h₁.2 p h; ⟨t, List.mem_append_left _ ht, hp'⟩)
      (fun h => let ⟨t, ht, hp'⟩ := h₂.2 p h; ⟨t, List.mem_append_right _ ht, hp'⟩)⟩

private theorem nodup_dir_nat_map {α : Type} {d : String}
    (f : BitVec 32 → α → HwBytes) (l : List (BitVec 32 × α)) (hnd : (l.map Prod.fst).Nodup)
    (hd1 : '/' ∉ d.toList := by decide) (hd2 : d.isEmpty = false := by decide)
    (hd3 : (d != ".") = true := by decide) :
    ((l.map fun x => (d ++ "/" ++ toString x.1.toNat, f x.1 x.2)).map fun e => Arm64.normalizePath e.1).Nodup ∧
      ∀ p ∈ (l.map fun x => (d ++ "/" ++ toString x.1.toNat, f x.1 x.2)).map fun e => Arm64.normalizePath e.1,
        ∃ t ∈ [d], p.head? = some t := by
  have hmap : ((l.map fun x => (d ++ "/" ++ toString x.1.toNat, f x.1 x.2)).map fun e => Arm64.normalizePath e.1) =
      (l.map Prod.fst).map fun i => Arm64.normalizePath (d ++ "/" ++ toString i.toNat) := by simp [List.map_map, Function.comp]
  rw [hmap]
  refine ⟨List.Nodup.map (fun i j hij => ?_) hnd, fun p hp => ?_⟩
  · have hi : Arm64.normalizePath (d ++ "/" ++ toString i.toNat) = [d, toString i.toNat] := by simpa using norm_dir_nat (d := d) (suf := "") i.toNat hd1 hd2 hd3
    have hj : Arm64.normalizePath (d ++ "/" ++ toString j.toNat) = [d, toString j.toNat] := by simpa using norm_dir_nat (d := d) (suf := "") j.toNat hd1 hd2 hd3
    exact toString_bv32_inj (List.cons.inj ((List.cons.inj (hi.symm.trans (hij.trans hj))).2)).1
  · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact ⟨d, List.mem_singleton.mpr rfl, by simpa using head_dir_nat (d := d) (suf := "") i.toNat hd1 hd2 hd3⟩

private theorem nodup_kyberLastResort_map
    (l : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)))
    (hnd : (l.map Prod.fst).Nodup) :
    let entries := (l.map fun (i, k, seen) =>
      (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
        if seen.isEmpty then [] else [(baseKeysFile i, baseKeysBytes seen)]).flatten
    (entries.map fun e => Arm64.normalizePath e.1).Nodup ∧
      ∀ p ∈ entries.map (fun e => Arm64.normalizePath e.1), ∃ t ∈ ["last-resort-kyber-pre-keys"], p.head? = some t := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨i, k, seen⟩; rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ih_nd, ih_hd⟩ := ih hnd.2
    have hmem_tl : ∀ q ∈ ((tl.map fun (j, k', seen') => (lastResortKyberPreKeyFile j, kyberRecordBytes j k') ::
          if seen'.isEmpty then [] else [(baseKeysFile j, baseKeysBytes seen')]).flatten).map (fun e => Arm64.normalizePath e.1),
        ∃ j ∈ tl.map Prod.fst, q = Arm64.normalizePath (lastResortKyberPreKeyFile j) ∨ q = Arm64.normalizePath (baseKeysFile j) := by
      intro q hq; rcases List.mem_map.mp hq with ⟨_, he, rfl⟩; rcases List.mem_flatten.mp he with ⟨_, hb, h1⟩
      rcases List.mem_map.mp hb with ⟨⟨j, _, _⟩, hj, rfl⟩; refine ⟨j, List.mem_map_of_mem hj, ?_⟩
      rcases List.mem_cons.mp h1 with rfl | h2
      · exact .inl rfl
      · split_ifs at h2; cases h2; rw [List.mem_singleton.mp h2]; exact .inr rfl
    have hlr_nm : Arm64.normalizePath (lastResortKyberPreKeyFile i) ∉ _ := fun hm => by
      obtain ⟨j, hj, hq | hq⟩ := hmem_tl _ hm
      · have hi := by simpa [lastResortKyberPreKeyFile] using norm_dir_nat (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
        have hj' := by simpa [lastResortKyberPreKeyFile] using norm_dir_nat (d := "last-resort-kyber-pre-keys") (suf := "") j.toNat
        exact hnd.1 (toString_bv32_inj (List.cons.inj ((List.cons.inj (hi.symm.trans (hq.trans hj'))).2)).1 ▸ hj)
      · exact baseKeysFile_norm_ne_lr i j hq
    have hbk_nm : Arm64.normalizePath (baseKeysFile i) ∉ _ := fun hm =>
      let ⟨j, hj, hq⟩ := hmem_tl _ hm
      hq.elim (fun h => baseKeysFile_norm_ne_lr j i h.symm) (fun h => hnd.1 (baseKeysFile_norm_inj h ▸ hj))
    have hhd_lr : (Arm64.normalizePath (lastResortKyberPreKeyFile i)).head? = some "last-resort-kyber-pre-keys" := by
      simpa [lastResortKyberPreKeyFile] using head_dir_nat (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
    have hhd_bk : (Arm64.normalizePath (baseKeysFile i)).head? = some "last-resort-kyber-pre-keys" :=
      head_dir_nat (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
    dsimp only; simp only [List.map_cons, List.flatten_cons, List.cons_append, List.map_append]
    split_ifs
    · simp only [List.map_nil, List.nil_append]
      exact ⟨List.nodup_cons.mpr ⟨hlr_nm, ih_nd⟩, fun p hp => (List.mem_cons.mp hp).elim
        (fun h => h ▸ ⟨_, List.mem_singleton.mpr rfl, hhd_lr⟩) (ih_hd p)⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      exact ⟨List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim (baseKeysFile_norm_ne_lr i i) hlr_nm,
          List.nodup_cons.mpr ⟨hbk_nm, ih_nd⟩⟩, fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨_, List.mem_singleton.mpr rfl, hhd_lr⟩)
          fun hp' => (List.mem_cons.mp hp').elim (fun h => h ▸ ⟨_, List.mem_singleton.mpr rfl, hhd_bk⟩) (ih_hd p)⟩

@[expose] def encodeDirForAddrsHeads (hasSess : Bool) : List String :=
  ["address", "identity-key-pair", "registration-id", "identities"] ++
    (if hasSess then ["sessions"] else []) ++
    ["signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]

theorem encodeDirForAddrs_norm_nodup_and_heads (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty)
    (hsig : (st.signed.map Prod.fst).Nodup) (hot : (st.oneTime.map Prod.fst).Nodup)
    (hkot : (st.kyberOneTime.map Prod.fst).Nodup) (hklr : (st.kyberLastResort.map Prod.fst).Nodup) :
    ((encodeDirForAddrs W myAddr peerAddr st).map fun f => Arm64.normalizePath f.1).Nodup ∧
      ∀ p ∈ (encodeDirForAddrs W myAddr peerAddr st).map (fun f => Arm64.normalizePath f.1),
        ∃ t ∈ encodeDirForAddrsHeads st.session.isSome, p.head? = some t := by
  let nf : String × HwBytes → Arm64.FsPath := fun f => Arm64.normalizePath f.1
  let base := [(addressFile, textBytes myAddr.text),
      (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
      (registrationIdFile, le32 st.me.regId)]
  have hopt : ∀ (l : List (String × HwBytes)) (p d : String) (s : List String),
      (l = [] ∨ ∃ bs, l = [(p, bs)] ∧ d ∈ s) → (Arm64.normalizePath p).head? = some d →
      (l.map nf).Nodup ∧ ∀ q ∈ l.map nf, ∃ t ∈ s, q.head? = some t := fun l p d s hl hhd => by
    rcases hl with rfl | ⟨bs, rfl, hds⟩
    · simp
    · exact ⟨List.nodup_singleton _, fun q hq => ⟨d, hds, by rw [List.mem_singleton.mp hq]; exact hhd⟩⟩
  have h0 : (base.map nf).Nodup ∧
      ∀ p ∈ base.map nf, ∃ t ∈ ["address", "identity-key-pair", "registration-id"], p.head? = some t := by
    dsimp only [base, nf, List.map]; decide
  have h1 := hopt (match st.peerId with | some k => [(identityFile peerAddr.name, k.serialize)] | none => [])
    (identityFile peerAddr.name) "identities" ["identities"]
    (by cases st.peerId with | none => exact .inl rfl | some k => exact .inr ⟨k.serialize, rfl, by simp⟩)
    (by rw [normalizePath_identityFile_of_valid hpeer]; rfl)
  have h2 := hopt (match st.session with | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)] | none => [])
    (sessionFile peerAddr) "sessions" (if st.session.isSome then ["sessions"] else [])
    (by cases st.session with | none => exact .inl rfl | some xg => exact .inr ⟨_, rfl, by simp⟩)
    (by rw [normalizePath_sessionFile_of_valid hpeer]; rfl)
  have hc := nodup_append_of_head_in (nodup_append_of_head_in (nodup_append_of_head_in
    (nodup_append_of_head_in (nodup_append_of_head_in (nodup_append_of_head_in h0 h1 (by decide))
      h2 (by cases st.session.isSome <;> decide))
      (nodup_dir_nat_map (d := "signed-pre-keys") (fun i k => signedRecordBytes W.C i k) st.signed hsig)
      (by cases st.session.isSome <;> decide))
      (nodup_dir_nat_map (d := "one-time-pre-keys")
        (fun i k => match k with | some sk => oneTimeRecordBytes W.C i sk | none => []) st.oneTime hot)
      (by cases st.session.isSome <;> decide))
      (nodup_dir_nat_map (d := "one-time-kyber-pre-keys")
        (fun i k => match k with | some k => kyberRecordBytes i k | none => []) st.kyberOneTime hkot)
      (by cases st.session.isSome <;> decide))
      (nodup_kyberLastResort_map st.kyberLastResort hklr) (by cases st.session.isSome <;> decide)
  unfold encodeDirForAddrs encodeDirForAddrsHeads
  simpa only [base, nf, signedPreKeyFile, oneTimePreKeyFile, oneTimeKyberPreKeyFile,
    List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
    show ("signed-pre-keys" ++ "/") = "signed-pre-keys/" from rfl,
    show ("one-time-pre-keys" ++ "/") = "one-time-pre-keys/" from rfl,
    show ("one-time-kyber-pre-keys" ++ "/") = "one-time-kyber-pre-keys/" from rfl] using hc

theorem encodeDirForAddrs_norm_nodup (W : PEParams) (myAddr : Address) {peerAddr : Address}
    (hpeer : ValidCliAddress peerAddr) (st : PqParty)
    (hsig : (st.signed.map Prod.fst).Nodup) (hot : (st.oneTime.map Prod.fst).Nodup)
    (hkot : (st.kyberOneTime.map Prod.fst).Nodup) (hklr : (st.kyberLastResort.map Prod.fst).Nodup) :
    ((encodeDirForAddrs W myAddr peerAddr st).map fun f => Arm64.normalizePath f.1).Nodup :=
  (encodeDirForAddrs_norm_nodup_and_heads W myAddr hpeer st hsig hot hkot hklr).1

/-! ## 2. Indexed Key Nodup & Multi-Key Store Inversions -/

theorem indexed_keys_nodup {α : Type} {l : List (BitVec 32 × α)} {base n : Nat}
    (hlen : l.length = n) (hb : base + n < 2 ^ 32)
    (hent : ∀ k, k < n → ∃ v, l[k]? = some (BitVec.ofNat 32 (k + base), v)) :
    (l.map Prod.fst).Nodup := by
  have hmap : l.map Prod.fst = (List.range n).map fun k => BitVec.ofNat 32 (k + base) :=
    List.ext_getElem (by simp [hlen]) fun i hi₁ _ => by
      have hi : i < n := by simpa [hlen] using hi₁
      obtain ⟨v, hv⟩ := hent i hi
      rw [List.getElem?_eq_getElem (hlen.symm ▸ hi)] at hv
      simp [Option.some.inj hv]
  rw [hmap]
  refine List.Nodup.map_on (fun a ha b hb' heq => ?_) List.nodup_range
  rw [List.mem_range] at ha hb'
  have hn := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hn
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn; omega

theorem kyberRecordBytes_ne_nil (id : BitVec 32) (k : PqKyberKey) : kyberRecordBytes id k ≠ [] := by
  unfold kyberRecordBytes SignedPreKeyRecordStructure.encode encodeProto3BytesField
  have hpk : kyberKey k.pub ≠ [] := by simp [kyberKey]
  intro h; have h2 := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1).1).2
  simp only [hpk, ↓reduceIte] at h2; exact hpk (List.append_eq_nil_iff.mp h2).2

end Symbolic.Proofs.Keygen.PqPartyInvN
