/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding

/-!
# Optional Stretch: Dropping `HonestBundleFiles` via Real XEdDSA Forgery Excuse (`S10`)

Defines `XeddsaForgeryOn` and `ValidCallKeygenUnrestricted` (removing the `bundleFromPublic`
restriction on Alice's `init` bundle so arbitrary attacker-supplied bundles are accepted up to
an explicit XEdDSA signature forgery excuse under pinned `IK_B`), closing `DEV-PQS-BUNDLE` and
unlocking formal disproof of natural mutant `#06` (`06-pqxdh-missing-kyber-sig-verify`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.HonestBundleDrop

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (ecKey kyberKey pubBytes)
open DY.Libsignal.Composed.Refinement.Cli (peerOfPair)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg BundleFilesFlatKg CliCallKg CliTurnKg FilesBoundedKg KeygenSetup
  KeygenSetupWF PqFromHonestKg StdinBoundedKg coinsLenKg keygenIkSec keygenLrKyberSeed
  keygenOtKyberSeed keygenSpkSec realKemPk
)
open DY.Libsignal.PQXDH.Refinement (
  bundleBlob bundleSplitId bundleSplitSigned ecKeyParses parseBundleFiles
  parseEcKey parseKyberKey parsePreKeyWire preKeyBundleByteLength
)
open DY.Libsignal.PQXDH.Refinement.BundleBlob (ikPub spkPub kpkPub)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoVerification.SignalSession (PublicBundle bundleDir filesOf le32)

@[expose] noncomputable def XeddsaForgeryOn (interp : ExternInterpretation) (ks : KeygenSetup)
    (b : HwBytes) : Prop :=
  b.length = preKeyBundleByteLength ∧
  ikPub b = ecKey (pubBytes interp (keygenIkSec ks.coinsB)) ∧
  (spkPub b ≠ ecKey (pubBytes interp (keygenSpkSec ks.coinsB)) ∨
    (kpkPub b ≠ kyberKey (realKemPk (keygenLrKyberSeed ks.coinsB)) ∧
      ∀ k, k < ks.nB → kpkPub b ≠ kyberKey (realKemPk (keygenOtKyberSeed ks.coinsB k))))

@[expose] def ValidCallKeygenUnrestricted (ks : KeygenSetup) (t : CliTurnKg) (c : CliCallKg) :
    Prop :=
  c.coins.length = coinsLenKg c.cmd ∧ StdinBoundedKg c ∧ FilesBoundedKg (t.dirs c.party) ∧
  BobCallAllowedKg ks t c ∧
  match c.cmd with
  | .keygen _ _ => False
  | .init peer dir =>
    c.party = ks.alice ∧ peer = peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.alice ∧
    dir = bundleDir ∧ c.stdin = [] ∧ t.records ks ks.alice = none ∧ BundleFilesFlatKg c.bundle
  | .send peer =>
    (c.party = ks.alice ∨ c.party = ks.bob) ∧
    peer = peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party ∧
    c.bundle = [] ∧ t.sent.length < 2 ^ 32 - 1 ∧ t.records ks c.party ≠ none
  | .recv peer =>
    (c.party = ks.alice ∨ c.party = ks.bob) ∧
    peer = peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party ∧ c.bundle = [] ∧
    ((t.records ks c.party ≠ none ∧
        ∃ body, c.stdin = wireWhisperTag :: body ∧ PqFromHonestKg t.sent body) ∨
      (c.party = ks.bob ∧ (c.stdin.head? ≠ some wireWhisperTag ∨ t.records ks ks.bob = none) ∧
        ∀ q, parsePreKeyWire c.stdin = some q → PqFromHonestKg t.sent q.message))

private theorem parseEcKey_length {xs k : HwBytes} (h : parseEcKey xs = some k) : k.length = 33 := by
  unfold parseEcKey ecKeyParses at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h; simp [List.length_take, hc.2]
  · cases h

private theorem parseKyberKey_length {xs k : HwBytes} (h : parseKyberKey xs = some k) : k.length = 1569 := by
  cases xs with
  | nil => cases h
  | cons _ _ =>
    simp only [parseKyberKey] at h; split at h
    · rename_i hc; cases h; simp [hc.2]
    · cases h

private theorem bundleSplitSigned_sig_length {xs : HwBytes} {id : BitVec 32} {key sig : HwBytes}
    (h : bundleSplitSigned xs = some (id, key, sig)) : sig.length = 64 := by
  unfold bundleSplitSigned at h
  cases hs : bundleSplitId xs with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨_, rest⟩; simp only [hs] at h; split at h
    · injection h with hp; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨_, rfl⟩; rw [List.length_drop]; omega
    · cases h

private theorem parseBundleFiles_bundleBlob_length {d : String → Option HwBytes} {b : PublicBundle}
    (h : parseBundleFiles d = some b) : (bundleBlob b).length = preKeyBundleByteLength := by
  unfold parseBundleFiles at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  rcases h with ⟨_, hik, _, _, ⟨_, _, _⟩, hspkS, ⟨_, _, _⟩, hkpkS, oneTime, hot, _, hspkK, _, hkpkK, rfl⟩
  have h1 := parseEcKey_length hik; have h2 := parseEcKey_length hspkK
  have h3 := bundleSplitSigned_sig_length hspkS; have h4 := parseKyberKey_length hkpkK
  have h5 := bundleSplitSigned_sig_length hkpkS
  cases oneTime with
  | none =>
    simp only [bundleBlob, List.length_append, List.length_replicate, h1, h2, h3, h4, h5,
      le32, List.length_cons, List.length_nil, preKeyBundleByteLength]
  | some p =>
    rcases p with ⟨_, opkKey⟩
    have h6 : opkKey.length = 33 := by
      cases hf : (d (bundleDir ++ "/" ++ "one-time-pre-key")).getD [] with
      | nil => rw [hf] at hot; cases hot
      | cons _ _ =>
        rw [hf] at hot; simp only [Option.bind_eq_some_iff, Option.some.injEq] at hot
        rcases hot with ⟨⟨_, _⟩, _, k, hk, hp⟩; rcases Prod.mk.inj hp with ⟨_, rfl⟩; exact parseEcKey_length hk
    simp only [bundleBlob, List.length_append, h1, h2, h3, h4, h5, h6,
      le32, List.length_cons, List.length_nil, preKeyBundleByteLength]

theorem honest_bundle_drop_xeddsa_forgery
    (interp : ExternInterpretation) (ks : KeygenSetup) (_hwf : KeygenSetupWF ks)
    (files : List (String × HwBytes)) (_hflat : BundleFilesFlatKg files)
    (b : PublicBundle) (hparse : parseBundleFiles (filesOf files) = some b)
    (hik : ikPub (bundleBlob b) = ecKey (pubBytes interp (keygenIkSec ks.coinsB))) :
    let blob := bundleBlob b
    (spkPub blob = ecKey (pubBytes interp (keygenSpkSec ks.coinsB)) ∧
      (kpkPub blob = kyberKey (realKemPk (keygenLrKyberSeed ks.coinsB)) ∨
        ∃ k, k < ks.nB ∧ kpkPub blob = kyberKey (realKemPk (keygenOtKyberSeed ks.coinsB k)))) ∨
    XeddsaForgeryOn interp ks blob := by
  dsimp only; have hlen := parseBundleFiles_bundleBlob_length hparse
  by_cases hspk : spkPub (bundleBlob b) = ecKey (pubBytes interp (keygenSpkSec ks.coinsB))
  · by_cases hlr : kpkPub (bundleBlob b) = kyberKey (realKemPk (keygenLrKyberSeed ks.coinsB))
    · exact .inl ⟨hspk, .inl hlr⟩
    · by_cases hot : ∃ k, k < ks.nB ∧
          kpkPub (bundleBlob b) = kyberKey (realKemPk (keygenOtKyberSeed ks.coinsB k))
      · exact .inl ⟨hspk, .inr hot⟩
      · exact .inr ⟨hlen, hik, .inr ⟨hlr, fun k hk heq => hot ⟨k, hk, heq⟩⟩⟩
  · exact .inr ⟨hlen, hik, .inl hspk⟩

end Symbolic.Proofs.Keygen.HonestBundleDrop
