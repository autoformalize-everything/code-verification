/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot
public import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import

/-!
# Flat-Bundle Regularity, Scrubbing, and Typed-Bundle Lemmas

Proves that flat bundle file lists satisfy `RegularFileList` and `IsScrubbedPath`, and that
`parseBundleFiles` produces `BundleTyped` bundles.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace DY.Libsignal.Composed.Refinement.Cli.ParD3

cref_open
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.SignalSession
open Symbolic.Swarm.CREF.Cli

theorem regularFileList_of_bundleFilesFlat {files : List (String × HwBytes)}
    (hflat : BundleFilesFlat files) : RegularFileList files := fun f hf => by
  obtain ⟨⟨_, hp⟩, _⟩ := hflat f hf
  exact regularFile_two hp (by decide) f (List.mem_singleton.mpr rfl)

theorem isScrubbedPath_of_bundleFilesFlat {files : List (String × HwBytes)}
    (hflat : BundleFilesFlat files) : ∀ f ∈ files, IsScrubbedPath f.1 = true := fun f hf => by
  obtain ⟨⟨_, hp⟩, _⟩ := hflat f hf; unfold IsScrubbedPath; simp [hp]

private theorem parseEcKey_inv {bs out : HwBytes} (h : parseEcKey bs = some out) :
    out.length = 33 ∧ out.head? = some 5#8 := by
  cases bs with
  | nil => simp [parseEcKey, ecKeyParses] at h
  | cons t rest =>
    simp only [parseEcKey, ecKeyParses, List.head?_cons, Option.some_beq_some, beq_iff_eq,
      List.length_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    split_ifs at h with ht; injection h with hout; subst hout
    rcases ht with ⟨rfl, hlen⟩
    exact ⟨by simp [List.take_succ_cons]; omega, rfl⟩

private theorem parseKyberKey_inv {bs out : HwBytes} (h : parseKyberKey bs = some out) :
    out.length = 1569 ∧ out.head? = some 8#8 := by
  cases bs with
  | nil => simp [parseKyberKey] at h
  | cons t rest =>
    dsimp only [parseKyberKey] at h; split_ifs at h with ht
    injection h with hout; subst hout; rcases ht with ⟨rfl, hlen⟩
    exact ⟨by simp [hlen], rfl⟩

private theorem bundleSplitSigned_sig_len {bs : HwBytes} {id : BitVec 32} {k sig : HwBytes}
    (h : bundleSplitSigned bs = some (id, k, sig)) : sig.length = 64 := by
  unfold bundleSplitSigned at h
  rcases hbs : bundleSplitId bs with _ | ⟨_, rest⟩
  · rw [hbs] at h; cases h
  · rw [hbs] at h; dsimp only at h; split_ifs at h with hlen
    injection h with hp; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨_, rfl⟩
    simp [List.length_drop]; omega

theorem bundleTyped_of_parseBundleFiles {d : DirectorySnapshot} {pb : PublicBundle}
    (h : parseBundleFiles d = some pb) : BundleTyped pb := by
  unfold parseBundleFiles at h
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ik, hik, reg, _, ⟨sid, spk, ssig⟩, hss, ⟨kid, kpk, ksig⟩, hks,
    ot, hot, sk, hsk, kk, hkk, rfl⟩ := h
  obtain ⟨hik1, hik2⟩ := parseEcKey_inv hik
  obtain ⟨hsk1, hsk2⟩ := parseEcKey_inv hsk
  obtain ⟨hkk1, hkk2⟩ := parseKyberKey_inv hkk
  refine ⟨hik1, hik2, hsk1, hsk2, bundleSplitSigned_sig_len hss,
    hkk1, hkk2, bundleSplitSigned_sig_len hks, fun id1 key1 hs => ?_⟩
  subst hs
  cases hf : (d (bundleDir ++ "/" ++ "one-time-pre-key")).getD [] with
  | nil => rw [hf] at hot; cases hot
  | cons b0 bs =>
    rw [hf] at hot; simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hot
    obtain ⟨⟨_, kb⟩, _, k', hk', _, rfl⟩ := hot
    exact parseEcKey_inv hk'

/--
info: 'DY.Libsignal.Composed.Refinement.Cli.ParD3.slot_rpk_d3_pqModelRel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slot_rpk_d3_pqModelRel

end DY.Libsignal.Composed.Refinement.Cli.ParD3
