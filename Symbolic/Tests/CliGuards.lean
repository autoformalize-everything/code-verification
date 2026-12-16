/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness
public import Symbolic.Proofs.SpecLemmas.ElfBindingSha256
public import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ExternWitness

/-!
# Kernel-Checked Guards on the Symbolic CLI Setup and Primitive Agreement Boundary

Checks CLI setup identifiers (`aliceUuid`, `bobUuid`, session file paths), `elfRel` / `cliRun`
dispatch, and joint satisfiability of `ExternContractsHoldCli`, `HooksMatchInterpretation`,
`HooksMatchPlaced`, `Sha256AgreesOnInput`, and `RealHooksAgreeOnInput`.
-/

@[expose] public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open DY
open Arm64 CryptoVerification
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement
open CryptoVerification.SignalSession (CliHooks Inputs Outcome cliRun)
open Symbolic.Proofs.Tests.Refinement.Cli
  (cliWitnessInterp cliWitnessHooks cliWitnessInterp_total cliWitnessInterp_contracts
   cliWitnessHooks_agree)

theorem aliceUuid_ne_bobUuid : aliceUuid ≠ bobUuid := by
  decide +kernel

theorem nameOf_alice_ne_bob {r : ProtocolSetup} (hne : r.alice ≠ r.bob) :
    nameOf r r.alice ≠ nameOf r r.bob := by
  unfold nameOf
  simp only [↓reduceIte, hne.symm]
  exact aliceUuid_ne_bobUuid

theorem peerNameOf_alice_ne_bob {r : ProtocolSetup} (hne : r.alice ≠ r.bob) :
    peerNameOf r r.alice ≠ peerNameOf r r.bob := by
  unfold peerNameOf
  simp only [↓reduceIte, hne.symm]
  exact aliceUuid_ne_bobUuid.symm

theorem peerOf_alice_ne_bob {r : ProtocolSetup} (hne : r.alice ≠ r.bob) :
    peerOf r r.alice ≠ peerOf r r.bob := by
  intro h
  exact peerNameOf_alice_ne_bob hne (congrArg CryptoVerification.SignalSession.Address.name h)

set_option linter.auxLemma false in
private theorem splitSlash_go_cons_ne {c : Char} (cur rest : List Char) (hc : c ≠ '/') :
    AsmCore.splitSlash.go cur (c :: rest) = AsmCore.splitSlash.go (c :: cur) rest := by
  delta AsmCore.splitSlash.go AsmCore.splitSlash.go._f AsmCore.splitSlash.go.match_1
  dsimp only [List.brecOn, List.brecOn.go, List.casesOn]
  split_ifs with h
  · exact absurd h hc
  · rfl

private theorem splitSlash_go_prefix :
    ∀ (pref cur sfx : List Char), '/' ∉ pref →
      AsmCore.splitSlash.go cur (pref ++ sfx) = AsmCore.splitSlash.go (pref.reverse ++ cur) sfx
  | [], cur, sfx, _ => by simp
  | c :: pref, cur, sfx, h => by
    have hc : c ≠ '/' := fun heq => h (heq ▸ List.mem_cons_self ..)
    have h' : '/' ∉ pref := fun hm => h (List.mem_cons_of_mem _ hm)
    rw [List.cons_append, splitSlash_go_cons_ne cur _ hc, splitSlash_go_prefix pref (c :: cur) sfx h']
    simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_exists_head :
    ∀ (sfx cur : List Char), ∃ tail rest,
      AsmCore.splitSlash.go cur sfx = String.ofList (cur.reverse ++ tail) :: rest
  | [], cur => ⟨[], [], by simp [AsmCore.splitSlash.go]⟩
  | c :: sfx, cur => by
    by_cases hc : c = '/'
    · subst hc
      exact ⟨[], AsmCore.splitSlash.go [] sfx, by
        have h0 : AsmCore.splitSlash.go cur ('/' :: sfx) = String.ofList cur.reverse :: AsmCore.splitSlash.go [] sfx := rfl
        simpa using h0⟩
    · obtain ⟨tail, rest, ih⟩ := splitSlash_go_exists_head sfx (c :: cur)
      refine ⟨c :: tail, rest, ?_⟩
      rw [splitSlash_go_cons_ne cur sfx hc, ih]
      simp [List.reverse_cons, List.append_assoc]

private theorem keep_seg_of_len_ge_two {xs : List Char} (hlen : 2 ≤ xs.length) :
    (!(String.ofList xs).isEmpty && String.ofList xs != ".") = true := by
  rw [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
  refine ⟨?_, ?_⟩
  · cases heq : (String.ofList xs).isEmpty
    · rfl
    · have h0 : xs = [] := by
        have := String.isEmpty_iff.mp heq
        have := congrArg String.toList this
        simpa using this
      subst h0; simp at hlen
  · intro hdot
    have := congrArg (fun s => s.toList.length) hdot
    simp at this
    omega

private theorem normalizePath_sessions_uuid_head (uuid sfxStr : String)
    (hslash : '/' ∉ uuid.toList) (hlen : 2 ≤ uuid.toList.length) :
    ∃ tail rest,
      Arm64.normalizePath ("sessions/" ++ (uuid ++ sfxStr)) =
        "sessions" :: String.ofList (uuid.toList ++ tail) :: rest := by
  unfold Arm64.normalizePath Arm64.splitSlash
  let sfx := sfxStr.toList
  have h1 : AsmCore.splitSlash.go [] ("sessions/" ++ (uuid ++ sfxStr)).toList =
      "sessions" :: AsmCore.splitSlash.go uuid.toList.reverse sfx := by
    have hsp := splitSlash_go_prefix "sessions".toList [] ('/' :: (uuid.toList ++ sfx)) (by decide)
    have h0 : AsmCore.splitSlash.go ("sessions".toList.reverse ++ []) ('/' :: (uuid.toList ++ sfx)) =
        "sessions" :: AsmCore.splitSlash.go [] (uuid.toList ++ sfx) := rfl
    have h2 := splitSlash_go_prefix uuid.toList [] sfx hslash
    simpa [sfx, String.toList_append, List.append_assoc, h0] using hsp.trans (congrArg ("sessions" :: ·) h2)
  obtain ⟨tail, rest, hg⟩ := splitSlash_go_exists_head sfx uuid.toList.reverse
  refine ⟨tail, rest.filter (fun seg => !seg.isEmpty && seg != "."), ?_⟩
  rw [h1, hg]
  simp only [List.reverse_reverse]
  have hk := keep_seg_of_len_ge_two (xs := uuid.toList ++ tail) (by simp; omega)
  have hsess : (!("sessions" : String).isEmpty && ("sessions" : String) != ".") = true := by decide
  simp only [List.filter_cons, hsess, hk, ↓reduceIte]

theorem samePath_sessionPathOf_alice_bob_false {r : ProtocolSetup} (hne : r.alice ≠ r.bob) :
    SamePath (sessionPathOf r r.alice) (sessionPathOf r r.bob) = false := by
  unfold sessionPathOf peerOf peerNameOf CryptoVerification.SignalSession.sessionFile
    CryptoVerification.SignalSession.Address.text SamePath
  simp only [↓reduceIte, hne.symm, String.append_assoc]
  apply beq_eq_false_iff_ne.mpr
  intro heq
  obtain ⟨tb, rb, hb⟩ := normalizePath_sessions_uuid_head bobUuid ("." ++ toString (1 : Nat)) (by decide) (by decide)
  obtain ⟨ta, ra, ha⟩ := normalizePath_sessions_uuid_head aliceUuid ("." ++ toString (1 : Nat)) (by decide) (by decide)
  rw [hb, ha] at heq
  have hseg := (List.cons.inj (List.cons.inj heq).2).1
  have hstr := congrArg (fun s => s.toList.take 36) hseg
  have hblen : bobUuid.toList.length = 36 := by decide
  have halen : aliceUuid.toList.length = 36 := by decide
  simp only [String.toList_ofList, List.take_left' hblen, List.take_left' halen] at hstr
  exact absurd hstr (by decide)

theorem sessionPathOf_alice_ne_bob {r : ProtocolSetup} (hne : r.alice ≠ r.bob) :
    sessionPathOf r r.alice ≠ sessionPathOf r r.bob := by
  intro h
  have hf := samePath_sessionPathOf_alice_bob_false hne
  rw [h] at hf
  simp [SamePath] at hf

theorem elfRelGuarded_eq_cliRun
    (elf : Arm64.Process.ElfImage) (interp : ExternInterpretation)
    (W : CliHooks) (i : Inputs) (o : Option Outcome) :
    elfRelGuarded elf interp W i o ↔
      cliRun elf i = o ∧ RealHooksAgreeOnInput W i :=
  Iff.rfl

/-- Joint satisfiability of `ExternContractsHoldCli` and `HooksMatchInterpretation` via
`cliWitnessInterp` and `cliWitnessHooks`. -/
theorem cliWitness_hooksAgree_and_contracts :
    ExternInterpretationTotalOnUsedSymbols cliWitnessInterp ∧
    ExternContractsHoldCli cliWitnessInterp ∧
    HooksMatchInterpretation cliWitnessInterp cliWitnessHooks :=
  ⟨cliWitnessInterp_total, cliWitnessInterp_contracts, cliWitnessHooks_agree⟩

/-- Joint satisfiability of `ExternContractsHoldCli`, `HooksMatchInterpretation`, and unconditional
`Sha256AgreesOnInput` at `withRealSha256Interp` and `withRealSha256`. -/
theorem cliPlacedRealShaWitness_hooksAgree_and_guard :
    let interp₀ := withRealSha256Interp cliWitnessInterp
    let W₀ := withRealSha256 cliWitnessHooks
    ExternContractsHoldCli interp₀ ∧
    HooksMatchInterpretation interp₀ W₀ ∧
    W₀.C.F = CryptoVerification.LibsignalSpqrV1.sha256Compress ∧
    (∀ i, Sha256AgreesOnInput W₀ i) :=
  ⟨externContractsHoldCli_withRealSha256Interp cliWitnessInterp_contracts,
   hooksMatchInterpretation_withRealSha256 cliWitnessHooks_agree,
   rfl,
   fun i => (sha256AgreesOnInput_iff_true_of_eq rfl i).mpr trivial⟩

/-- Joint satisfiability of `ExternContractsHoldCli` and `HooksMatchPlaced` (pinning
`W₀.C.E = CryptoGames.AES256.aes256Enc` and `W₀.C.D = CryptoGames.AES256.aes256Dec`). -/
theorem cliPlacedRealAesWitness_hooksAgree_and_guard :
    ∃ interp₀ W₀,
      ExternInterpretationTotalOnUsedSymbols interp₀ ∧
      ExternContractsHoldCli interp₀ ∧
      HooksMatchPlaced interp₀ W₀ ∧
      W₀.C.E = CryptoGames.AES256.aes256Enc ∧
      W₀.C.D = CryptoGames.AES256.aes256Dec :=
  ⟨Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessInterp,
   Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessHooks,
   Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessInterp_total,
   Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessInterp_contracts,
   Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessHooks_agree_placed,
   rfl, rfl⟩

/-- Joint satisfiability of `ExternContractsHoldCli`, `HooksMatchPlaced`,
`W₀.C.F = sha256Compress`, `W₀.C.E = aes256Enc`, `W₀.C.D = aes256Dec`, and unconditional
`Sha256AgreesOnInput`. -/
theorem cliPlacedRealShaAesWitness_hooksAgree_and_guard :
    let interp₀ := withRealSha256Interp Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessInterp
    let W₀ := withRealSha256 Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessHooks
    ExternContractsHoldCli interp₀ ∧
    HooksMatchPlaced interp₀ W₀ ∧
    W₀.C.F = CryptoVerification.LibsignalSpqrV1.sha256Compress ∧
    W₀.C.E = CryptoGames.AES256.aes256Enc ∧
    W₀.C.D = CryptoGames.AES256.aes256Dec ∧
    (∀ i, Sha256AgreesOnInput W₀ i) :=
  ⟨externContractsHoldCli_withRealSha256Interp
     Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessInterp_contracts,
   hooksMatchPlaced_withRealSha256
     Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessHooks_agree_placed,
   rfl, rfl, rfl,
   fun i => (sha256AgreesOnInput_iff_true_of_eq rfl i).mpr trivial⟩

/-- Unconditional `RealHooksAgreeOnInput` at `realCliHooks`. -/
theorem cliPlacedRealHooks_guard :
    ∀ i, RealHooksAgreeOnInput realCliHooks i :=
  fun i => (realHooksAgreeOnInput_iff_true_of_eq rfl i).mpr trivial

/-- `RealPrimsMatch interp` (`HooksMatchInterpretation interp realCliHooks`) is equivalent to
`HooksMatchPlaced interp realCliHooks`, since `realCliHooks.C.E = aes256Enc` and
`realCliHooks.C.D = aes256Dec` hold by `rfl`. -/
theorem realPrimsMatch_iff_hooksMatchPlaced (interp : ExternInterpretation) :
    RealPrimsMatch interp ↔ HooksMatchPlaced interp realCliHooks :=
  ⟨fun h => ⟨h, rfl, rfl⟩, And.left⟩

/-- `CompRefinesCliForLegacy R` is definitionally `CompRefinesCliForAt (fun _ => R)`. -/
theorem compRefinesCliFor_iff_at_const (R : Inputs → Option Outcome → Prop) :
    CompRefinesCliForLegacy R ↔ CompRefinesCliForAt (fun _ => R) :=
  Iff.rfl

/-- `∃ T : SetupSymbolSemantics, P (withRealSpqr interp T)` is equivalent to
`∃ S : OpaqueSymbolSemantics, RealSpqrMatch S ∧ S.vk = pubBytes interp ∧ P S`, and implies
`∃ S, RealSpqrMatch S ∧ P S`. -/
theorem exists_withRealSpqr_iff_realSpqrMatch_and_vk (interp : ExternInterpretation)
    (P : OpaqueSymbolSemantics → Prop) :
    (∃ T : SetupSymbolSemantics, P (withRealSpqr interp T)) ↔
      (∃ S : OpaqueSymbolSemantics, RealSpqrMatch S ∧ S.vk = pubBytes interp ∧ P S) :=
  exists_withRealSpqr_iff interp P

theorem exists_withRealSpqr_imp_realSpqrMatch (interp : ExternInterpretation)
    (P : OpaqueSymbolSemantics → Prop) :
    (∃ T : SetupSymbolSemantics, P (withRealSpqr interp T)) →
      (∃ S : OpaqueSymbolSemantics, RealSpqrMatch S ∧ P S) := by
  intro h
  obtain ⟨S, hSpqr, _, hP⟩ := (exists_withRealSpqr_iff interp P).mp h
  exact ⟨S, hSpqr, hP⟩

end DY.Libsignal.Composed.Refinement.Cli
