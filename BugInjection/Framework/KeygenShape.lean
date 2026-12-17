/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.Split
public import Symbolic.Specifications.Concrete.SessionRecordDecidable
public import Symbolic.Specifications.Security.Binary

/-!
# Directory-Opaque `keygen` Refinement Shape and Disproof Combinators

Bug-injection disproof combinators outside every promoted headline's trusted base. Defines the
zero-existential `RefinementShape` `cliCompShapeKeygen` starting from `emptyDirs` + `KeygenBoot` +
`pinPeerIdentity` with closed `realOpaqueSem` (`Ghost := Unit`), together with `0-sorry`
witness-to-disproof combinators refuting `SignalSessionSecureFor` and `SignalSessionSecure`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliCallKg CliEventKg CliReachableKeygen CliTracesKeygen CliTurnKg CoinsFreshKeygen
  CollisionAfterExplainedPrefixKeygen ExplainsKeygen ExternContractsHoldKeygen InputsForKg
  InvertsGuardedKeygen KeygenBoot KeygenSetup KeygenSetupWF RealPrimsMatchKg ValidCallKeygen
  elfRelKg realOpaqueSem
)
open DY.Libsignal.Composed.Security (
  SignalSessionSecure SignalSessionSecureFor
)

/-- Record bundling a `KeygenSetup` and its `KeygenBoot` execution for a mutant ELF witness. -/
structure KeygenWitnessRec (elf : ElfImage) where
  ks : KeygenSetup
  kb : KeygenBoot (elfRelKg elf) ks

/-- Zero-existential `RefinementShape` for directory-opaque `keygen` disproofs against `elf`:
`Ghost := Unit` because `realOpaqueSem interp` fixes all 11 fields of `OpaqueSymbolSemantics`
with zero existential slack! -/
@[expose] noncomputable def cliCompShapeKeygen (elf : ElfImage) : RefinementShape where
  Setup := ElfImage
  Interp := ExternInterpretation
  Rec := KeygenWitnessRec elf
  Ghost := Unit
  Event := CliEventKg
  contracts := fun interp _ => ExternContractsHoldKeygen interp ∧ RealPrimsMatchKg interp
  wf := fun r => KeygenSetupWF r.ks
  ghostOk := fun _ _ _ => True
  traces := fun elf' interp r evs =>
    elf' = elf ∧
    CliTracesKeygen (elfRelKg elf) CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb.rawDirB
      (CliTurnKg.init r.kb.initDirs) evs ∧
    InvertsGuardedKeygen interp CryptoGames.MLKEM.kyber1024KeyPair r.ks evs
  explained := fun interp r _ evs =>
    (∃ g ss vis, ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb
      (realOpaqueSem interp) g ss vis evs) ∨
    CollisionAfterExplainedPrefixKeygen interp CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb
      (realOpaqueSem interp) evs

/-- Refutes `SignalSessionSecureFor (elfRelKg elf)` from a `cliCompShapeKeygen` witness
(`SpecHalf`, `ImplHalf`, and dual-list `CoinsFreshKeygen`). -/
theorem not_signalSessionSecureKeygenFor_of_witness
    {elf : ElfImage}
    {fits : ExternInterpretation → KeygenWitnessRec elf → Prop}
    {τ : List CliEventKg}
    (hs : (cliCompShapeKeygen elf).SpecHalf fits τ)
    (hi : (cliCompShapeKeygen elf).ImplHalf fits elf τ)
    (hcf : ∀ interp r, fits interp r → CoinsFreshKeygen r.ks τ) :
    ¬ SignalSessionSecureFor (elfRelKg elf) := by
  intro hsec
  obtain ⟨interp, r, hfit, ⟨hc, hreal⟩, ⟨_, htr, hinv⟩⟩ := hi
  obtain ⟨hwf, hne⟩ := hs interp r hfit
  refine hne () trivial ?_
  rcases hsec interp hc hreal r.ks hwf r.kb τ htr hinv (hcf interp r hfit) with
    ⟨hex, _⟩ | ⟨evs₁, ev, evs₂, heq, ⟨g, ss, vis, hE, hN⟩, _⟩
  · exact Or.inl hex
  · exact Or.inr ⟨evs₁, ev, evs₂, g, ss, vis, heq, hE, hN⟩

/-- Refutes `SignalSessionSecure bytes` from a parsed-ELF `cliCompShapeKeygen` witness. -/
theorem not_signalSessionSecureKeygen_of_witness
    {bytes : List (BitVec 8)} {τ : List CliEventKg}
    (hwit : ∀ elf : ElfImage, ElfImage.parse bytes = .ok elf →
      ∃ fits : ExternInterpretation → KeygenWitnessRec elf → Prop,
        (cliCompShapeKeygen elf).SpecHalf fits τ ∧
        (cliCompShapeKeygen elf).ImplHalf fits elf τ ∧
        (∀ interp r, fits interp r → CoinsFreshKeygen r.ks τ)) :
    ¬ SignalSessionSecure bytes := by
  rintro ⟨_, elf, hparse, _, hsec⟩
  obtain ⟨fits, hs, hi, hcf⟩ := hwit elf hparse
  exact not_signalSessionSecureKeygenFor_of_witness hs hi hcf hsec

/-- Refutes `SignalSessionSecure bytes` directly from a `keygen` progress violation (e.g.,
abort, non-zero exit, or non-empty stdout exfiltration on a valid `keygen` call). -/
theorem not_signalSessionSecureKeygen_of_keygen_progress_fail
    {bytes : List (BitVec 8)}
    (hfail : ∀ elf : ElfImage, ElfImage.parse bytes = .ok elf →
      ∃ (me : CryptoVerification.SignalSession.Address) (n : Nat) (coins : HwBytes)
        (i : CryptoVerification.SignalSession.Inputs),
        DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress me ∧
        n ≤ 100 ∧
        coins.length = DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen n ∧
        DY.Libsignal.Composed.Refinement.Keygen.KeygenInputsFor me n coins i ∧
        (∀ d, CryptoVerification.SignalSession.cliRun elf i ≠ some (.exited 0 [] d)) ∧
        ¬ CryptoVerification.SignalSession.CliReachesSampleNttStuckKeygen elf i) :
    ¬ SignalSessionSecure bytes := by
  rintro ⟨_, elf, hparse, ⟨hkgProg, _⟩, _⟩
  obtain ⟨me, n, coins, i, haddr, hn, hlen, hin, hnoExit, hnoStuck⟩ := hfail elf hparse
  rcases hkgProg me n coins i haddr hn hlen hin with ⟨d, hd⟩ | hstuck
  · exact hnoExit d hd
  · exact hnoStuck hstuck

/-- Pinned directory-opaque witness setup compatibility predicate: binds `r.ks` to concrete `ks`,
`r.kb.rawDirA` / `r.kb.rawDirB` to concrete `keygen` output directories, and `interp` to
`ExternContractsHoldKeygen` and `RealPrimsMatchKg`. -/
@[expose] def KeygenFitsPinned (ks : KeygenSetup)
    (rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot)
    (elf : ElfImage) (interp : ExternInterpretation) (r : KeygenWitnessRec elf) : Prop :=
  KeygenSetupWF r.ks ∧
  r.ks = ks ∧
  r.kb.rawDirA = rawDirA ∧
  r.kb.rawDirB = rawDirB ∧
  ExternContractsHoldKeygen interp ∧
  RealPrimsMatchKg interp

/-- Refutes `SignalSessionSecure bytes` directly from a post-boot progress violation
(e.g., `SIGABRT` with non-empty `stdout` on a reachable post-boot guarded CLI call after
`KeygenBoot`, avoiding any `SampleNTT` divergence). -/
theorem not_signalSessionSecureKeygen_of_postboot_progress_fail
    {bytes : List (BitVec 8)}
    (hfail : ∀ elf : ElfImage, ElfImage.parse bytes = .ok elf →
      ∀ interp : ExternInterpretation, ExternContractsHoldKeygen interp → RealPrimsMatchKg interp →
      ∃ (ks : KeygenSetup) (kb : KeygenBoot (elfRelKg elf) ks) (t : CliTurnKg)
        (c : CliCallKg) (i : CryptoVerification.SignalSession.Inputs),
        KeygenSetupWF ks ∧
        CliReachableKeygen (elfRelKg elf) ks kb.rawDirB (CliTurnKg.init kb.initDirs) t ∧
        ValidCallKeygen ks kb.rawDirB t c ∧
        InputsForKg c (t.dirs c.party) i ∧
        CryptoVerification.SignalSession.cliRun elf i = none ∧
        ¬ CryptoVerification.SignalSession.CliReachesSampleNttStuck elf i) :
    ¬ SignalSessionSecure bytes := by
  rintro ⟨⟨interp, hc, hreal⟩, elf, hparse, ⟨_, hpostProg⟩, _⟩
  obtain ⟨ks, kb, t, c, i, hwf, hreach, hvc, hin, hnone, hnoStuck⟩ :=
    hfail elf hparse interp hc hreal
  rcases hpostProg interp hc hreal ks hwf kb t hreach c i hvc hin with hne | hstuck
  · exact hne hnone
  · exact hnoStuck hstuck

end Symbolic.BugInjection
