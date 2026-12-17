/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LibsignalCli.HeadlineRAM
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean
public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import Computational.Specifications.LibsignalCli.ConcreteBenchmark
import Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs
import Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs
import Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs
import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.HeadlineEquiv
public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.HeadlineKeygenAbstract
public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElf
public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElfAnyKem
public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.Hndl.Glue.GameEquivBase
public import Computational.Proofs.LibsignalCli.MainHaltedDefs
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.SignalSession.CliElf
import LibsignalBinary.UntrustedSpecs.CliElf
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.MainOfLemmas
import Computational.Proofs.SignalPqxdh.Delta.Statements
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.HeadlineModel
import Computational.Proofs.LibsignalCli.MainHaltedGame
import Computational.Proofs.Hndl.CompCli.Headline
import Computational.Proofs.Hndl.Glue.Headline
public import Computational.Proofs.WordRAM.Form1.Cli.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.LinkDecomp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.Keygen.AbstractBridgeKeygen -- proof-setup: allow-public-import

public section

set_option autoImplicit false

/-!
# PQXDH + SPQR correctness and security of the concrete `libsignal-cli` ELF

**Checked by Lean.**

Composes the whole-process binary correctness theorem (`libsignal_cli_pq_binary_correct`
from `LibsignalBinary.UntrustedSpecs.CliElf`) with `main_of_lemmas` and the pure cryptographic
reductions (`headlineδ_proof`, `session_secure_proof`, `model_secure_costed_proof`,
`cliHaltedBoundProp_holds`, `kyber1024_kem_delta_correct_proof`) to prove
`CliPqxdhBinaryCorrectAndSecureAnyKem cliElfBytes` and `CliPqxdhBinaryCorrectAndSecure cliElfBytes`.

Also instantiates the `OracleComp`-level standard-model post-quantum HNDL binary headlines
(`Computational/Proofs/Hndl/CompCli/Headline.lean`, `Computational/Proofs/Hndl/Glue/Headline.lean`)
directly on the concrete SHA-256-pinned AArch64 binary `cliElfBytes` via
`libsignal_cli_pq_binary_correct_proof` (straight-line, black-box, non-rewinding, zero random
oracle, `.revealDhSecrets` enabled, zero Gap-DH/X25519/XEdDSA/CKA hardness assumptions). Full
native `(w, T, D)` Word-RAM-to-Word-RAM post-quantum HNDL headlines closing both the PQXDH
handshake and zero-DDH multi-session CLI reductions unconditionally live in
`Computational/Proofs/Hndl/WordRAM/Pqxdh/HeadlineClosed.lean` and
`Computational/Proofs/Hndl/WordRAM/CompCli/EndToEndHeadline.lean` (`bytes`-generic over
`CliPqxdhBinaryCorrect bytes`, instantiable on `cliElfBytes` in one line via
`libsignal_cli_pq_binary_correct_proof`).
-/

namespace CryptoVerification.SignalSession

/-- Whole-process binary correctness of `cliElfBytes`, instantiated via `UntrustedSpecs.CliElf`. -/
theorem libsignal_cli_pq_binary_correct_proof :
    CliPqxdhBinaryCorrect cliElfBytes :=
  LibsignalBinary.UntrustedSpecs.CliElf.libsignal_cli_pq_binary_correct

end CryptoVerification.SignalSession

namespace CryptoVerification.LibsignalCli

open scoped ENNReal
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoVerification.E2E (model_secure_costed_proof session_secure_proof)
open CryptoVerification.SignalSession (
  cliElfBytes libsignal_cli_pq_binary_correct_proof
)
open _root_.SignalPqxdh.Security (headlineδ_proof)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.MainHaltedGame (cliHaltedBoundProp_holds)
open Computational.Proofs.LibsignalCli.MainOfLemmas (main_of_lemmas)

/-- KEM-generic whole-process PQXDH + SPQR binary correctness and security of `cliElfBytes`. -/
theorem libsignal_cli_pq_secure_elf_binary_any_kem_proof :
    CliPqxdhBinaryCorrectAndSecureAnyKem cliElfBytes :=
  main_of_lemmas headlineδ_proof session_secure_proof model_secure_costed_proof
    libsignal_cli_pq_binary_correct_proof
    (fun {Pt} _ _ _ S ℓ => cliHaltedBoundProp_holds (Pt := Pt) S ℓ)

attribute [local irreducible] kyber1024KemKeyGen

/-- Whole-process PQXDH + SPQR binary correctness and security of `cliElfBytes` at concrete
Round-3 CRYSTALS-Kyber-1024 (`kyber1024KemKeyGen`, `δ_kem = ε + 1 / 2 ^ 112` under
`KyberNoiseGap ε`). -/
theorem libsignal_cli_pq_secure_elf_binary_proof :
    CliPqxdhBinaryCorrectAndSecure cliElfBytes := by
  rcases libsignal_cli_pq_secure_elf_binary_any_kem_proof with ⟨elf, hparse, hcorr, hsec⟩
  have ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  refine ⟨elf, hparse, hcorr, fun S ℓ => ?_⟩
  rcases hsec S ℓ with ⟨L_cli, RK, D, reds, hRKb, hRKq, hDb, hBnd, hRuns⟩
  exact ⟨L_cli, RK, D, reds, hRKb, hRKq, hDb, hBnd,
    fun hKemColl ε hGap => hRuns kyber1024KemKeyGen hKemValid hKemColl
      (ε + 1 / 2 ^ 112) (hKemDelta ε hGap)⟩

/-! ## Word-RAM (Form-1 & Abstract) binary headlines on `cliElfBytes` -/

open MainSecurity (RAMWordWindow)
open MainSecurity.RAMBound (ramWireMax)
open CryptoVerification.E2E.RAM (CliRAMReds CliRAMRedsOK cliWireMin)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryKeygenSecure
  CliPqxdhBinaryCorrectAndSecureAbstract CliPqxdhBinaryCorrectAndSecureAbstractAt
  CliPqxdhBinaryCorrectAndSecureAnyKemAbstract CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt
  CliPqxdhBinarySecureWithKeygenAbstract CliPqxdhBinarySecureWithKeygenAbstractAt
  cliBinaryKeygenSecure_iff_abstract)
open Computational.Proofs.LibsignalCli.Keygen.AbstractBridgeKeygen (CliKeygenAbstractLinks
  CliKeygenAbstractLinksAt cliPqxdhBinarySecureWithKeygenAbstractAt_of_cliLink
  cliPqxdhBinarySecureWithKeygenAbstract_of_cliLink)
open Computational.Proofs.WordRAM.Form1.Cli.Link (CliRAMLink
  cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_link)
open Computational.Proofs.WordRAM.Form1.Cli.LinkDecomp (CliRAMLinkW CliAdapterLink CliSessionLink
  CliModelLink cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_linkW
  cliPqxdhBinaryCorrectAndSecureRAM_of_anyKemRAM
  cliPqxdhBinaryCorrectAndSecureRAM_of_linkW
  cliPqxdhBinaryCorrectAndSecureRAM_of_kindHyps_and_components)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (CliAbstractLinks CliAbstractLinksAt
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt_of_cliLink
  cliPqxdhBinaryCorrectAndSecureAbstractAt_of_cliLink
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_of_cliLink
  cliPqxdhBinaryCorrectAndSecureAbstract_of_cliLink)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndRAMHyps)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)

/-- KEM-generic Form-1 word-RAM binary correctness and security of `cliElfBytes` from `CliRAMLink`. -/
theorem libsignal_cli_pq_secure_elf_binary_any_kem_ram_of_link
    (hR : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLink S ℓ w n R) :
    CliPqxdhBinaryCorrectAndSecureAnyKemRAM cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_link libsignal_cli_pq_binary_correct_proof hR

/-- Concrete Kyber-1024 Form-1 word-RAM binary correctness and security of `cliElfBytes` from
`CliRAMLink`. -/
theorem libsignal_cli_pq_secure_elf_binary_ram_of_link
    (hR : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLink S ℓ w n R) :
    CliPqxdhBinaryCorrectAndSecureRAM cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureRAM_of_anyKemRAM
    (libsignal_cli_pq_secure_elf_binary_any_kem_ram_of_link hR)

/-- KEM-generic Form-1 word-RAM binary correctness and security of `cliElfBytes` from width-guarded
`CliRAMLinkW`. -/
theorem libsignal_cli_pq_secure_elf_binary_any_kem_ram_of_linkW
    (hR : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R) :
    CliPqxdhBinaryCorrectAndSecureAnyKemRAM cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_linkW libsignal_cli_pq_binary_correct_proof hR

/-- Concrete Kyber-1024 Form-1 word-RAM binary correctness and security of `cliElfBytes` from
width-guarded `CliRAMLinkW`. -/
theorem libsignal_cli_pq_secure_elf_binary_ram_of_linkW
    (hR : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R) :
    CliPqxdhBinaryCorrectAndSecureRAM cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureRAM_of_linkW libsignal_cli_pq_binary_correct_proof hR

/-- Concrete Kyber-1024 Form-1 word-RAM binary correctness and security of `cliElfBytes` from the 4
`w = 64`-compatible component links (`KeyIndRAMHyps`, `CliAdapterLink`, `CliSessionLink`,
`CliModelLink`). -/
theorem libsignal_cli_pq_secure_elf_binary_ram_of_components
    (hKI : ∀ S : SignalPqxdh.Setup, KeyIndRAMHyps S (pqxdhKeyInd1KeyKindCostedSims S).eval)
    (hComp : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      (∃ L, CliAdapterLink S ℓ w n L) ∧
      (∃ WF D Kc, CliSessionLink S ℓ w n WF D Kc) ∧
      (∃ M, CliModelLink S ℓ w n M)) :
    CliPqxdhBinaryCorrectAndSecureRAM cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureRAM_of_kindHyps_and_components
    libsignal_cli_pq_binary_correct_proof hKI hComp

/-- KEM-generic Abstract word-RAM binary correctness and security of `cliElfBytes` at arbitrary
advice budgets `(D_cli, D_ki, D_sess)` from `CliAbstractLinksAt`. -/
theorem libsignal_cli_pq_secure_elf_binary_any_kem_abstractAt_of_cliLink
    (D_cli D_ki D_sess : ℕ)
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt D_cli D_ki D_sess cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt_of_cliLink D_cli D_ki D_sess
    libsignal_cli_pq_binary_correct_proof hLinks

/-- Concrete Kyber-1024 Abstract word-RAM binary correctness and security of `cliElfBytes` at
arbitrary advice budgets `(D_cli, D_ki, D_sess)` from `CliAbstractLinksAt`. -/
theorem libsignal_cli_pq_secure_elf_binary_abstractAt_of_cliLink
    (D_cli D_ki D_sess : ℕ)
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAbstractAt D_cli D_ki D_sess cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureAbstractAt_of_cliLink D_cli D_ki D_sess
    libsignal_cli_pq_binary_correct_proof hLinks

/-- KEM-generic Abstract word-RAM binary correctness and security of `cliElfBytes` at default
provable flat advice budgets `(2 ^ 29, 2 ^ 31, 2 ^ 33)` from `CliAbstractLinks`. -/
theorem libsignal_cli_pq_secure_elf_binary_any_kem_abstract_of_cliLink
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliAbstractLinks S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAnyKemAbstract cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_of_cliLink
    libsignal_cli_pq_binary_correct_proof hLinks

/-- Concrete Kyber-1024 Abstract word-RAM binary correctness and security of `cliElfBytes` at
default provable flat advice budgets `(2 ^ 29, 2 ^ 31, 2 ^ 33)` from `CliAbstractLinks`. -/
theorem libsignal_cli_pq_secure_elf_binary_abstract_of_cliLink
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliAbstractLinks S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAbstract cliElfBytes :=
  cliPqxdhBinaryCorrectAndSecureAbstract_of_cliLink
    libsignal_cli_pq_binary_correct_proof hLinks

/-- Concrete Kyber-1024 Abstract word-RAM `keygen`-backed binary security of `cliElfBytes` at
arbitrary advice budgets `(D_cli, D_ki, D_sess)` from `CliKeygenAbstractLinksAt`. -/
theorem libsignal_cli_pq_secure_elf_binary_with_keygen_abstractAt_of_cliLink
    (D_cli D_ki D_sess : ℕ)
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhBinarySecureWithKeygenAbstractAt D_cli D_ki D_sess cliElfBytes :=
  cliPqxdhBinarySecureWithKeygenAbstractAt_of_cliLink D_cli D_ki D_sess
    libsignal_cli_pq_binary_correct_proof hLinks

/-- Concrete Kyber-1024 Abstract word-RAM `keygen`-backed binary security of `cliElfBytes` at
default provable flat advice budgets `(2 ^ 29, 2 ^ 31, 2 ^ 33)` from `CliKeygenAbstractLinks`. -/
theorem libsignal_cli_pq_secure_elf_binary_with_keygen_abstract_of_cliLink
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CliPqxdhBinarySecureWithKeygenAbstract cliElfBytes :=
  cliPqxdhBinarySecureWithKeygenAbstract_of_cliLink
    libsignal_cli_pq_binary_correct_proof hLinks

namespace Abstract

/-- Proof wrapper for `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary_any_kem`
in `Computational/Theorems/Main.lean` (`CliAbstractLinks` is passed from `CliHeadlineClosed` at the
theorem site so `ElfHeadlinePq` stays outside the Word-RAM closer cone). -/
theorem libsignal_cli_pq_secure_elf_binary_any_kem_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliAbstractLinks S ℓ) :
    CliBinaryCorrectAndSecureAnyKem cliElfBytes :=
  (cliBinaryCorrectAndSecureAnyKem_iff_abstract cliElfBytes).mpr
    (libsignal_cli_pq_secure_elf_binary_any_kem_abstract_of_cliLink hLinks)

/-- Proof wrapper for `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary`
in `Computational/Theorems/Main.lean` (`CliKeygenAbstractLinks` is passed from `Hop1FlatBound` at
the theorem site so `ElfHeadlinePq` stays outside the Word-RAM closer cone). -/
theorem libsignal_cli_pq_secure_elf_binary_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CliBinaryKeygenSecure cliElfBytes :=
  (cliBinaryKeygenSecure_iff_abstract cliElfBytes).mpr
    (libsignal_cli_pq_secure_elf_binary_with_keygen_abstract_of_cliLink hLinks)

/-- Clean non-`keygen` proof wrapper (`CliBinaryCorrectAndSecure cliElfBytes`, retained for
reference alongside the `keygen`-backed Main Theorem; `CliAbstractLinks` is passed from
`CliHeadlineClosed` at the theorem site so `ElfHeadlinePq` stays outside the Word-RAM closer
cone). -/
theorem libsignal_cli_pq_secure_elf_binary_clean_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliAbstractLinks S ℓ) :
    CliBinaryCorrectAndSecure cliElfBytes :=
  (cliBinaryCorrectAndSecure_iff_abstract cliElfBytes).mpr
    (libsignal_cli_pq_secure_elf_binary_abstract_of_cliLink hLinks)

/-- Proof wrapper for `keygen`-backed Clause 1 concrete `(t, ε) → (t', ε')` corollary in
`Main.lean`. -/
theorem libsignal_cli_pq_concrete_secure_clause1_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CryptoVerification.LibsignalCli.Concrete.CliBinaryConcreteSecureClause1 cliElfBytes :=
  Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs.cliBinaryKeygen_concrete_secure_clause1
    (libsignal_cli_pq_secure_elf_binary_proof hLinks)

/-- Proof wrapper for `keygen`-backed Clause 1 contrapositive refutation corollary in
`Main.lean`. -/
theorem libsignal_cli_pq_attack_breaks_clause1_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CryptoVerification.LibsignalCli.Concrete.CliBinaryAttackBreaksClause1 cliElfBytes :=
  Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs.cliBinaryKeygen_attack_breaks_clause1
    (libsignal_cli_pq_secure_elf_binary_proof hLinks)

/-- Proof wrapper for `keygen`-backed Clause 2 concrete `(t, ε) → (t', ε')` corollary in
`Main.lean`. -/
theorem libsignal_cli_pq_concrete_secure_clause2_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CryptoVerification.LibsignalCli.Concrete.CliBinaryConcreteSecureClause2 cliElfBytes :=
  Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs.cliBinaryKeygen_concrete_secure_clause2
    (libsignal_cli_pq_secure_elf_binary_proof hLinks)

/-- Proof wrapper for `keygen`-backed Clause 2 contrapositive refutation corollary in
`Main.lean`. -/
theorem libsignal_cli_pq_attack_breaks_clause2_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CryptoVerification.LibsignalCli.Concrete.CliBinaryAttackBreaksClause2 cliElfBytes :=
  Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs.cliBinaryKeygen_attack_breaks_clause2
    (libsignal_cli_pq_secure_elf_binary_proof hLinks)

/-- Proof wrapper for promoted Theorem 2a (`CliSecureStandardModel cliElfBytes`) in `Main.lean`. -/
theorem libsignal_cli_pq_secure_standard_model_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CryptoVerification.LibsignalCli.Readable.CliSecureStandardModel cliElfBytes :=
  Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.cli_secure_standard_model_of_correct_and_secure
    libsignal_cli_pq_binary_correct_proof (libsignal_cli_pq_secure_elf_binary_proof hLinks)

/-- Proof wrapper for promoted Theorem 2b (`CliSecureRandomOracleHkdf cliElfBytes`) in `Main.lean`. -/
theorem libsignal_cli_pq_secure_random_oracle_hkdf_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CryptoVerification.LibsignalCli.Readable.CliSecureRandomOracleHkdf cliElfBytes :=
  Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.cli_secure_random_oracle_hkdf_of_correct_and_secure
    libsignal_cli_pq_binary_correct_proof (libsignal_cli_pq_secure_elf_binary_proof hLinks)

/-- Proof wrapper for promoted Clause 1 concrete `T_A = 2 ^ 64` benchmark corollary
(`CliBinaryBenchmarkClause1 cliElfBytes`) in `Main.lean`. -/
theorem libsignal_cli_pq_benchmark_clause1_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CryptoVerification.LibsignalCli.Benchmark.CliBinaryBenchmarkClause1 cliElfBytes :=
  Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.cli_benchmark_clause1
    libsignal_cli_pq_binary_correct_proof (libsignal_cli_pq_secure_elf_binary_proof hLinks)

/-- Proof wrapper for promoted Clause 2 concrete `T_A = 2 ^ 64` benchmark corollary
(`CliBinaryBenchmarkClause2 cliElfBytes`) in `Main.lean`. -/
theorem libsignal_cli_pq_benchmark_clause2_proof
    (hLinks : ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliKeygenAbstractLinks S ℓ) :
    CryptoVerification.LibsignalCli.Benchmark.CliBinaryBenchmarkClause2 cliElfBytes :=
  Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.cli_benchmark_clause2
    libsignal_cli_pq_binary_correct_proof (libsignal_cli_pq_secure_elf_binary_proof hLinks)

end Abstract

/-! ## Standard-model post-quantum HNDL binary headlines on `cliElfBytes` (`OracleComp`-level)

These six theorems instantiate the already-proved Tier-1 standard-model post-quantum
harvest-now-decrypt-later (HNDL) ELF-direct theorems (`Computational/Proofs/Hndl/CompCli/Headline.lean`
and `Computational/Proofs/Hndl/Glue/Headline.lean`) directly on the concrete SHA-256-pinned
AArch64 binary `cliElfBytes` via the unmodified Lemma 4 theorem
`libsignal_cli_pq_binary_correct_proof`:
* straight-line, black-box, non-rewinding reductions (`OracleComp`-level);
* **zero** random oracle (`useRo = false`, real `P.hkdfDerive96`);
* **zero** classical X25519 / Gap-DH / XEdDSA / CKA hardness assumptions (`.revealDhSecrets`
  enabled on the handshake, zero-DDH symmetric-ratchet bound on pre-compromise sessions);
* `0 sorry` and strictly `std3` axioms (`[propext, Classical.choice, Quot.sound]`).

Full native `(w, T, D)` Word-RAM-to-Word-RAM post-quantum HNDL headlines closing both the
PQXDH handshake and zero-DDH multi-session CLI reductions unconditionally (with zero open
handshake-class or session-class hypotheses) live in
`Computational/Proofs/Hndl/WordRAM/Pqxdh/HeadlineClosed.lean` and
`Computational/Proofs/Hndl/WordRAM/CompCli/EndToEndHeadline.lean`
(`cliPqxdhHndlSecure_wordRAM_endToEnd_of_binaryCorrect`). -/

section HndlElfHeadlines

open scoped BigOperators
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliPqxdhExcusedAbort L_bh cliGameAdversaryReassoc keyIndReductionBudget modelPrims
  realUnreachedPrims stageOneAsProbComp v1SessionRedsHaltedRaw)
open CryptoVerification.SignalSession (CliPqxdhElfCorrect CliReachesSampleNttStuck cliRun
  realPEParams)
open SignalPqxdh.Hndl (HkdfPrfNativeRAMWithin InSecHkdfPrf InSecKemIndCca
  KemIndCcaNativeRAMWithin)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.Hndl.Pqxdh.Defs (hndlPqxdhAdvantageBound hndlRedPrimBudget)
open Computational.Proofs.Hndl.CompCli.Defs (CliKemFailProbHndl CliPqxdhHndlAdvantage
  CliPqxdhHndlFlagProb MultiSessHndlRedsInClasses SessHndlAdvClasses SessHndlInSecValues
  SessHndlPrimitiveBounds bhE2EHndlExpWithKiSessionTracked bhHndlKindRedWithSessionTracked
  bhHndlPrefixRedWithSessionTracked pqxdhKeyIndImpl1KeyHndl sessionHndlAdvantageBound
  sessionHndlScalarBound guardPostCorrCli)
open Computational.Proofs.Hndl.CompCli.Headline (cliRun_hndl_refines_model_of_binaryCorrect)
open Computational.Proofs.Hndl.Glue.GameEquivBase (HndlHandshakeAdvClasses
  HndlHandshakeInSecValues HndlHandshakePrimitiveBounds HndlHandshakeRedsInClasses
  hndlCtCollSpecAdv hndlHandshakeBoundForCompCli hndlHkdfPrfPrimRoSpecAdv
  hndlKemCcaPrimRoSpecAdv)
open Computational.Proofs.Hndl.Glue.Headline (
  cliPqxdhHndlSecureAnyKem_unconditional_of_elfCorrect
  cliPqxdhHndlSecure_fullScalar_of_binaryCorrect
  cliPqxdhHndlSecure_ramSeam_of_binaryCorrect
  cliPqxdhHndlSecure_scalar_unconditional_of_binaryCorrect
  cliPqxdhHndlSecure_unconditional_of_binaryCorrect)

/-- **Concrete-ELF HNDL binary-to-model refinement on `cliElfBytes`:**
Instantiates `cliRun_hndl_refines_model_of_binaryCorrect` directly on `cliElfBytes` via the
unmodified Lemma 4 proof `libsignal_cli_pq_binary_correct_proof`. -/
theorem libsignal_cli_pq_hndl_refines_model_elf_binary_proof :
    ∃ elf : ElfImage,
      ElfImage.parse cliElfBytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
        (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
          (kemKeyGen seed).2.length = 3168)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (δ_kem : ℝ≥0∞)
        (_hKemBin : SignalPqxdh.KemDeltaCorrect
          (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kemKeyGen
        let P := modelPrims X realPEParams
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          𝒟[bhE2EHndlExpWithKiSessionTracked
              (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K) true S P
              (pqxdhKeyIndImpl1KeyHndl S P) realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT B_A].boolBias +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) :=
  cliRun_hndl_refines_model_of_binaryCorrect cliElfBytes libsignal_cli_pq_binary_correct_proof

/-- **KEM-generic unconditional standard-model HNDL binary security on `cliElfBytes`
(`OracleComp`-level):**
Instantiates `cliPqxdhHndlSecureAnyKem_unconditional_of_elfCorrect` directly on `cliElfBytes`
via `libsignal_cli_pq_binary_correct_proof`, with zero random oracle, zero classical
X25519/Gap-DH/XEdDSA/CKA hardness assumptions, and explicit query-budget certificates on all
three straight-line handshake reductions. -/
theorem libsignal_cli_pq_hndl_secure_elf_binary_any_kem_proof :
    ∃ elf : ElfImage,
      ElfImage.parse cliElfBytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
        (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
          (kemKeyGen seed).2.length = 3168)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (δ_kem : ℝ≥0∞)
        (_hKemBin : SignalPqxdh.KemDeltaCorrect
          (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let ki := pqxdhKeyIndImpl1KeyHndl S P
        let bK := keyIndReductionBudget S qStart b
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qTot := b.q_total + qStart + qDR
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        let redKem := hndlKemCcaPrimRoSpecAdv S bK advK
        let redPrf := hndlHkdfPrfPrimRoSpecAdv S bK advK
        (hndlCtCollSpecAdv.Bounded ∧ hndlCtCollSpecAdv.q_dec = 0 ∧ hndlCtCollSpecAdv.q_prim = 1) ∧
        (redKem.Bounded ∧ redKem.q_dec ≤ bK.q_total ∧ redKem.q_prim ≤ hndlRedPrimBudget S bK) ∧
        (redPrf.Bounded ∧ redPrf.q_prf ≤ bK.q_total ∧ redPrf.q_prim ≤ hndlRedPrimBudget S bK) ∧
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlHandshakeBoundForCompCli S P δ_kem bK advK +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
                realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
                (min qep (qs k + 4)) (qs k) x25519Delta
                (stageOneAsProbComp
                  ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                    x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
                (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
                (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K
                  qep x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  rcases libsignal_cli_pq_binary_correct_proof with ⟨elf, hParse, hElf⟩
  exact ⟨elf, hParse, hElf, fun S ℓ kemKeyGen hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs
    hq32 A hA =>
    cliPqxdhHndlSecureAnyKem_unconditional_of_elfCorrect elf hElf S ℓ kemKeyGen hKemValid
      hKemColl δ_kem hKemBin qep hℓ b qStart qs hq32 A hA⟩

/-- **Concrete Round-3 CRYSTALS-Kyber-1024 unconditional standard-model HNDL binary security on
`cliElfBytes` (`OracleComp`-level):**
Instantiates `cliPqxdhHndlSecure_unconditional_of_binaryCorrect` directly on `cliElfBytes` via
`libsignal_cli_pq_binary_correct_proof` (exact 1-line instantiation from `Glue/Headline.lean`),
with `δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε`, zero random oracle, and zero classical
X25519/Gap-DH/XEdDSA/CKA hardness assumptions. -/
theorem libsignal_cli_pq_hndl_secure_elf_binary_proof :
    ∃ elf : ElfImage,
      ElfImage.parse cliElfBytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let ki := pqxdhKeyIndImpl1KeyHndl S P
        let bK := keyIndReductionBudget S qStart b
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qTot := b.q_total + qStart + qDR
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        let redKem := hndlKemCcaPrimRoSpecAdv S bK advK
        let redPrf := hndlHkdfPrfPrimRoSpecAdv S bK advK
        (hndlCtCollSpecAdv.Bounded ∧ hndlCtCollSpecAdv.q_dec = 0 ∧ hndlCtCollSpecAdv.q_prim = 1) ∧
        (redKem.Bounded ∧ redKem.q_dec ≤ bK.q_total ∧ redKem.q_prim ≤ hndlRedPrimBudget S bK) ∧
        (redPrf.Bounded ∧ redPrf.q_prf ≤ bK.q_total ∧ redPrf.q_prim ≤ hndlRedPrimBudget S bK) ∧
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlHandshakeBoundForCompCli S P (ε + 1 / 2 ^ 112) bK advK +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
                realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
                (min qep (qs k + 4)) (qs k) x25519Delta
                (stageOneAsProbComp
                  ((bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K qep
                    x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false))
                (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
                (fun o => (bhHndlPrefixRedWithSessionTracked T P ki realPEParams.C realPEParams.Q.K
                  qep x25519DecT x25519EncT k).eval2 o.2 flip qTot false)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) :=
  cliPqxdhHndlSecure_unconditional_of_binaryCorrect cliElfBytes libsignal_cli_pq_binary_correct_proof

/-- **Unconditional scalar-session standard-model HNDL binary security on `cliElfBytes`
(Round-3 Kyber-1024, `OracleComp`-level):**
Instantiates `cliPqxdhHndlSecure_scalar_unconditional_of_binaryCorrect` directly on `cliElfBytes`
via `libsignal_cli_pq_binary_correct_proof` (7-primitive zero-DDH `SessHndlAdvClasses` session
bound). -/
theorem libsignal_cli_pq_hndl_secure_elf_binary_scalar_proof :
    ∃ elf : ElfImage,
      ElfImage.parse cliElfBytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (cls : SessHndlAdvClasses X25519Pt ℓ)
        (E : SessHndlInSecValues)
        (_hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ cls E)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hCls : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
          S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
          b qStart qs
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
          cls),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let bK := keyIndReductionBudget S qStart b
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : SignalPqxdh.KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlHandshakeBoundForCompCli S P (ε + 1 / 2 ^ 112) bK advK +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta E) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) :=
  cliPqxdhHndlSecure_scalar_unconditional_of_binaryCorrect cliElfBytes
    libsignal_cli_pq_binary_correct_proof

/-- **Full 9-primitive closed-form scalar standard-model HNDL binary security on `cliElfBytes`
(Round-3 Kyber-1024, `OracleComp`-level):**
Instantiates `cliPqxdhHndlSecure_fullScalar_of_binaryCorrect` directly on `cliElfBytes` via
`libsignal_cli_pq_binary_correct_proof` (2 PQ handshake primitives + 7 zero-DDH symmetric/KDF
session primitives). -/
theorem libsignal_cli_pq_hndl_secure_elf_binary_fullScalar_proof :
    ∃ elf : ElfImage,
      ElfImage.parse cliElfBytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (clsH : HndlHandshakeAdvClasses)
        (H : HndlHandshakeInSecValues)
        (_hH : HndlHandshakePrimitiveBounds
          (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams) clsH H)
        (clsS : SessHndlAdvClasses X25519Pt ℓ)
        (E : SessHndlInSecValues)
        (_hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ clsS E)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hClsH :
          let X := realUnreachedPrims kyber1024KemKeyGen
          let P := modelPrims X realPEParams
          let T := kemFailCoreTracker
            (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
            (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
            realPEParams.C.F realPEParams.Q.K
          let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
          let advK : SignalPqxdh.KeyIndAdversary S :=
            ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
          HndlHandshakeRedsInClasses S (keyIndReductionBudget S qStart b) advK clsH)
        (_hClsS : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
          S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
          b qStart qs
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
          clsS),
        let X := realUnreachedPrims kyber1024KemKeyGen
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlPqxdhAdvantageBound S (ε + 1 / 2 ^ 112) H.kemIndCca H.kemIndCca H.hkdfPrf +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta E) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) :=
  cliPqxdhHndlSecure_fullScalar_of_binaryCorrect cliElfBytes libsignal_cli_pq_binary_correct_proof

/-- **Word-RAM cost-lifting seam theorem on `cliElfBytes` (Round-3 Kyber-1024):**
Instantiates `cliPqxdhHndlSecure_ramSeam_of_binaryCorrect` directly on `cliElfBytes` via
`libsignal_cli_pq_binary_correct_proof`, isolating the exact native `(w, T, D)` Word-RAM
cost-lifting obligations (`KemIndCcaNativeRAMWithin`, `HkdfPrfNativeRAMWithin`, and
`MultiSessHndlRedsInClasses`) now unconditionally discharged in native Word-RAM by
`Computational/Proofs/Hndl/WordRAM/Pqxdh/HeadlineClosed.lean` and
`Computational/Proofs/Hndl/WordRAM/CompCli/EndToEndHeadline.lean`. -/
theorem libsignal_cli_pq_hndl_secure_elf_binary_ramSeam_proof :
    ∃ elf : ElfImage,
      ElfImage.parse cliElfBytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (w T D q_dec q_prf q_prim : ℕ)
        (_hq_dec : (keyIndReductionBudget S qStart b).q_total ≤ q_dec)
        (_hq_prf : (keyIndReductionBudget S qStart b).q_total ≤ q_prf)
        (_hq_prim1 : 1 ≤ q_prim)
        (_hq_prim : hndlRedPrimBudget S (keyIndReductionBudget S qStart b) ≤ q_prim)
        (clsS : SessHndlAdvClasses X25519Pt ℓ)
        (E : SessHndlInSecValues)
        (_hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ clsS E)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hRam :
          let X := realUnreachedPrims kyber1024KemKeyGen
          let P := modelPrims X realPEParams
          let Tkr := kemFailCoreTracker
            (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
            (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
            realPEParams.C.F realPEParams.Q.K
          let bK := keyIndReductionBudget S qStart b
          let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
          let advK : SignalPqxdh.KeyIndAdversary S :=
            ⟨(bhHndlKindRedWithSessionTracked Tkr P realPEParams.C realPEParams.Q.K qep
              x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
          KemIndCcaNativeRAMWithin w T D hndlCtCollSpecAdv ∧
          KemIndCcaNativeRAMWithin w T D (hndlKemCcaPrimRoSpecAdv S bK advK) ∧
          HkdfPrfNativeRAMWithin w T D (hndlHkdfPrfPrimRoSpecAdv S bK advK))
        (_hClsS : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
          S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
          b qStart qs
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
          clsS),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * hndlPqxdhAdvantageBound S (ε + 1 / 2 ^ 112)
                (InSecKemIndCca P w T D q_dec q_prim)
                (InSecKemIndCca P w T D q_dec q_prim)
                (InSecHkdfPrf P w T D q_prf q_prim) +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta E) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) :=
  cliPqxdhHndlSecure_ramSeam_of_binaryCorrect cliElfBytes libsignal_cli_pq_binary_correct_proof

end HndlElfHeadlines

end CryptoVerification.LibsignalCli
