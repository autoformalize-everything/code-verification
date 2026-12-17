/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
-- proof-setup: allow-public-import (CliAbstractLinks / CliAbstractLinksAt in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst

/-! # Unconditional Main CLI Word-RAM Headline Closer (`CliHeadlineClosed`) -/

public section

set_option autoImplicit false

open Arm64.Process (ElfImage)
open MainSecurity (Fits ramLinkFactor)
open SignalPqxdh (Setup)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect
  CliReachesSampleNttStuck CliSpecPqxdhOrExcusedAbort cliRun realPEParams)
open CryptoVerification.E2E (UnreachedPqxdhPrimitives)
open CryptoVerification.LibsignalCli.Abstract (CliPqxdhBinaryCorrectAndSecureAbstract
  CliPqxdhBinaryCorrectAndSecureAnyKemAbstract CliPqxdhElfSecureAbstract
  CliPqxdhElfSecureAnyKemAbstract)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (CliAbstractLinks CliAbstractLinksAt
  cliElfSecureAbstract_of_cliLink cliElfSecureAnyKemAbstract_of_cliLink
  cliPqxdhBinaryCorrectAndSecureAbstract_of_cliLink
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_of_cliLink)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
  (cliHaltedPointwiseCoupled_cliDslBA_hop1)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (bhE2EExpWithKi_cliDslBA_hop1_eq_L_bh
  cliDslBA_hop1 cliDslBA_hop1_perInstanceQueryBounds targetHonestSendCoins_cliDslBA_hop1)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst (flatLink_cli_clause2_keyInd)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
  (flatLink_cli_clause1_keyInd_raw_sharedRo)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst
  (cli_sessLeafMPrimBoundFlat_tight33_closed)

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHeadlineClosed

/-! ## §1. Unconditional `CliAbstractLinks` & Main CLI Headline Closers (`0` Open Hypotheses) -/

/-- Unconditional `CliAbstractLinks S ℓ` closer at `(2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliAbstractLinks_closed (S : Setup) (ℓ : ℕ) :
    CliAbstractLinks S ℓ := by
  intro hS hℓ X hP δ_kem hKem qep b qStart qs hq32 w n T_A D_A hWin hnMin
    _nIO _qSess _qInst _qTot hW hFitsD A hA hRAM
  have hFitsDA : Fits w (ramLinkFactor * D_A) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hFitsD
  obtain ⟨advK_ram, hAdvK_mprim, hDeq, hAdvK_shared⟩ :=
    flatLink_cli_clause1_keyInd_raw_sharedRo S ℓ hS X hP qep hℓ b qStart qs hq32 w n T_A D_A hWin hnMin
      hW hFitsD A hA hRAM
  exact ⟨cliDslBA_hop1 S ℓ b qStart A,
    (cliDslBA_hop1_perInstanceQueryBounds S ℓ A b qStart qs hA).1,
    cliHaltedPointwiseCoupled_cliDslBA_hop1 S ℓ X hP qep hℓ b qStart qs hq32 A hA,
    ⟨targetHonestSendCoins_cliDslBA_hop1 S ℓ b qStart A,
      bhE2EExpWithKi_cliDslBA_hop1_eq_L_bh S (CryptoVerification.E2E.modelPrims X realPEParams)
        realPEParams.C realPEParams.Q.K ℓ qep b qStart qs A hA⟩,
    ⟨advK_ram, hAdvK_mprim, hDeq, hAdvK_shared⟩,
    fun hnMax => flatLink_cli_clause2_keyInd S ℓ hS X hP δ_kem hKem qep hℓ b qStart qs hq32
      w n T_A D_A hWin hnMin hnMax hW hFitsDA A hA hRAM,
    fun k hk flip => cli_sessLeafMPrimBoundFlat_tight33_closed S ℓ hS X hP qep hℓ b qStart qs
      hq32 w n T_A D_A hWin hnMin hW hFitsDA A hA hRAM k hk flip⟩

/-- Unconditional `CliAbstractLinksAt (2 ^ 29) (2 ^ 31) (2 ^ 33) S ℓ` closer. -/
theorem cliAbstractLinksAt_29_31_33_closed (S : Setup) (ℓ : ℕ) :
    CliAbstractLinksAt (2 ^ 29) (2 ^ 31) (2 ^ 33) S ℓ :=
  cliAbstractLinks_closed S ℓ

/-- Unconditional ELF-direct Kyber-1024 CLI security from `hSpec`. -/
theorem cliElfSecureAbstract_closed (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams) :
    CliPqxdhElfSecureAbstract S ℓ elf :=
  cliElfSecureAbstract_of_cliLink S ℓ elf hSpec (cliAbstractLinks_closed S ℓ)

/-- Unconditional ELF-direct KEM-generic CLI security from `hSpec`. -/
theorem cliElfSecureAnyKemAbstract_closed (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams) :
    CliPqxdhElfSecureAnyKemAbstract S ℓ elf :=
  cliElfSecureAnyKemAbstract_of_cliLink S ℓ elf hSpec (cliAbstractLinks_closed S ℓ)

/-- Unconditional Main CLI binary correctness & security from Lemma 4 (`hL4`). -/
theorem cliPqxdhBinaryCorrectAndSecureAbstract_closed {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliPqxdhBinaryCorrectAndSecureAbstract bytes :=
  cliPqxdhBinaryCorrectAndSecureAbstract_of_cliLink hL4 cliAbstractLinks_closed

/-- Unconditional KEM-generic Main CLI binary correctness & security from Lemma 4 (`hL4`). -/
theorem cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_closed {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliPqxdhBinaryCorrectAndSecureAnyKemAbstract bytes :=
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_of_cliLink hL4 cliAbstractLinks_closed

end Computational.Proofs.WordRAM.Form1.Cli.CliHeadlineClosed
