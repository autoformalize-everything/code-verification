/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ExternWitness -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Crypto.MlKem

/-!
# Symbolic CLI Extern Witness Satisfying the Real `libcrux_ml_kem` Equations (`MlKemExternWitness`)

Upgrades `ExternWitness` (`cliWitnessInterp`, `cliWitnessHooks`) so that `kyberEncapsSymbol` and
`kyberDecapsSymbol` use `kyber1024EncapsVec` / `kyber1024DecapsVec` and `W.Q.K = mlkem768Incremental`
while preserving `ExternInterpretationTotalOnUsedSymbols`, `ExternContractsHoldCli`, and
`HooksMatchInterpretation`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY.Libsignal.Composed.Refinement (ExternInterpretationTotalOnUsedSymbols ReturnsLength)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli HooksMatchInterpretation)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol kyberEncapsSymbol)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol aesCbcEncryptSymbol
  sha256CompressFunction)
open LibsignalBinary.UntrustedSpecs.Crypto.MlKem
  (kyber1024DecapsVec kyber1024EncapsVec mlkem768Incremental)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli
  (cliWitnessHooks cliWitnessHooks_agree cliWitnessInterp cliWitnessInterp_contracts
   cliWitnessInterp_cryptoEquationsHold cliWitnessInterp_total
   externContractsHoldCli_of_x25519_hmac)

attribute [local irreducible] kyber1024EncapsVec kyber1024DecapsVec mlkem768Incremental

/-- `ExternInterpretation` realizing `kyberEncapsSymbol` and `kyberDecapsSymbol` via
`kyber1024EncapsVec` and `kyber1024DecapsVec` on well-sized byte slices (with zero fallback on
ill-sized slices for totality), delegating all other extern symbols to `cliWitnessInterp`. -/
noncomputable def cliWitnessInterpMlKem : ExternInterpretation := fun s args =>
  if s = kyberEncapsSymbol then
    match args with
    | [pk, rand] =>
      if hpk : pk.length = 1568 then
        if hr : rand.length = 32 then
          let out := kyber1024EncapsVec ⟨pk, hpk⟩ ⟨rand, hr⟩
          some (out.1.toList ++ out.2.toList)
        else some (List.replicate 1600 0#8)
      else some (List.replicate 1600 0#8)
    | _ => some (List.replicate 1600 0#8)
  else if s = kyberDecapsSymbol then
    match args with
    | [sk, ct] =>
      if hsk : sk.length = 3168 then
        if hct : ct.length = 1568 then some (kyber1024DecapsVec ⟨sk, hsk⟩ ⟨ct, hct⟩).toList
        else some (List.replicate 32 0#8)
      else some (List.replicate 32 0#8)
    | _ => some (List.replicate 32 0#8)
  else cliWitnessInterp s args

private theorem cliWitnessInterpMlKem_other {s : String}
    (he : s ≠ kyberEncapsSymbol) (hd : s ≠ kyberDecapsSymbol) :
    cliWitnessInterpMlKem s = cliWitnessInterp s := by
  funext args; simp [cliWitnessInterpMlKem, he, hd]

private theorem cliWitnessInterpMlKem_total :
    ExternInterpretationTotalOnUsedSymbols cliWitnessInterpMlKem := by
  have htot := cliWitnessInterp_total
  have oth : ∀ {s n args}, s ≠ kyberEncapsSymbol → s ≠ kyberDecapsSymbol →
      ReturnsLength cliWitnessInterp s args n → ReturnsLength cliWitnessInterpMlKem s args n :=
    fun he hd h => by rwa [ReturnsLength, cliWitnessInterpMlKem_other he hd]
  refine ⟨fun pk rand _ _ => ?_, fun sk ct _ _ => ?_,
    fun st blk hs hb => oth (by decide) (by decide) (htot.2.2.1 st blk hs hb),
    fun seed hs => oth (by decide) (by decide) (htot.2.2.2.1 seed hs),
    fun pk1 rand hr => oth (by decide) (by decide) (htot.2.2.2.2.1 pk1 rand hr),
    fun st pk2 hst hpk2 => oth (by decide) (by decide) (htot.2.2.2.2.2.1 st pk2 hst hpk2),
    fun sk ct1 ct2 hsk hc1 hc2 =>
      oth (by decide) (by decide) (htot.2.2.2.2.2.2.1 sk ct1 ct2 hsk hc1 hc2),
    fun pk1 pk2 => by
      rw [cliWitnessInterpMlKem_other (by decide) (by decide)]
      exact htot.2.2.2.2.2.2.2.1 pk1 pk2,
    fun k d hk hd => oth (by decide) (by decide) (htot.2.2.2.2.2.2.2.2 k d hk hd)⟩
  · unfold ReturnsLength cliWitnessInterpMlKem; simp only [↓reduceIte]
    by_cases hpk : pk.length = 1568 <;> by_cases hr : rand.length = 32 <;>
      simp only [hpk, hr, ↓reduceDIte]
    · exact ⟨_, rfl, by rw [List.length_append, List.Vector.toList_length, List.Vector.toList_length]⟩
    all_goals exact ⟨_, rfl, List.length_replicate⟩
  · unfold ReturnsLength cliWitnessInterpMlKem
    simp only [show kyberDecapsSymbol ≠ kyberEncapsSymbol by decide, ↓reduceIte]
    by_cases hsk : sk.length = 3168 <;> by_cases hct : ct.length = 1568 <;>
      simp only [hsk, hct, ↓reduceDIte]
    · exact ⟨_, rfl, List.Vector.toList_length _⟩
    all_goals exact ⟨_, rfl, List.length_replicate⟩

private theorem cliWitnessInterpMlKem_contracts : ExternContractsHoldCli cliWitnessInterpMlKem := by
  have henc := cliWitnessInterpMlKem_other (s := aesCbcEncryptSymbol) (by decide) (by decide)
  have hdec := cliWitnessInterpMlKem_other (s := aesCbcDecryptSymbol) (by decide) (by decide)
  exact externContractsHoldCli_of_x25519_hmac cliWitnessInterp_contracts
    (cliWitnessInterpMlKem_other (by decide) (by decide))
    (cliWitnessInterpMlKem_other (by decide) (by decide))
    (cliWitnessInterpMlKem_other (by decide) (by decide))
    (cliWitnessInterpMlKem_other (by decide) (by decide))
    (fun pt k iv => by simpa only [henc, hdec] using cliWitnessInterp_cryptoEquationsHold.aes_cbc_decrypt_inverts_encrypt pt k iv)
    (fun c k iv p hk hiv hd => by
      rw [hdec] at hd; rw [henc]
      exact cliWitnessInterp_cryptoEquationsHold.aes_cbc_encrypt_of_decrypt c k iv p hk hiv hd)

theorem cliWitnessInterpMlKem_cryptoEquationsHold : ExternCryptoLawsHold cliWitnessInterpMlKem :=
  cliWitnessInterpMlKem_contracts.1

/-- Concrete `CliHooks` instance agreeing with `cliWitnessInterpMlKem` and satisfying the real
ML-KEM equations (`kyber1024EncapsVec`, `kyber1024DecapsVec`, `mlkem768Incremental`). -/
noncomputable def cliWitnessHooksMlKem : CliHooks :=
  { cliWitnessHooks with
    Q := { cliWitnessHooks.Q with
      encaps := kyber1024EncapsVec, decaps := kyber1024DecapsVec, K := mlkem768Incremental } }

theorem cliWitnessHooksMlKem_E : cliWitnessHooksMlKem.C.E = CryptoGames.AES256.aes256Enc := by
  unfold cliWitnessHooksMlKem; rfl

theorem cliWitnessHooksMlKem_D : cliWitnessHooksMlKem.C.D = CryptoGames.AES256.aes256Dec := by
  unfold cliWitnessHooksMlKem; rfl

theorem cliWitnessHooksMlKem_encaps : cliWitnessHooksMlKem.Q.encaps = kyber1024EncapsVec := by
  unfold cliWitnessHooksMlKem; rfl

theorem cliWitnessHooksMlKem_decaps : cliWitnessHooksMlKem.Q.decaps = kyber1024DecapsVec := by
  unfold cliWitnessHooksMlKem; rfl

theorem cliWitnessHooksMlKem_agree :
    HooksMatchInterpretation cliWitnessInterpMlKem cliWitnessHooksMlKem := by
  have hag := cliWitnessHooks_agree
  have hsub : ∀ {n : Nat} (v : List.Vector (BitVec 8) n) (h : v.toList.length = n),
      (⟨v.toList, h⟩ : List.Vector (BitVec 8) n) = v := fun _ _ => Subtype.ext rfl
  refine ⟨by unfold sha256CompressFunction; rw [cliWitnessInterpMlKem_other (by decide) (by decide)]; exact hag.1,
    fun p k iv hk hiv => by rw [cliWitnessInterpMlKem_other (by decide) (by decide)]; exact hag.2.1 p k iv hk hiv,
    fun c k iv hk hiv => by rw [cliWitnessInterpMlKem_other (by decide) (by decide)]; exact hag.2.2.1 c k iv hk hiv,
    fun a b => by rw [cliWitnessInterpMlKem_other (by decide) (by decide)]; exact hag.2.2.2.1 a b,
    fun a => by rw [cliWitnessInterpMlKem_other (by decide) (by decide)]; exact hag.2.2.2.2.1 a,
    fun pk rand => by
      unfold cliWitnessInterpMlKem
      simp only [↓reduceIte, pk.toList_length, rand.toList_length, ↓reduceDIte, hsub]
      rw [cliWitnessHooksMlKem_encaps],
    fun sk ct => by
      unfold cliWitnessInterpMlKem
      simp only [show kyberDecapsSymbol ≠ kyberEncapsSymbol by decide, ↓reduceIte,
        sk.toList_length, ct.toList_length, ↓reduceDIte, hsub]
      rw [cliWitnessHooksMlKem_decaps]⟩

/-- Strengthened `CompExternsSatisfiableCli` witness satisfying the real ML-KEM equations. -/
theorem comp_externsSatisfiable_cli_mlkem :
    ∃ (interp : ExternInterpretation) (W : CliHooks),
      ExternInterpretationTotalOnUsedSymbols interp ∧
      ExternContractsHoldCli interp ∧
      HooksMatchInterpretation interp W ∧
      W.Q.encaps = kyber1024EncapsVec ∧
      W.Q.decaps = kyber1024DecapsVec ∧
      W.Q.K = mlkem768Incremental :=
  ⟨cliWitnessInterpMlKem, cliWitnessHooksMlKem, cliWitnessInterpMlKem_total,
   cliWitnessInterpMlKem_contracts, cliWitnessHooksMlKem_agree,
   cliWitnessHooksMlKem_encaps, cliWitnessHooksMlKem_decaps, by unfold cliWitnessHooksMlKem; rfl⟩

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness
