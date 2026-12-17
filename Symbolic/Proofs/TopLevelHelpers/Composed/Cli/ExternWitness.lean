/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs
public import Symbolic.Proofs.Swarm.WIT.Pure -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256

/-!
# Extern Contract and Hook Satisfiability Witness for CLI Refinement

Provides the parameterized AES-CBC witness builder (`aesWitnessInterp`, `aesWitnessHooks`,
`externCryptoLawsHold_of_x25519_hmac`, `externContractsHoldCli_of_x25519_hmac`) and proves
`CompExternsSatisfiableCli` and `RealAes256ContractsSatisfiable` using FIPS 197
`CryptoGames.AES256.aes256Enc` / `aes256Dec`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli

open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction x25519AgreementSymbol
  x25519PublicKeySymbol x25519TorsionSymbol aesCbcEncryptSymbol aesCbcDecryptSymbol torsionShift)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.SignalSession (CliHooks)
open Symbolic.Proofs.Swarm.WIT.Pure
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256
  (aesCbcDecrypt_aes256Enc aesCbcEncrypt_of_aesCbcDecrypt)

abbrev BlockFn := CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block

/-- Transfer `ExternCryptoLawsHold` across interpretations agreeing on X25519 and HMAC symbols. -/
theorem externCryptoLawsHold_of_x25519_hmac {i i' : ExternInterpretation}
    (hw : ExternCryptoLawsHold i)
    (ha : i' x25519AgreementSymbol = i x25519AgreementSymbol)
    (hp : i' x25519PublicKeySymbol = i x25519PublicKeySymbol)
    (ht : i' x25519TorsionSymbol = i x25519TorsionSymbol)
    (hm : i' "libcrux_hmac::hmac" = i "libcrux_hmac::hmac")
    (haes1 : ∀ pt k iv, i' aesCbcDecryptSymbol
      [(i' aesCbcEncryptSymbol [pt, k, iv]).getD [], k, iv] = some pt)
    (haes2 : ∀ c k iv p, k.length = 32 → iv.length = 16 →
      i' aesCbcDecryptSymbol [c, k, iv] = some p →
      i' aesCbcEncryptSymbol [p, k, iv] = some c) : ExternCryptoLawsHold i' :=
  have hts : ∀ p t, torsionShift i' p t = torsionShift i p t := fun _ _ => by
    unfold torsionShift; rw [ht]
  { x25519_agreement_commutes := fun a b => by simpa only [ha, hp] using hw.x25519_agreement_commutes a b
    x25519_agreement_length := fun a p => by simpa only [ha] using hw.x25519_agreement_length a p
    x25519_public_key_length := fun a => by simpa only [hp] using hw.x25519_public_key_length a
    x25519_agreement_reads_u_coordinate := fun a b b' hb hb' hu => by
      simpa only [ha] using hw.x25519_agreement_reads_u_coordinate a b b' hb hb' hu
    x25519_agreement_torsion_invariant := fun a p t => by
      simpa only [ha, hts] using hw.x25519_agreement_torsion_invariant a p t
    x25519_agreement_zero_iff_low_order := fun a b ha32 hb32 => by
      simpa only [ha] using hw.x25519_agreement_zero_iff_low_order a b ha32 hb32
    x25519_public_key_not_low_order := fun a ha32 => by
      simpa only [hp] using hw.x25519_public_key_not_low_order a ha32
    aes_cbc_decrypt_inverts_encrypt := haes1
    aes_cbc_encrypt_of_decrypt := haes2
    hmac_tag_length := fun k d tag h => hw.hmac_tag_length k d tag (hm ▸ h) }

/-- Transfer `ExternContractsHoldCli` across interpretations agreeing on X25519 and HMAC symbols. -/
theorem externContractsHoldCli_of_x25519_hmac {i i' : ExternInterpretation}
    (hc : ExternContractsHoldCli i)
    (ha : i' x25519AgreementSymbol = i x25519AgreementSymbol)
    (hp : i' x25519PublicKeySymbol = i x25519PublicKeySymbol)
    (ht : i' x25519TorsionSymbol = i x25519TorsionSymbol)
    (hm : i' "libcrux_hmac::hmac" = i "libcrux_hmac::hmac")
    (haes1 : ∀ pt k iv, i' aesCbcDecryptSymbol
      [(i' aesCbcEncryptSymbol [pt, k, iv]).getD [], k, iv] = some pt)
    (haes2 : ∀ c k iv p, k.length = 32 → iv.length = 16 →
      i' aesCbcDecryptSymbol [c, k, iv] = some p →
      i' aesCbcEncryptSymbol [p, k, iv] = some c) : ExternContractsHoldCli i' :=
  have hts : ∀ p t, torsionShift i' p t = torsionShift i p t := fun _ _ => by
    unfold torsionShift; rw [ht]
  ⟨externCryptoLawsHold_of_x25519_hmac hc.1 ha hp ht hm haes1 haes2,
   fun s => hp ▸ hc.2.1 s,
   fun s t k hk hu hne heq => hc.2.2 s t k hk (by simpa only [hp, hts] using hu) (hp ▸ hne) heq⟩

/-- Parameterized witness `ExternInterpretation` realizing AES-CBC over `(E, D)` and delegating
all remaining extern symbols to `witnessInterpretation`. -/
@[expose] def aesWitnessInterp (E D : BlockFn) : ExternInterpretation := fun s args =>
  if s = aesCbcEncryptSymbol then
    match args with
    | [p, k, iv] =>
      some (CryptoGames.LibsignalSession.aesCbcEncrypt E
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) p)
    | _ => none
  else if s = aesCbcDecryptSymbol then
    match args with
    | [c, k, iv] =>
      CryptoGames.LibsignalSession.aesCbcDecrypt D
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) c
    | _ => none
  else witnessInterpretation s args

theorem aesWitnessInterp_other (E D : BlockFn) {s : String}
    (he : s ≠ aesCbcEncryptSymbol) (hd : s ≠ aesCbcDecryptSymbol) :
    aesWitnessInterp E D s = witnessInterpretation s := by
  funext args; simp [aesWitnessInterp, he, hd]

private theorem aesWitnessInterp_of_witnessLength (E D : BlockFn) {s : String} {n : Nat}
    (hw : witnessLength s = some n) (args : List ByteString) :
    aesWitnessInterp E D s args = some (List.replicate n 0#8) := by
  have he : s ≠ aesCbcEncryptSymbol := by rintro rfl; cases hw
  have hd : s ≠ aesCbcDecryptSymbol := by rintro rfl; cases hw
  rw [aesWitnessInterp_other E D he hd]; simp [witnessInterpretation, hw]

theorem aesWitnessInterp_total (E D : BlockFn) :
    ExternInterpretationTotalOnUsedSymbols (aesWitnessInterp E D) := by
  have rl : ∀ {s n}, witnessLength s = some n →
      ∀ args, ReturnsLength (aesWitnessInterp E D) s args n :=
    fun hw args => ⟨List.replicate _ 0#8, aesWitnessInterp_of_witnessLength E D hw args,
      List.length_replicate⟩
  exact ⟨fun _ _ _ _ => rl (by decide) _, fun _ _ _ _ => rl (by decide) _,
    fun _ _ _ _ => rl (by decide) _, fun _ _ => rl (by decide) _, fun _ _ _ => rl (by decide) _,
    fun _ _ _ _ => rl (by decide) _, fun _ _ _ _ _ _ => rl (by decide) _,
    fun _ _ => by rw [aesWitnessInterp_of_witnessLength E D (n := 0) (by decide)]; rfl,
    fun _ _ _ _ => rl (by decide) _⟩

theorem aesWitnessInterp_cryptoEquationsHold {E D : BlockFn}
    (h1 : ∀ k iv pt, CryptoGames.LibsignalSession.aesCbcDecrypt D k iv
      (CryptoGames.LibsignalSession.aesCbcEncrypt E k iv pt) = some pt)
    (h2 : ∀ c k iv p, CryptoGames.LibsignalSession.aesCbcDecrypt D k iv c = some p →
      CryptoGames.LibsignalSession.aesCbcEncrypt E k iv p = c) :
    ExternCryptoLawsHold (aesWitnessInterp E D) := by
  have hne : aesCbcDecryptSymbol ≠ aesCbcEncryptSymbol := by decide
  exact externCryptoLawsHold_of_x25519_hmac witnessInterpretation_cryptoEquationsHold
    (aesWitnessInterp_other E D (by decide) (by decide))
    (aesWitnessInterp_other E D (by decide) (by decide))
    (aesWitnessInterp_other E D (by decide) (by decide))
    (aesWitnessInterp_other E D (by decide) (by decide))
    (fun pt k iv => by simp only [aesWitnessInterp, ↓reduceIte, hne, Option.getD_some]; exact h1 _ _ pt)
    (fun c k iv p _ _ hdec => by
      simp only [aesWitnessInterp, hne, ↓reduceIte] at hdec ⊢; exact congrArg some (h2 c _ _ p hdec))

theorem aesWitnessInterp_contracts {E D : BlockFn}
    (hlaws : ExternCryptoLawsHold (aesWitnessInterp E D)) :
    ExternContractsHoldCli (aesWitnessInterp E D) := by
  refine ⟨hlaws, fun s => by
    rw [aesWitnessInterp_other E D (by decide) (by decide)]
    exact witnessInterpretation_pubCanonical s, fun s t k _ hu hne _ => hne ?_⟩
  have hts : torsionShift (aesWitnessInterp E D)
      ((aesWitnessInterp E D x25519PublicKeySymbol [s]).getD []) t =
      (aesWitnessInterp E D x25519PublicKeySymbol [s]).getD [] := by
    unfold torsionShift
    rw [aesWitnessInterp_other E D (by decide) (by decide), witnessInterpretation_of_none (by decide)]
    split <;> rfl
  rwa [hts] at hu

@[expose] def cliWitnessMlKem : CryptoVerification.LibsignalSpqrV1.MlKem where
  keyPair _ := List.Vector.replicate 2400 0#8
  encaps1 _ _ :=
    some (List.Vector.replicate 960 0#8, List.Vector.replicate 2080 0#8, List.Vector.replicate 32 0#8)
  encaps2 _ _ := List.Vector.replicate 128 0#8
  decaps _ _ _ := List.Vector.replicate 32 0#8
  validPk _ _ := true

@[expose] def cliWitnessBcmp (a b : List (BitVec 8)) : BitVec 64 :=
  if a == b then 0#64 else 1#64

theorem cliWitnessBcmp_ok (a b : List (BitVec 8)) (_ : a.length = b.length) :
    (cliWitnessBcmp a b).setWidth 32 = 0#32 ↔ a = b := by
  unfold cliWitnessBcmp; by_cases h : a = b <;> simp [h]

/-- Parameterized concrete `CliHooks` instance matching `aesWitnessInterp E D`. -/
@[expose] def aesWitnessHooks (E D : BlockFn) : CliHooks where
  C :=
    { F := sha256CompressFunction (aesWitnessInterp E D), E := E, D := D
      X := fun a b => ⟨exampleAgreement a.toList b.toList, length_exampleAgreement a.toList b.toList⟩
      pubKey := fun a =>
        ⟨exampleAgreement a.toList exampleBasepoint,
         length_exampleAgreement a.toList exampleBasepoint⟩ }
  Q :=
    { F512 := fun st _ => st
      encaps := fun _ _ => (List.Vector.replicate 1568 0#8, List.Vector.replicate 32 0#8)
      decaps := fun _ _ => List.Vector.replicate 32 0#8
      K := cliWitnessMlKem }

theorem aesWitnessHooks_agree (E D : BlockFn) :
    HooksMatchInterpretation (aesWitnessInterp E D) (aesWitnessHooks E D) := by
  have hne : aesCbcDecryptSymbol ≠ aesCbcEncryptSymbol := by decide
  refine ⟨rfl, fun _ _ _ _ _ => by simp only [aesWitnessInterp, ↓reduceIte]; rfl,
    fun _ _ _ _ _ => by simp only [aesWitnessInterp, hne, ↓reduceIte]; rfl,
    fun _ _ => by
      rw [aesWitnessInterp_other E D (by decide) (by decide), witnessInterpretation_of_none (by decide)]; rfl,
    fun _ => by
      rw [aesWitnessInterp_other E D (by decide) (by decide), witnessInterpretation_of_none (by decide)]; rfl,
    fun _ _ => by
      rw [aesWitnessInterp_of_witnessLength E D (n := 1600) (by decide)]
      dsimp only [aesWitnessHooks]; exact congrArg some (List.replicate_add 1568 32 0#8),
    fun _ _ => by rw [aesWitnessInterp_of_witnessLength E D (n := 32) (by decide)]; rfl⟩

/-- Witness `ExternInterpretation` realizing AES-256-CBC via FIPS 197
`CryptoGames.AES256.aes256Enc` / `aes256Dec`. -/
def cliWitnessInterp : ExternInterpretation :=
  aesWitnessInterp CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec

theorem cliWitnessInterp_total : ExternInterpretationTotalOnUsedSymbols cliWitnessInterp :=
  aesWitnessInterp_total _ _

theorem cliWitnessInterp_cryptoEquationsHold : ExternCryptoLawsHold cliWitnessInterp :=
  aesWitnessInterp_cryptoEquationsHold aesCbcDecrypt_aes256Enc
    (fun _ _ _ _ h => aesCbcEncrypt_of_aesCbcDecrypt h)

theorem cliWitnessInterp_contracts : ExternContractsHoldCli cliWitnessInterp :=
  aesWitnessInterp_contracts cliWitnessInterp_cryptoEquationsHold

/-- Concrete `CliHooks` instance agreeing with `cliWitnessInterp` on `HooksMatchPlaced`. -/
@[expose] def cliWitnessHooks : CliHooks :=
  aesWitnessHooks CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec

theorem cliWitnessHooks_agree : HooksMatchInterpretation cliWitnessInterp cliWitnessHooks :=
  aesWitnessHooks_agree _ _

theorem cliWitnessHooks_agree_placed : HooksMatchPlaced cliWitnessInterp cliWitnessHooks :=
  ⟨cliWitnessHooks_agree, rfl, rfl⟩

/-- Satisfiability of the CLI protocol extern contracts and hooks (`CompExternsSatisfiableCli`). -/
theorem comp_externsSatisfiable_cli : CompExternsSatisfiableCli :=
  ⟨cliWitnessInterp, cliWitnessHooks, cliWitnessInterp_total, cliWitnessInterp_contracts,
   cliWitnessHooks_agree⟩

theorem comp_externsSatisfiable_cli_proof : CompExternsSatisfiableCli :=
  comp_externsSatisfiable_cli

/-- Positive non-vacuity of the placed CLI extern contracts and FIPS 197 AES-256 hooks
(`RealAes256ContractsSatisfiable`). -/
theorem realAes256ContractsSatisfiable_cli_proof : RealAes256ContractsSatisfiable :=
  ⟨cliWitnessInterp, cliWitnessHooks, cliWitnessInterp_total, cliWitnessInterp_contracts,
   cliWitnessHooks_agree_placed⟩

/--
info: 'Symbolic.Proofs.TopLevelHelpers.Composed.Cli.comp_externsSatisfiable_cli_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_externsSatisfiable_cli_proof

/--
info: 'Symbolic.Proofs.TopLevelHelpers.Composed.Cli.realAes256ContractsSatisfiable_cli_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realAes256ContractsSatisfiable_cli_proof

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli
