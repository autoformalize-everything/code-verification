/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
import Symbolic.Proofs.SpecLemmas.ElfBindingSha256
import Symbolic.Proofs.Swarm.WIT.RealX25519Laws
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness

/-!
# Real-Primitive Admissibility Witness (`RP-ADM`)

Proves `real_prims_admissible_witness : RealPrimsAdmissibleLegacy`, showing that there exists an
extern interpretation obeying `ExternContractsHoldCli` and agreeing with `realCliHooks`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsAdmissibleLegacy shaStateOfBytes_shaStateBytes)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol kyberEncapsSymbol libcruxHmacSymbol)
open DY.Libsignal.Refinement
  (StubSymbol aesCbcDecryptSymbol aesCbcEncryptSymbol sha256CompressFunction sha256CompressSymbol
   shaStateBytes shaStateOfBytes x25519AgreementSymbol x25519PublicKeySymbol x25519TorsionSymbol)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519
  (x25519 x25519PubFromSecretRef_toList x25519Pubkey x25519Ref_toList)
open Symbolic.Proofs.Swarm.WIT.RealX25519Laws (externContractsHoldCli_of_realX25519)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness
  (cliWitnessHooksMlKem_D cliWitnessHooksMlKem_E cliWitnessHooksMlKem_agree
   cliWitnessHooksMlKem_decaps cliWitnessHooksMlKem_encaps
   cliWitnessInterpMlKem cliWitnessInterpMlKem_cryptoEquationsHold)

private noncomputable def realCliInterp : ExternInterpretation := fun s args =>
  if s = sha256CompressSymbol then
    match args with
    | [stBytes, blk] =>
      some (shaStateBytes
        (CryptoVerification.LibsignalSpqrV1.sha256Compress (shaStateOfBytes stBytes) blk))
    | _ => none
  else if s = x25519PublicKeySymbol then
    match args with | [secret] => some (x25519Pubkey secret) | _ => none
  else if s = x25519AgreementSymbol then
    match args with | [secret, point] => some (x25519 secret point) | _ => none
  else if s = x25519TorsionSymbol then none
  else cliWitnessInterpMlKem s args

private theorem realCliInterp_other {s : StubSymbol}
    (h1 : s ≠ sha256CompressSymbol) (h2 : s ≠ x25519PublicKeySymbol)
    (h3 : s ≠ x25519AgreementSymbol) (h4 : s ≠ x25519TorsionSymbol) :
    realCliInterp s = cliWitnessInterpMlKem s := by
  funext args; simp [realCliInterp, h1, h2, h3, h4]

/-- The closed ELF primitives (`realCliHooks`) obey all symbolic extern laws
(`RealPrimsAdmissibleLegacy`). -/
theorem real_prims_admissible_witness : RealPrimsAdmissibleLegacy := by
  have hpk : ∀ s, realCliInterp x25519PublicKeySymbol [s] = some (x25519Pubkey s) := fun s => by
    simp [realCliInterp, show x25519PublicKeySymbol ≠ sha256CompressSymbol by decide]
  have hag : ∀ s p, realCliInterp x25519AgreementSymbol [s, p] = some (x25519 s p) := fun s p => by
    simp [realCliInterp, show x25519AgreementSymbol ≠ sha256CompressSymbol by decide,
      show x25519AgreementSymbol ≠ x25519PublicKeySymbol by decide]
  have htor : ∀ args, realCliInterp x25519TorsionSymbol args = none := fun args => by
    simp [realCliInterp, show x25519TorsionSymbol ≠ sha256CompressSymbol by decide,
      show x25519TorsionSymbol ≠ x25519PublicKeySymbol by decide,
      show x25519TorsionSymbol ≠ x25519AgreementSymbol by decide]
  have henc := realCliInterp_other (s := aesCbcEncryptSymbol)
    (by decide) (by decide) (by decide) (by decide)
  have hdec := realCliInterp_other (s := aesCbcDecryptSymbol)
    (by decide) (by decide) (by decide) (by decide)
  have hsha : sha256CompressFunction realCliInterp =
      CryptoVerification.LibsignalSpqrV1.sha256Compress :=
    funext fun _ => funext fun _ => by
      simp [sha256CompressFunction, realCliInterp, shaStateOfBytes_shaStateBytes]
  refine ⟨realCliInterp, externContractsHoldCli_of_realX25519 realCliInterp hpk hag htor
      (fun pt k iv => by
        rw [henc, hdec]; exact cliWitnessInterpMlKem_cryptoEquationsHold.aes_cbc_decrypt_inverts_encrypt pt k iv)
      (fun c k iv p hk hiv hd => by
        rw [hdec] at hd; rw [henc]
        exact cliWitnessInterpMlKem_cryptoEquationsHold.aes_cbc_encrypt_of_decrypt c k iv p hk hiv hd)
      (fun k d tag h => by
        rw [realCliInterp_other (s := libcruxHmacSymbol)
          (by decide) (by decide) (by decide) (by decide)] at h
        exact cliWitnessInterpMlKem_cryptoEquationsHold.hmac_tag_length k d tag h),
    ⟨hsha.symm,
     fun p k iv hk hiv => by
       have hm := cliWitnessHooksMlKem_agree.2.1 p k iv hk hiv
       rw [cliWitnessHooksMlKem_E] at hm; rw [henc]; exact hm,
     fun c k iv hk hiv => by
       have hm := cliWitnessHooksMlKem_agree.2.2.1 c k iv hk hiv
       rw [cliWitnessHooksMlKem_D] at hm; rw [hdec]; exact hm,
     fun a b => by rw [hag]; exact congrArg some (x25519Ref_toList a b).symm,
     fun a => by rw [hpk]; exact congrArg some (x25519PubFromSecretRef_toList a).symm,
     fun pk rand => by
       have hm := cliWitnessHooksMlKem_agree.2.2.2.2.2.1 pk rand
       rw [cliWitnessHooksMlKem_encaps] at hm
       rw [realCliInterp_other (s := kyberEncapsSymbol)
         (by decide) (by decide) (by decide) (by decide)]; exact hm,
     fun sk ct => by
       have hm := cliWitnessHooksMlKem_agree.2.2.2.2.2.2 sk ct
       rw [cliWitnessHooksMlKem_decaps] at hm
       rw [realCliInterp_other (s := kyberDecapsSymbol)
         (by decide) (by decide) (by decide) (by decide)]; exact hm⟩⟩

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness
