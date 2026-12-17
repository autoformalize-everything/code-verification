/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import Symbolic.Proofs.SpecLemmas.ElfBindingSha256
import Symbolic.Proofs.Swarm.WIT.RealX25519Laws
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness

/-!
# Satisfiability Witness for `SignalMsgCanonicalMacCli`
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.ImplTrace

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch realCliHooks)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (
  compRecordsReal cliSetupMatchesRealPinned_of_plausible
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  CliSetupMatchesRealPinned InterpLengthsAligned
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] def smSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli.setup

private theorem smSetup_plausible : smSetup.Plausible := by decide +kernel

private noncomputable def smRealInterp : ExternInterpretation := fun s args =>
  if s = DY.Libsignal.Refinement.sha256CompressSymbol then
    match args with
    | [stBytes, blk] =>
      some (DY.Libsignal.Refinement.shaStateBytes
        (CryptoVerification.LibsignalSpqrV1.sha256Compress
          (DY.Libsignal.Refinement.shaStateOfBytes stBytes) blk))
    | _ => none
  else if s = DY.Libsignal.Refinement.aesCbcEncryptSymbol then
    match args with
    | [p, k, iv] =>
      some (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) p)
    | _ => none
  else if s = DY.Libsignal.Refinement.aesCbcDecryptSymbol then
    match args with
    | [c, k, iv] =>
      CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) c
    | _ => none
  else if s = DY.Libsignal.Refinement.x25519PublicKeySymbol then
    match args with
    | [secret] => some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Pubkey secret)
    | _ => none
  else if s = DY.Libsignal.Refinement.x25519AgreementSymbol then
    match args with
    | [secret, point] =>
      some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519 secret point)
    | _ => none
  else if s = DY.Libsignal.Refinement.x25519TorsionSymbol then none
  else if s = DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol then
    match args with
    | [pk, rand] =>
      if hpk : pk.length = 1568 then
        if hr : rand.length = 32 then
          let out := CryptoGames.MLKEM.kyber1024EncapsVec
            ⟨pk, hpk⟩ ⟨rand, hr⟩
          some (out.1.toList ++ out.2.toList)
        else some (List.replicate 1600 0#8)
      else some (List.replicate 1600 0#8)
    | _ => some (List.replicate 1600 0#8)
  else
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessInterpMlKem s args

private theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by split <;> simp_all
private theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by split <;> simp_all

private theorem smRealInterp_publicKey (secret : HwBytes) :
    smRealInterp DY.Libsignal.Refinement.x25519PublicKeySymbol [secret] =
      some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Pubkey secret) := by
  simp (disch := decide) only [smRealInterp, ite_t, ite_f]

private theorem smRealInterp_agreement (secret point : HwBytes) :
    smRealInterp DY.Libsignal.Refinement.x25519AgreementSymbol [secret, point] =
      some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519 secret point) := by
  simp (disch := decide) only [smRealInterp, ite_t, ite_f]

private theorem smRealInterp_torsion_none (args : List HwBytes) :
    smRealInterp DY.Libsignal.Refinement.x25519TorsionSymbol args = none := by
  simp (disch := decide) only [smRealInterp, ite_t, ite_f]

private theorem smRealInterp_aesEnc (p k iv : HwBytes) :
    smRealInterp DY.Libsignal.Refinement.aesCbcEncryptSymbol [p, k, iv] =
      some (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) p) := by
  simp (disch := decide) only [smRealInterp, ite_t, ite_f]

private theorem smRealInterp_aesDec (c k iv : HwBytes) :
    smRealInterp DY.Libsignal.Refinement.aesCbcDecryptSymbol [c, k, iv] =
      CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) c := by
  simp (disch := decide) only [smRealInterp, ite_t, ite_f]

private theorem smRealInterp_kyberEncaps (args : List HwBytes) :
    smRealInterp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol args =
      match args with
      | [pk, rand] =>
        if hpk : pk.length = 1568 then
          if hr : rand.length = 32 then
            let out := CryptoGames.MLKEM.kyber1024EncapsVec
              ⟨pk, hpk⟩ ⟨rand, hr⟩
            some (out.1.toList ++ out.2.toList)
          else some (List.replicate 1600 0#8)
        else some (List.replicate 1600 0#8)
      | _ => some (List.replicate 1600 0#8) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp (disch := decide) only [smRealInterp, ite_t, ite_f]

private theorem smRealInterp_contracts_matches_aligned :
    ExternContractsHoldCli smRealInterp ∧ RealPrimsMatch smRealInterp ∧ InterpLengthsAligned smRealInterp := by
  have hother : ∀ s, s ≠ DY.Libsignal.Refinement.sha256CompressSymbol →
      s ≠ DY.Libsignal.Refinement.aesCbcEncryptSymbol → s ≠ DY.Libsignal.Refinement.aesCbcDecryptSymbol →
      s ≠ DY.Libsignal.Refinement.x25519PublicKeySymbol → s ≠ DY.Libsignal.Refinement.x25519AgreementSymbol →
      s ≠ DY.Libsignal.Refinement.x25519TorsionSymbol → s ≠ DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol →
      smRealInterp s = Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessInterpMlKem s :=
    fun s h1 h2 h3 h4 h5 h6 h7 => funext fun _ => by simp [smRealInterp, h1, h2, h3, h4, h5, h6, h7]
  have hhmac_eq := hother DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hkyb_dec := hother DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact Symbolic.Proofs.Swarm.WIT.RealX25519Laws.externContractsHoldCli_of_realX25519 smRealInterp
      smRealInterp_publicKey smRealInterp_agreement smRealInterp_torsion_none
      (fun pt k iv => by rw [smRealInterp_aesEnc, Option.getD_some, smRealInterp_aesDec]; exact LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcDecrypt_aes256Enc _ _ pt)
      (fun c k iv p _ _ hdec => by rw [smRealInterp_aesDec] at hdec; rw [smRealInterp_aesEnc]; exact congrArg some (LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcEncrypt_of_aesCbcDecrypt hdec))
      (fun k d tag h => by rw [hhmac_eq] at h; exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessInterpMlKem_cryptoEquationsHold.hmac_tag_length k d tag h)
  · refine ⟨(funext fun st => funext fun blk => by
        simp [DY.Libsignal.Refinement.sha256CompressFunction, smRealInterp,
          DY.Libsignal.Composed.Refinement.Cli.shaStateOfBytes_shaStateBytes]; rfl).symm,
      fun p k iv _ _ => smRealInterp_aesEnc p k iv, fun c k iv _ _ => smRealInterp_aesDec c k iv,
      fun a b => by rw [smRealInterp_agreement]; exact congrArg some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Ref_toList a b).symm,
      fun a => by rw [smRealInterp_publicKey]; exact congrArg some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_toList a).symm,
      fun pk rand => by rw [smRealInterp_kyberEncaps]; simp only [pk.toList_length, rand.toList_length, ↓reduceDIte]; rfl,
      fun sk ct => by
        have hag := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessHooksMlKem_agree.2.2.2.2.2.2 sk ct
        rw [Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessHooksMlKem_decaps] at hag
        rwa [hkyb_dec]⟩
  · refine ⟨fun p k iv => ?_, fun pk e => ?_⟩
    · rw [smRealInterp_aesEnc, Option.getD_some, Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase.aesCbcEncrypt_eq_byteSpecs]
      have hblk : ∀ xs : List CryptoGames.CBC.Block, (xs.flatMap ByteSpecs.blockToBytesLE).length = 16 * xs.length := by
        intro xs; induction xs with | nil => rfl | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; have : (ByteSpecs.blockToBytesLE x).length = 16 := rfl; omega
      rw [hblk]; omega
    · rw [smRealInterp_kyberEncaps]
      by_cases hpk : pk.length = 1568 <;> by_cases hr : e.length = 32 <;> simp [hpk, hr, List.Vector.toList_length]

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned smSetup iw r := by
  obtain ⟨hc, hReal, hAlign⟩ := smRealInterp_contracts_matches_aligned
  have hp := cliSetupMatchesRealPinned_of_plausible smSetup smSetup_plausible hc hReal
  exact ⟨(smRealInterp, realCliHooks), compRecordsReal smRealInterp smSetup,
    ⟨hp.1, hp.2.1, hp.2.2, hAlign⟩⟩

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.ImplTrace
