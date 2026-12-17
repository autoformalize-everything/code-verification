/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs -- proof-setup: allow-public-import

/-!
# Placed CLI SHA-256 Guard Bridge Helpers

Pure and placed helper lemmas discharging `Sha256AgreesOnInput` at `W.C.F = sha256Compress` and
lifting `ExternContractsHoldCli`, `HooksMatchInterpretation`, and `HooksMatchPlaced` across
`withRealSha256Interp` / `withRealSha256`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open CryptoVerification.SignalSession (CliHooks Inputs)
open DY.Libsignal.Refinement (sha256CompressSymbol shaStateBytes shaStateOfBytes torsionShift
  x25519PublicKeySymbol)

/-- Replaces `W.C.F` with the FIPS 180-4 SHA-256 block compression function `sha256Compress`. -/
@[expose] def withRealSha256 (W : CliHooks) : CliHooks :=
  { W with C := { W.C with F := sha256Compress } }

/-- Per-call domain guard requiring that on any spec-domain transition matching `i`, the model
transition at `W.C.F` agrees with `sha256Compress` (`withRealSha256 W`). -/
abbrev Sha256AgreesOnInput (W : CliHooks) (i : Inputs) : Prop :=
  ElfGuard.ModelAgreesOnInput ⟨W.C, W.Q⟩ ⟨(withRealSha256 W).C, (withRealSha256 W).Q⟩ i

/-- At `W.C.F = sha256Compress`, `Sha256AgreesOnInput W i` is equivalent to `True`. -/
theorem sha256AgreesOnInput_iff_true_of_eq {W : CliHooks} (hF : W.C.F = sha256Compress)
    (i : Inputs) : Sha256AgreesOnInput W i ↔ True := by
  rcases W with ⟨⟨_, _, _, _, _⟩, _⟩; dsimp only at hF; subst hF
  simp [Sha256AgreesOnInput, withRealSha256, ElfGuard.ModelAgreesOnInput]

/-- At `W = realCliHooks`, `RealHooksAgreeOnInput W i` is equivalent to `True`. -/
theorem realHooksAgreeOnInput_iff_true_of_eq {W : CliHooks} (hW : W = realCliHooks)
    (i : Inputs) : RealHooksAgreeOnInput W i ↔ True := by
  subst hW
  exact iff_true_intro ⟨fun _ _ _ _ _ hdom _ _ => ⟨rfl, hdom⟩,
    by simp [ElfGuard.ModelAgreesOnInput]⟩

/-- Overrides `sha256CompressSymbol` on 2-argument calls in `interp` with `sha256Compress`. -/
noncomputable def withRealSha256Interp (interp : ExternInterpretation) : ExternInterpretation :=
  fun sym args =>
    if sym = sha256CompressSymbol then
      match args with
      | [st_b, blk] => some (shaStateBytes (sha256Compress (shaStateOfBytes st_b) blk))
      | _ => interp sym args
    else interp sym args

private theorem withRealSha256Interp_ne (interp : ExternInterpretation) {sym : String}
    (hne : sym ≠ sha256CompressSymbol) (args : List CryptoProofLib.Refinement.ByteString) :
    withRealSha256Interp interp sym args = interp sym args := by
  simp [withRealSha256Interp, hne]

/-- Decoding `shaStateBytes s` with `shaStateOfBytes` recovers `s`. -/
theorem shaStateOfBytes_shaStateBytes (s : CryptoGames.HMAC.ShaState) :
    shaStateOfBytes (shaStateBytes s) = s := by
  have w32 : ∀ w : BitVec 32, BitVec.ofNat 32 (w.toNat % 256 + 256 * (w.toNat >>> 8 % 256) +
      65536 * (w.toNat >>> 16 % 256) + 16777216 * (w.toNat >>> 24 % 256)) = w := fun w =>
    BitVec.eq_of_toNat_eq (by
      have := w.isLt; simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega)
  rcases s with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | tl⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hl)
  apply List.Vector.eq
  simp [shaStateBytes, shaStateOfBytes, List.Vector.toList, List.Vector.ofFn,
    List.getD_eq_getElem?_getD, w32]; rfl

/-- `HooksMatchInterpretation` lifts across `withRealSha256Interp` / `withRealSha256`. -/
theorem hooksMatchInterpretation_withRealSha256 {interp : ExternInterpretation} {W : CliHooks}
    (h : HooksMatchInterpretation interp W) :
    HooksMatchInterpretation (withRealSha256Interp interp) (withRealSha256 W) := by
  rcases h with ⟨_, hE, hD, hX, hPub, hEnc, hDec⟩
  exact ⟨(funext fun st => funext fun blk => by
      simp [DY.Libsignal.Refinement.sha256CompressFunction, withRealSha256Interp, withRealSha256,
        shaStateOfBytes_shaStateBytes]).symm,
    fun p k iv hk hiv => by rw [withRealSha256Interp_ne interp (by decide)]; exact hE p k iv hk hiv,
    fun c k iv hk hiv => by rw [withRealSha256Interp_ne interp (by decide)]; exact hD c k iv hk hiv,
    fun a b => by rw [withRealSha256Interp_ne interp (by decide)]; exact hX a b,
    fun a => by rw [withRealSha256Interp_ne interp (by decide)]; exact hPub a,
    fun pk rand => by rw [withRealSha256Interp_ne interp (by decide)]; exact hEnc pk rand,
    fun sk ct => by rw [withRealSha256Interp_ne interp (by decide)]; exact hDec sk ct⟩

/-- `HooksMatchPlaced` lifts across `withRealSha256Interp` / `withRealSha256`. -/
theorem hooksMatchPlaced_withRealSha256 {interp : ExternInterpretation} {W : CliHooks}
    (h : HooksMatchPlaced interp W) :
    HooksMatchPlaced (withRealSha256Interp interp) (withRealSha256 W) :=
  ⟨hooksMatchInterpretation_withRealSha256 h.1, h.2.1, h.2.2⟩

/-- `ExternContractsHoldCli` is preserved by `withRealSha256Interp`. -/
theorem externContractsHoldCli_withRealSha256Interp {interp : ExternInterpretation}
    (h : ExternContractsHoldCli interp) :
    ExternContractsHoldCli (withRealSha256Interp interp) := by
  rcases h with ⟨hl, hcanon, htor⟩
  have hag : DY.Libsignal.Refinement.x25519AgreementSymbol ≠ sha256CompressSymbol := by decide
  have hpk : x25519PublicKeySymbol ≠ sha256CompressSymbol := by decide
  have htorSym : DY.Libsignal.Refinement.x25519TorsionSymbol ≠ sha256CompressSymbol := by decide
  have haesE : DY.Libsignal.Refinement.aesCbcEncryptSymbol ≠ sha256CompressSymbol := by decide
  have haesD : DY.Libsignal.Refinement.aesCbcDecryptSymbol ≠ sha256CompressSymbol := by decide
  have hts : torsionShift (withRealSha256Interp interp) = torsionShift interp :=
    funext fun _ => funext fun _ => by
      simp only [torsionShift, withRealSha256Interp_ne interp htorSym]
  exact ⟨{
      x25519_agreement_commutes := fun a b => by
        simpa only [withRealSha256Interp_ne interp hag, withRealSha256Interp_ne interp hpk] using
          hl.x25519_agreement_commutes a b
      x25519_agreement_length := fun s p => by
        simpa only [withRealSha256Interp_ne interp hag] using hl.x25519_agreement_length s p
      x25519_public_key_length := fun s => by
        simpa only [withRealSha256Interp_ne interp hpk] using hl.x25519_public_key_length s
      x25519_agreement_reads_u_coordinate := fun s p p' hp hp' hu => by
        simpa only [withRealSha256Interp_ne interp hag] using
          hl.x25519_agreement_reads_u_coordinate s p p' hp hp' hu
      x25519_agreement_torsion_invariant := fun s p t => by
        simpa only [hts, withRealSha256Interp_ne interp hag] using
          hl.x25519_agreement_torsion_invariant s p t
      x25519_agreement_zero_iff_low_order := fun s p hs hp => by
        simpa only [withRealSha256Interp_ne interp hag] using
          hl.x25519_agreement_zero_iff_low_order s p hs hp
      x25519_public_key_not_low_order := fun s hs => by
        simpa only [withRealSha256Interp_ne interp hpk] using
          hl.x25519_public_key_not_low_order s hs
      aes_cbc_decrypt_inverts_encrypt := fun pt k iv => by
        simpa only [withRealSha256Interp_ne interp haesE,
          withRealSha256Interp_ne interp haesD] using
          hl.aes_cbc_decrypt_inverts_encrypt pt k iv
      aes_cbc_encrypt_of_decrypt := fun c k iv p hk hiv hd => by
        rw [withRealSha256Interp_ne interp (by decide)] at hd
        rw [withRealSha256Interp_ne interp (by decide)]
        exact hl.aes_cbc_encrypt_of_decrypt c k iv p hk hiv hd
      hmac_tag_length := fun k d t ht => by
        rw [withRealSha256Interp_ne interp (by decide)] at ht
        exact hl.hmac_tag_length k d t ht },
    fun s => by simpa only [withRealSha256Interp_ne interp hpk] using hcanon s,
    fun s t k hk hu1 hu2 => by
      simp only [hts, withRealSha256Interp_ne interp hpk] at hu1 hu2
      exact htor s t k hk hu1 hu2⟩

end DY.Libsignal.Composed.Refinement.Cli
