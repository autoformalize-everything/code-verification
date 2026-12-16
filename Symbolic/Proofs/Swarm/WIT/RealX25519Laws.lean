/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Crypto.X25519
public import Symbolic.Proofs.LegacyFromInit.ElfBinding

/-!
# Real `(x25519, x25519Pubkey)` Symbolic Witness Law Combinator (`WIT.RealX25519Laws`)

Proves `externContractsHoldCli_of_realX25519`: any `ExternInterpretation` agreeing with RFC 7748
`(x25519Pubkey, x25519)` on the two X25519 symbols and returning `none` on `x25519TorsionSymbol`
satisfies all X25519 clauses of `ExternContractsHoldCli`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.Swarm.WIT.RealX25519Laws

open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (X25519PubCanonical)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli)
open DY.Libsignal.PQXDH.Refinement (X25519TorsionShiftsRejected libcruxHmacSymbol)
open DY.Libsignal.Refinement
  (ExternCryptoLawsHold aesCbcDecryptSymbol aesCbcEncryptSymbol
   torsionShift x25519AgreementSymbol x25519PublicKeySymbol x25519TorsionSymbol)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519
  (decodeU255 isLowOrderX25519 isLowOrderX25519_eq_nat_rec isLowOrderX25519_x25519Pubkey
   leBytesToNat_eq_nat_rec leBytesToNat_x25519Pubkey_lt_p25519 x25519 x25519Pubkey
   x25519Pubkey_out_length x25519_congr_of_decodeU255_mod_eq x25519_dh_comm
   x25519_eq_zero_iff_isLowOrderX25519 x25519_out_length)
open VerifiedLibraries.Common (leBytesToNat p25519)

private theorem dy_leValue_eq_nat_rec :
    ∀ ns : List Nat, DY.X25519.leValue ns = List.rec 0 (fun x _ acc => x + 256 * acc) ns
  | [] => rfl
  | _ :: ns => by simp only [DY.X25519.leValue, dy_leValue_eq_nat_rec ns]

private theorem leValue_map_toNat_eq (bs : HwBytes) :
    DY.X25519.leValue (bs.map BitVec.toNat) = leBytesToNat bs :=
  (dy_leValue_eq_nat_rec (bs.map BitVec.toNat)).trans (leBytesToNat_eq_nat_rec bs).symm

private theorem isLowOrderKey_map_toNat_eq (bs : HwBytes) :
    DY.X25519.isLowOrderKey (bs.map BitVec.toNat) = isLowOrderX25519 bs := by
  unfold DY.X25519.isLowOrderKey DY.X25519.uCoord
  rw [dy_leValue_eq_nat_rec, isLowOrderX25519_eq_nat_rec]
  rfl

/-- Full `ExternContractsHoldCli I` combinator for any `ExternInterpretation` realizing X25519 via
`(x25519Pubkey, x25519)` with `I x25519TorsionSymbol _ = none`. -/
theorem externContractsHoldCli_of_realX25519 (I : ExternInterpretation)
    (hpub : ∀ a : ByteString, I x25519PublicKeySymbol [a] = some (x25519Pubkey a))
    (hagree : ∀ a p : ByteString, I x25519AgreementSymbol [a, p] = some (x25519 a p))
    (htors : ∀ args : List ByteString, I x25519TorsionSymbol args = none)
    (haes_dec : ∀ plaintext key iv : ByteString,
      I aesCbcDecryptSymbol
        [(I aesCbcEncryptSymbol [plaintext, key, iv]).getD [], key, iv] = some plaintext)
    (haes_enc : ∀ ciphertext key iv plaintext : ByteString,
      key.length = 32 → iv.length = 16 →
      I aesCbcDecryptSymbol [ciphertext, key, iv] = some plaintext →
      I aesCbcEncryptSymbol [plaintext, key, iv] = some ciphertext)
    (hhmac : ∀ k d tag : ByteString, I libcruxHmacSymbol [k, d] = some tag → tag.length = 32) :
    ExternContractsHoldCli I := by
  have hts : ∀ p t, torsionShift I p t = p := fun p t => by
    unfold torsionShift
    split
    · rfl
    · rw [htors]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, haes_dec, haes_enc, hhmac⟩, ?_, ?_⟩
  · intro a b; simp only [hpub, hagree, Option.getD_some, x25519_dh_comm]
  · intro a p; simp only [hagree, Option.getD_some, x25519_out_length]
  · intro a; simp only [hpub, Option.getD_some, x25519Pubkey_out_length]
  · intro a b b' hb hb' hu
    simp only [hagree]
    have huc : ∀ {bs : HwBytes}, bs.length = 32 →
        DY.X25519.uCoord (bs.map BitVec.toNat) = decodeU255 bs % p25519 := fun hbs => by
      unfold DY.X25519.uCoord decodeU255
      rw [show DY.X25519.p25519 = p25519 from rfl, leValue_map_toNat_eq,
        List.take_of_length_le (Nat.le_of_eq hbs)]
    rw [huc hb, huc hb'] at hu
    exact congrArg some (x25519_congr_of_decodeU255_mod_eq a hu)
  · intro a p t; rw [hts]
  · intro a b _ hb32
    simp only [hagree, Option.getD_some, isLowOrderKey_map_toNat_eq]
    exact x25519_eq_zero_iff_isLowOrderX25519 a hb32
  · intro a _
    simp only [hpub, Option.getD_some, isLowOrderKey_map_toNat_eq]
    exact isLowOrderX25519_x25519Pubkey a
  · intro s
    rw [hpub s, Option.getD_some, leValue_map_toNat_eq, show DY.X25519.p25519 = p25519 from rfl]
    exact leBytesToNat_x25519Pubkey_lt_p25519 s
  · intro s t k _ hu hne _
    rw [hts] at hu
    exact hne hu

end Symbolic.Proofs.Swarm.WIT.RealX25519Laws
