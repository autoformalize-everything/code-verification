/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Concrete.CryptoPrimitives

/-!
# Equivalence Proofs for Typed `CryptoPrimitives`

Proves symbol-dispatch lemmas for `CryptoPrimitives.toExternInterpretation`, agreement of
`torsionShift`, and bidirectional equivalences between `CryptoPrimitivesLaws` and
`ExternCryptoLawsHold`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.SpecLemmas.MathSpec.CryptoPrimitives

open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal.Refinement (
  CryptoPrimitives CryptoPrimitivesLaws ExternCryptoLawsHold
  x25519AgreementSymbol x25519PublicKeySymbol x25519TorsionSymbol
  sha256CompressSymbol aesCbcEncryptSymbol aesCbcDecryptSymbol
  torsionShift
)
open DY.Libsignal.PQXDH.Refinement (libcruxHmacSymbol)

/-! ## 1. Symbol-Dispatch Lemmas for `toExternInterpretation` -/

@[simp] theorem toExternInterpretation_x25519Agreement (P : CryptoPrimitives)
    (secret point : ByteString) :
    P.toExternInterpretation x25519AgreementSymbol [secret, point] =
      P.x25519Agreement secret point := rfl

@[simp] theorem toExternInterpretation_x25519PublicKey (P : CryptoPrimitives)
    (secret : ByteString) :
    P.toExternInterpretation x25519PublicKeySymbol [secret] = P.x25519PublicKey secret := by
  simp [CryptoPrimitives.toExternInterpretation, x25519PublicKeySymbol, x25519AgreementSymbol]

@[simp] theorem toExternInterpretation_x25519Torsion (P : CryptoPrimitives)
    (point : ByteString) (t : BitVec 8) :
    P.toExternInterpretation x25519TorsionSymbol [point, [t]] = P.x25519TorsionAdd point t := rfl

@[simp] theorem toExternInterpretation_sha256Compress (P : CryptoPrimitives)
    (st blk : ByteString) :
    P.toExternInterpretation sha256CompressSymbol [st, blk] = P.sha256Compress st blk := rfl

@[simp] theorem toExternInterpretation_aesCbcEncrypt (P : CryptoPrimitives)
    (pt key iv : ByteString) :
    P.toExternInterpretation aesCbcEncryptSymbol [pt, key, iv] = P.aesCbcEncrypt pt key iv := rfl

@[simp] theorem toExternInterpretation_aesCbcDecrypt (P : CryptoPrimitives)
    (ct key iv : ByteString) :
    P.toExternInterpretation aesCbcDecryptSymbol [ct, key, iv] = P.aesCbcDecrypt ct key iv := rfl

@[simp] theorem toExternInterpretation_hmacSha256 (P : CryptoPrimitives)
    (key data : ByteString) :
    P.toExternInterpretation libcruxHmacSymbol [key, data] = P.hmacSha256 key data := rfl

@[simp] theorem torsionShift_toExternInterpretation (P : CryptoPrimitives)
    (point : ByteString) (t : Fin 8) :
    torsionShift P.toExternInterpretation point t = P.torsionShift point t := by
  unfold torsionShift CryptoPrimitives.torsionShift
  rw [toExternInterpretation_x25519Torsion]
  by_cases h : t = 0 ∨ point.length ≠ 32
  · simp [h]
  · simp only [h, ↓reduceIte]
    cases P.x25519TorsionAdd point (BitVec.ofNat 8 t.val) with
    | none => rfl
    | some q => by_cases hq : q.length = 32 <;> simp [hq]

/-! ## 2. Exact Bidirectional Equivalence with `ExternCryptoLawsHold` -/

/-- `CryptoPrimitivesLaws P` holds if and only if `ExternCryptoLawsHold P.toExternInterpretation`. -/
theorem cryptoPrimitivesLaws_iff_externCryptoLawsHold (P : CryptoPrimitives) :
    CryptoPrimitivesLaws P ↔ ExternCryptoLawsHold P.toExternInterpretation := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ <;>
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6, by simpa using h7, by simpa using h8,
      by simpa using h9, by simpa using h10⟩

/-- Round-trip projection: `ofExternInterpretation interp` satisfies `CryptoPrimitivesLaws` if and
only if `interp` satisfies `ExternCryptoLawsHold`. -/
theorem ofExternInterpretation_laws_iff (interp : ExternInterpretation) :
    CryptoPrimitivesLaws (CryptoPrimitives.ofExternInterpretation interp) ↔
      ExternCryptoLawsHold interp :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

end Symbolic.Proofs.SpecLemmas.MathSpec.CryptoPrimitives
