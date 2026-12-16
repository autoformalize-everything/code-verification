/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbcDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDecDefs
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.EtM

/-!
# AEAD / CBC / EtM Proof Lemmas Interface

**Checked by Lean.** Untrusted public specification interface exposing the AES-256-CBC decryption
correctness lemmas (`LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec`) and Encrypt-then-MAC
probabilistic simulation lemmas (`LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.EtM`).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open CryptoGames.CBC (AesKey Block Plain cbcEncrypt cbcDecryptBlocks cbcDecRaw
  chunks16 pkcs7Unpad pkcs7Bytes pkcs7Blocks blockToBytesLE bytesToBlock)

namespace LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc

/-! ## AES-256-CBC Correctness Lemmas -/

/-- `bytesToBlock` inverts `blockToBytesLE`. -/
theorem bytesToBlock_blockToBytesLE (b : Block) : bytesToBlock (blockToBytesLE b) = b :=
  CryptoGames.CBC.bytesToBlock_blockToBytesLE b

theorem bytesToBlock_16_eq
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    bytesToBlock [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =
      b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++
      b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 :=
  CryptoGames.CBC.bytesToBlock_16_eq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15

/-- `blockToBytesLE` inverts `bytesToBlock` on 16-byte lists. -/
theorem blockToBytesLE_bytesToBlock (bs : List (BitVec 8)) (h : bs.length = 16) :
    blockToBytesLE (bytesToBlock bs) = bs :=
  CryptoGames.CBC.blockToBytesLE_bytesToBlock bs h

/-- Splitting the LE bytes of blocks back into blocks gives the blocks. -/
theorem chunks16_flatMap (cs : List Block) : chunks16 (cs.flatMap blockToBytesLE) = cs :=
  CryptoGames.CBC.chunks16_flatMap cs

/-- The bytes of the PKCS#7 blocks are the padded bytes. -/
theorem flatMap_pkcs7Blocks {ℓ : ℕ} (m : Plain ℓ) :
    (pkcs7Blocks m).toList.flatMap blockToBytesLE = pkcs7Bytes m :=
  CryptoGames.CBC.flatMap_pkcs7Blocks m

/-- CBC decryption inverts CBC encryption when `g` inverts `f`. -/
theorem cbcDecryptBlocks_cbcEncrypt {f g : Block → Block} (hfg : ∀ x, g (f x) = x)
    (prev : Block) {n : ℕ} (P : List.Vector Block n) :
    cbcDecryptBlocks g prev (cbcEncrypt f prev P).toList = P.toList :=
  CryptoGames.CBC.cbcDecryptBlocks_cbcEncrypt hfg prev P

/-- Strict PKCS#7 unpadding inverts PKCS#7 padding. -/
theorem pkcs7Unpad_pkcs7Bytes {ℓ : ℕ} (m : Plain ℓ) : pkcs7Unpad (pkcs7Bytes m) = some m.toList :=
  CryptoGames.CBC.pkcs7Unpad_pkcs7Bytes m

/-- If `D k` inverts `E k`, `cbcDecRaw` recovers `m` from the CBC-PKCS#7 encryption of `m`. -/
theorem cbcDecRaw_correct {E D : AesKey → Block → Block} (hD : ∀ k x, D k (E k x) = x)
    (k : AesKey) (iv : Block) {ℓ : ℕ} (m : Plain ℓ) :
    cbcDecRaw D k iv ((cbcEncrypt (E k) iv (pkcs7Blocks m)).toList.flatMap blockToBytesLE) =
      some m.toList :=
  CryptoGames.CBC.cbcDecRaw_correct hD k iv m

/-! ## Encrypt-then-MAC Simulation & Measure Lemmas -/

/-- A stateful simulation is preserved by a state map `F` under an invariant `I`. -/
theorem run_map {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (F : σ₂ → σ₁) (I : σ₂ → Prop)
    (hstep : ∀ t s, I s → (impl₁ t).run (F s) = Prod.map id F <$> (impl₂ t).run s ∧
      ∀ z ∈ support ((impl₂ t).run s), I z.2)
    {α : Type} (oa : OracleComp spec α) :
    ∀ s, I s → (simulateQ impl₁ oa).run (F s) = Prod.map id F <$> (simulateQ impl₂ oa).run s :=
  CryptoGames.AEADScheme.EtMProof.run_map impl₁ impl₂ F I hstep oa

theorem const_true_eq_one {α : Type} (mx : ProbComp α) :
    𝒟[mx >>= fun _ => (pure true : ProbComp Bool)] {true} = 1 :=
  CryptoGames.AEADScheme.EtMProof.const_true_eq_one mx

theorem apply_le_one {α : Type} [MeasurableSpace α] (mx : ProbComp α) (E : Set α) :
    𝒟[mx] E ≤ 1 :=
  CryptoGames.AEADScheme.EtMProof.apply_le_one mx E

/-- Union bound for a flag raised before a continuation. -/
theorem union_step {α : Type} (mx : ProbComp α) (a : α → Bool) (g : α → ProbComp Bool) :
    𝒟[mx >>= fun x => (a x || ·) <$> g x] {true} ≤
      𝒟[mx >>= fun x => pure (a x)] {true} + 𝒟[mx >>= g] {true} :=
  CryptoGames.AEADScheme.EtMProof.union_step mx a g

theorem bind_le_of_support {α β : Type} [MeasurableSpace β] (mx : ProbComp α)
    (f : α → ProbComp β) {E : Set β} (hE : MeasurableSet E) {r : ℝ≥0∞}
    (h : ∀ a ∈ support mx, 𝒟[f a] E ≤ r) : 𝒟[mx >>= f] E ≤ r :=
  CryptoGames.AEADScheme.EtMProof.bind_le_of_support mx f hE h

end LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc
