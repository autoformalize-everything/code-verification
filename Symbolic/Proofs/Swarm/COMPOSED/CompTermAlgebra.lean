/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
import DY.ALaCarte.Basic
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import Init.Data.String
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Specifications.Model.EquationalTheory.Kem

/-!
# Composed Term Algebra and Key-Schedule Domain Separation

Proves constructor injectivity, destructor characterizations, KDF domain separation across
PQXDH and Triple Ratchet labels, and Diffie-Hellman agreement inversion on
`DY.Libsignal.Composed.Bytes`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompTermAlgebra

open DY DY.Comparse DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed

/-! ## Concat, Literal, and Serialization Injectivity -/

theorem concat_inj {a₁ b₁ a₂ b₂ : Bytes} (h : Concat.concat a₁ b₁ = Concat.concat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have := DY.BytesView.pack_inj.mp h; cases this; exact ⟨rfl, rfl⟩

theorem litByte_inj {b₁ b₂ : UInt8} (h : litByte b₁ = litByte b₂) : b₁ = b₂ := by
  have hm := congrArg bytesToLiteral h
  simp only [litByte, bytesToLiteral_literalToBytes, Option.some.injEq] at hm
  have hd : (#[b₁] : Array UInt8)[0]? = (#[b₂] : Array UInt8)[0]? := congrArg (fun a : ByteArray => a.data[0]?) hm
  simpa using hd

theorem encodeEC_inj {pk₁ pk₂ : Bytes} (h : encodeEC pk₁ = encodeEC pk₂) : pk₁ = pk₂ := (concat_inj h).2
theorem encodeKEM_inj {pk₁ pk₂ : Bytes} (h : encodeKEM pk₁ = encodeKEM pk₂) : pk₁ = pk₂ := (concat_inj h).2

theorem encodeEC_ne_encodeKEM (pk₁ pk₂ : Bytes) : encodeEC pk₁ ≠ encodeKEM pk₂ := fun h => by
  have hb := litByte_inj (concat_inj h).1; revert hb; decide

/-! ## KDF Extract, HKDF Blocks, and PQXDH KDF -/

theorem kdfExtract_inj {s₁ m₁ s₂ m₂ : Bytes} (h : kdfExtract s₁ m₁ = kdfExtract s₂ m₂) :
    s₁ = s₂ ∧ m₁ = m₂ := by
  have := DY.BytesView.pack_inj.mp h; cases this; exact ⟨rfl, rfl⟩

theorem hmac_inj {k₁ m₁ k₂ m₂ : Bytes} (h : hmac k₁ m₁ = hmac k₂ m₂) : k₁ = k₂ ∧ m₁ = m₂ :=
  kdfExtract_inj h

theorem hkdfBlock1_inj {p₁ i₁ p₂ i₂ : Bytes} (h : hkdfBlock1 p₁ i₁ = hkdfBlock1 p₂ i₂) :
    p₁ = p₂ ∧ i₁ = i₂ :=
  let ⟨hp, hi⟩ := hmac_inj h; ⟨hp, (concat_inj hi).1⟩

theorem hkdfBlock2_inj {p₁ i₁ p₂ i₂ : Bytes} (h : hkdfBlock2 p₁ i₁ = hkdfBlock2 p₂ i₂) :
    p₁ = p₂ ∧ i₁ = i₂ :=
  let ⟨hp, hi⟩ := hmac_inj h; ⟨hp, (concat_inj (concat_inj hi).2).1⟩

private theorem litByte_ne_concat (b : UInt8) (x y : Bytes) : litByte b ≠ Concat.concat x y := fun h =>
  DY.BytesView.pack_ne_pack_of_proj_none h

theorem hkdfBlock1_ne_hkdfBlock2 (p₁ i₁ p₂ i₂ : Bytes) : hkdfBlock1 p₁ i₁ ≠ hkdfBlock2 p₂ i₂ := fun h =>
  litByte_ne_concat _ _ _ (concat_inj (hmac_inj h).2).2

theorem hkdfBlock1_ne_hkdfBlock3 (p₁ i₁ p₂ i₂ : Bytes) : hkdfBlock1 p₁ i₁ ≠ hkdfBlock3 p₂ i₂ := fun h =>
  litByte_ne_concat _ _ _ (concat_inj (hmac_inj h).2).2

theorem hkdfBlock2_ne_hkdfBlock3 (p₁ i₁ p₂ i₂ : Bytes) : hkdfBlock2 p₁ i₁ ≠ hkdfBlock3 p₂ i₂ := fun h => by
  have hb := litByte_inj (concat_inj (concat_inj (hmac_inj h).2).2).2; revert hb; decide

theorem pqxdhKdf_rk_inj {ikm₁ ikm₂ : Bytes} (h : (pqxdhKdf ikm₁).rk = (pqxdhKdf ikm₂).rk) : ikm₁ = ikm₂ :=
  (hmac_inj (hkdfBlock1_inj h).1).2

theorem pqxdhKdf_ck_inj {ikm₁ ikm₂ : Bytes} (h : (pqxdhKdf ikm₁).ck = (pqxdhKdf ikm₂).ck) : ikm₁ = ikm₂ :=
  (hmac_inj (hkdfBlock2_inj h).1).2

/-! ## Ratchet Key-Schedule Injectivity and Domain Separation -/

private theorem lit_ne_lit {s₁ s₂ : String} (hne : s₁.toList ≠ s₂.toList) : (lit s₁ : Bytes) ≠ lit s₂ := fun h => by
  have hm := congrArg bytesToLiteral h
  simp only [lit, bytesToLiteral_literalToBytes, Option.some.injEq,
    String.toUTF8_eq_toByteArray, String.toByteArray_inj] at hm
  exact hne (congrArg String.toList hm)

theorem pqxdhLabel_ne_whisperRatchet : (pqxdhLabel : Bytes) ≠ lit "WhisperRatchet" :=
  lit_ne_lit (by decide)

theorem pqxdhLabel_ne_whisperMessageKeys : (pqxdhLabel : Bytes) ≠ lit "WhisperMessageKeys" :=
  lit_ne_lit (by decide)

theorem lit_whisperRatchet_ne_whisperMessageKeys : (lit "WhisperRatchet" : Bytes) ≠ lit "WhisperMessageKeys" :=
  lit_ne_lit (by decide)

theorem kdfRk_fst_inj {rk₁ dh₁ rk₂ dh₂ : Bytes} (h : (kdfRk rk₁ dh₁).1 = (kdfRk rk₂ dh₂).1) :
    rk₁ = rk₂ ∧ dh₁ = dh₂ := hmac_inj (hkdfBlock1_inj h).1

theorem kdfRk_snd_inj {rk₁ dh₁ rk₂ dh₂ : Bytes} (h : (kdfRk rk₁ dh₁).2 = (kdfRk rk₂ dh₂).2) :
    rk₁ = rk₂ ∧ dh₁ = dh₂ := hmac_inj (hkdfBlock2_inj h).1

theorem createChain_fst_inj {rk₁ pk₁ sk₁ rk₂ pk₂ sk₂ : Bytes}
    (h : (createChain rk₁ pk₁ sk₁).1 = (createChain rk₂ pk₂ sk₂).1) :
    rk₁ = rk₂ ∧ agree pk₁ sk₁ = agree pk₂ sk₂ := kdfRk_fst_inj h

theorem createChain_snd_inj {rk₁ pk₁ sk₁ rk₂ pk₂ sk₂ : Bytes}
    (h : (createChain rk₁ pk₁ sk₁).2 = (createChain rk₂ pk₂ sk₂).2) :
    rk₁ = rk₂ ∧ agree pk₁ sk₁ = agree pk₂ sk₂ := kdfRk_snd_inj h

theorem pqxdhKdf_rk_ne_createChain_fst (ikm rk pk sk : Bytes) : (pqxdhKdf ikm).rk ≠ (createChain rk pk sk).1 :=
  fun h => pqxdhLabel_ne_whisperRatchet (hkdfBlock1_inj h).2

theorem pqxdhKdf_ck_ne_createChain_snd (ikm rk pk sk : Bytes) : (pqxdhKdf ikm).ck ≠ (createChain rk pk sk).2 :=
  fun h => pqxdhLabel_ne_whisperRatchet (hkdfBlock2_inj h).2

theorem kdfCk_fst_inj {ck₁ ck₂ : Bytes} (h : (kdfCk ck₁).1 = (kdfCk ck₂).1) : ck₁ = ck₂ := (hmac_inj h).1
theorem kdfCk_snd_inj {ck₁ ck₂ : Bytes} (h : (kdfCk ck₁).2 = (kdfCk ck₂).2) : ck₁ = ck₂ := (hmac_inj h).1

theorem kdfCk_fst_ne_snd (ck₁ ck₂ : Bytes) : (kdfCk ck₁).1 ≠ (kdfCk ck₂).2 := fun h => by
  have hm := litByte_inj (hmac_inj h).2; revert hm; decide

private theorem hmac_concat_ne_litByte (p x y ck : Bytes) (b : UInt8) :
    hmac p (Concat.concat x y) ≠ hmac ck (litByte b) := fun h =>
  litByte_ne_concat b x y (hmac_inj h).2.symm

theorem hkdfBlock1_ne_kdfCk_fst (p i ck : Bytes) : hkdfBlock1 p i ≠ (kdfCk ck).1 :=
  hmac_concat_ne_litByte _ _ _ _ _
theorem hkdfBlock1_ne_kdfCk_snd (p i ck : Bytes) : hkdfBlock1 p i ≠ (kdfCk ck).2 :=
  hmac_concat_ne_litByte _ _ _ _ _
theorem hkdfBlock2_ne_kdfCk_fst (p i ck : Bytes) : hkdfBlock2 p i ≠ (kdfCk ck).1 :=
  hmac_concat_ne_litByte _ _ _ _ _
theorem hkdfBlock2_ne_kdfCk_snd (p i ck : Bytes) : hkdfBlock2 p i ≠ (kdfCk ck).2 :=
  hmac_concat_ne_litByte _ _ _ _ _
theorem hkdfBlock3_ne_kdfCk_fst (p i ck : Bytes) : hkdfBlock3 p i ≠ (kdfCk ck).1 :=
  hmac_concat_ne_litByte _ _ _ _ _
theorem hkdfBlock3_ne_kdfCk_snd (p i ck : Bytes) : hkdfBlock3 p i ≠ (kdfCk ck).2 :=
  hmac_concat_ne_litByte _ _ _ _ _

theorem createChain_snd_ne_kdfCk_fst (rk pk sk ck : Bytes) : (createChain rk pk sk).2 ≠ (kdfCk ck).1 :=
  hkdfBlock2_ne_kdfCk_fst _ _ _

theorem pqxdhKdf_ck_ne_kdfCk_fst (ikm ck : Bytes) : (pqxdhKdf ikm).ck ≠ (kdfCk ck).1 :=
  hkdfBlock2_ne_kdfCk_fst _ _ _

theorem chainKeyAt_add (ck : Bytes) : ∀ m n : Nat, chainKeyAt ck (m + n) = chainKeyAt (chainKeyAt ck m) n
  | 0, n => by simp [chainKeyAt]
  | m + 1, n => by rw [Nat.add_right_comm, Nat.add_assoc]; exact chainKeyAt_add (kdfCk ck).1 m n

theorem chainKeyAt_succ_eq_kdfCk_fst (ck : Bytes) (n : Nat) :
    chainKeyAt ck (n + 1) = (kdfCk (chainKeyAt ck n)).1 := by
  rw [chainKeyAt_add ck n 1]; rfl

theorem chainKeyAt_createChain_snd_inj {rk₁ pk₁ sk₁ rk₂ pk₂ sk₂ : Bytes} : ∀ {n₁ n₂ : Nat},
    chainKeyAt (createChain rk₁ pk₁ sk₁).2 n₁ = chainKeyAt (createChain rk₂ pk₂ sk₂).2 n₂ →
    (createChain rk₁ pk₁ sk₁).2 = (createChain rk₂ pk₂ sk₂).2 ∧ n₁ = n₂
  | 0, 0, h => ⟨h, rfl⟩
  | 0, _ + 1, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact (createChain_snd_ne_kdfCk_fst _ _ _ _ h).elim
  | _ + 1, 0, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact (createChain_snd_ne_kdfCk_fst _ _ _ _ h.symm).elim
  | _ + 1, _ + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst, chainKeyAt_succ_eq_kdfCk_fst] at h
    obtain ⟨hck, rfl⟩ := chainKeyAt_createChain_snd_inj (kdfCk_fst_inj h); exact ⟨hck, rfl⟩

theorem chainKeyAt_createChain_snd_ne_chainKeyAt_pqxdhKdf_ck (rk pk sk ikm : Bytes) : ∀ (n₁ n₂ : Nat),
    chainKeyAt (createChain rk pk sk).2 n₁ ≠ chainKeyAt (pqxdhKdf ikm).ck n₂
  | 0, 0, h => pqxdhKdf_ck_ne_createChain_snd ikm rk pk sk h.symm
  | 0, _ + 1, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact createChain_snd_ne_kdfCk_fst _ _ _ _ h
  | _ + 1, 0, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact pqxdhKdf_ck_ne_kdfCk_fst _ _ h.symm
  | n₁ + 1, n₂ + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst, chainKeyAt_succ_eq_kdfCk_fst] at h
    exact chainKeyAt_createChain_snd_ne_chainKeyAt_pqxdhKdf_ck rk pk sk ikm n₁ n₂ (kdfCk_fst_inj h)

theorem trMsgKeys_macKey_inj {s₁ k₁ s₂ k₂ : Bytes}
    (h : (trMsgKeys s₁ k₁).macKey = (trMsgKeys s₂ k₂).macKey) : s₁ = s₂ ∧ k₁ = k₂ :=
  hmac_inj (hkdfBlock2_inj h).1

/-! ## Post-Quantum KEM Lemmas -/

theorem kemPk_inj {sk₁ sk₂ : Bytes} (h : kemPk sk₁ = kemPk sk₂) : sk₁ = sk₂ := by
  have := DY.BytesView.pack_inj.mp h; cases this; rfl

theorem kemRejKey_inj {sk₁ ct₁ sk₂ ct₂ : Bytes} :
    kemRejKey sk₁ ct₁ = kemRejKey sk₂ ct₂ ↔ sk₁ = sk₂ ∧ ct₁ = ct₂ :=
  ⟨fun h => by have := DY.BytesView.pack_inj.mp h; cases this; exact ⟨rfl, rfl⟩,
   fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩

theorem kemEncap_snd_inj {pk₁ e₁ pk₂ e₂ : Bytes}
    (h : (kemEncap pk₁ e₁).2 = (kemEncap pk₂ e₂).2) : pk₁ = pk₂ ∧ e₁ = e₂ := by
  have := DY.BytesView.pack_inj.mp h; cases this; exact ⟨rfl, rfl⟩

theorem kemDecap_kemEncap (sk e : Bytes) :
    kemDecap sk (kemEncap (kemPk sk) e).1 = some (kemEncap (kemPk sk) e).2 := by
  simp only [kemDecap, CanPQKem.kemDecap, kemEncap, CanPQKem.kemEncap, kemPk, CanPQKem.kemPk,
    BytesView.view_pack, ↓reduceIte]

/-- `kemDecap sk ct = some ss` holds iff `ct` and `ss` arise from `kemEncap (kemPk sk) e`. -/
theorem kemDecap_eq_some_iff {sk ct ss : Bytes} : kemDecap sk ct = some ss ↔
    ∃ e, ct = (kemEncap (kemPk sk) e).1 ∧ ss = (kemEncap (kemPk sk) e).2 := by
  refine ⟨fun h => ?_, fun ⟨e, h1, h2⟩ => by subst h1 h2; exact kemDecap_kemEncap sk e⟩
  dsimp only [kemDecap, CanPQKem.kemDecap] at h
  have hct_pack := Bytes.pack_view? PQKem.Encap.SubF ct
  rcases hct : ct.view? PQKem.Encap.SubF with _ | ⟨pk, e⟩
  · rw [hct] at h; cases h
  · rw [hct] at h hct_pack; dsimp only at h
    have hpk_pack := Bytes.pack_view? PQKem.Pk.SubF pk
    rcases hpk : pk.view? PQKem.Pk.SubF with _ | ⟨sk'⟩
    · rw [hpk] at h; cases h
    · rw [hpk] at h hpk_pack; dsimp only at h
      split at h
      · rename_i hsk; subst hsk; injection h with hss
        exact ⟨e, by rw [← hct_pack, ← hpk_pack]; rfl, by rw [← hss, ← hpk_pack]; rfl⟩
      · cases h

theorem kemPkInvert_kemPk (sk : Bytes) : invertKemPublicKey (kemPk sk) = some sk := by
  simp only [invertKemPublicKey, kemPk, CanPQKem.kemPk, BytesView.view_pack]

theorem kemPkInvert_eq_some_iff {pk sk : Bytes} : invertKemPublicKey pk = some sk ↔ pk = kemPk sk := by
  refine ⟨fun h => ?_, fun h => by subst h; exact kemPkInvert_kemPk sk⟩
  dsimp only [invertKemPublicKey] at h
  have hpack := Bytes.pack_view? PQKem.Pk.SubF pk
  rcases hpk : pk.view? PQKem.Pk.SubF with _ | ⟨sk'⟩
  · rw [hpk] at h; cases h
  · rw [hpk] at h hpack; injection h with hsk; subst hsk; exact hpack.symm

section ViewConcatKem
unseal Bytes

theorem view_concat_kemEncap_snd (pk e : Bytes) : (kemEncap pk e).2.view? Concat.Concat.SubF = none :=
  DY.BytesView.view?_pack_eq_none Concat.Concat.SubF ({ pk := pk, entropy := e } : PQKem.SharedSecret.SubF Bytes)

theorem view_concat_kemRejKey (sk ct : Bytes) : (kemRejKey sk ct).view? Concat.Concat.SubF = none :=
  DY.BytesView.view?_pack_eq_none Concat.Concat.SubF ({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes)

theorem kemRejKey_ne_sharedSecret_pack (sk ct : Bytes) (ss : PQKem.SharedSecret.SubF Bytes) :
    kemRejKey sk ct ≠ ss.pack := fun h => by
  have hv := congrArg (fun b : Bytes => b.view? PQKem.RejKey.SubF) h
  rw [show ss.pack.view? PQKem.RejKey.SubF = none from DY.BytesView.view?_pack_eq_none _ ss] at hv
  simp only [kemRejKey, CanPQKem.kemRejKey, BytesView.view_pack] at hv; cases hv

end ViewConcatKem

theorem kemRejKey_ne_kemEncap_snd (sk ct pk e : Bytes) : kemRejKey sk ct ≠ (kemEncap pk e).2 :=
  kemRejKey_ne_sharedSecret_pack sk ct { pk := pk, entropy := e }

theorem view_concat_bobKemShare (pqsk ct : Bytes) :
    ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct)).view? Concat.Concat.SubF = none := by
  rcases hdec : errToOption (kemDecap pqsk ct) with _ | ss
  · exact view_concat_kemRejKey pqsk ct
  · obtain ⟨e, _, rfl⟩ := kemDecap_eq_some_iff.mp hdec; exact view_concat_kemEncap_snd (kemPk pqsk) e

/-! ## PQXDH Input Keying Material Injectivity -/

theorem pqxdhIkm_inj_parts {dh1 dh2 dh3 : Bytes} {dh4 : Option Bytes} {ss : Bytes}
    {dh1' dh2' dh3' : Bytes} {dh4' : Option Bytes} {ss' : Bytes}
    (h : pqxdhIkm dh1 dh2 dh3 dh4 ss = pqxdhIkm dh1' dh2' dh3' dh4' ss') :
    dh1 = dh1' ∧ dh2 = dh2' ∧ dh3 = dh3' ∧
      (match dh4 with | some d => Concat.concat d ss | none => ss) =
      (match dh4' with | some d' => Concat.concat d' ss' | none => ss') := by
  unfold pqxdhIkm at h
  obtain ⟨_, h1⟩ := concat_inj h; obtain ⟨h1', h2⟩ := concat_inj h1
  obtain ⟨h2', h3⟩ := concat_inj h2; obtain ⟨h3', ht⟩ := concat_inj h3
  exact ⟨h1', h2', h3', by cases dh4 <;> cases dh4' <;> exact ht⟩

/-- `pqxdhIkm` is injective in all five inputs whenever `ss` and `ss'` are not `Concat` terms. -/
theorem pqxdhIkm_inj {dh1 dh2 dh3 : Bytes} {dh4 : Option Bytes} {ss : Bytes}
    {dh1' dh2' dh3' : Bytes} {dh4' : Option Bytes} {ss' : Bytes} (hss : ss.view? Concat.Concat.SubF = none)
    (hss' : ss'.view? Concat.Concat.SubF = none)
    (h : pqxdhIkm dh1 dh2 dh3 dh4 ss = pqxdhIkm dh1' dh2' dh3' dh4' ss') :
    dh1 = dh1' ∧ dh2 = dh2' ∧ dh3 = dh3' ∧ dh4 = dh4' ∧ ss = ss' := by
  obtain ⟨rfl, rfl, rfl, ht⟩ := pqxdhIkm_inj_parts h
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases dh4 <;> cases dh4' <;> dsimp only at ht
  · exact ⟨rfl, ht⟩
  · have hv := congrArg (fun b : Bytes => b.view? Concat.Concat.SubF) ht
    simp only [Concat.concat, Concat.CanConcat.concat, BytesView.view_pack, hss] at hv; cases hv
  · have hv := congrArg (fun b : Bytes => b.view? Concat.Concat.SubF) ht
    simp only [Concat.concat, Concat.CanConcat.concat, BytesView.view_pack, hss'] at hv; cases hv
  · obtain ⟨rfl, rfl⟩ := concat_inj ht; exact ⟨rfl, rfl⟩

theorem pqxdhIkm_inj_kem {dh1 dh2 dh3 : Bytes} {dh4 : Option Bytes} {pk e : Bytes}
    {dh1' dh2' dh3' : Bytes} {dh4' : Option Bytes} {pk' e' : Bytes}
    (h : pqxdhIkm dh1 dh2 dh3 dh4 (kemEncap pk e).2 = pqxdhIkm dh1' dh2' dh3' dh4' (kemEncap pk' e').2) :
    dh1 = dh1' ∧ dh2 = dh2' ∧ dh3 = dh3' ∧ dh4 = dh4' ∧ pk = pk' ∧ e = e' := by
  obtain ⟨rfl, rfl, rfl, rfl, hss⟩ := pqxdhIkm_inj (view_concat_kemEncap_snd pk e) (view_concat_kemEncap_snd pk' e') h
  obtain ⟨rfl, rfl⟩ := kemEncap_snd_inj hss; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Diffie-Hellman, X25519, and Signature Lemmas -/

theorem dhPk_inj {sk₁ sk₂ : Bytes} (h : dhPk sk₁ = dhPk sk₂) : sk₁ = sk₂ := by
  have := DY.BytesView.pack_inj.mp h; cases this; rfl

section ViewVariantDhPk
unseal Bytes

theorem view_variant_dhPk (sk : Bytes) : (dhPk sk).view? X25519.Variant.SubF = none :=
  DY.BytesView.view?_pack_eq_none X25519.Variant.SubF ({ sk := sk } : DiffieHellman.DhPk.SubF Bytes)

end ViewVariantDhPk

@[simp] theorem x25519Key_dhPk (sk : Bytes) : X25519.normalizeX25519Key (dhPk sk) = dhPk sk := by
  unfold X25519.normalizeX25519Key; rw [view_variant_dhPk]

theorem x25519Key_of_isCanonicalKey {pk : Bytes} (h : isCanonicalKey pk = true) :
    X25519.normalizeX25519Key pk = pk := by
  unfold isCanonicalKey at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  unfold X25519.normalizeX25519Key; rw [h.1]

theorem agree_of_sameDHKey {pk₁ pk₂ : Bytes} (h : SameDHKey pk₁ pk₂) (sk : Bytes) :
    agree pk₁ sk = agree pk₂ sk := by unfold SameDHKey at h; simp only [agree, h]

theorem agree_comm (a b : Bytes) : agree (dhPk a) b = agree (dhPk b) a := by
  simp only [agree, x25519Key_dhPk, DiffieHellman.dh_commutes]

@[simp] theorem sameOPK_some_some {a b : Bytes} : SameOPK (some a) (some b) ↔ SameDHKey a b := by
  simp [SameOPK, SameDHKey]

/-- Inversion of `dh pk sk = dh (dhPk a) b`. -/
theorem dh_eq_dh_dhPk_cases {pk sk a b : Bytes} (h : dh pk sk = dh (dhPk a) b) :
    (pk = dhPk a ∧ sk = b) ∨ (pk = dhPk b ∧ sk = a) := by
  have hview := congrArg (fun x : Bytes => x.view? DiffieHellman.Dh.SubF) h
  dsimp only [dh, CanDH.dh, dhPk, CanDH.dhPk] at hview; simp only [BytesView.view_pack] at hview
  have hpack := Bytes.pack_view? DiffieHellman.DhPk.SubF pk
  rcases hpk : pk.view? DiffieHellman.DhPk.SubF with _ | ⟨⟨sk2⟩⟩ <;> rw [hpk] at hview hpack <;> dsimp only at hview
  · split at hview <;>
    · simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hview
      rcases hview with ⟨rfl, rfl⟩; first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  · have hpk_eq : pk = dhPk sk2 := hpack.symm; subst hpk_eq
    split at hview <;> split at hview <;>
    · simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hview
      rcases hview with ⟨h1, h2⟩
      first | exact .inl ⟨h1, h2⟩ | exact .inr ⟨h1, h2⟩
            | (obtain rfl := dhPk_inj h1; subst h2; exact .inl ⟨rfl, rfl⟩)
            | (obtain rfl := dhPk_inj h1; subst h2; exact .inr ⟨rfl, rfl⟩)

/-- If `dh pk₁ sk₁ = dh pk₂ sk₂` and `sk₁ ≠ sk₂`, then `pk₁ = dhPk sk₂` and `pk₂ = dhPk sk₁`. -/
theorem dh_eq_of_sk_ne {pk₁ sk₁ pk₂ sk₂ : Bytes} (hne : sk₁ ≠ sk₂) (h : dh pk₁ sk₁ = dh pk₂ sk₂) :
    pk₁ = dhPk sk₂ ∧ pk₂ = dhPk sk₁ := by
  have hpack₂ := Bytes.pack_view? DiffieHellman.DhPk.SubF pk₂
  rcases hpk₂ : pk₂.view? DiffieHellman.DhPk.SubF with _ | ⟨⟨a⟩⟩
  · have hpack₁ := Bytes.pack_view? DiffieHellman.DhPk.SubF pk₁
    rcases hpk₁ : pk₁.view? DiffieHellman.DhPk.SubF with _ | ⟨⟨b⟩⟩
    · have hview := congrArg (fun x : Bytes => x.view? DiffieHellman.Dh.SubF) h
      dsimp only [dh, CanDH.dh] at hview; rw [hpk₁, hpk₂] at hview
      simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hview
      exact (hne hview.2).elim
    · rw [hpk₁] at hpack₁; have hpk₁_eq : pk₁ = dhPk b := hpack₁.symm; subst hpk₁_eq
      rcases dh_eq_dh_dhPk_cases h.symm with ⟨_, hsk⟩ | ⟨hpk₂_eq, _⟩
      · exact (hne hsk.symm).elim
      · rw [hpk₂_eq] at hpk₂; simp only [dhPk, CanDH.dhPk, BytesView.view_pack] at hpk₂; cases hpk₂
  · rw [hpk₂] at hpack₂; have hpk₂_eq : pk₂ = dhPk a := hpack₂.symm; subst hpk₂_eq
    rcases dh_eq_dh_dhPk_cases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hne rfl).elim
    · exact ⟨rfl, rfl⟩

theorem agree_eq_agree_dhPk_cases {pk sk a b : Bytes} (h : agree pk sk = agree (dhPk a) b) :
    (SameDHKey pk (dhPk a) ∧ sk = b) ∨ (SameDHKey pk (dhPk b) ∧ sk = a) := by
  unfold agree at h; rw [x25519Key_dhPk] at h
  rcases dh_eq_dh_dhPk_cases h with ⟨hpk, rfl⟩ | ⟨hpk, rfl⟩
  · exact .inl ⟨hpk.trans (x25519Key_dhPk a).symm, rfl⟩
  · exact .inr ⟨hpk.trans (x25519Key_dhPk b).symm, rfl⟩

/-- If `agree pk₁ sk₁ = agree pk₂ sk₂` and `sk₁ ≠ sk₂`, then `SameDHKey pk₁ (dhPk sk₂)` and
`SameDHKey pk₂ (dhPk sk₁)`. -/
theorem agree_eq_of_sk_ne {pk₁ sk₁ pk₂ sk₂ : Bytes} (hne : sk₁ ≠ sk₂) (h : agree pk₁ sk₁ = agree pk₂ sk₂) :
    SameDHKey pk₁ (dhPk sk₂) ∧ SameDHKey pk₂ (dhPk sk₁) := by
  unfold agree at h; obtain ⟨h1, h2⟩ := dh_eq_of_sk_ne hne h
  unfold SameDHKey; rw [x25519Key_dhPk, x25519Key_dhPk]; exact ⟨h1, h2⟩

theorem sameDHKey_of_agree_eq {ek spk spkPk' : Bytes} (h : agree (dhPk ek) spk = agree spkPk' ek) :
    SameDHKey (dhPk spk) spkPk' := by
  rw [agree_comm ek spk] at h
  rcases agree_eq_agree_dhPk_cases h.symm with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> exact h1.symm

theorem sameDHKey_of_agree_right_eq {ek ek' spk : Bytes} (h : agree ek spk = agree (dhPk ek') spk) :
    SameDHKey ek (dhPk ek') := by
  rcases agree_eq_agree_dhPk_cases h with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> exact h1

theorem sameOPK_of_map_agree_eq {ek : Bytes} {opk opkPk' : Option Bytes}
    (h : opk.map (agree (dhPk ek) ·) = opkPk'.map (agree · ek)) :
    SameOPK (opk.map dhPk) opkPk' := by
  cases opk <;> cases opkPk'
  · rfl
  · cases h
  · cases h
  · dsimp only [Option.map] at h; injection h with hagree
    exact sameOPK_some_some.mpr (sameDHKey_of_agree_eq hagree)

theorem sameDHKey_of_agree_eq_uncond {ek spk spkPk' : Bytes} (h : agree (dhPk ek) spk = agree spkPk' ek) :
    SameDHKey (dhPk spk) spkPk' := sameDHKey_of_agree_eq h

theorem sameOPK_of_map_agree_eq_uncond {ek : Bytes} {opk opkPk' : Option Bytes}
    (h : opk.map (agree (dhPk ek) ·) = opkPk'.map (agree · ek)) :
    SameOPK (opk.map dhPk) opkPk' := sameOPK_of_map_agree_eq h

theorem consumeMessageKey_seed_eq {rk pk : Bytes} {rcIdx : Nat} {counter : UInt32}
    {seed : Bytes} {c' : RecvChain}
    (h : consumeMessageKey { ratchetKey := rk, chainKey := pk, index := 0, rIdx := rcIdx } counter =
      some (seed, c')) : seed = (kdfCk (chainKeyAt pk counter.toNat)).2 := by
  unfold consumeMessageKey at h
  repeat (split at h; · cases h)
  injection h with hp; have h1 := congrArg Prod.fst hp; dsimp only at h1
  rw [show counter.toNat - (0 : UInt32).toNat = counter.toNat from Nat.sub_zero _] at h1; exact h1.symm

theorem vk_inj {sk₁ sk₂ : Bytes} (h : Signature.vk sk₁ = Signature.vk sk₂) : sk₁ = sk₂ := by
  have := DY.BytesView.pack_inj.mp h; cases this; rfl

theorem sign_inj {sk₁ n₁ m₁ sk₂ n₂ m₂ : Bytes} (h : Signature.sign sk₁ n₁ m₁ = Signature.sign sk₂ n₂ m₂) :
    sk₁ = sk₂ ∧ n₁ = n₂ ∧ m₁ = m₂ := by
  have := DY.BytesView.pack_inj.mp h; cases this; exact ⟨rfl, rfl, rfl⟩

theorem verify_eq_true_iff {vkPk msg sig : Bytes} : Signature.verify vkPk msg sig = true ↔
    ∃ sk nonce, vkPk = Signature.vk sk ∧ sig = Signature.sign sk nonce msg := by
  refine ⟨fun h => ?_, fun ⟨sk, nonce, h1, h2⟩ => by subst h1 h2; exact Signature.verify_sign sk nonce msg⟩
  dsimp only [Signature.verify, Signature.CanSign.verify] at h
  have hpack := Bytes.pack_view? Signature.Sign.SubF sig
  rcases hsig : sig.view? Signature.Sign.SubF with _ | ⟨sk, nonce, msg'⟩
  · rw [hsig] at h; cases h
  · rw [hsig] at h hpack; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨sk, nonce, rfl, hpack.symm⟩

/-! ## Handshake Key Agreement Inversion -/

theorem bobAgreement_eq_some (ikB spk pqsk : Bytes) (opk : Option Bytes) (ikAPk ekPk ct : Bytes) :
    bobAgreement ikB spk pqsk opk ikAPk ekPk ct =
      some (pqxdhKdf (pqxdhIkm (agree ikAPk spk) (agree ekPk ikB) (agree ekPk spk) (opk.map (agree ekPk ·))
        ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct)))) := rfl

theorem bobAgreement_eq_some_iff {ikB spk pqsk : Bytes} {opk : Option Bytes}
    {ikAPk ekPk ct : Bytes} {keys : HandshakeKeys} :
    bobAgreement ikB spk pqsk opk ikAPk ekPk ct = some keys ↔
      keys = pqxdhKdf (pqxdhIkm (agree ikAPk spk) (agree ekPk ikB) (agree ekPk spk) (opk.map (agree ekPk ·))
        ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct))) := by
  rw [bobAgreement_eq_some, Option.some.injEq, eq_comm]

private theorem bobAgreement_ikm_eq_aliceAgreement {ikB spk pqsk : Bytes} {opk : Option Bytes}
    {ikAPk ekPk ct : Bytes} {ikA' ek' ikBPk' spkPk' pqPk' : Bytes} {opkPk' : Option Bytes} {e' : Bytes}
    (hikm : pqxdhIkm (agree ikAPk spk) (agree ekPk ikB) (agree ekPk spk) (opk.map (agree ekPk ·))
        ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct)) =
      pqxdhIkm (agree spkPk' ikA') (agree ikBPk' ek') (agree spkPk' ek') (opkPk'.map (agree · ek'))
        (kemEncap pqPk' e').2) :
    agree ikAPk spk = agree spkPk' ikA' ∧ agree ekPk ikB = agree ikBPk' ek' ∧
    agree ekPk spk = agree spkPk' ek' ∧ opk.map (agree ekPk ·) = opkPk'.map (agree · ek') ∧
    pqPk' = kemPk pqsk ∧ ct = (aliceAgreement ikA' ek' ikBPk' spkPk' pqPk' opkPk' e').1 ∧
    pqxdhKdf (pqxdhIkm (agree ikAPk spk) (agree ekPk ikB) (agree ekPk spk) (opk.map (agree ekPk ·))
        ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct))) =
      (aliceAgreement ikA' ek' ikBPk' spkPk' pqPk' opkPk' e').2 := by
  obtain ⟨h1, h2, h3, h4, hss⟩ :=
    pqxdhIkm_inj (view_concat_bobKemShare pqsk ct) (view_concat_kemEncap_snd pqPk' e') hikm
  rcases hdec : errToOption (kemDecap pqsk ct) with _ | ss
  · rw [hdec] at hss; exact (kemRejKey_ne_kemEncap_snd pqsk ct pqPk' e' hss).elim
  · rw [hdec] at hss; dsimp only [Option.getD] at hss
    obtain ⟨e, rfl, rfl⟩ := kemDecap_eq_some_iff.mp hdec
    obtain ⟨rfl, rfl⟩ := kemEncap_snd_inj hss
    exact ⟨h1, h2, h3, h4, rfl, rfl, by dsimp only [Option.getD, aliceAgreement]; rw [h1, h2, h3, h4]⟩

/-- Equality of Bob's derived root key `keys.rk` with Alice's root key implies equality of all
DH agreements, the Kyber prekey, the KEM ciphertext, and the full `HandshakeKeys` record. -/
theorem bobAgreement_rk_eq_aliceAgreement_rk {ikB spk pqsk : Bytes} {opk : Option Bytes}
    {ikAPk ekPk ct : Bytes} {keys : HandshakeKeys}
    {ikA' ek' ikBPk' spkPk' pqPk' : Bytes} {opkPk' : Option Bytes} {e' : Bytes}
    (hbob : bobAgreement ikB spk pqsk opk ikAPk ekPk ct = some keys)
    (hrk : keys.rk = (aliceAgreement ikA' ek' ikBPk' spkPk' pqPk' opkPk' e').2.rk) :
    agree ikAPk spk = agree spkPk' ikA' ∧ agree ekPk ikB = agree ikBPk' ek' ∧
    agree ekPk spk = agree spkPk' ek' ∧ opk.map (agree ekPk ·) = opkPk'.map (agree · ek') ∧
    pqPk' = kemPk pqsk ∧ ct = (aliceAgreement ikA' ek' ikBPk' spkPk' pqPk' opkPk' e').1 ∧
    keys = (aliceAgreement ikA' ek' ikBPk' spkPk' pqPk' opkPk' e').2 := by
  rw [bobAgreement_eq_some_iff] at hbob; subst hbob
  exact bobAgreement_ikm_eq_aliceAgreement (pqxdhKdf_rk_inj hrk)

theorem symDec_eq_some_eq_symEnc {k iv ct pt : Bytes}
    (hdec : SymEnc.symDec k iv ct = some pt) : ct = SymEnc.symEnc k iv pt := by
  dsimp [SymEnc.symDec, SymEnc.CanSymEnc.symDec] at hdec
  have hp := Bytes.pack_view? SymEnc.Enc.SubF ct
  cases hv : ct.view? SymEnc.Enc.SubF with
  | none => rw [hv] at hdec; cases hdec
  | some x =>
    rw [hv] at hdec hp; rcases x with ⟨k', iv', m⟩; dsimp only at hdec hp
    split at hdec
    · rename_i hEq; injection hdec with h'; subst h'
      rcases hEq with ⟨rfl, rfl⟩; exact hp.symm
    · cases hdec

theorem spqrSend_snd_fst_cases (st coins : Bytes) :
    (Spqr.spqrSend st coins).2.1 = ({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes).pack ∨
      ∃ k p, (Spqr.spqrSend st coins).2.1 = Spqr.spqrChainKey k p (Spqr.encodeSpqrIndexTerm 1) := by
  unfold Spqr.spqrSend; dsimp only
  cases st.view? Spqr.InitState.SubF with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x.authKey, x.params, rfl⟩

theorem spqrRecv_snd_cases {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r) :
    r.2 = ({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes).pack ∨
      r.2 = Spqr.zeroKey ∨
      ∃ k p, r.2 = Spqr.spqrChainKey k p (Spqr.encodeSpqrIndexTerm idx) := by
  unfold Spqr.spqrRecv at hrecv; split at hrecv
  · cases hrecv
  · cases hv : st.view? Spqr.InitState.SubF with
    | none => rw [hv] at hrecv; injection hrecv with h'; subst h'; exact .inl rfl
    | some x =>
      rw [hv] at hrecv; rcases x with ⟨authKey, params⟩; dsimp only at hrecv
      cases hd : Spqr.spqrParamsDir? params with
      | none => rw [hd] at hrecv; cases hrecv
      | some _ =>
        rw [hd] at hrecv; injection hrecv with h'; subst h'; dsimp only; split
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨authKey, _, rfl⟩)

theorem normalizeX25519Key_eq_or_variant (pk : Bytes) :
    X25519.normalizeX25519Key pk = pk ∨
      ∃ x : X25519.Variant.SubF Bytes, pk = x.pack ∧ X25519.normalizeX25519Key pk = x.key := by
  unfold X25519.normalizeX25519Key; have hp := Bytes.pack_view? X25519.Variant.SubF pk
  cases hv : pk.view? X25519.Variant.SubF with
  | none => exact .inl rfl
  | some x => rw [hv] at hp; exact .inr ⟨x, hp.symm, rfl⟩

end Symbolic.Swarm.COMPOSED.CompTermAlgebra

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse DY.DiffieHellman DY.KdfExtract DY.Concat DY.Literal DY.SymEnc DY.Trunc
open DY.X25519 DY.Spqr DY.TrWire DY.PQKem DY.Signature
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED.CompTermAlgebra

/-! ## KDF Salt-Spine Depth and Chain-Root Injectivity -/

section SizeOfPos
unseal Bytes
attribute [local instance_reducible] Bytes
private theorem bytes_sizeOf_pos (b : Bytes) : 1 ≤ sizeOf b := by
  cases b with
  | mk val prop => change 1 ≤ sizeOf (Subtype.mk val prop); rw [Subtype.mk.sizeOf_spec val prop]; omega
end SizeOfPos

set_option linter.unusedVariables false in
/-- Number of `kdfExtract` (`hmac`) applications along the left (`salt`) spine of a term. -/
@[expose] def saltDepth (b : Bytes) : Nat :=
  match h : b.view? KdfExtract.KdfExtract.SubF with
  | some v => saltDepth v.salt + 1
  | none => 0
termination_by sizeOf b
decreasing_by
  have hsz := Bytes.sizeOf_view KdfExtract.KdfExtract.SubF b; rw [h] at hsz
  have hpos : 1 ≤ sizeOf v.ikm := bytes_sizeOf_pos v.ikm
  change sizeOf v.salt + sizeOf v.ikm ≤ sizeOf b at hsz; omega

@[simp] theorem saltDepth_kdfExtract (salt ikm : Bytes) :
    saltDepth (kdfExtract salt ikm) = saltDepth salt + 1 := by
  conv => lhs; unfold saltDepth
  split
  · rename_i v hv; dsimp [kdfExtract] at hv; rw [BytesView.view_pack] at hv
    injection hv with hv; cases hv; rfl
  · rename_i hv; dsimp [kdfExtract] at hv; rw [BytesView.view_pack] at hv; cases hv

@[simp] theorem saltDepth_createChain_fst (rk pk sk : Bytes) :
    saltDepth (createChain rk pk sk).1 = saltDepth rk + 2 := by
  simp [createChain, kdfRk, hkdfBlock1, hmac]

@[simp] theorem saltDepth_createChain_snd (rk pk sk : Bytes) :
    saltDepth (createChain rk pk sk).2 = saltDepth rk + 2 := by
  simp [createChain, kdfRk, hkdfBlock2, hmac]

@[simp] theorem saltDepth_kdfCk_snd (ck : Bytes) : saltDepth (kdfCk ck).2 = saltDepth ck + 1 := by
  simp [kdfCk, hmac]

@[simp] theorem saltDepth_chainKeyAt (ck : Bytes) : ∀ n : Nat, saltDepth (chainKeyAt ck n) = saltDepth ck + n
  | 0 => by simp [chainKeyAt]
  | n + 1 => by simp only [chainKeyAt, saltDepth_chainKeyAt _ n, kdfCk, hmac, saltDepth_kdfExtract]; omega

private theorem saltDepth_of_view_none {b : Bytes} (h : b.view? KdfExtract.KdfExtract.SubF = none) :
    saltDepth b = 0 := by
  unfold saltDepth; split
  · rename_i hv; rw [h] at hv; cases hv
  · rfl

@[simp] theorem saltDepth_pqxdhKdf_rk (ikm : Bytes) : saltDepth (pqxdhKdf ikm).rk = 2 := by
  simp [pqxdhKdf, hkdfBlock1, hmac, saltDepth_of_view_none (b := zeroSalt)
    (by dsimp [zeroSalt, literalToBytes]; exact DY.BytesView.view?_pack_eq_none _ _)]

@[simp] theorem saltDepth_pqxdhKdf_ck (ikm : Bytes) : saltDepth (pqxdhKdf ikm).ck = 2 := by
  simp [pqxdhKdf, hkdfBlock2, hmac, saltDepth_of_view_none (b := zeroSalt)
    (by dsimp [zeroSalt, literalToBytes]; exact DY.BytesView.view?_pack_eq_none _ _)]

/-- Symbolic random term at timestamp `ts` with size `sz`. -/
abbrev mkRand (ts sz : Nat) : Bytes := BytesView.pack (SubF := Random.Random) { timestamp := ts, size := sz }

@[simp] theorem saltDepth_mkRand (ts sz : Nat) : saltDepth (mkRand ts sz) = 0 :=
  saltDepth_of_view_none (DY.BytesView.view?_pack_eq_none _ _)

theorem mkRand_inj {t₁ s₁ t₂ s₂ : Nat} (h : mkRand t₁ s₁ = mkRand t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ :=
  CompTrace.mkRand_inj h

theorem kdfCk_fst_ne_snd (ck₁ ck₂ : Bytes) : (kdfCk ck₁).1 ≠ (kdfCk ck₂).2 :=
  CompTermAlgebra.kdfCk_fst_ne_snd ck₁ ck₂

/-- A chain root `ck₀` is not the `.1` step of any `kdfCk`. -/
@[expose] def IsChainRoot (ck₀ : Bytes) : Prop := ∀ x, ck₀ ≠ (kdfCk x).1

theorem isChainRoot_mkRand (ts sz : Nat) : IsChainRoot (mkRand ts sz) := fun _ h => by
  dsimp [mkRand, kdfCk, hmac, kdfExtract] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h

theorem isChainRoot_hkdfBlock2 (prk info : Bytes) : IsChainRoot (hkdfBlock2 prk info) := fun _ h =>
  hkdfBlock2_ne_kdfCk_fst prk info _ h

theorem isChainRoot_createChain_snd (rk pk sk : Bytes) : IsChainRoot (createChain rk pk sk).2 :=
  isChainRoot_hkdfBlock2 _ _

theorem isChainRoot_pqxdhKdf_ck (ikm : Bytes) : IsChainRoot (pqxdhKdf ikm).ck :=
  isChainRoot_hkdfBlock2 (hmac zeroSalt ikm) pqxdhLabel

theorem chainKeyAt_root_inj {ck₁ ck₂ : Bytes} (h₁ : IsChainRoot ck₁) (h₂ : IsChainRoot ck₂) :
    ∀ {n₁ n₂ : Nat}, chainKeyAt ck₁ n₁ = chainKeyAt ck₂ n₂ → ck₁ = ck₂ ∧ n₁ = n₂
  | 0, 0, h => ⟨h, rfl⟩
  | 0, _ + 1, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact (h₁ _ h).elim
  | _ + 1, 0, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact (h₂ _ h.symm).elim
  | _ + 1, _ + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst, chainKeyAt_succ_eq_kdfCk_fst] at h
    obtain ⟨rfl, rfl⟩ := chainKeyAt_root_inj h₁ h₂ (kdfCk_fst_inj h); exact ⟨rfl, rfl⟩

/-! ## Generic Trace and Message-Parsing Helpers -/

theorem composed_parseTrSignalMsg_fields {P : Bytes → Prop}
    (hcat : ∀ {lhs rhs}, P (Concat.concat lhs rhs) → P lhs ∧ P rhs)
    (htw : ∀ {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation},
      P (TrWire.trWireMsg v rk c pc ct pq ev) → P rk ∧ P ct ∧ P pq)
    {t : Bytes} {msg : TRSignalMsg} (ht : P t) (hp : parseTrSignalMsg t = some msg) :
    P msg.wire ∧ P msg.mac ∧ P msg.ratchetKey ∧ P msg.ciphertext ∧ P msg.pqRatchet := by
  unfold parseTrSignalMsg at hp
  rcases hsplit : Concat.split t (t.length - Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsplit] at hp; cases hp
  · rw [hsplit] at hp; dsimp only [bind, Option.bind] at hp
    rcases hwf : TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp; injection hp with hp'; subst hp'
      obtain ⟨hwire, hmac⟩ := hcat (Concat.concat_split t _ wire mac hsplit ▸ ht)
      obtain ⟨hrk, hct, hpq⟩ := htw (TrWire.trWireMsg_of_fields? hwf ▸ hwire)
      exact ⟨hwire, hmac, hrk, hct, hpq⟩

theorem baseAttackerKnows_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (hb : tr.BaseAttackerKnows b) : tr'.BaseAttackerKnows b := by
  induction hle with
  | equal => exact hb
  | extend _ _ _ ih => rw [DY.Trace.BaseAttackerKnows_eq_2]; exact .inr ih

private theorem attackerKnows_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (hk : b.AttackerKnows tr) : b.AttackerKnows tr' := by
  refine Bytes.AttackerKnows.is_least_fixpoint (fun x => x.AttackerKnows tr') b tr
    (fun x hx => Bytes.AttackerKnows.prove AttackerKnowledge.attackerKnowledge x tr' hx)
    (fun x hx => ?_) hk
  simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, SubAttackerKnowledge.fromPred] at hx
  exact Bytes.AttackerKnows.prove_from_base x tr' (baseAttackerKnows_mono hle hx)

/-! ## `IsAtomicExposure` and Unified `GenClosed` Closure -/

/-- `IsAtomicExposure E` means every term in `E` never packs as `Concat`, `SymEnc.Enc`,
`X25519.Variant`, `TrWireMsg`, or `Spqr` states. -/
@[expose] def IsAtomicExposure (E : Bytes → Prop) : Prop :=
  ∀ b, E b →
    b.view? Concat.Concat.SubF = none ∧ b.view? SymEnc.Enc.SubF = none ∧
    b.view? X25519.Variant.SubF = none ∧ b.view? TrWire.TrWireMsg.SubF = none ∧
    b.view? Spqr.InitState.SubF = none ∧ b.view? Spqr.SendState.SubF = none ∧
    b.view? Spqr.RecvState.SubF = none

theorem isAtomic_mkRand (ts sz : Nat) :
    (mkRand ts sz).view? Concat.Concat.SubF = none ∧ (mkRand ts sz).view? SymEnc.Enc.SubF = none ∧
    (mkRand ts sz).view? X25519.Variant.SubF = none ∧ (mkRand ts sz).view? TrWire.TrWireMsg.SubF = none ∧
    (mkRand ts sz).view? Spqr.InitState.SubF = none ∧ (mkRand ts sz).view? Spqr.SendState.SubF = none ∧
    (mkRand ts sz).view? Spqr.RecvState.SubF = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact DY.BytesView.view?_pack_eq_none _ _

private theorem isAtomic_kdfExtract (salt ikm : Bytes) :
    (kdfExtract salt ikm).view? Concat.Concat.SubF = none ∧ (kdfExtract salt ikm).view? SymEnc.Enc.SubF = none ∧
    (kdfExtract salt ikm).view? X25519.Variant.SubF = none ∧ (kdfExtract salt ikm).view? TrWire.TrWireMsg.SubF = none ∧
    (kdfExtract salt ikm).view? Spqr.InitState.SubF = none ∧ (kdfExtract salt ikm).view? Spqr.SendState.SubF = none ∧
    (kdfExtract salt ikm).view? Spqr.RecvState.SubF = none := by
  dsimp [kdfExtract]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact DY.BytesView.view?_pack_eq_none _ _

/-- Unified inductive over-approximation of attacker knowledge parameterized by atomic exposures
`E`, allowed non-closed secret-key witnesses `DhPk`/`KemPk` inside public keys, and an `uncond`
flag relaxing DH/KEM-ss/KDF constructors when only random-draw secrecy is tracked. -/
inductive GenClosed (E DhPk KemPk : Bytes → Prop) (uncond : Bool) : Bytes → Prop where
  | exposed {b} (h : E b) : GenClosed E DhPk KemPk uncond b
  | literal (bs : ByteArray) : GenClosed E DhPk KemPk uncond (literalToBytes bs)
  | dhPkPred {sk} (h : DhPk sk) : GenClosed E DhPk KemPk uncond (dhPk sk)
  | dhPk {sk} (h : GenClosed E DhPk KemPk uncond sk) : GenClosed E DhPk KemPk uncond (dhPk sk)
  | dhSk (sk pk) (h : GenClosed E DhPk KemPk uncond sk) :
      GenClosed E DhPk KemPk uncond (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)
  | dhUncond (hu : uncond = true) (sk pk) :
      GenClosed E DhPk KemPk uncond (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)
  | dhPeer (sk s) (h : GenClosed E DhPk KemPk uncond s) :
      GenClosed E DhPk KemPk uncond (({ sk := sk, pk := dhPk s } : DiffieHellman.Dh.SubF Bytes).pack)
  | kemPkPred {sk} (h : KemPk sk) : GenClosed E DhPk KemPk uncond (kemPk sk)
  | kemPk {sk} (h : GenClosed E DhPk KemPk uncond sk) : GenClosed E DhPk KemPk uncond (kemPk sk)
  | kemEncap (pk e) : GenClosed E DhPk KemPk uncond (kemEncap pk e).1
  | kemSs (pk e) (hpk : GenClosed E DhPk KemPk uncond pk) (he : GenClosed E DhPk KemPk uncond e) :
      GenClosed E DhPk KemPk uncond (kemEncap pk e).2
  | kemSsUncond (hu : uncond = true) (pk e) : GenClosed E DhPk KemPk uncond (kemEncap pk e).2
  | kemSsKey (sk e) (hsk : GenClosed E DhPk KemPk uncond sk) :
      GenClosed E DhPk KemPk uncond (kemEncap (kemPk sk) e).2
  | kemRejKey {sk ct} (hsk : GenClosed E DhPk KemPk uncond sk) (hct : GenClosed E DhPk KemPk uncond ct) :
      GenClosed E DhPk KemPk uncond (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack)
  | kemRejKeyUncond (hu : uncond = true) (sk ct) :
      GenClosed E DhPk KemPk uncond (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack)
  | vk (sk) : GenClosed E DhPk KemPk uncond (Signature.vk sk)
  | sign (sk nonce msg) : GenClosed E DhPk KemPk uncond (Signature.sign sk nonce msg)
  | trunc8 (m) : GenClosed E DhPk KemPk uncond (Trunc.trunc8 m)
  | kdf {salt ikm} (hs : GenClosed E DhPk KemPk uncond salt) (hi : GenClosed E DhPk KemPk uncond ikm) :
      GenClosed E DhPk KemPk uncond (kdfExtract salt ikm)
  | kdfUncond (hu : uncond = true) (salt ikm) : GenClosed E DhPk KemPk uncond (kdfExtract salt ikm)
  | concat {lhs rhs} (hlhs : GenClosed E DhPk KemPk uncond lhs) (hrhs : GenClosed E DhPk KemPk uncond rhs) :
      GenClosed E DhPk KemPk uncond (Concat.concat lhs rhs)
  | symEnc {k iv msg} (hmsg : GenClosed E DhPk KemPk uncond msg) :
      GenClosed E DhPk KemPk uncond (SymEnc.symEnc k iv msg)
  | variant {key} (v : Fin 4) {t : Fin 8} (hkey : GenClosed E DhPk KemPk uncond key) :
      GenClosed E DhPk KemPk uncond (({ key := key, variation := v, torsion := t } : X25519.Variant.SubF Bytes).pack)
  | trWireMsg {v : UInt8} {rk} {c pc : UInt32} {ct pq} {ev : TrWire.EncodingVariation}
      (hrk : GenClosed E DhPk KemPk uncond rk) (hct : GenClosed E DhPk KemPk uncond ct)
      (hpq : GenClosed E DhPk KemPk uncond pq) :
      GenClosed E DhPk KemPk uncond (TrWire.trWireMsg v rk c pc ct pq ev)
  | spqrInit {authKey params} (hauth : GenClosed E DhPk KemPk uncond authKey)
      (hparams : GenClosed E DhPk KemPk uncond params) : GenClosed E DhPk KemPk uncond (Spqr.spqrInit authKey params)
  | spqrChainKey (authKey params idx) : GenClosed E DhPk KemPk uncond (Spqr.spqrChainKey authKey params idx)
  | spqrSendState {st coins} (hst : GenClosed E DhPk KemPk uncond st) (hcoins : GenClosed E DhPk KemPk uncond coins) :
      GenClosed E DhPk KemPk uncond (({ st := st, coins := coins } : Spqr.SendState.SubF Bytes).pack)
  | spqrSendKey (st coins) : GenClosed E DhPk KemPk uncond (({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes).pack)
  | spqrSendMsg (st coins) : GenClosed E DhPk KemPk uncond (({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes).pack)
  | spqrRecvState {st msg} (hst : GenClosed E DhPk KemPk uncond st) (hmsg : GenClosed E DhPk KemPk uncond msg) :
      GenClosed E DhPk KemPk uncond (({ st := st, msg := msg } : Spqr.RecvState.SubF Bytes).pack)
  | spqrRecvKey (st msg) : GenClosed E DhPk KemPk uncond (({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes).pack)

theorem GenClosed.mono {E E' DhPk DhPk' KemPk KemPk' : Bytes → Prop} {u u' : Bool}
    (hE : ∀ b, E b → E' b) (hD : ∀ b, DhPk b → DhPk' b) (hK : ∀ b, KemPk b → KemPk' b)
    (hu : u = true → u' = true) {b : Bytes} (h : GenClosed E DhPk KemPk u b) :
    GenClosed E' DhPk' KemPk' u' b := by
  induction h with
  | exposed h => exact .exposed (hE _ h)
  | dhPkPred h => exact .dhPkPred (hD _ h)
  | kemPkPred h => exact .kemPkPred (hK _ h)
  | dhUncond h _ _ => exact .dhUncond (hu h) _ _
  | kemSsUncond h _ _ => exact .kemSsUncond (hu h) _ _
  | kemRejKeyUncond h _ _ => exact .kemRejKeyUncond (hu h) _ _
  | kdfUncond h _ _ => exact .kdfUncond (hu h) _ _
  | _ => first
    | exact .literal _ | exact .dhPk ‹_› | exact .dhSk _ _ ‹_› | exact .dhPeer _ _ ‹_›
    | exact .kemPk ‹_› | exact .kemEncap _ _ | exact .kemSs _ _ ‹_› ‹_› | exact .kemSsKey _ _ ‹_›
    | exact .kemRejKey ‹_› ‹_› | exact .vk _ | exact .sign _ _ _ | exact .trunc8 _
    | exact .kdf ‹_› ‹_› | exact .concat ‹_› ‹_› | exact .symEnc ‹_› | exact .variant _ ‹_›
    | exact .trWireMsg ‹_› ‹_› ‹_› | exact .spqrInit ‹_› ‹_› | exact .spqrChainKey _ _ _
    | exact .spqrSendState ‹_› ‹_› | exact .spqrSendKey _ _ | exact .spqrSendMsg _ _
    | exact .spqrRecvState ‹_› ‹_› | exact .spqrRecvKey _ _

theorem GenClosed.dh {E DhPk KemPk : Bytes → Prop} {u : Bool} {pk sk : Bytes}
    (hsk : GenClosed E DhPk KemPk u sk) : GenClosed E DhPk KemPk u (DiffieHellman.dh pk sk) := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]; split
  · split
    · exact .dhSk sk _ hsk
    · exact .dhPeer _ sk hsk
  · exact .dhSk sk pk hsk

section GenClosedInversions

local macro "close_ne_pack" hq:ident : tactic =>
  `(tactic| (
    try dsimp [mkRand, CompTrace.mkRand, literalToBytes, DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Trunc.trunc8, kdfExtract, Concat.concat,
      SymEnc.symEnc, TrWire.trWireMsg, Spqr.spqrInit, Spqr.spqrChainKey] at $hq:ident
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none $hq)))

local macro "close_atomic_or_all" hE:ident hexp:ident hq:ident : tactic =>
  `(tactic| (
    exact ($hE:ident).elim
      (fun hAt => by
        have hnone := hAt _ $hexp:ident
        rw [← $hq:ident] at hnone
        try dsimp [Concat.concat, SymEnc.symEnc, SymEnc.CanSymEnc.symEnc,
          TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg, Spqr.spqrInit] at hnone
        simp only [BytesView.view_pack, reduceCtorEq, false_and, and_false] at hnone)
      (fun hAll => by
        repeat first | exact ⟨.exposed (hAll _), .exposed (hAll _)⟩
                     | exact ⟨.exposed (hAll _), .exposed (hAll _), .exposed (hAll _)⟩
                     | exact .exposed (hAll _))))

theorem GenClosed.inv_rnd {E DhPk KemPk : Bytes → Prop} {u : Bool} {t n : Nat}
    (h : GenClosed E DhPk KemPk u (mkRand t n)) : E (mkRand t n) := by
  generalize hq : mkRand t n = q at h
  cases h with | exposed hexp => exact hexp | _ => close_ne_pack hq

theorem GenClosed.inv_kdfExtract {E DhPk KemPk : Bytes → Prop} {salt ikm : Bytes}
    (h : GenClosed E DhPk KemPk false (kdfExtract salt ikm)) :
    E (kdfExtract salt ikm) ∨ (GenClosed E DhPk KemPk false salt ∧ GenClosed E DhPk KemPk false ikm) := by
  generalize hq : kdfExtract salt ikm = q at h
  cases h with
  | exposed hexp => exact .inl hexp
  | kdf hs hi => obtain ⟨rfl, rfl⟩ := kdfExtract_inj hq; exact .inr ⟨hs, hi⟩
  | kdfUncond hu _ _ => cases hu
  | _ => close_ne_pack hq

theorem GenClosed.inv_dhPk {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hno : ∀ sk, E (DiffieHellman.dhPk sk) → DhPk sk ∨ GenClosed E DhPk KemPk u sk)
    {sk : Bytes} (h : GenClosed E DhPk KemPk u (DiffieHellman.dhPk sk)) :
    DhPk sk ∨ GenClosed E DhPk KemPk u sk := by
  generalize hq : DiffieHellman.dhPk sk = q at h
  cases h with
  | exposed hexp => exact hno sk (hq ▸ hexp)
  | dhPkPred hsk => obtain rfl := dhPk_inj hq; exact .inl hsk
  | dhPk hsk => obtain rfl := dhPk_inj hq; exact .inr hsk
  | _ => close_ne_pack hq

theorem GenClosed.inv_kemPk {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hno : ∀ sk, E (PQKem.kemPk sk) → KemPk sk ∨ GenClosed E DhPk KemPk u sk)
    {sk : Bytes} (h : GenClosed E DhPk KemPk u (PQKem.kemPk sk)) :
    KemPk sk ∨ GenClosed E DhPk KemPk u sk := by
  generalize hq : PQKem.kemPk sk = q at h
  cases h with
  | exposed hexp => exact hno sk (hq ▸ hexp)
  | kemPkPred hsk => obtain rfl := kemPk_inj hq; exact .inl hsk
  | kemPk hsk => obtain rfl := kemPk_inj hq; exact .inr hsk
  | _ => close_ne_pack hq

theorem GenClosed.inv_concat {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {lhs rhs : Bytes}
    (h : GenClosed E DhPk KemPk u (Concat.concat lhs rhs)) :
    GenClosed E DhPk KemPk u lhs ∧ GenClosed E DhPk KemPk u rhs := by
  generalize hq : Concat.concat lhs rhs = q at h
  cases h with
  | exposed hexp => close_atomic_or_all hE hexp hq
  | concat hlhs hrhs => obtain ⟨rfl, rfl⟩ := concat_inj hq; exact ⟨hlhs, hrhs⟩
  | _ => close_ne_pack hq

theorem GenClosed.inv_symEnc {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {k iv msg : Bytes}
    (h : GenClosed E DhPk KemPk u (SymEnc.symEnc k iv msg)) : GenClosed E DhPk KemPk u msg := by
  generalize hq : SymEnc.symEnc k iv msg = q at h
  cases h with
  | exposed hexp => close_atomic_or_all hE hexp hq
  | symEnc hmsg => dsimp [SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at hq; cases BytesView.pack_inj.mp hq; exact hmsg
  | _ => close_ne_pack hq

private theorem GenClosed.inv_variant {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {x : X25519.Variant.SubF Bytes}
    (h : GenClosed E DhPk KemPk u x.pack) : GenClosed E DhPk KemPk u x.key := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_or_all hE hexp hq
  | variant _ hkey => cases x; cases BytesView.pack_inj.mp hq; exact hkey
  | _ => close_ne_pack hq

theorem GenClosed.inv_trWireMsg {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes}
    {ev : TrWire.EncodingVariation} (h : GenClosed E DhPk KemPk u (TrWire.trWireMsg v rk c pc ct pq ev)) :
    GenClosed E DhPk KemPk u rk ∧ GenClosed E DhPk KemPk u ct ∧ GenClosed E DhPk KemPk u pq := by
  generalize hq : TrWire.trWireMsg v rk c pc ct pq ev = q at h
  cases h with
  | exposed hexp => close_atomic_or_all hE hexp hq
  | trWireMsg hrk hct hpq =>
    dsimp [TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg] at hq; cases BytesView.pack_inj.mp hq; exact ⟨hrk, hct, hpq⟩
  | _ => close_ne_pack hq

private theorem GenClosed.inv_spqrInit {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {x : Spqr.InitState.SubF Bytes} (h : GenClosed E DhPk KemPk u x.pack) :
    GenClosed E DhPk KemPk u x.authKey ∧ GenClosed E DhPk KemPk u x.params := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_or_all hE hexp hq
  | spqrInit ha hp => dsimp [Spqr.spqrInit] at hq; cases x; cases BytesView.pack_inj.mp hq; exact ⟨ha, hp⟩
  | _ => close_ne_pack hq

theorem GenClosed.inv_spqrSendState {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {x : Spqr.SendState.SubF Bytes} (h : GenClosed E DhPk KemPk u x.pack) :
    GenClosed E DhPk KemPk u x.st ∧ GenClosed E DhPk KemPk u x.coins := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_or_all hE hexp hq
  | spqrSendState hs hc => cases x; cases BytesView.pack_inj.mp hq; exact ⟨hs, hc⟩
  | _ => close_ne_pack hq

private theorem GenClosed.inv_spqrRecvState {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {x : Spqr.RecvState.SubF Bytes} (h : GenClosed E DhPk KemPk u x.pack) :
    GenClosed E DhPk KemPk u x.st ∧ GenClosed E DhPk KemPk u x.msg := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_or_all hE hexp hq
  | spqrRecvState hs hm => cases x; cases BytesView.pack_inj.mp hq; exact ⟨hs, hm⟩
  | _ => close_ne_pack hq

private theorem GenClosed.inv_dh_pack_of_nonDh {E DhPk KemPk : Bytes → Prop}
    (hEW : ∀ sk pk, ¬ E (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)) {sk pk : Bytes}
    (h : GenClosed E DhPk KemPk false (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)) :
    GenClosed E DhPk KemPk false sk ∨ (∃ s, pk = DiffieHellman.dhPk s ∧ GenClosed E DhPk KemPk false s) := by
  generalize hq : (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack) = q at h
  cases h with
  | exposed hexp => exact (hEW sk pk (hq ▸ hexp)).elim
  | dhSk _ _ hsk => cases BytesView.pack_inj.mp hq; exact .inl hsk
  | dhUncond hu _ _ => cases hu
  | dhPeer _ s hs => cases BytesView.pack_inj.mp hq; exact .inr ⟨s, rfl, hs⟩
  | _ => close_ne_pack hq

theorem GenClosed.inv_ss_of_nonSs {E DhPk KemPk : Bytes → Prop} (hEW : ∀ pk e, ¬ E (PQKem.kemEncap pk e).2)
    {pk e : Bytes} (h : GenClosed E DhPk KemPk false (PQKem.kemEncap pk e).2) :
    (GenClosed E DhPk KemPk false pk ∧ GenClosed E DhPk KemPk false e) ∨
      (∃ sk, pk = PQKem.kemPk sk ∧ GenClosed E DhPk KemPk false sk) := by
  generalize hq : (PQKem.kemEncap pk e).2 = q at h
  cases h with
  | exposed hexp => exact (hEW pk e (hq ▸ hexp)).elim
  | kemSs _ _ hp he => obtain ⟨rfl, rfl⟩ := kemEncap_snd_inj hq; exact .inl ⟨hp, he⟩
  | kemSsUncond hu _ _ => cases hu
  | kemSsKey _ _ hsk => obtain ⟨rfl, rfl⟩ := kemEncap_snd_inj hq; exact .inr ⟨_, rfl, hsk⟩
  | _ => close_ne_pack hq

end GenClosedInversions

theorem GenClosed.spqrSendKey_of {E DhPk KemPk : Bytes → Prop} {u : Bool} (st coins : Bytes) :
    GenClosed E DhPk KemPk u (Spqr.spqrSend st coins).2.1 :=
  (spqrSend_snd_fst_cases st coins).elim (· ▸ .spqrSendKey st coins)
    fun ⟨_, _, h⟩ => h ▸ .spqrChainKey _ _ _

theorem GenClosed.spqrRecvState_of {E DhPk KemPk : Bytes → Prop} {u : Bool}
    {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r)
    (hst : GenClosed E DhPk KemPk u st) (hm : GenClosed E DhPk KemPk u msg) : GenClosed E DhPk KemPk u r.1 :=
  Spqr.spqrRecv_state st msg idx r hrecv ▸ .spqrRecvState hst hm

theorem GenClosed.spqrRecvKey_of {E DhPk KemPk : Bytes → Prop} {u : Bool}
    {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r) : GenClosed E DhPk KemPk u r.2 :=
  (spqrRecv_snd_cases hrecv).elim (· ▸ .spqrRecvKey st msg)
    (·.elim (· ▸ .literal _) fun ⟨_, _, h⟩ => h ▸ .spqrChainKey _ _ _)

private theorem GenClosed.normalizeX25519Key {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {pk : Bytes} (h : GenClosed E DhPk KemPk u pk) :
    GenClosed E DhPk KemPk u (X25519.normalizeX25519Key pk) :=
  (normalizeX25519Key_eq_or_variant pk).elim (·.symm ▸ h)
    fun ⟨_, hp, hn⟩ => hn.symm ▸ GenClosed.inv_variant hE (hp ▸ h)

theorem GenClosed.of_attackerKnows {E DhPk KemPk : Bytes → Prop} {u : Bool}
    (hE : IsAtomicExposure E ∨ ∀ x, E x) {tr : ExecTrace}
    (hbase : ∀ b, tr.BaseAttackerKnows b → GenClosed E DhPk KemPk u b)
    {b : Bytes} (hk : b.AttackerKnows tr) : GenClosed E DhPk KemPk u b := by
  refine Bytes.AttackerKnows.is_least_fixpoint (GenClosed E DhPk KemPk u) b tr
    (Symbolic.Proofs.DyWP.ComposedWP.attackerKnowledge_implies_of_ops {
      lit := fun bs _ => .literal bs
      concat := fun _ _ _ _ _ hl hr => .concat hl hr
      splitLeft := fun _ _ _ _ h => (GenClosed.inv_concat hE h).1
      splitRight := fun _ _ _ _ h => (GenClosed.inv_concat hE h).2
      dhPk := fun _ _ _ h => .dhPk h
      dh := fun _ _ _ _ _ _ h => GenClosed.dh h
      kdf := fun _ _ _ _ _ hs hi => .kdf hs hi
      symEnc := fun _ _ _ _ _ _ _ _ _ hm => .symEnc hm
      symDec := fun _ _ _ _ hdec _ _ _ _ _ _ hct =>
        GenClosed.inv_symEnc hE (symDec_eq_some_eq_symEnc hdec ▸ hct)
      trunc := fun m _ _ _ => .trunc8 m
      x25519Var := fun _ v _ _ _ hk => by
        dsimp [X25519.x25519TorsionVariant]; split
        · exact GenClosed.normalizeX25519Key hE hk
        · exact .variant v (GenClosed.normalizeX25519Key hE hk)
      x25519Unvar := fun _ _ _ hp => GenClosed.inv_variant hE hp
      kemPk := fun _ _ _ hs => .kemPk hs
      kemEncapFst := fun pk e _ _ _ _ _ => .kemEncap pk e
      kemEncapSnd := fun pk e _ _ _ hp he => .kemSs pk e hp he
      kemDecap := fun sk _ _ hdec _ _ _ hsk _ =>
        let ⟨e, _, h⟩ := kemDecap_eq_some_iff.mp hdec; h ▸ .kemSsKey sk e hsk
      kemRej := fun _ _ _ _ _ hsk hct => .kemRejKey hsk hct
      vk := fun sk _ _ _ => .vk sk
      sign := fun sk n m _ _ _ _ _ _ _ => .sign sk n m
      spqrInit := fun _ _ _ _ _ ha hp => .spqrInit ha hp
      spqrChainKey := fun a p idx _ _ _ _ _ _ _ => .spqrChainKey a p idx
      spqrSendState := fun _ _ _ _ _ hs hc => .spqrSendState hs hc
      spqrSendKey := fun st c _ _ _ _ _ => GenClosed.spqrSendKey_of st c
      spqrSendMsg := fun st c _ _ _ _ _ => .spqrSendMsg st c
      spqrRecvState := fun _ _ _ _ hr _ _ _ hs hm => GenClosed.spqrRecvState_of hr hs hm
      spqrRecvKey := fun _ _ _ _ hr _ _ _ _ _ => GenClosed.spqrRecvKey_of hr
      spqrInitProj := fun _ _ hp => GenClosed.inv_spqrInit hE hp
      spqrSendProj := fun _ _ hp => GenClosed.inv_spqrSendState hE hp
      spqrRecvProj := fun _ _ hp => GenClosed.inv_spqrRecvState hE hp
      trWire := fun ⟨_, _, _, _, _, _, _⟩ _ _ _ _ hr hc hp => .trWireMsg hr hc hp
      trWireProj := fun ⟨_, _, _, _, _, _, _⟩ _ hw => GenClosed.inv_trWireMsg hE hw })
    (fun x hx => by
      simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, SubAttackerKnowledge.fromPred] at hx
      exact hbase x hx) hk

/-! ## `CompTrClosed` and `TightClosed` Instantiations -/

/-- Over-approximation of composed attacker knowledge parameterized by an atomic exposure `E`. -/
abbrev CompTrClosed (E : Bytes → Prop) : Bytes → Prop := GenClosed E (fun _ => True) (fun _ => True) false

/-- Refinement of `CompTrClosed E` recording that secret keys inside `dhPk`/`kemPk` are either
`mkRand` draws or themselves in `TightClosed E`. -/
abbrev TightClosed (E : Bytes → Prop) : Bytes → Prop :=
  GenClosed E (fun sk => ∃ ts sz, sk = mkRand ts sz) (fun sk => ∃ ts sz, sk = mkRand ts sz) false

theorem CompTrClosed.mono {E E' : Bytes → Prop} (hEE' : ∀ b, E b → E' b) {b : Bytes} (h : CompTrClosed E b) :
    CompTrClosed E' b := GenClosed.mono hEE' (fun _ h => h) (fun _ h => h) id h

theorem TightClosed.to_compTrClosed {E : Bytes → Prop} {b : Bytes} (h : TightClosed E b) : CompTrClosed E b :=
  GenClosed.mono (fun _ h => h) (fun _ _ => trivial) (fun _ _ => trivial) id h

theorem TightClosed.mono_pred {E E' : Bytes → Prop} (hEE' : ∀ b, E b → E' b) {b : Bytes} (h : TightClosed E b) :
    TightClosed E' b := GenClosed.mono hEE' (fun _ h => h) (fun _ h => h) id h

theorem CompTrClosed.inv_kdfExtract {E : Bytes → Prop} {salt ikm : Bytes}
    (h : CompTrClosed E (kdfExtract salt ikm)) : E (kdfExtract salt ikm) ∨ (CompTrClosed E salt ∧ CompTrClosed E ikm) :=
  GenClosed.inv_kdfExtract h

theorem CompTrClosed.inv_kdfExtract_salt {E : Bytes → Prop} {salt ikm : Bytes}
    (h : CompTrClosed E (kdfExtract salt ikm)) : E (kdfExtract salt ikm) ∨ CompTrClosed E salt :=
  (GenClosed.inv_kdfExtract h).imp id And.left

theorem CompTrClosed.inv_kdfExtract_ikm {E : Bytes → Prop} {salt ikm : Bytes}
    (h : CompTrClosed E (kdfExtract salt ikm)) : E (kdfExtract salt ikm) ∨ CompTrClosed E ikm :=
  (GenClosed.inv_kdfExtract h).imp id And.right

theorem CompTrClosed.inv_rnd {E : Bytes → Prop} {t n : Nat} (h : CompTrClosed E (mkRand t n)) : E (mkRand t n) :=
  GenClosed.inv_rnd h

theorem CompTrClosed.inv_concat {E : Bytes → Prop} (hE : IsAtomicExposure E) {lhs rhs : Bytes}
    (h : CompTrClosed E (Concat.concat lhs rhs)) : CompTrClosed E lhs ∧ CompTrClosed E rhs :=
  GenClosed.inv_concat (.inl hE) h

theorem CompTrClosed.inv_dh_dhPk_of_nonDh {EW : Bytes → Prop}
    (hEW : ∀ sk pk, ¬ EW (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack))
    {a b : Bytes} (h : CompTrClosed EW (DiffieHellman.dh (dhPk a) b)) :
    CompTrClosed EW a ∨ CompTrClosed EW b := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh] at h; split at h
  · rename_i sk2 hview
    simp only [DiffieHellman.dhPk, DiffieHellman.CanDH.dhPk, BytesView.view_pack,
      Option.some.injEq, DiffieHellman.DhPk.SubF.mk.injEq] at hview
    subst hview; split at h
    · exact (GenClosed.inv_dh_pack_of_nonDh hEW h).elim .inr fun ⟨_, hs, hcs⟩ => dhPk_inj hs ▸ .inl hcs
    · exact (GenClosed.inv_dh_pack_of_nonDh hEW h).elim .inl fun ⟨_, hs, hcs⟩ => dhPk_inj hs ▸ .inr hcs
  · exact (GenClosed.inv_dh_pack_of_nonDh hEW h).elim .inr fun ⟨_, hs, hcs⟩ => dhPk_inj hs ▸ .inl hcs

theorem CompTrClosed.inv_agree_dhPk_of_nonDh {EW : Bytes → Prop}
    (hEW : ∀ sk pk, ¬ EW (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack))
    {a b : Bytes} (h : CompTrClosed EW (agree (dhPk a) b)) :
    CompTrClosed EW a ∨ CompTrClosed EW b := by
  unfold DY.Libsignal.PQXDH.agree at h; rw [x25519Key_dhPk] at h
  exact CompTrClosed.inv_dh_dhPk_of_nonDh hEW h

theorem CompTrClosed.inv_ss_of_nonSs {EW : Bytes → Prop} (hEW : ∀ pk e, ¬ EW (kemEncap pk e).2)
    {pk e : Bytes} (h : CompTrClosed EW (kemEncap pk e).2) :
    (CompTrClosed EW pk ∧ CompTrClosed EW e) ∨ (∃ sk, pk = kemPk sk ∧ CompTrClosed EW sk) :=
  GenClosed.inv_ss_of_nonSs hEW h

theorem TightClosed.inv_dhPk {E : Bytes → Prop}
    (hRK : ∀ b, E b → (∃ ts sz, b = mkRand ts sz) ∨ (∃ s m, b = kdfExtract s m))
    {sk : Bytes} (h : TightClosed E (dhPk sk)) : (∃ ts sz, sk = mkRand ts sz) ∨ TightClosed E sk :=
  GenClosed.inv_dhPk (fun _ hexp => by
    rcases hRK _ hexp with ⟨_, _, hq⟩ | ⟨_, _, hq⟩ <;>
      (dsimp [DiffieHellman.dhPk, mkRand, kdfExtract] at hq
       exact (DY.BytesView.pack_ne_pack_of_proj_none hq).elim)) h

theorem TightClosed.inv_kemPk {E : Bytes → Prop}
    (hRK : ∀ b, E b → (∃ ts sz, b = mkRand ts sz) ∨ (∃ s m, b = kdfExtract s m))
    {sk : Bytes} (h : TightClosed E (kemPk sk)) : (∃ ts sz, sk = mkRand ts sz) ∨ TightClosed E sk :=
  GenClosed.inv_kemPk (fun _ hexp => by
    rcases hRK _ hexp with ⟨_, _, hq⟩ | ⟨_, _, hq⟩ <;>
      (dsimp [PQKem.kemPk, mkRand, kdfExtract] at hq
       exact (DY.BytesView.pack_ne_pack_of_proj_none hq).elim)) h

theorem TightClosed.normalizeX25519Key {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {pk : Bytes} (h : TightClosed E pk) : TightClosed E (X25519.normalizeX25519Key pk) :=
  GenClosed.normalizeX25519Key (.inl hE) h

theorem TightClosed.of_attackerKnows {E : Bytes → Prop} (hE : IsAtomicExposure E) {tr : ExecTrace}
    (hbase : ∀ b, tr.BaseAttackerKnows b → TightClosed E b) {b : Bytes} (hk : b.AttackerKnows tr) :
    TightClosed E b := GenClosed.of_attackerKnows (.inl hE) hbase hk

theorem TightClosed.parseTrSignalMsg_pqRatchet {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {t : Bytes} {msg : TRSignalMsg} (ht : TightClosed E t) (hp : parseTrSignalMsg t = some msg) :
    TightClosed E msg.pqRatchet :=
  (composed_parseTrSignalMsg_fields (GenClosed.inv_concat (.inl hE)) (GenClosed.inv_trWireMsg (.inl hE)) ht hp).2.2.2.2

/-! ## Schedule and Hybrid Cipher-Key Inversion -/

theorem CompTrClosed.inv_chainKeyAt {E : Bytes → Prop} {ck₀ : Bytes} :
    ∀ {n : Nat}, CompTrClosed E (chainKeyAt ck₀ n) → (∃ j ≤ n, E (chainKeyAt ck₀ j)) ∨ CompTrClosed E ck₀
  | 0, h => .inr h
  | n + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst] at h
    exact (CompTrClosed.inv_kdfExtract_salt h).elim
      (fun hexp => .inl ⟨n + 1, Nat.le_refl _, by rw [chainKeyAt_succ_eq_kdfCk_fst]; exact hexp⟩)
      fun hprev => (CompTrClosed.inv_chainKeyAt hprev).imp (fun ⟨j, hj, hx⟩ => ⟨j, Nat.le_succ_of_le hj, hx⟩) id

theorem CompTrClosed.inv_kdfCk_snd_chainKeyAt {E : Bytes → Prop} {ck₀ : Bytes} {n : Nat}
    (h : CompTrClosed E (kdfCk (chainKeyAt ck₀ n)).2) :
    E (kdfCk (chainKeyAt ck₀ n)).2 ∨ (∃ j ≤ n, E (chainKeyAt ck₀ j)) ∨ CompTrClosed E ck₀ :=
  (CompTrClosed.inv_kdfExtract_salt h).imp id CompTrClosed.inv_chainKeyAt

theorem CompTrClosed.inv_createChain_fst {E : Bytes → Prop}
    (hprk : ∀ r p s, ¬ E (kdfExtract r (DiffieHellman.dh p s))) {rk pk sk : Bytes}
    (h : CompTrClosed E (createChain rk pk sk).1) : E (createChain rk pk sk).1 ∨ CompTrClosed E rk :=
  (CompTrClosed.inv_kdfExtract_salt h).elim .inl fun h1 =>
    (CompTrClosed.inv_kdfExtract_salt h1).elim (fun e => (hprk _ _ _ e).elim) .inr

theorem CompTrClosed.inv_createChain_snd {E : Bytes → Prop}
    (hprk : ∀ r p s, ¬ E (kdfExtract r (DiffieHellman.dh p s))) {rk pk sk : Bytes}
    (h : CompTrClosed E (createChain rk pk sk).2) : E (createChain rk pk sk).2 ∨ CompTrClosed E rk :=
  (CompTrClosed.inv_kdfExtract_salt h).elim .inl fun h1 =>
    (CompTrClosed.inv_kdfExtract_salt h1).elim (fun e => (hprk _ _ _ e).elim) .inr

theorem CompTrClosed.inv_trKeyKnown {E : Bytes → Prop}
    (hcipher : ∀ p c, ¬ E (trMsgKeys p (kdfCk c).2).cipherKey)
    (hprk_hyb : ∀ p c, ¬ E (hmac p (kdfCk c).2))
    {pqSalt ck : Bytes} (h : TRKeyKnown (CompTrClosed E) (kdfCk ck).2 pqSalt) : CompTrClosed E (kdfCk ck).2 :=
  h.elim id fun hc => (CompTrClosed.inv_kdfExtract_salt hc).elim (fun e => (hcipher _ _ e).elim) fun hp =>
    (CompTrClosed.inv_kdfExtract_ikm hp).elim (fun e => (hprk_hyb _ _ e).elim) id

private theorem dh_ne_kdfExtract (pk sk s m : Bytes) : DiffieHellman.dh pk sk ≠ kdfExtract s m := fun h => by
  dsimp [DiffieHellman.dh, DiffieHellman.CanDH.dh, kdfExtract] at h
  split at h
  · split at h <;> exact DY.BytesView.pack_ne_pack_of_proj_none h
  · exact DY.BytesView.pack_ne_pack_of_proj_none h

theorem concat_ne_kdfExtract (a b s m : Bytes) : Concat.concat a b ≠ kdfExtract s m :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h
theorem litByte_ne_concat (x : UInt8) (a b : Bytes) : litByte x ≠ Concat.concat a b :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h
theorem trMsgKeys_cipherKey_ne_mkRand (pqSalt seed : Bytes) (t sz : Nat) :
    (trMsgKeys pqSalt seed).cipherKey ≠ mkRand t sz := fun h => by
  dsimp [trMsgKeys, hkdfBlock1, hmac, kdfExtract, mkRand] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h
theorem trMsgKeys_cipherKey_ne_kdfCk_fst (pqSalt seed ck : Bytes) :
    (trMsgKeys pqSalt seed).cipherKey ≠ (kdfCk ck).1 := fun h => litByte_ne_concat _ _ _ (hmac_inj h).2.symm
theorem trMsgKeys_cipherKey_ne_kdfCk_snd (pqSalt seed ck : Bytes) :
    (trMsgKeys pqSalt seed).cipherKey ≠ (kdfCk ck).2 := fun h => litByte_ne_concat _ _ _ (hmac_inj h).2.symm
theorem trMsgKeys_cipherKey_ne_createChain_fst (pqSalt ck r p sk : Bytes) :
    (trMsgKeys pqSalt (kdfCk ck).2).cipherKey ≠ (createChain r p sk).1 :=
  fun h => dh_ne_kdfExtract _ sk ck (litByte 1) (hmac_inj (hmac_inj h).1).2.symm
theorem trMsgKeys_cipherKey_ne_createChain_snd (pqSalt ck r p sk : Bytes) :
    (trMsgKeys pqSalt (kdfCk ck).2).cipherKey ≠ (createChain r p sk).2 :=
  fun h => dh_ne_kdfExtract _ sk ck (litByte 1) (hmac_inj (hmac_inj h).1).2.symm
theorem hmac_kdfCk_snd_ne_mkRand (pqSalt ck : Bytes) (t sz : Nat) :
    hmac pqSalt (kdfCk ck).2 ≠ mkRand t sz := fun h => by
  dsimp [hmac, kdfExtract, mkRand] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h
theorem hmac_kdfCk_snd_ne_kdfCk_fst (pqSalt ck ck' : Bytes) :
    hmac pqSalt (kdfCk ck).2 ≠ (kdfCk ck').1 := fun h => DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj h).2.symm
theorem hmac_kdfCk_snd_ne_kdfCk_snd (pqSalt ck ck' : Bytes) :
    hmac pqSalt (kdfCk ck).2 ≠ (kdfCk ck').2 := fun h => DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj h).2.symm
theorem hmac_kdfCk_snd_ne_createChain_fst (pqSalt ck r p sk : Bytes) :
    hmac pqSalt (kdfCk ck).2 ≠ (createChain r p sk).1 := fun h => concat_ne_kdfExtract _ _ _ _ (hmac_inj h).2.symm
theorem hmac_kdfCk_snd_ne_createChain_snd (pqSalt ck r p sk : Bytes) :
    hmac pqSalt (kdfCk ck).2 ≠ (createChain r p sk).2 := fun h => concat_ne_kdfExtract _ _ _ _ (hmac_inj h).2.symm

/-! ## Parametric Structured Exposure (`StructuredExposure`) -/

/-- Syntactic shape of keys exposed by Triple Ratchet `exposeKey` and `exposeSkipped`. -/
@[expose] def IsScheduleKey (k : Bytes) : Prop :=
  (∃ r p sk, k = (createChain r p sk).1) ∨ (∃ r p sk, k = (createChain r p sk).2) ∨
  (∃ ikm, k = (pqxdhKdf ikm).ck) ∨ (∃ c, k = (kdfCk c).1) ∨ (∃ c, k = (kdfCk c).2)

theorem IsScheduleKey.exists_kdfExtract {k : Bytes} (h : IsScheduleKey k) : ∃ s m, k = kdfExtract s m := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, _, rfl⟩

/-- Parametric structured exposure set: attacker-known or `MsgEnc`-marked random draws, initial
SPQR keys `(pqxdhKdf ikm).pqr`, and logged Triple Ratchet key exposures. -/
inductive StructuredExposure (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace) : Bytes → Prop
  | rand {ts sz : Nat} : (mkRand ts sz).AttackerKnows tr ∨ MsgEnc tr (mkRand ts sz) →
      StructuredExposure MsgEnc tr (mkRand ts sz)
  | pqr {ikm : Bytes} : StructuredExposure MsgEnc tr (pqxdhKdf ikm).pqr
  | exposedRK {s : SessionInfo} {rk : Bytes} {rIdx : Nat} :
      (∃ r p sk, rk = (createChain r p sk).1) → tr.EventLogged (TREvent.ExposedRK s rk rIdx) →
      StructuredExposure MsgEnc tr rk
  | exposedCKs {s : SessionInfo} {cks : Bytes} {n : UInt32} {rIdx : Nat} : IsScheduleKey cks →
      tr.EventLogged (TREvent.ExposedCKs s cks n rIdx) → StructuredExposure MsgEnc tr cks
  | exposedCKr {s : SessionInfo} {ckr : Bytes} {n : UInt32} {rIdx : Nat} : IsScheduleKey ckr →
      tr.EventLogged (TREvent.ExposedCKr s ckr n rIdx) → StructuredExposure MsgEnc tr ckr
  | exposedMK {s : SessionInfo} {seed : Bytes} {n : UInt32} {rIdx : Nat} :
      (∃ c, seed = (kdfCk c).2) → tr.EventLogged (TREvent.ExposedMK s seed n rIdx) →
      StructuredExposure MsgEnc tr seed

theorem StructuredExposure.exists_mkRand_or_kdfExtract {MsgEnc : ExecTrace → Bytes → Prop}
    {tr : ExecTrace} {b : Bytes} (h : StructuredExposure MsgEnc tr b) :
    (∃ ts sz, b = mkRand ts sz) ∨ (∃ s m, b = kdfExtract s m) := by
  rcases h with ⟨_⟩ | _ | ⟨⟨_, _, _, rfl⟩, _⟩ | ⟨hsk, _⟩ | ⟨hsk, _⟩ | ⟨⟨_, rfl⟩, _⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr hsk.exists_kdfExtract
  · exact .inr hsk.exists_kdfExtract
  · exact .inr ⟨_, _, rfl⟩

theorem isAtomic_structuredExposure (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace) :
    IsAtomicExposure (StructuredExposure MsgEnc tr) := fun _ hb =>
  hb.exists_mkRand_or_kdfExtract.elim (fun ⟨_, _, h⟩ => h ▸ isAtomic_mkRand _ _)
    (fun ⟨_, _, h⟩ => h ▸ isAtomic_kdfExtract _ _)

theorem StructuredExposure.mono {MsgEnc : ExecTrace → Bytes → Prop}
    (hMsgMono : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes} (h : StructuredExposure MsgEnc tr b) :
    StructuredExposure MsgEnc tr' b := by
  cases h with
  | rand hr => exact .rand (hr.imp (attackerKnows_mono hle) (hMsgMono hle))
  | pqr => exact .pqr
  | exposedRK hshape hev => exact .exposedRK hshape (CompTrace.eventLogged_mono hle hev)
  | exposedCKs hsk hev => exact .exposedCKs hsk (CompTrace.eventLogged_mono hle hev)
  | exposedCKr hsk hev => exact .exposedCKr hsk (CompTrace.eventLogged_mono hle hev)
  | exposedMK hseed hev => exact .exposedMK hseed (CompTrace.eventLogged_mono hle hev)

theorem isScheduleKey_chainKeyAt_createChain_snd (rk pk sk : Bytes) (n : Nat) :
    IsScheduleKey (chainKeyAt (createChain rk pk sk).2 n) := by
  cases n with
  | zero => exact .inr (.inl ⟨rk, pk, sk, rfl⟩)
  | succ m =>
    exact .inr (.inr (.inr (.inl ⟨chainKeyAt (createChain rk pk sk).2 m,
      chainKeyAt_succ_eq_kdfCk_fst (createChain rk pk sk).2 m⟩)))

end Symbolic.Swarm.COMPOSED.CompRatchet
