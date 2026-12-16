/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Specifications.Model.EquationalTheory.Kem

/-!
# Memo-Descent Helpers and DH-Hole Shape Injectivity

Provides child-to-parent memo-descent lemmas and proves DH-hole shape injectivity across distinct
32-byte random secrets (`eq_of_dh_randTerm32_shape_eq_of_ne`), opposite-parity `kdfRk` steps, and
opposite-role PQXDH input key materials (`eq_of_shape_eq_of_spineRk`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

open Symbolic.Swarm.CREF.TR.G1 (concat_injective eq_dhPk_randTerm32_of_shape_eq kdfExtract_injective)

cref_open
open DY.DiffieHellman
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (chainKeyAt kdfCk kdfRk hmac hkdfBlock1 hkdfBlock2)
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhKdf)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF (gamma'_pack_concat gamma'_pack_kdf)

/-! ## Child-to-parent memo descent -/

private theorem memo_mem_of_node_child {v : HwBytes} {self sh : DY.Bytes}
    {cs : List ConcretizedTerm} {c : ConcretizedTerm} {e : DY.Bytes × DY.Bytes × HwBytes}
    (hc : c ∈ cs) (he : e ∈ c.memo) : e ∈ (node v self sh cs).memo :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, he⟩)

theorem memo_mem_of_concat_left (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a b : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g a).memo) :
    e ∈ (gamma' i S g (DY.Concat.concat a b)).memo := by
  change e ∈ (gamma' i S g ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack).memo
  rw [gamma'_pack_concat]; exact memo_mem_of_node_child List.mem_cons_self he

theorem memo_mem_of_concat_right (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a b : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g b).memo) :
    e ∈ (gamma' i S g (DY.Concat.concat a b)).memo := by
  change e ∈ (gamma' i S g ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack).memo
  rw [gamma'_pack_concat]
  exact memo_mem_of_node_child (List.mem_cons_of_mem _ (List.mem_singleton_self _)) he

theorem memo_mem_of_kdfExtract_left (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (salt ikm : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes}
    (he : e ∈ (gamma' i S g salt).memo) :
    e ∈ (gamma' i S g (DY.KdfExtract.kdfExtract salt ikm)).memo := by
  change e ∈ (gamma' i S g ({ salt := salt, ikm := ikm } :
    DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).memo
  rw [gamma'_pack_kdf]; exact memo_mem_of_node_child List.mem_cons_self he

theorem memo_mem_of_kdfExtract_right (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (salt ikm : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes}
    (he : e ∈ (gamma' i S g ikm).memo) :
    e ∈ (gamma' i S g (DY.KdfExtract.kdfExtract salt ikm)).memo := by
  change e ∈ (gamma' i S g ({ salt := salt, ikm := ikm } :
    DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).memo
  rw [gamma'_pack_kdf]
  exact memo_mem_of_node_child (List.mem_cons_of_mem _ (List.mem_singleton_self _)) he

theorem memo_mem_of_hmac_left (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k m : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g k).memo) :
    e ∈ (gamma' i S g (hmac k m)).memo := memo_mem_of_kdfExtract_left i S g k m he

theorem memo_mem_of_hmac_right (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k m : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g m).memo) :
    e ∈ (gamma' i S g (hmac k m)).memo := memo_mem_of_kdfExtract_right i S g k m he

theorem memo_mem_of_kdfCk_fst (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ck : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g ck).memo) :
    e ∈ (gamma' i S g (kdfCk ck).1).memo := memo_mem_of_hmac_left i S g ck _ he

theorem memo_mem_of_kdfCk_snd (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ck : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g ck).memo) :
    e ∈ (gamma' i S g (kdfCk ck).2).memo := memo_mem_of_hmac_left i S g ck _ he

theorem memo_mem_of_chainKeyAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ck : DY.Bytes} {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g ck).memo) :
    ∀ n : Nat, e ∈ (gamma' i S g (chainKeyAt ck n)).memo
  | 0 => he
  | n + 1 => memo_mem_of_chainKeyAt i S g (memo_mem_of_kdfCk_fst i S g ck he) n

theorem memo_mem_of_kdfRk_fst_rk (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (rk dhOut : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g rk).memo) :
    e ∈ (gamma' i S g (kdfRk rk dhOut).1).memo :=
  memo_mem_of_hmac_left i S g _ _ (memo_mem_of_kdfExtract_left i S g rk dhOut he)

theorem memo_mem_of_kdfRk_snd_rk (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (rk dhOut : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g rk).memo) :
    e ∈ (gamma' i S g (kdfRk rk dhOut).2).memo :=
  memo_mem_of_hmac_left i S g _ _ (memo_mem_of_kdfExtract_left i S g rk dhOut he)

theorem self_mem_memo_hmac (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (salt ikm : DY.Bytes) :
    (hmac salt ikm, (gamma' i S g (hmac salt ikm)).shape, (gamma' i S g (hmac salt ikm)).bytes) ∈
      (gamma' i S g (hmac salt ikm)).memo := by
  let x : DY.KdfExtract.KdfExtract.SubF DY.Bytes := { salt := salt, ikm := ikm }
  change (x.pack, (gamma' i S g x.pack).shape, (gamma' i S g x.pack).bytes) ∈ (gamma' i S g x.pack).memo
  rw [gamma'_pack_kdf]; exact List.mem_cons_self

/-! ## DH-hole shape injectivity for distinct `randTerm 32` secrets -/

theorem dhPk_injective {sk₁ sk₂ : DY.Bytes} (h : dhPk sk₁ = dhPk sk₂) : sk₁ = sk₂ :=
  congrArg DY.DiffieHellman.DhPk.SubF.sk ((DY.BytesView.pack_inj (SubF := DY.DiffieHellman.DhPk.SubF)).mp h)

theorem randTerm32_injective {t₁ t₂ : Nat} (h : randTerm t₁ 32 = randTerm t₂ 32) : t₁ = t₂ :=
  congrArg DY.Random.Random.timestamp ((DY.BytesView.pack_inj (SubF := DY.Random.Random)).mp h)

theorem eq_randTerm32_of_shape_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : Nat) {u : DY.Bytes} (hsh : (gamma' i S g (randTerm t 32)).shape = (gamma' i S g u).shape) :
    randTerm t 32 = u :=
  dhPk_injective (eq_dhPk_randTerm32_of_shape_eq i S g t (by
    rw [Symbolic.Swarm.CREF.TR.G1.shape_dhPk_tr, Symbolic.Swarm.CREF.TR.G1.shape_dhPk_tr, hsh]))

theorem dh_pack_inj {p₁ s₁ p₂ s₂ : DY.Bytes}
    (h : (({ pk := p₁, sk := s₁ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) =
         (({ pk := p₂, sk := s₂ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)) :
    p₁ = p₂ ∧ s₁ = s₂ := by
  have hv := (DY.BytesView.pack_inj (SubF := DY.DiffieHellman.Dh.SubF)).mp h; cases hv; exact ⟨rfl, rfl⟩

theorem shape_dh_pack_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {p₁ s₁ p₂ s₂ : DY.Bytes}
    (h : (gamma' i S g (({ pk := p₁, sk := s₁ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape =
         (gamma' i S g (({ pk := p₂, sk := s₂ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape) :
    (gamma' i S g p₁).shape = (gamma' i S g p₂).shape ∧
    (gamma' i S g s₁).shape = (gamma' i S g s₂).shape := by
  have hsh : ∀ p s, (gamma' i S g (({ pk := p, sk := s } :
      DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape =
      ({ pk := (gamma' i S g p).shape, sk := (gamma' i S g s).shape } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := fun p s => by
    unfold gamma'; rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]; rfl
  rw [hsh, hsh] at h; exact dh_pack_inj h

theorem dh_eq_pack_and_or (pk' sk : DY.Bytes) :
    ∃ P S_k : DY.Bytes, dh pk' sk = ({ pk := P, sk := S_k } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack ∧
      (S_k = sk ∨ P = dhPk sk) := by
  dsimp only [CanDH.dh]
  cases pk'.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact ⟨pk', sk, rfl, .inl rfl⟩
  | some y =>
    by_cases hle : sk ≤ y.sk <;> simp only [hle, ↓reduceIte]
    · exact ⟨dhPk y.sk, sk, rfl, .inl rfl⟩
    · exact ⟨dhPk sk, y.sk, rfl, .inr rfl⟩

/-- Shape equality of DH terms with distinct 32-byte random secret keys implies term equality. -/
theorem eq_of_dh_randTerm32_shape_eq_of_ne (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pk₁' pk₂' : DY.Bytes) (t₁ t₂ : Nat) (hne : t₁ ≠ t₂)
    (hsh : (gamma' i S g (dh pk₁' (randTerm t₁ 32))).shape =
           (gamma' i S g (dh pk₂' (randTerm t₂ 32))).shape) :
    dh pk₁' (randTerm t₁ 32) = dh pk₂' (randTerm t₂ 32) := by
  obtain ⟨P₁, S₁, hd₁, hor₁⟩ := dh_eq_pack_and_or pk₁' (randTerm t₁ 32)
  obtain ⟨P₂, S₂, hd₂, hor₂⟩ := dh_eq_pack_and_or pk₂' (randTerm t₂ 32)
  rw [hd₁, hd₂] at hsh ⊢; obtain ⟨hP, hS⟩ := shape_dh_pack_inj i S g hsh
  rcases hor₁ with rfl | rfl
  · have hS₂ := eq_randTerm32_of_shape_eq i S g t₁ hS
    rcases hor₂ with rfl | rfl
    · exact (hne (randTerm32_injective hS₂)).elim
    · rw [eq_dhPk_randTerm32_of_shape_eq i S g t₂ hP.symm, hS₂]
  · have hP₂ := eq_dhPk_randTerm32_of_shape_eq i S g t₁ hP
    rcases hor₂ with rfl | rfl
    · rw [hP₂, eq_randTerm32_of_shape_eq i S g t₂ hS.symm]
    · exact (hne (randTerm32_injective (dhPk_injective hP₂))).elim

private theorem dh_randTerm32_self_of_dh_eq_of_ne {pk₁' pk₀' : DY.Bytes} {t₀ t₁ : Nat}
    (hne₀ : t₀ ≠ t₁) (hprev : dh pk₁' (randTerm t₀ 32) = dh pk₀' (randTerm t₁ 32)) :
    dh pk₁' (randTerm t₁ 32) =
      (({ pk := dhPk (randTerm t₁ 32), sk := randTerm t₁ 32 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) := by
  obtain ⟨P₀, S₀, hd₀, hor₀⟩ := dh_eq_pack_and_or pk₀' (randTerm t₁ 32); rw [hd₀] at hprev
  dsimp only [CanDH.dh] at hprev ⊢
  cases hv : pk₁'.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [hv] at hprev; obtain ⟨hP, hS⟩ := dh_pack_inj hprev
    rcases hor₀ with rfl | rfl
    · exact (hne₀ (randTerm32_injective hS)).elim
    · rw [hP] at hv
      change DY.Bytes.view? (({ sk := randTerm t₁ 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack) _ = none at hv
      rw [DY.BytesView.view_pack] at hv; cases hv
  | some y =>
    rw [hv] at hprev; dsimp only at hprev ⊢
    have hy : y.sk = randTerm t₁ 32 := by
      by_cases hle₀ : randTerm t₀ 32 ≤ y.sk <;> simp only [hle₀, ↓reduceIte] at hprev <;>
        obtain ⟨hP, hS⟩ := dh_pack_inj hprev <;> rcases hor₀ with rfl | rfl
      · exact (hne₀ (randTerm32_injective hS)).elim
      · exact dhPk_injective hP
      · exact hS
      · exact (hne₀ (randTerm32_injective (dhPk_injective hP))).elim
    rw [hy]; by_cases hle₁ : randTerm t₁ 32 ≤ randTerm t₁ 32 <;> simp only [hle₁, ↓reduceIte] <;> rfl

open ShapeModKem in
private theorem topDhSecret_shape_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {rk₁ rk₂ pk₁' pk₂' : DY.Bytes} {t₁ t₂ : Nat}
    (h₁ : TopDhSecret rk₁ pk₁' t₁) (h₂ : TopDhSecret rk₂ pk₂' t₂)
    (hrk : (gamma' i S g rk₁).shape = (gamma' i S g rk₂).shape) :
    (gamma' i S g (dh pk₁' (randTerm t₁ 32))).shape =
      (gamma' i S g (dh pk₂' (randTerm t₂ 32))).shape := by
  rcases h₁ with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rcases h₂ with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact (shape_kdfRk_fst_inj i S g hrk).2
  · exact ((shape_pqxdhKdf_ne_kdfRk i S g _ _ _).1 hrk.symm).elim
  · exact ((shape_pqxdhKdf_ne_kdfRk i S g _ _ _).1 hrk).elim
  · have hikm := shape_pqxdhKdf_rk_inj i S g hrk; unfold pqxdhIkm at hikm
    exact (shape_concat_inj i S g (shape_concat_inj i S g hikm).2).1

private theorem eq_of_rkHole_shape_eq_of_rk_shape_eq (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {b b' : Bool} {rk₁ rk₂ d₁ d₂ : DY.Bytes}
    (h₁ : RkHole b rk₁ d₁) (h₂ : RkHole b' rk₂ d₂) (hp : (b ^^ b') = true)
    (hrk : (gamma' i S g rk₁).shape = (gamma' i S g rk₂).shape)
    (hsh : (gamma' i S g d₁).shape = (gamma' i S g d₂).shape) : d₁ = d₂ := by
  have haux : ∀ {r₁ r₂ x₁ x₂ : DY.Bytes}, RkHole false r₁ x₁ → RkHole true r₂ x₂ →
      (gamma' i S g r₁).shape = (gamma' i S g r₂).shape →
      (gamma' i S g x₁).shape = (gamma' i S g x₂).shape → x₁ = x₂ := by
    rintro r₁ r₂ _ _ ⟨pk₁', t₀, t₁, rfl, htop₁, hne₀⟩ ⟨pk₂', pk₀', t₂, rfl, htop₂⟩ hr hx
    by_cases hne : t₁ ≠ t₂
    · exact eq_of_dh_randTerm32_shape_eq_of_ne i S g pk₁' pk₂' t₁ t₂ hne hx
    · have heq := Classical.not_not.mp hne; subst heq
      have hprev := eq_of_dh_randTerm32_shape_eq_of_ne i S g pk₁' pk₀' t₀ t₁ hne₀
        (topDhSecret_shape_eq i S g htop₁ htop₂ hr)
      obtain ⟨P₂, S₂, hd₂, _⟩ := dh_eq_pack_and_or pk₂' (randTerm t₁ 32)
      rw [dh_randTerm32_self_of_dh_eq_of_ne hne₀ hprev, hd₂] at hx ⊢
      obtain ⟨hP, hS⟩ := shape_dh_pack_inj i S g hx
      rw [eq_dhPk_randTerm32_of_shape_eq i S g t₁ hP, eq_randTerm32_of_shape_eq i S g t₁ hS]
  cases b <;> cases b'
  · cases hp
  · exact haux h₁ h₂ hrk hsh
  · exact (haux h₂ h₁ hrk.symm hsh.symm).symm
  · cases hp

private theorem shape_pqxdhIkm_inj_of_roleHoles (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {P_ik P_spk P_opk P_ek : Nat → Prop}
    (h_ik_spk : ∀ t, P_ik t → P_spk t → False) (h_ek_ik : ∀ t, P_ek t → P_ik t → False)
    (h_ek_spk : ∀ t, P_ek t → P_spk t → False) (h_ek_opk : ∀ t, P_ek t → P_opk t → False)
    {c c' : Bool} {a₁ b₁ e₁ a₂ b₂ e₂ ss₁ ss₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes}
    (h₁ : IkmRoleHoles P_ik P_spk P_opk P_ek c a₁ b₁ e₁ d₁)
    (h₂ : IkmRoleHoles P_ik P_spk P_opk P_ek c' a₂ b₂ e₂ d₂)
    (hp : (c ^^ c') = true) (hk₁ : ShapeModKem.KemLeaf ss₁) (hk₂ : ShapeModKem.KemLeaf ss₂)
    (h : (gamma' i S g (pqxdhIkm a₁ b₁ e₁ d₁ ss₁)).shape =
      (gamma' i S g (pqxdhIkm a₂ b₂ e₂ d₂ ss₂)).shape) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ e₁ = e₂ ∧ d₁ = d₂ ∧
    (gamma' i S g ss₁).shape = (gamma' i S g ss₂).shape := by
  have haux : ∀ {a₁ b₁ e₁ a₂ b₂ e₂ ss₁ ss₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes},
      IkmRoleHoles P_ik P_spk P_opk P_ek false a₁ b₁ e₁ d₁ →
      IkmRoleHoles P_ik P_spk P_opk P_ek true a₂ b₂ e₂ d₂ →
      ShapeModKem.KemLeaf ss₁ → ShapeModKem.KemLeaf ss₂ →
      (gamma' i S g (pqxdhIkm a₁ b₁ e₁ d₁ ss₁)).shape =
        (gamma' i S g (pqxdhIkm a₂ b₂ e₂ d₂ ss₂)).shape →
      a₁ = a₂ ∧ b₁ = b₂ ∧ e₁ = e₂ ∧ d₁ = d₂ ∧
        (gamma' i S g ss₁).shape = (gamma' i S g ss₂).shape := by
    rintro _ _ _ _ _ _ ss₁ ss₂ d₁ d₂
      ⟨⟨pa₁, ta₁, rfl, ha₁⟩, ⟨pb₁, tb₁, rfl, hb₁⟩, ⟨pe₁, te₁, rfl, he₁⟩, hd₁⟩
      ⟨⟨pa₂, ta₂, rfl, ha₂⟩, ⟨pb₂, tb₂, rfl, hb₂⟩, ⟨pe₂, te₂, rfl, he₂⟩, hd₂⟩ hk₁' hk₂' h'
    unfold pqxdhIkm at h'
    obtain ⟨_, h1⟩ := ShapeModKem.shape_concat_inj i S g h'
    obtain ⟨sha, h2⟩ := ShapeModKem.shape_concat_inj i S g h1
    obtain ⟨shb, h3⟩ := ShapeModKem.shape_concat_inj i S g h2
    obtain ⟨she, h4⟩ := ShapeModKem.shape_concat_inj i S g h3
    have ha := eq_of_dh_randTerm32_shape_eq_of_ne i S g pa₁ pa₂ ta₁ ta₂
      (fun h => h_ik_spk ta₁ ha₁ (h ▸ ha₂)) sha
    have hb := eq_of_dh_randTerm32_shape_eq_of_ne i S g pb₁ pb₂ tb₁ tb₂
      (fun h => h_ek_ik tb₁ hb₁ (h ▸ hb₂)) shb
    have he := eq_of_dh_randTerm32_shape_eq_of_ne i S g pe₁ pe₂ te₁ te₂
      (fun h => h_ek_spk te₁ he₁ (h ▸ he₂)) she
    cases d₁ with
    | none =>
      cases d₂ with
      | none => exact ⟨ha, hb, he, rfl, h4⟩
      | some _ => exact (ShapeModKem.shape_kemLeaf_ne_concat i S g hk₁' h4).elim
    | some v₁ =>
      cases d₂ with
      | none => exact (ShapeModKem.shape_kemLeaf_ne_concat i S g hk₂' h4.symm).elim
      | some v₂ =>
        obtain ⟨shd, hss⟩ := ShapeModKem.shape_concat_inj i S g h4
        rcases hd₁ v₁ rfl with ⟨pd₁, td₁, rfl, hdv₁⟩
        rcases hd₂ v₂ rfl with ⟨pd₂, td₂, rfl, hdv₂⟩
        have hdv := eq_of_dh_randTerm32_shape_eq_of_ne i S g pd₁ pd₂ td₁ td₂
          (fun h => h_ek_opk td₁ hdv₁ (h ▸ hdv₂)) shd
        exact ⟨ha, hb, he, congrArg some hdv, hss⟩
  cases c <;> cases c'
  · cases hp
  · exact haux h₁ h₂ hk₁ hk₂ h
  · obtain ⟨ha, hb, he, hd, hss⟩ := haux h₂ h₁ hk₂ hk₁ h.symm
    exact ⟨ha.symm, hb.symm, he.symm, hd.symm, hss.symm⟩
  · cases hp

/-! ## `SpineRk` inversion and peel invariant -/

section SpineRkInv
open ShapeModKem

local macro "sp_ne" h:term : tactic =>
  `(tactic| exact ($h (congrArg (fun u => (gamma' _ _ _ u).shape) ‹_›)).elim)

local macro "sp_ne_sym" h:term : tactic =>
  `(tactic| exact ($h (congrArg (fun u => (gamma' _ _ _ u).shape) (Eq.symm ‹_›))).elim)

private theorem spineRk_kdfRk_fst_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {B : Bool → DY.Bytes → Prop} {b : Bool} {r d : DY.Bytes}
    (h : SpineRk B b (kdfRk r d).1) : SpineRk B (!b) r ∧ RkHole (!b) r d := by
  generalize hx : (kdfRk r d).1 = x at h; cases h with
  | hsRk _ => sp_ne_sym (shape_pqxdhKdf_ne_kdfRk i S g _ r d).1
  | hsCk _ => sp_ne_sym (shape_pqxdhKdf_ne_kdfRk i S g _ r d).2.2.1
  | rkStep1 hr hd => obtain ⟨rfl, rfl⟩ := kdfExtract_injective (kdfExtract_injective hx).1; rw [Bool.not_not]; exact ⟨hr, hd⟩
  | rkStep2 _ _ => sp_ne shape_kdfRk_fst_ne_snd i S g r d _ _
  | ckStep1 _ => sp_ne (shape_kdfRk_ne_kdfCk i S g r d _).1
  | ckStep2 _ => sp_ne (shape_kdfRk_ne_kdfCk i S g r d _).2.1

theorem spineRk_kdfRk_snd_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {B : Bool → DY.Bytes → Prop} {b : Bool} {r d : DY.Bytes}
    (h : SpineRk B b (kdfRk r d).2) : SpineRk B (!b) r ∧ RkHole (!b) r d := by
  generalize hx : (kdfRk r d).2 = x at h; cases h with
  | hsRk _ => sp_ne_sym (shape_pqxdhKdf_ne_kdfRk i S g _ r d).2.1
  | hsCk _ => sp_ne_sym (shape_pqxdhKdf_ne_kdfRk i S g _ r d).2.2.2
  | rkStep1 _ _ => sp_ne_sym shape_kdfRk_fst_ne_snd i S g _ _ r d
  | rkStep2 hr hd => obtain ⟨rfl, rfl⟩ := kdfExtract_injective (kdfExtract_injective hx).1; rw [Bool.not_not]; exact ⟨hr, hd⟩
  | ckStep1 _ => sp_ne (shape_kdfRk_ne_kdfCk i S g r d _).2.2.1
  | ckStep2 _ => sp_ne (shape_kdfRk_ne_kdfCk i S g r d _).2.2.2

theorem spineRk_kdfCk_fst_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {B : Bool → DY.Bytes → Prop} {b : Bool} {c : DY.Bytes} (h : SpineRk B b (kdfCk c).1) :
    SpineRk B b c := by
  generalize hx : (kdfCk c).1 = x at h; cases h with
  | hsRk _ => sp_ne_sym (shape_pqxdhKdf_ne_kdfCk i S g _ c).1
  | hsCk _ => sp_ne_sym (shape_pqxdhKdf_ne_kdfCk i S g _ c).2.2.1
  | rkStep1 _ _ => sp_ne_sym (shape_kdfRk_ne_kdfCk i S g _ _ c).1
  | rkStep2 _ _ => sp_ne_sym (shape_kdfRk_ne_kdfCk i S g _ _ c).2.2.1
  | ckStep1 hc => obtain ⟨rfl, _⟩ := kdfExtract_injective hx; exact hc
  | ckStep2 _ => sp_ne shape_kdfCk_fst_ne_snd i S g c _

theorem spineRk_kdfCk_snd_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {B : Bool → DY.Bytes → Prop} {b : Bool} {c : DY.Bytes} (h : SpineRk B b (kdfCk c).2) :
    SpineRk B b c := by
  generalize hx : (kdfCk c).2 = x at h; cases h with
  | hsRk _ => sp_ne_sym (shape_pqxdhKdf_ne_kdfCk i S g _ c).2.1
  | hsCk _ => sp_ne_sym (shape_pqxdhKdf_ne_kdfCk i S g _ c).2.2.2
  | rkStep1 _ _ => sp_ne_sym (shape_kdfRk_ne_kdfCk i S g _ _ c).2.1
  | rkStep2 _ _ => sp_ne_sym (shape_kdfRk_ne_kdfCk i S g _ _ c).2.2.2
  | ckStep1 _ => sp_ne_sym shape_kdfCk_fst_ne_snd i S g _ c
  | ckStep2 hc => obtain ⟨rfl, _⟩ := kdfExtract_injective hx; exact hc

theorem spineRk_pqxdhKdf_rk_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {B : Bool → DY.Bytes → Prop} {b : Bool} {m : DY.Bytes} (h : SpineRk B b (pqxdhKdf m).rk) :
    B b m := by
  generalize hx : (pqxdhKdf m).rk = x at h; cases h with
  | hsRk hm => obtain ⟨rfl⟩ := (kdfExtract_injective (kdfExtract_injective hx).1).2; exact hm
  | hsCk _ => sp_ne shape_pqxdhKdf_rk_ne_ck i S g m _
  | rkStep1 _ _ => sp_ne (shape_pqxdhKdf_ne_kdfRk i S g m _ _).1
  | rkStep2 _ _ => sp_ne (shape_pqxdhKdf_ne_kdfRk i S g m _ _).2.1
  | ckStep1 _ => sp_ne (shape_pqxdhKdf_ne_kdfCk i S g m _).1
  | ckStep2 _ => sp_ne (shape_pqxdhKdf_ne_kdfCk i S g m _).2.1

private theorem spineRk_pqxdhKdf_ck_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {B : Bool → DY.Bytes → Prop} {b : Bool} {m : DY.Bytes}
    (h : SpineRk B b (pqxdhKdf m).ck) : B b m := by
  generalize hx : (pqxdhKdf m).ck = x at h; cases h with
  | hsRk _ => sp_ne_sym shape_pqxdhKdf_rk_ne_ck i S g _ m
  | hsCk hm => obtain ⟨rfl⟩ := (kdfExtract_injective (kdfExtract_injective hx).1).2; exact hm
  | rkStep1 _ _ => sp_ne (shape_pqxdhKdf_ne_kdfRk i S g m _ _).2.2.1
  | rkStep2 _ _ => sp_ne (shape_pqxdhKdf_ne_kdfRk i S g m _ _).2.2.2
  | ckStep1 _ => sp_ne (shape_pqxdhKdf_ne_kdfCk i S g m _).2.2.1
  | ckStep2 _ => sp_ne (shape_pqxdhKdf_ne_kdfCk i S g m _).2.2.2

end SpineRkInv

private theorem dh_ne_pack_cl {F : Type → Type} [SubBytesFunctor F] [BytesFunctor.Has F]
    (p s : DY.Bytes) (x : F DY.Bytes)
    (hnone : (BytesView.pack x : DY.Bytes).view? DY.DiffieHellman.Dh.SubF = none) :
    dh p s ≠ BytesView.pack x := fun h => by
  obtain ⟨P, S_k, hd, _⟩ := dh_eq_pack_and_or p s; rw [hd] at h
  have hv := congrArg (fun u : DY.Bytes => u.view? DY.DiffieHellman.Dh.SubF) h
  rw [DY.BytesView.view_pack, hnone] at hv; cases hv

private theorem concat_ne_kemLeaf_cl {l r x : DY.Bytes} (hk : ShapeModKem.KemLeaf x) :
    DY.Concat.concat l r ≠ x := by
  rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun h => DY.BytesView.pack_ne_pack_of_proj_none h

private def DeadLeaf (x : DY.Bytes) : Prop :=
  (∀ k m, x ≠ hmac k m) ∧ (∀ r, x ≠ DY.Concat.concat DY.Libsignal.PQXDH.discontinuity r) ∧
  (∀ p s, x ≠ dh p s)

private def PeelInv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (B : Bool → DY.Bytes → Prop) (x₁ x₂ : DY.Bytes) : Prop :=
  (∃ b₁ b₂ : Bool, (b₁ ^^ b₂) = true ∧ SpineRk B b₁ x₁ ∧ SpineRk B b₂ x₂ ∧
    (gamma' i S g x₁).shape = (gamma' i S g x₂).shape) ∨
  (∃ c₁ c₂ : Bool, (c₁ ^^ c₂) = true ∧ B c₁ x₁ ∧ B c₂ x₂ ∧
    (gamma' i S g x₁).shape = (gamma' i S g x₂).shape) ∨
  (∃ p s : DY.Bytes, x₁ = dh p s ∧ x₁ = x₂) ∨ DeadLeaf x₁

private theorem peelInv_of_peel (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {P_ik P_spk P_opk P_ek : Nat → Prop} {B : Bool → DY.Bytes → Prop}
    (h_ik_spk : ∀ t, P_ik t → P_spk t → False) (h_ek_ik : ∀ t, P_ek t → P_ik t → False)
    (h_ek_spk : ∀ t, P_ek t → P_spk t → False) (h_ek_opk : ∀ t, P_ek t → P_opk t → False)
    (hB : ∀ c m, B c m → ∃ a b e d ss,
      m = pqxdhIkm a b e d ss ∧ IkmRoleHoles P_ik P_spk P_opk P_ek c a b e d ∧ ShapeModKem.KemLeaf ss)
    {b b' : Bool} {u₀ v₀ : DY.Bytes} (hp₀ : (b ^^ b') = true)
    (hu₀ : SpineRk B b u₀) (hv₀ : SpineRk B b' v₀)
    (hsh₀ : (gamma' i S g u₀).shape = (gamma' i S g v₀).shape)
    {x₁ x₂ : DY.Bytes} (hP : SpineIkm.Peel u₀ v₀ x₁ x₂) : PeelInv i S g B x₁ x₂ := by
  have hnot : ∀ x y : Bool, ((!x) ^^ (!y)) = (x ^^ y) := by decide
  have hhmac : ∀ {k m y}, PeelInv i S g B (hmac k m) y →
      ∃ b₁ b₂ : Bool, (b₁ ^^ b₂) = true ∧ SpineRk B b₁ (hmac k m) ∧ SpineRk B b₂ y ∧
        (gamma' i S g (hmac k m)).shape = (gamma' i S g y).shape := by
    rintro k m y (h1 | ⟨c₁, _, _, hB₁, _, _⟩ | ⟨p, s, hd, _⟩ | hk)
    · exact h1
    · obtain ⟨_, _, _, _, _, heq, _, _⟩ := hB c₁ _ hB₁
      exact (DY.BytesView.pack_ne_pack_of_proj_none heq).elim
    · exact (dh_ne_pack_cl p s ({ salt := k, ikm := m } : DY.KdfExtract.KdfExtract.SubF _)
        (DY.BytesView.view?_pack_eq_none _ _) hd.symm).elim
    · exact (hk.1 k m rfl).elim
  have hsp_hmac : ∀ {b x}, SpineRk B b x → ∃ k m, x = hmac k m := by
    intro b x h; cases h <;> exact ⟨_, _, rfl⟩
  have hikm : ∀ {a b c s y} {d : Option DY.Bytes}, PeelInv i S g B (pqxdhIkm a b c d s) y →
      ∃ c₁ c₂ : Bool, (c₁ ^^ c₂) = true ∧ B c₁ (pqxdhIkm a b c d s) ∧ B c₂ y ∧
        (gamma' i S g (pqxdhIkm a b c d s)).shape = (gamma' i S g y).shape := by
    rintro a b c s y d (⟨b₁, _, _, hsp₁, _, _⟩ | h2 | ⟨p, sk, hd, _⟩ | hk)
    · obtain ⟨k, m, heq⟩ := hsp_hmac hsp₁
      exact (DY.BytesView.pack_ne_pack_of_proj_none heq.symm).elim
    · exact h2
    · exact (dh_ne_pack_cl p sk ({ lhs := _, rhs := _ } : DY.Concat.Concat.SubF _)
        (DY.BytesView.view?_pack_eq_none _ _) hd.symm).elim
    · exact (hk.2.1 _ rfl).elim
  have hdead_kem : ∀ {x}, ShapeModKem.KemLeaf x → DeadLeaf x := fun hk =>
    ⟨fun _ _ h => by rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact DY.BytesView.pack_ne_pack_of_proj_none h.symm,
     fun _ h => concat_ne_kemLeaf_cl hk h.symm,
     fun p s h => by rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
       exact dh_ne_pack_cl p s _ (DY.BytesView.view?_pack_eq_none _ _) h.symm⟩
  have hrkR : ∀ {b₁ b₂ : Bool} {r₁ r₂ d₁ d₂ : DY.Bytes}, (b₁ ^^ b₂) = true →
      RkHole (!b₁) r₁ d₁ → RkHole (!b₂) r₂ d₂ →
      (gamma' i S g r₁).shape = (gamma' i S g r₂).shape →
      (gamma' i S g d₁).shape = (gamma' i S g d₂).shape → PeelInv i S g B d₁ d₂ := by
    intro b₁ b₂ r₁ r₂ d₁ d₂ hp hd₁ hd₂ hrk hdh
    have heq := eq_of_rkHole_shape_eq_of_rk_shape_eq i S g hd₁ hd₂ ((hnot b₁ b₂).trans hp) hrk hdh
    cases b₁ <;> { obtain ⟨pk', _, _, hd, _⟩ := hd₁; exact .inr (.inr (.inl ⟨pk', _, hd, heq⟩)) }
  have hikmEq : ∀ {a₁ b₁ e₁ s₁ a₂ b₂ e₂ s₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes},
      PeelInv i S g B (pqxdhIkm a₁ b₁ e₁ d₁ s₁) (pqxdhIkm a₂ b₂ e₂ d₂ s₂) →
      ∃ c₁ : Bool, ∃ a₁' b₁' e₁' d₁' ss₁' d₂',
        pqxdhIkm a₁ b₁ e₁ d₁ s₁ = pqxdhIkm a₁' b₁' e₁' d₁' ss₁' ∧
        IkmRoleHoles P_ik P_spk P_opk P_ek c₁ a₁' b₁' e₁' d₁' ∧ ShapeModKem.KemLeaf ss₁' ∧
        a₁ = a₂ ∧ b₁ = b₂ ∧ e₁ = e₂ ∧
        (∀ v₁ v₂, d₁ = some v₁ → d₂ = some v₂ →
          ∃ v₁' v₂', d₁' = some v₁' ∧ d₂' = some v₂' ∧ v₁ = v₁' ∧ v₁' = v₂' ∧ v₂ = v₂') := by
    intro a₁ b₁ e₁ s₁ a₂ b₂ e₂ s₂ d₁ d₂ hP'
    obtain ⟨c₁, c₂, hp, hB₁, hB₂, hsh⟩ := hikm hP'
    obtain ⟨a₁', b₁', e₁', d₁', ss₁', heq₁, hr₁, hk₁⟩ := hB c₁ _ hB₁
    obtain ⟨a₂', b₂', e₂', d₂', ss₂', heq₂, hr₂, hk₂⟩ := hB c₂ _ hB₂
    have ha₁ := (concat_injective (concat_injective heq₁).2).1
    have hb₁ := (concat_injective (concat_injective (concat_injective heq₁).2).2).1
    have he₁ := (concat_injective (concat_injective (concat_injective (concat_injective heq₁).2).2).2).1
    have hrest₁ := (concat_injective (concat_injective (concat_injective (concat_injective heq₁).2).2).2).2
    have ha₂ := (concat_injective (concat_injective heq₂).2).1
    have hb₂ := (concat_injective (concat_injective (concat_injective heq₂).2).2).1
    have he₂ := (concat_injective (concat_injective (concat_injective (concat_injective heq₂).2).2).2).1
    have hrest₂ := (concat_injective (concat_injective (concat_injective (concat_injective heq₂).2).2).2).2
    rw [heq₁, heq₂] at hsh
    obtain ⟨heq_a, heq_b, heq_e, heq_d, _⟩ := shape_pqxdhIkm_inj_of_roleHoles i S g
      h_ik_spk h_ek_ik h_ek_spk h_ek_opk hr₁ hr₂ hp hk₁ hk₂ hsh
    refine ⟨c₁, a₁', b₁', e₁', d₁', ss₁', d₂', heq₁, hr₁, hk₁,
      ha₁.trans (heq_a.trans ha₂.symm), hb₁.trans (heq_b.trans hb₂.symm),
      he₁.trans (heq_e.trans he₂.symm), fun v₁ v₂ hd₁ hd₂ => ?_⟩
    subst hd₁ hd₂
    cases hd₁' : d₁' with
    | none => rw [hd₁'] at hrest₁; exact (concat_ne_kemLeaf_cl hk₁ hrest₁).elim
    | some v₁' =>
      cases hd₂' : d₂' with
      | none => rw [hd₂'] at hrest₂; exact (concat_ne_kemLeaf_cl hk₂ hrest₂).elim
      | some v₂' =>
        rw [hd₁'] at hrest₁; rw [hd₂'] at hrest₂; rw [hd₁', hd₂', Option.some.injEq] at heq_d
        exact ⟨v₁', v₂', rfl, rfl, (concat_injective hrest₁).1, heq_d, (concat_injective hrest₂).1⟩
  induction hP with
  | refl => exact .inl ⟨b, b', hp₀, hu₀, hv₀, hsh₀⟩
  | rk1L _ ih =>
    obtain ⟨b₁, b₂, hp, hsp₁, hsp₂, hsh⟩ := hhmac ih
    exact .inl ⟨!b₁, !b₂, (hnot b₁ b₂).trans hp, (spineRk_kdfRk_fst_inv i S g hsp₁).1,
      (spineRk_kdfRk_fst_inv i S g hsp₂).1, (ShapeModKem.shape_kdfRk_fst_inj i S g hsh).1⟩
  | rk1R _ ih =>
    obtain ⟨b₁, b₂, hp, hsp₁, hsp₂, hsh⟩ := hhmac ih
    obtain ⟨hrk, hdh⟩ := ShapeModKem.shape_kdfRk_fst_inj i S g hsh
    exact hrkR hp (spineRk_kdfRk_fst_inv i S g hsp₁).2 (spineRk_kdfRk_fst_inv i S g hsp₂).2 hrk hdh
  | rk2L _ ih =>
    obtain ⟨b₁, b₂, hp, hsp₁, hsp₂, hsh⟩ := hhmac ih
    exact .inl ⟨!b₁, !b₂, (hnot b₁ b₂).trans hp, (spineRk_kdfRk_snd_inv i S g hsp₁).1,
      (spineRk_kdfRk_snd_inv i S g hsp₂).1, (ShapeModKem.shape_kdfRk_snd_inj i S g hsh).1⟩
  | rk2R _ ih =>
    obtain ⟨b₁, b₂, hp, hsp₁, hsp₂, hsh⟩ := hhmac ih
    obtain ⟨hrk, hdh⟩ := ShapeModKem.shape_kdfRk_snd_inj i S g hsh
    exact hrkR hp (spineRk_kdfRk_snd_inv i S g hsp₁).2 (spineRk_kdfRk_snd_inv i S g hsp₂).2 hrk hdh
  | ck1 _ ih =>
    obtain ⟨b₁, b₂, hp, hsp₁, hsp₂, hsh⟩ := hhmac ih
    exact .inl ⟨b₁, b₂, hp, spineRk_kdfCk_fst_inv i S g hsp₁, spineRk_kdfCk_fst_inv i S g hsp₂,
      ShapeModKem.shape_kdfCk_fst_inj i S g hsh⟩
  | ck2 _ ih =>
    obtain ⟨b₁, b₂, hp, hsp₁, hsp₂, hsh⟩ := hhmac ih
    exact .inl ⟨b₁, b₂, hp, spineRk_kdfCk_snd_inv i S g hsp₁, spineRk_kdfCk_snd_inv i S g hsp₂,
      ShapeModKem.shape_kdfCk_snd_inj i S g hsh⟩
  | hsRk _ ih =>
    obtain ⟨b₁, b₂, hp, hsp₁, hsp₂, hsh⟩ := hhmac ih
    exact .inr (.inl ⟨b₁, b₂, hp, spineRk_pqxdhKdf_rk_inv i S g hsp₁,
      spineRk_pqxdhKdf_rk_inv i S g hsp₂, ShapeModKem.shape_pqxdhKdf_rk_inj i S g hsh⟩)
  | hsCk _ ih =>
    obtain ⟨b₁, b₂, hp, hsp₁, hsp₂, hsh⟩ := hhmac ih
    exact .inr (.inl ⟨b₁, b₂, hp, spineRk_pqxdhKdf_ck_inv i S g hsp₁,
      spineRk_pqxdhKdf_ck_inv i S g hsp₂, ShapeModKem.shape_pqxdhKdf_ck_inj i S g hsh⟩)
  | ikmDh1 _ ih =>
    obtain ⟨c₁, _, _, _, _, _, _, heq₁, hr₁, _, heq, _⟩ := hikmEq ih
    have ha₁ := (concat_injective (concat_injective heq₁).2).1
    cases c₁ <;> { obtain ⟨pk', _, hd, _⟩ := hr₁.1; exact .inr (.inr (.inl ⟨pk', _, ha₁.trans hd, heq⟩)) }
  | ikmDh2 _ ih =>
    obtain ⟨c₁, _, _, _, _, _, _, heq₁, hr₁, _, _, heq, _⟩ := hikmEq ih
    have hb₁ := (concat_injective (concat_injective (concat_injective heq₁).2).2).1
    cases c₁ <;> { obtain ⟨pk', _, hd, _⟩ := hr₁.2.1; exact .inr (.inr (.inl ⟨pk', _, hb₁.trans hd, heq⟩)) }
  | ikmDh3 _ ih =>
    obtain ⟨c₁, _, _, _, _, _, _, heq₁, hr₁, _, _, _, heq, _⟩ := hikmEq ih
    have he₁ := (concat_injective (concat_injective (concat_injective (concat_injective heq₁).2).2).2).1
    cases c₁ <;> { obtain ⟨pk', _, hd, _⟩ := hr₁.2.2.1; exact .inr (.inr (.inl ⟨pk', _, he₁.trans hd, heq⟩)) }
  | ikmDh4 _ ih =>
    obtain ⟨c₁, _, _, _, _, _, _, _, hr₁, _, _, _, _, hd⟩ := hikmEq ih
    obtain ⟨v₁', _, hd₁', _, hv₁, hvv, hv₂⟩ := hd _ _ rfl rfl
    cases c₁ <;> (
      obtain ⟨pk', _, hdh, _⟩ := hr₁.2.2.2 v₁' hd₁'
      exact .inr (.inr (.inl ⟨pk', _, hv₁.trans hdh, hv₁.trans (hvv.trans hv₂.symm)⟩)))
  | @ikmKem _ _ _ _ _ _ _ _ d₁_opt _ _ ih =>
    obtain ⟨role₁, _, _, hB₁, _, _⟩ := hikm ih
    obtain ⟨_, _, _, d₁', ss₁', heq₁, hr₁, hk₁⟩ := hB role₁ _ hB₁
    have hrest₁ := (concat_injective (concat_injective (concat_injective (concat_injective heq₁).2).2).2).2
    refine .inr (.inr (.inr ?_))
    cases d₁_opt with
    | none =>
      cases hd₁' : d₁' with
      | none => rw [hd₁'] at hrest₁; dsimp only at hrest₁; exact hrest₁ ▸ hdead_kem hk₁
      | some v₁ =>
        rw [hd₁'] at hrest₁; dsimp only at hrest₁
        cases role₁ <;> {
          obtain ⟨pk', t, hd, _⟩ := hr₁.2.2.2 v₁ hd₁'; rw [hd] at hrest₁
          exact hrest₁ ▸ ⟨fun _ _ h => DY.BytesView.pack_ne_pack_of_proj_none h.symm,
            fun _ h => dh_ne_pack_cl pk' (randTerm t 32) ({ lit := _ } : DY.Literal.Literal.SubF _)
              (DY.BytesView.view?_pack_eq_none _ _) (concat_injective h).1,
            fun p s h => dh_ne_pack_cl p s ({ lhs := _, rhs := _ } : DY.Concat.Concat.SubF _)
              (DY.BytesView.view?_pack_eq_none _ _) h.symm⟩ }
    | some _ =>
      cases hd₁' : d₁' with
      | none => rw [hd₁'] at hrest₁; exact (concat_ne_kemLeaf_cl hk₁ hrest₁).elim
      | some _ => rw [hd₁'] at hrest₁; exact (concat_injective hrest₁).2 ▸ hdead_kem hk₁

private theorem peelInv_of_dh {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {P_ik P_spk P_opk P_ek : Nat → Prop} {B : Bool → DY.Bytes → Prop}
    (hB : ∀ c m, B c m → ∃ a b e d ss,
      m = pqxdhIkm a b e d ss ∧ IkmRoleHoles P_ik P_spk P_opk P_ek c a b e d ∧ ShapeModKem.KemLeaf ss)
    {p s y : DY.Bytes} (h : PeelInv i S g B (dh p s) y) : dh p s = y := by
  rcases h with ⟨_, _, _, hsp₁, _, _⟩ | ⟨c₁, _, _, hB₁, _, _⟩ | ⟨_, _, _, heq⟩ | hk
  · have hsp_hmac : ∀ {b x}, SpineRk B b x → ∃ k m, x = hmac k m := by
      intro b x h; cases h <;> exact ⟨_, _, rfl⟩
    obtain ⟨k, m, heq⟩ := hsp_hmac hsp₁
    exact (dh_ne_pack_cl p s ({ salt := k, ikm := m } : DY.KdfExtract.KdfExtract.SubF _)
      (DY.BytesView.view?_pack_eq_none _ _) heq).elim
  · obtain ⟨_, _, _, _, _, heq, _, _⟩ := hB c₁ _ hB₁
    exact (dh_ne_pack_cl p s ({ lhs := _, rhs := _ } : DY.Concat.Concat.SubF _)
      (DY.BytesView.view?_pack_eq_none _ _) heq).elim
  · exact heq
  · exact (hk.2.2 p s rfl).elim

theorem hdh_of_spineRk (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {P_ik P_spk P_opk P_ek : Nat → Prop} {B : Bool → DY.Bytes → Prop}
    (h_ik_spk : ∀ t, P_ik t → P_spk t → False) (h_ek_ik : ∀ t, P_ek t → P_ik t → False)
    (h_ek_spk : ∀ t, P_ek t → P_spk t → False) (h_ek_opk : ∀ t, P_ek t → P_opk t → False)
    (hB : ∀ c m, B c m → ∃ a b e d ss,
      m = pqxdhIkm a b e d ss ∧ IkmRoleHoles P_ik P_spk P_opk P_ek c a b e d ∧ ShapeModKem.KemLeaf ss)
    {b b' : Bool} {u₀ v₀ : DY.Bytes} (hp₀ : (b ^^ b') = true) (hu₀ : SpineRk B b u₀)
    (hv₀ : SpineRk B b' v₀) (hsh₀ : (gamma' i S g u₀).shape = (gamma' i S g v₀).shape)
    (d₁ d₂ : DY.Bytes) (hP : SpineIkm.Peel u₀ v₀ d₁ d₂) (hd₁ : SpineIkm.DhHole d₁) : d₁ = d₂ := by
  obtain ⟨_, _, rfl, _⟩ := hd₁
  exact peelInv_of_dh hB (peelInv_of_peel i S g h_ik_spk h_ek_ik h_ek_spk h_ek_opk hB hp₀ hu₀ hv₀ hsh₀ hP)

/-! ## Spine shape injectivity for `SpineRk` -/

theorem eq_of_shape_eq_of_spineRk (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {P_ik P_spk P_opk P_ek : Nat → Prop} {B : Bool → DY.Bytes → Prop}
    (h_ik_spk : ∀ t, P_ik t → P_spk t → False) (h_ek_ik : ∀ t, P_ek t → P_ik t → False)
    (h_ek_spk : ∀ t, P_ek t → P_spk t → False) (h_ek_opk : ∀ t, P_ek t → P_opk t → False)
    (hB : ∀ c m, B c m → ∃ a b e d ss,
      m = pqxdhIkm a b e d ss ∧ IkmRoleHoles P_ik P_spk P_opk P_ek c a b e d ∧ ShapeModKem.KemLeaf ss)
    {b b' : Bool} {u₀ v₀ : DY.Bytes}
    (hkem : ∀ (c c' : Bool) (a b e : DY.Bytes) (d : Option DY.Bytes) (ss₁ ss₂ : DY.Bytes),
      SpineIkm.PeelKdf u₀ v₀ (pqxdhIkm a b e d ss₁) (pqxdhIkm a b e d ss₂) →
      B c (pqxdhIkm a b e d ss₁) → B c' (pqxdhIkm a b e d ss₂) → (c ^^ c') = true →
      (gamma' i S g ss₁).shape = (gamma' i S g ss₂).shape → ss₁ = ss₂)
    (hu₀ : SpineRk B b u₀) (hv₀ : SpineRk B b' v₀)
    (hsh₀ : (gamma' i S g u₀).shape = (gamma' i S g v₀).shape) (hp₀ : (b ^^ b') = true) :
    u₀ = v₀ := by
  have toR : ∀ {c u}, SpineRk B c u → SpineIkm.SpineR (fun d => ∃ p s, d = dh p s) B c u := by
    intro c u hu; induction hu with
    | hsRk h => exact .hsRk h
    | hsCk h => exact .hsCk h
    | @rkStep1 c _ _ _ hd ih =>
      exact .rkStep1 ih (by cases c <;> [obtain ⟨p, _, _, rfl, -⟩ := hd; obtain ⟨p, _, _, rfl, -⟩ := hd] <;> exact ⟨p, _, rfl⟩)
    | @rkStep2 c _ _ _ hd ih =>
      exact .rkStep2 ih (by cases c <;> [obtain ⟨p, _, _, rfl, -⟩ := hd; obtain ⟨p, _, _, rfl, -⟩ := hd] <;> exact ⟨p, _, rfl⟩)
    | ckStep1 _ ih => exact .ckStep1 ih
    | ckStep2 _ ih => exact .ckStep2 ih
  refine SpineIkm.eq_of_shape_eq_of_spineR_peel
    (by rintro _ _ hP ⟨_, _, rfl⟩ _ _
        exact peelInv_of_dh hB (peelInv_of_peel i S g h_ik_spk h_ek_ik h_ek_spk h_ek_opk hB hp₀ hu₀ hv₀ hsh₀ hP))
    (fun c c' m₁ m₂ hP hm₁ hm₂ hp hsh => by
      rcases hB c m₁ hm₁ with ⟨a₁, b₁, e₁, d₁, ss₁, rfl, hr₁, hk₁⟩
      rcases hB c' m₂ hm₂ with ⟨a₂, b₂, e₂, d₂, ss₂, rfl, hr₂, hk₂⟩
      obtain ⟨rfl, rfl, rfl, rfl, hss⟩ :=
        shape_pqxdhIkm_inj_of_roleHoles i S g h_ik_spk h_ek_ik h_ek_spk h_ek_opk hr₁ hr₂ hp hk₁ hk₂ hsh
      rw [hkem c c' a₁ b₁ e₁ d₁ ss₁ ss₂ hP hm₁ hm₂ hp hss])
    (toR hu₀) (toR hv₀) .refl hsh₀ hp₀

end Symbolic.Swarm.CREF.TR.G1.Spine
