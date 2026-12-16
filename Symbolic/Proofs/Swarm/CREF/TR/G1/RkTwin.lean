/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
public import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac

/-!
# Root-Key Shape Twin Elimination

Proves `rkTwinStored` and `rkTwin`: any two stored root keys with equal shapes are equal, and a
stored root key with the same shape as an honest intermediate root node (`RkInter`) is equal to it
whenever Alice/Bob PQXDH root twins are ruled out (`AliceBobTwin`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open DY DY.Comparse DY.DiffieHellman DY.Libsignal.TripleRatchet Symbolic.Swarm.CREF.TR
open DY.Libsignal.TripleRatchet (createChain)
open DY.Libsignal.PQXDH (HandshakeKeys pqxdhKdf)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED.CompTrace Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompInv (spqrInv_of_reachable)
open Symbolic.Swarm.CREF.TR.RecvDecStep (shape_kdfExtract_tr)

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

private theorem shape_createChain_fst_inj {r₁ k₁ s₁ r₂ k₂ s₂ : DY.Bytes}
    (h : (gamma' i S g (createChain r₁ k₁ s₁).1).shape =
      (gamma' i S g (createChain r₂ k₂ s₂).1).shape) :
    (gamma' i S g r₁).shape = (gamma' i S g r₂).shape ∧
    (gamma' i S g (DiffieHellman.dh (X25519.normalizeX25519Key k₁) s₁)).shape =
      (gamma' i S g (DiffieHellman.dh (X25519.normalizeX25519Key k₂) s₂)).shape :=
  ShapeModKem.shape_kdfExtract_inj i S g (ShapeModKem.shape_kdfExtract_inj i S g h).1

private theorem dh_rand_shape_split {k₁ k₂ : DY.Bytes} {t₁ t₂ : Nat}
    (h : (gamma' i S g (DiffieHellman.dh k₁ (randTerm t₁ 32))).shape =
      (gamma' i S g (DiffieHellman.dh k₂ (randTerm t₂ 32))).shape) :
    t₁ = t₂ ∨ (k₁ = dhPk (randTerm t₂ 32) ∧ k₂ = dhPk (randTerm t₁ 32)) := by
  rcases notRandDhPkShape_or_eq_dhPk_randTerm32 i S g k₂ with hnr | ⟨_, rfl⟩
  · exact .inl (dh_shape_eq_of_notRandDhPkShape i S g hnr h).2
  · obtain ⟨-, heq⟩ := dh_eq_of_shape_eq_dh_dhPk_randTerm32 i S g h
    rcases CompTermAlgebra.dh_eq_dh_dhPk_cases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact .inl (randTerm_timestamp_inj h2)
    · exact .inr ⟨h1, by rw [randTerm_timestamp_inj h2]⟩

private theorem stored_parent {T : ExecTrace} (hT : ReachableTrace T)
    {p : Participant} {st : TRState} {i₀ : Nat} (h : TRStateStoredAt p st i₀ T) :
    ∃ s, st.dhs = randTerm s 32 ∧ ∃ y k, st.rk = (createChain y k (randTerm s 32)).1 ∧
      (RkInter T k y ∨ ∃ keys, AliceDoneKeys T keys ∧ y = keys.rk) := by
  obtain ⟨s, -, hdhs, -⟩ := trStateStoredAt_rk_createChain hT h
  refine ⟨s, hdhs, ?_⟩
  rcases rkHist_of_stored hT h with
    (⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, j, hev, heq⟩ |
      ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, j, t, idx, pk, hev, hspk, heq⟩) |
    ⟨p', st', i', pk, -, hst', heq⟩
  · exact ⟨keys.rk, spk, by rw [heq, hdhs],
      .inr ⟨keys, ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, j, hev⟩, rfl⟩⟩
  · exact ⟨(createChain keys.rk pk (randTerm t 32)).1, pk, by rw [heq, hdhs],
      .inl (.inr ⟨keys, t, b, idx, ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, j, hev⟩, hspk, rfl⟩)⟩
  · exact ⟨(createChain st'.rk pk st'.dhs).1, pk, by rw [heq, hdhs],
      .inl (.inl ⟨p', st', i', hst', rfl⟩)⟩

private theorem rkInter_parent {T : ExecTrace} (hT : ReachableTrace T) {pk x : DY.Bytes}
    (h : RkInter T pk x) :
    ∃ s r, x = (createChain r pk (randTerm s 32)).1 ∧
      ((∃ (p : Participant) (st : TRState) (i₀ : Nat), TRStateStoredAt p st i₀ T ∧
          st.dhs = randTerm s 32 ∧ r = st.rk) ∨
        (∃ (keys : HandshakeKeys) (b : Participant) (idx : Nat), BobDoneKeys T keys ∧
          CompTrace.PQXDHStoredAt T b { kind := .signedPrekey, sk := randTerm s 32 } idx ∧
          r = keys.rk)) := by
  rcases h with ⟨p, st, i₀, hst, rfl⟩ | ⟨keys, t, b, idx, hk, hspk, rfl⟩
  · obtain ⟨s, -, hdhs, -⟩ := trStateStoredAt_rk_createChain hT hst
    exact ⟨s, st.rk, by rw [hdhs], .inl ⟨p, st, i₀, hst, hdhs, rfl⟩⟩
  · exact ⟨t, keys.rk, rfl, .inr ⟨keys, b, idx, hk, hspk, rfl⟩⟩

theorem rkTwinStored {T : ExecTrace} (hT : ReachableTrace T) : RkTwinStoredStmt i S g T := by
  intro p₁ p₂ st₁ st₂ i₁ i₂ _ _ h₁ h₂ _ _ hsh
  obtain ⟨a, -, hdhs₁, _, _, hlt₁, hrk₁⟩ := trStateStoredAt_rk_createChain hT h₁
  obtain ⟨b, -, hdhs₂, _, _, hlt₂, hrk₂⟩ := trStateStoredAt_rk_createChain hT h₂
  rw [hrk₁, hrk₂] at hsh
  rcases dh_rand_shape_split i S g (shape_createChain_fst_inj i S g hsh).2 with hab | ⟨hk₁, hk₂⟩
  · subst hab; exact stored_rk_eq_of_dhs_eq hT h₁ h₂ (hdhs₁.trans hdhs₂.symm)
  · have := hlt₁ b hk₁; have := hlt₂ a hk₂; omega

private theorem rkTwin_core {T : ExecTrace} (hT : ReachableTrace T) (hAB : AliceBobTwin i S g T)
    (n : Nat) :
    ∀ {p₁ : Participant} {st₁ : TRState} {i₁ s₁ : Nat} {pk x t₁ t₂ : DY.Bytes},
      st₁.dhs = randTerm s₁ 32 → s₁ < n → TRStateStoredAt p₁ st₁ i₁ T → RkInter T pk x →
      (∀ e ∈ (gamma' i S g st₁.rk).memo, e ∈ (gamma' i S g t₁).memo) →
      (∀ e ∈ (gamma' i S g x).memo, e ∈ (gamma' i S g t₂).memo) →
      (gamma' i S g st₁.rk).shape = (gamma' i S g x).shape → st₁.rk = x := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro p₁ st₁ i₁ s₁ pk x t₁ t₂ hs₁ hlt h₁ hx hm₁ hm₂ hsh
    obtain ⟨s₁', hdhs₁, y, k, hrk₁, hy⟩ := stored_parent hT h₁
    have hss : s₁' = s₁ := randTerm_timestamp_inj (hdhs₁.symm.trans hs₁)
    rw [hss] at hdhs₁ hrk₁
    obtain ⟨s₀, r₀, rfl, hr₀⟩ := rkInter_parent hT hx
    rw [hrk₁] at hsh hm₁ ⊢
    have hmemo : ∀ {r k s t}, (∀ e ∈ (gamma' i S g (createChain r k s).1).memo,
        e ∈ (gamma' i S g t).memo) → ∀ e ∈ (gamma' i S g r).memo, e ∈ (gamma' i S g t).memo :=
      fun hm e he => hm e (memo_mem_of_kdfExtract_left i S g _ _
        (memo_mem_of_kdfExtract_left i S g _ _ he))
    have hm₁' := hmemo hm₁; have hm₂' := hmemo hm₂
    obtain ⟨hsh_r, hsh_dh⟩ := shape_createChain_fst_inj i S g hsh
    rcases dh_rand_shape_split i S g hsh_dh with hst | ⟨hk₁, hk₂⟩
    · rw [← hst] at hr₀
      rcases hr₀ with ⟨p₀, st₀, i₀, h₀, hdhs₀, rfl⟩ | ⟨_, _, _, -, hspk, -⟩
      · have hrk := stored_rk_eq_of_dhs_eq hT h₁ h₀ (hdhs₁.trans hdhs₀.symm)
        rw [hrk₁] at hrk; rw [← hrk] at hsh_r
        have h3 := congrArg CompRatchet.saltDepth hsh_r
        change CompRatchet.saltDepth _ = CompRatchet.saltDepth (gamma' i S g
          (KdfExtract.kdfExtract (KdfExtract.kdfExtract y _) _)).shape at h3
        rw [shape_kdfExtract_tr, shape_kdfExtract_tr, CompRatchet.saltDepth_kdfExtract,
          CompRatchet.saltDepth_kdfExtract] at h3; omega
      · exact absurd hdhs₁ (stored_dhs_ne_spkSk hT h₁ hspk)
    · have hcross : ∀ {u k₁ k₂ a b}, X25519.normalizeX25519Key k₁ = dhPk b →
          X25519.normalizeX25519Key k₂ = dhPk a → (createChain u k₁ a).1 = (createChain u k₂ b).1 :=
        fun h₁ h₂ => by unfold createChain DY.X25519.agree; rw [h₁, h₂, DiffieHellman.dh_commutes]
      rcases hr₀ with ⟨p₀, st₀, i₀, h₀, hdhs₀, rfl⟩ | ⟨keysB, _, _, hkB, _, rfl⟩
      · have hlt₀ : s₀ < s₁ := stored_peer_lt hT h₁ (rk1 := y) hdhs₁ (by rw [hdhs₁]; exact hrk₁) hk₁
        rcases hy with hyI | ⟨keysA, hkA, rfl⟩
        · rw [ih hdhs₀ (by omega) h₀ hyI hm₂' hm₁' hsh_r.symm]; exact hcross hk₁ hk₂
        · obtain ⟨_, rfl⟩ := aliceDoneKeys_pqxdh hT hkA
          obtain ⟨_, -, _, _, hrk₀, -⟩ := stored_parent hT h₀
          rw [hrk₀] at hsh_r
          exact ((ShapeModKem.shape_pqxdhKdf_ne_kdfRk i S g _ _ _).1 hsh_r).elim
      · rcases hy with hyI | ⟨keysA, hkA, rfl⟩
        · obtain ⟨_, rfl⟩ := doneKeys_pqxdh hT (.inr hkB)
          obtain ⟨_, _, rfl, -⟩ := rkInter_parent hT hyI
          exact ((ShapeModKem.shape_pqxdhKdf_ne_kdfRk i S g _ _ _).1 hsh_r.symm).elim
        · rw [hAB hkA hkB hm₁' hm₂' hsh_r]; exact hcross hk₁ hk₂

theorem rkTwin {T : ExecTrace} (hT : ReachableTrace T) (hAB : AliceBobTwin i S g T) :
    RkTwinStmt i S g T := by
  intro p₁ st₁ i₁ pk x t₁ t₂ h₁ hx hm₁ hm₂ hsh
  obtain ⟨s, -, hdhs, -⟩ := trStateStoredAt_rk_createChain hT h₁
  exact rkTwin_core i S g hT hAB (s + 1) hdhs (Nat.lt_succ_self s) h₁ hx hm₁ hm₂ hsh

end Symbolic.Swarm.CREF.TR.G1.Spine
