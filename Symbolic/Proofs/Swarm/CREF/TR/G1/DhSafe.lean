/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman

/-!
# Attacker-Known Diffie-Hellman Inversion (`DhSafe`)

Instantiates `SafeCoreBase` to prove `dhPack_attackerKnows_inv`, `dhPk_attackerKnows_inv`, and
`agree_attackerKnows_inv` on reachable composed traces.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.DiffieHellman
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

private abbrev dhSafeSpec : SafeSpec where
  PDhPk T sk := sk.AttackerKnows T ∨ ∃ n, sk = randTerm n 32
  PDh T x := ∃ p0 s0, x.pack = DiffieHellman.dh p0 s0 ∧ p0.AttackerKnows T ∧ s0.AttackerKnows T
  dhPk_mono hle h := h.imp (DY.Bytes.AttackerKnows_le _ _ _ hle) id
  dh_mono hle h :=
    let ⟨p0, s0, heq, hp, hs⟩ := h
    ⟨p0, s0, heq, DY.Bytes.AttackerKnows_le _ _ _ hle hp, DY.Bytes.AttackerKnows_le _ _ _ hle hs⟩
  dhPk_ak hsk := .inl hsk
  dh_ak heq hpk hsk := ⟨_, _, heq, hpk, hsk⟩

private theorem dhSafeReachSpec : SafeReachSpec dhSafeSpec :=
  SafeReachSpec.ofTrueKdf (fun _ _ _ => trivial) (fun _ t => .inr ⟨t, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hmac _ => by rw [hmac]; exact .trunc8 trivial)

unseal DY.Bytes in
private theorem dhSafe_dh_pack_inv {T : ExecTrace} {pk₀ sk₀ : DY.Bytes}
    (h : SafeTerm dhSafeSpec T (({ pk := pk₀, sk := sk₀ } : DiffieHellman.Dh.SubF DY.Bytes).pack)) :
    (pk₀.AttackerKnows T ∧ sk₀.AttackerKnows T) ∨
    (∃ c : DY.Bytes, pk₀ = DiffieHellman.dhPk c ∧ c.AttackerKnows T ∧
      (DiffieHellman.dhPk sk₀).AttackerKnows T) := by
  obtain ⟨p0, s0, heq, hp0, hs0⟩ := (safeTerm_dh_iff (S := dhSafeSpec) { pk := pk₀, sk := sk₀ }).mp h
  unfold DiffieHellman.CanDH.dh instCanDHBytes at heq; dsimp only at heq
  have hpack := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF p0
  rcases hv : p0.view? DY.DiffieHellman.DhPk.SubF with _ | ⟨⟨a0⟩⟩
  · rw [hv] at heq; dsimp only at heq
    injection pack_inj heq with h1 h2; subst h1; subst h2; exact .inl ⟨hp0, hs0⟩
  · rw [hv] at hpack heq; dsimp only at hpack heq
    split at heq <;>
      (injection pack_inj heq with h1 h2; subst h1; subst h2; rw [← hpack] at hp0) <;>
      [exact .inl ⟨hp0, hs0⟩; exact .inr ⟨s0, rfl, hs0, hp0⟩]

/-- If `{ pk := pk, sk := sk }.pack` is attacker-known on a reachable trace `T`, then either `pk`
and `sk` are attacker-known, or `pk = dhPk c` with `c` and `dhPk sk` attacker-known. -/
theorem dhPack_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T) {pk sk : DY.Bytes}
    (hk : (({ pk := pk, sk := sk } : DiffieHellman.Dh.SubF DY.Bytes).pack).AttackerKnows T) :
    (pk.AttackerKnows T ∧ sk.AttackerKnows T) ∨
    (∃ c, pk = DiffieHellman.dhPk c ∧ c.AttackerKnows T ∧ (DiffieHellman.dhPk sk).AttackerKnows T) :=
  dhSafe_dh_pack_inv (safeTerm_of_attackerKnows_reachable dhSafeReachSpec hT hk)

/-- If `DiffieHellman.dhPk z` is attacker-known on a reachable trace `T`, then either
`z.AttackerKnows T` or `z = randTerm n 32` for some `n`. -/
theorem dhPk_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T) {z : DY.Bytes}
    (hk : (DiffieHellman.dhPk z).AttackerKnows T) :
    z.AttackerKnows T ∨ ∃ n, z = randTerm n 32 :=
  ((safeTerm_dhPk_iff (S := dhSafeSpec) z).mp
    (safeTerm_of_attackerKnows_reachable dhSafeReachSpec hT hk)).2

unseal DY.Bytes in
theorem agree_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T)
    {pk sk : DY.Bytes} (hk : (DY.Libsignal.PQXDH.agree pk sk).AttackerKnows T) :
    ((X25519.normalizeX25519Key pk).AttackerKnows T ∧ sk.AttackerKnows T) ∨
    (∃ c, X25519.normalizeX25519Key pk = DiffieHellman.dhPk c ∧ c.AttackerKnows T ∧
      (DiffieHellman.dhPk sk).AttackerKnows T) := by
  have h := safeTerm_of_attackerKnows_reachable dhSafeReachSpec hT hk
  set pk' := X25519.normalizeX25519Key pk
  unfold DY.Libsignal.PQXDH.agree DiffieHellman.CanDH.dh instCanDHBytes at h; dsimp only at h
  have hpack := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk'
  rcases hv : pk'.view? DY.DiffieHellman.DhPk.SubF with _ | ⟨⟨a⟩⟩
  · rw [hv] at h; exact dhSafe_dh_pack_inv h
  · rw [hv] at hpack h; dsimp only at hpack h
    have hpk_eq : pk' = dhPk a := hpack.symm
    split at h
    · rcases dhSafe_dh_pack_inv h with ⟨hp, hs⟩ | ⟨s0, h1, h2, h3⟩
      · exact .inl ⟨hpk_eq ▸ hp, hs⟩
      · exact .inr ⟨s0, hpk_eq.trans h1, h2, h3⟩
    · rcases dhSafe_dh_pack_inv h with ⟨h1, h2⟩ | ⟨s0, h1, h2, h3⟩
      · exact .inr ⟨a, hpk_eq, h2, h1⟩
      · exact .inl ⟨hpk_eq ▸ h3, (dhPk_inj h1) ▸ h2⟩

end Symbolic.Swarm.CREF.TR.G1
