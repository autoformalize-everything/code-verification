/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.AttackerKnowledge

/-!
# KDF Provenance Predicate and Invariant

Defines `HonestKdfOut` and `KdfInputValidProv`, instantiates `SafeCoreBase`, and proves that an
attacker-known `kdfExtract s i` at a chain-key or root-key label either has attacker-known `s` or
is a stored root/sending/receiving key (`kdfInputValidProv_of_attackerKnows_reachable`,
`kdfProv_litByte02_of_reachable`, `kdfProv_wr2_of_reachable`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (TREvent lit litByte)
open DY.Libsignal.PQXDH (pqxdhLabel)
open Symbolic.Swarm.COMPOSED.CompInv (TRStoredAt evAt_mono)
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-- `x` is the root key, sending chain key, or a receiving chain key of a stored `TRState`. -/
@[expose] def HonestKdfOut (T : ExecTrace) (x : DY.Bytes) : Prop :=
  ∃ me st idx, TRStoredAt T me st idx ∧ (x = st.rk ∨ x = st.cks ∨ ∃ c ∈ st.recv, x = c.chainKey)

/-- `KdfInputValidTR` with `HonestKdfOut` provenance in the chain-key and root-key label cases. -/
@[expose] def KdfInputValidProv (T : ExecTrace) (s i : DY.Bytes) : Prop :=
  (s.AttackerKnows T ∧ i.AttackerKnows T) ∨
  (i = litByte 0x01 ∧ ∃ j ses pk n rIdx src,
    T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (KdfExtract.kdfExtract s i) rIdx src) j) ∨
  (i = litByte 0x02 ∧ HonestKdfOut T (KdfExtract.kdfExtract s i)) ∨
  (i = Concat.concat (lit "WhisperRatchet") (litByte 1) ∧ HonestKdfOut T (KdfExtract.kdfExtract s i)) ∨
  (∃ b1, i = Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)) ∧
    HonestKdfOut T (KdfExtract.kdfExtract s i)) ∨
  (∃ b1, i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 2)) ∧
    HonestKdfOut T (KdfExtract.kdfExtract s i)) ∨
  (∃ b1, i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)))

theorem HonestKdfOut.mono {T T' : ExecTrace} (hle : T ≤ T') {x : DY.Bytes}
    (h : HonestKdfOut T x) : HonestKdfOut T' x :=
  let ⟨me, st, idx, hst, hx⟩ := h; ⟨me, st, idx, hst.mono hle, hx⟩

private theorem kdfInputValidProv_mono {T T' : ExecTrace} (hle : T ≤ T') {s i : DY.Bytes}
    (h : KdfInputValidProv T s i) : KdfInputValidProv T' s i := by
  rcases h with ⟨hs, hi⟩ | ⟨h01, j, ses, pk, n, rIdx, src, hev⟩ | ⟨h02, ho⟩ | ⟨hwr1, ho⟩ |
    ⟨b1, hwr2, ho⟩ | ⟨b1, hpq2, ho⟩ | hpq3
  · exact .inl ⟨DY.Bytes.AttackerKnows_le _ _ _ hle hs, DY.Bytes.AttackerKnows_le _ _ _ hle hi⟩
  · exact .inr (.inl ⟨h01, j, ses, pk, n, rIdx, src, evAt_mono hle hev⟩)
  · exact .inr (.inr (.inl ⟨h02, ho.mono hle⟩))
  · exact .inr (.inr (.inr (.inl ⟨hwr1, ho.mono hle⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨b1, hwr2, ho.mono hle⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b1, hpq2, ho.mono hle⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr hpq3)))))

private abbrev kdfProvSafeSpec : SafeSpec where
  PKdf := KdfInputValidProv
  kdf_mono hle h := kdfInputValidProv_mono hle h
  kdf_ak hs hi := .inl ⟨hs, hi⟩

private theorem honestOfCk {T : ExecTrace} {me : Participant} {st : DY.Libsignal.TripleRatchet.TRState}
    {idx : Nat} {x : DY.Bytes} (hst : TRStoredAt T me st idx)
    (hck : st.cks = x ∨ ∃ c ∈ st.recv, c.chainKey = x) : HonestKdfOut T x :=
  ⟨me, st, idx, hst, .inr (hck.imp Eq.symm fun ⟨c, hm, hc⟩ => ⟨c, hm, hc.symm⟩)⟩

private theorem kdfProvReachSpec : SafeReachSpec kdfProvSafeSpec :=
  SafeReachSpec.ofKdfRules
    (fun _ _ => .kdfExtract (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩)))))))
    (fun hst hrk => .kdfExtract (.inr (.inr (.inr (.inl ⟨rfl, _, _, _, hst, .inl hrk.symm⟩)))))
    (fun hst hck => .kdfExtract (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, honestOfCk hst hck⟩))))))
    (fun hst hck => .kdfExtract (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, honestOfCk hst (.inr hck)⟩)))))))
    (fun hst hck => .kdfExtract (.inr (.inr (.inl ⟨rfl, honestOfCk hst hck⟩))))
    (fun hev => .kdfExtract (.inr (.inl ⟨rfl, _, _, _, _, _, _, hev⟩)))
    (fun _ _ _ _ _ _ _ _ hmac _ => by rw [hmac]; exact .trunc8 trivial)

theorem kdfInputValidProv_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {s i : DY.Bytes} (h : (KdfExtract.kdfExtract s i).AttackerKnows T) : KdfInputValidProv T s i :=
  (safeTerm_kdfExtract_iff (S := kdfProvSafeSpec) s i).mp
    (safeTerm_of_attackerKnows_reachable kdfProvReachSpec hT h)

private theorem kdfProv_non01 {T : ExecTrace} (hT : ReachableTrace T) {s i : DY.Bytes}
    (hk : (KdfExtract.kdfExtract s i).AttackerKnows T) (h01 : i ≠ litByte 0x01)
    (hpq3 : ∀ b1, i ≠ Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3))) :
    s.AttackerKnows T ∨ HonestKdfOut T (KdfExtract.kdfExtract s i) := by
  rcases kdfInputValidProv_of_attackerKnows_reachable hT hk with
    ⟨hs, _⟩ | ⟨hi, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨_, _, ho⟩ | ⟨b1, hi⟩
  · exact .inl hs
  · exact absurd hi h01
  · exact .inr ho
  · exact .inr ho
  · exact .inr ho
  · exact .inr ho
  · exact absurd hi (hpq3 b1)

theorem kdfProv_litByte02_of_reachable {T : ExecTrace} (hT : ReachableTrace T) {s : DY.Bytes}
    (hk : (KdfExtract.kdfExtract s (litByte 0x02)).AttackerKnows T) :
    s.AttackerKnows T ∨ HonestKdfOut T (KdfExtract.kdfExtract s (litByte 0x02)) :=
  kdfProv_non01 hT hk (fun h => absurd (CompTermAlgebra.litByte_inj h) (by decide))
    fun _ h => concat_ne_literal _ _ _ h.symm

theorem kdfProv_wr2_of_reachable {T : ExecTrace} (hT : ReachableTrace T) {s b1 : DY.Bytes}
    (hk : (KdfExtract.kdfExtract s
      (Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)))).AttackerKnows T) :
    s.AttackerKnows T ∨ HonestKdfOut T (KdfExtract.kdfExtract s
      (Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)))) :=
  kdfProv_non01 hT hk (fun h => concat_ne_literal _ _ _ h) fun _ h =>
    absurd (CompTermAlgebra.litByte_inj (CompTermAlgebra.concat_inj
      (CompTermAlgebra.concat_inj h).2).2) (by decide)

end Symbolic.Swarm.CREF.TR.G1
