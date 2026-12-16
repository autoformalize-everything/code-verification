/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.CaseSplit -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic

/-!
# KDF Shape Inversion and Tag-Disjointness Helpers for the Own-Key Branch

Provides `kdfExtract_shape_eq_inv_c`, `consumeMessageKey_eq_some_kdfExtract`,
`recvSeed_eq_some_kdfExtract`, `KdfInputValidC`, `macKdfSafe_c_kdfExtract_inv`, and tag-disjointness
helpers used by `HmacWireMemo`, `MacInv`, and `TraceWP`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY.Libsignal.PQXDH (pqxdhLabel)

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg parseTrSignalMsg RecvChain consumeMessageKey
  lit litByte)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.CREF.TR.RecvDecStep

/-- If `(gamma' u).shape = (gamma' (kdfExtract s₁ i₁)).shape`, then `u = kdfExtract s₀ i₀` with
matching child shapes. -/
theorem kdfExtract_shape_eq_inv_c (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {u s₁ i₁ : DY.Bytes}
    (hsh : (gamma' interpretation S g u).shape =
      (gamma' interpretation S g (KdfExtract.kdfExtract s₁ i₁)).shape) :
    ∃ s₀ i₀ : DY.Bytes, (gamma' interpretation S g s₀).shape = (gamma' interpretation S g s₁).shape ∧
      (gamma' interpretation S g i₀).shape = (gamma' interpretation S g i₁).shape ∧
      u = KdfExtract.kdfExtract s₀ i₀ := by
  have hview : DY.Bytes.view? (gamma' interpretation S g u).shape DY.KdfExtract.KdfExtract.SubF =
      some { salt := (gamma' interpretation S g s₁).shape,
             ikm := (gamma' interpretation S g i₁).shape } := by
    rw [hsh, shape_kdfExtract_tr]
    exact DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF) _
  obtain ⟨s₀, i₀, hu, hs, hi⟩ :=
    Symbolic.Swarm.CREF.gamma'_view?_kdf_shape_inv interpretation S g u _ _ hview
  exact ⟨s₀, i₀, hs, hi, hu⟩

theorem consumeMessageKey_eq_some_kdfExtract
    {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c counter = some (seed, c')) :
    ∃ ck : DY.Bytes, seed = KdfExtract.kdfExtract ck (litByte 0x01) := by
  unfold consumeMessageKey at h
  split at h <;> [cases h; (split at h <;> [cases h; (split at h <;> [cases h; skip])])]
  injection h with h; injection h with hseed _; exact ⟨_, hseed.symm⟩

theorem recvSeed_eq_some_kdfExtract {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes}
    (hseed : recvSeed st msg = some seed) :
    ∃ ck : DY.Bytes, seed = KdfExtract.kdfExtract ck (litByte 0x01) := by
  unfold recvSeed at hseed
  split at hseed
  · split at hseed
    · cases hseed
    · simp only [Option.map_eq_some_iff] at hseed
      obtain ⟨⟨_, _⟩, hcmk, rfl⟩ := hseed; exact consumeMessageKey_eq_some_kdfExtract hcmk
  · cases hseed

unseal DY.Bytes in
theorem literal_ne_concat (b : ByteArray) (l r : DY.Bytes) :
    Literal.literalToBytes b ≠ Concat.concat l r :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

unseal DY.Bytes in
theorem literal_ne_trWireMsg (b : ByteArray) (v : UInt8) (rk : DY.Bytes) (c pc : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    Literal.literalToBytes b ≠ DY.TrWire.trWireMsg v rk c pc ct pq ev :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

unseal DY.Bytes in
theorem literal_ne_kdfExtract (b : ByteArray) (s i : DY.Bytes) :
    Literal.literalToBytes b ≠ KdfExtract.kdfExtract s i :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

unseal DY.Bytes in
theorem concat_ne_kdfExtract (l r s i : DY.Bytes) :
    Concat.concat l r ≠ KdfExtract.kdfExtract s i :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

theorem lit_whisperRatchet_ne_whisperMessageKeys :
    lit "WhisperRatchet" ≠ lit "WhisperMessageKeys" :=
  CompTermAlgebra.lit_whisperRatchet_ne_whisperMessageKeys

theorem pqxdhLabel_ne_whisperMessageKeys : pqxdhLabel ≠ lit "WhisperMessageKeys" :=
  CompTermAlgebra.pqxdhLabel_ne_whisperMessageKeys

abbrev parseTrSignalMsg_unpack_c := @parseTrSignalMsg_unpack

/-- Valid input shapes for an attacker-known `kdfExtract s i` on a reachable composed trace. -/
@[expose] def KdfInputValidC (T : ExecTrace) (s i : DY.Bytes) : Prop :=
  (s.AttackerKnows T ∧ i.AttackerKnows T) ∨
  i = litByte 0x01 ∨ i = litByte 0x02 ∨
  i = Concat.concat (lit "WhisperRatchet") (litByte 1) ∨
  ∃ b1, IsRatchetOrPqxdhBlock23 b1 i

theorem macKdfSafe_c_kdfExtract_inv (r₀ : ProtocolSetup) (ms : List Move) (s i : DY.Bytes)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hknows : (KdfExtract.kdfExtract s i).AttackerKnows (runTraceMoves r₀ ms)) :
    KdfInputValidC (runTraceMoves r₀ ms) s i := by
  rcases macKdfSafe_tr_kdfExtract_inv r₀ ms s i hreach hknows with h1 | ⟨h2, _⟩ | h3 | h4 | h5
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr (.inl h4)))
  · exact .inr (.inr (.inr (.inr h5)))

/-- Hypothesis excluding a collision-free received representation `t₀` from reaching `G1cOwnKeyCaseB3`
when the receiver's seed `mkSeed` is not attacker-known. -/
@[expose] def G1cAttackerBuiltSeedExcl' (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) : Prop :=
  ∀ (b : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed k_own : DY.Bytes),
    (runTraceMoves r₀ ms).Reachable reachability →
    t₀ ∈ recvRepresentations interpretation r₀ S g ms b →
    parseTrSignalMsg t₀ = some msg₀ →
    ¬RecvCollision interpretation r₀ S g ms t₀ →
    st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms) →
    recvSeed st₀ msg₀ = some mkSeed →
    ¬mkSeed.AttackerKnows (runTraceMoves r₀ ms) →
    G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own →
    False

/-- Discharges the attacker-known HMAC branch (`G1cOwnKeyCaseB3`) from `G1cAttackerBuiltSeedExcl'`. -/
theorem g1c_own_key_branch' (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b ptext : HwBytes) (hABS' : G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀)
    (st₀ : TRState) (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (mkSeed : DY.Bytes) (hseed : recvSeed st₀ msg₀ = some mkSeed) (k_own : DY.Bytes)
    (hCaseC : G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own) :
    mkSeed.AttackerKnows (runTraceMoves r₀ ms) ∨
    AuthenticDecryptRepB3_g1 interpretation r₀ S g ms b ptext msg₀ st₀ mkSeed k_own := by
  by_cases hSeedKnows : mkSeed.AttackerKnows (runTraceMoves r₀ ms)
  · exact Or.inl hSeedKnows
  · exact (hABS' b t₀ msg₀ st₀ mkSeed k_own hreach ht₀ hparse₀ hNotCol
      hst₀ hseed hSeedKnows hCaseC).elim

end Symbolic.Swarm.CREF.TR.G1
