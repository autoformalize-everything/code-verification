/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac

/-!
# HMAC-Wire KDF Inversion with Memo Export

Proves `hmac_wire_attackerKnows_inv_memo`: when a received MAC `msg₀.mac = Trunc.trunc8 inp₀` has
attacker-known `inp₀` matching the receiver's `hmac` shape under `(salt₁, seed₁)`, three-stage KDF
inversion yields attacker-known `salt₀` and `seed₀` matching the shapes of `salt₁` and `seed₁`
whose `kdfExtract salt₀ seed₀` and `seed₀` memos lie in `(gamma' t₀).memo`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg parseTrSignalMsg trMsgKeys hmac lit litByte)
open DY DY.Comparse
open DY.Libsignal (HwBytes)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR.G1.Spine (memo_mem_of_concat_right memo_mem_of_kdfExtract_left
  memo_mem_of_kdfExtract_right)

theorem memo_mem_of_trunc8 (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g x).memo) :
    e ∈ (gamma' i S g (Trunc.trunc8 x)).memo := by
  unfold gamma' at he ⊢
  rw [show Trunc.trunc8 x = ({ input := x } : DY.Trunc.Trunc8.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g)]
  simp [concretizeTrunc, node, he]

theorem memo_mem_of_parse_mac (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {t inp : DY.Bytes} {msg : TRSignalMsg} (hparse : parseTrSignalMsg t = some msg)
    (hmac : msg.mac = Trunc.trunc8 inp) {e : DY.Bytes × DY.Bytes × HwBytes}
    (he : e ∈ (gamma' i S g inp).memo) : e ∈ (gamma' i S g t).memo := by
  rw [parseTrSignalMsg_eq_concat hparse, hmac]
  exact memo_mem_of_concat_right i S g _ _ (memo_mem_of_trunc8 i S g _ he)

private theorem shape_litByte_hm (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (b : UInt8) : (gamma' i S g (litByte b)).shape = litByte b := shape_literalToBytes i S g _

private theorem shape_lit_hm (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (s : String) : (gamma' i S g (lit s)).shape = lit s := shape_literalToBytes i S g _

private theorem shape_pqxdh_hm (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    (gamma' i S g DY.Libsignal.PQXDH.pqxdhLabel).shape = DY.Libsignal.PQXDH.pqxdhLabel :=
  shape_literalToBytes i S g _

private theorem kdf_ak_of_concat2_shape (i : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability) {s m a b c : DY.Bytes}
    (hak : (KdfExtract.kdfExtract s m).AttackerKnows (runTraceMoves r₀ ms))
    (hsh : (gamma' i S g m).shape = Concat.concat a (Concat.concat b c))
    (h23 : ∀ b1, IsRatchetOrPqxdhBlock23 b1 m → False) :
    s.AttackerKnows (runTraceMoves r₀ ms) := by
  rcases macKdfSafe_c_kdfExtract_inv r₀ ms s m hreach hak with
    ⟨hs, _⟩ | rfl | rfl | rfl | ⟨b1, h⟩
  · exact hs
  · rw [shape_litByte_hm] at hsh; exact (literal_ne_concat _ _ _ hsh).elim
  · rw [shape_litByte_hm] at hsh; exact (literal_ne_concat _ _ _ hsh).elim
  · rw [shape_concat_tr] at hsh
    have h2 := (concat_injective hsh).2; rw [shape_litByte_hm] at h2
    exact (literal_ne_concat _ _ _ h2).elim
  · exact (h23 b1 h).elim

/-- Three-stage KDF shape and memo-inclusion inversion for an attacker-known HMAC input over a seed
of the form `KdfExtract.kdfExtract ck₁ (litByte 0x01)`. -/
theorem hmac_wire_attackerKnows_inv_memo_kdf (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (salt₁ seed₁ peerIk myIk inp₀ : DY.Bytes)
    (hseed_kdf : ∃ ck₁ : DY.Bytes, seed₁ = KdfExtract.kdfExtract ck₁ (litByte 0x01))
    (hmac₀ : msg₀.mac = Trunc.trunc8 inp₀) (hinp_ak : inp₀.AttackerKnows (runTraceMoves r₀ ms))
    (hsh : (gamma' interpretation S g inp₀).shape = (gamma' interpretation S g
      (hmac (trMsgKeys salt₁ seed₁).macKey
        (Concat.concat peerIk (Concat.concat myIk msg₀.wire)))).shape) :
    ∃ salt₀ seed₀ : DY.Bytes,
      salt₀.AttackerKnows (runTraceMoves r₀ ms) ∧ seed₀.AttackerKnows (runTraceMoves r₀ ms) ∧
      (gamma' interpretation S g salt₀).shape = (gamma' interpretation S g salt₁).shape ∧
      (gamma' interpretation S g seed₀).shape = (gamma' interpretation S g seed₁).shape ∧
      (∀ e ∈ (gamma' interpretation S g (KdfExtract.kdfExtract salt₀ seed₀)).memo,
        e ∈ (gamma' interpretation S g t₀).memo) ∧
      (∀ e ∈ (gamma' interpretation S g seed₀).memo, e ∈ (gamma' interpretation S g t₀).memo) := by
  obtain ⟨x₀, _, _, hpack, _, _, _⟩ := parseTrSignalMsg_unpack_c hparse₀
  obtain ⟨s₀, i₀, hs₀_sh, hi₀_sh, hinp_eq⟩ := kdfExtract_shape_eq_inv_c interpretation S g hsh
  rw [shape_concat_tr, shape_concat_tr] at hi₀_sh
  have hs₀_ak := kdf_ak_of_concat2_shape interpretation r₀ S g ms hreach (hinp_eq ▸ hinp_ak) hi₀_sh
    fun _ h => by
      rcases h with rfl | rfl | rfl <;>
      · rw [shape_concat_tr, shape_concat_tr] at hi₀_sh
        have h3 := (concat_injective (concat_injective hi₀_sh).2).2
        rw [shape_litByte_hm, hpack, show x₀.pack = DY.TrWire.trWireMsg x₀.version
          x₀.senderRatchetKey x₀.counter x₀.previousCounter x₀.ciphertext x₀.pqRatchet
          x₀.encodingVariation from rfl, shape_trWireMsg_tr] at h3
        exact literal_ne_trWireMsg _ _ _ _ _ _ _ _ h3
  obtain ⟨prk₀, info₂₀, hprk₀_sh, hinfo₂₀_sh, hs₀_eq⟩ :=
    kdfExtract_shape_eq_inv_c interpretation S g hs₀_sh
  rw [shape_concat_tr, shape_concat_tr] at hinfo₂₀_sh
  have hprk₀_ak := kdf_ak_of_concat2_shape interpretation r₀ S g ms hreach (hs₀_eq ▸ hs₀_ak)
    hinfo₂₀_sh fun _ h => by
      rcases h with rfl | rfl | rfl <;>
      · rw [shape_concat_tr, shape_concat_tr] at hinfo₂₀_sh
        have h2 := (concat_injective (concat_injective hinfo₂₀_sh).2).1
        rw [shape_lit_hm] at h2
        first | (rw [shape_lit_hm] at h2; exact lit_whisperRatchet_ne_whisperMessageKeys h2)
              | (rw [shape_pqxdh_hm] at h2; exact pqxdhLabel_ne_whisperMessageKeys h2)
  obtain ⟨salt₀, seed₀, hsalt₀_sh, hseed₀_sh, hprk₀_eq⟩ :=
    kdfExtract_shape_eq_inv_c interpretation S g hprk₀_sh
  obtain ⟨ck₁, rfl⟩ := hseed_kdf
  have hseed₀_kdf := hseed₀_sh.trans (shape_kdfExtract_tr interpretation S g ck₁ (litByte 0x01))
  have hboth : salt₀.AttackerKnows (runTraceMoves r₀ ms) ∧
      seed₀.AttackerKnows (runTraceMoves r₀ ms) := by
    rcases macKdfSafe_c_kdfExtract_inv r₀ ms salt₀ seed₀ hreach (hprk₀_eq ▸ hprk₀_ak) with
      h | rfl | rfl | rfl | ⟨_, h | h | h⟩
    · exact h
    · rw [shape_litByte_hm] at hseed₀_kdf; exact (literal_ne_kdfExtract _ _ _ hseed₀_kdf).elim
    · rw [shape_litByte_hm] at hseed₀_kdf; exact (literal_ne_kdfExtract _ _ _ hseed₀_kdf).elim
    · rw [shape_concat_tr] at hseed₀_kdf; exact (concat_ne_kdfExtract _ _ _ _ hseed₀_kdf).elim
    all_goals (rw [h, shape_concat_tr] at hseed₀_kdf; exact (concat_ne_kdfExtract _ _ _ _ hseed₀_kdf).elim)
  have hmemo_prk : ∀ e ∈ (gamma' interpretation S g (KdfExtract.kdfExtract salt₀ seed₀)).memo,
      e ∈ (gamma' interpretation S g t₀).memo := fun _ he =>
    memo_mem_of_parse_mac interpretation S g hparse₀ hmac₀ (by
      rw [hinp_eq, hs₀_eq]
      exact memo_mem_of_kdfExtract_left interpretation S g _ _
        (memo_mem_of_kdfExtract_left interpretation S g _ _ (hprk₀_eq ▸ he)))
  exact ⟨salt₀, seed₀, hboth.1, hboth.2, hsalt₀_sh, hseed₀_sh, hmemo_prk,
    fun e he => hmemo_prk e (memo_mem_of_kdfExtract_right interpretation S g _ _ he)⟩

theorem hmac_wire_attackerKnows_inv_memo (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (st₁ : TRState)
    (salt₁ seed₁ peerIk myIk inp₀ : DY.Bytes) (hseed₁ : recvSeed st₁ msg₀ = some seed₁)
    (hmac₀ : msg₀.mac = Trunc.trunc8 inp₀) (hinp_ak : inp₀.AttackerKnows (runTraceMoves r₀ ms))
    (hsh : (gamma' interpretation S g inp₀).shape = (gamma' interpretation S g
      (hmac (trMsgKeys salt₁ seed₁).macKey
        (Concat.concat peerIk (Concat.concat myIk msg₀.wire)))).shape) :
    ∃ salt₀ seed₀ : DY.Bytes,
      salt₀.AttackerKnows (runTraceMoves r₀ ms) ∧ seed₀.AttackerKnows (runTraceMoves r₀ ms) ∧
      (gamma' interpretation S g salt₀).shape = (gamma' interpretation S g salt₁).shape ∧
      (gamma' interpretation S g seed₀).shape = (gamma' interpretation S g seed₁).shape ∧
      (∀ e ∈ (gamma' interpretation S g (KdfExtract.kdfExtract salt₀ seed₀)).memo,
        e ∈ (gamma' interpretation S g t₀).memo) ∧
      (∀ e ∈ (gamma' interpretation S g seed₀).memo, e ∈ (gamma' interpretation S g t₀).memo) :=
  hmac_wire_attackerKnows_inv_memo_kdf interpretation r₀ S g ms hreach t₀ msg₀ hparse₀
    salt₁ seed₁ peerIk myIk inp₀ (recvSeed_eq_some_kdfExtract hseed₁) hmac₀ hinp_ak hsh

end Symbolic.Swarm.CREF.TR.G1
