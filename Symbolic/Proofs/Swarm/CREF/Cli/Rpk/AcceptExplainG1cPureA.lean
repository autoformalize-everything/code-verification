/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.MacInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkSpine -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeel
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood

/-!
# HKDF Shape Alignment and Spine Lemmas for Pre-Key Own-Key Exclusion

Proves `gamma'` shape injectivity and disjointness for `hkdfBlock1`, `hkdfBlock2`, `kdfCk`, and
`ckOut`, establishes `SpineRk` inversion and monotonicity along `chainKeyAt`, and defines `BobQ`
for Bob's pre-key receive chain.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg RecvChain createChain chainKeyAt
  consumeMessageKey hmac hkdfBlock1 hkdfBlock2 kdfCk lit litByte zeroSalt)
open DY.Libsignal.PQXDH (HandshakeKeys pqxdhKdf pqxdhLabel)
open Symbolic.Swarm.CREF.MacInv Symbolic.Swarm.CREF.TR.G1 Symbolic.Swarm.CREF.TR.G1.Spine

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

@[expose] def ckOut : Bool → DY.Bytes → DY.Bytes
  | false, x => x
  | true, x => (kdfCk x).2

theorem createChain_snd_eq (rk pk sk : DY.Bytes) : (createChain rk pk sk).2 =
    hkdfBlock2 (hmac rk (DiffieHellman.dh (X25519.normalizeX25519Key pk) sk)) (lit "WhisperRatchet") :=
  rfl

theorem pqxdhKdf_rk_eq (ikm : DY.Bytes) :
    (pqxdhKdf ikm).rk = hkdfBlock1 (hmac zeroSalt ikm) pqxdhLabel := rfl

theorem pqxdhKdf_ck_eq (ikm : DY.Bytes) :
    (pqxdhKdf ikm).ck = hkdfBlock2 (hmac zeroSalt ikm) pqxdhLabel := rfl

theorem hkdfBlock1_inj {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {p₁ l₁ p₂ l₂ : DY.Bytes}
    (h : (gamma' i S g (hkdfBlock1 p₁ l₁)).shape = (gamma' i S g (hkdfBlock1 p₂ l₂)).shape) :
    (gamma' i S g p₁).shape = (gamma' i S g p₂).shape ∧
      (gamma' i S g l₁).shape = (gamma' i S g l₂).shape := by
  rw [shape_hkdfBlock1, shape_hkdfBlock1] at h
  exact Spine.hkdfBlock1_inj h

theorem hkdfBlock2_inj {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {p₁ l₁ p₂ l₂ : DY.Bytes}
    (h : (gamma' i S g (hkdfBlock2 p₁ l₁)).shape = (gamma' i S g (hkdfBlock2 p₂ l₂)).shape) :
    (gamma' i S g p₁).shape = (gamma' i S g p₂).shape ∧
      (gamma' i S g l₁).shape = (gamma' i S g l₂).shape := by
  rw [shape_hkdfBlock2, shape_hkdfBlock2] at h
  exact Spine.hkdfBlock2_inj h

theorem ckOut_ne_hkdfBlock1 {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (b : Bool) (p l p' l' : DY.Bytes) :
    ∀ j, (gamma' i S g (ckOut b (chainKeyAt (hkdfBlock2 p l) j))).shape ≠
      (gamma' i S g (hkdfBlock1 p' l')).shape := fun j h => by
  have h' : (gamma' i S g (Spine.ckOut b (chainKeyAt (hkdfBlock2 p l) j))).shape =
      (gamma' i S g (hkdfBlock1 p' l')).shape := by cases b <;> exact h
  rw [shape_ckOut_chainKeyAt_hkdfBlock2, shape_hkdfBlock1] at h'
  exact Spine.ckOut_ne_hkdfBlock1 b _ _ _ _ j h'

theorem ckOut_align {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {p₁ l₁ p₂ l₂ : DY.Bytes} {b₁ b₂ : Bool} {j₁ j₂ : Nat}
    (h : (gamma' i S g (ckOut b₁ (chainKeyAt (hkdfBlock2 p₁ l₁) j₁))).shape =
      (gamma' i S g (ckOut b₂ (chainKeyAt (hkdfBlock2 p₂ l₂) j₂))).shape) :
    b₁ = b₂ ∧ j₁ = j₂ ∧
      (gamma' i S g (hkdfBlock2 p₁ l₁)).shape = (gamma' i S g (hkdfBlock2 p₂ l₂)).shape := by
  have h' : (gamma' i S g (Spine.ckOut b₁ (chainKeyAt (hkdfBlock2 p₁ l₁) j₁))).shape =
      (gamma' i S g (Spine.ckOut b₂ (chainKeyAt (hkdfBlock2 p₂ l₂) j₂))).shape := by
    cases b₁ <;> cases b₂ <;> exact h
  rw [shape_ckOut_chainKeyAt_hkdfBlock2, shape_ckOut_chainKeyAt_hkdfBlock2] at h'
  obtain ⟨hb, hj, hr⟩ := Spine.ckOut_align h'
  exact ⟨hb, hj, by rw [shape_hkdfBlock2, shape_hkdfBlock2]; exact hr⟩

theorem stored_rk_form {T : ExecTrace} (hT : ReachableTrace T)
    {p : Participant} {st : TRState} {i₀ : Nat} (hst : TRStateStoredAt p st i₀ T) :
    ∃ prk, st.rk = hkdfBlock1 prk (lit "WhisperRatchet") := by
  obtain ⟨rk1, k, _, _, hrk⟩ := stCksIsCreateChain_of_stored hT hst
  exact ⟨hmac rk1 (DiffieHellman.dh (X25519.normalizeX25519Key k) st.dhs), hrk⟩

private theorem spineRk_of_kdfCk {B : Bool → DY.Bytes → Prop} {b : Bool} {ck : DY.Bytes}
    (sel : Bool) (h : SpineRk B b (if sel then (kdfCk ck).2 else (kdfCk ck).1)) :
    SpineRk B b ck := by
  generalize hu : (if sel then (kdfCk ck).2 else (kdfCk ck).1) = u at h
  cases h with
  | hsRk _ | hsCk _ | rkStep1 _ _ | rkStep2 _ _ =>
    cases sel <;> exact absurd (kdfExtract_inj_rk hu).2.symm (concat_ne_literal_rk _ _ _)
  | @ckStep1 _ ck' hck =>
    cases sel
    · exact (kdfExtract_inj_rk hu).1.symm ▸ hck
    · exact absurd (kdfExtract_inj_rk hu).2.symm Spine.litByte_two_ne_one
  | @ckStep2 _ ck' hck =>
    cases sel
    · exact absurd (kdfExtract_inj_rk hu).2 Spine.litByte_two_ne_one
    · exact (kdfExtract_inj_rk hu).1.symm ▸ hck

private theorem spineRk_of_chainKeyAt {B : Bool → DY.Bytes → Prop} {b : Bool} {ck : DY.Bytes} :
    ∀ j : Nat, SpineRk B b (chainKeyAt ck j) → SpineRk B b ck
  | 0, h => h
  | j + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst] at h
    exact spineRk_of_chainKeyAt j (spineRk_of_kdfCk false h)

theorem spineRk_chainKeyAt {B : Bool → DY.Bytes → Prop} {b : Bool} {ck : DY.Bytes}
    (h : SpineRk B b ck) : ∀ j : Nat, SpineRk B b (chainKeyAt ck j)
  | 0 => h
  | j + 1 => by rw [chainKeyAt_succ_eq_kdfCk_fst]; exact .ckStep1 (spineRk_chainKeyAt h j)

theorem spineRk_ckOut {B : Bool → DY.Bytes → Prop} {b : Bool} {x : DY.Bytes}
    (sel : Bool) (h : SpineRk B b x) : SpineRk B b (ckOut sel x) := by
  cases sel; exacts [h, .ckStep2 h]

theorem spineRk_mono {B B' : Bool → DY.Bytes → Prop} (hB : ∀ c m, B c m → B' c m)
    {b : Bool} {u : DY.Bytes} (hu : SpineRk B b u) : SpineRk B' b u :=
  SpineRk.mono hB hu

theorem spineRk_bobChain_ckOut {r : ProtocolSetup} (hne : r.alice ≠ r.bob) (ms : List Move)
    {p : PreKeyFields} {x' : PreKeyRep} {keys' : HandshakeKeys} {msg' : TRSignalMsg}
    {seed' : DY.Bytes} {c' : RecvChain} (hkeys : bobKeys r p x' = some keys')
    (hcmk : consumeMessageKey (bobChain r keys' msg') msg'.counter = some (seed', c'))
    (j : Nat) (b : Bool) :
    SpineRk (LoggedOrBobIkmRk r ms p x') false
      (ckOut b (chainKeyAt (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2 j)) := by
  have hseed := spineRk_bobSeed hne ms hkeys hcmk
  rw [(consumeMessageKey_eq_spine hcmk).1] at hseed
  exact spineRk_ckOut b (spineRk_chainKeyAt
    (spineRk_of_chainKeyAt _ (spineRk_of_kdfCk true hseed)) j)

theorem spineRk_of_honestSendRoot {r : ProtocolSetup} {ms : List Move} {root : DY.Bytes}
    (hH : HonestSendRoot (runTraceMoves r ms) root) :
    SpineRk (LoggedIkmRk (runTraceMoves r ms)) true root := by
  obtain ⟨_, _, _, j', hst', hcks, _⟩ := hH
  have hsp := (spStateRk_of_trStoredAt (traceOkR_runTrace r ms) hst').cks
  rw [hcks] at hsp; exact spineRk_of_chainKeyAt j' hsp

theorem ckOut_hkdfBlock2_split_of_ak {T : ExecTrace} {prk : DY.Bytes} (hp : prk.AttackerKnows T)
    (b : Bool) (j : Nat) :
    ∃ (s i : DY.Bytes), ckOut b (chainKeyAt (hkdfBlock2 prk (lit "WhisperRatchet")) j) =
      KdfExtract.kdfExtract s i ∧ s.AttackerKnows T ∧ i.AttackerKnows T := by
  have hi : (Concat.concat (hkdfBlock1 prk (lit "WhisperRatchet"))
      (Concat.concat (lit "WhisperRatchet") (litByte 2))).AttackerKnows T :=
    ak_concat (ak_hkdfBlock1 hp (ak_lit _)) (ak_concat (ak_lit _) (ak_lit _))
  have hX : (hkdfBlock2 prk (lit "WhisperRatchet")).AttackerKnows T := ak_hmac hp hi
  cases b
  · cases j with
    | zero => exact ⟨prk, _, rfl, hp, hi⟩
    | succ j =>
      exact ⟨chainKeyAt _ j, litByte 2, chainKeyAt_succ_eq_kdfCk_fst _ j,
        attackerKnows_chainKeyAt_srk j hX, ak_lit _⟩
  · exact ⟨chainKeyAt _ j, litByte 1, rfl, attackerKnows_chainKeyAt_srk j hX, ak_lit _⟩

/-- Predicate characterizing values on Bob's pre-key receive spine: chain-key outputs from
`(createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2` or the handshake root key `keys'.rk`. -/
@[expose] def BobQ (r : ProtocolSetup) (keys' : HandshakeKeys) (msg' : TRSignalMsg)
    (v : DY.Bytes) : Prop :=
  (∃ (j : Nat) (b : Bool),
    v = ckOut b (chainKeyAt (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2 j)) ∨
  v = keys'.rk

end Symbolic.Swarm.CREF.CliPure
