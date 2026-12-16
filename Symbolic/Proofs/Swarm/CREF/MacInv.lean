/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HmacWireMemo
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSendBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.NotOpaqueMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkSpine -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# Whisper and Pre-Key MAC Inversion and Spine Lemmas

Proves 3-stage KDF attacker-knowledge inversion (`hmac_wire_attackerKnows_inv_memo_of_kdf`),
pre-key MAC case splitting under `bobTrials` (`bs_g1a_case_split`), and opposite-parity spine
equality on `LoggedOrBobIkmRk` (`oppParity_of_spineRk_bob`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

/-- Bob's initial pre-key receive chain (`Stage1Trials.bobInitChain`). -/
abbrev bobChain := Stage1Trials.bobInitChain

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.CREF.MacInv

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg parseTrSignalMsg trMsgKeys trHonestWireMsg
  RecvChain createChain consumeMessageKey skippedSeeds computeMac hmac kdfCk kdfRk lit litByte)
open DY.Libsignal.PQXDH (HandshakeKeys pqxdhKdf pqxdhIkm agree errToOption serializedIk)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Swarm.CREF.TR.G1.Spine
open Symbolic.Swarm.CREF.TR.RecvDecStep

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## Re-exports from `TR.G1` and `TR.G1.Spine` -/

export Symbolic.Swarm.CREF.TR.G1 (
  macKdfSafe_c_trunc8_inv
  macKdfSafe_c_trunc8_inv_strong
  hmac_wire_attackerKnows_inv_memo
  memo_mem_of_trunc8
  memo_mem_of_parse_mac
  g1a_case_split
  g1b_honest_send_branch_strong
  g1c_own_key_branch'
  notSpqrHeaded
  notOpaqueHeaded
  notOpaqueHeaded_mac_of_parseTrSignalMsg
  attackerKnows_mac_of_parseTrSignalMsg
  gamma_computeMac_congr_macKey
  stRkSpine_of_stored
)

export Symbolic.Swarm.CREF.TR.G1.Spine (
  SpineRk
  SpineRkK
  LoggedIkmRk
  eq_of_shape_eq_of_spineRk
  spStateRk_runTrace
  spineRk_send_runTrace
  spineRk_recvSeed_runTrace
  spStateRkK_runTrace
  spineRkK_recvSeed_runTrace
)

/-! ## General 3-stage KDF inversion -/

theorem consumeMessageKey_eq_some_kdfExtract : ∀ (c : RecvChain) (ctr : UInt32) (seed : DY.Bytes)
    (c' : RecvChain), consumeMessageKey c ctr = some (seed, c') →
      ∃ ck : DY.Bytes, seed = KdfExtract.kdfExtract ck (litByte 0x01) ∧
        c'.chainKey = KdfExtract.kdfExtract ck (litByte 0x02) := by
  intro c ctr seed c' hcmk; unfold consumeMessageKey at hcmk
  repeat (split at hcmk; · cases hcmk)
  injection hcmk with hcmk; injection hcmk with h1 h2; exact ⟨_, h1.symm, h2 ▸ rfl⟩

private theorem kdf_ak_of_shape_concat2 {interp : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {a b c d e : DY.Bytes}
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hak : (KdfExtract.kdfExtract a b).AttackerKnows (runTraceMoves r₀ ms))
    (hsh : (gamma' interp S g b).shape = Concat.concat (gamma' interp S g c).shape
      (Concat.concat (gamma' interp S g d).shape (gamma' interp S g e).shape))
    (h3 : ∀ b1, IsRatchetOrPqxdhBlock23 b1 b → False) :
    a.AttackerKnows (runTraceMoves r₀ ms) := by
  rcases macKdfSafe_c_kdfExtract_inv r₀ ms a b hreach hak with ⟨ha, _⟩ | h01 | h02 | hwr1 | ⟨b1, hwr2⟩
  · exact ha
  · rw [h01] at hsh; unfold litByte at hsh; rw [shape_literalToBytes] at hsh
    exact absurd hsh (literal_ne_concat _ _ _)
  · rw [h02] at hsh; unfold litByte at hsh; rw [shape_literalToBytes] at hsh
    exact absurd hsh (literal_ne_concat _ _ _)
  · rw [hwr1, shape_concat_tr] at hsh; have h2 := (concat_injective hsh).2
    unfold litByte at h2; rw [shape_literalToBytes] at h2; exact absurd h2 (literal_ne_concat _ _ _)
  · exact absurd hwr2 (h3 b1)

/-- Three-stage KDF attacker-knowledge inversion. -/
theorem hmac_wire_attackerKnows_inv_memo_of_kdf
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (ck₁ salt₁ seed₁ peerIk myIk inp₀ : DY.Bytes)
    (hseed₁ : seed₁ = KdfExtract.kdfExtract ck₁ (litByte 0x01))
    (hmac₀ : msg₀.mac = Trunc.trunc8 inp₀) (hinp_ak : inp₀.AttackerKnows (runTraceMoves r₀ ms))
    (hsh : (gamma' interpretation S g inp₀).shape = (gamma' interpretation S g
      (hmac (trMsgKeys salt₁ seed₁).macKey (Concat.concat peerIk (Concat.concat myIk msg₀.wire)))).shape) :
    ∃ salt₀ seed₀ : DY.Bytes,
      salt₀.AttackerKnows (runTraceMoves r₀ ms) ∧ seed₀.AttackerKnows (runTraceMoves r₀ ms) ∧
      (gamma' interpretation S g salt₀).shape = (gamma' interpretation S g salt₁).shape ∧
      (gamma' interpretation S g seed₀).shape = (gamma' interpretation S g seed₁).shape ∧
      (∀ e ∈ (gamma' interpretation S g (KdfExtract.kdfExtract salt₀ seed₀)).memo,
        e ∈ (gamma' interpretation S g t₀).memo) ∧
      (∀ e ∈ (gamma' interpretation S g seed₀).memo, e ∈ (gamma' interpretation S g t₀).memo) := by
  have hmemo_inp : ∀ e ∈ (gamma' interpretation S g inp₀).memo,
      e ∈ (gamma' interpretation S g t₀).memo :=
    fun _ he => memo_mem_of_parse_mac interpretation S g hparse₀ hmac₀ he
  obtain ⟨x₀, _, _, hpack, _, _, _⟩ := parseTrSignalMsg_unpack_c hparse₀
  have hpack_wire : msg₀.wire = DY.TrWire.trWireMsg x₀.version x₀.senderRatchetKey
      x₀.counter x₀.previousCounter x₀.ciphertext x₀.pqRatchet x₀.encodingVariation := hpack
  obtain ⟨s₀, i₀, hs₀_sh, hi₀_sh, hinp_eq⟩ := kdfExtract_shape_eq_inv_c interpretation S g hsh
  rw [shape_concat_tr, shape_concat_tr] at hi₀_sh
  have hs₀_ak := kdf_ak_of_shape_concat2 hreach (hinp_eq ▸ hinp_ak) hi₀_sh fun _ hwr2 => by
    rcases hwr2 with hwr2 | hwr2 | hwr2 <;> {
      rw [hwr2, shape_concat_tr, shape_concat_tr] at hi₀_sh
      have h3 := (concat_injective (concat_injective hi₀_sh).2).2
      unfold litByte at h3; rw [shape_literalToBytes, hpack_wire, shape_trWireMsg_tr] at h3
      exact literal_ne_trWireMsg _ _ _ _ _ _ _ _ h3 }
  have hmemo_s₀ : ∀ e ∈ (gamma' interpretation S g s₀).memo,
      e ∈ (gamma' interpretation S g t₀).memo :=
    fun _ he => hmemo_inp _ (hinp_eq ▸ memo_mem_of_kdfExtract_left interpretation S g _ _ he)
  obtain ⟨prk₀, info₂₀, hprk₀_sh, hinfo₂₀_sh, hs₀_eq⟩ := kdfExtract_shape_eq_inv_c interpretation S g hs₀_sh
  rw [shape_concat_tr, shape_concat_tr] at hinfo₂₀_sh
  have hprk₀_ak := kdf_ak_of_shape_concat2 hreach (hs₀_eq ▸ hs₀_ak) hinfo₂₀_sh fun _ hwr2 => by
    have hwmk : (gamma' interpretation S g (lit "WhisperMessageKeys")).shape = lit "WhisperMessageKeys" :=
      shape_literalToBytes interpretation S g _
    have hpq : (gamma' interpretation S g DY.Libsignal.PQXDH.pqxdhLabel).shape = DY.Libsignal.PQXDH.pqxdhLabel :=
      shape_literalToBytes interpretation S g _
    have hwr : (gamma' interpretation S g (lit "WhisperRatchet")).shape = lit "WhisperRatchet" :=
      shape_literalToBytes interpretation S g _
    rcases hwr2 with hwr2 | hwr2 | hwr2 <;> (
      rw [hwr2, shape_concat_tr, shape_concat_tr] at hinfo₂₀_sh
      have h2 := (concat_injective (concat_injective hinfo₂₀_sh).2).1)
    · rw [hwr, hwmk] at h2; exact lit_whisperRatchet_ne_whisperMessageKeys h2
    · rw [hpq, hwmk] at h2; exact pqxdhLabel_ne_whisperMessageKeys h2
    · rw [hpq, hwmk] at h2; exact pqxdhLabel_ne_whisperMessageKeys h2
  have hmemo_prk₀ : ∀ e ∈ (gamma' interpretation S g prk₀).memo,
      e ∈ (gamma' interpretation S g t₀).memo :=
    fun _ he => hmemo_s₀ _ (hs₀_eq ▸ memo_mem_of_kdfExtract_left interpretation S g _ _ he)
  obtain ⟨salt₀, seed₀, hsalt₀_sh, hseed₀_sh, hprk₀_eq⟩ := kdfExtract_shape_eq_inv_c interpretation S g hprk₀_sh
  have hseed₁_sh : (gamma' interpretation S g seed₁).shape =
      KdfExtract.kdfExtract (gamma' interpretation S g ck₁).shape
        (gamma' interpretation S g (litByte 0x01)).shape := by rw [hseed₁, shape_kdfExtract_tr]
  have h0_ak : salt₀.AttackerKnows (runTraceMoves r₀ ms) ∧ seed₀.AttackerKnows (runTraceMoves r₀ ms) := by
    rcases macKdfSafe_c_kdfExtract_inv r₀ ms salt₀ seed₀ hreach (hprk₀_eq ▸ hprk₀_ak) with
      hboth | h01 | h02 | hwr1 | ⟨_, hwr2⟩
    · exact hboth
    · rw [h01, hseed₁_sh] at hseed₀_sh; unfold litByte at hseed₀_sh; rw [shape_literalToBytes] at hseed₀_sh
      exact absurd hseed₀_sh (literal_ne_kdfExtract _ _ _)
    · rw [h02, hseed₁_sh] at hseed₀_sh; unfold litByte at hseed₀_sh; rw [shape_literalToBytes] at hseed₀_sh
      exact absurd hseed₀_sh (literal_ne_kdfExtract _ _ _)
    · rw [hwr1, hseed₁_sh, shape_concat_tr] at hseed₀_sh; exact absurd hseed₀_sh (concat_ne_kdfExtract _ _ _ _)
    · rcases hwr2 with hwr2 | hwr2 | hwr2 <;>
        (rw [hwr2, hseed₁_sh, shape_concat_tr] at hseed₀_sh; exact absurd hseed₀_sh (concat_ne_kdfExtract _ _ _ _))
  exact ⟨salt₀, seed₀, h0_ak.1, h0_ak.2, hsalt₀_sh, hseed₀_sh,
    fun _ he => hmemo_prk₀ _ (hprk₀_eq ▸ he),
    fun _ he => hmemo_prk₀ _ (hprk₀_eq ▸ memo_mem_of_kdfExtract_right interpretation S g _ _ he)⟩

/-! ## Pre-key MAC inversion via `bobTrials` -/

/-- Pre-MAC handshake guard Boolean for `(r, tr, p, x, msg)` when `bobOpk? r p` is defined. -/
@[expose] def BobTrialGuard (r : ProtocolSetup) (tr : ExecTrace) (p : PreKeyFields) (x : PreKeyRep)
    (msg : TRSignalMsg) : Bool :=
  (Stage1Trials.bobOpk? r p).any (Stage1Trials.bobTrialGuard r tr p x msg)

/-- Flattened trial terms for Bob's pre-key receive. -/
abbrev bobTrialTerms (r : ProtocolSetup) (tr : ExecTrace) (salts : List DY.Bytes) (p : PreKeyFields)
    (x : PreKeyRep) (msg : TRSignalMsg) : List DY.Bytes :=
  (bobTrials r tr p x msg).flatMap (trialTerms salts msg)

theorem not_kyberMismatchOn_of_noBobStartCollision
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {p : PreKeyFields} {x : PreKeyRep}
    (hnc : ¬ BobSessionStartCollidesOrImplicitRejects i r S g ms p x) :
    ¬ KyberMismatchOn i r S g p x := fun hkm => hnc (.inl hkm)

theorem not_memoCollision_of_noBobStartCollision
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {p : PreKeyFields} {x : PreKeyRep} {msg₀ : TRSignalMsg}
    (hparse : parseTrSignalMsg x.msg = some msg₀)
    (hnc : ¬ BobSessionStartCollidesOrImplicitRejects i r S g ms p x) :
    ¬ MemoCollisionOn i r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
      (runTraceMoves r ms) (runVis r ms)
      ([x.ek, x.ct, x.msg] ++ bobTrialTerms r (runTraceMoves r ms) (honestSalts r ms) p x msg₀) [] :=
  fun hm => hnc (by unfold BobSessionStartCollidesOrImplicitRejects; rw [hparse]; exact .inr (.inl hm))

theorem not_ownSaltMacCollision_of_noBobStartCollision
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {p : PreKeyFields} {x : PreKeyRep} {msg₀ : TRSignalMsg}
    (hparse : parseTrSignalMsg x.msg = some msg₀)
    (hnc : ¬ BobSessionStartCollidesOrImplicitRejects i r S g ms p x) :
    ¬ MacTagForgeryOrCollision i S g (fun u => u.AttackerKnows (runTraceMoves r ms))
      (honestSalts r ms) msg₀ (bobTrials r (runTraceMoves r ms) p x msg₀) :=
  fun ho => hnc (by unfold BobSessionStartCollidesOrImplicitRejects; rw [hparse]; exact .inr (.inr ho))

/-- Honest-send branch of pre-key MAC inversion. -/
@[expose] def BsG1bHonestSendCase (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (msg₀ : TRSignalMsg) (seed' salt' : DY.Bytes) : Prop :=
  ∃ (salt₁ : DY.Bytes), salt₁ ∈ honestSalts r₀ ms ∧
    ((gamma interpretation S g (trMsgKeys salt₁ seed').cipherKey = gamma interpretation S g (trMsgKeys salt' seed').cipherKey) ∧
     (gamma interpretation S g (trMsgKeys salt₁ seed').macKey = gamma interpretation S g (trMsgKeys salt' seed').macKey) ∧
     (gamma interpretation S g (trMsgKeys salt₁ seed').iv = gamma interpretation S g (trMsgKeys salt' seed').iv)) ∧
    ∃ (pqSalt_s seed_s myIk_s peerIk_s a_s m_s pqMsg_s : DY.Bytes) (ns_s pn_s : UInt32) (t_s : Nat) (st_s : TRState),
      let wire_s := trHonestWireMsg (dhPk a_s) ns_s pn_s
        (SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s) pqMsg_s
      let inp₀ := hmac (trMsgKeys pqSalt_s seed_s).macKey (Concat.concat myIk_s (Concat.concat peerIk_s wire_s))
      msg₀.mac = Trunc.trunc8 inp₀ ∧ (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms) ∧
      pqSalt_s.AttackerKnows (runTraceMoves r₀ ms) ∧
      (Concat.concat wire_s (Trunc.trunc8 inp₀)).AttackerKnows (runTraceMoves r₀ ms) ∧
      a_s = randTerm t_s 32 ∧ st_s ∈ availableStates r₀ (runTraceMoves r₀ ms) ∧
      st_s.myIk = myIk_s ∧ st_s.peerIk = peerIk_s ∧ (kdfCk st_s.cks).2 = seed_s ∧
      (gamma' interpretation S g inp₀).shape = (gamma' interpretation S g (hmac (trMsgKeys salt₁ seed').macKey
        (Concat.concat (serializedIk (setupPublic r₀ 0)) (Concat.concat (serializedIk (setupPublic r₀ 2)) msg₀.wire)))).shape

/-- Attacker-input branch of pre-key MAC inversion. -/
@[expose] def BsG1cOwnKeyCase (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (msg₀ : TRSignalMsg) (seed' salt' : DY.Bytes) : Prop :=
  ∃ (salt₁ inp₀ : DY.Bytes), salt₁ ∈ honestSalts r₀ ms ∧
    ((gamma interpretation S g (trMsgKeys salt₁ seed').cipherKey = gamma interpretation S g (trMsgKeys salt' seed').cipherKey) ∧
     (gamma interpretation S g (trMsgKeys salt₁ seed').macKey = gamma interpretation S g (trMsgKeys salt' seed').macKey) ∧
     (gamma interpretation S g (trMsgKeys salt₁ seed').iv = gamma interpretation S g (trMsgKeys salt' seed').iv)) ∧
    msg₀.mac = Trunc.trunc8 inp₀ ∧ inp₀.AttackerKnows (runTraceMoves r₀ ms) ∧
    (gamma' interpretation S g inp₀).shape = (gamma' interpretation S g (hmac (trMsgKeys salt₁ seed').macKey
      (Concat.concat (serializedIk (setupPublic r₀ 0)) (Concat.concat (serializedIk (setupPublic r₀ 2)) msg₀.wire)))).shape

/-- Case split for Bob's pre-key receive MAC. -/
theorem bs_g1a_case_split (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (p : PreKeyFields) (x' : PreKeyRep) (msg₀ : TRSignalMsg) (keys' : HandshakeKeys)
    (st' salt' seed' : DY.Bytes) (c' : RecvChain)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hx'_msg_ak : x'.msg.AttackerKnows (runTraceMoves r₀ ms)) (hbk' : bobKeys r₀ p x' = some keys')
    (hguard : BobTrialGuard r₀ (runTraceMoves r₀ ms) p x' msg₀ = true)
    (hparse₀ : parseTrSignalMsg x'.msg = some msg₀)
    (hcmk' : consumeMessageKey (bobChain r₀ keys' msg₀) msg₀.counter = some (seed', c'))
    (hspqr' : DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys'.pqr TripleRatchet.spqrB2A)
      msg₀.pqRatchet (preKeySpqrIndex p) = some (st', salt'))
    (hmac_ne_nil : gamma interpretation S g msg₀.mac ≠ []) (hns_mac : notSpqrHeaded msg₀.mac)
    (hpt_mac : msg₀.mac ∉ plaintextTerms (runVis r₀ ms))
    (hNotMemo : ¬ MemoCollisionOn interpretation r₀ S g
      (fun u => u.AttackerKnows (runTraceMoves r₀ ms)) (runTraceMoves r₀ ms) (runVis r₀ ms)
      ([x'.ek, x'.ct, x'.msg] ++ bobTrialTerms r₀ (runTraceMoves r₀ ms) (honestSalts r₀ ms) p x' msg₀) [])
    (hNotOwn : ¬ MacTagForgeryOrCollision interpretation S g
      (fun u => u.AttackerKnows (runTraceMoves r₀ ms)) (honestSalts r₀ ms) msg₀
      (bobTrials r₀ (runTraceMoves r₀ ms) p x' msg₀))
    (hMacBytes : gamma interpretation S g (computeMac (trMsgKeys salt' seed').macKey
        (serializedIk (setupPublic r₀ 0)) (serializedIk (setupPublic r₀ 2)) msg₀.wire) =
      gamma interpretation S g msg₀.mac) :
    seed'.AttackerKnows (runTraceMoves r₀ ms) ∨
    BsG1bHonestSendCase interpretation r₀ S g ms msg₀ seed' salt' ∨
    BsG1cOwnKeyCase interpretation r₀ S g ms msg₀ seed' salt' := by
  by_cases hSeedKnows : seed'.AttackerKnows (runTraceMoves r₀ ms)
  · exact Or.inl hSeedKnows
  · unfold bobKeys at hbk'
    rcases hopk : Stage1Trials.bobOpk? r₀ p with _ | opk
    · simp [hopk] at hbk'
    · simp only [hopk, Option.map_some, Option.some.injEq] at hbk'; subst hbk'
      have hg : Stage1Trials.bobTrialGuard r₀ (runTraceMoves r₀ ms) p x' msg₀ opk = true := by
        unfold BobTrialGuard at hguard; rwa [hopk, Option.any_some] at hguard
      obtain ⟨salt₁, hsalt₁, hck₁, hmk₁, hiv₁⟩ :=
        @Stage1Trials.exists_honestSalt_of_not_ownSaltMacCollision interpretation S g
          (fun u => u.AttackerKnows (runTraceMoves r₀ ms)) (honestSalts r₀ ms) msg₀
          (bobTrials r₀ (runTraceMoves r₀ ms) p x' msg₀) _ seed' salt'
          (by rw [@Stage1Trials.bobTrials_some_some r₀ _ p x' msg₀ opk seed' c' hopk hg hcmk']; exact List.mem_cons_self)
          rfl (by dsimp only [TrialCtx.ownSalts]; rw [show Stage1Trials.bobHandshakeKeys r₀ opk x' = bobKeysOf r₀ x' opk from rfl, hspqr']; exact List.mem_cons_self) hSeedKnows hMacBytes hNotOwn
      let cmac := computeMac (trMsgKeys salt₁ seed').macKey
        (serializedIk (setupPublic r₀ 0)) (serializedIk (setupPublic r₀ 2)) msg₀.wire
      have hMacEq : gamma interpretation S g msg₀.mac = gamma interpretation S g cmac :=
        hMacBytes.symm.trans (gamma_computeMac_congr_macKey interpretation S g _ _ _ _ _ hmk₁).symm
      have hShMac : (gamma' interpretation S g msg₀.mac).shape = (gamma' interpretation S g cmac).shape := by
        by_contra hne_sh
        have hinj : assumedInjective cmac = true := by
          unfold assumedInjective
          have hv : (cmac.view? DY.Trunc.Trunc8.SubF).isSome = true := by
            dsimp only [cmac, computeMac, DY.Trunc.trunc8, DY.Trunc.CanTrunc8.trunc8]
            rw [DY.BytesView.view_pack]; rfl
          simp [hv]
        have hcmac_not_pt : cmac ∉ plaintextTerms (runVis r₀ ms) := by
          simpa only [List.append_nil] using computeMac_not_mem_ptAtoms r₀ ms [] (fun _ h => nomatch h)
            (trMsgKeys salt₁ seed').macKey (serializedIk (setupPublic r₀ 0))
            (serializedIk (setupPublic r₀ 2)) msg₀.wire
        exact hNotMemo ⟨(msg₀.mac, (gamma' interpretation S g msg₀.mac).shape, gamma interpretation S g msg₀.mac),
          List.mem_flatMap.mpr ⟨x'.msg, by simp, (parseTrSignalMsg_eq_concat hparse₀).symm ▸
            memo_mem_of_concat_right interpretation S g _ _
              (self_mem_memo_of_notSpqrHeaded interpretation S g msg₀.mac hmac_ne_nil hns_mac
                (notOpaqueHeaded_mac_of_parseTrSignalMsg hparse₀))⟩,
          (cmac, (gamma' interpretation S g cmac).shape, gamma interpretation S g cmac),
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨cmac, List.mem_append_right _
            (Stage1Trials.computeMac_mem_bobTrialTerms (x := x') (msg := msg₀) hopk hg hcmk' hsalt₁),
            self_mem_memo_of_notSpqrHeaded interpretation S g cmac (hMacEq ▸ hmac_ne_nil)
              (notSpqrHeaded_computeMac _ _ _ _) (notOpaqueHeaded_computeMac _ _ _ _)⟩),
          hne_sh, Or.inr hinj, fun hm => by simp at hm; exact absurd hm hpt_mac,
          fun hm => by simp at hm; exact absurd hm hcmac_not_pt, hMacEq⟩
      let rhsHmac := hmac (trMsgKeys salt₁ seed').macKey
        (Concat.concat (serializedIk (setupPublic r₀ 0)) (Concat.concat (serializedIk (setupPublic r₀ 2)) msg₀.wire))
      have hview : DY.Bytes.view? (gamma' interpretation S g msg₀.mac).shape DY.Trunc.Trunc8.SubF =
          some { input := (gamma' interpretation S g rhsHmac).shape } := by
        rw [hShMac]; unfold cmac computeMac; rw [shape_trunc8_tr]; exact DY.BytesView.view_pack _
      obtain ⟨inp₀, hmac_eq, hshape_eq⟩ := (view?_trunc8_shape_eq_some_iff interpretation S g msg₀.mac _).mp hview
      have hmac_knows : (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms) :=
        hmac_eq ▸ attackerKnows_mac_of_parseTrSignalMsg hx'_msg_ak hparse₀
      rcases macKdfSafe_c_trunc8_inv_strong r₀ ms inp₀ hreach hmac_knows with
        hinp_ak | ⟨pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, ns_s, pn_s, m_s, pqMsg_s, t_s, st_s,
          rfl, hpqSalt_ak, hmsg_s_ak, ha_eq, hst_s, hmyIk, hpeerIk, hseed_s⟩
      · exact .inr (.inr ⟨salt₁, inp₀, hsalt₁, ⟨hck₁, hmk₁, hiv₁⟩, hmac_eq, hinp_ak, hshape_eq⟩)
      · exact .inr (.inl ⟨salt₁, hsalt₁, ⟨hck₁, hmk₁, hiv₁⟩, pqSalt_s, seed_s, myIk_s, peerIk_s, a_s,
          m_s, pqMsg_s, ns_s, pn_s, t_s, st_s, hmac_eq, hmac_knows, hpqSalt_ak, hmsg_s_ak, ha_eq,
          hst_s, hmyIk, hpeerIk, hseed_s, hshape_eq⟩)

/-! ## Bob's pre-key spine and opposite-parity equality -/

/-- KEM shared-secret term in `bobKeys r p x`: decapsulation or implicit-rejection `kemRejKey`. -/
@[expose] def bobKemShare (r : ProtocolSetup) (x : PreKeyRep) : DY.Bytes :=
  (errToOption (DY.PQKem.kemDecap (setupSecret r 4) x.ct)).getD (DY.PQKem.kemRejKey (setupSecret r 4) x.ct)

theorem bobAgreement_eq_some (r : ProtocolSetup) (x : PreKeyRep) (opk : Option DY.Bytes) :
    DY.Libsignal.PQXDH.bobAgreement (setupSecret r 1) (setupSecret r 2) (setupSecret r 4) opk
      (setupPublic r 0) x.ek x.ct = some (bobKeysOf r x opk) := rfl

private theorem kemLeaf_bobKemShare (r : ProtocolSetup) (x : PreKeyRep) :
    ShapeModKem.KemLeaf (bobKemShare r x) := by
  unfold bobKemShare
  cases hd : errToOption (DY.PQKem.kemDecap (setupSecret r 4) x.ct) with
  | none => exact .inr ⟨setupSecret r 4, x.ct, rfl⟩
  | some _ => obtain ⟨e, _, rfl⟩ := Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hd; exact .inl ⟨_, e, rfl⟩

/-- The PQXDH input key material for Bob's pre-key handshake on `(r, p, x)`. -/
@[expose] def BobPreKeyIkm (r : ProtocolSetup) (p : PreKeyFields) (x : PreKeyRep) (ikm : DY.Bytes) : Prop :=
  ∃ opk, OpkSel r p opk ∧ ikm = pqxdhIkm (agree (setupPublic r 0) (setupSecret r 2))
    (agree x.ek (setupSecret r 1)) (agree x.ek (setupSecret r 2))
    (opk.map (agree x.ek ·)) (bobKemShare r x)

theorem bobKeys_eq_some_iff_bobPreKeyIkm (r : ProtocolSetup) (p : PreKeyFields) (x : PreKeyRep)
    (keys : HandshakeKeys) (hk : bobKeys r p x = some keys) :
    ∃ ikm, BobPreKeyIkm r p x ikm ∧ keys = pqxdhKdf ikm := by
  obtain ⟨opk, hsel, rfl⟩ := bobKeys_unpack r p x keys hk; exact ⟨_, ⟨opk, hsel, rfl⟩, rfl⟩

/-- Base-IKM predicate combining logged handshake IKMs with Bob's in-progress pre-key IKM. -/
@[expose] def LoggedOrBobIkmRk (r : ProtocolSetup) (ms : List Move) (p : PreKeyFields)
    (x : PreKeyRep) (c : Bool) (ikm : DY.Bytes) : Prop :=
  LoggedIkmRk (runTraceMoves r ms) c ikm ∨ (c = true ∧ BobPreKeyIkm r p x ikm)

private theorem pqSkAt_of_runTrace_at? {r : ProtocolSetup} {ms : List Move} {j : Nat}
    {me : Participant} {st : DY.Libsignal.PQXDH.PQXDHState}
    (h : (runTraceMoves r ms).at? j = some (TR.StE me st)) : PQSkAt (runTraceMoves r ms) j st := by
  change ((runTraceMoves r ms).at? j : Option Ik.IkPQStEntry) = some ⟨⟨me, st⟩⟩ at h
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (traceOkR_runTrace r ms j hj).2 ⟨⟨me, st⟩⟩ h
  · cases h

local macro "peel_setup_at" : tactic => `(tactic|
  (simp only [↓reduceIte, Bool.false_eq_true, TR.setupTr5, TR.setupTr4, TR.setupTr3, TR.setupTr2, TR.setupTr1]
   repeat (first
     | (rw [TR.at?_append_of_lt _ _ ?hlt]; case hlt => simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])
     | exact TR.at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]))))

theorem runTrace_at?_9 (r : ProtocolSetup) (hne : r.alice ≠ r.bob) (ms : List Move) :
    (runTraceMoves r ms).at? 9 = some (TR.StE r.bob { kind := .identity, sk := setupSecret r 1 }) := by
  refine _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.at?_le_some (setupTrace_le_runTrace r ms) ?_
  rw [(TR.setupSecret_eq r hne).2.1, TR.setupTrace_eq r hne]; cases r.withOpk <;> peel_setup_at

theorem runTrace_at?_13 (r : ProtocolSetup) (hne : r.alice ≠ r.bob) (ms : List Move) :
    (runTraceMoves r ms).at? 13 = some (TR.StE r.bob { kind := .signedPrekey, sk := setupSecret r 2 }) := by
  refine _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.at?_le_some (setupTrace_le_runTrace r ms) ?_
  rw [(TR.setupSecret_eq r hne).2.2.1, TR.setupTrace_eq r hne]; cases r.withOpk <;> peel_setup_at

theorem runTrace_at?_24 (r : ProtocolSetup) (hne : r.alice ≠ r.bob) (ms : List Move)
    (hopk : r.withOpk = true) :
    (runTraceMoves r ms).at? 24 = some (TR.StE r.bob { kind := .oneTimePrekey, sk := setupSecret r 6 }) := by
  refine _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.at?_le_some (setupTrace_le_runTrace r ms) ?_
  rw [(TR.setupSecret_eq r hne).2.2.2.2 hopk, TR.setupTrace_eq r hne, hopk]; peel_setup_at

theorem setupPublic_0_attackerKnows (r : ProtocolSetup) (hne : r.alice ≠ r.bob) (ms : List Move) :
    (setupPublic r 0).AttackerKnows (runTraceMoves r ms) := by
  rw [(TR.setupPublic_eq r hne).1, (TR.setupSecret_eq r hne).1]
  refine Symbolic.Swarm.CREF.TR.attackerKnows_of_at?_network (msgIdx := 2) ?_
  refine _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.at?_le_some (setupTrace_le_runTrace r ms) ?_
  rw [TR.setupTrace_eq r hne]; cases r.withOpk <;> peel_setup_at

private theorem bobPreKeyIkm_roleHoles {r : ProtocolSetup} (hne : r.alice ≠ r.bob) (ms : List Move)
    {p : PreKeyFields} {x : PreKeyRep} {m : DY.Bytes} (hm : BobPreKeyIkm r p x m) :
    ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss : DY.Bytes), m = pqxdhIkm a b e d ss ∧
      IkmRoleHoles (IkAt (runTraceMoves r ms)) (SpkAt (runTraceMoves r ms))
        (OpkAt (runTraceMoves r ms)) (EkAt (runTraceMoves r ms)) true a b e d ∧
      ShapeModKem.KemLeaf ss := by
  obtain ⟨opk, hsel, rfl⟩ := hm
  obtain ⟨tᵢ, _, hik, hikAt⟩ := pqSkAt_of_runTrace_at? (runTrace_at?_9 r hne ms)
  obtain ⟨tₛ, _, hspk, hspkAt⟩ := pqSkAt_of_runTrace_at? (runTrace_at?_13 r hne ms)
  dsimp only at hik hspk
  refine ⟨_, _, _, opk.map (agree x.ek ·), bobKemShare r x, rfl,
    ⟨⟨_, tₛ, by rw [hspk]; rfl, hspkAt⟩, ⟨_, tᵢ, by rw [hik]; rfl, hikAt⟩,
      ⟨_, tₛ, by rw [hspk]; rfl, hspkAt⟩, fun v hv => ?_⟩, kemLeaf_bobKemShare r x⟩
  rcases hsel with ⟨_, rfl⟩ | ⟨hw, _, rfl⟩
  · cases hv
  · injection hv with hv; subst hv
    obtain ⟨tₒ, _, hopk, hopkAt⟩ := pqSkAt_of_runTrace_at? (runTrace_at?_24 r hne ms hw)
    dsimp only at hopk; exact ⟨_, tₒ, by rw [hopk]; rfl, hopkAt⟩

/-- Bob's pre-key receive seed `seed'` satisfies `SpineRk (LoggedOrBobIkmRk r ms p x) false seed'`. -/
theorem spineRk_bobSeed {r : ProtocolSetup} (hne : r.alice ≠ r.bob) (ms : List Move)
    {p : PreKeyFields} {x : PreKeyRep} {keys : HandshakeKeys} {msg₀ : TRSignalMsg}
    {seed' : DY.Bytes} {c' : RecvChain} (hkeys : bobKeys r p x = some keys)
    (hcmk : consumeMessageKey (bobChain r keys msg₀) msg₀.counter = some (seed', c')) :
    SpineRk (LoggedOrBobIkmRk r ms p x) false seed' := by
  obtain ⟨ikm, ⟨opk, hsel, hikm_eq⟩, hkeys_eq⟩ := bobKeys_eq_some_iff_bobPreKeyIkm r p x keys hkeys
  obtain ⟨tₛ, _, hspk, _⟩ := pqSkAt_of_runTrace_at? (runTrace_at?_13 r hne ms)
  dsimp only at hspk
  have hrk0 : SpineRk (LoggedOrBobIkmRk r ms p x) true keys.rk :=
    hkeys_eq.symm ▸ .hsRk (Or.inr ⟨rfl, opk, hsel, hikm_eq⟩)
  have htop0 : TopDhSecret keys.rk (DY.X25519.normalizeX25519Key (setupPublic r 0)) tₛ := by
    rw [hkeys_eq, hikm_eq, hspk]; exact topDhSecret_pqxdh
  have hck : SpineRk (LoggedOrBobIkmRk r ms p x) false (bobChain r keys msg₀).chainKey := by
    have h1 : (bobChain r keys msg₀).chainKey =
        (kdfRk keys.rk (dh (DY.X25519.normalizeX25519Key msg₀.ratchetKey) (randTerm tₛ 32))).2 := by
      change (createChain keys.rk msg₀.ratchetKey (setupSecret r 2)).2 = _; rw [hspk]; rfl
    exact h1.symm ▸ .rkStep2 hrk0 (rkHole_true_intro htop0)
  exact (spineRk_consumeMessageKey hck hcmk).1

unseal DY.Bytes in
private theorem kemLeaf_ne_concat_raw {ss l r : DY.Bytes} (hss : ShapeModKem.KemLeaf ss) :
    ss ≠ Concat.concat l r := fun h => by
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.Concat.Concat.SubF) h
  have hsome : (Concat.concat l r).view? DY.Concat.Concat.SubF = some { lhs := l, rhs := r } :=
    DY.BytesView.view_pack (SubF := DY.Concat.Concat.SubF) { lhs := l, rhs := r }
  rcases hss with ⟨pk, e, rfl⟩ | ⟨sk, ct, rfl⟩
  · rw [Stage1Kyber.kemEncap_snd_eq_pack,
      DY.BytesView.view?_pack_eq_none DY.Concat.Concat.SubF
        ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes), hsome] at hv
    cases hv
  · rw [(Stage1Kyber.view?_kemRejKey_disjoint sk ct).1, hsome] at hv; cases hv

unseal DY.Bytes in
private theorem kemRejKey_ne_kemEncap_snd (sk ct pk e : DY.Bytes) :
    DY.PQKem.kemRejKey sk ct ≠ (DY.PQKem.kemEncap pk e).2 := fun h => by
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.SharedSecret.SubF) h
  rw [(Stage1Kyber.view?_kemRejKey_disjoint sk ct).2.2.2.2.2.2.2.2.2.1,
    Stage1Kyber.kemEncap_snd_eq_pack,
    DY.BytesView.view_pack (SubF := DY.PQKem.SharedSecret.SubF) { pk := pk, entropy := e }] at hv
  cases hv

private theorem pqxdhIkm_kemLeaf_eq {a₁ b₁ e₁ a₂ b₂ e₂ ss₁ ss₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes}
    (hss₁ : ShapeModKem.KemLeaf ss₁) (hss₂ : ShapeModKem.KemLeaf ss₂)
    (h : pqxdhIkm a₁ b₁ e₁ d₁ ss₁ = pqxdhIkm a₂ b₂ e₂ d₂ ss₂) : ss₁ = ss₂ := by
  unfold pqxdhIkm at h
  have h' := (concat_injective (concat_injective (concat_injective (concat_injective h).2).2).2).2
  cases d₁ <;> cases d₂ <;> dsimp only at h'
  · exact h'
  · exact absurd h' (kemLeaf_ne_concat_raw hss₁)
  · exact absurd h'.symm (kemLeaf_ne_concat_raw hss₂)
  · exact (concat_injective h').2

private theorem pqxdhKdf_rk_inj {m₁ m₂ : DY.Bytes} (h : (pqxdhKdf m₁).rk = (pqxdhKdf m₂).rk) : m₁ = m₂ :=
  (kdfExtract_injective (kdfExtract_injective h).1).2

section OppParity

variable {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
  {ms : List Move} {p : PreKeyFields} {x : PreKeyRep}

private theorem aliceDone_kemSS {T : ExecTrace} (hinv : SpqrInv T) {ikm : DY.Bytes}
    (hlog : LoggedIkmRk T false ikm) :
    ∃ t a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀ a₁ b₁ e₁ d₁,
      AliceSlot T t ∧
      T.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) (t + 5) ∧
      IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) false a₁ b₁ e₁ d₁ ∧
      ikm = pqxdhIkm a₁ b₁ e₁ d₁ (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2 := by
  rcases hlog with ⟨_, ⟨j, e, hat, rfl⟩, hdone⟩
  cases hev : e.ev; all_goals rw [hev] at hdone
  case AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀ =>
    obtain ⟨pk', ent', a₁, b₁, e₁, d₁, _, hikm₁, hkeys₁, hroles₁⟩ := hdone
    have hevA : T.EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) j := by
      rw [DY.Trace.EventLoggedAt_eq_1]; cases e; dsimp only at hev; subst hev; exact hat
    obtain ⟨t, _, rfl, hs, -, -, -, hag, -⟩ := hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hevA
    rcases hk : DY.PQKem.kemEncap pqpk₀ (Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32) with ⟨c₀, s₀⟩
    unfold DY.Libsignal.PQXDH.aliceAgreement at hag; rw [hk] at hag; simp only [Prod.mk.injEq] at hag
    have hs₀ : s₀ = (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2 := by
      change s₀ = (DY.PQKem.kemEncap pqpk₀ (Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32)).2; rw [hk]
    have hss_eq := pqxdhIkm_kemLeaf_eq (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩)
      (pqxdhKdf_rk_inj ((congrArg HandshakeKeys.rk (hikm₁ ▸ hkeys₁)).symm.trans (congrArg HandshakeKeys.rk (hs₀ ▸ hag.2))))
    exact ⟨t, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, a₁, b₁, e₁, d₁, hs, hevA, hroles₁, hss_eq ▸ hikm₁⟩
  all_goals cases hdone

private theorem bobSide_kemSS (hne : r.alice ≠ r.bob) (hinv : SpqrInv (runTraceMoves r ms))
    (hx_ct_ak : x.ct.AttackerKnows (runTraceMoves r ms))
    (hbob_ct_ak : ∀ b a ikB ikA spk pqpk opk ek ct keys idx,
      (runTraceMoves r ms).EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx →
      ct.AttackerKnows (runTraceMoves r ms))
    {ikm : DY.Bytes} (hB : LoggedOrBobIkmRk r ms p x true ikm) :
    ∃ a₂ b₂ e₂ d₂ ss₂,
      IkmRoleHoles (IkAt (runTraceMoves r ms)) (SpkAt (runTraceMoves r ms))
        (OpkAt (runTraceMoves r ms)) (EkAt (runTraceMoves r ms)) true a₂ b₂ e₂ d₂ ∧
      ShapeModKem.KemLeaf ss₂ ∧ ikm = pqxdhIkm a₂ b₂ e₂ d₂ ss₂ ∧
      ((∃ pk₂ ent₂, ss₂ = (DY.PQKem.kemEncap pk₂ ent₂).2 ∧ (ent₂.AttackerKnows (runTraceMoves r ms) ∨
          (DY.PQKem.kemEncap pk₂ ent₂).1.AttackerKnows (runTraceMoves r ms))) ∨
        (∃ sk₂ ct₂, ss₂ = DY.PQKem.kemRejKey sk₂ ct₂)) := by
  rcases hB with ⟨_, ⟨j, e, hat, rfl⟩, hdone⟩ | ⟨_, hbob⟩
  · cases hev : e.ev; all_goals rw [hev] at hdone
    case BobDone b₁ a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁ =>
      obtain ⟨ss₂, a₂, b₂, e₂, d₂, hleaf₂, hikm₂, hkeys₁, hroles₂⟩ := hdone
      have hevB : (runTraceMoves r ms).EventLoggedAt
          (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b₁ a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁) j := by
        rw [DY.Trace.EventLoggedAt_eq_1]; cases e; dsimp only at hev; subst hev; exact hat
      obtain ⟨_, _, pqsk, _, ss₀, -, -, -, -, -, -, -, -, -, hss₀, hkeys₀, -⟩ :=
        hinv.bobDone _ _ _ _ _ _ _ _ _ _ j hevB
      have hikm_eq := pqxdhKdf_rk_inj ((congrArg HandshakeKeys.rk (hikm₂ ▸ hkeys₁)).symm.trans
        (congrArg HandshakeKeys.rk (hss₀ ▸ hkeys₀)))
      cases hd : errToOption (DY.PQKem.kemDecap pqsk ct₁) with
      | none =>
        rw [hd] at hikm_eq
        exact ⟨a₂, b₂, e₂, d₂, ss₂, hroles₂, hleaf₂, hikm₂,
          .inr ⟨pqsk, ct₁, pqxdhIkm_kemLeaf_eq hleaf₂ (.inr ⟨pqsk, ct₁, rfl⟩) hikm_eq⟩⟩
      | some _ =>
        obtain ⟨ent₂, hct_eq, hs_eq⟩ := Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hd
        rw [hd] at hikm_eq; dsimp only [Option.getD] at hikm_eq; rw [hs_eq] at hikm_eq
        exact ⟨a₂, b₂, e₂, d₂, ss₂, hroles₂, hleaf₂, hikm₂,
          .inl ⟨DY.PQKem.kemPk pqsk, ent₂, pqxdhIkm_kemLeaf_eq hleaf₂ (.inl ⟨_, _, rfl⟩) hikm_eq,
            .inr (hct_eq ▸ hbob_ct_ak _ _ _ _ _ _ _ _ _ _ j hevB)⟩⟩
    all_goals cases hdone
  · obtain ⟨a₂, b₂, e₂, d₂, ss₂, hikm₂, hroles₂, hleaf₂⟩ := bobPreKeyIkm_roleHoles hne ms hbob
    obtain ⟨_, _, hikm_bob⟩ := hbob
    have hss₂_eq := pqxdhIkm_kemLeaf_eq hleaf₂ (kemLeaf_bobKemShare r x) (hikm₂.symm.trans hikm_bob)
    subst hss₂_eq
    cases hd : errToOption (DY.PQKem.kemDecap (setupSecret r 4) x.ct) with
    | none =>
      exact ⟨a₂, b₂, e₂, d₂, bobKemShare r x, hroles₂, kemLeaf_bobKemShare r x, hikm₂,
        .inr ⟨setupSecret r 4, x.ct, by unfold bobKemShare; rw [hd]; rfl⟩⟩
    | some _ =>
      obtain ⟨ent₂, hct_eq, hs_eq⟩ := Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hd
      exact ⟨a₂, b₂, e₂, d₂, bobKemShare r x, hroles₂, kemLeaf_bobKemShare r x, hikm₂,
        .inl ⟨DY.PQKem.kemPk (setupSecret r 4), ent₂,
          by unfold bobKemShare; rw [hd, Option.getD, hs_eq], .inr (hct_eq ▸ hx_ct_ak)⟩⟩

private theorem loggedOrBobIkmRk_kemSS_eq (hne : r.alice ≠ r.bob)
    (hreach : (runTraceMoves r ms).Reachable reachability)
    (hx_ct_ak : x.ct.AttackerKnows (runTraceMoves r ms))
    (halice_len32 : ∀ t, AliceSlot (runTraceMoves r ms) t → (gamma i S g (randTerm (t + 1) 32)).length = 32)
    (henc_inv : ∀ pk e, (DY.PQKem.kemEncap pk e).1.AttackerKnows (runTraceMoves r ms) →
      e.AttackerKnows (runTraceMoves r ms) ∨
      ∃ t a b ikA ikB spk pqpk opk ek ct keys,
        (runTraceMoves r ms).EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
        pk = pqpk ∧ e = randTerm (t + 1) 32)
    (hbob_ct_ak : ∀ b a ikB ikA spk pqpk opk ek ct keys idx,
      (runTraceMoves r ms).EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx →
      ct.AttackerKnows (runTraceMoves r ms))
    {a b e : DY.Bytes} {d : Option DY.Bytes} {ss₁ ss₂ : DY.Bytes}
    (hA : LoggedOrBobIkmRk r ms p x false (pqxdhIkm a b e d ss₁))
    (hB : LoggedOrBobIkmRk r ms p x true (pqxdhIkm a b e d ss₂))
    (hsh : (gamma' i S g ss₁).shape = (gamma' i S g ss₂).shape) : ss₁ = ss₂ := by
  have hinv := spqrInv_of_reachable (runTraceMoves r ms) hreach
  obtain ⟨t, _, _, _, _, _, pqpk₀, _, _, _, _, _, _, _, d₁, hs, hevA, hroles₁, hikm₁⟩ :=
    aliceDone_kemSS hinv (hA.elim id fun ⟨hf, _⟩ => by cases hf)
  obtain ⟨_, _, _, d₂, ss₂', hroles₂, hleaf₂, hikm₂, hB_ss⟩ :=
    bobSide_kemSS hne hinv hx_ct_ak hbob_ct_ak hB
  have hleaf_eq : (gamma' i S g (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2).shape =
      (gamma' i S g ss₂').shape → (DY.PQKem.kemEncap pqpk₀ (randTerm (t + 1) 32)).2 = ss₂' := fun hsh' => by
    obtain ⟨pk₂', e₂', hu_eq, _, _, he_sh⟩ :=
      Stage1Kyber.eq_kemSS_of_shape_eq_kemSS_len32 i S g (halice_len32 t hs) hsh'.symm
    rcases hB_ss with ⟨pk₂, ent₂, rfl, hB_ak⟩ | ⟨sk₂, ct₂, rfl⟩
    · obtain ⟨_, rfl⟩ := Stage1Kyber.kemEncap_snd_inj hu_eq
      have hsz : (32 : Nat) ≠ 0 := by decide
      rw [(Stage1Kyber.shape_eq_randTerm_iff i S g (randTerm (t + 1) 32) hsz).mpr rfl] at he_sh
      have hent_eq := (Stage1Kyber.shape_eq_randTerm_iff i S g ent₂ hsz).mp he_sh; subst hent_eq
      have hnot_pub := not_pub_coins_of_spqrInv hinv hs
      have hrnd : Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32 = randTerm (t + 1) 32 := rfl
      rw [hrnd] at hnot_pub
      rcases hB_ak with hent_ak | hct_ak
      · exact absurd (Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.Pub.of_attackerKnows hinv hent_ak) hnot_pub
      · rcases henc_inv pk₂ (randTerm (t + 1) 32) hct_ak with hent_ak |
          ⟨t', _, _, _, _, _, pqpk', _, _, _, _, hevA', rfl, hr_eq⟩
        · exact absurd (Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.Pub.of_attackerKnows hinv hent_ak) hnot_pub
        · have ht_eq : t = t' := by have := randTerm32_injective hr_eq; omega
          subst ht_eq; injection (CompPresBob.evAt_unique hevA hevA') with _ _ _ _ _ hpq; rw [hpq]
    · exact absurd hu_eq (kemRejKey_ne_kemEncap_snd sk₂ ct₂ pk₂' e₂')
  unfold pqxdhIkm at hikm₁ hikm₂
  have htail₁ := (concat_injective (concat_injective (concat_injective (concat_injective hikm₁).2).2).2).2
  have htail₂ := (concat_injective (concat_injective (concat_injective (concat_injective hikm₂).2).2).2).2
  cases d with
  | some _ =>
    cases d₁ <;> cases d₂ <;> dsimp only at htail₁ htail₂
    all_goals try exact absurd htail₁.symm (kemLeaf_ne_concat_raw (.inl ⟨_, _, rfl⟩))
    all_goals try exact absurd htail₂.symm (kemLeaf_ne_concat_raw hleaf₂)
    have hss₁ := (concat_injective htail₁).2; have hss₂ := (concat_injective htail₂).2
    rw [hss₁, hss₂] at hsh ⊢; exact hleaf_eq hsh
  | none =>
    cases d₁ <;> cases d₂ <;> dsimp only at htail₁ htail₂
    · rw [htail₁, htail₂] at hsh ⊢; exact hleaf_eq hsh
    · rw [htail₁, htail₂] at hsh; exact absurd hsh (ShapeModKem.shape_kemLeaf_ne_concat i S g (.inl ⟨_, _, rfl⟩))
    · rw [htail₁, htail₂] at hsh; exact absurd hsh.symm (ShapeModKem.shape_kemLeaf_ne_concat i S g hleaf₂)
    · rename_i x₁ x₂; rw [htail₁, htail₂] at hsh ⊢
      obtain ⟨hx_sh, hss_sh⟩ := ShapeModKem.shape_concat_inj i S g hsh
      obtain ⟨pk₁', t_ek, rfl, hek⟩ := hroles₁.2.2.2 x₁ rfl
      obtain ⟨pk₂', t_opk, rfl, hopk⟩ := hroles₂.2.2.2 x₂ rfl
      rw [eq_of_dh_randTerm32_shape_eq_of_ne i S g pk₁' pk₂' t_ek t_opk
        (fun h => ekAt_opkAt_false (runTraceMoves r ms) t_ek hek (h ▸ hopk)) hx_sh, hleaf_eq hss_sh]

end OppParity

/-- Opposite-parity terms `u', v'` in `SpineRk (LoggedOrBobIkmRk r ms p x)` with equal shapes are
equal on any reachable trace where `x.ct` is attacker-known and Alice's KEM coins have length 32. -/
theorem oppParity_of_spineRk_bob (i : ExternInterpretation) (r : ProtocolSetup)
    (hne : r.alice ≠ r.bob) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (p : PreKeyFields) (x : PreKeyRep)
    (hreach : (runTraceMoves r ms).Reachable DY.Libsignal.Composed.reachability)
    (hx_ct_ak : x.ct.AttackerKnows (runTraceMoves r ms))
    (halice_len32 : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot (runTraceMoves r ms) t →
      (gamma i S g (randTerm (t + 1) 32)).length = 32)
    (henc_inv : ∀ pk e, (DY.PQKem.kemEncap pk e).1.AttackerKnows (runTraceMoves r ms) →
      e.AttackerKnows (runTraceMoves r ms) ∨
      ∃ t a b ikA ikB spk pqpk opk ek ct keys, (runTraceMoves r ms).EventLoggedAt
          (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
        pk = pqpk ∧ e = randTerm (t + 1) 32)
    (hbob_ct_ak : ∀ b a ikB ikA spk pqpk opk ek ct keys idx, (runTraceMoves r ms).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx →
      ct.AttackerKnows (runTraceMoves r ms))
    {b' c' : Bool} {u' v' : DY.Bytes} (hu' : SpineRk (LoggedOrBobIkmRk r ms p x) b' u')
    (hv' : SpineRk (LoggedOrBobIkmRk r ms p x) c' v')
    (hsh : (gamma' i S g u').shape = (gamma' i S g v').shape) (hp : (b' ^^ c') = true) : u' = v' :=
  eq_of_shape_eq_of_spineRk i S g (ikAt_spkAt_false (runTraceMoves r ms)) (ekAt_ikAt_false (runTraceMoves r ms))
    (ekAt_spkAt_false (runTraceMoves r ms)) (ekAt_opkAt_false (runTraceMoves r ms))
    (fun _ _ h => h.elim loggedIkmRk_roleHoles fun ⟨h1, h2⟩ => h1 ▸ bobPreKeyIkm_roleHoles hne ms h2)
    (fun c₁ c₂ _ _ _ _ _ _ _ hB₁ hB₂ hc hss_sh => by
      cases c₁ <;> cases c₂ <;> try cases hc
      · exact loggedOrBobIkmRk_kemSS_eq hne hreach hx_ct_ak halice_len32 henc_inv hbob_ct_ak hB₁ hB₂ hss_sh
      · exact (loggedOrBobIkmRk_kemSS_eq hne hreach hx_ct_ak halice_len32 henc_inv hbob_ct_ak hB₂ hB₁ hss_sh.symm).symm)
    hu' hv' hsh hp

end Symbolic.Swarm.CREF.MacInv
