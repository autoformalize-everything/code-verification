/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.CREF.TR.G1.NotOpaqueMac
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure

/-!
# Case Split on Received Triple Ratchet MACs

Proves `g1a_case_split`: under `¬RecvCollision` at a received representation `t₀`, either the
receiver's seed `mkSeed` is attacker-known, or `msg₀.mac = Trunc.trunc8 inp₀` where `inp₀` is
either an honest send's `hmac` (`G1bHonestSendCaseB3`) or attacker-known (`G1cOwnKeyCaseB3`), in
each case matching the receiver's `hmac` shape under an honest salt.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg parseTrSignalMsg trMsgKeys trHonestWireMsg)
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (computeMac hmac)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvDecStep

abbrev macKdfSafe_c_trunc8_inv := @macKdfSafe_tr_trunc8_inv

/-! ## Branch definitions -/

abbrev TripleEq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (s₁ s₂ mkSeed : DY.Bytes) : Prop :=
  (gamma i S g (trMsgKeys s₁ mkSeed).cipherKey = gamma i S g (trMsgKeys s₂ mkSeed).cipherKey) ∧
  (gamma i S g (trMsgKeys s₁ mkSeed).macKey = gamma i S g (trMsgKeys s₂ mkSeed).macKey) ∧
  (gamma i S g (trMsgKeys s₁ mkSeed).iv = gamma i S g (trMsgKeys s₂ mkSeed).iv)

/-- Existence of an honest salt `salt₁ ∈ honestSalts r₀ ms` whose key triple on `mkSeed` agrees
with `k_own` under `gamma` and at which `AuthenticDecryptRep` holds. -/
@[expose] def AuthenticDecryptRepB3_g1 (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b ptext : HwBytes) (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed k_own : DY.Bytes) : Prop :=
  ∃ salt₁ ∈ honestSalts r₀ ms,
    TripleEq interpretation S g salt₁ k_own mkSeed ∧
    AuthenticDecryptRep interpretation r₀ S g ms b ptext msg₀ st₀ mkSeed salt₁

/-- Honest-send MAC branch: `msg₀.mac = Trunc.trunc8 inp₀` for an honest `hmac` shape-matching the
receiver's `hmac` under an honest salt matching `k_own` on `mkSeed`. -/
@[expose] def G1bHonestSendCaseB3 (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed k_own : DY.Bytes) : Prop :=
  ∃ (salt₁ : DY.Bytes), salt₁ ∈ honestSalts r₀ ms ∧
    TripleEq interpretation S g salt₁ k_own mkSeed ∧
    ∃ (pqSalt_s seed_s myIk_s peerIk_s a_s m_s pqMsg_s : DY.Bytes) (ns_s pn_s : UInt32),
      let wire_s := trHonestWireMsg (dhPk a_s) ns_s pn_s
        (SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s)
        pqMsg_s
      let inp₀ := hmac (trMsgKeys pqSalt_s seed_s).macKey
        (Concat.concat myIk_s (Concat.concat peerIk_s wire_s))
      msg₀.mac = Trunc.trunc8 inp₀ ∧
      (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms) ∧
      (gamma' interpretation S g inp₀).shape =
        (gamma' interpretation S g (hmac (trMsgKeys salt₁ mkSeed).macKey
          (Concat.concat st₀.peerIk (Concat.concat st₀.myIk msg₀.wire)))).shape

/-- Attacker-known MAC-input branch: `msg₀.mac = Trunc.trunc8 inp₀` with `inp₀` attacker-known and
shape-matching the receiver's `hmac` under an honest salt matching `k_own` on `mkSeed`. -/
@[expose] def G1cOwnKeyCaseB3 (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed k_own : DY.Bytes) : Prop :=
  ∃ (salt₁ inp₀ : DY.Bytes), salt₁ ∈ honestSalts r₀ ms ∧
    TripleEq interpretation S g salt₁ k_own mkSeed ∧
    msg₀.mac = Trunc.trunc8 inp₀ ∧
    inp₀.AttackerKnows (runTraceMoves r₀ ms) ∧
    (gamma' interpretation S g inp₀).shape =
      (gamma' interpretation S g (hmac (trMsgKeys salt₁ mkSeed).macKey
        (Concat.concat st₀.peerIk (Concat.concat st₀.myIk msg₀.wire)))).shape

/-! ## MAC helpers & `¬RecvCollision` projections -/

theorem attackerKnows_mac_of_parseTrSignalMsg {tr : ExecTrace} {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg) :
    msg.mac.AttackerKnows tr := by
  obtain ⟨_, hsp, _, _, _, _, _⟩ := parseTrSignalMsg_unpack hparse
  have hkn := Concat.attacker_knows_split t (t.length - Trunc.trunc8Length) tr ht
  rw [hsp] at hkn; exact hkn.2

theorem gamma_computeMac_congr_macKey (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (mk₁ mk₂ peerIk myIk wire : DY.Bytes)
    (hmk : gamma interpretation S g mk₁ = gamma interpretation S g mk₂) :
    gamma interpretation S g (computeMac mk₁ peerIk myIk wire) =
      gamma interpretation S g (computeMac mk₂ peerIk myIk wire) := by
  unfold computeMac hmac
  rw [Symbolic.Swarm.CREF.TR.gamma_trunc8, Symbolic.Swarm.CREF.TR.gamma_trunc8,
    gamma_kdfExtract_tr, gamma_kdfExtract_tr, hmk]

theorem not_memoCollisionOn_of_not_recvCollision (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (t₀ : DY.Bytes)
    (msg₀ : TRSignalMsg) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀) :
    ¬MemoCollisionOn interpretation r₀ S g
      (fun u => u.AttackerKnows (runTraceMoves r₀ ms)) (runTraceMoves r₀ ms) (runVis r₀ ms)
      (t₀ :: (whisperTrials interpretation r₀ S g (runTraceMoves r₀ ms) msg₀).flatMap
        (trialTerms (honestSalts r₀ ms) msg₀)) [] :=
  fun h => hNotCol (by unfold RecvCollision; rw [hparse₀]; exact .inl h)

theorem not_ownSaltMacCollision_of_not_recvCollision (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (t₀ : DY.Bytes)
    (msg₀ : TRSignalMsg) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀) :
    ¬MacTagForgeryOrCollision interpretation S g
      (fun u => u.AttackerKnows (runTraceMoves r₀ ms)) (honestSalts r₀ ms) msg₀
      (whisperTrials interpretation r₀ S g (runTraceMoves r₀ ms) msg₀) :=
  fun h => hNotCol (by unfold RecvCollision; rw [hparse₀]; exact .inr h)

/-! ## Main case split -/

theorem g1a_case_split (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (b : HwBytes) (t₀ : DY.Bytes)
    (msg₀ : TRSignalMsg) (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t₀)
    (st₀ : TRState) (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (mkSeed : DY.Bytes) (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (k_own : DY.Bytes) (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : b.drop (b.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire)) :
    mkSeed.AttackerKnows (runTraceMoves r₀ ms) ∨
    G1bHonestSendCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own ∨
    G1cOwnKeyCaseB3 interpretation r₀ S g ms msg₀ st₀ mkSeed k_own := by
  by_cases hSeedKnows : mkSeed.AttackerKnows (runTraceMoves r₀ ms)
  · exact .inl hSeedKnows
  · obtain ⟨hns_mac, hpt_mac⟩ :=
      g1_rep_of_recvRepresentations interpretation r₀ S g ms b t₀ msg₀ ht₀ hparse₀
    have hmac₀_gamma : gamma interpretation S g msg₀.mac = b.drop (b.length - 8) :=
      (ht₀.2.2.2 msg₀ hparse₀).2.1
    have hctx_ex : ∃ ctx ∈ whisperTrials interpretation r₀ S g (runTraceMoves r₀ ms) msg₀,
        ctx.peerIk = st₀.peerIk ∧ ctx.myIk = st₀.myIk ∧
        ctx.ownSalts = ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀ ∧ ctx.seed? = some mkSeed := by
      unfold recvSeed at hseed
      split at hseed
      · next hver =>
        split at hseed
        · cases hseed
        · next c fresh hrc =>
          simp only [Option.map_eq_some_iff] at hseed
          obtain ⟨⟨_, _⟩, hcmk, rfl⟩ := hseed
          exact ⟨_, Symbolic.Swarm.Stage1Trials.whisperTrials_mem_of_recvChainFor_some
            hver hst₀ hrc hcmk, rfl, rfl, rfl, rfl⟩
      · cases hseed
    obtain ⟨ctx, hctx, hpeer, hmy, hsalts, hctx_seed⟩ := hctx_ex
    obtain ⟨salt₁, hsalt₁, hTripleEq⟩ :=
      Symbolic.Swarm.Stage1Trials.exists_honestSalt_of_not_ownSaltMacCollision
        hctx hctx_seed (hsalts ▸ hk_own) hSeedKnows (by rw [hpeer, hmy, ← hMacBytes, hmac₀_gamma])
        (not_ownSaltMacCollision_of_not_recvCollision interpretation r₀ S g ms t₀ msg₀ hparse₀ hNotCol)
    have hMacEq : gamma interpretation S g msg₀.mac = gamma interpretation S g
        (computeMac (trMsgKeys salt₁ mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire) :=
      hmac₀_gamma.trans (hMacBytes.trans (gamma_computeMac_congr_macKey
        interpretation S g _ _ _ _ _ hTripleEq.2.1).symm)
    have hShMac := g1_noSelfMemo_len8_of_notSpqrHeaded interpretation r₀ S g ms b t₀ msg₀ ht₀ hparse₀
      hns_mac (notOpaqueHeaded_mac_of_parseTrSignalMsg hparse₀)
      (not_memoCollisionOn_of_not_recvCollision interpretation r₀ S g ms t₀ msg₀ hparse₀ hNotCol)
      st₀ hst₀ salt₁ hsalt₁ mkSeed hseed (.inl hpt_mac) hMacEq
    let rhsHmac := hmac (trMsgKeys salt₁ mkSeed).macKey
      (Concat.concat st₀.peerIk (Concat.concat st₀.myIk msg₀.wire))
    have hview : DY.Bytes.view? (gamma' interpretation S g msg₀.mac).shape DY.Trunc.Trunc8.SubF =
        some { input := (gamma' interpretation S g rhsHmac).shape } := by
      rw [hShMac]; unfold computeMac; rw [shape_trunc8_tr]
      exact DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) _
    obtain ⟨inp₀, hmac_eq, hshape_eq⟩ := (view?_trunc8_shape_eq_some_iff
      interpretation S g msg₀.mac (gamma' interpretation S g rhsHmac).shape).mp hview
    have hmac_knows : (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms) :=
      hmac_eq ▸ attackerKnows_mac_of_parseTrSignalMsg ht₀.1 hparse₀
    rcases macKdfSafe_c_trunc8_inv r₀ ms inp₀ hreach hmac_knows with
      h | ⟨pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, ns_s, pn_s, m_s, pqMsg_s, rfl⟩
    · exact .inr (.inr ⟨salt₁, inp₀, hsalt₁, hTripleEq, hmac_eq, h, hshape_eq⟩)
    · exact .inr (.inl ⟨salt₁, hsalt₁, hTripleEq,
        pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s, pqMsg_s, ns_s, pn_s,
        hmac_eq, hmac_knows, hshape_eq⟩)

end Symbolic.Swarm.CREF.TR.G1
