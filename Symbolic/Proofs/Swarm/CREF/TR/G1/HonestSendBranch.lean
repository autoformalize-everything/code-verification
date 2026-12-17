/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr

/-!
# Honest-Send Branch of MAC Inversion

Proves `g1b_honest_send_branch_strong`: under `HonestSkelUniq` and `AvailableIkShapeId`, if
`msg₀.mac = Trunc.trunc8 inp₀` is attacker-known and `inp₀` matches the receiver's `hmac` shape
under an honest salt agreeing with `k_own`, then either `inp₀` is attacker-known or `t₀` is an
`AuthenticDecryptRep`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg parseTrSignalMsg trMsgKeys trHonestWireMsg)
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (computeMac hmac kdfCk messageVersion)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)

abbrev macKdfSafe_c_trunc8_inv_strong := @macKdfSafe_tr_trunc8_inv_strong

abbrev HonestSkelUniq (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) : Prop :=
  Spine.HonestSkelUniqRk interpretation r₀ S g ms

@[expose] def AvailableIkShapeId (r₀ : ProtocolSetup) (ms : List Move) : Prop :=
  ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms), ShapeId st.myIk ∧ ShapeId st.peerIk

theorem g1b_honest_send_branch_strong (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (b ptext : HwBytes) (parsed : SignalMessage)
    (hSkel : HonestSkelUniq interpretation r₀ S g ms) (hIk : AvailableIkShapeId r₀ ms)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed) (t₀ : DY.Bytes)
    (msg₀ : TRSignalMsg) (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (st₀ : TRState)
    (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms)) (mkSeed : DY.Bytes)
    (hseed : recvSeed st₀ msg₀ = some mkSeed) (k_own : DY.Bytes)
    (hDecOk : interpretation aesCbcDecryptSymbol [parsed.ciphertext,
       gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext)
    (salt₁ inp₀ : DY.Bytes)
    (hsalt_gamma : gamma interpretation S g salt₁ = gamma interpretation S g k_own)
    (hmac_eq : msg₀.mac = Trunc.trunc8 inp₀)
    (htrunc_ak : (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms))
    (hsh_inp : (gamma' interpretation S g inp₀).shape = (gamma' interpretation S g
      (hmac (trMsgKeys salt₁ mkSeed).macKey
        (Concat.concat st₀.peerIk (Concat.concat st₀.myIk msg₀.wire)))).shape) :
    inp₀.AttackerKnows (runTraceMoves r₀ ms) ∨
    AuthenticDecryptRep interpretation r₀ S g ms b ptext msg₀ st₀ mkSeed k_own := by
  rcases macKdfSafe_c_trunc8_inv_strong r₀ ms inp₀ hreach htrunc_ak with
    h | ⟨pqSalt', seed', myIk', peerIk', a', ns', pn', m', pqMsg', t_s, st_s,
      rfl, hpq_ak, ht'_ak, ha_eq, hst_s, hmyIk_s, hpeerIk_s, hseed_s⟩
  · exact .inl h
  · right
    obtain ⟨_, hseed_sh, hmyIk_sh, hpeerIk_sh, hwire_sh⟩ :=
      shape_inp_honest_inj interpretation S g hsh_inp
    obtain ⟨v₀, pc₀, ev₀, hwire₀_eq, _⟩ := parseTrSignalMsg_eq_some_inv hparse₀
    obtain ⟨_, _, hrk_sh, _, _, _, _, _⟩ := trWire_shape_eq_imp_addr_eq interpretation interpretation
      S S g g messageVersion (dhPk a') ns' pn'
      (SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m') pqMsg'
      DY.TrWire.canonicalVariation v₀ msg₀.ratchetKey msg₀.counter pc₀ msg₀.ciphertext
      msg₀.pqRatchet ev₀ (hwire₀_eq ▸ hwire_sh)
    have hrk_eq : dhPk a' = msg₀.ratchetKey := by
      rw [ha_eq] at hrk_sh ⊢; exact eq_dhPk_randTerm32_of_shape_eq interpretation S g t_s hrk_sh
    have hseed_eq : seed' = mkSeed := by
      rw [← hseed_s] at hseed_sh ⊢
      exact hSkel st_s hst_s st₀ hst₀ msg₀ mkSeed
        (fun _ => hrk_eq ▸ ha_eq.symm ▸ shapeId_dhPk_randTerm32 t_s) hseed hseed_sh
    exact g1b_honest_send_branch_core interpretation hEq r₀ S g ms b ptext parsed hTryFrom
      t₀ msg₀ ht₀ hparse₀ st₀ mkSeed hseed k_own hDecOk
      salt₁ pqSalt' seed' myIk' peerIk' a' m' pqMsg' ns' pn'
      hsalt_gamma hmac_eq hsh_inp hpq_ak (hmac_eq ▸ ht'_ak) hrk_eq hseed_eq
      (hmyIk_s ▸ eq_of_shape_eq_of_shapeId (hIk st_s hst_s).1 (hIk st₀ hst₀).2 (hmyIk_s.symm ▸ hmyIk_sh))
      (hpeerIk_s ▸ eq_of_shape_eq_of_shapeId (hIk st_s hst_s).2 (hIk st₀ hst₀).1 (hpeerIk_s.symm ▸ hpeerIk_sh))

end Symbolic.Swarm.CREF.TR.G1
