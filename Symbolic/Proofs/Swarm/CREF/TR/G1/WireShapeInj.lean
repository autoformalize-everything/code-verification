/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import Init.Data.String
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Honest Wire Representation Upgrade, `ShapeId`, and Shape Injectivity Modulo KEM Leaves

Defines `recvSeed`, `AuthenticDecryptRep`, `ShapeId`, and `ShapeModKem.KemLeaf`, and proves
`g1b_honest_send_branch_core`, `eq_dhPk_randTerm32_of_shape_eq`, `not_bobStart_of_bobDone`,
and per-functor `.shape` injectivity/disjointness for Triple Ratchet and PQXDH KDF terms.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace DY.Libsignal.Composed.Refinement

open DY.Libsignal.TripleRatchet in
@[expose] def recvSeed (st : TRState) (msg : TRSignalMsg) : Option DY.Bytes :=
  if msg.version = messageVersion then
    match recvChainFor st.toDRState msg.ratchetKey with
    | none => none
    | some (c, _) => (consumeMessageKey c msg.counter).map (·.1)
  else none

end DY.Libsignal.Composed.Refinement

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg RecvChain parseTrSignalMsg trMsgKeys
  trHonestWireMsg consumeMessageKey computeMac findRecvChain hmac hkdfBlock1 hkdfBlock2
  hkdfBlock3 lit messageVersion)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvRep (gamma_concat)
open Symbolic.Swarm.CREF.TR.RecvDecStep (shape_kdfExtract_tr shape_concat_tr)

unseal DY.Bytes in
theorem kdfExtract_injective {s₁ i₁ s₂ i₂ : DY.Bytes}
    (h : KdfExtract.kdfExtract s₁ i₁ = KdfExtract.kdfExtract s₂ i₂) : s₁ = s₂ ∧ i₁ = i₂ := by
  injection DY.BytesView.pack_inj.mp h with h1 h2; exact ⟨h1, h2⟩

theorem shape_hmac_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {k₁ m₁ k₂ m₂ : DY.Bytes}
    (h : (gamma' i S g (hmac k₁ m₁)).shape = (gamma' i S g (hmac k₂ m₂)).shape) :
    (gamma' i S g k₁).shape = (gamma' i S g k₂).shape ∧
    (gamma' i S g m₁).shape = (gamma' i S g m₂).shape := by
  unfold hmac at h; rw [shape_kdfExtract_tr, shape_kdfExtract_tr] at h
  exact kdfExtract_injective h

theorem shape_trMsgKeys_macKey_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {pqSalt₁ seed₁ pqSalt₂ seed₂ : DY.Bytes}
    (h : (gamma' i S g (trMsgKeys pqSalt₁ seed₁).macKey).shape =
      (gamma' i S g (trMsgKeys pqSalt₂ seed₂).macKey).shape) :
    (gamma' i S g pqSalt₁).shape = (gamma' i S g pqSalt₂).shape ∧
    (gamma' i S g seed₁).shape = (gamma' i S g seed₂).shape := by
  dsimp only [trMsgKeys, hkdfBlock2] at h
  exact shape_hmac_inj i S g (shape_hmac_inj i S g h).1

theorem shape_inp_honest_inj (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {pqSalt₁ seed₁ myIk₁ peerIk₁ wire₁ pqSalt₂ seed₂ myIk₂ peerIk₂ wire₂ : DY.Bytes}
    (h : (gamma' i S g (hmac (trMsgKeys pqSalt₁ seed₁).macKey
        (Concat.concat myIk₁ (Concat.concat peerIk₁ wire₁)))).shape =
      (gamma' i S g (hmac (trMsgKeys pqSalt₂ seed₂).macKey
        (Concat.concat myIk₂ (Concat.concat peerIk₂ wire₂)))).shape) :
    (gamma' i S g pqSalt₁).shape = (gamma' i S g pqSalt₂).shape ∧
    (gamma' i S g seed₁).shape = (gamma' i S g seed₂).shape ∧
    (gamma' i S g myIk₁).shape = (gamma' i S g myIk₂).shape ∧
    (gamma' i S g peerIk₁).shape = (gamma' i S g peerIk₂).shape ∧
    (gamma' i S g wire₁).shape = (gamma' i S g wire₂).shape := by
  obtain ⟨hmackey, hcat1⟩ := shape_hmac_inj i S g h
  obtain ⟨hpq, hseed⟩ := shape_trMsgKeys_macKey_inj i S g hmackey
  repeat rw [shape_concat_tr] at hcat1
  obtain ⟨hmy, hcat2⟩ := concat_injective hcat1
  obtain ⟨hpeer, hwire⟩ := concat_injective hcat2
  exact ⟨hpq, hseed, hmy, hpeer, hwire⟩

theorem gamma_kdfExtract_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (s ikm : DY.Bytes) :
    gamma i S g (KdfExtract.kdfExtract s ikm) =
      CryptoGames.HMAC.hmacWith (DY.Libsignal.Refinement.sha256CompressFunction i)
        (gamma i S g s) (gamma i S g ikm) := by
  unfold gamma gamma'
  show ((({ salt := s, ikm := ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).rec
    (concretizeAll i S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g)]; rfl

theorem gamma_hmac_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k m : DY.Bytes) :
    gamma i S g (hmac k m) =
      CryptoGames.HMAC.hmacWith (DY.Libsignal.Refinement.sha256CompressFunction i)
        (gamma i S g k) (gamma i S g m) :=
  gamma_kdfExtract_tr i S g k m

theorem gamma_hkdfBlock1_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (info : DY.Bytes) {prk₁ prk₂ : DY.Bytes} (hprk : gamma i S g prk₁ = gamma i S g prk₂) :
    gamma i S g (hkdfBlock1 prk₁ info) = gamma i S g (hkdfBlock1 prk₂ info) := by
  dsimp only [hkdfBlock1]; rw [gamma_hmac_tr, gamma_hmac_tr, hprk]

theorem gamma_hkdfBlock2_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (info : DY.Bytes) {prk₁ prk₂ : DY.Bytes} (hprk : gamma i S g prk₁ = gamma i S g prk₂) :
    gamma i S g (hkdfBlock2 prk₁ info) = gamma i S g (hkdfBlock2 prk₂ info) := by
  dsimp only [hkdfBlock2]
  rw [gamma_hmac_tr, gamma_hmac_tr, gamma_concat i S g (hkdfBlock1 prk₁ info),
    gamma_concat i S g (hkdfBlock1 prk₂ info), hprk, gamma_hkdfBlock1_eq i S g info hprk]

theorem gamma_hkdfBlock3_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (info : DY.Bytes) {prk₁ prk₂ : DY.Bytes} (hprk : gamma i S g prk₁ = gamma i S g prk₂) :
    gamma i S g (hkdfBlock3 prk₁ info) = gamma i S g (hkdfBlock3 prk₂ info) := by
  dsimp only [hkdfBlock3]
  rw [gamma_hmac_tr, gamma_hmac_tr, gamma_concat i S g (hkdfBlock2 prk₁ info),
    gamma_concat i S g (hkdfBlock2 prk₂ info), hprk, gamma_hkdfBlock2_eq i S g info hprk]

theorem gamma_trMsgKeys_eq_of_gamma_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {pqSalt₁ seed₁ pqSalt₂ seed₂ : DY.Bytes}
    (hpq : gamma i S g pqSalt₁ = gamma i S g pqSalt₂)
    (hseed : gamma i S g seed₁ = gamma i S g seed₂) :
    gamma i S g (trMsgKeys pqSalt₁ seed₁).cipherKey =
      gamma i S g (trMsgKeys pqSalt₂ seed₂).cipherKey ∧
    gamma i S g (trMsgKeys pqSalt₁ seed₁).macKey =
      gamma i S g (trMsgKeys pqSalt₂ seed₂).macKey ∧
    gamma i S g (trMsgKeys pqSalt₁ seed₁).iv =
      gamma i S g (trMsgKeys pqSalt₂ seed₂).iv := by
  have hprk : gamma i S g (hmac pqSalt₁ seed₁) = gamma i S g (hmac pqSalt₂ seed₂) := by
    rw [gamma_hmac_tr, gamma_hmac_tr, hpq, hseed]
  exact ⟨gamma_hkdfBlock1_eq i S g _ hprk, gamma_hkdfBlock2_eq i S g _ hprk,
    gamma_hkdfBlock3_eq i S g _ hprk⟩

theorem gamma_symEnc_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k iv m : DY.Bytes) :
    gamma i S g (SymEnc.symEnc k iv m) = (i DY.Libsignal.Refinement.aesCbcEncryptSymbol
        [gamma i S g m, gamma i S g k, (gamma i S g iv).take 16]).getD [] := by
  unfold gamma gamma'
  show ((({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack).rec
    (concretizeAll i S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSym i) (concretizeAll i S g)]; rfl

theorem gamma_m_eq_ptext_of_decOk (i : ExternInterpretation) (hEq : ExternCryptoLawsHold i)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    {pqSalt_s seed_s m_s k_own mkSeed : DY.Bytes} {ctBytes ptext : HwBytes}
    (hpq : gamma i S g pqSalt_s = gamma i S g k_own)
    (hseed : gamma i S g seed_s = gamma i S g mkSeed)
    (hct : gamma i S g (SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey
        (trMsgKeys pqSalt_s seed_s).iv m_s) = ctBytes)
    (hDecOk : i aesCbcDecryptSymbol [ctBytes, gamma i S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma i S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext) :
    gamma i S g m_s = ptext := by
  obtain ⟨hck, _, hiv⟩ := gamma_trMsgKeys_eq_of_gamma_eq i S g hpq hseed
  rw [← hct, gamma_symEnc_tr, hck, hiv, hEq.aes_cbc_decrypt_inverts_encrypt] at hDecOk
  exact Option.some.inj hDecOk

theorem shape_literalToBytes (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (b : ByteArray) :
    (gamma' i S g (Literal.literalToBytes b)).shape = Literal.literalToBytes b := by
  unfold gamma'
  show ((({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack).rec
    (concretizeAll i S g)).shape = _
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll i S g)]; rfl

theorem version_eq_messageVersion_of_recvSeed {st₀ : TRState} {msg₀ : TRSignalMsg}
    {mkSeed : DY.Bytes} (hseed : recvSeed st₀ msg₀ = some mkSeed) :
    msg₀.version = messageVersion := by
  unfold recvSeed at hseed; split at hseed <;> [assumption; contradiction]

theorem length_hmac_tr (k m : DY.Bytes) : (hmac k m).length = 32 := by
  simp only [hmac, KdfExtract.kdfExtract]
  grind [DY.KdfExtract.KdfExtract.SubF.length_eq_1]

theorem length_computeMac_tr (macKey senderIk receiverIk wire : DY.Bytes) :
    (computeMac macKey senderIk receiverIk wire).length = Trunc.trunc8Length := by
  simp [computeMac, Trunc.length_trunc8, length_hmac_tr, Trunc.trunc8Length]

theorem parseTrSignalMsg_trHonestWireMsg_computeMac
    (rk_s : DY.Bytes) (ns_s pn_s : UInt32) (ct_s pqMsg_s macKey myIk peerIk : DY.Bytes) :
    let wire_s := trHonestWireMsg rk_s ns_s pn_s ct_s pqMsg_s
    let mac_s := computeMac macKey myIk peerIk wire_s
    parseTrSignalMsg (Concat.concat wire_s mac_s) = some
      { wire := wire_s, mac := mac_s, version := messageVersion,
        ratchetKey := rk_s, counter := ns_s, ciphertext := ct_s, pqRatchet := pqMsg_s } := by
  intro wire_s mac_s; unfold parseTrSignalMsg
  have hlen : (Concat.concat wire_s mac_s).length - Trunc.trunc8Length = wire_s.length := by
    rw [Concat.length_concat, length_computeMac_tr]; omega
  rw [hlen, Concat.split_concat]
  simp only [wire_s, trHonestWireMsg, Bind.bind, Pure.pure, Option.bind_some,
    DY.TrWire.trWireMsgFields?_trWireMsg]; rfl

theorem parseTrSignalMsg_eq_some_inv {t₀ : DY.Bytes} {msg₀ : TRSignalMsg}
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) :
    ∃ (v₀ : UInt8) (pc₀ : UInt32) (ev₀ : DY.TrWire.EncodingVariation),
      msg₀.wire = DY.TrWire.trWireMsg v₀ msg₀.ratchetKey msg₀.counter pc₀ msg₀.ciphertext
        msg₀.pqRatchet ev₀ ∧
      msg₀.version = v₀ % 16 := by
  unfold parseTrSignalMsg at hparse₀
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hparse₀
  obtain ⟨⟨wire, mac⟩, _, x, hwf, rfl⟩ := hparse₀
  have hv := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
  change wire.view? DY.TrWire.TrWireMsg.SubF = some x at hwf
  rw [hwf] at hv; exact ⟨x.version, x.previousCounter, x.encodingVariation, hv.symm, rfl⟩

/-- Authentic decrypt representation `(t', msg', ptTerm, pqSalt)` witnessing MAC verification and
ciphertext decryption under `trMsgKeys pqSalt mkSeed`. -/
@[expose] def AuthenticDecryptRep (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b ptext : HwBytes) (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed k_own : DY.Bytes) : Prop :=
  ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (ptTerm pqSalt : DY.Bytes),
    t' ∈ recvRepresentations interpretation r₀ S g ms b ∧
    t'.AttackerKnows (runTraceMoves r₀ ms) ∧
    pqSalt.AttackerKnows (runTraceMoves r₀ ms) ∧
    gamma interpretation S g pqSalt = gamma interpretation S g k_own ∧
    gamma interpretation S g t' = b ∧
    parseTrSignalMsg t' = some msg' ∧
    msg'.version = msg₀.version ∧
    msg'.ratchetKey = msg₀.ratchetKey ∧
    msg'.counter = msg₀.counter ∧
    gamma interpretation S g msg'.pqRatchet = gamma interpretation S g msg₀.pqRatchet ∧
    msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
    DY.SymEnc.symDec (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv
      msg'.ciphertext = some ptTerm ∧
    gamma interpretation S g ptTerm = ptext

theorem g1b_honest_send_branch_core
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b ptext : HwBytes) (parsed : SignalMessage)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (st₀ : TRState)
    (mkSeed : DY.Bytes) (hseed : recvSeed st₀ msg₀ = some mkSeed) (k_own : DY.Bytes)
    (hDecOk : interpretation aesCbcDecryptSymbol [parsed.ciphertext,
       gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext)
    (salt₁ pqSalt_s seed_s myIk_s peerIk_s a_s m_s pqMsg_s : DY.Bytes) (ns_s pn_s : UInt32)
    (hsalt_gamma : gamma interpretation S g salt₁ = gamma interpretation S g k_own)
    (hmac_eq : msg₀.mac = computeMac (trMsgKeys pqSalt_s seed_s).macKey myIk_s peerIk_s
      (trHonestWireMsg (dhPk a_s) ns_s pn_s
        (SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s)
        pqMsg_s))
    (hsh_inp : (gamma' interpretation S g (hmac (trMsgKeys pqSalt_s seed_s).macKey
        (Concat.concat myIk_s (Concat.concat peerIk_s (trHonestWireMsg (dhPk a_s) ns_s pn_s
          (SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s)
          pqMsg_s))))).shape =
      (gamma' interpretation S g (hmac (trMsgKeys salt₁ mkSeed).macKey
        (Concat.concat st₀.peerIk (Concat.concat st₀.myIk msg₀.wire)))).shape)
    (hpqSalt_kn : pqSalt_s.AttackerKnows (runTraceMoves r₀ ms))
    (ht'_kn : (Concat.concat (trHonestWireMsg (dhPk a_s) ns_s pn_s
        (SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s)
        pqMsg_s) msg₀.mac).AttackerKnows (runTraceMoves r₀ ms))
    (hrk_eq : dhPk a_s = msg₀.ratchetKey) (hseed_eq : seed_s = mkSeed)
    (hmyIk_eq : myIk_s = st₀.peerIk) (hpeerIk_eq : peerIk_s = st₀.myIk) :
    AuthenticDecryptRep interpretation r₀ S g ms b ptext msg₀ st₀ mkSeed k_own := by
  let ct_s := SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s
  let wire_s := trHonestWireMsg (dhPk a_s) ns_s pn_s ct_s pqMsg_s
  let t' := Concat.concat wire_s msg₀.mac
  let msg' : TRSignalMsg :=
    { wire := wire_s, mac := msg₀.mac, version := messageVersion, ratchetKey := dhPk a_s,
      counter := ns_s, ciphertext := ct_s, pqRatchet := pqMsg_s }
  obtain ⟨hpq_sh, hseed_sh, _, _, hwire_sh⟩ := shape_inp_honest_inj interpretation S g hsh_inp
  have hpq_gamma := (gamma_eq_of_shape_eq interpretation S g pqSalt_s salt₁ hpq_sh).trans hsalt_gamma
  have hseed_gamma := gamma_eq_of_shape_eq interpretation S g seed_s mkSeed hseed_sh
  have hwire_gamma := gamma_eq_of_shape_eq interpretation S g wire_s msg₀.wire hwire_sh
  obtain ⟨v₀, pc₀, ev₀, hwire₀_eq, _⟩ := parseTrSignalMsg_eq_some_inv hparse₀
  obtain ⟨_, _, hsh_rk, hctr_eq, _, hsh_ct, hsh_pq, _⟩ :=
    trWire_shape_eq_imp_addr_eq interpretation interpretation S S g g
      messageVersion (dhPk a_s) ns_s pn_s ct_s pqMsg_s DY.TrWire.canonicalVariation
      v₀ msg₀.ratchetKey msg₀.counter pc₀ msg₀.ciphertext msg₀.pqRatchet ev₀
      (hwire₀_eq ▸ hwire_sh)
  have hver_eq : messageVersion = msg₀.version := (version_eq_messageVersion_of_recvSeed hseed).symm
  have hct_gamma := gamma_eq_of_shape_eq interpretation S g ct_s msg₀.ciphertext hsh_ct
  have hpqMsg_gamma := gamma_eq_of_shape_eq interpretation S g pqMsg_s msg₀.pqRatchet hsh_pq
  have hrk_gamma := gamma_eq_of_shape_eq interpretation S g (dhPk a_s) msg₀.ratchetKey hsh_rk
  obtain ⟨hwire₀_take, hmac₀_drop, hmac₀_ns, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
  have hwire_take := hwire_gamma.trans hwire₀_take
  have ht'_gamma : gamma interpretation S g t' = b := by
    dsimp only [t']; rw [gamma_concat, hwire_take, hmac₀_drop, List.take_append_drop]
  have hparse' : parseTrSignalMsg t' = some msg' := by
    dsimp only [t', msg']; rw [hmac_eq]
    exact parseTrSignalMsg_trHonestWireMsg_computeMac _ _ _ _ _ _ _ _
  have ht'_mem : t' ∈ recvRepresentations interpretation r₀ S g ms b := by
    refine ⟨ht'_kn, ht'_gamma, by rw [hparse']; rfl, fun msg hmsg => ?_⟩
    rw [hparse'] at hmsg; injection hmsg with hmsg_eq; subst hmsg_eq
    refine ⟨hwire_take, hmac₀_drop, hmac₀_ns, fun m hm => ?_⟩
    obtain ⟨hct_m, hrk_m, hpq_m, hctr_m, hver_m⟩ := htry₀ m hm
    exact ⟨hct_gamma.trans hct_m, hrk_gamma.trans hrk_m, hpqMsg_gamma.trans hpq_m,
      by dsimp only [msg']; rw [hctr_eq, hctr_m], by dsimp only [msg']; rw [hver_eq, hver_m]⟩
  have hm_ptext := gamma_m_eq_ptext_of_decOk interpretation hEq S g hpq_gamma hseed_gamma
    (hct_gamma.trans (htry₀ parsed hTryFrom).1) hDecOk
  refine ⟨t', msg', m_s, pqSalt_s, ht'_mem, ht'_kn, hpqSalt_kn, hpq_gamma, ht'_gamma, hparse',
    hver_eq, hrk_eq, hctr_eq, hpqMsg_gamma, ?_, ?_, hm_ptext⟩
  · dsimp only [msg']; rw [← hseed_eq, ← hmyIk_eq, ← hpeerIk_eq]; exact hmac_eq
  · dsimp only [msg', ct_s]; rw [← hseed_eq]; exact DY.SymEnc.symDec_symEnc _ _ _

/-! ## Shape-Identity (`ShapeId`), `Variant` Shapes, and `dhPk (randTerm t 32)` Inversion -/

/-- A term `u` whose `.shape` under `gamma'` is identically `u` (holds for all pure DR terms). -/
@[expose] def ShapeId (u : DY.Bytes) : Prop :=
  ∀ (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost), (gamma' i S g u).shape = u

theorem eq_of_shape_eq_of_shapeId {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {u₁ u₂ : DY.Bytes} (h₁ : ShapeId u₁) (h₂ : ShapeId u₂)
    (hsh : (gamma' i S g u₁).shape = (gamma' i S g u₂).shape) : u₁ = u₂ := by
  rw [h₁ i S g, h₂ i S g] at hsh; exact hsh

theorem shape_randTerm_of_ne_zero (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t n : Nat) (hn : n ≠ 0) :
    (gamma' i S g (randTerm t n)).shape = randTerm t n := by
  unfold gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]
  dsimp only [concretizeRandom]; simp [hn]; rfl

theorem shape_dhPk_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk : DY.Bytes) :
    (gamma' i S g (dhPk sk)).shape = dhPk (gamma' i S g sk).shape := by
  unfold gamma'
  show ((({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec
    (concretizeAll i S g)).shape = _
  rw [DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)]; rfl

theorem shape_x25519Variant_raw_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (k : DY.Bytes) (v : Fin 4) (t : Fin 8 := 0) :
    (gamma' i S g
        (({ key := k, variation := v, torsion := t } : DY.X25519.Variant.SubF DY.Bytes).pack)).shape =
      ({ key := (gamma' i S g k).shape, variation := v, torsion := t } :
        DY.X25519.Variant.SubF DY.Bytes).pack := by
  unfold gamma'; rw [DY.Bytes.rec_eq (concretizeVariant i) (concretizeAll i S g)]; rfl

theorem shapeId_literalToBytes (b : ByteArray) : ShapeId (Literal.literalToBytes b) :=
  fun i S g => shape_literalToBytes i S g b

theorem shapeId_randTerm32 (t : Nat) : ShapeId (randTerm t 32) :=
  fun i S g => shape_randTerm_of_ne_zero i S g t 32 (by decide)

theorem shapeId_concat {l r : DY.Bytes} (hl : ShapeId l) (hr : ShapeId r) :
    ShapeId (Concat.concat l r) := fun i S g => by
  rw [shape_concat_tr, hl i S g, hr i S g]

theorem shapeId_dhPk {sk : DY.Bytes} (hsk : ShapeId sk) : ShapeId (dhPk sk) := fun i S g => by
  rw [shape_dhPk_tr, hsk i S g]

/-- Every honest-send ephemeral DH public key `dhPk (randTerm t 32)` satisfies `ShapeId`. -/
theorem shapeId_dhPk_randTerm32 (t : Nat) : ShapeId (dhPk (randTerm t 32)) :=
  shapeId_dhPk (shapeId_randTerm32 t)

theorem mem_recv_of_findRecvChain_eq_some {chains : List RecvChain} {rk : DY.Bytes}
    {c : RecvChain} (h : findRecvChain chains rk = some c) :
    c ∈ chains ∧ c.ratchetKey = rk :=
  ⟨List.mem_of_find?_eq_some h,
   beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == rk) h)⟩

theorem view?_dhPk_shape_eq_some_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (u sh_sk : DY.Bytes)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.DiffieHellman.DhPk.SubF = some { sk := sh_sk }) :
    ∃ sk : DY.Bytes, u = dhPk sk ∧ (gamma' i S g sk).shape = sh_sk :=
  Symbolic.Swarm.CREF.gamma'_view?_dhPk_shape_inv i S g u sh_sk h

theorem view?_random32_shape_eq_some_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (u : DY.Bytes) (t : Nat)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.Random.Random =
      some { timestamp := t, size := 32 }) :
    u = randTerm t 32 :=
  (Symbolic.Swarm.CREF.gamma'_view?_random_shape_inv i S g u t 32 h).2

/-- For any `u : DY.Bytes`, if `(gamma' i S g (dhPk (randTerm t 32))).shape = (gamma' i S g u).shape`,
then `dhPk (randTerm t 32) = u`. -/
theorem eq_dhPk_randTerm32_of_shape_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : Nat) {u : DY.Bytes}
    (hsh : (gamma' i S g (dhPk (randTerm t 32))).shape = (gamma' i S g u).shape) :
    dhPk (randTerm t 32) = u := by
  rw [shape_dhPk_tr, shape_randTerm_of_ne_zero i S g t 32 (by decide)] at hsh
  have hv : DY.Bytes.view? (gamma' i S g u).shape DY.DiffieHellman.DhPk.SubF =
      some { sk := randTerm t 32 } := by
    rw [← hsh]; exact DY.BytesView.view_pack (SubF := DY.DiffieHellman.DhPk.SubF) _
  obtain ⟨sk, rfl, hsk⟩ := view?_dhPk_shape_eq_some_inv i S g u (randTerm t 32) hv
  have hv_sk : DY.Bytes.view? (gamma' i S g sk).shape DY.Random.Random =
      some { timestamp := t, size := 32 } := by
    rw [hsk]; exact DY.BytesView.view_pack (SubF := DY.Random.Random) _
  rw [view?_random32_shape_eq_some_inv i S g sk t hv_sk]

/-! ## Bob Session-Start Exclusion under `PathFaithful` -/

namespace Spine

/-- Under `PathFaithful`, a call on pre-key bytes whose base key matches an earlier `BobDone` event
is not explained by Bob's session-start path. -/
theorem not_bobStart_of_bobDone {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {τ₁ : List MachineEvent}
    (h : PathFaithful interpretation r S g ms τ₁) {i : Nat} {m : Move} {b : HwBytes}
    {p : PreKeyFields} (hi : ms[i]? = some m)
    (hcall : (callStarts τ₁)[callCount (runVis r (ms.take i))]? = some (.recv b))
    (hparse : parsePreKeyWire b = some p)
    (hdone : ∃ ek ∈ bobDoneBaseKeys (runTraceMoves r (ms.take i)),
      ecKey (gamma interpretation S g ek) = p.baseKey.take 33) :
    m.prekeyPath? ≠ some false := fun hpath =>
  Bool.noConfusion ((h i m false b p hi hpath hcall hparse).2 hdone)

end Spine

/-! ## Shape Injectivity Modulo KEM Leaves (`ShapeModKem`) -/

namespace ShapeModKem

open DY.Libsignal.TripleRatchet (kdfCk kdfRk litByte)
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhKdf pqxdhLabel)

/-- A KEM shared-secret leaf term: either the `.2` of an encapsulation or an implicit-rejection
`kemRejKey sk ct`. -/
@[expose] def KemLeaf (ss : DY.Bytes) : Prop :=
  (∃ pk e : DY.Bytes, ss = (DY.PQKem.kemEncap pk e).2) ∨
  (∃ sk ct : DY.Bytes, ss = DY.PQKem.kemRejKey sk ct)

section Functors
variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

unseal DY.Bytes in
private theorem literalToBytes_ne_concat (b : ByteArray) (x y : DY.Bytes) :
    Literal.literalToBytes b ≠ Concat.concat x y :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

unseal DY.Bytes in
private theorem literalToBytes_injective {a b : ByteArray}
    (h : (Literal.literalToBytes a : DY.Bytes) = Literal.literalToBytes b) : a = b := by
  injection DY.BytesView.pack_inj.mp h

theorem shape_concat_inj {a₁ b₁ a₂ b₂ : DY.Bytes}
    (h : (gamma' i S g (Concat.concat a₁ b₁)).shape =
      (gamma' i S g (Concat.concat a₂ b₂)).shape) :
    (gamma' i S g a₁).shape = (gamma' i S g a₂).shape ∧
    (gamma' i S g b₁).shape = (gamma' i S g b₂).shape := by
  rw [shape_concat_tr, shape_concat_tr] at h; exact concat_injective h

theorem shape_kdfExtract_inj {s₁ m₁ s₂ m₂ : DY.Bytes}
    (h : (gamma' i S g (KdfExtract.kdfExtract s₁ m₁)).shape =
      (gamma' i S g (KdfExtract.kdfExtract s₂ m₂)).shape) :
    (gamma' i S g s₁).shape = (gamma' i S g s₂).shape ∧
    (gamma' i S g m₁).shape = (gamma' i S g m₂).shape := by
  rw [shape_kdfExtract_tr, shape_kdfExtract_tr] at h; exact kdfExtract_injective h

unseal DY.Bytes in
theorem shape_kemLeaf_ne_concat {ss a b : DY.Bytes} (h : KemLeaf ss) :
    (gamma' i S g ss).shape ≠ (gamma' i S g (Concat.concat a b)).shape := by
  rcases h with ⟨pk, e, rfl⟩ | ⟨sk, ct, rfl⟩
  · exact Symbolic.Swarm.CREF.Stage1Kyber.shape_kemSS_ne_concat i S g pk e a b
  · rw [shape_concat_tr]; intro h
    have h1 : (gamma' i S g (DY.PQKem.kemRejKey sk ct)).shape =
        DY.PQKem.kemRejKey (gamma' i S g sk).shape (gamma' i S g ct).shape := by
      unfold gamma'
      show ((({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).rec
        (concretizeAll i S g)).shape = _
      rw [DY.Bytes.rec_eq (concretizeKemRej S) (concretizeAll i S g)]; rfl
    rw [h1] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h

theorem shape_hkdfBlock1_inj {p₁ n₁ p₂ n₂ : DY.Bytes}
    (h : (gamma' i S g (hkdfBlock1 p₁ n₁)).shape = (gamma' i S g (hkdfBlock1 p₂ n₂)).shape) :
    (gamma' i S g p₁).shape = (gamma' i S g p₂).shape ∧
    (gamma' i S g n₁).shape = (gamma' i S g n₂).shape := by
  obtain ⟨hp, hc⟩ := shape_kdfExtract_inj i S g h
  exact ⟨hp, (shape_concat_inj i S g hc).1⟩

theorem shape_hkdfBlock2_inj {p₁ n₁ p₂ n₂ : DY.Bytes}
    (h : (gamma' i S g (hkdfBlock2 p₁ n₁)).shape = (gamma' i S g (hkdfBlock2 p₂ n₂)).shape) :
    (gamma' i S g p₁).shape = (gamma' i S g p₂).shape ∧
    (gamma' i S g n₁).shape = (gamma' i S g n₂).shape :=
  shape_hkdfBlock1_inj i S g (shape_concat_inj i S g (shape_kdfExtract_inj i S g h).2).1

theorem shape_hkdfBlock1_ne_hkdfBlock2 (p₁ n₁ p₂ n₂ : DY.Bytes) :
    (gamma' i S g (hkdfBlock1 p₁ n₁)).shape ≠ (gamma' i S g (hkdfBlock2 p₂ n₂)).shape := fun h => by
  have hr := (shape_concat_inj i S g (shape_kdfExtract_inj i S g h).2).2
  unfold litByte at hr; rw [shape_literalToBytes, shape_concat_tr] at hr
  exact literalToBytes_ne_concat _ _ _ hr

theorem shape_kdfCk_fst_inj {c₁ c₂ : DY.Bytes}
    (h : (gamma' i S g (kdfCk c₁).1).shape = (gamma' i S g (kdfCk c₂).1).shape) :
    (gamma' i S g c₁).shape = (gamma' i S g c₂).shape :=
  (shape_kdfExtract_inj i S g h).1

theorem shape_kdfCk_snd_inj {c₁ c₂ : DY.Bytes}
    (h : (gamma' i S g (kdfCk c₁).2).shape = (gamma' i S g (kdfCk c₂).2).shape) :
    (gamma' i S g c₁).shape = (gamma' i S g c₂).shape :=
  (shape_kdfExtract_inj i S g h).1

theorem shape_kdfCk_fst_ne_snd (c₁ c₂ : DY.Bytes) :
    (gamma' i S g (kdfCk c₁).1).shape ≠ (gamma' i S g (kdfCk c₂).2).shape := fun h => by
  have hr := (shape_kdfExtract_inj i S g h).2
  unfold litByte at hr; rw [shape_literalToBytes, shape_literalToBytes] at hr
  have h1 := congrArg (fun a : ByteArray => a.data[0]?) (literalToBytes_injective hr)
  cases h1

theorem shape_kdfRk_fst_inj {r₁ d₁ r₂ d₂ : DY.Bytes}
    (h : (gamma' i S g (kdfRk r₁ d₁).1).shape = (gamma' i S g (kdfRk r₂ d₂).1).shape) :
    (gamma' i S g r₁).shape = (gamma' i S g r₂).shape ∧
    (gamma' i S g d₁).shape = (gamma' i S g d₂).shape :=
  shape_kdfExtract_inj i S g (shape_hkdfBlock1_inj i S g h).1

theorem shape_kdfRk_snd_inj {r₁ d₁ r₂ d₂ : DY.Bytes}
    (h : (gamma' i S g (kdfRk r₁ d₁).2).shape = (gamma' i S g (kdfRk r₂ d₂).2).shape) :
    (gamma' i S g r₁).shape = (gamma' i S g r₂).shape ∧
    (gamma' i S g d₁).shape = (gamma' i S g d₂).shape :=
  shape_kdfExtract_inj i S g (shape_hkdfBlock2_inj i S g h).1

theorem shape_kdfRk_fst_ne_snd (r₁ d₁ r₂ d₂ : DY.Bytes) :
    (gamma' i S g (kdfRk r₁ d₁).1).shape ≠ (gamma' i S g (kdfRk r₂ d₂).2).shape :=
  shape_hkdfBlock1_ne_hkdfBlock2 i S g _ _ _ _

theorem shape_pqxdhKdf_rk_inj {m₁ m₂ : DY.Bytes}
    (h : (gamma' i S g (pqxdhKdf m₁).rk).shape = (gamma' i S g (pqxdhKdf m₂).rk).shape) :
    (gamma' i S g m₁).shape = (gamma' i S g m₂).shape :=
  (shape_kdfExtract_inj i S g (shape_hkdfBlock1_inj i S g h).1).2

theorem shape_pqxdhKdf_ck_inj {m₁ m₂ : DY.Bytes}
    (h : (gamma' i S g (pqxdhKdf m₁).ck).shape = (gamma' i S g (pqxdhKdf m₂).ck).shape) :
    (gamma' i S g m₁).shape = (gamma' i S g m₂).shape :=
  (shape_kdfExtract_inj i S g (shape_hkdfBlock2_inj i S g h).1).2

theorem shape_pqxdhKdf_rk_ne_ck (m₁ m₂ : DY.Bytes) :
    (gamma' i S g (pqxdhKdf m₁).rk).shape ≠ (gamma' i S g (pqxdhKdf m₂).ck).shape :=
  shape_hkdfBlock1_ne_hkdfBlock2 i S g _ _ _ _

private theorem shape_pqxdhLabel_ne_whisperRatchet :
    (gamma' i S g pqxdhLabel).shape ≠ (gamma' i S g (lit "WhisperRatchet")).shape := fun h => by
  unfold pqxdhLabel lit at h; rw [shape_literalToBytes, shape_literalToBytes] at h
  have hm := literalToBytes_injective h
  rw [String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray, String.toByteArray_inj] at hm
  have hl := congrArg String.toList hm; revert hl; decide

theorem shape_pqxdhKdf_ne_kdfRk (m r d : DY.Bytes) :
    (gamma' i S g (pqxdhKdf m).rk).shape ≠ (gamma' i S g (kdfRk r d).1).shape ∧
    (gamma' i S g (pqxdhKdf m).rk).shape ≠ (gamma' i S g (kdfRk r d).2).shape ∧
    (gamma' i S g (pqxdhKdf m).ck).shape ≠ (gamma' i S g (kdfRk r d).1).shape ∧
    (gamma' i S g (pqxdhKdf m).ck).shape ≠ (gamma' i S g (kdfRk r d).2).shape :=
  ⟨fun h => shape_pqxdhLabel_ne_whisperRatchet i S g (shape_hkdfBlock1_inj i S g h).2,
   shape_hkdfBlock1_ne_hkdfBlock2 i S g _ _ _ _,
   fun h => shape_hkdfBlock1_ne_hkdfBlock2 i S g _ _ _ _ h.symm,
   fun h => shape_pqxdhLabel_ne_whisperRatchet i S g (shape_hkdfBlock2_inj i S g h).2⟩

private theorem shape_hmac_concat_ne_litByte (p a b c : DY.Bytes) (x : UInt8) :
    (gamma' i S g (hmac p (Concat.concat a b))).shape ≠
      (gamma' i S g (hmac c (litByte x))).shape := fun h => by
  have hr := (shape_kdfExtract_inj i S g h).2
  unfold litByte at hr; rw [shape_concat_tr, shape_literalToBytes] at hr
  exact literalToBytes_ne_concat _ _ _ hr.symm

theorem shape_pqxdhKdf_ne_kdfCk (m c : DY.Bytes) :
    (gamma' i S g (pqxdhKdf m).rk).shape ≠ (gamma' i S g (kdfCk c).1).shape ∧
    (gamma' i S g (pqxdhKdf m).rk).shape ≠ (gamma' i S g (kdfCk c).2).shape ∧
    (gamma' i S g (pqxdhKdf m).ck).shape ≠ (gamma' i S g (kdfCk c).1).shape ∧
    (gamma' i S g (pqxdhKdf m).ck).shape ≠ (gamma' i S g (kdfCk c).2).shape :=
  ⟨shape_hmac_concat_ne_litByte i S g _ _ _ _ _, shape_hmac_concat_ne_litByte i S g _ _ _ _ _,
   shape_hmac_concat_ne_litByte i S g _ _ _ _ _, shape_hmac_concat_ne_litByte i S g _ _ _ _ _⟩

theorem shape_kdfRk_ne_kdfCk (r d c : DY.Bytes) :
    (gamma' i S g (kdfRk r d).1).shape ≠ (gamma' i S g (kdfCk c).1).shape ∧
    (gamma' i S g (kdfRk r d).1).shape ≠ (gamma' i S g (kdfCk c).2).shape ∧
    (gamma' i S g (kdfRk r d).2).shape ≠ (gamma' i S g (kdfCk c).1).shape ∧
    (gamma' i S g (kdfRk r d).2).shape ≠ (gamma' i S g (kdfCk c).2).shape :=
  ⟨shape_hmac_concat_ne_litByte i S g _ _ _ _ _, shape_hmac_concat_ne_litByte i S g _ _ _ _ _,
   shape_hmac_concat_ne_litByte i S g _ _ _ _ _, shape_hmac_concat_ne_litByte i S g _ _ _ _ _⟩

end Functors
end ShapeModKem

end Symbolic.Swarm.CREF.TR.G1
