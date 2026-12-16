/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import VCVio.EvalDist.ProbabilityNotation

/-!
# Byte-Chain Reselection Without Collision

Proves `reselect_of_not_reselectCollision`: when a stored receive chain `c` of an available
state matches the received message's ratchet key in bytes and neither `RecvCollision` nor
`ReselectCollision` holds on `t₀`, there exists a non-colliding representation `t₁` naming
`c.ratchetKey` with identical wire and MAC bytes, `recvSeed`, and `ownKeys`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

cref_open
open DY.Libsignal.TripleRatchet (TRState)
open CryptoProofLib.Refinement (ExternInterpretation)

namespace G1

/-- Every available `TRState` on `runTraceMoves r₀ ms` has `Nodup` concretized receiver ratchet keys. -/
@[expose] def RecvHistInvTR (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (r₀ : ProtocolSetup) (ms : List Move) : Prop :=
  ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms), (st.recv.map fun c => gamma interpretation S g c.ratchetKey).Nodup

end G1

namespace RecvHistStep

theorem map_senderRatchetKey_of_stateRel
    {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {rec : RecordRec} (hrel : StateRel interpretation S g st rec) :
    rec.current.receiverChains.map ChainRec.senderRatchetKey =
      (st.recv.map fun c => gamma interpretation S g c.ratchetKey).map serializedKey := by
  have hrc := congrArg (fun sr => sr.receiverChains.map ChainRec.senderRatchetKey) hrel.2
  simp only [eraseSkipped, eraseUnmodelled, sessionOf, List.map_map, Function.comp_def] at hrc
  rw [List.map_map]
  exact hrc

theorem recvRk_nodup_of_stateRel
    {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {rec : RecordRec} (hrel : StateRel interpretation S g st rec)
    (hnd : (rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup) :
    (st.recv.map fun c => gamma interpretation S g c.ratchetKey).Nodup := by
  rw [map_senderRatchetKey_of_stateRel hrel] at hnd
  exact hnd.of_map serializedKey

/-- `RecvHistInvTR` extends from `ms` to `ms'` when every available state of `ms'` was already
available in `ms` or equals `newSt` with `Nodup` concretized receiver ratchet keys. -/
theorem recvHistInvTR_step
    {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {r₀ : ProtocolSetup}
    {ms ms' : List Move} {newSt : TRState} (hhist : Symbolic.Swarm.CREF.TR.G1.RecvHistInvTR interpretation S g r₀ ms)
    (havail : ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms'),
      st ∈ availableStates r₀ (runTraceMoves r₀ ms) ∨ st = newSt)
    (hnew : (newSt.recv.map fun c => gamma interpretation S g c.ratchetKey).Nodup) :
    Symbolic.Swarm.CREF.TR.G1.RecvHistInvTR interpretation S g r₀ ms' := by
  intro st hst
  rcases havail st hst with hold | rfl
  · exact hhist st hold
  · exact hnew

/-- `recvHistInvTR_step` with `Nodup` of `newSt`'s concretized receiver ratchet keys deduced
from `StateRel` and `Nodup` of `rec'.current.receiverChains.map ChainRec.senderRatchetKey`. -/
theorem recvHistInvTR_step_of_rel
    {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {r₀ : ProtocolSetup}
    {ms ms' : List Move} {newSt : TRState} {rec' : RecordRec}
    (hhist : Symbolic.Swarm.CREF.TR.G1.RecvHistInvTR interpretation S g r₀ ms)
    (havail : ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms'),
      st ∈ availableStates r₀ (runTraceMoves r₀ ms) ∨ st = newSt)
    (hrel' : StateRel interpretation S g newSt rec')
    (hnd' : (rec'.current.receiverChains.map ChainRec.senderRatchetKey).Nodup) :
    Symbolic.Swarm.CREF.TR.G1.RecvHistInvTR interpretation S g r₀ ms' :=
  recvHistInvTR_step hhist havail (recvRk_nodup_of_stateRel hrel' hnd')

end RecvHistStep

end Symbolic.Swarm.CREF.TR

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain consumeMessageKey
  computeMac messageVersion recvChainFor)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.Refinement (EncodingVariation canonicalVariation WireFields FieldItem)
open DY.Libsignal.TripleRatchet.Refinement (withSentinel withSentinel_ne_canonical
  encode_withFields)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)

private theorem bcrWireRebuild_recvSeed_eq_some_of_mem_hist
    {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {r₀ : ProtocolSetup} {ms : List Move}
    (hHist : G1.RecvHistInvTR interpretation S g r₀ ms)
    {st₀ : TRState} (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    {c c' : RecvChain} (hc_mem : c ∈ st₀.recv) {msg : TRSignalMsg} {seed : DY.Bytes}
    (hver : msg.version = messageVersion) (hrk : msg.ratchetKey = c.ratchetKey)
    (hcons : consumeMessageKey c msg.counter = some (seed, c')) :
    recvSeed st₀ msg = some seed := by
  have hfind : findRecvChain st₀.recv c.ratchetKey = some c := by
    cases hf : findRecvChain st₀.recv c.ratchetKey with
    | none =>
      exact absurd (beq_self_eq_true c.ratchetKey) (List.find?_eq_none.mp hf c hc_mem)
    | some c₂ =>
      unfold findRecvChain at hf
      have hbeq := List.find?_some hf
      have hc₂_rk : c₂.ratchetKey = c.ratchetKey := beq_iff_eq.mp hbeq
      exact congrArg some (List.inj_on_of_nodup_map (hHist st₀ hst₀) hc_mem
        (List.mem_of_find?_eq_some hf) (by rw [hc₂_rk])).symm
  unfold recvSeed
  simp only [hver, ↓reduceIte, recvChainFor, hrk, hfind]
  change Option.map Prod.fst (consumeMessageKey c msg.counter) = some seed
  rw [hcons]; rfl

private def freezeAddrItem (addr₀ : HwBytes) : FieldItem → FieldItem
  | .known t kp vp =>
    if t = 6 then .extra 6 (.bytes addr₀) kp vp else .known t kp vp
  | it => it

private def freezeAddrVar (addr₀ pq : HwBytes) (v₀ : EncodingVariation) :
    EncodingVariation :=
  withSentinel { v₀ with fields := (trFields addr₀ v₀ pq).map (freezeAddrItem addr₀) }

private theorem trItemEncode_freezeAddrItem (addr₀ addr₁ pq : HwBytes)
    (v₀ : EncodingVariation) (fs : List FieldItem) (f : WireFields) :
    ∀ it, trItemEncode addr₁ { v₀ with fields := fs } f pq (freezeAddrItem addr₀ it) =
      trItemEncode addr₀ v₀ f pq it
  | .known t kp vp => by
    by_cases h6 : t = 6
    · subst h6; rfl
    · by_cases h5 : t = 5
      · subst h5; rfl
      · simp only [freezeAddrItem, h5, h6, ↓reduceIte, trItemEncode]
        exact encode_withFields v₀ fs f (.known t kp vp)
  | .extra t x kp vp => encode_withFields v₀ fs f (.extra t x kp vp)

private theorem trWireBytes_freezeAddrVar (addr₀ addr₁ pq : HwBytes)
    (v₀ : EncodingVariation) (f : WireFields) :
    trWireBytes addr₁ (freezeAddrVar addr₀ pq v₀) f pq = trWireBytes addr₀ v₀ f pq := by
  have hne : freezeAddrVar addr₀ pq v₀ ≠ canonicalVariation :=
    withSentinel_ne_canonical _
  unfold trWireBytes
  have htf : trFields addr₁ (freezeAddrVar addr₀ pq v₀) pq =
      .known 0 0 0 :: (trFields addr₀ v₀ pq).map (freezeAddrItem addr₀) := by
    simp only [trFields, hne, ↓reduceIte]; rfl
  rw [htf]; congr 1
  rw [List.flatMap_cons]
  change [] ++ _ = _
  rw [List.nil_append, List.flatMap_map]
  unfold freezeAddrVar withSentinel
  exact List.flatMap_congr fun it _ =>
    trItemEncode_freezeAddrItem addr₀ addr₁ pq v₀ _ f it

private theorem reselect_exists_mac_eq
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {body : HwBytes} {m : SignalMessage}
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg}
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    {rk : DY.Bytes}
    (hγ_pk : gamma interpretation S g rk = m.senderRatchetKey.bytes.toList)
    (hrkK : rk.AttackerKnows (runTraceMoves r₀ ms)) :
    ∃ t₁ ∈ recvRepresentations interpretation r₀ S g ms body,
      ∃ msg₁, parseTrSignalMsg t₁ = some msg₁ ∧ ReselectsTo msg₀ msg₁ rk := by
  let tr := runTraceMoves r₀ ms
  obtain ⟨v₀, pc₀, ev₀, hwire₀, hver_raw⟩ := G1.parseTrSignalMsg_eq_some_inv hparse₀
  have hparse₀' := hparse₀
  unfold parseTrSignalMsg at hparse₀'
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure,
    Option.some.injEq] at hparse₀'
  obtain ⟨⟨wire₀, mac₀⟩, hsp, f, _, hmsg⟩ := hparse₀'
  subst hmsg; dsimp only at hwire₀ ⊢
  obtain ⟨ht₀_cat, hlen⟩ := G1.split_eq_some_concat_and_length_tr32 hsp
  have hw_pos : wire₀.length > 0 := by
    rw [hwire₀]; simp only [DY.TrWire.trWireMsg]
    grind [DY.TrWire.TrWireMsg.SubF.length]
  have hmac_len : mac₀.length = Trunc.trunc8Length := by
    have hcat_len : t₀.length = wire₀.length + mac₀.length := by
      rw [ht₀_cat, Concat.length_concat]
    have htr8 : Trunc.trunc8Length = 8 := rfl
    rw [htr8] at hlen ⊢; omega
  have hsplit_kn : wire₀.AttackerKnows tr ∧ mac₀.AttackerKnows tr := by
    have hsp' := Concat.attacker_knows_split t₀ (t₀.length - Trunc.trunc8Length) tr ht₀.1
    have hlen₀ : t₀.length - Trunc.trunc8Length = wire₀.length := by
      rw [ht₀_cat, Concat.length_concat, hmac_len]; omega
    rw [hlen₀, ht₀_cat, Concat.split_concat] at hsp'; exact hsp'
  have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args v₀ f.senderRatchetKey
    f.counter pc₀ f.ciphertext f.pqRatchet ev₀ tr (hwire₀ ▸ hsplit_kn.1)
  obtain ⟨hwire₀_take, hmac₀_drop, hmac₀_ns, htry₀⟩ := ht₀.2.2.2 _ hparse₀
  obtain ⟨hct₀_gam, hrk₀_gam, hpq₀_gam, hctr₀_nat, hver₀_nat⟩ := htry₀ m htry
  let addr₀ := g.addr (DY.TrWire.trWireMsg v₀ f.senderRatchetKey f.counter pc₀
    f.ciphertext f.pqRatchet ev₀)
  let ev₁ := freezeAddrVar addr₀ (gamma interpretation S g f.pqRatchet) ev₀
  let wire₁ := DY.TrWire.trWireMsg v₀ rk f.counter pc₀ f.ciphertext f.pqRatchet ev₁
  let t₁ := DY.Concat.concat wire₁ mac₀
  let msg₁ : TRSignalMsg :=
    { wire := wire₁, mac := mac₀, version := f.version % 16, ratchetKey := rk,
      counter := f.counter, ciphertext := f.ciphertext, pqRatchet := f.pqRatchet }
  have hwire₁_kn : wire₁.AttackerKnows tr :=
    DY.TrWire.attacker_knows_trWireMsg v₀ rk f.counter pc₀ f.ciphertext f.pqRatchet
      ev₁ tr hrkK hargs₀.2.1 hargs₀.2.2
  have hparse₁ : parseTrSignalMsg t₁ = some msg₁ := by
    unfold parseTrSignalMsg
    have hlen₁ : t₁.length - Trunc.trunc8Length = wire₁.length := by
      dsimp only [t₁]; rw [Concat.length_concat, hmac_len]; omega
    rw [hlen₁]; dsimp only [t₁]; rw [Concat.split_concat]; dsimp only [wire₁, msg₁]
    simp only [Bind.bind, Pure.pure, Option.bind_some,
      DY.TrWire.trWireMsgFields?_trWireMsg, ← hver_raw]
  have hwire₁_gam : gamma interpretation S g wire₁ = gamma interpretation S g wire₀ := by
    dsimp only [wire₁, ev₁]
    rw [hwire₀, RecvRep.gamma_trWireMsg, RecvRep.gamma_trWireMsg, hγ_pk, hrk₀_gam]
    exact trWireBytes_freezeAddrVar addr₀ (g.addr wire₁) _ ev₀ _
  have ht₁_gam : gamma interpretation S g t₁ = body := by
    dsimp only [t₁]
    rw [RecvRep.gamma_concat, hwire₁_gam, ← RecvRep.gamma_concat, ← ht₀_cat]
    exact ht₀.2.1
  refine ⟨t₁, ⟨Concat.attacker_knows_concat wire₁ mac₀ tr hwire₁_kn hsplit_kn.2,
    ht₁_gam, by rw [hparse₁]; rfl, fun msg' hmsg' => ?_⟩,
    msg₁, hparse₁, rfl, rfl, rfl, rfl, rfl⟩
  rw [hparse₁] at hmsg'; injection hmsg' with hEq; subst hEq
  refine ⟨hwire₁_gam.trans hwire₀_take, hmac₀_drop, hmac₀_ns, fun m' hm' => ?_⟩
  rw [htry] at hm'; cases Except.ok.inj hm'
  exact ⟨hct₀_gam, hγ_pk, hpq₀_gam, hctr₀_nat, hver₀_nat⟩

/-- Under `¬ RecvCollision` and `¬ ReselectCollision` on `t₀`, any stored receive chain `c`
matching the sender ratchet key in bytes yields a non-colliding representation naming
`c.ratchetKey` that preserves the message fields, `recvSeed`, `ownKeys`, and MAC bytes. -/
theorem reselect_of_not_reselectCollision
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {body : HwBytes} {m : SignalMessage}
    (hHist : G1.RecvHistInvTR interpretation S g r₀ ms)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg}
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hNotCol₀ : ¬RecvCollision interpretation r₀ S g ms t₀)
    (hNotRS₀ : ¬ReselectCollision interpretation r₀ S g ms t₀)
    {st₀ : TRState} (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    {c c' : RecvChain} (hc_mem : c ∈ st₀.recv)
    (hγ_pk : gamma interpretation S g c.ratchetKey = m.senderRatchetKey.bytes.toList)
    (hrkK : c.ratchetKey.AttackerKnows (runTraceMoves r₀ ms))
    {seed k_own : DY.Bytes} (hcons₀ : consumeMessageKey c msg₀.counter = some (seed, c'))
    (hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₀)
    (hMacBytes : body.drop (body.length - 8) =
      gamma interpretation S g
        (computeMac (trMsgKeys k_own seed).macKey st₀.peerIk st₀.myIk msg₀.wire)) :
    ∃ t₁ msg₁, t₁ ∈ recvRepresentations interpretation r₀ S g ms body ∧
      parseTrSignalMsg t₁ = some msg₁ ∧ msg₁.version = messageVersion ∧
      msg₁.ratchetKey = c.ratchetKey ∧ msg₁.counter = msg₀.counter ∧
      msg₁.ciphertext = msg₀.ciphertext ∧ msg₁.pqRatchet = msg₀.pqRatchet ∧
      recvSeed st₀ msg₁ = some seed ∧
      k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st₀ msg₁ ∧
      body.drop (body.length - 8) =
        gamma interpretation S g
          (computeMac (trMsgKeys k_own seed).macKey st₀.peerIk st₀.myIk msg₁.wire) ∧
      ¬RecvCollision interpretation r₀ S g ms t₁ := by
  have ht₀w := (ht₀.2.2.2 msg₀ hparse₀).1
  have hrk₀ : gamma interpretation S g msg₀.ratchetKey = m.senderRatchetKey.bytes.toList :=
    ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 m htry).2.1
  have key : ∃ t₁ ∈ recvRepresentations interpretation r₀ S g ms body,
      ∃ msg₁, parseTrSignalMsg t₁ = some msg₁ ∧ ReselectsTo msg₀ msg₁ c.ratchetKey ∧
        ¬RecvCollision interpretation r₀ S g ms t₁ := by
    by_cases heq : c.ratchetKey = msg₀.ratchetKey
    · exact ⟨t₀, ht₀, msg₀, hparse₀, ⟨heq.symm, rfl, rfl, rfl, rfl⟩, hNotCol₀⟩
    · by_contra hall
      apply hNotRS₀
      have hmem : c.ratchetKey ∈ storedRatchetKeys r₀ (runTraceMoves r₀ ms) msg₀ :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨st₀, hst₀, List.mem_map.mpr ⟨c, hc_mem, rfl⟩⟩)
      refine ⟨msg₀, hparse₀, c.ratchetKey, hmem, hγ_pk.trans hrk₀.symm, heq, ?_, ?_⟩
      · rw [ht₀.2.1]; exact reselect_exists_mac_eq htry ht₀ hparse₀ hγ_pk hrkK
      · rw [ht₀.2.1]; intro t' ht' msg' hp' hR'; by_contra hnc
        exact hall ⟨t', ht', msg', hp', hR', hnc⟩
  obtain ⟨t₁, ht₁, msg₁, hparse₁, ⟨hrk₁, hver₁, hctr₁, hct₁, hpq₁⟩, hnc⟩ := key
  have hver₁' : msg₁.version = messageVersion := hver₁.trans hver₀
  have hγw : gamma interpretation S g msg₁.wire = gamma interpretation S g msg₀.wire :=
    (ht₁.2.2.2 msg₁ hparse₁).1.trans ht₀w.symm
  refine ⟨t₁, msg₁, ht₁, hparse₁, hver₁', hrk₁, hctr₁, hct₁, hpq₁,
    bcrWireRebuild_recvSeed_eq_some_of_mem_hist hHist hst₀ hc_mem hver₁' hrk₁
      (hctr₁.symm ▸ hcons₀), ?_, ?_, hnc⟩
  · unfold ownKeys at hk_own ⊢; rw [hpq₁]; exact hk_own
  · rw [gamma_computeMac, hγw, ← gamma_computeMac]
    exact hMacBytes

end Symbolic.Swarm.CREF.TR
