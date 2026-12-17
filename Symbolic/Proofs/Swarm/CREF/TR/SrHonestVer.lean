/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Wire
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ProtoCodec
import Symbolic.Proofs.Refinement.EncodeWithCovered
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network

/-!
# Honest PQ Ratchet Wire Extraction

Proves protobuf wire-decoding inversion for canonical whisper and pre-key messages and extracts an
attacker-known `Spqr.SendMsg` symbolic term matching `parsed.pqRatchet` whenever `PqFromHonest`
holds on a `MatchedPrefix`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir kdfCk computeMac messageVersion)
open DY.Libsignal.Refinement (WireFields EncodingVariation canonicalVariation)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification CryptoVerification.LibsignalProtoCodec
open CryptoVerification.LibsignalSpqrV1
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvRep
open Symbolic.Swarm.SHARED.SpqrBytes
open Symbolic.Swarm.SHARED.HookAuth

namespace SrHonestVer

local notation "SpqrSem" => OpaqueSymbolSemantics

/-! ## Canonical Whisper Wire Decoding Inversion -/

private theorem length_gamma_computeMac_srhv (interpretation : ExternInterpretation)
    (S : SpqrSem) (g : Ghost) (macKey myIk peerIk wire : DY.Bytes) :
    (gamma interpretation S g
      (DY.Libsignal.TripleRatchet.computeMac macKey myIk peerIk wire)).length = 8 := by
  rw [gamma_computeMac]; unfold computeMacBytes
  rw [List.length_take, CryptoVerification.LibsignalSpqrV1.length_hmacWith]; decide

private theorem tryFrom_ok_pqRatchet_srhv {b : HwBytes} {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec b = .ok m) :
    macLength + 1 ≤ b.length ∧
    ∃ p, protoSignalCodec.decode ((b.take (b.length - macLength)).drop 1) = some p ∧
      m.pqRatchet = p.pqRatchet.getD [] := by
  unfold SignalMessage.tryFrom at h; dsimp only at h
  generalize b.headD 0 >>> 4 = ver at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rcases hd : protoSignalCodec.decode ((b.take (b.length - macLength)).drop 1) with _ | p <;>
    rw [hd] at h
  · simp at h
  · cases hrk : p.ratchetKey with
    | none => simp [hrk] at h
    | some rk =>
      cases hk : PublicKey.deserialize rk with
      | error e => simp [hrk, hk, bind, Except.bind] at h
      | ok k =>
        cases hc : p.counter with
        | none => simp [hrk, hk, hc, bind, Except.bind] at h
        | some c =>
          cases hct : p.ciphertext with
          | none => simp [hrk, hk, hc, hct, bind, Except.bind] at h
          | some ct =>
            simp [hrk, hk, hc, hct] at h; subst h; exact ⟨by omega, p, rfl, rfl⟩

private theorem paddedVarint_zero_append_inj_aux_srhv :
    ∀ (s n m pad : Nat) (r1 r2 : HwBytes), n + m + pad < s →
      DY.Libsignal.Refinement.paddedVarint n 0 ++ r1 =
        DY.Libsignal.Refinement.paddedVarint m pad ++ r2 →
      n = m ∧ pad = 0 ∧ r1 = r2
  | 0, _, _, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | s + 1, n, m, pad, r1, r2, hs, heq => by
    conv at heq => lhs; rw [DY.Libsignal.Refinement.paddedVarint]
    conv at heq => rhs; rw [DY.Libsignal.Refinement.paddedVarint]
    by_cases hn : n < 128 <;> by_cases hm : m < 128 ∧ pad = 0 <;>
      simp only [hn, hm, and_true, ↓reduceIte, List.singleton_append, List.cons_append,
        List.cons.injEq] at heq
    · have h1 := congrArg BitVec.toNat heq.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      exact ⟨by omega, hm.2, heq.2⟩
    · have h1 := congrArg BitVec.toNat heq.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega
    · have h1 := congrArg BitVec.toNat heq.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega
    · have h1 := congrArg BitVec.toNat heq.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      have hs' : n / 128 + m / 128 + (if m < 128 then pad - 1 else pad) < s := by
        split <;> omega
      obtain ⟨hdiv, hpad, hr_eq⟩ := paddedVarint_zero_append_inj_aux_srhv s (n / 128) (m / 128)
        (if m < 128 then pad - 1 else pad) r1 r2 hs' heq.2
      have hnm : n = m := by omega
      subst hnm; simp only [hn, ↓reduceIte] at hpad; exact ⟨rfl, hpad, hr_eq⟩

private theorem paddedVarint_zero_append_inj_srhv (n m pad : Nat) (r1 r2 : HwBytes)
    (heq : DY.Libsignal.Refinement.paddedVarint n 0 ++ r1 =
      DY.Libsignal.Refinement.paddedVarint m pad ++ r2) : n = m ∧ pad = 0 ∧ r1 = r2 :=
  paddedVarint_zero_append_inj_aux_srhv (n + m + pad + 1) n m pad r1 r2 (by omega) heq

private theorem decodeKey_encodeField_zero_inv_srhv {tag t' : Nat}
    {wt : LibsignalProtoCodec.WireType} {x : DY.Libsignal.Refinement.PbValue} {rest rest0 : HwBytes}
    (hwt : DY.Libsignal.Refinement.WireTypeOk tag x)
    (hkey : decodeKey (DY.Libsignal.Refinement.encodeField tag 0 0 x ++ rest) =
      some ((t', wt), rest0)) : t' = tag ∧ wt = x.wireType ∧ rest0 = x.body 0 ++ rest := by
  obtain ⟨kp, hbs, _, _, _⟩ := DY.Libsignal.Refinement.decodeKey_inv hkey
  rw [DY.Libsignal.Refinement.encodeField_eq, List.append_assoc] at hbs
  obtain ⟨hnum, _, hrest⟩ := paddedVarint_zero_append_inj_srhv _ _ _ _ _ hbs
  have hwn1 : x.wireType.toNat < 8 := by cases x.wireType <;> decide
  have hwn2 : wt.toNat < 8 := by cases wt <;> decide
  rw [← DY.TrWire.PbValue.wireType_toNat hwt] at hnum
  have hwt_eq : wt = x.wireType := by
    have h1 := DY.Libsignal.Refinement.WireType.ofNat?_toNat wt
    have h2 := DY.Libsignal.Refinement.WireType.ofNat?_toNat x.wireType
    rw [show wt.toNat = x.wireType.toNat by omega, h2] at h1
    exact Option.some.inj h1.symm
  exact ⟨by omega, hwt_eq, hrest.symm⟩

private theorem mergeBytes_body_zero_inv_srhv {wt : LibsignalProtoCodec.WireType}
    {b v rest rest' : HwBytes}
    (hm : mergeBytes wt ((DY.TrWire.PbValue.bytes b).body 0 ++ rest) = some (v, rest')) :
    v = b ∧ rest' = rest := by
  obtain ⟨_, vp, hbs, _, _⟩ := DY.Libsignal.Refinement.mergeBytes_inv hm
  simp only [DY.TrWire.PbValue.body, List.append_assoc] at hbs
  obtain ⟨hlen, _, hbr⟩ := paddedVarint_zero_append_inj_srhv _ _ _ _ _ hbs
  obtain ⟨hvb, hrr⟩ := List.append_inj hbr hlen; exact ⟨hvb.symm, hrr.symm⟩

private theorem mergeUint32_body_zero_inv_srhv {wt : LibsignalProtoCodec.WireType} {n : Nat}
    {v : BitVec 32} {rest rest' : HwBytes}
    (hm : mergeUint32 wt ((DY.TrWire.PbValue.varint n).body 0 ++ rest) = some (v, rest')) :
    v = BitVec.ofNat 32 n ∧ rest' = rest := by
  obtain ⟨_, m, vp, hbs, rfl, _, _⟩ := DY.Libsignal.Refinement.mergeUint32_inv hm
  simp only [DY.TrWire.PbValue.body] at hbs
  obtain ⟨hnm, _, hrr⟩ := paddedVarint_zero_append_inj_srhv _ _ _ _ _ hbs
  subst hnm; exact ⟨rfl, hrr.symm⟩

private theorem mergeField_body_zero_inv_srhv {m m' : ProtoSignalMessage} {tag : Nat}
    {x : DY.Libsignal.Refinement.PbValue} {rest rest' : HwBytes}
    (htag1 : 1 ≤ tag) (htag6 : tag ≤ 6) (hwt : DY.Libsignal.Refinement.WireTypeOk tag x)
    (hm : mergeField m tag x.wireType (x.body 0 ++ rest) = some (m', rest')) :
    m' = DY.Libsignal.Refinement.setField m tag x ∧ rest' = rest := by
  rcases tag with _ | _ | _ | _ | _ | _ | _ | t <;> try omega
  all_goals cases x with
    | bytes b =>
      first
      | (simp [DY.Libsignal.Refinement.WireTypeOk] at hwt; done)
      | (simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
         obtain ⟨⟨_, _⟩, hmb, rfl, rfl⟩ := hm
         obtain ⟨rfl, rfl⟩ := mergeBytes_body_zero_inv_srhv hmb; exact ⟨rfl, rfl⟩)
    | varint n =>
      first
      | (simp [DY.Libsignal.Refinement.WireTypeOk] at hwt; done)
      | (simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
         obtain ⟨⟨_, _⟩, hmu, rfl, rfl⟩ := hm
         obtain ⟨rfl, rfl⟩ := mergeUint32_body_zero_inv_srhv hmu; exact ⟨rfl, rfl⟩)
    | unknown _ _ => simp [DY.Libsignal.Refinement.WireTypeOk] at hwt

private theorem decodeLoop_encodeField_zero_inv_srhv {fuel : Nat} {m r : ProtoSignalMessage}
    {tag : Nat} {x : DY.Libsignal.Refinement.PbValue} {rest : HwBytes}
    (htag1 : 1 ≤ tag) (htag6 : tag ≤ 6) (hwt : DY.Libsignal.Refinement.WireTypeOk tag x)
    (hd : decodeLoop fuel m (DY.Libsignal.Refinement.encodeField tag 0 0 x ++ rest) = some r) :
    ∃ fuel', fuel = fuel' + 1 ∧
      decodeLoop fuel' (DY.Libsignal.Refinement.setField m tag x) rest = some r := by
  have hne : DY.Libsignal.Refinement.encodeField tag 0 0 x ++ rest ≠ [] := by
    rw [DY.Libsignal.Refinement.encodeField_eq, List.append_assoc]
    exact List.append_ne_nil_of_left_ne_nil (DY.Libsignal.Refinement.paddedVarint_ne_nil _ _) _
  obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne
  cases fuel with
  | zero => rw [hbs] at hd; simp [decodeLoop] at hd
  | succ fuel' =>
    rw [hbs] at hd; simp only [decodeLoop] at hd
    split at hd; · cases hd
    rename_i t' wt rest0 hkey
    split at hd; · cases hd
    rename_i m' rest' hmerge
    rw [← hbs] at hkey; obtain ⟨rfl, rfl, rfl⟩ := decodeKey_encodeField_zero_inv_srhv hwt hkey
    obtain ⟨rfl, rfl⟩ := mergeField_body_zero_inv_srhv htag1 htag6 hwt hmerge; exact ⟨fuel', rfl, hd⟩

private theorem decodeLoop_optField_zero_inv_srhv {fuel : Nat} {m r : ProtoSignalMessage}
    {tag : Nat} {b rest : HwBytes} (htag1 : 1 ≤ tag) (htag6 : tag ≤ 6)
    (hwt : DY.Libsignal.Refinement.WireTypeOk tag (.bytes b))
    (hd : decodeLoop fuel m
      ((if b = [] then [] else DY.Libsignal.Refinement.encodeField tag 0 0 (.bytes b)) ++ rest) =
      some r) :
    ∃ fuel', decodeLoop fuel'
      (if b = [] then m else DY.Libsignal.Refinement.setField m tag (.bytes b)) rest = some r := by
  by_cases hb : b = []
  · simp only [hb, ↓reduceIte, List.nil_append] at hd ⊢; exact ⟨fuel, hd⟩
  · simp only [hb, ↓reduceIte] at hd ⊢
    obtain ⟨fuel', _, hd'⟩ := decodeLoop_encodeField_zero_inv_srhv htag1 htag6 hwt hd
    exact ⟨fuel', hd'⟩

private theorem tryFrom_trWireBytes_canonical_pqRatchet_srhv {addr pq mac : HwBytes}
    {f : WireFields} {m : SignalMessage} (hmac : mac.length = 8)
    (htry : SignalMessage.tryFrom protoSignalCodec (trWireBytes addr canonicalVariation f pq ++ mac) = .ok m) :
    m.pqRatchet = pq := by
  obtain ⟨_, p, hdec, hpq⟩ := tryFrom_ok_pqRatchet_srhv htry
  have htake : (trWireBytes addr canonicalVariation f pq ++ mac).take
      ((trWireBytes addr canonicalVariation f pq ++ mac).length - macLength) =
      trWireBytes addr canonicalVariation f pq := by
    rw [List.length_append, show mac.length = macLength from hmac, Nat.add_sub_cancel,
      List.take_left' rfl]
  rw [htake] at hdec
  change decodeLoop _ emptyProtoSignalMessage
    ((trWireBytes addr canonicalVariation f pq).drop 1) = some p at hdec
  generalize ((trWireBytes addr canonicalVariation f pq).drop 1).length = fuel at hdec
  have hdrop : (trWireBytes addr canonicalVariation f pq).drop 1 =
      DY.Libsignal.Refinement.encodeField 1 0 0 (.bytes (0x05#8 :: f.ratchetKey)) ++
      (DY.Libsignal.Refinement.encodeField 2 0 0 (.varint f.counter) ++
      (DY.Libsignal.Refinement.encodeField 3 0 0 (.varint f.previousCounter) ++
      (DY.Libsignal.Refinement.encodeField 4 0 0 (.bytes f.ciphertext) ++
      ((if pq = [] then [] else DY.Libsignal.Refinement.encodeField 5 0 0 (.bytes pq)) ++
       ((if addr = [] then [] else DY.Libsignal.Refinement.encodeField 6 0 0 (.bytes addr)) ++ []))))) := by
    rw [DY.Libsignal.TripleRatchet.Refinement.trWireBytes_canonical]
    simp [DY.Libsignal.Refinement.encodeWith, canonicalVariation, DY.TrWire.FieldItem.encode,
      DY.Libsignal.Refinement.knownValue?, List.append_assoc]
  rw [hdrop] at hdec
  obtain ⟨_, _, hd1⟩ := decodeLoop_encodeField_zero_inv_srhv (by omega) (by omega)
    (by simp [DY.Libsignal.Refinement.WireTypeOk]) hdec
  obtain ⟨_, _, hd2⟩ := decodeLoop_encodeField_zero_inv_srhv (by omega) (by omega)
    (by simp [DY.Libsignal.Refinement.WireTypeOk]) hd1
  obtain ⟨_, _, hd3⟩ := decodeLoop_encodeField_zero_inv_srhv (by omega) (by omega)
    (by simp [DY.Libsignal.Refinement.WireTypeOk]) hd2
  obtain ⟨_, _, hd4⟩ := decodeLoop_encodeField_zero_inv_srhv (by omega) (by omega)
    (by simp [DY.Libsignal.Refinement.WireTypeOk]) hd3
  obtain ⟨_, hd5⟩ := decodeLoop_optField_zero_inv_srhv (by omega) (by omega)
    (by simp [DY.Libsignal.Refinement.WireTypeOk]) hd4
  obtain ⟨_, hd6⟩ := decodeLoop_optField_zero_inv_srhv (by omega) (by omega)
    (by simp [DY.Libsignal.Refinement.WireTypeOk]) hd5
  simp only [decodeLoop, Option.some.injEq] at hd6; subst hd6
  rw [hpq]; by_cases hpq0 : pq = [] <;> by_cases ha0 : addr = [] <;>
    simp [hpq0, ha0, DY.Libsignal.Refinement.setField, emptyProtoSignalMessage, Option.getD]

/-! ## Pre-Key Wire Decoding and Inner Message Extraction -/

open DY.Libsignal.PQXDH.Refinement (PreKeyProto versionByte wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoVerification.LibsignalProtoCodec (encodeBytesField)

private theorem versionByte_four_srhv :
    (DY.Libsignal.PQXDH.Refinement.versionByte 4#8 >>> 4).toNat = 4 := by decide

theorem ecKeyParses_ecKey_of_32 {k : HwBytes} (hk : k.length = 32) :
    ecKeyParses (ecKey k) = true := by simp [ecKeyParses, ecKey, hk]

private theorem decodePreKey_preKeyWire_srhv (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes)
    (hek' : ek.length + 1 < 2 ^ 64) (hik' : ik.length < 2 ^ 64)
    (hct : ct.length + 1 < 2 ^ 64) (hmsg : msg.length < 2 ^ 64) :
    decodePreKey (PreKeyProto.encode
      { registrationId := some regId, preKeyId, signedPreKeyId := some spkId,
        kyberPreKeyId := some kpkId, kyberCiphertext := some (kyberKey ct),
        baseKey := some (ecKey ek), identityKey := some ik, message := some msg }) =
    some { registrationId := some regId, preKeyId, signedPreKeyId := some spkId,
           kyberPreKeyId := some kpkId, kyberCiphertext := some (kyberKey ct),
           baseKey := some (ecKey ek), identityKey := some ik, message := some msg } :=
  DY.Libsignal.Composed.Refinement.Cli.decodePreKey_encode _
    (by rintro _ ⟨⟩; simp only [ecKey, List.length_cons]; omega)
    (by rintro _ ⟨⟩; exact hik')
    (by rintro _ ⟨⟩; exact hmsg)
    (by rintro _ ⟨⟩; simp only [kyberKey, List.length_cons]; omega)

theorem parsePreKeyWire_preKeyWire (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes)
    (inner : CryptoGames.LibsignalSession.SignalMessage)
    (hek : 32 ≤ ek.length) (hek' : ek.length + 1 < 2 ^ 64) (hik : ecKeyParses ik = true)
    (hik' : ik.length < 2 ^ 64) (hct : ct.length + 1 < 2 ^ 64) (hmsg : msg.length < 2 ^ 64)
    (hin : CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec msg = .ok inner) :
    parsePreKeyWire (preKeyWire preKeyId spkId kpkId regId ik ek ct msg) =
      some { version := 4, preKeyId, signedPreKeyId := spkId, kyberPreKeyId := some kpkId,
             kyberCiphertext := some (kyberKey ct), baseKey := ecKey ek, identityKey := ik,
             message := msg, inner } := by
  have hdec := decodePreKey_preKeyWire_srhv preKeyId spkId kpkId regId ik ek ct msg hek' hik' hct hmsg
  have hbk : ecKeyParses (ecKey ek) = true := by simp [ecKeyParses, ecKey]; omega
  have hcond : (4 < 3 ∨ 4 < 4) ↔ False := by decide
  dsimp only [ecKey, kyberKey] at hdec hbk
  simp only [parsePreKeyWire, preKeyWire, ↓reduceIte, parsePreKey, versionByte_four_srhv, hcond,
    hdec, hbk, hik, Option.isSome_some, Bool.true_or, Bool.and_self]
  rw [hin]; rfl

private theorem sentBody_preKeyWire_eq_map_srhv (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes) :
    sentBody (preKeyWire preKeyId spkId kpkId regId ik ek ct msg) =
      (parsePreKeyWire (preKeyWire preKeyId spkId kpkId regId ik ek ct msg)).map (·.message) := by
  have hne : wirePrekeyTag ≠ wireWhisperTag := by decide
  unfold sentBody
  cases h : preKeyWire preKeyId spkId kpkId regId ik ek ct msg with
  | nil => simp [preKeyWire] at h
  | cons b rest =>
    have hb : b = wirePrekeyTag := by simp [preKeyWire] at h; exact h.1.symm
    subst hb; simp only [hne, ↓reduceIte]

theorem sentBody_preKeyWire {preKeyId : Option (BitVec 32)} {spkId kpkId regId : BitVec 32}
    {ik ek ct msg : HwBytes} {inner : CryptoGames.LibsignalSession.SignalMessage}
    (hek : 32 ≤ ek.length) (hek' : ek.length + 1 < 2 ^ 64) (hik : ecKeyParses ik = true)
    (hik' : ik.length < 2 ^ 64) (hct : ct.length + 1 < 2 ^ 64) (hmsg : msg.length < 2 ^ 64)
    (hin : CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec msg = .ok inner) :
    sentBody (preKeyWire preKeyId spkId kpkId regId ik ek ct msg) = some msg := by
  rw [sentBody_preKeyWire_eq_map_srhv,
    parsePreKeyWire_preKeyWire preKeyId spkId kpkId regId ik ek ct msg inner hek hek' hik hik' hct hmsg hin]
  rfl

/-- When `(preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length < 2 ^ 64` and `sentBody`
yields `some b_sent`, `b_sent = msg`. -/
theorem preKeySend_sentBody_strip_srhv
    {preKeyId : Option (BitVec 32)} {spkId kpkId regId : BitVec 32}
    {ik ek ct msg b_sent : HwBytes}
    (hlen : (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length < 2 ^ 64)
    (hsb : sentBody (preKeyWire preKeyId spkId kpkId regId ik ek ct msg) = some b_sent) :
    b_sent = msg := by
  have hle : ∀ t (v : HwBytes), v.length ≤ (encodeBytesField t (some v)).length :=
    fun t v => by simp only [encodeBytesField, List.length_append]; omega
  have h2 := hle 2 (ecKey ek); have h3 := hle 3 ik
  have h4 := hle 4 msg; have h8 := hle 8 (kyberKey ct)
  simp only [ecKey, kyberKey, List.length_cons] at h2 h8
  have hlen' : (encodeBytesField 2 (some (5#8 :: ek))).length +
      (encodeBytesField 3 (some ik)).length + (encodeBytesField 4 (some msg)).length +
      (encodeBytesField 8 (some (8#8 :: ct))).length < 2 ^ 64 := by
    simp only [preKeyWire, PreKeyProto.encode, ecKey, kyberKey, List.length_cons,
      List.length_append] at hlen; omega
  have hdec := decodePreKey_preKeyWire_srhv preKeyId spkId kpkId regId ik ek ct msg
    (by omega) (by omega) (by omega) (by omega)
  have hcond : (4 < 3 ∨ 4 < 4) ↔ False := by decide
  rw [sentBody_preKeyWire_eq_map_srhv] at hsb
  dsimp only [ecKey, kyberKey] at hdec
  simp only [parsePreKeyWire, preKeyWire, ↓reduceIte, parsePreKey, versionByte_four_srhv, hcond,
    hdec] at hsb
  split at hsb
  · split at hsb
    · simp only [Option.map_some, Option.some.injEq] at hsb; exact hsb.symm
    · cases hsb
  · cases hsb

/-! ## Honest Send Provenance -/

/-- Every `.send m` event in `acc` has wire length `< 2 ^ 64`. -/
@[expose] def SendsFit (acc : List MachineEvent) : Prop :=
  ∀ m : HwBytes, .send m ∈ acc → m.length < 2 ^ 64

open Symbolic.Swarm.CREF.TR.FreshSigma (StEntry TREntry at?_eq_some_of_getLocalState_some)
open Symbolic.Swarm.CREF.TR.G1 (TRStateStoredAt le_runMoves_fst
  mem_availableStates_of_trStateStoredAt)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TREvE TRStE run_bind_snd run_pure_bind_snd
  run_genRand_bind_snd getLocalState_tr_fst getLocalState_tr_snd receiveMessage_fst
  receiveMessage_snd)
open Symbolic.Swarm.COMPOSED.CompPresTRExp (run_logEvent_bind_snd run_sendMessage_bind_snd
  run_sendMessage_snd run_logMessageKeyAndStore_bind_snd)

private def encWire_srhv (st : TRState) (coinsLen ts : Nat) : DY.Bytes :=
  let m := randTerm ts 32; let coinsTerm := randTerm (ts + 1) coinsLen
  let (_, key, pqMsg) := Spqr.spqrSend st.spqr coinsTerm; let (_, seed) := TripleRatchet.kdfCk st.cks
  let keys := trMsgKeys key seed
  trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv m) pqMsg

private def encMac_srhv (st : TRState) (coinsLen ts : Nat) : DY.Bytes :=
  let coinsTerm := randTerm (ts + 1) coinsLen
  let (_, key, _) := Spqr.spqrSend st.spqr coinsTerm; let (_, seed) := TripleRatchet.kdfCk st.cks
  let keys := trMsgKeys key seed
  TripleRatchet.computeMac keys.macKey st.myIk st.peerIk (encWire_srhv st coinsLen ts)

private def encMsg_srhv (st : TRState) (coinsLen ts : Nat) : DY.Bytes :=
  DY.Concat.concat (encWire_srhv st coinsLen ts) (encMac_srhv st coinsLen ts)

private def encSt_srhv (st : TRState) (coinsLen ts : Nat) : TRState :=
  { st with cks := (TripleRatchet.kdfCk st.cks).1, ns := st.ns + 1,
            spqr := (Spqr.spqrSend st.spqr (randTerm (ts + 1) coinsLen)).1 }

private def encTr_srhv (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) : ExecTrace :=
  let m := randTerm tr.length 32; let coinsTerm := randTerm (tr.length + 1) coinsLen
  let (_, key, _) := Spqr.spqrSend st.spqr coinsTerm; let (_, seed) := TripleRatchet.kdfCk st.cks
  ((((((tr.append (RndE 32)).append (RndE coinsLen)).append (NetE key)).append
    (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m))).append
    (TREvE (.MessageKey (st.sessionInfo me) .sender seed key st.ns st.rIdx stateIdx))).append
    (TRStE me (encSt_srhv st coinsLen tr.length))).append
    (NetE (encMsg_srhv st coinsLen tr.length))

private theorem encrypt_next_cases_stored_srhv (me : Participant) (stateIdx coinsLen : Nat)
    (wrap : Option (Nat × Nat)) (tr : ExecTrace) :
    (Move.encrypt me stateIdx coinsLen (tr.length + 2) wrap).next tr = tr ∨
    ∃ st : TRState, TRStateStoredAt me st stateIdx tr ∧
      (Move.encrypt me stateIdx coinsLen (tr.length + 2) wrap).next tr =
        encTr_srhv tr me stateIdx coinsLen st := by
  have hunit : (Move.encrypt me stateIdx coinsLen (tr.length + 2) wrap).next tr =
      ((TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 2)).run tr).2.val := by
    unfold Move.next Move.act; rw [run_bind_snd]
    cases ((TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 2)).run tr).1
    · rfl
    · dsimp only; rw [Traceful.run_pure]
  rw [hunit]; unfold TripleRatchet.messageEncrypt
  rw [run_bind_snd, getLocalState_tr_fst, getLocalState_tr_snd]
  rcases hat : (tr.at? stateIdx : Option StEntry) with _ | ⟨⟨p, st⟩⟩
  · exact .inl rfl
  · dsimp only; by_cases hp : p = me
    · subst hp; simp only [↓reduceIte]
      by_cases hns : st.ns ≠ TripleRatchet.u32Max
      · right; refine ⟨st, hat, ?_⟩
        unfold _root_.guard; rw [ite_eq_left_iff.mpr fun h => absurd hns h, run_pure_bind_snd]
        rw [run_genRand_bind_snd, run_genRand_bind_snd, run_sendMessage_bind_snd]
        let tr1 := tr.append (RndE 32)
        have hlen1 : tr1.length = tr.length + 1 := by
          simp only [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        let tr2 := tr1.append (RndE coinsLen)
        have hlen2 : tr2.length = tr.length + 2 := by
          simp only [tr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen1]
        let key := (Spqr.spqrSend st.spqr
          (Symbolic.Swarm.COMPOSED.CompTrace.mkRand tr1.length coinsLen)).2.1
        have hkey : ((tr2.append (NetE key)).at? (tr.length + 2) : Option Network.ExecEntryT) =
            some ⟨key⟩ := by
          rw [← hlen2]; exact Trace.at?_append tr2 (NetE key)
        rw [run_bind_snd, receiveMessage_fst, receiveMessage_snd, hkey]
        dsimp only
        rw [run_logEvent_bind_snd (Ev := TREvent), run_logMessageKeyAndStore_bind_snd,
          run_sendMessage_snd]
        simp only [encTr_srhv, encSt_srhv, encMsg_srhv, encMac_srhv, encWire_srhv, tr2, tr1, key,
          hlen1, Symbolic.Swarm.COMPOSED.CompTrace.mkRand, randTerm]
      · left; unfold _root_.guard
        rw [ite_eq_right_iff.mpr fun h => absurd h hns, run_bind_snd, Traceful.run_failure]
    · exact .inl (by simp only [hp, ↓reduceIte])

private theorem nonSend_not_send_srhv {tr tr' : ExecTrace} {v : VisEntry}
    (hk : v.kind = .send) :
    (v ∈ exposures tr tr' → False) ∧
    (∀ h, v ∈ aliceVis tr tr' h → False) ∧
    (∀ mh opk, v ∈ bobVis tr tr' mh opk → False) ∧
    (∀ stateIdx msgIdx wrapped, v ∈ decVis tr tr' stateIdx msgIdx wrapped → False) := by
  refine ⟨fun hv => ?_, fun h hv => ?_, fun mh opk hv => ?_, fun s m w hv => ?_⟩
  · rcases List.mem_append.mp hv with hv | hv <;> {
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hv
      try unfold pqExposureAt at hj
      try unfold trExposureAt at hj
      split at hj <;> (try cases hj) <;> cases hk }
  · unfold aliceVis at hv; rcases List.mem_cons.mp hv with rfl | hv
    · cases hk
    · have := aliceDraws_kind _ _ hv; rw [this] at hk; cases hk
  · unfold bobVis at hv; rcases List.mem_cons.mp hv with rfl | hv
    · cases hk
    · rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; cases hk
      · rcases hp : receivedPlaintext tr tr' with _ | m <;> rw [hp] at hv
        · cases hv
        · rcases List.mem_singleton.mp hv with rfl; cases hk
  · unfold decVis at hv; rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · rcases hm : tr.getMessageSentAt m with _ | b <;> rw [hm] at hv
        · cases hv
        · rcases List.mem_singleton.mp hv with rfl; cases hk
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; cases hk
    · rcases hp : receivedPlaintext tr tr' with _ | m <;> rw [hp] at hv
      · cases hv
      · rcases List.mem_singleton.mp hv with rfl; cases hk

private theorem encVis_send_inv_srhv {tr tr' : ExecTrace} {wrap : Option (Nat × Nat)}
    {withSend : Bool} {v : VisEntry} (hv : v ∈ encVis tr tr' wrap withSend) (hk : v.kind = .send) :
    withSend = true ∧ v ∈ encSend tr tr' wrap := by
  unfold encVis at hv; rcases List.mem_append.mp hv with hv | hv
  · rcases encDraws_kind _ hv with h | h <;> (rw [h] at hk; cases hk)
  · cases withSend with
    | false => simp at hv
    | true => simp only [↓reduceIte] at hv; exact ⟨rfl, hv⟩

private theorem lastSent_encTr_srhv (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) :
    lastSent tr (encTr_srhv tr me stateIdx coinsLen st) = some (encMsg_srhv st coinsLen tr.length) := by
  let m := randTerm tr.length 32; let coinsTerm := randTerm (tr.length + 1) coinsLen
  let key := (Spqr.spqrSend st.spqr coinsTerm).2.1; let seed := (TripleRatchet.kdfCk st.cks).2
  let tr6 := (((((tr.append (RndE 32)).append (RndE coinsLen)).append (NetE key)).append
    (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m))).append
    (TREvE (.MessageKey (st.sessionInfo me) .sender seed key st.ns st.rIdx stateIdx))).append
    (TRStE me (encSt_srhv st coinsLen tr.length))
  have hlt : tr.length < (encTr_srhv tr me stateIdx coinsLen st).length := by
    simp only [encTr_srhv, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  unfold lastSent; rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
  have hsub : (encTr_srhv tr me stateIdx coinsLen st).length - 1 = tr6.length := by
    simp only [encTr_srhv, tr6, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_sub_cancel]
  rw [hsub]
  change ((tr6.append (NetE (encMsg_srhv st coinsLen tr.length))).getMessageSentAt tr6.length) = _
  simp only [DY.Trace.getMessageSentAt_eq_1]; rw [Trace.at?_append]

private theorem move_vis_send_inv_srhv {m : Move} {tr : ExecTrace} {v : VisEntry}
    (hsalts : (match m with | .encrypt _ _ _ pqIdx _ => pqIdx == tr.length + 2 | _ => true) = true)
    (hv : v ∈ m.vis tr) (hk : v.kind = .send) :
    ∃ (me : Participant) (stateIdx : Nat) (st : TRState) (coinsLen : Nat)
      (wrap : Option (Nat × Nat)),
      TRStateStoredAt me st stateIdx tr ∧
      let w := encMsg_srhv st coinsLen tr.length
      (wrap = none ∧ v = ⟨.send, [w], .whisper, none⟩ ∨
       ∃ e c, wrap = some (e, c) ∧ v = ⟨.send, received tr [e, c] ++ [w], .preKeySend, none⟩) := by
  have hns := nonSend_not_send_srhv (tr := tr) (tr' := m.next tr) hk
  unfold Move.vis at hv; rcases List.mem_append.mp hv with hv | hv
  · cases m with
    | aliceStart _ _ _ _ h _ => exact False.elim (hns.2.1 h (List.mem_of_mem_take hv))
    | bobStart _ _ _ _ mh _ _ _ => exact False.elim (hns.2.2.1 mh _ (List.mem_of_mem_take hv))
    | encryptAbort _ _ | encryptFail _ _ _ => obtain ⟨hws, _⟩ := encVis_send_inv_srhv hv hk; cases hws
    | decrypt _ _ _ _ _ _ | decryptSkipped _ _ _ _ _ _ _ => exact False.elim (hns.2.2.2 _ _ _ hv)
    | reject draws =>
      rcases List.mem_cons.mp hv with rfl | hv
      · cases hk
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; cases hk
    | setup | compromiseIK | compromiseSPK | compromisePQSPK | compromiseOPK
    | exposeKey | exposeSpqr | exposeSkipped | attackerSend | brkDH | brkKEM =>
      exact False.elim (List.not_mem_nil hv)
    | encrypt me stateIdx coinsLen pqIdx wrap =>
      simp only [beq_iff_eq] at hsalts; subst hsalts
      obtain ⟨_, hencSend⟩ := encVis_send_inv_srhv hv hk
      rcases encrypt_next_cases_stored_srhv me stateIdx coinsLen wrap tr with
        hnext | ⟨st, hst_at, hnext⟩
      · rw [hnext] at hencSend; unfold encSend lastSent at hencSend; simp at hencSend
      · unfold encSend at hencSend; rw [hnext, lastSent_encTr_srhv] at hencSend
        dsimp only at hencSend; refine ⟨me, stateIdx, st, coinsLen, wrap, hst_at, ?_⟩
        cases wrap with
        | none => rcases List.mem_singleton.mp hencSend with rfl; exact .inl ⟨rfl, rfl⟩
        | some ec =>
          rcases ec with ⟨e, c⟩
          rcases List.mem_singleton.mp hencSend with rfl; exact .inr ⟨e, c, rfl, rfl⟩
  · exact False.elim (hns.1 hv)

private theorem runMoves_send_eq_encMsg_stored_srhv : ∀ (ms : List Move) (tr : ExecTrace) {v : VisEntry},
      ownSaltsFrom tr ms = true → v ∈ (runMoves ms tr).2 → v.kind = .send →
      ∃ (me : Participant) (stateIdx : Nat) (st : TRState) (coinsLen ts : Nat),
        TRStateStoredAt me st stateIdx (runMoves ms tr).1 ∧
        let w := encMsg_srhv st coinsLen ts
        w ∈ v.terms ∧
        (v = ⟨.send, [w], .whisper, none⟩ ∨
         ∃ tr1 e c, v = ⟨.send, received tr1 [e, c] ++ [w], .preKeySend, none⟩)
  | [], _, _, _, hv, _ => by cases hv
  | m :: ms, tr, v, hsalts, hv, hk => by
    simp only [ownSaltsFrom, Bool.and_eq_true] at hsalts
    rw [runMoves_cons_snd] at hv; rw [runMoves_cons_fst]
    rcases List.mem_append.mp hv with hm | hms
    · obtain ⟨me, stateIdx, st, coinsLen, wrap, hst_at, hshape⟩ :=
        move_vis_send_inv_srhv hsalts.1 hm hk
      have hle : tr ≤ (runMoves ms (m.next tr)).1 :=
        Trace.le_trans tr (m.next tr) _ (m.act.run tr).2.property (le_runMoves_fst ms (m.next tr))
      refine ⟨me, stateIdx, st, coinsLen, tr.length,
        Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some hle hst_at, ?_⟩
      rcases hshape with ⟨_, rfl⟩ | ⟨e, c, _, rfl⟩
      · exact ⟨List.mem_singleton_self _, .inl rfl⟩
      · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), .inr ⟨tr, e, c, rfl⟩⟩
    · exact runMoves_send_eq_encMsg_stored_srhv ms (m.next tr) hsalts.2 hms hk

private theorem forall₂_eventMatches_send_srhv
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : SpqrSem} {g : Ghost} :
    ∀ {acc : List MachineEvent} {vis : List VisEntry} {b_sent : HwBytes},
      List.Forall₂ (EventMatchesEntry interpretation r₀ S g) acc vis → b_sent ∈ sentBodies acc →
      ∃ (m : HwBytes) (v : VisEntry), .send m ∈ acc ∧ v ∈ vis ∧ v.kind = .send ∧
        sentBody m = some b_sent ∧ EventMatchesEntry interpretation r₀ S g (.send m) v
  | [], [], _, _, hb => by simp [sentBodies] at hb
  | ev :: acc, v :: vis, b_sent, List.Forall₂.cons h hd, hb => by
    simp only [sentBodies, List.filterMap_cons] at hb
    cases ev with
    | send m =>
      dsimp only at hb
      cases hsb : sentBody m with
      | none =>
        rw [hsb] at hb
        obtain ⟨m', v', hm_acc, hv', hvk, hsb', hm⟩ := forall₂_eventMatches_send_srhv hd hb
        exact ⟨m', v', List.mem_cons_of_mem _ hm_acc, List.mem_cons_of_mem _ hv', hvk, hsb', hm⟩
      | some b' =>
        rw [hsb, List.mem_cons] at hb; rcases hb with rfl | hb
        · exact ⟨m, v, List.mem_cons_self .., List.mem_cons_self .., h.1.symm, hsb, h⟩
        · obtain ⟨m', v', hm_acc, hv', hvk, hsb', hm⟩ := forall₂_eventMatches_send_srhv hd hb
          exact ⟨m', v', List.mem_cons_of_mem _ hm_acc, List.mem_cons_of_mem _ hv', hvk, hsb', hm⟩
    | _ =>
      obtain ⟨m, v', hm_acc, hv', hvk, hsb, hm⟩ := forall₂_eventMatches_send_srhv hd hb
      exact ⟨m, v', List.mem_cons_of_mem _ hm_acc, List.mem_cons_of_mem _ hv', hvk, hsb, hm⟩

private theorem sent_mem_honest
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : SpqrSem}
    {who : List Participant} {g : Ghost} {ms : List Move} {acc : List MachineEvent}
    (hmp : MatchedPrefix interpretation r₀ S who g ms acc) (hfit : SendsFit acc)
    (b_sent : HwBytes) (hb_sent : b_sent ∈ sentBodies acc) :
    ∃ (me : Participant) (stateIdx : Nat) (st : TRState) (coinsLen ts : Nat),
      let w := encMsg_srhv st coinsLen ts
      TRStateStoredAt me st stateIdx (runTraceMoves r₀ ms) ∧
      w.AttackerKnows (runTraceMoves r₀ ms) ∧ gamma interpretation S g w = b_sent := by
  obtain ⟨m_wire, v, hm_acc, hv_vis, hvk, hsb, hmatch⟩ :=
    forall₂_eventMatches_send_srhv hmp.2.2.2.2.2 hb_sent
  have hm_len : m_wire.length < 2 ^ 64 := hfit m_wire hm_acc
  have hsalts_all : ownSaltsFrom Trace.nil (r₀.setupMove :: ms) = true := by
    simp only [ownSaltsFrom, ProtocolSetup.setupMove, Bool.true_and]; exact hmp.2.1.2.2.2.2.1
  obtain ⟨me, stateIdx, st, coinsLen, ts, hst_at, hw_mem, hshape⟩ :=
    runMoves_send_eq_encMsg_stored_srhv (r₀.setupMove :: ms) Trace.nil hsalts_all hv_vis hvk
  let w := encMsg_srhv st coinsLen ts
  refine ⟨me, stateIdx, st, coinsLen, ts, hst_at, runVis_known hv_vis (.inl hvk) w hw_mem, ?_⟩
  rcases hshape with rfl | ⟨tr1, e, c, rfl⟩
  · obtain ⟨t, ht_eq, hm_eq⟩ : ∃ t, ([w] : List DY.Bytes) = [t] ∧
        m_wire = wireWhisperTag :: gamma interpretation S g t := hmatch.2
    have htw : w = t := List.singleton_injective ht_eq
    subst htw; rw [hm_eq] at hsb; simp only [sentBody, ↓reduceIte, Option.some.injEq] at hsb
    exact hsb
  · obtain ⟨ids, hsend⟩ : ∃ ids,
        SendMatches interpretation r₀ S g (some ids) m_wire (received tr1 [e, c] ++ [w]) := hmatch.2
    rcases hterms : received tr1 [e, c] ++ [w] with _ | ⟨ek, _ | ⟨ct, _ | ⟨msg, _ | _⟩⟩⟩
    · rw [hterms] at hsend; exact False.elim hsend
    · rw [hterms] at hsend; exact False.elim hsend
    · rw [hterms] at hsend; exact False.elim hsend
    · rw [hterms] at hsend; obtain ⟨_, _, _, _, hm_eq⟩ := hsend
      have hlast := congrArg List.getLast? hterms
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w []),
        List.getLast?_singleton, List.getLast?_cons_cons, Option.some.injEq] at hlast
      subst hlast; rw [hm_eq] at hsb hm_len; exact (preKeySend_sentBody_strip_srhv hm_len hsb).symm
    · rw [hterms] at hsend; exact False.elim hsend

theorem exists_honest_sendMsg_of_pqFromHonest_prov (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (b : HwBytes) (parsed : SignalMessage) {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms acc) (hfit : SendsFit acc)
    (hHon : PqFromHonest (sentBodies acc) b)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed) :
    ∃ (st_s coins_s : DY.Bytes) (st : TRState) (ts coinsLen : Nat),
      (({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack).AttackerKnows
        (runTraceMoves r₀ ms) ∧
      gamma interpretation S g
        (({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
        parsed.pqRatchet ∧
      st ∈ availableStates r₀ (runTraceMoves r₀ ms) ∧ st_s = st.spqr ∧
      coins_s = randTerm (ts + 1) coinsLen := by
  obtain ⟨b_sent, hb_sent, m_sent, hm_sent, hpq_eq⟩ := hHon parsed hTryFrom
  obtain ⟨_, _, st, coinsLen, ts, hst_at, hw_knows, hw_gamma⟩ :=
    sent_mem_honest hmp hfit b_sent hb_sent
  let st_s := st.spqr; let coins_s := randTerm (ts + 1) coinsLen
  let pq_honest := ({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack
  let ct_s := DY.SymEnc.symEnc
    (trMsgKeys (Spqr.spqrSend st.spqr coins_s).2.1 (TripleRatchet.kdfCk st.cks).2).cipherKey
    (trMsgKeys (Spqr.spqrSend st.spqr coins_s).2.1 (TripleRatchet.kdfCk st.cks).2).iv (randTerm ts 32)
  let wire_s := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ct_s pq_honest
  let mac_s := encMac_srhv st coinsLen ts
  have hw_eq : encMsg_srhv st coinsLen ts = DY.Concat.concat wire_s mac_s := rfl
  rw [hw_eq] at hw_knows hw_gamma
  have hpq_knows : pq_honest.AttackerKnows (runTraceMoves r₀ ms) := by
    have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat wire_s mac_s) wire_s.length
      (runTraceMoves r₀ ms) hw_knows
    rw [DY.Concat.split_concat] at hsp
    exact (DY.TrWire.attacker_knows_trWireMsg_args messageVersion (DY.DiffieHellman.dhPk st.dhs)
      st.ns st.pn ct_s pq_honest canonicalVariation (runTraceMoves r₀ ms) hsp.1).2.2
  have hb_sent_eq : b_sent = trWireBytes (g.addr wire_s) canonicalVariation
        { version := 4, ratchetKey := gamma interpretation S g (DY.DiffieHellman.dhPk st.dhs),
          counter := st.ns.toNat, previousCounter := st.pn.toNat,
          ciphertext := gamma interpretation S g ct_s }
        (gamma interpretation S g pq_honest) ++ gamma interpretation S g mac_s := by
    rw [← hw_gamma, gamma_concat]
    exact congrArg (· ++ gamma interpretation S g mac_s)
      (DY.Libsignal.Composed.Refinement.gamma_trWireMsg interpretation S g messageVersion
        (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ct_s pq_honest canonicalVariation)
  have hpq_m := tryFrom_trWireBytes_canonical_pqRatchet_srhv
    (length_gamma_computeMac_srhv interpretation S g _ _ _ _) (hb_sent_eq ▸ hm_sent)
  exact ⟨st_s, coins_s, st, ts, coinsLen, hpq_knows, hpq_m.symm.trans hpq_eq,
    mem_availableStates_of_trStateStoredAt r₀ ms hst_at, rfl, rfl⟩

theorem exists_honest_sendMsg_of_pqFromHonest (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (b : HwBytes) (parsed : SignalMessage) {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms acc) (hfit : SendsFit acc)
    (hHon : PqFromHonest (sentBodies acc) b)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed) :
    ∃ (st_s coins_s : DY.Bytes),
      (({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack).AttackerKnows
        (runTraceMoves r₀ ms) ∧
      gamma interpretation S g
        (({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
        parsed.pqRatchet := by
  obtain ⟨st_s, coins_s, _, _, _, hpq_kn, hpq_gam, _, _, _⟩ :=
    exists_honest_sendMsg_of_pqFromHonest_prov interpretation r₀ S g ms acc b parsed hmp hfit hHon hTryFrom
  exact ⟨st_s, coins_s, hpq_kn, hpq_gam⟩

end SrHonestVer
end Symbolic.Swarm.CREF.TR
