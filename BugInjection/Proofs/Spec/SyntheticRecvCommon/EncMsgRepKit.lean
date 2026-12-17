/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import LibsignalBinary.Proofs.ProtoCodecRoundTrip
public import Symbolic.Proofs.Refinement.EncodeWithCovered
public import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
public import Symbolic.Proofs.Tests.Shared.Composed.Runs
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.UA.BI.Step
import DY.Trace.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad

/-!
# Shared `encMsg` Protobuf, `DrawsMatch`, `CleanStepsMatch`, & Decrypt-Unpacking Kit (`EncMsgRepKit`)

Consolidates:
1. Interpretation-parametric canonical `encMsg` protobuf inversion and representation membership
   (`gamma_randTerm_ne_zero`, `gamma_trHonestWireMsgE`, `spqrHeaded_computeMac_false`,
   `length_gamma_computeMac`, `encMsg_tryFrom_inv`, `encMsg_mem_recvRepresentationsOn`,
   `encMsg_faithfulInner`).
2. Generic `DrawsMatch`, `CleanStepsMatch`, and `at_of_mem_availableStates` combinators.
3. Decrypt-skipped refutation, `DecryptRatchetWitness`, `decrypt_ratchet_inv`,
   `exposures_kind_leak`, `recv_outputs_accept`, and `split_vis_recv_rng`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes Participant Traceful ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg TREvent RecvChain findRecvChain consumeMessageKey
   parseTrSignalMsg computeMac trMsgKeys messageVersion trHonestWireMsg x25519LowOrder
   receiveSignalMsg verifyMacAndDecrypt ensureReceiverChain
   messageDecrypt messageDecryptSkipped)
open DY.Libsignal.Refinement
  (WireFields canonicalVariation encodeWith paddedVarint WireTypeOk setField encodeField
   tryFrom_ok_inv deserialize_inv mergeBytes_inv mergeUint32_inv)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost PreKeyFields Step VisEntry BundlePreKeyIds
   randTerm rngEntry kyberCoinEntries slice
   concretizeRandom gamma trWireBytes spqrHeaded recvRepresentationsOn FaithfulInner
   BytesMatchEntry DrawsMatch OutputsMatch RunMatches MatchesEventsAt
   runSteps nextBundleIds exposures pqExposureAt trExposureAt availableStates storedStates)
open CryptoGames.LibsignalSession (ProtoSignalMessage SignalMessage macLength)
open CryptoVerification.LibsignalProtoCodec
  (protoSignalCodec emptyProtoSignalMessage decodeKey decodeLoop mergeField mergeBytes mergeUint32)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (StT encMsg encSig parse_encMsg)
open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_fst receiveMessage_snd)
open Symbolic.Swarm.CREF
  (rpkT_receiveMessage_fst rpkT_at?_of_getMessageSentAt rpkT_getMessageSentAt_of_at?
   rpkT_receiveSignalMsg_some rpkT_verifyMacAndDecrypt_some)
open Symbolic.Swarm.CREF.TR (Runs gamma_concat gamma_computeMac)
open Symbolic.Swarm.CREF.TR.RecvDec
  (getLocalState_snd receiveSignalMsg_run ensureReceiverChain_run_ratchet trDhRatchetState)
open Symbolic.Proofs.Swarm.UA.BI.Step (stepIn_ok)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_random ms_pack_trWire)

/-! ## 1. Interpretation-Parametric `encMsg` Protobuf Inversion & Representation Helpers -/

theorem gamma_randTerm_ne_zero (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {ts sz : Nat} (hsz : sz ≠ 0) :
    gamma interp S g (randTerm ts sz) = g.σ ts sz := by
  have hg := ms_pack_random interp S g ⟨ts, sz⟩
  unfold gamma randTerm
  rw [hg]; dsimp only [DY.Libsignal.Composed.Refinement.gRandom, concretizeRandom]
  simp only [hsz, ↓reduceIte]; rfl

theorem gamma_trHonestWireMsgE (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (rk : Bytes) (ns pn : UInt32) (ct pq : Bytes) :
    let w := trHonestWireMsg rk ns pn ct pq
    gamma interp S g w =
      trWireBytes (g.addr w) canonicalVariation
        { version := 4, ratchetKey := gamma interp S g rk,
          counter := ns.toNat, previousCounter := pn.toNat,
          ciphertext := gamma interp S g ct }
        (gamma interp S g pq) := by
  intro w
  have hpack : w =
      (({ version := messageVersion, senderRatchetKey := rk, counter := ns,
          previousCounter := pn, ciphertext := ct, pqRatchet := pq,
          encodingVariation := canonicalVariation } : DY.TrWire.TrWireMsg.SubF Bytes).pack) := rfl
  unfold gamma
  rw [hpack, ms_pack_trWire interp S g ⟨messageVersion, rk, ns, pn, ct, pq, canonicalVariation⟩]
  rfl

theorem spqrHeaded_computeMac_false (mk ik1 ik2 w : Bytes) :
    spqrHeaded (computeMac mk ik1 ik2 w) = false := by
  rcases Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded_computeMac mk ik1 ik2 w with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩
  unfold spqrHeaded
  simp [h1, h2, h3, h4, h5, h6, h7]

theorem length_gamma_computeMac (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (mk ik1 ik2 w : Bytes) :
    (gamma interp S g (computeMac mk ik1 ik2 w)).length = 8 := by
  rw [gamma_computeMac]
  unfold Symbolic.Swarm.CREF.TR.computeMacBytes
  rw [List.length_take, Symbolic.Swarm.CREF.TR.length_hmacWith]
  decide

private theorem paddedVarint_zero_append_inj_aux :
    ∀ (s n m pad : Nat) (r1 r2 : HwBytes), n + m + pad < s →
      paddedVarint n 0 ++ r1 = paddedVarint m pad ++ r2 →
      n = m ∧ pad = 0 ∧ r1 = r2
  | 0, _, _, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | s + 1, n, m, pad, r1, r2, hs, heq => by
    by_cases hn : n < 128
    · have hl : paddedVarint n 0 = [BitVec.ofNat 8 n] := by rw [paddedVarint]; simp [hn]
      by_cases hm : m < 128 ∧ pad = 0
      · have hr : paddedVarint m pad = [BitVec.ofNat 8 m] := by rw [paddedVarint]; simp [hm]
        rw [hl, hr, List.singleton_append, List.singleton_append, List.cons.injEq] at heq
        have hnm : n = m := by
          have := congrArg BitVec.toNat heq.1
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
        exact ⟨hnm, hm.2, heq.2⟩
      · have hr : paddedVarint m pad =
            BitVec.ofNat 8 (m % 128 + 128) ::
              paddedVarint (m / 128) (if m < 128 then pad - 1 else pad) := by
          rw [paddedVarint]; simp [hm]
        rw [hl, hr, List.singleton_append, List.cons_append, List.cons.injEq] at heq
        have hbad := congrArg BitVec.toNat heq.1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hbad; omega
    · have hl : paddedVarint n 0 =
          BitVec.ofNat 8 (n % 128 + 128) :: paddedVarint (n / 128) 0 := by
        rw [paddedVarint]; simp [hn]
      by_cases hm : m < 128 ∧ pad = 0
      · have hr : paddedVarint m pad = [BitVec.ofNat 8 m] := by rw [paddedVarint]; simp [hm]
        rw [hl, hr, List.cons_append, List.singleton_append, List.cons.injEq] at heq
        have hbad := congrArg BitVec.toNat heq.1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hbad; omega
      · have hr : paddedVarint m pad =
            BitVec.ofNat 8 (m % 128 + 128) ::
              paddedVarint (m / 128) (if m < 128 then pad - 1 else pad) := by
          rw [paddedVarint]; simp [hm]
        rw [hl, hr, List.cons_append, List.cons_append, List.cons.injEq] at heq
        have hmod : n % 128 = m % 128 := by
          have := congrArg BitVec.toNat heq.1
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
        have hs' : n / 128 + m / 128 + (if m < 128 then pad - 1 else pad) < s := by
          split <;> omega
        obtain ⟨hdiv, hpad, hr_eq⟩ := paddedVarint_zero_append_inj_aux s (n / 128) (m / 128)
          (if m < 128 then pad - 1 else pad) r1 r2 hs' heq.2
        have hnm : n = m := by omega
        subst hnm; simp only [hn, ↓reduceIte] at hpad; exact ⟨rfl, hpad, hr_eq⟩

private theorem paddedVarint_zero_append_inj (n m pad : Nat) (r1 r2 : HwBytes)
    (heq : paddedVarint n 0 ++ r1 = paddedVarint m pad ++ r2) : n = m ∧ pad = 0 ∧ r1 = r2 :=
  paddedVarint_zero_append_inj_aux (n + m + pad + 1) n m pad r1 r2 (by omega) heq

private theorem decodeKey_encodeField_zero_inv {tag t' : Nat}
    {wt : CryptoVerification.LibsignalProtoCodec.WireType}
    {x : DY.Libsignal.Refinement.PbValue} {rest rest0 : HwBytes}
    (hwt : WireTypeOk tag x)
    (hkey : decodeKey (encodeField tag 0 0 x ++ rest) = some ((t', wt), rest0)) :
    t' = tag ∧ wt = x.wireType ∧ rest0 = x.body 0 ++ rest := by
  obtain ⟨kp, hbs, _, _, _⟩ := DY.Libsignal.Refinement.decodeKey_inv hkey
  rw [DY.Libsignal.Refinement.encodeField_eq, List.append_assoc] at hbs
  obtain ⟨hnum, _, hrest⟩ := paddedVarint_zero_append_inj _ _ _ _ _ hbs
  have hwn1 : x.wireType.toNat < 8 := by cases x.wireType <;> decide
  have hwn2 : wt.toNat < 8 := by cases wt <;> decide
  rw [← DY.TrWire.PbValue.wireType_toNat hwt] at hnum
  have htag : t' = tag := by omega
  have hwt_nat : wt.toNat = x.wireType.toNat := by omega
  have hwt_eq : wt = x.wireType := by
    have h1 := DY.Libsignal.Refinement.WireType.ofNat?_toNat wt
    have h2 := DY.Libsignal.Refinement.WireType.ofNat?_toNat x.wireType
    rw [hwt_nat, h2] at h1; exact Option.some.inj h1.symm
  exact ⟨htag, hwt_eq, hrest.symm⟩

private theorem mergeBytes_body_zero_inv {wt : CryptoVerification.LibsignalProtoCodec.WireType}
    {b v rest rest' : HwBytes}
    (hm : mergeBytes wt ((DY.TrWire.PbValue.bytes b).body 0 ++ rest) = some (v, rest')) :
    v = b ∧ rest' = rest := by
  obtain ⟨_, vp, hbs, _, _⟩ := mergeBytes_inv hm
  simp only [DY.TrWire.PbValue.body, List.append_assoc] at hbs
  obtain ⟨hlen, _, hbr⟩ := paddedVarint_zero_append_inj _ _ _ _ _ hbs
  obtain ⟨hvb, hrr⟩ := List.append_inj hbr hlen; exact ⟨hvb.symm, hrr.symm⟩

private theorem mergeUint32_body_zero_inv {wt : CryptoVerification.LibsignalProtoCodec.WireType}
    {n : Nat} {v : BitVec 32} {rest rest' : HwBytes}
    (hm : mergeUint32 wt ((DY.TrWire.PbValue.varint n).body 0 ++ rest) = some (v, rest')) :
    v = BitVec.ofNat 32 n ∧ rest' = rest := by
  obtain ⟨_, m, vp, hbs, rfl, _, _⟩ := mergeUint32_inv hm
  simp only [DY.TrWire.PbValue.body] at hbs
  obtain ⟨hnm, _, hrr⟩ := paddedVarint_zero_append_inj _ _ _ _ _ hbs
  rcases hnm with rfl; exact ⟨rfl, hrr.symm⟩

private theorem mergeField_body_zero_inv {m m' : ProtoSignalMessage} {tag : Nat}
    {x : DY.Libsignal.Refinement.PbValue} {rest rest' : HwBytes}
    (htag1 : 1 ≤ tag) (htag6 : tag ≤ 6) (hwt : WireTypeOk tag x)
    (hm : mergeField m tag x.wireType (x.body 0 ++ rest) = some (m', rest')) :
    m' = setField m tag x ∧ rest' = rest := by
  rcases tag with _ | _ | _ | _ | _ | _ | _ | t
  · omega
  case succ.succ.succ.succ.succ.succ.succ => omega
  all_goals
    cases x with
    | bytes b =>
      first
      | (simp [WireTypeOk] at hwt; done)
      | (simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
         obtain ⟨⟨_, _⟩, hmb, rfl, rfl⟩ := hm
         obtain ⟨rfl, rfl⟩ := mergeBytes_body_zero_inv hmb; exact ⟨rfl, rfl⟩)
    | varint n =>
      first
      | (simp [WireTypeOk] at hwt; done)
      | (simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
         obtain ⟨⟨_, _⟩, hmu, rfl, rfl⟩ := hm
         obtain ⟨rfl, rfl⟩ := mergeUint32_body_zero_inv hmu; exact ⟨rfl, rfl⟩)
    | unknown _ _ => simp [WireTypeOk] at hwt

private theorem decodeLoop_encodeField_zero_inv {fuel : Nat} {m r : ProtoSignalMessage}
    {tag : Nat} {x : DY.Libsignal.Refinement.PbValue} {rest : HwBytes}
    (htag1 : 1 ≤ tag) (htag6 : tag ≤ 6) (hwt : WireTypeOk tag x)
    (hd : decodeLoop fuel m (encodeField tag 0 0 x ++ rest) = some r) :
    ∃ fuel', fuel = fuel' + 1 ∧ decodeLoop fuel' (setField m tag x) rest = some r := by
  have hne : encodeField tag 0 0 x ++ rest ≠ [] := by
    rw [DY.Libsignal.Refinement.encodeField_eq, List.append_assoc]
    exact List.append_ne_nil_of_left_ne_nil (DY.Libsignal.Refinement.paddedVarint_ne_nil _ _) _
  obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne
  cases fuel with
  | zero => rw [hbs] at hd; simp [decodeLoop] at hd
  | succ fuel' =>
    rw [hbs] at hd; simp only [decodeLoop] at hd; split at hd
    · cases hd
    · next t' wt rest0 hkey =>
      split at hd
      · cases hd
      · next m' rest' hmerge =>
        rw [← hbs] at hkey; obtain ⟨rfl, rfl, rfl⟩ := decodeKey_encodeField_zero_inv hwt hkey
        obtain ⟨rfl, rfl⟩ := mergeField_body_zero_inv htag1 htag6 hwt hmerge; exact ⟨fuel', rfl, hd⟩

private theorem trWireBytes_canonical_drop_one (addr pq : HwBytes) (f : WireFields) :
    (trWireBytes addr canonicalVariation f pq).drop 1 =
      encodeField 1 0 0 (.bytes (0x05#8 :: f.ratchetKey)) ++
      (encodeField 2 0 0 (.varint f.counter) ++
      (encodeField 3 0 0 (.varint f.previousCounter) ++
      (encodeField 4 0 0 (.bytes f.ciphertext) ++
      ((if pq = [] then [] else encodeField 5 0 0 (.bytes pq)) ++
       (if addr = [] then [] else encodeField 6 0 0 (.bytes addr)))))) := by
  rw [DY.Libsignal.Composed.Refinement.trWireBytes_canonical]
  simp [encodeWith, canonicalVariation, DY.TrWire.FieldItem.encode,
    DY.Libsignal.Refinement.knownValue?, List.append_assoc]

private theorem decodeLoop_optField_zero_inv {fuel : Nat} {m r : ProtoSignalMessage}
    {tag : Nat} {bs rest : HwBytes} (htag1 : 1 ≤ tag) (htag6 : tag ≤ 6)
    (hwt : WireTypeOk tag (.bytes bs))
    (hd : decodeLoop fuel m ((if bs = [] then [] else encodeField tag 0 0 (.bytes bs)) ++ rest) = some r) :
    ∃ fuel', decodeLoop fuel' (if bs = [] then m else setField m tag (.bytes bs)) rest = some r := by
  by_cases h : bs = []
  · simp only [h, ↓reduceIte, List.nil_append] at hd ⊢; exact ⟨fuel, hd⟩
  · simp only [h, ↓reduceIte] at hd ⊢
    obtain ⟨f', _, hd'⟩ := decodeLoop_encodeField_zero_inv htag1 htag6 hwt hd; exact ⟨f', hd'⟩

private theorem decode_trWireBytes_canonical_inv {addr pq : HwBytes} {f : WireFields}
    {p : ProtoSignalMessage}
    (hd : protoSignalCodec.decode ((trWireBytes addr canonicalVariation f pq).drop 1) = some p) :
    p.ratchetKey = some (0x05#8 :: f.ratchetKey) ∧
    p.counter = some (BitVec.ofNat 32 f.counter) ∧
    p.previousCounter = some (BitVec.ofNat 32 f.previousCounter) ∧
    p.ciphertext = some f.ciphertext ∧
    p.pqRatchet.getD [] = pq := by
  change decodeLoop ((trWireBytes addr canonicalVariation f pq).drop 1).length
    emptyProtoSignalMessage ((trWireBytes addr canonicalVariation f pq).drop 1) = some p at hd
  generalize ((trWireBytes addr canonicalVariation f pq).drop 1).length = fuel at hd
  rw [trWireBytes_canonical_drop_one] at hd
  obtain ⟨_, _, hd⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega) (by simp [WireTypeOk]) hd
  obtain ⟨_, _, hd⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega) (by simp [WireTypeOk]) hd
  obtain ⟨_, _, hd⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega) (by simp [WireTypeOk]) hd
  obtain ⟨_, _, hd⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega) (by simp [WireTypeOk]) hd
  obtain ⟨_, hd⟩ := decodeLoop_optField_zero_inv (by omega) (by omega) (by simp [WireTypeOk]) hd
  rw [← List.append_nil (if addr = [] then [] else encodeField 6 0 0 (.bytes addr))] at hd
  obtain ⟨_, hd⟩ := decodeLoop_optField_zero_inv (by omega) (by omega) (by simp [WireTypeOk]) hd
  simp only [decodeLoop, Option.some.injEq] at hd; subst hd
  by_cases hpq : pq = [] <;> by_cases ha : addr = [] <;>
    simp [hpq, ha, setField, emptyProtoSignalMessage]

private theorem tryFrom_ok_pqRatchet {b : HwBytes} {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec b = .ok m) :
    ∃ p, protoSignalCodec.decode ((b.take (b.length - macLength)).drop 1) = some p ∧
      m.pqRatchet = p.pqRatchet.getD [] := by
  unfold SignalMessage.tryFrom at h; dsimp only at h; generalize b.headD 0 >>> 4 = ver at h
  by_cases h1 : b.length < macLength + 1
  · simp only [h1, ↓reduceIte] at h; cases h
  by_cases h2 : ver < CryptoGames.LibsignalSession.preKyberVersion
  · simp only [h1, h2, ↓reduceIte] at h; cases h
  by_cases h3 : CryptoGames.LibsignalSession.currentVersion < ver
  · simp only [h1, h2, h3, ↓reduceIte] at h; cases h
  simp only [h1, h2, h3, ↓reduceIte] at h
  rcases hd : protoSignalCodec.decode ((b.take (b.length - macLength)).drop 1) with _ | p
  · rw [hd] at h; simp at h
  · rw [hd] at h
    cases hrk : p.ratchetKey with
    | none => simp [hrk] at h
    | some rk =>
      cases hk : CryptoGames.LibsignalSession.PublicKey.deserialize rk with
      | error _ => simp [hrk, hk, bind, Except.bind] at h
      | ok k =>
        cases hc : p.counter with
        | none => simp [hrk, hk, hc, bind, Except.bind] at h
        | some c =>
          cases hct : p.ciphertext with
          | none => simp [hrk, hk, hc, hct, bind, Except.bind] at h
          | some ct => simp [hrk, hk, hc, hct] at h; subst h; exact ⟨p, rfl, rfl⟩

private theorem encMsg_wire_mac_split {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {st : TRState} {coins pq pt : Bytes} {b : HwBytes}
    (hb : gamma interp S g (encMsg st coins pq pt) = b) :
    let msg := encSig st coins pq pt
    b = gamma interp S g msg.wire ++ gamma interp S g msg.mac ∧
    gamma interp S g msg.wire = b.take (b.length - 8) ∧
    gamma interp S g msg.mac = b.drop (b.length - 8) := by
  intro msg
  have hcat : b = gamma interp S g msg.wire ++ gamma interp S g msg.mac :=
    hb.symm.trans (gamma_concat interp S g msg.wire msg.mac)
  have hmac_len : (gamma interp S g msg.mac).length = 8 := length_gamma_computeMac ..
  exact ⟨hcat,
    by rw [hcat, List.length_append, hmac_len, Nat.add_sub_cancel, List.take_left' rfl],
    by rw [hcat, List.length_append, hmac_len, Nat.add_sub_cancel, List.drop_left' rfl]⟩

theorem encMsg_tryFrom_inv {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {coins pq pt : Bytes} {b : HwBytes} {m : SignalMessage}
    (hb : gamma interp S g (encMsg st coins pq pt) = b)
    (hrk_len : (gamma interp S g (dhPk st.dhs)).length = 32)
    (htry : SignalMessage.tryFrom protoSignalCodec b = .ok m) :
    let msg := encSig st coins pq pt
    gamma interp S g msg.wire = b.take (b.length - 8) ∧
    gamma interp S g msg.mac = b.drop (b.length - 8) ∧
    gamma interp S g msg.ciphertext = m.ciphertext ∧
    gamma interp S g msg.ratchetKey = m.senderRatchetKey.bytes.toList ∧
    gamma interp S g msg.pqRatchet = m.pqRatchet ∧
    msg.counter.toNat = m.counter.toNat ∧
    msg.version.toNat = m.messageVersion.toNat := by
  intro msg
  obtain ⟨hcat, htake, hdrop⟩ := encMsg_wire_mac_split hb
  let f : WireFields :=
    { version := 4, ratchetKey := gamma interp S g (dhPk st.dhs),
      counter := st.ns.toNat, previousCounter := st.pn.toNat,
      ciphertext := gamma interp S g msg.ciphertext }
  have hwire : gamma interp S g msg.wire =
      trWireBytes (g.addr msg.wire) canonicalVariation f (gamma interp S g msg.pqRatchet) :=
    gamma_trHonestWireMsgE interp S g (dhPk st.dhs) st.ns st.pn msg.ciphertext msg.pqRatchet
  obtain ⟨_, hver_b, _, _, p, rk, hdec, hrk_p, hdeser, hctr_p, hct_p, _⟩ := tryFrom_ok_inv htry
  obtain ⟨p', hdec', hpq_m⟩ := tryFrom_ok_pqRatchet htry
  rw [show macLength = 8 from rfl, ← htake, hwire] at hdec hdec'
  have hp_eq := Option.some.inj (hdec'.symm.trans hdec); subst hp_eq
  obtain ⟨hrk_f, hctr_f, _, hct_f, hpq_f⟩ := decode_trWireBytes_canonical_inv hdec
  rw [Option.some.inj (hrk_p.symm.trans hrk_f)] at hdeser
  obtain ⟨_, hcons, _, hbytes_eq⟩ := deserialize_inv hdeser
  injection hcons with _ hrest; subst hrest
  refine ⟨htake, hdrop, (Option.some.inj (hct_p.symm.trans hct_f)).symm,
    by rw [hbytes_eq]; exact (List.take_of_length_le (Nat.le_of_eq hrk_len)).symm,
    (hpq_m.trans hpq_f).symm, ?_, ?_⟩
  · rw [Option.some.inj (hctr_p.symm.trans hctr_f), BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt st.ns.toBitVec.isLt).symm
  · rw [hver_b, show b.headD 0 = BitVec.ofNat 8 (4 * 16 + canonicalVariation.versionLowNibble % 16) by
      rw [hcat, hwire, DY.Libsignal.Composed.Refinement.trWireBytes_canonical]; simp [encodeWith, f]]
    change (4 : UInt8).toNat = _; decide

theorem encMsg_mem_recvRepresentationsOn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {st : TRState} {coins pq pt : Bytes} {b : HwBytes}
    (hak : (encMsg st coins pq pt).AttackerKnows tr)
    (hb : gamma interp S g (encMsg st coins pq pt) = b)
    (hrk_len : (gamma interp S g (dhPk st.dhs)).length = 32) :
    encMsg st coins pq pt ∈ recvRepresentationsOn interp S g tr b := by
  have hparse := parse_encMsg st coins pq pt
  obtain ⟨_, htake, hdrop⟩ := encMsg_wire_mac_split hb
  refine ⟨hak, hb, by rw [hparse]; rfl, fun msg' hparse' => ?_⟩
  have hm_eq := Option.some.inj (hparse.symm.trans hparse'); subst hm_eq
  exact ⟨htake, hdrop, spqrHeaded_computeMac_false .., fun _ htry =>
    let ⟨_, _, hct, hrk, hpq, hctr, hver⟩ := encMsg_tryFrom_inv hb hrk_len htry
    ⟨hct, hrk, hpq, hctr, hver⟩⟩

theorem encMsg_faithfulInner {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {coins pq pt : Bytes} {p : PreKeyFields}
    (hb : gamma interp S g (encMsg st coins pq pt) = p.message)
    (hrk_len : (gamma interp S g (dhPk st.dhs)).length = 32)
    (htry : SignalMessage.tryFrom protoSignalCodec p.message = .ok p.inner) :
    FaithfulInner interp S g (encMsg st coins pq pt) p := by
  obtain ⟨hw, hm, hct, hrk, hpq, hctr, hver⟩ := encMsg_tryFrom_inv hb hrk_len htry
  exact ⟨encSig st coins pq pt, parse_encMsg st coins pq pt,
    hw, hm, spqrHeaded_computeMac_false _ _ _ _, hct, hrk, hpq, hctr, hver⟩

/-! ## 2. Generic `DrawsMatch`, `CleanStepsMatch`, and `availableStates` Helpers -/

theorem forall2_append {α β : Type} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

theorem kyber_pieces_flatten :
    ∀ n ≤ 32, ∀ (b : HwBytes), b.length = 192 →
      ((List.range n).map fun j => slice b (32 + 4 * j) 4).flatten = slice b 32 (4 * n)
  | 0, _, _, _ => by simp [slice]
  | n + 1, _, b, hlen => by
    rw [List.range_succ, List.map_append, List.flatten_append,
        kyber_pieces_flatten n (by omega) b hlen]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, slice]
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, List.take_add, List.drop_drop]

theorem kyber_pieces_forall2 (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) {tsE : Nat} {coins ent : HwBytes}
    (hlen192 : coins.length = 192) (hent_len : ent.length = 32)
    (hent_at : ∀ j < 32, ent[j]? = (coins.drop (32 + 4 * j)).head?)
    (hsig_e : g.σ tsE 32 = ent) :
    ∀ n ≤ 32, List.Forall₂ (fun p v => BytesMatchEntry interp r S g .rng p v)
      ((List.range n).map fun j => slice coins (32 + 4 * j) 4)
      ((List.range n).map fun j => ⟨.rng, [randTerm tsE 32], .kyberCoin j, none⟩)
  | 0, _ => .nil
  | n + 1, _ => by
    rw [List.range_succ, List.map_append, List.map_append]
    refine forall2_append
      (kyber_pieces_forall2 interp r S g hlen192 hent_len hent_at hsig_e n (by omega))
      (.cons ?_ .nil)
    refine ⟨rfl, by simp only [slice, List.length_take, List.length_drop, hlen192]; omega,
      randTerm tsE 32, rfl,
      by rw [gamma_randTerm_ne_zero interp S g (by decide), hsig_e]; exact hent_len,
      by rw [gamma_randTerm_ne_zero interp S g (by decide), hsig_e, hent_at n (by omega)]
         dsimp only [slice]; cases coins.drop (32 + 4 * n) <;> rfl⟩

theorem drawsMatch_alice_init (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) {tsEk tsE tsDhs anchor : Nat} {coins ent : HwBytes}
    (hlen192 : coins.length = 192) (hent_len : ent.length = 32)
    (hent_at : ∀ j < 32, ent[j]? = (coins.drop (32 + 4 * j)).head?)
    (hsig_ek : g.σ tsEk 32 = slice coins 0 32) (hsig_e : g.σ tsE 32 = ent)
    (hsig_dhs : g.σ tsDhs 32 = slice coins 160 32) :
    DrawsMatch interp r S g
      (rngEntry (randTerm tsEk 32) ::
        (kyberCoinEntries (randTerm tsE 32) ++
          [{ rngEntry (randTerm tsDhs 32) with anchor := some anchor }]))
      coins := by
  let kpcs := (List.range 32).map fun j => slice coins (32 + 4 * j) 4
  refine ⟨slice coins 0 32 :: (kpcs ++ [slice coins 160 32]), fun p hp => ?_, ?_,
    .cons ⟨rfl, by simp only [rngEntry, List.map_cons, List.map_nil,
        gamma_randTerm_ne_zero interp S g (by decide : 32 ≠ 0), hsig_ek]⟩
      (forall2_append
        (kyber_pieces_forall2 interp r S g hlen192 hent_len hent_at hsig_e 32 (Nat.le_refl 32))
        (.cons ⟨rfl, by simp only [rngEntry, List.map_cons, List.map_nil,
            gamma_randTerm_ne_zero interp S g (by decide : 32 ≠ 0), hsig_dhs]⟩ .nil))⟩
  · dsimp only [kpcs] at hp
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨_, _, rfl⟩ | rfl <;>
      (intro heq; have := congrArg List.length heq
       simp only [slice, List.length_take, List.length_drop, hlen192, List.length_nil] at this
       omega)
  · simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil]
    rw [kyber_pieces_flatten 32 (Nat.le_refl 32) coins hlen192]
    have hcat : slice coins 0 32 ++ (slice coins 32 128 ++ slice coins 160 32) = coins := by
      simp only [slice, List.drop_zero]; rw [← List.append_assoc]
      rw [show coins.take 32 ++ (coins.drop 32).take 128 = coins.take 160 by
            simpa using (List.take_add (i := 32) (j := 128) (l := coins)).symm,
          show coins.take 160 ++ (coins.drop 160).take 32 = coins.take 192 by
            simpa using (List.take_add (i := 160) (j := 32) (l := coins)).symm,
          List.take_of_length_le (Nat.le_of_eq hlen192)]
    rw [hcat]

theorem drawsMatch_take (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ts n : Nat} {coins : HwBytes}
    (hn : 0 < n) (hlen : n ≤ coins.length) (hsig : g.σ ts n = coins.take n) :
    DrawsMatch interp r S g [rngEntry (randTerm ts n)] coins :=
  ⟨[coins.take n], fun _ hp heq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    have := congrArg List.length heq; simp only [List.length_take, List.length_nil] at this; omega,
   by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.take_prefix n coins,
   .cons ⟨rfl, by simp only [rngEntry, List.map_cons, List.map_nil,
       gamma_randTerm_ne_zero interp S g (by omega : n ≠ 0), hsig]⟩ .nil⟩

inductive CleanStepsMatch (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    Option BundlePreKeyIds → Option BundlePreKeyIds → ExecTrace →
      List Step → List CliEvent → List VisEntry → Prop
  | nil (ids : Option BundlePreKeyIds) (tr : ExecTrace) :
      CleanStepsMatch interp r S g ids ids tr [] [] []
  | cons {ids mid outIds : Option BundlePreKeyIds} {tr : ExecTrace}
      {s : Step} {ss : List Step} {e : RunEvent} {evs : List CliEvent} {v vs : List VisEntry} :
      mid = nextBundleIds ids e →
      RunMatches interp r S g tr s e v ids →
      CleanStepsMatch interp r S g mid outIds (s.next tr) ss evs vs →
      CleanStepsMatch interp r S g ids outIds tr (s :: ss) (.run e :: evs) (v ++ vs)

theorem CleanStepsMatch.snoc {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ids mid outIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    {s : Step} {e : RunEvent} {v : List VisEntry}
    (hm : CleanStepsMatch interp r S g ids mid tr ss evs vis)
    (hnext : outIds = nextBundleIds mid e)
    (hrm : RunMatches interp r S g (runSteps ss tr) s e v mid) :
    CleanStepsMatch interp r S g ids outIds tr (ss ++ [s]) (evs ++ [.run e]) (vis ++ v) := by
  induction hm with
  | nil =>
    rw [List.nil_append, List.nil_append, List.nil_append, ← List.append_nil v]
    exact .cons hnext hrm (.nil outIds _)
  | cons hmid hrm0 _ ih =>
    rw [List.cons_append, List.cons_append, List.append_assoc]
    exact .cons hmid hrm0 (ih hnext hrm)

theorem CleanStepsMatch.toMatchesEventsAt {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ids outIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : CleanStepsMatch interp r S g ids outIds tr ss evs vis) :
    MatchesEventsAt interp r S g ids tr ss evs vis := by
  induction hm with
  | nil => exact .nil (by simp)
  | cons hmid hrm _ ih => subst hmid; exact .run1 (pre := []) (by simp) hrm ih

theorem at_of_mem_availableStates {r : ProtocolSetup} {tr : ExecTrace} {st : TRState}
    (hst : st ∈ availableStates r tr) :
    ∃ idx me, tr.at? idx = some (StT me st) := by
  unfold availableStates storedStates DY.ExecTrace.getLocalStateAt at hst
  obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hls_mem
  rcases hat : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) with _ | e
  · simp [hat] at hi
  · simp only [hat, Option.map_some, Option.some.injEq] at hi
    subst hi; rcases e with ⟨⟨me, _⟩⟩; exact ⟨i, me, hat⟩

/-! ## 3. Decrypt-Skipped Refutation, `DecryptRatchetWitness`, & Recv Visibility Helpers -/

theorem not_decryptSkipped_of_find_none {me : Participant} {stateIdx msgIdx sk pq : Nat}
    {spqr : UInt32} {tr : ExecTrace} {st : TRState} {msg : TRSignalMsg}
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hmsg : ((receiveSignalMsg msgIdx).run tr).1 = some msg)
    (hfind : findRecvChain st.recv msg.ratchetKey = none) :
    (Step.messageDecryptSkipped me stateIdx msgIdx sk pq spqr).ok tr = false := by
  have hok_eq : (Step.messageDecryptSkipped me stateIdx msgIdx sk pq spqr).ok tr =
      ((messageDecryptSkipped me stateIdx msgIdx sk pq spqr).run tr).1.isSome :=
    stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, sk, pq, spqr) tr
  rw [hok_eq]
  obtain ⟨t, hat, hparse, hver⟩ := rpkT_receiveSignalMsg_some hmsg
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run (rpkT_getMessageSentAt_of_at? hat) hparse hver
  unfold messageDecryptSkipped
  rw [run_bind_fst, hst, getLocalState_snd]; dsimp only
  rw [run_bind_fst, hrcv1, hrcv2]; dsimp only
  rw [run_bind_fst]
  rcases ((DY.getEntry sk : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr).1 with
    _ | ⟨⟨ev_sk⟩⟩
  · rfl
  · dsimp only
    cases ev_sk with
    | SkippedKeyStored s pk n seed rIdx src =>
      dsimp only
      have hguard_false : ¬ (s = st.sessionInfo me ∧ pk = msg.ratchetKey ∧ n = msg.counter ∧
          (findRecvChain st.toDRState.recv pk).isSome = true) := by
        rintro ⟨_, rfl, _, his⟩
        change (findRecvChain st.recv msg.ratchetKey).isSome = true at his
        rw [hfind] at his; cases his
      simp only [_root_.guard, hguard_false, ↓reduceIte, run_bind_fst, DY.Traceful.run_failure]
      rfl
    | _ => dsimp only; rw [DY.Traceful.run_failure]; rfl

/-- Witnesses unpacked from a succeeding `messageDecrypt` step when `findRecvChain = none`. -/
structure DecryptRatchetWitness (me : Participant) (stateIdx msgIdx pqIdx : Nat)
    (spqr : UInt32) (tr : ExecTrace) (st : TRState) where
  t : Bytes
  msg : TRSignalMsg
  seed : Bytes
  c' : RecvChain
  spqr' : Bytes
  key : Bytes
  pqSalt : Bytes
  ptTerm : Bytes
  hmsg : tr.getMessageSentAt msgIdx = some t
  hparse : parseTrSignalMsg t = some msg
  hver : msg.version = messageVersion
  hlow : x25519LowOrder msg.ratchetKey = false
  hcons : consumeMessageKey (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter =
    some (seed, c')
  hspqr : DY.Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr
    msg.pqRatchet spqr = some (spqr', key)
  hpqSalt : (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
    (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩
  hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
    (trDhRatchetState st msg.ratchetKey tr.length).1.peerIk
    (trDhRatchetState st msg.ratchetKey tr.length).1.myIk msg.wire
  hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
    msg.ciphertext = some ptTerm

theorem decrypt_ratchet_inv {me : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqr : UInt32} {tr : ExecTrace} {st : TRState} {msg : TRSignalMsg}
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqr).ok tr = true)
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hmsg_run : ((receiveSignalMsg msgIdx).run tr).1 = some msg)
    (hfind : findRecvChain st.recv msg.ratchetKey = none) :
    ∃ w : DecryptRatchetWitness me stateIdx msgIdx pqIdx spqr tr st, w.msg = msg := by
  have hok_eq : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqr).ok tr =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqr).run tr).1.isSome :=
    stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, stateIdx, msgIdx, pqIdx, spqr) tr
  rw [hok_eq] at hok
  obtain ⟨t, hat, hparse, hver⟩ := rpkT_receiveSignalMsg_some hmsg_run
  have hmsg_at := rpkT_getMessageSentAt_of_at? hat
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg_at hparse hver
  unfold messageDecrypt at hok
  rw [run_bind_fst, hst, getLocalState_snd] at hok; dsimp only at hok
  rw [run_bind_fst, hrcv1, hrcv2] at hok; dsimp only at hok
  have hdim : ((DY.Libsignal.TripleRatchet.decryptInMemory st msg pqIdx spqr).run tr).1.isSome =
      true := by
    rw [run_bind_fst] at hok
    cases hd : ((DY.Libsignal.TripleRatchet.decryptInMemory st msg pqIdx spqr).run tr).1
    · rw [hd] at hok; cases hok
    · rfl
  clear hok; have hok := hdim
  unfold DY.Libsignal.TripleRatchet.decryptInMemory at hok
  have hlow : x25519LowOrder msg.ratchetKey = false := by
    cases hl : x25519LowOrder msg.ratchetKey with
    | false => rfl
    | true =>
      exfalso
      unfold ensureReceiverChain DY.Libsignal.TripleRatchet.dhRatchetStep
        DY.Libsignal.TripleRatchet.recvHalfStep TRState.toDRState at hok
      dsimp only at hok; rw [hfind, hl] at hok
      simp only [↓reduceIte, run_bind_fst, DY.Traceful.run_failure] at hok; cases hok
  obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_ratchet tr hfind hlow
  rw [run_bind_fst, hens1, hens2] at hok; dsimp only at hok
  let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
  let c := (trDhRatchetState st msg.ratchetKey tr.length).2
  rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
  · rw [hcons, DY.Traceful.run_failure] at hok; cases hok
  · rw [hcons] at hok; dsimp only at hok
    rcases hspqr : DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqr with _ | ⟨spqr', key⟩
    · rw [hspqr, DY.Traceful.run_failure] at hok; cases hok
    · rw [hspqr] at hok; dsimp only at hok
      let tr_r := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
      let tr_k := tr_r.append (⟨key⟩ : DY.Network.ExecEntryT)
      rw [run_bind_fst, (Runs.sendMessage tr_r key).1, (Runs.sendMessage tr_r key).2] at hok
      dsimp only at hok
      rw [run_bind_fst, rpkT_receiveMessage_fst, receiveMessage_snd] at hok
      rcases hpq : tr_k.getMessageSentAt pqIdx with _ | pqSalt
      · rw [hpq] at hok; cases hok
      · rw [hpq] at hok; dsimp only at hok; rw [run_bind_fst] at hok
        rcases hv : ((verifyMacAndDecrypt st1 msg pqSalt seed).run tr_k).1 with _ | ptTerm
        · rw [hv] at hok; cases hok
        · have ⟨hmac_eq, _⟩ := rpkT_verifyMacAndDecrypt_some hv
          have hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
              (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm := by
            unfold verifyMacAndDecrypt at hv
            simp only [_root_.guard, hmac_eq, ↓reduceIte, run_bind_fst,
              DY.Traceful.run_pure] at hv
            dsimp only [liftM, monadLift, MonadLift.monadLift] at hv
            rw [DY.Traceful.run_mk] at hv; exact hv
          exact ⟨⟨t, msg, seed, c', spqr', key, pqSalt, ptTerm,
            hmsg_at, hparse, hver, hlow, hcons, hspqr,
            rpkT_at?_of_getMessageSentAt hpq, hmac_eq, hdec⟩, rfl⟩

theorem exposures_kind_leak {tr tr' : ExecTrace} {w : VisEntry}
    (hw : w ∈ exposures tr tr') : w.kind = .leak := by
  unfold exposures at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hw; unfold pqExposureAt at hj
    cases h : tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent j with
    | none => simp [h] at hj
    | some ev => rw [h] at hj; cases ev <;> simp at hj <;> subst hj <;> rfl
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hw; unfold trExposureAt at hj
    cases h : tr'.getEventAt TREvent j with
    | none => simp [h] at hj
    | some ev => rw [h] at hj; cases ev <;> simp at hj <;> subst hj <;> rfl

theorem recv_outputs_accept {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {e : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hexit : ∃ out, e.exit = some (0, out)) (hcmd : ∃ peer, e.cmd = .recv peer)
    (hout : OutputsMatch interp r S g e outs initIds) :
    ∃ w_out, outs = [w_out] ∧ w_out.kind = .accept := by
  obtain ⟨out, he⟩ := hexit; obtain ⟨peer, hc⟩ := hcmd
  unfold OutputsMatch at hout; rw [he, hc] at hout
  obtain ⟨w_out, rfl, hbm⟩ := hout; exact ⟨w_out, rfl, hbm.1.symm⟩

theorem split_vis_recv_rng {inp v₀ v₂ w_out : VisEntry} {drs rest : List VisEntry} {ts : Nat}
    (hvis : inp :: (drs ++ [w_out]) = v₀ :: rngEntry (randTerm ts 32) :: v₂ :: rest)
    (hkind : w_out.kind = .accept) :
    inp = v₀ ∧ ∃ drs_rest, drs = rngEntry (randTerm ts 32) :: drs_rest := by
  injection hvis with hinp htail; refine ⟨hinp, ?_⟩
  cases drs with
  | nil =>
    dsimp only [List.nil_append] at htail; injection htail with hw _
    rw [hw] at hkind; cases hkind
  | cons d drs_rest =>
    dsimp only [List.cons_append] at htail; injection htail with hd _
    exact ⟨drs_rest, congrArg (· :: drs_rest) hd⟩

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit
