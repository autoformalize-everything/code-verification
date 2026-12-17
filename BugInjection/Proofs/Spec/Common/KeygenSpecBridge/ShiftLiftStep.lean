/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Per-Step Forward Simulation under `+Δ` Timestamp Shift (`ShiftLiftStep`)

Proves lockstep forward simulation (`PreCond`, `LocalOk`, `ok`, `next`, `ShiftTraceRel`) across all
17 reachable post-setup steps and derives `sim_step`, `sim_steps`, `modelRunWFN_of_shift`, and
`honestSaltsOfKeygen_shiftStep`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Concat (concat)
open DY.DiffieHellman (dhPk)
open DY.Network (receiveMessage sendMessage)
open DY.PQKem (kemDecap kemEncap kemPk kemRejKey)
open DY.ProtocolEvent (logEvent)
open DY.Random (genRand)
open DY.Spqr (spqrRecv spqrSend)
open DY.SymEnc (symDec symEnc)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut BobHandshakeOut BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent
   PQXDHState PreKeyMsgHandles agree aliceAgreement aliceHandshake bobAgreement bobHandshake
   breakDH breakKEM brokenDHB brokenKEMB compromiseIK compromiseOPK compromisePQSPK compromiseSPK
   encodeEC encodeKEM errToOption extractDhSecretKey getKey invertDH invertKEM lookupIdentity
   pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState KeyComponent KeyDir MessageKeys PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg
   TRState chainKeyAt computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep
   ensureReceiverChain exposeKey exposeSkipped exposeSpqr findRecvChain initAliceState initBobState
   isCurrentSnapshot isSkippedChainCurrent kdfCk logMessageKeyAndStore logSkippedKeys messageDecrypt
   messageDecryptSkipped messageEncrypt messageVersion parseTrSignalMsg pushRecvChain
   receiveSignalMsg receiverKeyUsedB recvHalfStep setRecvChain skippedKeyUsedB trHonestWireMsg
   trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open DY.Libsignal.Composed.Refinement
  (ModelRunWF ProtocolSetup Step StepsStateFaithful StepsWF encryptAbortAfterSpqrIdx
   encryptOwnSpqrKeyIdx honestKeysOf honestSaltsOf randTerm runSteps runTrace setupTrace stepIn)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup KeygenSetupWF ModelRunWFN StepsStateFaithfulN honestKeysOfKg honestSaltsOfKeygen
   runTraceN)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (baseLen extraDelta)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (CEvE TREvE TRStE messageDecrypt_run_shape run_bind_eq run_bind_pair run_bind_some run_genRand_eq
   run_getEntry_trEv_some run_getKey_of run_getKey_some run_getLocalState_of run_getLocalState_some
   run_guardTrace_of run_guardTrace_some run_guard_of run_guard_some run_logEvent_eq
   run_lookupIdentity_of run_lookupIdentity_some run_pqGuardTrace_some run_pure_bind run_pure_eq
   run_receiveMessage_of run_receiveMessage_some run_receiveSignalMsg_of run_receiveSignalMsg_some
   run_sendMessage_eq run_storeLocalState_eq run_traceLength_eq run_verifyMacAndDecrypt_props
   stepIn_next_eq stepIn_ok_eq stepIn_ok_exists stepIn_ok_of_some stepIn_preCond_eq
   stepIn_preCond_of)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized dhNormalized_concat dhNormalized_dhPk dhNormalized_kemEncap dhNormalized_kemPk
   dhNormalized_kemRej dhNormalized_kemSS dhNormalized_randTerm dhNormalized_sym
   dhNormalized_trWire mapRandIdx_agree mapRandIdx_computeMac mapRandIdx_concat
   mapRandIdx_createChain mapRandIdx_dhPk mapRandIdx_encodeEC mapRandIdx_encodeKEM
   mapRandIdx_isCanonicalKey mapRandIdx_kdfCk mapRandIdx_kemEncap mapRandIdx_kemPk
   mapRandIdx_kemRej mapRandIdx_kemSS mapRandIdx_normalizeX25519Key mapRandIdx_pqxdhIkm
   mapRandIdx_randTerm mapRandIdx_serializedIk mapRandIdx_spqrRecv mapRandIdx_spqrSend
   mapRandIdx_sym mapRandIdx_trHonestWireMsg mapRandIdx_trMsgKeys mapRandIdx_view?_dhPk
   mapRandIdx_view?_kemPk mapRandIdx_x25519LowOrder shiftDRState shiftHandshakeKeys shiftIdx
   shiftIdx_inj shiftIdx_of_ge shiftRecvChain shiftSessionInfo shiftTRSignalMsg shiftTRState
   shiftTerm shiftTerm_kemDecap shiftTerm_parseTrSignalMsg_of_computeMac shiftTerm_pqxdhKdf
   shiftTerm_symDec shiftTerm_verify)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (HandshakeKeysDhNorm PQXDHEventDhNorm RecvChainDhNorm ShiftTraceRel TREventDhNorm TRStateDhNorm
   dhNormalized_agree dhNormalized_chainKeyAt dhNormalized_computeMac dhNormalized_createChain
   dhNormalized_encodeEC dhNormalized_encodeKEM dhNormalized_kdfCk dhNormalized_normalizeX25519Key
   dhNormalized_of_attackerKnows dhNormalized_parseTrSignalMsg dhNormalized_pqxdhIkm
   dhNormalized_pqxdhKdf dhNormalized_serializedIk dhNormalized_spqrRecv dhNormalized_spqrSend
   dhNormalized_trMsgKeys range_any_shift shiftBobKeyHandles shiftBundleHandles shiftComposedEvent
   shiftKeyComponent shiftPQXDHEvent shiftPreKeyMsgHandles shiftStep shiftStep_stateLoad?
   shiftTREvent shiftTRState_sessionInfo shiftTerm_attackerKnows shiftTerm_consumeMessageKey
   shiftTerm_findRecvChain shiftTerm_initAliceState shiftTerm_initBobState shiftTerm_pushRecvChain
   shiftTerm_recvHalfStep shiftTerm_setRecvChain shiftTraceRel_append_cEv shiftTraceRel_append_net
   shiftTraceRel_append_pqEv shiftTraceRel_append_rnd shiftTraceRel_append_trEv
   shiftTraceRel_append_trSt shiftTraceRel_isCurrentSnapshot shiftTraceRel_isSkippedChainCurrent
   shiftTraceRel_opkUsedB shiftTraceRel_receiverKeyUsedB shiftTraceRel_setup
   shiftTraceRel_skippedKeyUsedB)

/-! ## 1. Auxiliary `Traceful` & Commutation Lemmas -/

local macro "sl_bind" pat:rcasesPat hres:ident h:ident htr:ident lem:term:max : tactic =>
  `(tactic| (obtain ⟨$pat, h1_, $h:ident, htr_⟩ := run_bind_some $h:ident
             have $hres:ident := $lem h1_
             rw [($hres:ident).2] at $h:ident htr_
             have $htr:ident := ($htr:ident).trans htr_))

private theorem run_seq_pair {α β : Type} {x : Traceful α} {y : Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} {b : β}
    (hx : (x.run tr).1 = some a ∧ (x.run tr).2.val = tr1)
    (hy : (y.run tr1).1 = some b ∧ (y.run tr1).2.val = tr2) :
    ((do let _ ← x; y).run tr).1 = some b ∧ ((do let _ ← x; y).run tr).2.val = tr2 :=
  run_bind_eq hx.1 hx.2 hy.1 hy.2

private theorem run_pqGuardTrace_of {p : ExecTrace → Bool} {tr : ExecTrace} (hp : p tr = true) :
    ((DY.Libsignal.PQXDH.guardTrace p).run tr).1 = some () ∧
    ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := by
  simp [DY.Libsignal.PQXDH.guardTrace, DY.Traceful.run_mk, hp]

private theorem run_getEntry_trEv_of {L₀ Δ i : Nat} {tr0 trN : ExecTrace} {ev : TREvent}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hev : tr0.getEventAt TREvent i = some ev) :
    ((DY.getEntry (shiftIdx L₀ Δ i) : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).1 =
      some ⟨shiftTREvent L₀ Δ ev⟩ ∧
    ((DY.getEntry (shiftIdx L₀ Δ i) : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).2.val = trN := by
  have hatN : (trN.at? (shiftIdx L₀ Δ i) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      some ⟨shiftTREvent L₀ Δ ev⟩ := by
    have h := hr.trEv_eq i; rw [hev, Option.map_some, DY.Trace.getEventAt_eq_1] at h
    cases hN : (trN.at? (shiftIdx L₀ Δ i) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hN] at h; cases h
    | some eN =>
      rw [hN] at h
      dsimp only at h
      injection h with heq
      cases eN
      dsimp only at heq
      subst heq
      rfl
  simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hatN]

private theorem shiftTerm_rand_len {L₀ Δ n : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) : shiftTerm L₀ Δ (randTerm tr0.length n) = randTerm trN.length n := by
  unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_ge hr.len0_ge, hr.lenN_eq]

private theorem shiftTerm_dhPk (L₀ Δ : Nat) (x : DY.Bytes) : dhPk (shiftTerm L₀ Δ x) = shiftTerm L₀ Δ (dhPk x) :=
  (mapRandIdx_dhPk (shiftIdx L₀ Δ) x).symm

private theorem shiftTerm_kemPk (L₀ Δ : Nat) (x : DY.Bytes) : kemPk (shiftTerm L₀ Δ x) = shiftTerm L₀ Δ (kemPk x) :=
  (mapRandIdx_kemPk (shiftIdx L₀ Δ) x).symm

private theorem shiftTerm_serializedIk (L₀ Δ : Nat) (x : DY.Bytes) :
    serializedIk (shiftTerm L₀ Δ x) = shiftTerm L₀ Δ (serializedIk x) :=
  (mapRandIdx_serializedIk (shiftIdx L₀ Δ) x).symm

private theorem shiftTerm_concat (L₀ Δ : Nat) (a b : DY.Bytes) :
    concat (shiftTerm L₀ Δ a) (shiftTerm L₀ Δ b) = shiftTerm L₀ Δ (concat a b) :=
  (mapRandIdx_concat (shiftIdx L₀ Δ) a b).symm

private theorem dhNormalized_symDec_some {k iv ct pt : DY.Bytes}
    (hct : DhNormalized ct) (h : symDec k iv ct = some pt) : DhNormalized pt := by
  simp only [symDec] at h
  cases hv : ct.view? DY.SymEnc.Enc.SubF with
  | none => rw [hv] at h; cases h
  | some x =>
    rw [hv] at h
    have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    rw [hv] at hp
    rw [← hp] at hct
    change DhNormalized (symEnc x.key x.iv x.msg) at hct
    rw [dhNormalized_sym] at hct
    dsimp only at h
    split at h; · injection h with hpt; subst hpt; exact hct.2.2
    · cases h

private theorem dhNormalized_kemDecap_some {sk ct ss : DY.Bytes}
    (hct : DhNormalized ct) (h : (kemDecap sk ct : Option DY.Bytes) = some ss) : DhNormalized ss := by
  simp only [kemDecap] at h
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rw [hv] at h; cases h
  | some x =>
    rw [hv] at h; have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
    rw [hv] at hp; rw [← hp, dhNormalized_kemEncap] at hct; dsimp only at h
    cases hv2 : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rw [hv2] at h; cases h
    | some y =>
      rw [hv2] at h; dsimp only at h; split at h
      · injection h with hss; subst hss; exact dhNormalized_kemSS.mpr ⟨hct.1, hct.2⟩
      · cases h

private theorem dhNormalized_extractDhSecretKey {pk sk : DY.Bytes}
    (hpk : DhNormalized pk) (h : extractDhSecretKey pk = some sk) : DhNormalized sk := by
  unfold extractDhSecretKey at h
  cases hv : pk.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [hv] at h; cases h
  | some x =>
    rw [hv] at h; injection h with hsk; subst hsk
    have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
    rw [hv] at hp; rw [← hp] at hpk; exact dhNormalized_dhPk.mp hpk

private theorem shiftTerm_extractDhSecretKey (L₀ Δ : Nat) (pk : DY.Bytes) :
    extractDhSecretKey (shiftTerm L₀ Δ pk) = (extractDhSecretKey pk).map (shiftTerm L₀ Δ) := by
  unfold extractDhSecretKey shiftTerm; rw [mapRandIdx_view?_dhPk]
  cases pk.view? DY.DiffieHellman.DhPk.SubF <;> rfl

private theorem dhNormalized_invertKemPublicKey {pk sk : DY.Bytes}
    (hpk : DhNormalized pk) (h : DY.PQKem.invertKemPublicKey pk = some sk) : DhNormalized sk := by
  unfold DY.PQKem.invertKemPublicKey at h
  cases hv : pk.view? DY.PQKem.Pk.SubF with
  | none => rw [hv] at h; cases h
  | some x =>
    rw [hv] at h; injection h with hsk; subst hsk
    have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk
    rw [hv] at hp; rw [← hp] at hpk; exact dhNormalized_kemPk.mp hpk

private theorem shiftTerm_invertKemPublicKey (L₀ Δ : Nat) (pk : DY.Bytes) :
    DY.PQKem.invertKemPublicKey (shiftTerm L₀ Δ pk) = (DY.PQKem.invertKemPublicKey pk).map (shiftTerm L₀ Δ) := by
  unfold DY.PQKem.invertKemPublicKey shiftTerm; rw [mapRandIdx_view?_kemPk]
  cases pk.view? DY.PQKem.Pk.SubF <;> rfl

private theorem shiftTraceRel_anyPQEvent {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (pred : PQXDHEvent → Bool)
    (hmid : ∀ j e, L₀ ≤ j → j < L₀ + Δ → trN.getEventAt PQXDHEvent j = some e → pred e = false)
    (hsh : ∀ e, pred (shiftPQXDHEvent L₀ Δ e) = pred e) :
    DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent trN pred =
      DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent tr0 pred := by
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
      DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.lenN_eq]
  refine range_any_shift hr.len0_ge _ _ (fun j hj1 hj2 => ?_) (fun i _ => ?_)
  · cases hev : (trN.at? j : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rfl
    | some e => exact hmid j e.ev hj1 hj2 (by rw [DY.Trace.getEventAt_eq_1, hev])
  · have heq := hr.pqEv_eq i; rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1] at heq
    cases h0 : (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) <;>
      cases hN : (trN.at? (shiftIdx L₀ Δ i) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) <;>
      simp [h0, hN] at heq
    · rfl
    · dsimp only; rw [heq]; exact hsh _

private theorem shiftTraceRel_brokenDHB {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) : brokenDHB trN = brokenDHB tr0 :=
  shiftTraceRel_anyPQEvent hr _
    (fun j e h1 h2 hg => by rcases hr.pqEv_mid j e h1 h2 hg with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h])
    (fun e => by cases e <;> rfl)

private theorem shiftTraceRel_brokenKEMB {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) : brokenKEMB trN = brokenKEMB tr0 :=
  shiftTraceRel_anyPQEvent hr _
    (fun j e h1 h2 hg => by rcases hr.pqEv_mid j e h1 h2 hg with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h])
    (fun e => by cases e <;> rfl)

private theorem shiftTerm_aliceAgreement (L₀ Δ : Nat)
    (ikA ek ikBPk spkPk pqPk : DY.Bytes) (opkPk : Option DY.Bytes) (entropy : DY.Bytes) :
    aliceAgreement (shiftTerm L₀ Δ ikA) (shiftTerm L₀ Δ ek) (shiftTerm L₀ Δ ikBPk)
        (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ pqPk) (opkPk.map (shiftTerm L₀ Δ))
        (shiftTerm L₀ Δ entropy) =
      let r := aliceAgreement ikA ek ikBPk spkPk pqPk opkPk entropy
      (shiftTerm L₀ Δ r.1, shiftHandshakeKeys L₀ Δ r.2) := by
  unfold aliceAgreement shiftTerm
  have h1 : kemEncap (shiftTerm L₀ Δ pqPk) (shiftTerm L₀ Δ entropy) =
      (shiftTerm L₀ Δ (kemEncap pqPk entropy).1, shiftTerm L₀ Δ (kemEncap pqPk entropy).2) :=
    Prod.ext (mapRandIdx_kemEncap (shiftIdx L₀ Δ) { pk := pqPk, entropy }).symm
      (mapRandIdx_kemSS (shiftIdx L₀ Δ) { pk := pqPk, entropy }).symm
  dsimp only [shiftTerm] at h1; rw [h1]; dsimp only; congr 1
  have hopk : (Option.map (shiftTerm L₀ Δ) opkPk).map (agree · (shiftTerm L₀ Δ ek)) =
      (opkPk.map (agree · ek)).map (shiftTerm L₀ Δ) := by
    cases opkPk with | none => rfl | some o => simp only [Option.map_some, shiftTerm, mapRandIdx_agree]
  have hikm : pqxdhIkm (agree (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ ikA))
        (agree (shiftTerm L₀ Δ ikBPk) (shiftTerm L₀ Δ ek)) (agree (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ ek))
        ((Option.map (shiftTerm L₀ Δ) opkPk).map (agree · (shiftTerm L₀ Δ ek)))
        (shiftTerm L₀ Δ (kemEncap pqPk entropy).2) =
      shiftTerm L₀ Δ (pqxdhIkm (agree spkPk ikA) (agree ikBPk ek) (agree spkPk ek)
        (opkPk.map (agree · ek)) (kemEncap pqPk entropy).2) := by
    rw [hopk]; unfold shiftTerm
    rw [← mapRandIdx_agree, ← mapRandIdx_agree, ← mapRandIdx_agree, ← mapRandIdx_pqxdhIkm]
  change pqxdhKdf (pqxdhIkm (agree (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ ikA))
      (agree (shiftTerm L₀ Δ ikBPk) (shiftTerm L₀ Δ ek)) (agree (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ ek))
      ((Option.map (shiftTerm L₀ Δ) opkPk).map (agree · (shiftTerm L₀ Δ ek)))
      (shiftTerm L₀ Δ (kemEncap pqPk entropy).2)) = _
  rw [hikm, shiftTerm_pqxdhKdf]

private theorem shiftTerm_bobAgreement (L₀ Δ : Nat)
    {ikB spk pqsk ikAPk ekPk ct : DY.Bytes} {opk : Option DY.Bytes}
    (hpqsk : DhNormalized pqsk) (hct : DhNormalized ct) :
    bobAgreement (shiftTerm L₀ Δ ikB) (shiftTerm L₀ Δ spk) (shiftTerm L₀ Δ pqsk)
        (opk.map (shiftTerm L₀ Δ)) (shiftTerm L₀ Δ ikAPk) (shiftTerm L₀ Δ ekPk) (shiftTerm L₀ Δ ct) =
      (bobAgreement ikB spk pqsk opk ikAPk ekPk ct).map (shiftHandshakeKeys L₀ Δ) := by
  unfold bobAgreement
  have hdec := shiftTerm_kemDecap L₀ Δ hpqsk hct
  have hss : (errToOption (kemDecap (shiftTerm L₀ Δ pqsk) (shiftTerm L₀ Δ ct))).getD
        (kemRejKey (shiftTerm L₀ Δ pqsk) (shiftTerm L₀ Δ ct)) =
      shiftTerm L₀ Δ ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct)) := by
    unfold errToOption; rw [← hdec]
    cases (kemDecap pqsk ct : Option DY.Bytes) with
    | none => exact (mapRandIdx_kemRej (shiftIdx L₀ Δ) { sk := pqsk, cipher := ct }).symm
    | some ss => rfl
  have hopk : (opk.map (shiftTerm L₀ Δ)).map (agree (shiftTerm L₀ Δ ekPk) ·) =
      (opk.map (agree ekPk ·)).map (shiftTerm L₀ Δ) := by
    cases opk with | none => rfl | some o => simp only [Option.map_some, shiftTerm, mapRandIdx_agree]
  have hikm : pqxdhIkm (agree (shiftTerm L₀ Δ ikAPk) (shiftTerm L₀ Δ spk))
        (agree (shiftTerm L₀ Δ ekPk) (shiftTerm L₀ Δ ikB)) (agree (shiftTerm L₀ Δ ekPk) (shiftTerm L₀ Δ spk))
        ((opk.map (shiftTerm L₀ Δ)).map (agree (shiftTerm L₀ Δ ekPk) ·))
        (shiftTerm L₀ Δ ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct))) =
      shiftTerm L₀ Δ (pqxdhIkm (agree ikAPk spk) (agree ekPk ikB) (agree ekPk spk)
        (opk.map (agree ekPk ·)) ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct))) := by
    rw [hopk]; unfold shiftTerm
    rw [← mapRandIdx_agree, ← mapRandIdx_agree, ← mapRandIdx_agree, ← mapRandIdx_pqxdhIkm]
  simp only [pure, Option.map_some, hss, hikm, shiftTerm_pqxdhKdf]

private theorem sim_logSend_tr {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (ev : TREvent) (val : DY.Bytes)
    (hevd : TREventDhNorm ev) (hvd : DhNormalized val) :
    ((do logEvent ev; sendMessage val).run tr0).2.val = (tr0.append (TREvE ev)).append (NetE val) ∧
    ((do logEvent (shiftTREvent L₀ Δ ev); sendMessage (shiftTerm L₀ Δ val)).run trN).1 =
      some (trN.append (TREvE (shiftTREvent L₀ Δ ev))).length ∧
    ((do logEvent (shiftTREvent L₀ Δ ev); sendMessage (shiftTerm L₀ Δ val)).run trN).2.val =
      (trN.append (TREvE (shiftTREvent L₀ Δ ev))).append (NetE (shiftTerm L₀ Δ val)) ∧
    ShiftTraceRel L₀ Δ ((tr0.append (TREvE ev)).append (NetE val))
      ((trN.append (TREvE (shiftTREvent L₀ Δ ev))).append (NetE (shiftTerm L₀ Δ val))) :=
  let h0 := run_seq_pair (run_logEvent_eq ev tr0) (run_sendMessage_eq val _)
  let hN := run_seq_pair (run_logEvent_eq (shiftTREvent L₀ Δ ev) trN) (run_sendMessage_eq (shiftTerm L₀ Δ val) _)
  ⟨h0.2, hN.1, hN.2, shiftTraceRel_append_net (shiftTraceRel_append_trEv hr hevd) hvd⟩

private theorem sim_logSend_pq {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (ev : PQXDHEvent) (val : DY.Bytes)
    (hevd : PQXDHEventDhNorm ev) (hvd : DhNormalized val) :
    ((do logEvent ev; sendMessage val).run tr0).2.val = (tr0.append (EvE ev)).append (NetE val) ∧
    ((do logEvent (shiftPQXDHEvent L₀ Δ ev); sendMessage (shiftTerm L₀ Δ val)).run trN).1 =
      some (trN.append (EvE (shiftPQXDHEvent L₀ Δ ev))).length ∧
    ((do logEvent (shiftPQXDHEvent L₀ Δ ev); sendMessage (shiftTerm L₀ Δ val)).run trN).2.val =
      (trN.append (EvE (shiftPQXDHEvent L₀ Δ ev))).append (NetE (shiftTerm L₀ Δ val)) ∧
    ShiftTraceRel L₀ Δ ((tr0.append (EvE ev)).append (NetE val))
      ((trN.append (EvE (shiftPQXDHEvent L₀ Δ ev))).append (NetE (shiftTerm L₀ Δ val))) :=
  let h0 := run_seq_pair (run_logEvent_eq ev tr0) (run_sendMessage_eq val _)
  let hN := run_seq_pair (run_logEvent_eq (shiftPQXDHEvent L₀ Δ ev) trN) (run_sendMessage_eq (shiftTerm L₀ Δ val) _)
  ⟨h0.2, hN.1, hN.2, shiftTraceRel_append_net (shiftTraceRel_append_pqEv hr hevd) hvd⟩

/-! ## 2. Shared `decryptInMemory` / `PendingDecrypt` Forward Shift Simulation -/

@[expose] noncomputable def shiftPendingDecrypt (L₀ Δ : Nat) (p : PendingDecrypt) : PendingDecrypt :=
  { st := shiftTRState L₀ Δ p.st, msg := shiftTRSignalMsg L₀ Δ p.msg
    c := shiftRecvChain L₀ Δ p.c, c' := shiftRecvChain L₀ Δ p.c'
    ratcheted := p.ratcheted, spqr' := shiftTerm L₀ Δ p.spqr'
    pqSalt := shiftTerm L₀ Δ p.pqSalt, seed := shiftTerm L₀ Δ p.seed
    plaintext := shiftTerm L₀ Δ p.plaintext }

@[expose] def PendingDecryptDhNorm (p : PendingDecrypt) : Prop :=
  TRStateDhNorm p.st ∧ DhNormalized p.msg.wire ∧ DhNormalized p.msg.mac ∧
  DhNormalized p.msg.ratchetKey ∧ DhNormalized p.msg.ciphertext ∧ DhNormalized p.msg.pqRatchet ∧
  RecvChainDhNorm p.c ∧ RecvChainDhNorm p.c' ∧ DhNormalized p.spqr' ∧ DhNormalized p.pqSalt ∧
  DhNormalized p.seed ∧ DhNormalized p.plaintext

section SimShift

private abbrev sh (L₀ Δ : Nat) := shiftTerm L₀ Δ
private abbrev si (L₀ Δ : Nat) := shiftIdx L₀ Δ

private abbrev SimOk (L₀ Δ : Nat) (tr0 trN : ExecTrace) (s : Step) : Prop :=
  (shiftStep L₀ Δ s).PreCond trN ∧ (shiftStep L₀ Δ s).LocalOk trN ∧
  (shiftStep L₀ Δ s).ok trN = true ∧ ShiftTraceRel L₀ Δ (s.next tr0) ((shiftStep L₀ Δ s).next trN)

private theorem sim_ensureReceiverChain {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {st0 : TRState} {theirPk : DY.Bytes}
    {res : TRState × RecvChain × Bool} (hst0 : TRStateDhNorm st0) (hpk : DhNormalized theirPk)
    (hrun : ((ensureReceiverChain st0 theirPk).run tr0).1 = some res) :
    ((ensureReceiverChain (shiftTRState L₀ Δ st0) (sh L₀ Δ theirPk)).run trN).1 =
      some (shiftTRState L₀ Δ res.1, shiftRecvChain L₀ Δ res.2.1, res.2.2) ∧
    ShiftTraceRel L₀ Δ ((ensureReceiverChain st0 theirPk).run tr0).2.val
      ((ensureReceiverChain (shiftTRState L₀ Δ st0) (sh L₀ Δ theirPk)).run trN).2.val ∧
    TRStateDhNorm res.1 ∧ RecvChainDhNorm res.2.1 := by
  have hfind := shiftTerm_findRecvChain L₀ Δ (fun c hc => (hst0.2.2.2.2.2.2.2 c hc).1) hpk
  unfold ensureReceiverChain at hrun ⊢
  rw [show (shiftTRState L₀ Δ st0).recv = st0.recv.map (shiftRecvChain L₀ Δ) from rfl, ← hfind]
  cases hf : findRecvChain st0.recv theirPk with
  | some c =>
    rw [hf] at hrun; simp only [Option.map_some, DY.Traceful.run_pure, Option.some.injEq] at hrun ⊢
    subst hrun; exact ⟨rfl, hr, hst0, hst0.2.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)⟩
  | none =>
    rw [hf] at hrun; simp only [Option.map_none]
    obtain ⟨⟨st', c⟩, hdh1, hdh2, hdh_tr⟩ := run_bind_some hrun
    simp only [DY.Traceful.run_pure, Option.some.injEq] at hdh2 hdh_tr; subst hdh2
    unfold dhRatchetStep at hdh1 hdh_tr
    cases hrhs : recvHalfStep st0.toDRState theirPk with
    | none => rw [hrhs, DY.Traceful.run_failure] at hdh1; cases hdh1
    | some rc =>
      rcases rc with ⟨rk1, c0⟩; rw [hrhs] at hdh1 hdh_tr; dsimp only at hdh1 hdh_tr
      obtain ⟨dhs, hrnd1, hrnd2, hrnd_tr⟩ := run_bind_some hdh1
      have hgr0 := run_genRand_eq 32 tr0
      rw [hgr0.1] at hrnd1; injection hrnd1 with hdhs; subst hdhs; rw [hgr0.2] at hrnd2 hrnd_tr
      simp only [DY.Traceful.run_pure, Option.some.injEq] at hrnd2 hrnd_tr
      injection hrnd2 with hst_eq hc_eq; subst hst_eq; subst hc_eq
      have htr0_val : ((do let (st', c) ← dhRatchetStep st0 theirPk; pure (st', c, true)).run tr0).2.val =
          tr0.append (RndE 32) := by
        unfold dhRatchetStep
        rw [hrhs]
        dsimp only
        rw [hdh_tr, hrnd_tr]
      have hrhN : recvHalfStep (shiftTRState L₀ Δ st0).toDRState (sh L₀ Δ theirPk) =
          some (sh L₀ Δ rk1, shiftRecvChain L₀ Δ c0) := by
        change recvHalfStep (shiftDRState L₀ Δ st0.toDRState) (sh L₀ Δ theirPk) = _
        rw [← shiftTerm_recvHalfStep L₀ Δ st0.toDRState theirPk, hrhs]; rfl
      have hgrN := run_genRand_eq 32 trN; rw [← shiftTerm_rand_len hr] at hgrN
      have hcc : createChain (sh L₀ Δ rk1) (sh L₀ Δ theirPk) (sh L₀ Δ (randTerm tr0.length 32)) =
          (sh L₀ Δ (createChain rk1 theirPk (randTerm tr0.length 32)).1,
           sh L₀ Δ (createChain rk1 theirPk (randTerm tr0.length 32)).2) :=
        (mapRandIdx_createChain _ _ _ _).symm
      set stNP := shiftTRState L₀ Δ st0
      set stOut : TRState :=
        { st0 with rk := (createChain rk1 theirPk (randTerm tr0.length 32)).1, dhs := randTerm tr0.length 32,
                   cks := (createChain rk1 theirPk (randTerm tr0.length 32)).2,
                   ns := 0, pn := if st0.ns = 0 then 0 else st0.ns - 1, rIdx := st0.rIdx + 2,
                   recv := pushRecvChain st0.recv c0 }
      have hstepN : ((do let (st', c) ← dhRatchetStep stNP (sh L₀ Δ theirPk); pure (st', c, true)).run trN).1 =
            some (shiftTRState L₀ Δ stOut, shiftRecvChain L₀ Δ c0, true) ∧
          ((do let (st', c) ← dhRatchetStep stNP (sh L₀ Δ theirPk); pure (st', c, true)).run trN).2.val =
            trN.append (RndE 32) := by
        unfold dhRatchetStep; rw [hrhN]; dsimp only
        refine run_bind_pair (run_bind_pair hgrN (run_pure_eq _ (trN.append (RndE 32)))) ?_
        have hst_eq : ({ stNP with
            rk := (createChain (sh L₀ Δ rk1) (sh L₀ Δ theirPk) (sh L₀ Δ (randTerm tr0.length 32))).1,
            dhs := sh L₀ Δ (randTerm tr0.length 32),
            cks := (createChain (sh L₀ Δ rk1) (sh L₀ Δ theirPk) (sh L₀ Δ (randTerm tr0.length 32))).2,
            ns := 0, pn := if stNP.ns = 0 then 0 else stNP.ns - 1, rIdx := stNP.rIdx + 2,
            recv := pushRecvChain stNP.recv (shiftRecvChain L₀ Δ c0) } : TRState) = shiftTRState L₀ Δ stOut := by
          unfold stOut shiftTRState shiftDRState stNP; congr 1; congr 1
          · exact congrArg Prod.fst hcc
          · exact congrArg Prod.snd hcc
          · exact (shiftTerm_pushRecvChain L₀ Δ st0.recv c0).symm
        rw [hst_eq]; exact run_pure_eq _ _
      have hrk1_c0 : rk1 = (createChain st0.rk theirPk st0.dhs).1 ∧
          c0 = { ratchetKey := theirPk, chainKey := (createChain st0.rk theirPk st0.dhs).2,
                 index := 0, rIdx := st0.rIdx + 2 } := by
        unfold recvHalfStep at hrhs; split at hrhs; · cases hrhs
        · injection hrhs with h; exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
      have hcc1 := dhNormalized_createChain hst0.2.2.1 hpk hst0.2.2.2.1
      have hcc2 := dhNormalized_createChain (hrk1_c0.1 ▸ hcc1.1) hpk (dhNormalized_randTerm tr0.length 32)
      have hc0_dh : RecvChainDhNorm c0 := by rw [hrk1_c0.2]; exact ⟨hpk, hcc1.2⟩
      have hpush_dh : ∀ c ∈ pushRecvChain st0.recv c0, RecvChainDhNorm c := fun c hc =>
        (List.mem_append.mp (List.mem_of_mem_drop hc)).elim (hst0.2.2.2.2.2.2.2 c)
          (fun h2 => by simp only [List.mem_singleton] at h2; subst h2; exact hc0_dh)
      exact ⟨hstepN.1, by rw [htr0_val, hstepN.2]; exact shiftTraceRel_append_rnd hr 32,
        ⟨hst0.1, hst0.2.1, hcc2.1, dhNormalized_randTerm _ _, hcc2.2, hst0.2.2.2.2.2.1,
         hst0.2.2.2.2.2.2.1, hpush_dh⟩, hc0_dh⟩

private theorem sim_verifyMacAndDecrypt {L₀ Δ : Nat} {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed pt : DY.Bytes} {tr0 trN : ExecTrace}
    (hpq : DhNormalized pqSalt) (hseed : DhNormalized seed) (hct : DhNormalized msg.ciphertext)
    (hrun : ((verifyMacAndDecrypt st msg pqSalt seed).run tr0).1 = some pt) :
    ((verifyMacAndDecrypt (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg)
        (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).run trN).1 = some (sh L₀ Δ pt) ∧
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr0).2.val = tr0 ∧
    ((verifyMacAndDecrypt (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg)
        (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).run trN).2.val = trN ∧
    DhNormalized pt ∧ msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire := by
  obtain ⟨htr0, hmac, hdec⟩ := run_verifyMacAndDecrypt_props hrun
  have hmk : trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed) =
      { cipherKey := sh L₀ Δ (trMsgKeys pqSalt seed).cipherKey
        macKey := sh L₀ Δ (trMsgKeys pqSalt seed).macKey
        iv := sh L₀ Δ (trMsgKeys pqSalt seed).iv } := (mapRandIdx_trMsgKeys _ _ _).symm
  have hmacN : (shiftTRSignalMsg L₀ Δ msg).mac =
      computeMac (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).macKey
        (shiftTRState L₀ Δ st).peerIk (shiftTRState L₀ Δ st).myIk (shiftTRSignalMsg L₀ Δ msg).wire := by
    dsimp only [shiftTRSignalMsg, shiftTRState, shiftDRState]
    rw [hmac, hmk]
    exact mapRandIdx_computeMac _ _ _ _ _
  have hmk_dh := dhNormalized_trMsgKeys hpq hseed
  have hdecN : (symDec (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).cipherKey
      (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).iv (shiftTRSignalMsg L₀ Δ msg).ciphertext : Option DY.Bytes) =
      some (sh L₀ Δ pt) := by
    dsimp only [shiftTRSignalMsg]; rw [hmk]; dsimp only
    rw [← shiftTerm_symDec L₀ Δ hmk_dh.1 hmk_dh.2.2 hct, hdec]; rfl
  unfold verifyMacAndDecrypt
  have hres := run_bind_pair (f := fun _ => (liftM (symDec
      (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).cipherKey
      (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).iv (shiftTRSignalMsg L₀ Δ msg).ciphertext) : Traceful DY.Bytes))
    (run_guard_of hmacN trN) (by
      dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
      rw [DY.Traceful.run_mk]
      exact ⟨hdecN, rfl⟩)
  exact ⟨hres.1, htr0, hres.2, dhNormalized_symDec_some hct hdec, hmac⟩

private theorem sim_decryptInMemory {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {st0 : TRState} {msg : TRSignalMsg}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {p : PendingDecrypt} (hst0 : TRStateDhNorm st0)
    (hmsg : DhNormalized msg.wire ∧ DhNormalized msg.mac ∧ DhNormalized msg.ratchetKey ∧
      DhNormalized msg.ciphertext ∧ DhNormalized msg.pqRatchet)
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).1 = some p) :
    ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg)
        (si L₀ Δ pqIdx) spqrMsgIdx).run trN).1 = some (shiftPendingDecrypt L₀ Δ p) ∧
    ShiftTraceRel L₀ Δ ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val
      ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg)
        (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val ∧
    PendingDecryptDhNorm p ∧ ∃ mk sIk rIk w, msg.mac = computeMac mk sIk rIk w := by
  unfold decryptInMemory at hrun ⊢
  obtain ⟨⟨st, c, ratcheted⟩, h1, h2, htr1⟩ := run_bind_some hrun
  have ⟨h1_N, hr1, hst1, hc1⟩ := sim_ensureReceiverChain hr hst0 hmsg.2.2.1 h1
  set tr01 := ((ensureReceiverChain st0 msg.ratchetKey).run tr0).2.val
  set trN1 := ((ensureReceiverChain (shiftTRState L₀ Δ st0) (sh L₀ Δ msg.ratchetKey)).run trN).2.val
  dsimp only at h2 htr1
  cases hcmk : consumeMessageKey c msg.counter with
  | none => rw [hcmk, DY.Traceful.run_failure] at h2; cases h2
  | some sc =>
    rcases sc with ⟨seed, c'⟩; rw [hcmk] at h2 htr1; dsimp only at h2 htr1
    cases hspqr : spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hspqr, DY.Traceful.run_failure] at h2; cases h2
    | some sk =>
      rcases sk with ⟨spqr', key⟩; rw [hspqr] at h2 htr1; dsimp only at h2 htr1
      obtain ⟨_, _, h2, htr2⟩ := run_bind_some h2; rw [(run_sendMessage_eq key tr01).2] at h2 htr2
      have htr1 := htr1.trans htr2
      sl_bind pqSalt hpq h2 htr1 run_receiveMessage_some
      obtain ⟨pt, h7, h8, htr4⟩ := run_bind_some h2
      simp only [DY.Traceful.run_pure, Option.some.injEq] at h8 htr4; subst h8
      have hspqr_dh := dhNormalized_spqrRecv hst1.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      have hr2 := shiftTraceRel_append_net hr1 hspqr_dh.2
      have hpq_dh : DhNormalized pqSalt := hr2.net_dh pqIdx pqSalt hpq.1
      have hseed_c' : DhNormalized seed ∧ RecvChainDhNorm c' := by
        unfold consumeMessageKey at hcmk
        split at hcmk; cases hcmk; split at hcmk; cases hcmk; split at hcmk; cases hcmk
        injection hcmk with hsc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsc
        have hck := dhNormalized_kdfCk (dhNormalized_chainKeyAt hc1.2 (msg.counter.toNat - c.index.toNat))
        exact ⟨hck.2, ⟨hc1.1, hck.1⟩⟩
      have ⟨hv1, hv20, hv2N, hpt_dh, hmac_eq⟩ :=
        sim_verifyMacAndDecrypt (L₀ := L₀) (Δ := Δ) (trN := trN1.append (NetE (sh L₀ Δ key)))
          hpq_dh hseed_c'.1 hmsg.2.2.2.1 h7
      have hcmkN : consumeMessageKey (shiftRecvChain L₀ Δ c) msg.counter =
          some (sh L₀ Δ seed, shiftRecvChain L₀ Δ c') := by
        rw [← shiftTerm_consumeMessageKey, hcmk]
        rfl
      have hspqrN : spqrRecv (shiftTRState L₀ Δ st).spqr (shiftTRSignalMsg L₀ Δ msg).pqRatchet spqrMsgIdx =
          some (sh L₀ Δ spqr', sh L₀ Δ key) := by
        dsimp only [shiftTRState, shiftTRSignalMsg]
        have h := mapRandIdx_spqrRecv (si L₀ Δ) st.spqr msg.pqRatchet spqrMsgIdx
        change spqrRecv (sh L₀ Δ st.spqr) (sh L₀ Δ msg.pqRatchet) spqrMsgIdx = _
        unfold sh shiftTerm; rw [← h, hspqr]; rfl
      have hN_full :
          ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).1 =
            some (shiftPendingDecrypt L₀ Δ { st, msg, c, c', ratcheted, spqr', pqSalt, seed, plaintext := pt }) ∧
          ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val =
            trN1.append (NetE (sh L₀ Δ key)) := by
        unfold decryptInMemory; refine run_bind_pair ⟨h1_N, rfl⟩ ?_
        dsimp only [shiftTRSignalMsg] at hcmkN hspqrN ⊢
        rw [hcmkN]
        dsimp only
        rw [hspqrN]
        dsimp only
        exact run_bind_pair (run_sendMessage_eq (sh L₀ Δ key) trN1)
          (run_bind_pair (run_receiveMessage_of (by rw [hr2.net_eq pqIdx, hpq.1]; rfl))
            (run_bind_pair ⟨hv1, hv2N⟩ (run_pure_eq _ _)))
      have htr0_eq : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val = tr01.append (NetE key) := by
        unfold decryptInMemory; rw [htr1, htr4]; exact hv20
      unfold decryptInMemory at htr0_eq hN_full
      exact ⟨hN_full.1, by rw [htr0_eq, hN_full.2]; exact hr2,
        ⟨hst1, hmsg.1, hmsg.2.1, hmsg.2.2.1, hmsg.2.2.2.1, hmsg.2.2.2.2, hc1, hseed_c'.2,
         hspqr_dh.1, hpq_dh, hseed_c'.1, hpt_dh⟩, ⟨_, _, _, _, hmac_eq⟩⟩

private theorem sim_pendingLogRatchet {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (me : Participant) {p : PendingDecrypt} (hp : PendingDecryptDhNorm p) :
    ((p.logRatchet me).run tr0).1 = some () ∧
    (((shiftPendingDecrypt L₀ Δ p).logRatchet me).run trN).1 = some () ∧
    ShiftTraceRel L₀ Δ ((p.logRatchet me).run tr0).2.val
      (((shiftPendingDecrypt L₀ Δ p).logRatchet me).run trN).2.val := by
  unfold PendingDecrypt.logRatchet; dsimp only [shiftPendingDecrypt]
  by_cases hrat : p.ratcheted = true
  · simp only [hrat, ↓reduceIte]
    set ev1 := TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (dhPk p.st.dhs)
    set ev2 := TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2)
    have h0 := run_seq_pair (run_logEvent_eq ev1 tr0) (run_logEvent_eq ev2 _)
    have hev1 : shiftTREvent L₀ Δ ev1 =
        .DHRatchet me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
          (dhPk (shiftTRState L₀ Δ p.st).dhs) := by
      simp [ev1, shiftTREvent, shiftTRState, shiftDRState, shiftTRSignalMsg, shiftTerm_dhPk]
    have hev2 : shiftTREvent L₀ Δ ev2 =
        .HonestDH ((shiftTRState L₀ Δ p.st).sessionInfo me) (shiftTRState L₀ Δ p.st).dhs
          ((shiftTRState L₀ Δ p.st).rIdx - 2) := by
      dsimp only [ev2, shiftTREvent]; rw [shiftTRState_sessionInfo]; rfl
    have hN := run_seq_pair (run_logEvent_eq (shiftTREvent L₀ Δ ev1) trN)
      (run_logEvent_eq (shiftTREvent L₀ Δ ev2) _)
    rw [hev1, hev2] at hN
    have hr2 := shiftTraceRel_append_trEv
      (shiftTraceRel_append_trEv hr (ev := ev1) ⟨hp.2.2.2.1, dhNormalized_dhPk.mpr hp.1.2.2.2.1⟩)
      (ev := ev2) ⟨hp.1.2.2.2.2.2.1, hp.1.2.2.2.1⟩
    rw [hev1, hev2] at hr2; exact ⟨h0.1, hN.1, by rw [h0.2, hN.2]; exact hr2⟩
  · have hrf : p.ratcheted = false := Bool.eq_false_iff.mpr hrat
    simp only [hrf, Bool.false_eq_true, ↓reduceIte, DY.Traceful.run_pure]
    exact ⟨trivial, trivial, hr⟩

private theorem sim_logSkippedKeys {L₀ Δ : Nat} (s : SessionInfo) (pk : DY.Bytes) (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr0 trN : ExecTrace),
      ShiftTraceRel L₀ Δ tr0 trN → DhNormalized s.sid → DhNormalized pk → DhNormalized ck →
      ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr0).1 = some () ∧
      ((logSkippedKeys (shiftSessionInfo L₀ Δ s) (sh L₀ Δ pk) rIdx (si L₀ Δ srcIdx)
          (sh L₀ Δ ck) n k).run trN).1 = some () ∧
      ShiftTraceRel L₀ Δ ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr0).2.val
        ((logSkippedKeys (shiftSessionInfo L₀ Δ s) (sh L₀ Δ pk) rIdx (si L₀ Δ srcIdx)
          (sh L₀ Δ ck) n k).run trN).2.val
  | 0, _, _, tr0, trN, hr, _, _, _ => by
    simp only [logSkippedKeys, DY.Traceful.run_pure]
    exact ⟨trivial, trivial, hr⟩
  | k + 1, ck, n, tr0, trN, hr, hs, hpk, hck => by
    simp only [logSkippedKeys]; have hkc := dhNormalized_kdfCk hck
    have hpck : kdfCk (sh L₀ Δ ck) = (sh L₀ Δ (kdfCk ck).1, sh L₀ Δ (kdfCk ck).2) := (mapRandIdx_kdfCk _ _).symm
    set ev0 := TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx
    have hev : shiftTREvent L₀ Δ ev0 =
        .SkippedKeyStored (shiftSessionInfo L₀ Δ s) (sh L₀ Δ pk) n (kdfCk (sh L₀ Δ ck)).2 rIdx (si L₀ Δ srcIdx) := by
      dsimp only [ev0, shiftTREvent]; rw [hpck]
    have hr1 := shiftTraceRel_append_trEv hr (ev := ev0) ⟨hs, hpk, hkc.2⟩; rw [hev] at hr1
    have ⟨ih1, ih2, ih3⟩ := sim_logSkippedKeys s pk rIdx srcIdx k (kdfCk ck).1 (n + 1) _ _ hr1 hs hpk hkc.1
    have hpck1 : (kdfCk (sh L₀ Δ ck)).1 = sh L₀ Δ (kdfCk ck).1 := congrArg Prod.fst hpck
    rw [← hpck1] at ih2 ih3
    have h0 := run_seq_pair (run_logEvent_eq ev0 tr0) ⟨ih1, rfl⟩
    have hN := run_seq_pair (run_logEvent_eq (shiftTREvent L₀ Δ ev0) trN) (by rw [hev]; exact ⟨ih2, rfl⟩)
    rw [hev] at hN; exact ⟨h0.1, hN.1, by rw [h0.2, hN.2]; exact ih3⟩

private theorem sim_pendingCommit {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (me : Participant)
    (parentStateIdx : Option Nat) {p : PendingDecrypt} (hp : PendingDecryptDhNorm p) :
    ∃ idx0 : Nat,
      ((p.commit me parentStateIdx).run tr0).1 = some idx0 ∧
      (((shiftPendingDecrypt L₀ Δ p).commit me (parentStateIdx.map (si L₀ Δ))).run trN).1 = some (si L₀ Δ idx0) ∧
      ShiftTraceRel L₀ Δ ((p.commit me parentStateIdx).run tr0).2.val
        (((shiftPendingDecrypt L₀ Δ p).commit me (parentStateIdx.map (si L₀ Δ))).run trN).2.val := by
  let pN := shiftPendingDecrypt L₀ Δ p
  let body (q : PendingDecrypt) (lin : Nat) : Traceful Nat := do
    logSkippedKeys (q.st.sessionInfo me) q.msg.ratchetKey q.c.rIdx lin q.c.chainKey
      q.c.index (q.msg.counter.toNat - q.c.index.toNat)
    logEvent (TREvent.Received me q.st.peer q.msg.ratchetKey q.msg.counter q.plaintext)
    logMessageKeyAndStore me (q.st.sessionInfo me) .receiver q.seed q.pqSalt q.msg.counter q.c.rIdx
      lin { q.st with recv := setRecvChain q.st.recv q.c', spqr := q.spqr' }
  have htail : ∀ (lin : Nat), ∃ idx0 : Nat,
      ((body p lin).run tr0).1 = some idx0 ∧
      ((body pN (si L₀ Δ lin)).run trN).1 = some (si L₀ Δ idx0) ∧
      ShiftTraceRel L₀ Δ ((body p lin).run tr0).2.val ((body pN (si L₀ Δ lin)).run trN).2.val := by
    intro lin
    have ⟨hsk1, hsk2, hr1⟩ := sim_logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx
      lin (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index tr0 trN hr
      hp.1.2.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2.2.1.2
    set tr01 := ((logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lin p.c.chainKey
      p.c.index (p.msg.counter.toNat - p.c.index.toNat)).run tr0).2.val
    set trN1 := ((logSkippedKeys (shiftSessionInfo L₀ Δ (p.st.sessionInfo me)) (sh L₀ Δ p.msg.ratchetKey)
      p.c.rIdx (si L₀ Δ lin) (sh L₀ Δ p.c.chainKey) p.c.index (p.msg.counter.toNat - p.c.index.toNat)).run trN).2.val
    set evR := TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext
    set evM := TREvent.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lin
    have hr3 := shiftTraceRel_append_trEv
      (shiftTraceRel_append_trEv hr1 (ev := evR) ⟨hp.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩)
      (ev := evM) ⟨hp.1.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩
    let stNext : TRState := { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }
    have hstNext_shift : shiftTRState L₀ Δ stNext =
        { pN.st with recv := setRecvChain pN.st.recv pN.c', spqr := pN.spqr' } := by
      unfold stNext pN shiftPendingDecrypt shiftTRState shiftDRState; dsimp only; congr 1; congr 1
      exact shiftTerm_setRecvChain L₀ Δ (fun c hc => (hp.1.2.2.2.2.2.2.2 c hc).1) hp.2.2.2.2.2.2.2.1.1
    have hstNext_dh : TRStateDhNorm stNext :=
      ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2.1,
       hp.2.2.2.2.2.2.2.2.1, fun c hc => by
         obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc; split
         · exact hp.2.2.2.2.2.2.2.1
         · exact hp.1.2.2.2.2.2.2.2 c0 hc0⟩
    have hr4 := shiftTraceRel_append_trSt hr3 (ls := ⟨me, stNext⟩) hstNext_dh
    have h0 := run_seq_pair ⟨hsk1, rfl⟩ (run_seq_pair (run_logEvent_eq evR tr01)
      (run_seq_pair (run_logEvent_eq evM _) (run_storeLocalState_eq me stNext _)))
    have hN_lm : ((logMessageKeyAndStore me (pN.st.sessionInfo me) .receiver pN.seed pN.pqSalt
          pN.msg.counter pN.c.rIdx (si L₀ Δ lin) (shiftTRState L₀ Δ stNext)).run
          (trN1.append (TREvE (shiftTREvent L₀ Δ evR)))).1 =
        some ((trN1.append (TREvE (shiftTREvent L₀ Δ evR))).append (TREvE (shiftTREvent L₀ Δ evM))).length ∧
      ((logMessageKeyAndStore me (pN.st.sessionInfo me) .receiver pN.seed pN.pqSalt
          pN.msg.counter pN.c.rIdx (si L₀ Δ lin) (shiftTRState L₀ Δ stNext)).run
          (trN1.append (TREvE (shiftTREvent L₀ Δ evR)))).2.val =
        ((trN1.append (TREvE (shiftTREvent L₀ Δ evR))).append (TREvE (shiftTREvent L₀ Δ evM))).append
          (TRStE me (shiftTRState L₀ Δ stNext)) := by
      unfold logMessageKeyAndStore
      dsimp only [pN, shiftPendingDecrypt]
      rw [shiftTRState_sessionInfo]
      exact run_seq_pair (run_logEvent_eq (shiftTREvent L₀ Δ evM) _)
        (run_storeLocalState_eq me (shiftTRState L₀ Δ stNext) _)
    have hskN : ((logSkippedKeys (pN.st.sessionInfo me) pN.msg.ratchetKey pN.c.rIdx (si L₀ Δ lin)
          pN.c.chainKey pN.c.index (pN.msg.counter.toNat - pN.c.index.toNat)).run trN).1 = some () ∧
        ((logSkippedKeys (pN.st.sessionInfo me) pN.msg.ratchetKey pN.c.rIdx (si L₀ Δ lin)
          pN.c.chainKey pN.c.index (pN.msg.counter.toNat - pN.c.index.toNat)).run trN).2.val = trN1 := by
      dsimp only [pN, shiftPendingDecrypt]; rw [shiftTRState_sessionInfo]; exact ⟨hsk2, rfl⟩
    have hN := run_seq_pair hskN (run_seq_pair (run_logEvent_eq (shiftTREvent L₀ Δ evR) trN1) hN_lm)
    refine ⟨((tr01.append (TREvE evR)).append (TREvE evM)).length, h0.1, ?_, ?_⟩
    · dsimp only [body, si]
      rw [← hstNext_shift, shiftIdx_of_ge hr3.len0_ge, ← hr3.lenN_eq]
      exact hN.1
    · have hN2 : ((body pN (si L₀ Δ lin)).run trN).2.val =
          ((trN1.append (TREvE (shiftTREvent L₀ Δ evR))).append (TREvE (shiftTREvent L₀ Δ evM))).append
            (TRStE me (shiftTRState L₀ Δ stNext)) := by
        dsimp only [body]
        rw [← hstNext_shift]
        exact hN.2
      rw [hN2]; dsimp only [body]; unfold logMessageKeyAndStore; rw [h0.2]; exact hr4
  unfold PendingDecrypt.commit; cases parentStateIdx with
  | some idx => exact htail idx
  | none =>
    dsimp only [Option.map_none]
    have hlin : trN.length + (p.msg.counter.toNat - p.c.index.toNat) + 2 =
        si L₀ Δ (tr0.length + (p.msg.counter.toNat - p.c.index.toNat) + 2) := by
      dsimp only [si]; rw [hr.lenN_eq, shiftIdx_of_ge (by have := hr.len0_ge; omega)]; omega
    obtain ⟨idx0, h1, h2, h3⟩ := htail (tr0.length + (p.msg.counter.toNat - p.c.index.toNat) + 2)
    have h0 := run_bind_pair (f := fun l => body p (l + (p.msg.counter.toNat - p.c.index.toNat) + 2))
      (run_traceLength_eq tr0) ⟨h1, rfl⟩
    have hN := run_bind_pair (f := fun l => body pN (l + (pN.msg.counter.toNat - pN.c.index.toNat) + 2))
      (run_traceLength_eq trN) (by
        change ((body pN (trN.length + (p.msg.counter.toNat - p.c.index.toNat) + 2)).run trN).1 = _ ∧ _
        rw [hlin]; exact ⟨h2, rfl⟩)
    refine ⟨idx0, h0.1, hN.1, ?_⟩
    rw [h0.2, hN.2]
    dsimp only [pN, shiftPendingDecrypt, shiftTRSignalMsg, shiftRecvChain]
    rw [hlin]
    exact h3

/-! ## 3. Per-Step Forward Simulation Across All 17 Shiftable Steps -/

private theorem step_network_preCond (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).PreCond tr ↔ msg.AttackerKnows tr := by
  unfold Step.PreCond Step.toInput; rw [stepIn_preCond_eq DY.Network.reachability msg tr]

private theorem step_network_next (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (NetE msg) := by
  unfold Step.next Step.toInput
  rw [stepIn_next_eq DY.Network.reachability msg tr]
  exact (run_sendMessage_eq msg tr).2

private theorem step_network_ok (msg : DY.Bytes) (tr : ExecTrace) : (Step.network msg).ok tr = true := by
  unfold Step.ok Step.toInput
  exact stepIn_ok_of_some DY.Network.reachability (run_sendMessage_eq msg tr).1

private theorem sim_network {L₀ Δ : Nat} {tr0 trN : ExecTrace} {msg : DY.Bytes}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hpre : (Step.network msg).PreCond tr0) :
    SimOk L₀ Δ tr0 trN (.network msg) := by
  rw [step_network_preCond] at hpre
  have hdh := dhNormalized_of_attackerKnows (fun b hb => let ⟨i, hi⟩ := hr.base_knows b hb; hr.net_dh i b hi) hpre
  exact ⟨by unfold shiftStep; rw [step_network_preCond]; exact shiftTerm_attackerKnows hr hpre,
    trivial, step_network_ok _ _,
    by
      unfold shiftStep
      rw [step_network_next, step_network_next]
      exact shiftTraceRel_append_net hr hdh⟩

private theorem sim_aliceStart {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.aliceStart a b idStateIdx regIdxB h).ok tr0 = true) :
    SimOk L₀ Δ tr0 trN (.aliceStart a b idStateIdx regIdxB h) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.Composed.aliceStart.reachability hok
  have hnext0_eq : (Step.aliceStart a b idStateIdx regIdxB h).next tr0 = ((aliceStart a b idStateIdx regIdxB h).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr0
  have hnextN_eq : (shiftStep L₀ Δ (.aliceStart a b idStateIdx regIdxB h)).next trN =
      ((aliceStart a b (si L₀ Δ idStateIdx) (si L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability _ trN
  dsimp only [DY.Libsignal.Composed.aliceStart.reachability] at hrun; unfold aliceStart at hrun
  obtain ⟨o, hhs1, hhs2, hhs_tr⟩ := run_bind_some hrun; unfold aliceHandshake at hhs1
  obtain ⟨ikA, hk1, hk2, htrA⟩ := run_bind_some hhs1
  have hStA := run_getKey_some hk1
  rw [hStA.2] at hk2 htrA
  sl_bind ⟨ikB, vkB⟩ hIdB hk2 htrA run_lookupIdentity_some
  sl_bind spk hspk hk2 htrA run_receiveMessage_some
  sl_bind spkSig hspkSig hk2 htrA run_receiveMessage_some
  sl_bind pqpk hpqpk hk2 htrA run_receiveMessage_some
  sl_bind pqpkSig hpqpkSig hk2 htrA run_receiveMessage_some
  sl_bind _ hverSpk hk2 htrA run_guard_some
  sl_bind _ hverPq hk2 htrA run_guard_some
  let tailA (opk : Option DY.Bytes) : Traceful AliceHandshakeOut := do
    let ek ← genRand 32; guard (!DY.X25519.x25519LowOrder spk)
    guard (opk.all fun o => !DY.X25519.x25519LowOrder o); let entropy ← genRand 32
    let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
    pure { ikA := dhPk ikA, ikB, spk, pqpk, opk, ek := dhPk ek, ct, keys }
  obtain ⟨opk, hopk_spec, hop2, hop_tr⟩ : ∃ opk : Option DY.Bytes,
      ((∀ i, h.opk = some i → ∃ o', opk = some o' ∧ tr0.getMessageSentAt i = some o') ∧
       (h.opk = none → opk = none) ∧ (∀ o', opk = some o' → DhNormalized o')) ∧
      ((tailA opk).run tr0).1 = some o ∧
      ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val = ((tailA opk).run tr0).2.val := by
    cases hop : h.opk with
    | none =>
      simp only [hop] at hk2; rw [run_pure_bind] at hk2
      refine ⟨none, ⟨(fun _ hi => by cases hi), (fun _ => rfl), (fun _ ho => by cases ho)⟩, hk2, ?_⟩
      unfold aliceHandshake; rw [htrA]; simp only [hop]; rw [run_pure_bind]
    | some i =>
      simp only [hop] at hk2; obtain ⟨o', ho1, ho2, ho_tr⟩ := run_bind_some hk2
      obtain ⟨ho_net, ho_t⟩ := run_receiveMessage_some ho1; rw [ho_t, run_pure_bind] at ho2
      refine ⟨some o', ⟨(fun _ hi => by injection hi with hi; subst hi; exact ⟨o', rfl, ho_net⟩),
        (fun hi => by cases hi), (fun _ ho => by injection ho with ho; subst ho; exact hr.net_dh i o' ho_net)⟩, ho2, ?_⟩
      unfold aliceHandshake; rw [htrA]; simp only [hop]; rw [ho_tr, ho_t, run_pure_bind]
  dsimp only [tailA] at hop2 hop_tr
  obtain ⟨ek, hek1, hek2, hek_tr⟩ := run_bind_some hop2
  have ⟨hek_v, hek_t⟩ := run_genRand_eq 32 tr0
  rw [hek_v] at hek1; injection hek1 with hek_eq; subst hek_eq; rw [hek_t] at hek2 hek_tr
  sl_bind _ hloSpk hek2 hek_tr run_guard_some; sl_bind _ hloOpk hek2 hek_tr run_guard_some
  obtain ⟨entropy, hent1, hent2, hent_tr⟩ := run_bind_some hek2
  have ⟨hent_v, hent_t⟩ := run_genRand_eq 32 (tr0.append (RndE 32))
  rw [hent_v] at hent1; injection hent1 with hent_eq; subst hent_eq; rw [hent_t] at hent2 hent_tr
  simp only [DY.Traceful.run_pure, Option.some.injEq] at hent2 hent_tr; subst hent2
  have htr0_hs : ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val = (tr0.append (RndE 32)).append (RndE 32) := by
    rw [hop_tr, hek_tr, hent_tr]
  rw [htr0_hs] at hhs2 hhs_tr
  set tr01 := tr0.append (RndE 32); set tr02 := tr01.append (RndE 32)
  obtain ⟨dhsA, hdhs1, hdhs2, hdhs_tr⟩ := run_bind_some hhs2
  have ⟨hdhs_v, hdhs_t⟩ := run_genRand_eq 32 tr02
  rw [hdhs_v] at hdhs1; injection hdhs1 with hdhs_eq; subst hdhs_eq; rw [hdhs_t] at hdhs2 hdhs_tr
  set o_val : AliceHandshakeOut :=
    let ag := aliceAgreement ikA (randTerm tr0.length 32) ikB spk pqpk opk (randTerm tr01.length 32)
    { ikA := dhPk ikA, ikB, spk, pqpk, opk, ek := dhPk (randTerm tr0.length 32), ct := ag.1, keys := ag.2 }
  set stA := initAliceState b (serializedIk o_val.ikA) (serializedIk o_val.ikB)
    (randTerm tr02.length 32) o_val.spk o_val.keys.rk o_val.keys.ck o_val.keys.pqr
  set tr03 := tr02.append (RndE 32)
  set tr04 := tr03.append (NetE o_val.ek)
  set tr05 := tr04.append (NetE o_val.ct)
  set evAD := PQXDHEvent.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys
  set evIS := TREvent.InitSession a b (dhPk (randTerm tr02.length 32)) o_val.spk
  set evHS := ComposedEvent.HandshakeSession (stA.sessionInfo a) tr05.length
  have htr0_end : ((aliceStart a b idStateIdx regIdxB h).run tr0).2.val =
      ((((tr05.append (EvE evAD)).append (TREvE evIS)).append (CEvE evHS)).append (TRStE a stA)) := by
    unfold aliceStart; rw [hhs_tr, hdhs_tr]
    exact (run_seq_pair (run_sendMessage_eq o_val.ek tr03) (run_seq_pair (run_sendMessage_eq o_val.ct tr04)
      (run_bind_pair (run_traceLength_eq tr05) (run_seq_pair (run_logEvent_eq evAD tr05)
        (run_seq_pair (run_logEvent_eq evIS _) (run_seq_pair (run_logEvent_eq evHS _) (run_storeLocalState_eq a stA _))))))).2
  obtain ⟨hon, hIdB_ev⟩ := hIdB.1
  have hikA_dh := hr.pqSt_dh idStateIdx _ hStA.1; have hIdB_dh := hr.pqEv_dh regIdxB _ hIdB_ev
  have hspk_dh := hr.net_dh h.spk _ hspk.1; have hpqpk_dh := hr.net_dh h.pqpk _ hpqpk.1
  have ho_ct_dh : DhNormalized o_val.ct := dhNormalized_kemEncap.mpr ⟨hpqpk_dh, dhNormalized_randTerm _ _⟩
  have ho_keys_dh : HandshakeKeysDhNorm o_val.keys :=
    dhNormalized_pqxdhKdf (dhNormalized_pqxdhIkm (dhNormalized_agree hspk_dh hikA_dh)
      (dhNormalized_agree hIdB_dh.1 (dhNormalized_randTerm _ _)) (dhNormalized_agree hspk_dh (dhNormalized_randTerm _ _))
      (fun d hd => by obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hd; exact dhNormalized_agree (hopk_spec.2.2 o' ho') (dhNormalized_randTerm _ _))
      (dhNormalized_kemSS.mpr ⟨hpqpk_dh, dhNormalized_randTerm _ _⟩))
  have hstA_dh : TRStateDhNorm stA := by
    have hcc := dhNormalized_createChain ho_keys_dh.1 hspk_dh (dhNormalized_randTerm tr02.length 32)
    dsimp only [TRStateDhNorm, stA, initAliceState, TRState.toDRState, o_val]
    exact ⟨dhNormalized_serializedIk (dhNormalized_dhPk.mpr hikA_dh), dhNormalized_serializedIk hIdB_dh.1,
      hcc.1, dhNormalized_randTerm _ _, hcc.2, dhNormalized_concat.mpr ⟨dhNormalized_dhPk.mpr (dhNormalized_randTerm _ _), ho_keys_dh.1⟩,
      ShiftLiftCore.dhNormalized_spqrInit.mpr ⟨ho_keys_dh.2.2, ShiftLiftCore.dhNormalized_lit _⟩,
      fun c hc => by
        simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨hspk_dh, ho_keys_dh.2.1⟩⟩
  have hr1 := shiftTraceRel_append_rnd hr 32; have hr2 := shiftTraceRel_append_rnd hr1 32
  have hr5 := shiftTraceRel_append_net (shiftTraceRel_append_net (shiftTraceRel_append_rnd hr2 32)
    (dhNormalized_dhPk.mpr (dhNormalized_randTerm tr0.length 32))) ho_ct_dh
  have hr9 := shiftTraceRel_append_trSt (shiftTraceRel_append_cEv (shiftTraceRel_append_trEv
    (shiftTraceRel_append_pqEv hr5 (ev := evAD) ⟨dhNormalized_dhPk.mpr hikA_dh, hIdB_dh.1, hspk_dh, hpqpk_dh,
      hopk_spec.2.2, dhNormalized_dhPk.mpr (dhNormalized_randTerm _ _), ho_ct_dh, ho_keys_dh⟩)
    (ev := evIS) ⟨dhNormalized_dhPk.mpr (dhNormalized_randTerm _ _), hspk_dh⟩) (ev := evHS) hstA_dh.2.2.2.2.2.1)
    (ls := ⟨a, stA⟩) hstA_dh
  set trN1 := trN.append (RndE 32)
  set trN2 := trN1.append (RndE 32)
  set trN3 := trN2.append (RndE 32)
  set oN_val : AliceHandshakeOut :=
    { ikA := sh L₀ Δ o_val.ikA, ikB := sh L₀ Δ o_val.ikB, spk := sh L₀ Δ o_val.spk, pqpk := sh L₀ Δ o_val.pqpk,
      opk := o_val.opk.map (sh L₀ Δ), ek := sh L₀ Δ o_val.ek, ct := sh L₀ Δ o_val.ct,
      keys := shiftHandshakeKeys L₀ Δ o_val.keys }
  have hhsN : ((aliceHandshake a b (si L₀ Δ idStateIdx) (si L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)).run trN).1 = some oN_val ∧
      ((aliceHandshake a b (si L₀ Δ idStateIdx) (si L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)).run trN).2.val = trN2 := by
    unfold aliceHandshake
    have hverSpkN : DY.Signature.verify (sh L₀ Δ vkB) (encodeEC (sh L₀ Δ spk)) (sh L₀ Δ spkSig) = true := by
      rw [show encodeEC (sh L₀ Δ spk) = sh L₀ Δ (encodeEC spk) from (mapRandIdx_encodeEC _ _).symm,
        shiftTerm_verify L₀ Δ hIdB_dh.2 (dhNormalized_encodeEC hspk_dh) (hr.net_dh h.spkSig _ hspkSig.1)]
      exact hverSpk.1
    have hverPqN : DY.Signature.verify (sh L₀ Δ vkB) (encodeKEM (sh L₀ Δ pqpk)) (sh L₀ Δ pqpkSig) = true := by
      rw [show encodeKEM (sh L₀ Δ pqpk) = sh L₀ Δ (encodeKEM pqpk) from (mapRandIdx_encodeKEM _ _).symm,
        shiftTerm_verify L₀ Δ hIdB_dh.2 (dhNormalized_encodeKEM hpqpk_dh) (hr.net_dh h.pqpkSig _ hpqpkSig.1)]
      exact hverPq.1
    have hloSpkN : (!DY.X25519.x25519LowOrder (sh L₀ Δ spk)) = true := by
      unfold sh shiftTerm
      rw [mapRandIdx_x25519LowOrder]
      exact hloSpk.1
    have hloOpkN : ((opk.map (sh L₀ Δ)).all fun o => !DY.X25519.x25519LowOrder o) = true := by
      cases opk with | none => rfl | some o' =>
        simp only [Option.map_some, Option.all_some] at hloOpk ⊢
        unfold sh shiftTerm
        rw [mapRandIdx_x25519LowOrder]
        exact hloOpk.1
    have hgr1 := run_genRand_eq 32 trN; rw [← shiftTerm_rand_len hr] at hgr1
    have hgr2 := run_genRand_eq 32 trN1; rw [← shiftTerm_rand_len hr1] at hgr2
    let tailAN : Traceful AliceHandshakeOut := do
      let ek ← genRand 32; guard (!DY.X25519.x25519LowOrder (sh L₀ Δ spk))
      guard ((opk.map (sh L₀ Δ)).all fun o => !DY.X25519.x25519LowOrder o)
      let entropy ← genRand 32
      let (ct, keys) := aliceAgreement (sh L₀ Δ ikA) ek (sh L₀ Δ ikB) (sh L₀ Δ spk) (sh L₀ Δ pqpk) (opk.map (sh L₀ Δ)) entropy
      pure { ikA := dhPk (sh L₀ Δ ikA), ikB := sh L₀ Δ ikB, spk := sh L₀ Δ spk, pqpk := sh L₀ Δ pqpk,
             opk := opk.map (sh L₀ Δ), ek := dhPk ek, ct, keys }
    have htail_hs : (tailAN.run trN).1 = some oN_val ∧ (tailAN.run trN).2.val = trN2 := by
      refine run_bind_pair hgr1 (run_bind_pair (run_guard_of hloSpkN _) (run_bind_pair (run_guard_of hloOpkN _) (run_bind_pair hgr2 ?_)))
      rw [shiftTerm_aliceAgreement]
      dsimp only
      rw [shiftTerm_dhPk, shiftTerm_dhPk]
      exact run_pure_eq oN_val trN2
    dsimp only [shiftBundleHandles]
    refine run_bind_pair (run_getKey_of (sk := sh L₀ Δ ikA) (by rw [hr.pqSt_eq idStateIdx, hStA.1]; rfl))
      (run_bind_pair (run_lookupIdentity_of (by rw [hr.pqEv_eq regIdxB, hIdB_ev]; rfl))
      (run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq h.spk, hspk.1]; rfl))
      (run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq h.spkSig, hspkSig.1]; rfl))
      (run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq h.pqpk, hpqpk.1]; rfl))
      (run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq h.pqpkSig, hpqpkSig.1]; rfl))
      (run_bind_pair (run_guard_of hverSpkN _) (run_bind_pair (run_guard_of hverPqN _) ?_)))))))
    cases hop : h.opk with
    | none =>
      have hnone := hopk_spec.2.1 hop
      subst hnone
      simp only [Option.map_none]
      exact htail_hs
    | some i =>
      obtain ⟨o', rfl, ho_net⟩ := hopk_spec.1 i hop; simp only [Option.map_some]
      exact run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq i, ho_net]; rfl)) htail_hs
  have hstA_shift : initAliceState b (serializedIk oN_val.ikA) (serializedIk oN_val.ikB)
      (sh L₀ Δ (randTerm tr02.length 32)) oN_val.spk oN_val.keys.rk oN_val.keys.ck oN_val.keys.pqr = shiftTRState L₀ Δ stA := by
    dsimp only [oN_val, stA, shiftHandshakeKeys]
    rw [shiftTerm_serializedIk, shiftTerm_serializedIk, ← shiftTerm_initAliceState]
  set trN5 := (trN3.append (NetE (sh L₀ Δ o_val.ek))).append (NetE (sh L₀ Δ o_val.ct))
  have hN_full :
      ((aliceStart a b (si L₀ Δ idStateIdx) (si L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)).run trN).1 =
        some (((trN5.append (EvE (shiftPQXDHEvent L₀ Δ evAD))).append (TREvE (shiftTREvent L₀ Δ evIS))).append
          (CEvE (shiftComposedEvent L₀ Δ evHS))).length ∧
      ((aliceStart a b (si L₀ Δ idStateIdx) (si L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)).run trN).2.val =
        ((((trN5.append (EvE (shiftPQXDHEvent L₀ Δ evAD))).append (TREvE (shiftTREvent L₀ Δ evIS))).append
          (CEvE (shiftComposedEvent L₀ Δ evHS))).append (TRStE a (shiftTRState L₀ Δ stA))) := by
    unfold aliceStart; have hgr3 := run_genRand_eq 32 trN2; rw [← shiftTerm_rand_len hr2] at hgr3
    refine run_bind_pair hhsN (run_bind_pair hgr3 ?_); dsimp only; rw [hstA_shift]
    have htlN := run_traceLength_eq trN5; rw [hr5.lenN_eq, ← shiftIdx_of_ge hr5.len0_ge] at htlN
    refine run_seq_pair (run_sendMessage_eq (sh L₀ Δ o_val.ek) trN3)
      (run_seq_pair (run_sendMessage_eq (sh L₀ Δ o_val.ct) _) (run_bind_pair htlN ?_))
    have heIS : ((logEvent (TREvent.InitSession a b (dhPk (sh L₀ Δ (randTerm tr02.length 32))) oN_val.spk)).run
          (trN5.append (EvE (shiftPQXDHEvent L₀ Δ evAD)))).1 = some () ∧
        ((logEvent (TREvent.InitSession a b (dhPk (sh L₀ Δ (randTerm tr02.length 32))) oN_val.spk)).run
          (trN5.append (EvE (shiftPQXDHEvent L₀ Δ evAD)))).2.val =
          (trN5.append (EvE (shiftPQXDHEvent L₀ Δ evAD))).append (TREvE (shiftTREvent L₀ Δ evIS)) := by
      dsimp only [oN_val]; rw [shiftTerm_dhPk]; exact run_logEvent_eq (shiftTREvent L₀ Δ evIS) _
    have heHS : ((logEvent (ComposedEvent.HandshakeSession ((shiftTRState L₀ Δ stA).sessionInfo a) (si L₀ Δ tr05.length))).run
          ((trN5.append (EvE (shiftPQXDHEvent L₀ Δ evAD))).append (TREvE (shiftTREvent L₀ Δ evIS)))).1 = some () ∧
        ((logEvent (ComposedEvent.HandshakeSession ((shiftTRState L₀ Δ stA).sessionInfo a) (si L₀ Δ tr05.length))).run
          ((trN5.append (EvE (shiftPQXDHEvent L₀ Δ evAD))).append (TREvE (shiftTREvent L₀ Δ evIS)))).2.val =
          ((trN5.append (EvE (shiftPQXDHEvent L₀ Δ evAD))).append (TREvE (shiftTREvent L₀ Δ evIS))).append
            (CEvE (shiftComposedEvent L₀ Δ evHS)) := by
      rw [shiftTRState_sessionInfo]; exact run_logEvent_eq (shiftComposedEvent L₀ Δ evHS) _
    exact run_seq_pair (run_logEvent_eq (shiftPQXDHEvent L₀ Δ evAD) trN5)
      (run_seq_pair heIS (run_seq_pair heHS (run_storeLocalState_eq a (shiftTRState L₀ Δ stA) _)))
  exact ⟨stepIn_preCond_of DY.Libsignal.Composed.aliceStart.reachability trivial, trivial,
    stepIn_ok_of_some DY.Libsignal.Composed.aliceStart.reachability hN_full.1,
    by rw [hnext0_eq, hnextN_eq, htr0_end, hN_full.2]; exact hr9⟩

private theorem sim_bobStart {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {b a : Participant} {kh : BobKeyHandles} {regIdxA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr0 = true) :
    SimOk L₀ Δ tr0 trN (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.Composed.bobStart.reachability hok
  have hnext0_eq : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr0 =
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability _ tr0
  have hnextN_eq : (shiftStep L₀ Δ (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).next trN =
      ((bobStart b a (shiftBobKeyHandles L₀ Δ kh) (si L₀ Δ regIdxA) (shiftPreKeyMsgHandles L₀ Δ mh)
        (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability _ trN
  dsimp only [DY.Libsignal.Composed.bobStart.reachability] at hrun; unfold bobStart at hrun
  obtain ⟨o, hhs1, hhs2, hhs_tr⟩ := run_bind_some hrun; unfold bobHandshake at hhs1
  obtain ⟨ikB, h1, h2, htb⟩ := run_bind_some hhs1
  have hStIkB := run_getKey_some h1
  rw [hStIkB.2] at h2 htb
  sl_bind spkSk hStSpk h2 htb run_getKey_some; sl_bind pqsk hStPq h2 htb run_getKey_some
  let tailB (opkSk' : Option DY.Bytes) : Traceful BobHandshakeOut := do
    let (ikA, _) ← lookupIdentity a regIdxA; let ek ← receiveMessage mh.ek
    let ct ← receiveMessage mh.ct; guard (DY.X25519.isCanonicalKey ek)
    let some keys := bobAgreement ikB spkSk pqsk opkSk' ikA ek ct | failure
    pure { ikB := dhPk ikB, ikA, spk := dhPk spkSk, pqpk := kemPk pqsk, opk := opkSk'.map dhPk, ek, ct, spkSk, keys }
  obtain ⟨opkSk, hopk_spec, hop2, hop_tr⟩ : ∃ opkSk : Option DY.Bytes,
      ((∀ i, kh.opk = some i → ∃ s, opkSk = some s ∧ tr0.getLocalStateAt PQXDHState i = some ⟨b, { kind := .oneTimePrekey, sk := s }⟩) ∧
       (kh.opk = none → opkSk = none) ∧ (∀ s, opkSk = some s → DhNormalized s)) ∧
      ((tailB opkSk).run tr0).1 = some o ∧ ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = ((tailB opkSk).run tr0).2.val := by
    cases hop : kh.opk with
    | none =>
      simp only [hop] at h2; rw [run_pure_bind] at h2
      refine ⟨none, ⟨(fun _ hi => by cases hi), (fun _ => rfl), (fun _ hs => by cases hs)⟩, h2, ?_⟩
      unfold bobHandshake; rw [htb]; simp only [hop]; rw [run_pure_bind]; rfl
    | some i =>
      simp only [hop] at h2; obtain ⟨s, hs1, hs2, hs_t⟩ := run_bind_some h2
      obtain ⟨hStOpk, hs_t'⟩ := run_getKey_some hs1; rw [hs_t', run_pure_bind] at hs2
      refine ⟨some s, ⟨(fun _ hi => by injection hi with hi; subst hi; exact ⟨s, rfl, hStOpk⟩),
        (fun hi => by cases hi), (fun _ hs => by injection hs with hs; subst hs; exact hr.pqSt_dh i _ hStOpk)⟩, hs2, ?_⟩
      unfold bobHandshake; rw [htb]; simp only [hop]; rw [hs_t, hs_t', run_pure_bind]; rfl
  dsimp only [tailB] at hop2 hop_tr
  obtain ⟨⟨ikA, vkA⟩, hl1, hl2, ht_l⟩ := run_bind_some hop2
  obtain ⟨⟨honA, hIdA⟩, hl_t⟩ := run_lookupIdentity_some hl1; rw [hl_t] at hl2 ht_l
  sl_bind ek hek hl2 ht_l run_receiveMessage_some; sl_bind ct hct hl2 ht_l run_receiveMessage_some
  sl_bind _ hcan hl2 ht_l run_guard_some
  cases hag : bobAgreement ikB spkSk pqsk opkSk ikA ek ct with
  | none => rw [hag, DY.Traceful.run_failure] at hl2; cases hl2
  | some keys =>
    rw [hag] at hl2; simp only [DY.Traceful.run_pure, Option.some.injEq] at hl2; subst hl2
    have htr_hs : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = tr0 := by
      rw [hop_tr, ht_l, hag]; simp [DY.Traceful.run_pure]
    rw [htr_hs] at hhs2 hhs_tr
    sl_bind msg hrm hhs2 hhs_tr run_receiveSignalMsg_some
    obtain ⟨rawMsg, hraw_net, hp_msg, hver_msg⟩ := hrm.1
    set o_val : BobHandshakeOut :=
      { ikB := dhPk ikB, ikA, spk := dhPk spkSk, pqpk := kemPk pqsk, opk := opkSk.map dhPk, ek, ct, spkSk, keys }
    set st0 := initBobState a (serializedIk o_val.ikB) (serializedIk o_val.ikA)
      o_val.spkSk msg.ratchetKey o_val.keys.rk o_val.keys.ck o_val.keys.pqr
    obtain ⟨pending, hdec1, hdec2, hdec_tr⟩ := run_bind_some hhs2
    have hikB_dh := hr.pqSt_dh kh.ik _ hStIkB.1; have hspkSk_dh := hr.pqSt_dh kh.spk _ hStSpk.1
    have hpqsk_dh := hr.pqSt_dh kh.pqspk _ hStPq.1; have hIdA_dh := hr.pqEv_dh regIdxA _ hIdA
    have hek_dh := hr.net_dh mh.ek _ hek.1; have hct_dh := hr.net_dh mh.ct _ hct.1
    have hmsg_dh := dhNormalized_parseTrSignalMsg (hr.net_dh mh.msg _ hraw_net) hp_msg
    have hkeys_dh : HandshakeKeysDhNorm keys := by
      unfold bobAgreement at hag; injection hag with hkeq; rw [← hkeq]
      have hss_dh : DhNormalized ((errToOption (kemDecap pqsk ct)).getD (kemRejKey pqsk ct)) := by
        unfold errToOption; cases hkd : (kemDecap pqsk ct : Option DY.Bytes) with
        | none => exact dhNormalized_kemRej.mpr ⟨hpqsk_dh, hct_dh⟩ | some ss => exact dhNormalized_kemDecap_some hct_dh hkd
      exact dhNormalized_pqxdhKdf (dhNormalized_pqxdhIkm (dhNormalized_agree hIdA_dh.1 hspkSk_dh)
        (dhNormalized_agree hek_dh hikB_dh) (dhNormalized_agree hek_dh hspkSk_dh)
        (fun d hd => by obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hd; exact dhNormalized_agree hek_dh (hopk_spec.2.2 s hs)) hss_dh)
    have hst0_dh : TRStateDhNorm st0 :=
      ⟨dhNormalized_serializedIk (dhNormalized_dhPk.mpr hikB_dh), dhNormalized_serializedIk hIdA_dh.1,
       hkeys_dh.1, hspkSk_dh, hkeys_dh.2.1, dhNormalized_concat.mpr ⟨dhNormalized_normalizeX25519Key hmsg_dh.2.2.1, hkeys_dh.1⟩,
       ShiftLiftCore.dhNormalized_spqrInit.mpr ⟨hkeys_dh.2.2, ShiftLiftCore.dhNormalized_lit _⟩, fun _ hc => by cases hc⟩
    have ⟨hdecN, hr_dec, hpend_dh, ⟨_, _, _, _, hmac_eq⟩⟩ := sim_decryptInMemory hr hst0_dh hmsg_dh hdec1
    set tr0_d := ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val
    set trN_d := ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val
    let opkTr (tr : ExecTrace) : Option DY.Bytes → ExecTrace | some pk => tr.append (EvE (.OPKUsed b pk)) | none => tr
    set tr0_o := opkTr tr0_d o_val.opk; set trN_o := opkTr trN_d (o_val.opk.map (sh L₀ Δ))
    have hopk_cond : (∀ pk, o_val.opk = some pk → (!DY.Libsignal.PQXDH.opkUsedB tr0_d b pk) = true) ∧
        ShiftTraceRel L₀ Δ tr0_o trN_o := by
      cases hs : opkSk with
      | none =>
        have hoop : o_val.opk = none := by dsimp only [o_val]; rw [hs]; rfl
        exact ⟨(fun _ h => by rw [hoop] at h; cases h), by dsimp only [tr0_o, trN_o]; rw [hoop]; exact hr_dec⟩
      | some s =>
        have hoop : o_val.opk = some (dhPk s) := by dsimp only [o_val]; rw [hs]; rfl
        dsimp only [o_val] at hdec2; rw [hs] at hdec2
        obtain ⟨_, hg1, _, _⟩ := run_bind_some hdec2
        obtain ⟨hnotused, _⟩ := run_guardTrace_some hg1
        refine ⟨(fun pk h' => by rw [hoop] at h'; injection h' with h'; subst h'; exact hnotused), ?_⟩
        dsimp only [tr0_o, trN_o]; rw [hoop]
        exact shiftTraceRel_append_pqEv hr_dec (ev := .OPKUsed b _) (dhNormalized_dhPk.mpr (hopk_spec.2.2 s hs))
    set evBD := PQXDHEvent.BobDone b a o_val.ikB o_val.ikA o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys
    have hr_bd := shiftTraceRel_append_pqEv hopk_cond.2 (ev := evBD)
      ⟨dhNormalized_dhPk.mpr hikB_dh, hIdA_dh.1, dhNormalized_dhPk.mpr hspkSk_dh, dhNormalized_kemPk.mpr hpqsk_dh,
       (fun x hx => by obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hx; exact dhNormalized_dhPk.mpr (hopk_spec.2.2 s hs)),
       hek_dh, hct_dh, hkeys_dh⟩
    set tr0_bd := tr0_o.append (EvE evBD)
    set trN_bd := trN_o.append (EvE (shiftPQXDHEvent L₀ Δ evBD))
    have ⟨hlr0, hlrN, hr_lr⟩ := sim_pendingLogRatchet hr_bd b hpend_dh
    set tr0_lr := ((pending.logRatchet b).run tr0_bd).2.val
    set trN_lr := (((shiftPendingDecrypt L₀ Δ pending).logRatchet b).run trN_bd).2.val
    set evHS := ComposedEvent.HandshakeSession (pending.st.sessionInfo b) tr0_o.length
    have hr_hs := shiftTraceRel_append_cEv hr_lr (ev := evHS) hpend_dh.1.2.2.2.2.2.1
    set tr0_hs := tr0_lr.append (CEvE evHS)
    set trN_hs := trN_lr.append (CEvE (shiftComposedEvent L₀ Δ evHS))
    obtain ⟨idx0, hcm0, hcmN, hr_fin⟩ := sim_pendingCommit hr_hs b none hpend_dh
    have h0_end : ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).2.val = ((pending.commit b).run tr0_hs).2.val := by
      unfold bobStart; rw [hhs_tr, hdec_tr]
      have r4 := run_bind_pair (f := fun l => do
          logEvent evBD
          pending.logRatchet b
          logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) l)
          pending.commit b)
        (run_traceLength_eq tr0_o) (run_seq_pair (run_logEvent_eq evBD tr0_o)
          (run_seq_pair ⟨hlr0, rfl⟩ (run_seq_pair (run_logEvent_eq evHS tr0_lr) ⟨hcm0, rfl⟩)))
      cases hop : o_val.opk with
      | none => rw [show tr0_o = tr0_d by dsimp only [tr0_o]; rw [hop]] at r4; exact r4.2
      | some pk =>
        rw [show tr0_o = tr0_d.append (EvE (.OPKUsed b pk)) by dsimp only [tr0_o]; rw [hop]] at r4
        exact (run_seq_pair (run_guardTrace_of (p := fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b pk) (hopk_cond.1 pk hop))
          (run_seq_pair (run_logEvent_eq (PQXDHEvent.OPKUsed b pk) tr0_d) r4)).2
    set oN_val : BobHandshakeOut :=
      { ikB := sh L₀ Δ o_val.ikB, ikA := sh L₀ Δ o_val.ikA, spk := sh L₀ Δ o_val.spk, pqpk := sh L₀ Δ o_val.pqpk,
        opk := o_val.opk.map (sh L₀ Δ), ek := sh L₀ Δ o_val.ek, ct := sh L₀ Δ o_val.ct,
        spkSk := sh L₀ Δ o_val.spkSk, keys := shiftHandshakeKeys L₀ Δ o_val.keys }
    have hhsN : ((bobHandshake b a (shiftBobKeyHandles L₀ Δ kh) (si L₀ Δ regIdxA) (si L₀ Δ mh.ek) (si L₀ Δ mh.ct)).run trN).1 = some oN_val ∧
        ((bobHandshake b a (shiftBobKeyHandles L₀ Δ kh) (si L₀ Δ regIdxA) (si L₀ Δ mh.ek) (si L₀ Δ mh.ct)).run trN).2.val = trN := by
      unfold bobHandshake
      have hcanN : DY.X25519.isCanonicalKey (sh L₀ Δ ek) = true := by
        unfold sh shiftTerm
        rw [mapRandIdx_isCanonicalKey]
        exact hcan.1
      have hagN : bobAgreement (sh L₀ Δ ikB) (sh L₀ Δ spkSk) (sh L₀ Δ pqsk) (opkSk.map (sh L₀ Δ))
          (sh L₀ Δ ikA) (sh L₀ Δ ek) (sh L₀ Δ ct) = some (shiftHandshakeKeys L₀ Δ keys) := by
        rw [shiftTerm_bobAgreement L₀ Δ hpqsk_dh hct_dh, hag]; rfl
      have hopk_map : (opkSk.map (sh L₀ Δ)).map dhPk = (opkSk.map dhPk).map (sh L₀ Δ) := by
        cases opkSk with | none => rfl | some s => simp only [Option.map_some, sh, shiftTerm, mapRandIdx_dhPk]
      let tailBN : Traceful BobHandshakeOut := do
        let (ikA, _) ← lookupIdentity a (si L₀ Δ regIdxA); let ek ← receiveMessage (si L₀ Δ mh.ek)
        let ct ← receiveMessage (si L₀ Δ mh.ct); guard (DY.X25519.isCanonicalKey ek)
        let some keys := bobAgreement (sh L₀ Δ ikB) (sh L₀ Δ spkSk) (sh L₀ Δ pqsk) (opkSk.map (sh L₀ Δ)) ikA ek ct | failure
        pure { ikB := dhPk (sh L₀ Δ ikB), ikA, spk := dhPk (sh L₀ Δ spkSk), pqpk := kemPk (sh L₀ Δ pqsk),
               opk := (opkSk.map (sh L₀ Δ)).map dhPk, ek, ct, spkSk := sh L₀ Δ spkSk, keys }
      have htail_bh : (tailBN.run trN).1 = some oN_val ∧ (tailBN.run trN).2.val = trN := by
        refine run_bind_pair (run_lookupIdentity_of (by rw [hr.pqEv_eq regIdxA, hIdA]; rfl))
          (run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq mh.ek, hek.1]; rfl))
          (run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq mh.ct, hct.1]; rfl))
          (run_bind_pair (run_guard_of hcanN _) ?_)))
        rw [hagN]
        dsimp only
        rw [shiftTerm_dhPk, shiftTerm_dhPk, shiftTerm_kemPk, hopk_map]
        exact run_pure_eq oN_val trN
      dsimp only [shiftBobKeyHandles]
      refine run_bind_pair (run_getKey_of (sk := sh L₀ Δ ikB) (by rw [hr.pqSt_eq kh.ik, hStIkB.1]; rfl))
        (run_bind_pair (run_getKey_of (sk := sh L₀ Δ spkSk) (by rw [hr.pqSt_eq kh.spk, hStSpk.1]; rfl))
        (run_bind_pair (run_getKey_of (sk := sh L₀ Δ pqsk) (by rw [hr.pqSt_eq kh.pqspk, hStPq.1]; rfl)) ?_))
      cases hop : kh.opk with
      | none =>
        have hnone := hopk_spec.2.1 hop
        subst hnone
        simp only [Option.map_none]
        exact htail_bh
      | some i =>
        obtain ⟨s, rfl, hStOpk⟩ := hopk_spec.1 i hop; simp only [Option.map_some]
        exact run_bind_pair (run_getKey_of (sk := sh L₀ Δ s) (by rw [hr.pqSt_eq i, hStOpk]; rfl)) htail_bh
    have hrmN := run_receiveSignalMsg_of (msgIdx := si L₀ Δ mh.msg)
      (by rw [hr.net_eq mh.msg, hraw_net]; rfl) (shiftTerm_parseTrSignalMsg_of_computeMac L₀ Δ hp_msg hmac_eq) hver_msg
    have hst0_shift : initBobState a (serializedIk oN_val.ikB) (serializedIk oN_val.ikA)
        oN_val.spkSk (shiftTRSignalMsg L₀ Δ msg).ratchetKey oN_val.keys.rk oN_val.keys.ck oN_val.keys.pqr = shiftTRState L₀ Δ st0 := by
      dsimp only [oN_val, st0, shiftTRSignalMsg, shiftHandshakeKeys]
      rw [shiftTerm_serializedIk, shiftTerm_serializedIk, ← shiftTerm_initBobState]
    have hN_full :
        ((bobStart b a (shiftBobKeyHandles L₀ Δ kh) (si L₀ Δ regIdxA) (shiftPreKeyMsgHandles L₀ Δ mh) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).1 =
          some (si L₀ Δ idx0) ∧
        ((bobStart b a (shiftBobKeyHandles L₀ Δ kh) (si L₀ Δ regIdxA) (shiftPreKeyMsgHandles L₀ Δ mh) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val =
          (((shiftPendingDecrypt L₀ Δ pending).commit b).run trN_hs).2.val := by
      unfold bobStart
      refine run_bind_pair hhsN (run_bind_pair hrmN ?_)
      dsimp only
      rw [hst0_shift]
      refine run_bind_pair ⟨hdecN, rfl⟩ ?_
      have htlN := run_traceLength_eq trN_o
      rw [hopk_cond.2.lenN_eq, ← shiftIdx_of_ge hopk_cond.2.len0_ge] at htlN
      have he2N' : ((logEvent (ComposedEvent.HandshakeSession ((shiftPendingDecrypt L₀ Δ pending).st.sessionInfo b) (si L₀ Δ tr0_o.length))).run trN_lr).1 = some () ∧
          ((logEvent (ComposedEvent.HandshakeSession ((shiftPendingDecrypt L₀ Δ pending).st.sessionInfo b) (si L₀ Δ tr0_o.length))).run trN_lr).2.val = trN_hs := by
        dsimp only [shiftPendingDecrypt]
        rw [shiftTRState_sessionInfo]
        exact run_logEvent_eq (shiftComposedEvent L₀ Δ evHS) trN_lr
      have rN4 := run_bind_pair
        (f := fun l => do
          logEvent (PQXDHEvent.BobDone b a oN_val.ikB oN_val.ikA oN_val.spk oN_val.pqpk oN_val.opk oN_val.ek oN_val.ct oN_val.keys)
          (shiftPendingDecrypt L₀ Δ pending).logRatchet b
          logEvent (ComposedEvent.HandshakeSession ((shiftPendingDecrypt L₀ Δ pending).st.sessionInfo b) l)
          (shiftPendingDecrypt L₀ Δ pending).commit b)
        htlN (run_seq_pair (run_logEvent_eq (shiftPQXDHEvent L₀ Δ evBD) trN_o)
          (run_seq_pair ⟨hlrN, rfl⟩ (run_seq_pair he2N' ⟨hcmN, rfl⟩)))
      cases hop : o_val.opk with
      | none =>
        have htr_o : trN_o = trN_d := by dsimp only [trN_o]; rw [hop]; rfl
        have hopN : oN_val.opk = none := by dsimp only [oN_val]; rw [hop]; rfl
        rw [htr_o] at rN4; rw [hopN] at rN4 ⊢; exact rN4
      | some pk =>
        have hpk_dh : DhNormalized pk := by
          dsimp only [o_val] at hop
          obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hop
          exact dhNormalized_dhPk.mpr (hopk_spec.2.2 s hs)
        have hnotusedN : (!DY.Libsignal.PQXDH.opkUsedB trN_d b (sh L₀ Δ pk)) = true := by
          rw [shiftTraceRel_opkUsedB hr_dec b hpk_dh]; exact hopk_cond.1 pk hop
        have htr_o : trN_o = trN_d.append (EvE (.OPKUsed b (sh L₀ Δ pk))) := by
          dsimp only [trN_o]
          rw [hop]
          rfl
        have hopN : oN_val.opk = some (sh L₀ Δ pk) := by dsimp only [oN_val]; rw [hop]; rfl
        rw [htr_o] at rN4
        have hstepN := run_seq_pair
          (run_guardTrace_of (p := fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b (sh L₀ Δ pk)) hnotusedN)
          (run_seq_pair (run_logEvent_eq (PQXDHEvent.OPKUsed b (sh L₀ Δ pk)) trN_d) rN4)
        rw [hopN] at hstepN ⊢; exact hstepN
    exact ⟨stepIn_preCond_of DY.Libsignal.Composed.bobStart.reachability trivial, trivial,
      stepIn_ok_of_some DY.Libsignal.Composed.bobStart.reachability hN_full.1,
      by rw [hnext0_eq, hnextN_eq, h0_end, hN_full.2]; exact hr_fin⟩

private theorem sim_messageEncrypt {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hpre : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr0)
    (hloc : (Step.messageEncrypt me stateIdx coinsLen pqIdx).LocalOk tr0)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr0 = true) :
    SimOk L₀ Δ tr0 trN (.messageEncrypt me stateIdx coinsLen pqIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageEncrypt.reachability hok
  have hnext0_eq : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0 = ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ tr0
  have hnextN_eq : (shiftStep L₀ Δ (.messageEncrypt me stateIdx coinsLen pqIdx)).next trN =
      ((messageEncrypt me (si L₀ Δ stateIdx) coinsLen (si L₀ Δ pqIdx)).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ trN
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability] at hrun
  unfold messageEncrypt at hrun
  obtain ⟨st, h1, h2, htr⟩ := run_bind_some hrun
  have hst := run_getLocalState_some h1
  rw [hst.2] at h2 htr
  sl_bind _ hns h2 htr run_guard_some
  obtain ⟨m, h5, h2, htr3⟩ := run_bind_some h2; have ⟨hm1, hm2⟩ := run_genRand_eq 32 tr0
  rw [hm1] at h5
  injection h5 with hm_eq
  subst hm_eq
  rw [hm2] at h2 htr3
  have htr := htr.trans htr3
  obtain ⟨coins, h7, h2, htr4⟩ := run_bind_some h2
  have ⟨hc1, hc2⟩ := run_genRand_eq coinsLen (tr0.append (RndE 32))
  rw [hc1] at h7
  injection h7 with hc_eq
  subst hc_eq
  rw [hc2] at h2 htr4
  have htr := htr.trans htr4
  set tr01 := tr0.append (RndE 32); set tr02 := tr01.append (RndE coinsLen)
  set spqrOut := spqrSend st.spqr (randTerm tr01.length coinsLen)
  rw [show spqrOut = (spqrOut.1, spqrOut.2.1, spqrOut.2.2) from rfl,
      show kdfCk st.cks = ((kdfCk st.cks).1, (kdfCk st.cks).2) from rfl] at h2 htr
  dsimp only at h2 htr
  obtain ⟨_, _, h2, htr5⟩ := run_bind_some h2
  rw [(run_sendMessage_eq spqrOut.2.1 tr02).2] at h2 htr5
  have htr := htr.trans htr5; set tr03 := tr02.append (NetE spqrOut.2.1)
  sl_bind pqSalt hpq h2 htr run_receiveMessage_some
  set ck' := (kdfCk st.cks).1; set seed := (kdfCk st.cks).2; set keys := trMsgKeys pqSalt seed
  set wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn (symEnc keys.cipherKey keys.iv (randTerm tr0.length 32)) spqrOut.2.2
  set mac := computeMac keys.macKey st.myIk st.peerIk wire
  set st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqrOut.1 }
  set evS := TREvent.Sent me st.peer (dhPk st.dhs) st.ns (randTerm tr0.length 32)
  set evM := TREvent.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx
  have htr0_end : ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val =
      ((((tr03.append (TREvE evS)).append (TREvE evM)).append (TRStE me st')).append (NetE (concat wire mac))) := by
    unfold messageEncrypt; rw [htr]
    exact (run_seq_pair (run_logEvent_eq evS tr03)
      (run_seq_pair (run_seq_pair (run_logEvent_eq evM _) (run_storeLocalState_eq me st' _)) (run_sendMessage_eq (concat wire mac) _))).2
  have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst.1
  have hr1 := shiftTraceRel_append_rnd hr 32; have hr2 := shiftTraceRel_append_rnd hr1 coinsLen
  have hspqr_dh := dhNormalized_spqrSend hst_dh.2.2.2.2.2.2.1 (dhNormalized_randTerm tr01.length coinsLen)
  have hr3 := shiftTraceRel_append_net hr2 hspqr_dh.2.1
  have hpq_dh := hr3.net_dh pqIdx pqSalt hpq.1
  have hkc_dh := dhNormalized_kdfCk hst_dh.2.2.2.2.1
  have hdhpk_dh := dhNormalized_dhPk.mpr hst_dh.2.2.2.1
  have hkeys_dh := dhNormalized_trMsgKeys hpq_dh hkc_dh.2
  have hwire_dh : DhNormalized wire :=
    dhNormalized_trWire.mpr ⟨hdhpk_dh, dhNormalized_sym.mpr ⟨hkeys_dh.1, hkeys_dh.2.2, dhNormalized_randTerm _ _⟩, hspqr_dh.2.2⟩
  have hr7 := shiftTraceRel_append_net (shiftTraceRel_append_trSt (shiftTraceRel_append_trEv
    (shiftTraceRel_append_trEv hr3 (ev := evS) ⟨hdhpk_dh, dhNormalized_randTerm _ _⟩)
    (ev := evM) ⟨hst_dh.2.2.2.2.2.1, hkc_dh.2, hpq_dh⟩) (ls := ⟨me, st'⟩)
    ⟨hst_dh.1, hst_dh.2.1, hst_dh.2.2.1, hst_dh.2.2.2.1, hkc_dh.1, hst_dh.2.2.2.2.2.1, hspqr_dh.1, hst_dh.2.2.2.2.2.2.2⟩)
    (dhNormalized_concat.mpr ⟨hwire_dh, dhNormalized_computeMac hkeys_dh.2.1 hst_dh.1 hst_dh.2.1 hwire_dh⟩)
  set trN1 := trN.append (RndE 32); set trN2 := trN1.append (RndE coinsLen)
  set trN3 := trN2.append (NetE (sh L₀ Δ spqrOut.2.1))
  set trN6 := (((trN3.append (TREvE (shiftTREvent L₀ Δ evS))).append (TREvE (shiftTREvent L₀ Δ evM))).append (TRStE me (shiftTRState L₀ Δ st')))
  have hspqr_sh : spqrSend (shiftTRState L₀ Δ st).spqr (sh L₀ Δ (randTerm tr01.length coinsLen)) =
      (sh L₀ Δ spqrOut.1, sh L₀ Δ spqrOut.2.1, sh L₀ Δ spqrOut.2.2) := (mapRandIdx_spqrSend _ _ _).symm
  have hkdf_sh : kdfCk (shiftTRState L₀ Δ st).cks = (sh L₀ Δ ck', sh L₀ Δ seed) := (mapRandIdx_kdfCk _ _).symm
  have hmk_sh : trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed) =
      { cipherKey := sh L₀ Δ keys.cipherKey, macKey := sh L₀ Δ keys.macKey, iv := sh L₀ Δ keys.iv } := (mapRandIdx_trMsgKeys _ _ _).symm
  have hwire_sh : trHonestWireMsg (dhPk (shiftTRState L₀ Δ st).dhs) st.ns st.pn
      (symEnc (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).cipherKey (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).iv
        (sh L₀ Δ (randTerm tr0.length 32))) (sh L₀ Δ spqrOut.2.2) = sh L₀ Δ wire := by
    dsimp only [wire, shiftTRState, shiftDRState]; rw [hmk_sh]; dsimp only
    rw [shiftTerm_dhPk]; unfold sh shiftTerm; rw [← mapRandIdx_sym, ← mapRandIdx_trHonestWireMsg]
  have hmac_sh : computeMac (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).macKey
      (shiftTRState L₀ Δ st).myIk (shiftTRState L₀ Δ st).peerIk (sh L₀ Δ wire) = sh L₀ Δ mac := by
    dsimp only [mac, shiftTRState, shiftDRState]
    rw [hmk_sh]
    exact (mapRandIdx_computeMac _ _ _ _ _).symm
  have hN_run : ((messageEncrypt me (si L₀ Δ stateIdx) coinsLen (si L₀ Δ pqIdx)).run trN).1 = some trN6.length ∧
      ((messageEncrypt me (si L₀ Δ stateIdx) coinsLen (si L₀ Δ pqIdx)).run trN).2.val =
        trN6.append (NetE (sh L₀ Δ (concat wire mac))) := by
    unfold messageEncrypt
    have hrnd1N := run_genRand_eq 32 trN; rw [← shiftTerm_rand_len hr] at hrnd1N
    have hrnd2N := run_genRand_eq coinsLen trN1; rw [← shiftTerm_rand_len hr1] at hrnd2N
    refine run_bind_pair (run_getLocalState_of (st := shiftTRState L₀ Δ st) (by rw [hr.trSt_eq stateIdx, hst.1]; rfl))
      (run_bind_pair (run_guard_of hns.1 trN) (run_bind_pair hrnd1N (run_bind_pair hrnd2N ?_)))
    dsimp only; rw [hspqr_sh]; dsimp only
    refine run_bind_pair (run_sendMessage_eq (sh L₀ Δ spqrOut.2.1) trN2)
      (run_bind_pair (run_receiveMessage_of (by rw [hr3.net_eq pqIdx, hpq.1]; rfl)) ?_)
    rw [hkdf_sh]; dsimp only
    refine run_bind_pair (by
      have he1N := run_logEvent_eq (shiftTREvent L₀ Δ evS) trN3
      dsimp only [evS, shiftTREvent, shiftTRState, shiftDRState] at he1N ⊢
      rw [shiftTerm_dhPk]
      exact he1N) ?_
    have hlogStN := run_seq_pair (run_logEvent_eq (shiftTREvent L₀ Δ evM) (trN3.append (TREvE (shiftTREvent L₀ Δ evS))))
      (run_storeLocalState_eq me (shiftTRState L₀ Δ st') _)
    refine run_seq_pair (by unfold logMessageKeyAndStore; rw [shiftTRState_sessionInfo]; exact hlogStN) ?_
    have hconcat_sh : concat (trHonestWireMsg (dhPk (shiftTRState L₀ Δ st).dhs) (shiftTRState L₀ Δ st).ns (shiftTRState L₀ Δ st).pn
          (symEnc (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).cipherKey (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).iv
            (sh L₀ Δ (randTerm tr0.length 32))) (sh L₀ Δ spqrOut.2.2))
        (computeMac (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).macKey (shiftTRState L₀ Δ st).myIk (shiftTRState L₀ Δ st).peerIk
          (trHonestWireMsg (dhPk (shiftTRState L₀ Δ st).dhs) (shiftTRState L₀ Δ st).ns (shiftTRState L₀ Δ st).pn
            (symEnc (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).cipherKey (trMsgKeys (sh L₀ Δ pqSalt) (sh L₀ Δ seed)).iv
              (sh L₀ Δ (randTerm tr0.length 32))) (sh L₀ Δ spqrOut.2.2))) = sh L₀ Δ (concat wire mac) := by
      change concat (trHonestWireMsg _ st.ns st.pn _ _) (computeMac _ _ _ (trHonestWireMsg _ st.ns st.pn _ _)) = _
      rw [hwire_sh, hmac_sh, shiftTerm_concat]
    rw [hconcat_sh]; exact run_sendMessage_eq (sh L₀ Δ (concat wire mac)) trN6
  refine ⟨?_, ?_, stepIn_ok_of_some DY.Libsignal.TripleRatchet.messageEncrypt.reachability hN_run.1,
    by rw [hnext0_eq, hnextN_eq, htr0_end, hN_run.2]; exact hr7⟩
  · have hp0 : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr0 = (isCurrentSnapshot tr0 stateIdx = true) :=
      stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0
    have hpN : (shiftStep L₀ Δ (.messageEncrypt me stateIdx coinsLen pqIdx)).PreCond trN = (isCurrentSnapshot trN (si L₀ Δ stateIdx) = true) :=
      stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, si L₀ Δ stateIdx, coinsLen, si L₀ Δ pqIdx) trN
    rw [hp0] at hpre; rw [hpN, shiftTraceRel_isCurrentSnapshot hr stateIdx]; exact hpre
  · dsimp only [Step.LocalOk, shiftStep] at hloc ⊢
    refine ⟨hloc.1, ?_⟩; unfold encryptOwnSpqrKeyIdx encryptAbortAfterSpqrIdx at hloc ⊢
    rcases hloc.2 with hown | habort
    · left; rw [hown, shiftIdx_of_ge (by have := hr.len0_ge; omega), hr.lenN_eq]; omega
    · right; rw [habort, shiftIdx_of_ge (by have := hr.len0_ge; omega), hr.lenN_eq]; omega

private theorem sim_messageDecrypt {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hpre : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).PreCond tr0)
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr0 = true) :
    SimOk L₀ Δ tr0 trN (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageDecrypt.reachability hok
  have hnext0_eq : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr0 =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ tr0
  have hnextN_eq : (shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).next trN =
      ((messageDecrypt me (si L₀ Δ stateIdx) (si L₀ Δ msgIdx) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ trN
  dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability] at hrun
  unfold messageDecrypt at hrun
  obtain ⟨st, h1, h2, htr⟩ := run_bind_some hrun
  have hst := run_getLocalState_some h1
  rw [hst.2] at h2 htr
  sl_bind msg hrm h2 htr run_receiveSignalMsg_some
  obtain ⟨rawMsg, hraw_net, hp_msg, hver_msg⟩ := hrm.1
  obtain ⟨pending, h5, _, htr3⟩ := run_bind_some h2
  have hmsg_dh := dhNormalized_parseTrSignalMsg (hr.net_dh msgIdx rawMsg hraw_net) hp_msg
  have ⟨hdecN, hr_dec, hpend_dh, ⟨_, _, _, _, hmac_eq⟩⟩ := sim_decryptInMemory hr (hr.trSt_dh stateIdx ⟨me, st⟩ hst.1) hmsg_dh h5
  have ⟨hlr0, hlrN, hr_lr⟩ := sim_pendingLogRatchet hr_dec me hpend_dh
  obtain ⟨idx0, hcm0, hcmN, hr_fin⟩ := sim_pendingCommit hr_lr me (some stateIdx) hpend_dh
  set tr0_lr := ((pending.logRatchet me).run ((decryptInMemory st msg pqIdx spqrMsgIdx).run tr0).2.val).2.val
  set trN_lr := (((shiftPendingDecrypt L₀ Δ pending).logRatchet me).run
    ((decryptInMemory (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val).2.val
  have h0_end : ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val =
      ((pending.commit me (some stateIdx)).run tr0_lr).2.val := by
    unfold messageDecrypt; rw [htr, htr3]; exact (run_bind_pair ⟨hlr0, rfl⟩ ⟨hcm0, rfl⟩).2
  have hN_full :
      ((messageDecrypt me (si L₀ Δ stateIdx) (si L₀ Δ msgIdx) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).1 = some (si L₀ Δ idx0) ∧
      ((messageDecrypt me (si L₀ Δ stateIdx) (si L₀ Δ msgIdx) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val =
        (((shiftPendingDecrypt L₀ Δ pending).commit me (some (si L₀ Δ stateIdx))).run trN_lr).2.val := by
    unfold messageDecrypt
    exact run_bind_pair (run_getLocalState_of (st := shiftTRState L₀ Δ st) (by rw [hr.trSt_eq stateIdx, hst.1]; rfl))
      (run_bind_pair (run_receiveSignalMsg_of (msgIdx := si L₀ Δ msgIdx) (by rw [hr.net_eq msgIdx, hraw_net]; rfl)
        (shiftTerm_parseTrSignalMsg_of_computeMac L₀ Δ hp_msg hmac_eq) hver_msg)
        (run_bind_pair ⟨hdecN, rfl⟩ (run_bind_pair ⟨hlrN, rfl⟩ ⟨hcmN, rfl⟩)))
  refine ⟨?_, trivial, stepIn_ok_of_some DY.Libsignal.TripleRatchet.messageDecrypt.reachability hN_full.1,
    by rw [hnext0_eq, hnextN_eq, h0_end, hN_full.2]; exact hr_fin⟩
  have hp0 : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).PreCond tr0 = (isCurrentSnapshot tr0 stateIdx = true) :=
    stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0
  have hpN : (shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).PreCond trN = (isCurrentSnapshot trN (si L₀ Δ stateIdx) = true) :=
    stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, si L₀ Δ stateIdx, si L₀ Δ msgIdx, si L₀ Δ pqIdx, spqrMsgIdx) trN
  rw [hp0] at hpre; rw [hpN, shiftTraceRel_isCurrentSnapshot hr stateIdx]; exact hpre

private theorem sim_messageDecryptSkipped {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hpre : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).PreCond tr0)
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr0 = true) :
    SimOk L₀ Δ tr0 trN (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability hok
  have hnext0_eq : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr0 =
      ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ tr0
  have hnextN_eq : (shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).next trN =
      ((messageDecryptSkipped me (si L₀ Δ stateIdx) (si L₀ Δ msgIdx) (si L₀ Δ skIdx) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ trN
  dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability] at hrun
  unfold messageDecryptSkipped at hrun
  obtain ⟨st, h1, h2, htr⟩ := run_bind_some hrun
  have hst := run_getLocalState_some h1
  rw [hst.2] at h2 htr
  sl_bind msg hrm h2 htr run_receiveSignalMsg_some
  obtain ⟨rawMsg, hraw_net, hp_msg, hver_msg⟩ := hrm.1
  sl_bind e hge h2 htr run_getEntry_trEv_some
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    have hev_at := hge.1; rw [hev] at h2 htr hev_at
    obtain ⟨_, h7, h2, htr4⟩ := run_bind_some h2
    obtain ⟨⟨hs_eq, hpk_eq, hn_eq, hfind_some⟩, hgd_t⟩ := run_guard_some h7
    rw [hgd_t] at h2 htr4; sl_bind _ hnotused h2 htr4 run_guardTrace_some
    cases hspqr : spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hspqr, DY.Traceful.run_failure] at h2; cases h2
    | some sk =>
      rcases sk with ⟨spqr', key⟩; rw [hspqr] at h2 htr4; dsimp only at h2 htr4
      obtain ⟨_, _, h2, htr6⟩ := run_bind_some h2; rw [(run_sendMessage_eq key tr0).2] at h2 htr6
      set tr01 := tr0.append (NetE key); sl_bind pqSalt hpq h2 htr6 run_receiveMessage_some
      obtain ⟨pt, h15, h16, htr8⟩ := run_bind_some h2
      have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst.1
      have hmsg_dh := dhNormalized_parseTrSignalMsg (hr.net_dh msgIdx rawMsg hraw_net) hp_msg
      have hev_dh := hr.trEv_dh skIdx _ hev_at
      have hspqr_dh := dhNormalized_spqrRecv hst_dh.2.2.2.2.2.2.1 hmsg_dh.2.2.2.2 hspqr
      have hr1 := shiftTraceRel_append_net hr hspqr_dh.2
      set trN1 := trN.append (NetE (sh L₀ Δ key))
      have hpq_dh := hr1.net_dh pqIdx pqSalt hpq.1
      have ⟨hv1, hv20, hv2N, hpt_dh, hmac_eq⟩ :=
        sim_verifyMacAndDecrypt (L₀ := L₀) (Δ := Δ) (trN := trN1) hpq_dh hev_dh.2.2 hmsg_dh.2.2.2.1 h15
      rw [hv20] at h16 htr8
      set evU := TREvent.SkippedKeyUsed s skIdx; set evR := TREvent.Received me st.peer pk n pt
      set evM := TREvent.MessageKey s .receiver seed pqSalt n rIdx stateIdx
      set st' : TRState := { st with spqr := spqr' }
      have htr0_end : ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val =
          ((((tr01.append (TREvE evU)).append (TREvE evR)).append (TREvE evM)).append (TRStE me st')) := by
        unfold messageDecryptSkipped; rw [htr]; dsimp only; rw [hspqr]; dsimp only; rw [htr4, htr6, htr8]
        exact (run_seq_pair (run_logEvent_eq evU tr01) (run_seq_pair (run_logEvent_eq evR _)
          (run_seq_pair (run_logEvent_eq evM _) (run_storeLocalState_eq me st' _)))).2
      have hr5 := shiftTraceRel_append_trSt (shiftTraceRel_append_trEv (shiftTraceRel_append_trEv
        (shiftTraceRel_append_trEv hr1 (ev := evU) hev_dh.1) (ev := evR) ⟨hev_dh.2.1, hpt_dh⟩)
        (ev := evM) ⟨hev_dh.1, hev_dh.2.2, hpq_dh⟩) (ls := ⟨me, st'⟩)
        ⟨hst_dh.1, hst_dh.2.1, hst_dh.2.2.1, hst_dh.2.2.2.1, hst_dh.2.2.2.2.1, hst_dh.2.2.2.2.2.1, hspqr_dh.1, hst_dh.2.2.2.2.2.2.2⟩
      have hguardN : shiftSessionInfo L₀ Δ s = (shiftTRState L₀ Δ st).sessionInfo me ∧
          sh L₀ Δ pk = (shiftTRSignalMsg L₀ Δ msg).ratchetKey ∧ n = (shiftTRSignalMsg L₀ Δ msg).counter ∧
          (findRecvChain (shiftTRState L₀ Δ st).toDRState.recv (sh L₀ Δ pk)).isSome = true := by
        refine ⟨by rw [shiftTRState_sessionInfo, hs_eq], by dsimp only [shiftTRSignalMsg]; rw [hpk_eq], hn_eq, ?_⟩
        change (findRecvChain (st.toDRState.recv.map (shiftRecvChain L₀ Δ)) (sh L₀ Δ pk)).isSome = true
        rw [← shiftTerm_findRecvChain L₀ Δ (fun c hc => (hst_dh.2.2.2.2.2.2.2 c hc).1) hev_dh.2.1]
        cases hf : findRecvChain st.toDRState.recv pk with
        | none => rw [hf] at hfind_some; cases hfind_some
        | some _ => rfl
      have hspqrN : spqrRecv (shiftTRState L₀ Δ st).spqr (shiftTRSignalMsg L₀ Δ msg).pqRatchet spqrMsgIdx =
          some (sh L₀ Δ spqr', sh L₀ Δ key) := by
        dsimp only [shiftTRState, shiftTRSignalMsg]
        have h := mapRandIdx_spqrRecv (si L₀ Δ) st.spqr msg.pqRatchet spqrMsgIdx
        unfold sh shiftTerm; rw [← h, hspqr]; rfl
      have hN_full :
          ((messageDecryptSkipped me (si L₀ Δ stateIdx) (si L₀ Δ msgIdx) (si L₀ Δ skIdx) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).1 =
            some (((trN1.append (TREvE (shiftTREvent L₀ Δ evU))).append (TREvE (shiftTREvent L₀ Δ evR))).append
              (TREvE (shiftTREvent L₀ Δ evM))).length ∧
          ((messageDecryptSkipped me (si L₀ Δ stateIdx) (si L₀ Δ msgIdx) (si L₀ Δ skIdx) (si L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val =
            ((((trN1.append (TREvE (shiftTREvent L₀ Δ evU))).append (TREvE (shiftTREvent L₀ Δ evR))).append
              (TREvE (shiftTREvent L₀ Δ evM))).append (TRStE me (shiftTRState L₀ Δ st'))) := by
        unfold messageDecryptSkipped
        refine run_bind_pair (run_getLocalState_of (st := shiftTRState L₀ Δ st) (by rw [hr.trSt_eq stateIdx, hst.1]; rfl))
          (run_bind_pair (run_receiveSignalMsg_of (msgIdx := si L₀ Δ msgIdx) (by rw [hr.net_eq msgIdx, hraw_net]; rfl)
            (shiftTerm_parseTrSignalMsg_of_computeMac L₀ Δ hp_msg hmac_eq) hver_msg) (run_bind_pair (run_getEntry_trEv_of hr hev_at) ?_))
        dsimp only [shiftTREvent]
        refine run_bind_pair (run_guard_of hguardN trN)
          (run_bind_pair (run_guardTrace_of (by rw [shiftTraceRel_skippedKeyUsedB hr skIdx]; exact hnotused.1)) ?_)
        rw [hspqrN]; dsimp only
        exact run_bind_pair (run_sendMessage_eq (sh L₀ Δ key) trN)
          (run_bind_pair (run_receiveMessage_of (by rw [hr1.net_eq pqIdx, hpq.1]; rfl))
            (run_bind_pair ⟨hv1, hv2N⟩ (run_bind_pair (run_logEvent_eq (shiftTREvent L₀ Δ evU) trN1)
              (run_bind_pair (run_logEvent_eq (shiftTREvent L₀ Δ evR) _)
                (run_bind_pair (run_logEvent_eq (shiftTREvent L₀ Δ evM) _) (run_storeLocalState_eq me (shiftTRState L₀ Δ st') _))))))
      refine ⟨?_, trivial, stepIn_ok_of_some DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability hN_full.1,
        by rw [hnext0_eq, hnextN_eq, htr0_end, hN_full.2]; exact hr5⟩
      have hp0 : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).PreCond tr0 = (isCurrentSnapshot tr0 stateIdx = true) :=
        stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0
      have hpN : (shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).PreCond trN = (isCurrentSnapshot trN (si L₀ Δ stateIdx) = true) :=
        stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
          (me, si L₀ Δ stateIdx, si L₀ Δ msgIdx, si L₀ Δ skIdx, si L₀ Δ pqIdx, spqrMsgIdx) trN
      rw [hp0] at hpre; rw [hpN, shiftTraceRel_isCurrentSnapshot hr stateIdx]; exact hpre
  | _ => rw [hev, DY.Traceful.run_failure] at h2; cases h2

private theorem sim_exposeKey {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx : Nat} {k : KeyComponent}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hloc : (Step.exposeKey me stateIdx k).LocalOk tr0)
    (hok : (Step.exposeKey me stateIdx k).ok tr0 = true) : SimOk L₀ Δ tr0 trN (.exposeKey me stateIdx k) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.exposeKey.reachability hok
  have hnext0_eq : (Step.exposeKey me stateIdx k).next tr0 = ((exposeKey me stateIdx k).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability _ tr0
  have hnextN_eq : (shiftStep L₀ Δ (.exposeKey me stateIdx k)).next trN =
      ((exposeKey me (si L₀ Δ stateIdx) (shiftKeyComponent L₀ Δ k)).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability _ trN
  dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability] at hrun; unfold exposeKey at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1
  rw [hst_t] at h2 htr1
  have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst_at
  have hgN := run_getLocalState_of (st := shiftTRState L₀ Δ st) (by rw [hr.trSt_eq stateIdx, hst_at]; rfl)
  have hlocN : (shiftStep L₀ Δ (.exposeKey me stateIdx k)).LocalOk trN := by
    dsimp only [Step.LocalOk, shiftStep] at hloc ⊢
    rw [shiftTraceRel_isCurrentSnapshot hr stateIdx]
    exact hloc
  have hfin : ∀ (ev : TREvent) (val : DY.Bytes), TREventDhNorm ev → DhNormalized val →
      ((exposeKey me stateIdx k).run tr0).2.val = ((do logEvent ev; sendMessage val).run tr0).2.val →
      (((do logEvent (shiftTREvent L₀ Δ ev); sendMessage (sh L₀ Δ val)).run trN).1 =
          some (trN.append (TREvE (shiftTREvent L₀ Δ ev))).length ∧
        ((do logEvent (shiftTREvent L₀ Δ ev); sendMessage (sh L₀ Δ val)).run trN).2.val =
          (trN.append (TREvE (shiftTREvent L₀ Δ ev))).append (NetE (sh L₀ Δ val)) →
        ((exposeKey me (si L₀ Δ stateIdx) (shiftKeyComponent L₀ Δ k)).run trN).1 =
          some (trN.append (TREvE (shiftTREvent L₀ Δ ev))).length ∧
        ((exposeKey me (si L₀ Δ stateIdx) (shiftKeyComponent L₀ Δ k)).run trN).2.val =
          (trN.append (TREvE (shiftTREvent L₀ Δ ev))).append (NetE (sh L₀ Δ val))) →
      SimOk L₀ Δ tr0 trN (.exposeKey me stateIdx k) := by
    intro ev val hevd hvd h0 hlift
    obtain ⟨h02, hN1, hN2, hr2⟩ := sim_logSend_tr hr ev val hevd hvd; have hN := hlift ⟨hN1, hN2⟩
    exact ⟨stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeKey.reachability trivial, hlocN,
      stepIn_ok_of_some DY.Libsignal.TripleRatchet.exposeKey.reachability hN.1,
      by rw [hnext0_eq, hnextN_eq, h0, h02, hN.2]; exact hr2⟩
  cases k with
  | rk =>
    exact hfin (.ExposedRK (st.sessionInfo me) st.rk st.rIdx) st.rk ⟨hst_dh.2.2.2.2.2.1, hst_dh.2.2.1⟩ hst_dh.2.2.1
      (by unfold exposeKey; rw [htr1]) (fun h => by unfold exposeKey; exact run_bind_pair hgN (by rw [shiftTRState_sessionInfo]; exact h))
  | dhs =>
    exact hfin (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx) st.dhs ⟨hst_dh.2.2.2.2.2.1, hst_dh.2.2.2.1⟩ hst_dh.2.2.2.1
      (by unfold exposeKey; rw [htr1]) (fun h => by unfold exposeKey; exact run_bind_pair hgN (by rw [shiftTRState_sessionInfo]; exact h))
  | cks =>
    exact hfin (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx) st.cks ⟨hst_dh.2.2.2.2.2.1, hst_dh.2.2.2.2.1⟩ hst_dh.2.2.2.2.1
      (by unfold exposeKey; rw [htr1]) (fun h => by unfold exposeKey; exact run_bind_pair hgN (by rw [shiftTRState_sessionInfo]; exact h))
  | ckr pk =>
    dsimp only at h2 htr1
    cases hf : findRecvChain st.recv pk with
    | none => rw [hf, DY.Traceful.run_failure] at h2; cases h2
    | some c =>
      rw [hf] at h2 htr1; have hc_dh := hst_dh.2.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)
      have hpk_eq : c.ratchetKey = pk := beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == pk) hf)
      have hfindN : findRecvChain (shiftTRState L₀ Δ st).recv (sh L₀ Δ pk) = some (shiftRecvChain L₀ Δ c) := by
        change findRecvChain (st.recv.map (shiftRecvChain L₀ Δ)) (sh L₀ Δ pk) = _
        rw [← shiftTerm_findRecvChain L₀ Δ (fun c' hc' => (hst_dh.2.2.2.2.2.2.2 c' hc').1) (hpk_eq ▸ hc_dh.1), hf]
        rfl
      exact hfin (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx) c.chainKey ⟨hst_dh.2.2.2.2.2.1, hc_dh.2⟩ hc_dh.2
        (by unfold exposeKey; rw [htr1]) (fun h => by
          unfold exposeKey; exact run_bind_pair hgN (by
            dsimp only [shiftKeyComponent]
            rw [hfindN]
            dsimp only [shiftRecvChain, shiftTREvent] at h ⊢
            rw [shiftTRState_sessionInfo]; exact h))

private theorem sim_exposeSpqr {L₀ Δ : Nat} {tr0 trN : ExecTrace} {me : Participant} {stateIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hloc : (Step.exposeSpqr me stateIdx).LocalOk tr0)
    (hok : (Step.exposeSpqr me stateIdx).ok tr0 = true) : SimOk L₀ Δ tr0 trN (.exposeSpqr me stateIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.exposeSpqr.reachability hok
  dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability] at hrun
  unfold exposeSpqr at hrun
  obtain ⟨st, h1, _, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1
  rw [hst_t] at htr1
  have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst_at
  obtain ⟨h02, hN1, hN2, hr2⟩ := sim_logSend_tr hr (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx) st.spqr
    ⟨hst_dh.2.2.2.2.2.1, hst_dh.2.2.2.2.2.2.1⟩ hst_dh.2.2.2.2.2.2.1
  have hN_full : ((exposeSpqr me (si L₀ Δ stateIdx)).run trN).1 =
        some (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)))).length ∧
      ((exposeSpqr me (si L₀ Δ stateIdx)).run trN).2.val =
        (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)))).append (NetE (sh L₀ Δ st.spqr)) := by
    unfold exposeSpqr
    exact run_bind_pair (run_getLocalState_of (st := shiftTRState L₀ Δ st) (by rw [hr.trSt_eq stateIdx, hst_at]; rfl))
      (by rw [shiftTRState_sessionInfo]; exact ⟨hN1, hN2⟩)
  exact ⟨stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeSpqr.reachability trivial,
    by
      dsimp only [Step.LocalOk, shiftStep] at hloc ⊢
      rw [shiftTraceRel_isCurrentSnapshot hr stateIdx]
      exact hloc,
    stepIn_ok_of_some DY.Libsignal.TripleRatchet.exposeSpqr.reachability hN_full.1,
    by rw [show (Step.exposeSpqr me stateIdx).next tr0 = _ from stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability _ tr0,
           show (shiftStep L₀ Δ (.exposeSpqr me stateIdx)).next trN = _ from stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability _ trN]
       dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability]
       rw [hN_full.2]
       unfold exposeSpqr
       rw [htr1, h02]
       exact hr2⟩

private theorem sim_exposeSkipped {L₀ Δ : Nat} {tr0 trN : ExecTrace} {skIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hloc : (Step.exposeSkipped skIdx).LocalOk tr0)
    (hok : (Step.exposeSkipped skIdx).ok tr0 = true) : SimOk L₀ Δ tr0 trN (.exposeSkipped skIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.exposeSkipped.reachability hok
  dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability] at hrun
  unfold exposeSkipped at hrun
  obtain ⟨e, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hev_at, hge_tr⟩ := run_getEntry_trEv_some h1
  rw [hge_tr] at h2 htr1
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    rw [hev] at h2 htr1 hev_at; obtain ⟨_, h3, _, htr2⟩ := run_bind_some h2
    obtain ⟨hnotused, hg_t⟩ := run_guardTrace_some h3
    rw [hg_t] at htr2
    have hev_dh := hr.trEv_dh skIdx _ hev_at
    obtain ⟨h02, hN1, hN2, hr2⟩ := sim_logSend_tr hr (.ExposedMK s seed n rIdx) seed ⟨hev_dh.1, hev_dh.2.2⟩ hev_dh.2.2
    have hnotusedN : (!receiverKeyUsedB trN (shiftSessionInfo L₀ Δ s) (sh L₀ Δ seed) n rIdx) = true := by
      rw [shiftTraceRel_receiverKeyUsedB hr hev_dh.1 hev_dh.2.2 n rIdx]; exact hnotused
    have hN_full : ((exposeSkipped (si L₀ Δ skIdx)).run trN).1 =
          some (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedMK s seed n rIdx)))).length ∧
        ((exposeSkipped (si L₀ Δ skIdx)).run trN).2.val =
          (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedMK s seed n rIdx)))).append (NetE (sh L₀ Δ seed)) := by
      unfold exposeSkipped; refine run_bind_pair (run_getEntry_trEv_of hr hev_at) ?_
      dsimp only [shiftTREvent]; exact run_bind_pair (run_guardTrace_of hnotusedN) ⟨hN1, hN2⟩
    exact ⟨stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeSkipped.reachability trivial,
      by
        dsimp only [Step.LocalOk, shiftStep] at hloc ⊢
        rw [shiftTraceRel_isSkippedChainCurrent hr skIdx]
        exact hloc,
      stepIn_ok_of_some DY.Libsignal.TripleRatchet.exposeSkipped.reachability hN_full.1,
      by rw [show (Step.exposeSkipped skIdx).next tr0 = _ from stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability _ tr0,
             show (shiftStep L₀ Δ (.exposeSkipped skIdx)).next trN = _ from stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability _ trN]
         dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability]
         rw [hN_full.2]
         unfold exposeSkipped
         rw [htr1, htr2, h02]
         exact hr2⟩
  | _ => rw [hev, DY.Traceful.run_failure] at h2; cases h2

private theorem sim_compromise_core {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (p : Participant) (stateIdx : Nat) (k : KeyKind)
    (mkEv : DY.Bytes → PQXDHEvent) (hsh : ∀ sk, shiftPQXDHEvent L₀ Δ (mkEv sk) = mkEv (sh L₀ Δ sk))
    (hdh : ∀ sk, DhNormalized sk → PQXDHEventDhNorm (mkEv sk)) {a : Nat}
    (hrun : ((do let sk ← getKey p stateIdx k; logEvent (mkEv sk); sendMessage sk).run tr0).1 = some a) :
    ∃ rN : Nat,
      ((do let sk ← getKey p (si L₀ Δ stateIdx) k; logEvent (mkEv sk); sendMessage sk).run trN).1 = some rN ∧
      ShiftTraceRel L₀ Δ ((do let sk ← getKey p stateIdx k; logEvent (mkEv sk); sendMessage sk).run tr0).2.val
        ((do let sk ← getKey p (si L₀ Δ stateIdx) k; logEvent (mkEv sk); sendMessage sk).run trN).2.val := by
  obtain ⟨sk, h1, _, htr1⟩ := run_bind_some hrun
  obtain ⟨hSt, hSt_t⟩ := run_getKey_some h1
  rw [hSt_t] at htr1
  have hsk_dh := hr.pqSt_dh stateIdx _ hSt
  obtain ⟨h02, hN1, hN2, hr2⟩ := sim_logSend_pq hr (mkEv sk) sk (hdh sk hsk_dh) hsk_dh
  rw [hsh sk] at hN1 hN2 hr2
  have hN := run_bind_pair (f := fun sk => do logEvent (mkEv sk); sendMessage sk)
    (run_getKey_of (p := p) (i := si L₀ Δ stateIdx) (k := k) (sk := sh L₀ Δ sk) (by rw [hr.pqSt_eq stateIdx, hSt]; rfl)) ⟨hN1, hN2⟩
  exact ⟨_, hN.1, by rw [htr1, h02, hN.2]; exact hr2⟩

private theorem sim_compromiseOPK {L₀ Δ : Nat} {tr0 trN : ExecTrace} {b : Participant} {stateIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.compromiseOPK b stateIdx).ok tr0 = true) :
    SimOk L₀ Δ tr0 trN (.compromiseOPK b stateIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.compromiseOPK.reachability hok
  dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability] at hrun; unfold compromiseOPK at hrun
  obtain ⟨opk, h1, h2, htr⟩ := run_bind_some hrun
  have hSt := run_getKey_some h1
  rw [hSt.2] at h2 htr
  sl_bind _ hnotused h2 htr run_pqGuardTrace_some; have hopk_dh := hr.pqSt_dh stateIdx _ hSt.1
  have hnotusedN : (!DY.Libsignal.PQXDH.opkUsedB trN b (dhPk (sh L₀ Δ opk))) = true := by
    rw [shiftTerm_dhPk, shiftTraceRel_opkUsedB hr b (dhNormalized_dhPk.mpr hopk_dh)]
    exact hnotused.1
  obtain ⟨h02, hN1, hN2, hr2⟩ := sim_logSend_pq hr (.CompromisedOPK b (dhPk opk)) opk (dhNormalized_dhPk.mpr hopk_dh) hopk_dh
  have hsh : shiftPQXDHEvent L₀ Δ (.CompromisedOPK b (dhPk opk)) = .CompromisedOPK b (dhPk (sh L₀ Δ opk)) := by
    simp [shiftPQXDHEvent, shiftTerm_dhPk]
  rw [hsh] at hN1 hN2 hr2
  have hN_full : ((compromiseOPK b (si L₀ Δ stateIdx)).run trN).1 =
        some (trN.append (EvE (.CompromisedOPK b (dhPk (sh L₀ Δ opk))))).length ∧
      ((compromiseOPK b (si L₀ Δ stateIdx)).run trN).2.val =
        (trN.append (EvE (.CompromisedOPK b (dhPk (sh L₀ Δ opk))))).append (NetE (sh L₀ Δ opk)) := by
    unfold compromiseOPK
    exact run_bind_pair (run_getKey_of (p := b) (i := si L₀ Δ stateIdx) (k := .oneTimePrekey)
      (sk := sh L₀ Δ opk) (by rw [hr.pqSt_eq stateIdx, hSt.1]; rfl)) (run_seq_pair (run_pqGuardTrace_of hnotusedN) ⟨hN1, hN2⟩)
  exact ⟨stepIn_preCond_of DY.Libsignal.PQXDH.compromiseOPK.reachability trivial, trivial,
    stepIn_ok_of_some DY.Libsignal.PQXDH.compromiseOPK.reachability hN_full.1,
    by rw [show (Step.compromiseOPK b stateIdx).next tr0 = _ from stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability _ tr0,
           show (shiftStep L₀ Δ (.compromiseOPK b stateIdx)).next trN = _ from stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability _ trN]
       dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability]
       rw [hN_full.2]
       unfold compromiseOPK
       rw [htr, h02]
       exact hr2⟩

private theorem sim_invertDH {L₀ Δ : Nat} {tr0 trN : ExecTrace} {pkIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.invertDH pkIdx).ok tr0 = true) :
    SimOk L₀ Δ tr0 trN (.invertDH pkIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.invertDH.reachability hok
  dsimp only [DY.Libsignal.PQXDH.invertDH.reachability] at hrun; unfold invertDH at hrun
  obtain ⟨_, h1, h2, htr⟩ := run_bind_some hrun
  have hbrk := run_pqGuardTrace_some h1
  rw [hbrk.2] at h2 htr
  sl_bind pk hpk h2 htr run_receiveMessage_some
  cases hex : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
  | none => rw [hex, DY.Traceful.run_failure] at h2; cases h2
  | some sk =>
    rw [hex] at h2 htr
    have hsk_dh := dhNormalized_extractDhSecretKey (dhNormalized_normalizeX25519Key (hr.net_dh pkIdx pk hpk.1)) hex
    have hexN : extractDhSecretKey (DY.X25519.normalizeX25519Key (sh L₀ Δ pk)) = some (sh L₀ Δ sk) := by
      rw [show DY.X25519.normalizeX25519Key (sh L₀ Δ pk) = sh L₀ Δ (DY.X25519.normalizeX25519Key pk) from
        (mapRandIdx_normalizeX25519Key _ _).symm, shiftTerm_extractDhSecretKey, hex]; rfl
    have hN_full : ((invertDH (si L₀ Δ pkIdx)).run trN).1 = some trN.length ∧
        ((invertDH (si L₀ Δ pkIdx)).run trN).2.val = trN.append (NetE (sh L₀ Δ sk)) := by
      unfold invertDH
      refine run_bind_pair (run_pqGuardTrace_of (by rw [shiftTraceRel_brokenDHB hr]; exact hbrk.1))
        (run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq pkIdx, hpk.1]; rfl)) ?_)
      rw [hexN]; exact run_sendMessage_eq (sh L₀ Δ sk) trN
    exact ⟨stepIn_preCond_of DY.Libsignal.PQXDH.invertDH.reachability trivial, trivial,
      stepIn_ok_of_some DY.Libsignal.PQXDH.invertDH.reachability hN_full.1,
      by rw [show (Step.invertDH pkIdx).next tr0 = _ from stepIn_next_eq DY.Libsignal.PQXDH.invertDH.reachability _ tr0,
             show (shiftStep L₀ Δ (.invertDH pkIdx)).next trN = _ from stepIn_next_eq DY.Libsignal.PQXDH.invertDH.reachability _ trN]
         dsimp only [DY.Libsignal.PQXDH.invertDH.reachability]; rw [hN_full.2]; unfold invertDH
         rw [htr, (run_sendMessage_eq sk tr0).2]; exact shiftTraceRel_append_net hr hsk_dh⟩

private theorem sim_invertKEM {L₀ Δ : Nat} {tr0 trN : ExecTrace} {pkIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.invertKEM pkIdx).ok tr0 = true) :
    SimOk L₀ Δ tr0 trN (.invertKEM pkIdx) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.invertKEM.reachability hok
  dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability] at hrun; unfold invertKEM at hrun
  obtain ⟨_, h1, h2, htr⟩ := run_bind_some hrun
  have hbrk := run_pqGuardTrace_some h1
  rw [hbrk.2] at h2 htr
  sl_bind pk hpk h2 htr run_receiveMessage_some; obtain ⟨sk, h5, h6, htr3⟩ := run_bind_some h2
  have hinv : DY.PQKem.invertKemPublicKey pk = some sk := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift] at h5
    rw [DY.Traceful.run_mk] at h5
    exact h5
  have hinv_t : ((liftM (DY.PQKem.invertKemPublicKey pk) : Traceful DY.Bytes).run tr0).2.val = tr0 := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_mk]
  rw [hinv_t] at h6 htr3
  have hsk_dh := dhNormalized_invertKemPublicKey (hr.net_dh pkIdx pk hpk.1) hinv
  have hinvN : ((liftM (DY.PQKem.invertKemPublicKey (sh L₀ Δ pk)) : Traceful DY.Bytes).run trN).1 = some (sh L₀ Δ sk) ∧
      ((liftM (DY.PQKem.invertKemPublicKey (sh L₀ Δ pk)) : Traceful DY.Bytes).run trN).2.val = trN := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_mk, shiftTerm_invertKemPublicKey, hinv]; exact ⟨rfl, rfl⟩
  have hN_full : ((invertKEM (si L₀ Δ pkIdx)).run trN).1 = some trN.length ∧
      ((invertKEM (si L₀ Δ pkIdx)).run trN).2.val = trN.append (NetE (sh L₀ Δ sk)) := by
    unfold invertKEM
    exact run_bind_pair (run_pqGuardTrace_of (by rw [shiftTraceRel_brokenKEMB hr]; exact hbrk.1))
      (run_bind_pair (run_receiveMessage_of (by rw [hr.net_eq pkIdx, hpk.1]; rfl))
        (run_bind_pair hinvN (run_sendMessage_eq (sh L₀ Δ sk) trN)))
  exact ⟨stepIn_preCond_of DY.Libsignal.PQXDH.invertKEM.reachability trivial, trivial,
    stepIn_ok_of_some DY.Libsignal.PQXDH.invertKEM.reachability hN_full.1,
    by rw [show (Step.invertKEM pkIdx).next tr0 = _ from stepIn_next_eq DY.Libsignal.PQXDH.invertKEM.reachability _ tr0,
           show (shiftStep L₀ Δ (.invertKEM pkIdx)).next trN = _ from stepIn_next_eq DY.Libsignal.PQXDH.invertKEM.reachability _ trN]
       dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability]; rw [hN_full.2]; unfold invertKEM
       rw [htr, htr3, (run_sendMessage_eq sk tr0).2]; exact shiftTraceRel_append_net hr hsk_dh⟩

end SimShift

/-! ## 4. Unified `sim_step`, `ModelRunWFN`, and `honestSaltsOfKeygen` Lift -/

/-- Steps that can be shifted forward by `+Δ` (all 17 reachable post-setup steps). -/
@[expose] def IsShiftableStep : Step → Prop
  | .registerIdentity .. | .registerCorruptIdentity ..
  | .genSignedPrekey .. | .genPQPrekey .. | .genOneTimePrekey ..
  | .messageEncryptAbort .. => False
  | _ => True

/-- Unified single-step forward simulation for all 17 shiftable steps. -/
theorem sim_step {L₀ Δ : Nat} {tr0 trN : ExecTrace} {s : Step}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hs : IsShiftableStep s)
    (hpre : s.PreCond tr0) (hloc : s.LocalOk tr0)
    (hok : s.cls ≠ .invisible → s.ok tr0 = true) :
    (shiftStep L₀ Δ s).PreCond trN ∧ (shiftStep L₀ Δ s).LocalOk trN ∧
    (shiftStep L₀ Δ s).ok trN = s.ok tr0 ∧
    ShiftTraceRel L₀ Δ (s.next tr0) ((shiftStep L₀ Δ s).next trN) := by
  have mk : ∀ (h0 : s.ok tr0 = true) (h : SimOk L₀ Δ tr0 trN s),
      (shiftStep L₀ Δ s).PreCond trN ∧ (shiftStep L₀ Δ s).LocalOk trN ∧
      (shiftStep L₀ Δ s).ok trN = s.ok tr0 ∧ ShiftTraceRel L₀ Δ (s.next tr0) ((shiftStep L₀ Δ s).next trN) :=
    fun h0 h => ⟨h.1, h.2.1, by rw [h.2.2.1, h0], h.2.2.2⟩
  cases s with
  | network msg => exact mk (step_network_ok msg tr0) (sim_network hr hpre)
  | registerIdentity _ | registerCorruptIdentity _ _
  | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _
  | messageEncryptAbort _ _ => exact False.elim hs
  | aliceStart _ _ _ _ _ => have ho := hok (by simp [Step.cls]); exact mk ho (sim_aliceStart hr ho)
  | bobStart _ _ _ _ _ _ _ => have ho := hok (by simp [Step.cls]); exact mk ho (sim_bobStart hr ho)
  | messageEncrypt _ _ _ _ =>
    have ho := hok (by simp [Step.cls])
    exact mk ho (sim_messageEncrypt hr hpre hloc ho)
  | messageDecrypt _ _ _ _ _ =>
    have ho := hok (by simp [Step.cls])
    exact mk ho (sim_messageDecrypt hr hpre ho)
  | messageDecryptSkipped _ _ _ _ _ _ =>
    have ho := hok (by simp [Step.cls])
    exact mk ho (sim_messageDecryptSkipped hr hpre ho)
  | exposeKey _ _ _ => have ho := hok (by simp [Step.cls]); exact mk ho (sim_exposeKey hr hloc ho)
  | exposeSpqr _ _ => have ho := hok (by simp [Step.cls]); exact mk ho (sim_exposeSpqr hr hloc ho)
  | exposeSkipped _ =>
    have ho := hok (by simp [Step.cls])
    exact mk ho (sim_exposeSkipped hr hloc ho)
  | compromiseIK p idx =>
    have ho := hok (by simp [Step.cls])
    obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.compromiseIK.reachability ho
    obtain ⟨_, hN1, hr2⟩ := sim_compromise_core hr p idx .identity (fun sk => .CompromisedIK p (dhPk sk))
      (fun sk => by simp [shiftPQXDHEvent, shiftTerm_dhPk]) (fun _ h => dhNormalized_dhPk.mpr h) hrun
    exact mk ho ⟨stepIn_preCond_of DY.Libsignal.PQXDH.compromiseIK.reachability trivial, trivial,
      stepIn_ok_of_some DY.Libsignal.PQXDH.compromiseIK.reachability hN1,
      by
        rw [show (Step.compromiseIK p idx).next tr0 = _ from stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability _ tr0,
            show (shiftStep L₀ Δ (.compromiseIK p idx)).next trN = _ from stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability _ trN]
        exact hr2⟩
  | compromiseSPK b idx =>
    have ho := hok (by simp [Step.cls])
    obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.compromiseSPK.reachability ho
    obtain ⟨_, hN1, hr2⟩ := sim_compromise_core hr b idx .signedPrekey (fun sk => .CompromisedSPK b (dhPk sk))
      (fun sk => by simp [shiftPQXDHEvent, shiftTerm_dhPk]) (fun _ h => dhNormalized_dhPk.mpr h) hrun
    exact mk ho ⟨stepIn_preCond_of DY.Libsignal.PQXDH.compromiseSPK.reachability trivial, trivial,
      stepIn_ok_of_some DY.Libsignal.PQXDH.compromiseSPK.reachability hN1,
      by
        rw [show (Step.compromiseSPK b idx).next tr0 = _ from stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability _ tr0,
            show (shiftStep L₀ Δ (.compromiseSPK b idx)).next trN = _ from stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability _ trN]
        exact hr2⟩
  | compromisePQSPK b idx =>
    have ho := hok (by simp [Step.cls])
    obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.compromisePQSPK.reachability ho
    obtain ⟨_, hN1, hr2⟩ := sim_compromise_core hr b idx .pqPrekey (fun sk => .CompromisedPQSPK b (kemPk sk))
      (fun sk => by simp [shiftPQXDHEvent, shiftTerm_kemPk]) (fun _ h => dhNormalized_kemPk.mpr h) hrun
    exact mk ho ⟨stepIn_preCond_of DY.Libsignal.PQXDH.compromisePQSPK.reachability trivial, trivial,
      stepIn_ok_of_some DY.Libsignal.PQXDH.compromisePQSPK.reachability hN1,
      by
        rw [show (Step.compromisePQSPK b idx).next tr0 = _ from stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability _ tr0,
            show (shiftStep L₀ Δ (.compromisePQSPK b idx)).next trN = _ from stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability _ trN]
        exact hr2⟩
  | compromiseOPK _ _ => have ho := hok (by simp [Step.cls]); exact mk ho (sim_compromiseOPK hr ho)
  | breakDH =>
    exact mk (stepIn_ok_of_some DY.Libsignal.PQXDH.breakDH.reachability (run_logEvent_eq PQXDHEvent.BrokenDH tr0).1)
      ⟨stepIn_preCond_of DY.Libsignal.PQXDH.breakDH.reachability trivial, trivial,
       stepIn_ok_of_some DY.Libsignal.PQXDH.breakDH.reachability (run_logEvent_eq PQXDHEvent.BrokenDH trN).1,
       by rw [show Step.breakDH.next tr0 = _ from stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () tr0,
              show (shiftStep L₀ Δ .breakDH).next trN = _ from stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () trN]
          dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, breakDH]
          rw [(run_logEvent_eq PQXDHEvent.BrokenDH tr0).2, (run_logEvent_eq PQXDHEvent.BrokenDH trN).2]
          exact shiftTraceRel_append_pqEv hr (ev := .BrokenDH) trivial⟩
  | breakKEM =>
    exact mk (stepIn_ok_of_some DY.Libsignal.PQXDH.breakKEM.reachability (run_logEvent_eq PQXDHEvent.BrokenKEM tr0).1)
      ⟨stepIn_preCond_of DY.Libsignal.PQXDH.breakKEM.reachability trivial, trivial,
       stepIn_ok_of_some DY.Libsignal.PQXDH.breakKEM.reachability (run_logEvent_eq PQXDHEvent.BrokenKEM trN).1,
       by rw [show Step.breakKEM.next tr0 = _ from stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () tr0,
              show (shiftStep L₀ Δ .breakKEM).next trN = _ from stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () trN]
          dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, breakKEM]
          rw [(run_logEvent_eq PQXDHEvent.BrokenKEM tr0).2, (run_logEvent_eq PQXDHEvent.BrokenKEM trN).2]
          exact shiftTraceRel_append_pqEv hr (ev := .BrokenKEM) trivial⟩
  | invertDH _ => have ho := hok (by simp [Step.cls]); exact mk ho (sim_invertDH hr ho)
  | invertKEM _ => have ho := hok (by simp [Step.cls]); exact mk ho (sim_invertKEM hr ho)

/-- All steps in `ss` are shiftable and every non-invisible step succeeds along `tr0`. -/
@[expose] def StepsShiftOk : List Step → ExecTrace → Prop
  | [], _ => True
  | s :: ss, tr0 => IsShiftableStep s ∧ (s.cls ≠ .invisible → s.ok tr0 = true) ∧ StepsShiftOk ss (s.next tr0)

theorem stepsShiftOk_append {ss₁ ss₂ : List Step} {tr0 : ExecTrace} :
    StepsShiftOk (ss₁ ++ ss₂) tr0 ↔ StepsShiftOk ss₁ tr0 ∧ StepsShiftOk ss₂ (runSteps ss₁ tr0) := by
  induction ss₁ generalizing tr0 with
  | nil => simp [StepsShiftOk, runSteps]
  | cons s ss ih => simp only [List.cons_append, StepsShiftOk, runSteps, ih, and_assoc]

/-- Lockstep multi-step simulation: preserves `StepsWF` and `ShiftTraceRel` across `runSteps`. -/
theorem sim_steps {L₀ Δ : Nat} :
    ∀ (ss : List Step) {tr0 trN : ExecTrace},
      ShiftTraceRel L₀ Δ tr0 trN → StepsWF ss tr0 → StepsShiftOk ss tr0 →
      StepsWF (ss.map (shiftStep L₀ Δ)) trN ∧
      ShiftTraceRel L₀ Δ (runSteps ss tr0) (runSteps (ss.map (shiftStep L₀ Δ)) trN)
  | [], _, _, hr, _, _ => ⟨trivial, hr⟩
  | _ :: ss, _, _, hr, ⟨hpre, hloc, hwf⟩, ⟨hsh, hok, hrest⟩ =>
    let ⟨hpreN, hlocN, _, hr'⟩ := sim_step hr hsh hpre hloc hok
    let ⟨hwfN, hfin⟩ := sim_steps ss hr' hwf hrest
    ⟨⟨hpreN, hlocN, hwfN⟩, hfin⟩

/-- Per-index `ok` preservation along a shifted run. -/
theorem sim_steps_ok_at {L₀ Δ : Nat} :
    ∀ (ss : List Step) {tr0 trN : ExecTrace} (i : Nat) (s : Step),
      ShiftTraceRel L₀ Δ tr0 trN → StepsWF ss tr0 → StepsShiftOk ss tr0 →
      ss[i]? = some s →
      (shiftStep L₀ Δ s).ok (runSteps ((ss.take i).map (shiftStep L₀ Δ)) trN) = s.ok (runSteps (ss.take i) tr0)
  | [], _, _, _, _, _, _, _, h => by simp at h
  | s₀ :: ss, tr0, trN, 0, s, hr, ⟨hpre, hloc, _⟩, ⟨hsh, hok, _⟩, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    exact (sim_step hr hsh hpre hloc hok).2.2.1
  | s₀ :: ss, tr0, trN, i + 1, s, hr, ⟨hpre, hloc, hwf⟩, ⟨hsh, hok, hrest⟩, hget => by
    simp only [List.getElem?_cons_succ] at hget
    exact sim_steps_ok_at ss i s (sim_step hr hsh hpre hloc hok).2.2.2 hwf hrest hget

theorem stepsStateFaithfulN_of_shift {ks : KeygenSetup} {r0 : ProtocolSetup} {ss : List Step}
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hwf : StepsWF ss (setupTrace r0)) (hsh : StepsShiftOk ss (setupTrace r0))
    (hsf : StepsStateFaithful r0 ss) :
    StepsStateFaithfulN ks (ss.map (shiftStep (baseLen r0.withOpk) (extraDelta r0.withOpk))) := by
  let L₀ := baseLen r0.withOpk; let Δ := extraDelta r0.withOpk
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  intro i j siN sjN p kN b hij hsiN hsjN hload1 hokN hload2
  rw [List.getElem?_map] at hsiN hsjN
  obtain ⟨si, hsi, rfl⟩ := Option.map_eq_some_iff.mp hsiN
  obtain ⟨sj, hsj, rfl⟩ := Option.map_eq_some_iff.mp hsjN
  rw [shiftStep_stateLoad?] at hload1 hload2
  obtain ⟨⟨p1, k1, b1⟩, hl1, heq1⟩ := Option.map_eq_some_iff.mp hload1
  obtain ⟨⟨p2, k2, b2⟩, hl2, heq2⟩ := Option.map_eq_some_iff.mp hload2
  simp only [Prod.mk.injEq] at heq1 heq2
  rcases heq1 with ⟨rfl, rfl, rfl⟩; rcases heq2 with ⟨rfl, hk2, rfl⟩
  have hk_same : k2 = k1 := shiftIdx_inj hk2; subst hk_same
  have hok0 : si.ok (runTrace r0 (ss.take i)) = true := by
    unfold runTraceN at hokN; rw [List.map_take.symm] at hokN
    unfold runTrace; rw [← sim_steps_ok_at ss i si hsetup hwf hsh hsi]; exact hokN
  exact hsf i j si sj _ _ _ hij hsi hsj hl1 hok0 hl2

/-- Lifts legacy `ModelRunWF r0 ss` to `ModelRunWFN ks (ss.map (shiftStep L₀ Δ))`! -/
theorem modelRunWFN_of_shift {ks : KeygenSetup} {r0 : ProtocolSetup} {ss : List Step}
    (hKwf : KeygenSetupWF ks)
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hrun : ModelRunWF r0 ss) (hsh : StepsShiftOk ss (setupTrace r0)) :
    ModelRunWFN ks (ss.map (shiftStep (baseLen r0.withOpk) (extraDelta r0.withOpk))) :=
  ⟨Symbolic.Proofs.Keygen.MultiKeySetup.setupRandomsN_length ks hKwf,
   Symbolic.Proofs.Keygen.MultiKeySetup.setupTraceN_reachable ks hKwf,
   (sim_steps ss (shiftTraceRel_setup ks r0 hA hB hNe hnA hnB) hrun.2.2.1 hsh).1,
   stepsStateFaithfulN_of_shift hA hB hNe hnA hnB hrun.2.2.1 hsh hrun.2.2.2⟩

/-- `publishedSpqrKey?` commutes with `shiftStep L₀ Δ`. -/
theorem publishedSpqrKey?_shiftStep {L₀ Δ : Nat} {tr0 trN : ExecTrace} {s : Step}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hr' : ShiftTraceRel L₀ Δ (s.next tr0) ((shiftStep L₀ Δ s).next trN)) :
    (shiftStep L₀ Δ s).publishedSpqrKey? trN = (s.publishedSpqrKey? tr0).map (shiftTerm L₀ Δ) := by
  cases s with
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    dsimp only [Step.publishedSpqrKey?, shiftStep, encryptAbortAfterSpqrIdx, encryptOwnSpqrKeyIdx]
    have hab : shiftIdx L₀ Δ (tr0.length + 3) = trN.length + 3 := by
      rw [shiftIdx_of_ge (by have := hr.len0_ge; omega), hr.lenN_eq]; omega
    have hown : shiftIdx L₀ Δ (tr0.length + 2) = trN.length + 2 := by
      rw [shiftIdx_of_ge (by have := hr.len0_ge; omega), hr.lenN_eq]; omega
    by_cases h : pqIdx = tr0.length + 3
    · subst h; rw [hab]; simp
    · have hne : shiftIdx L₀ Δ pqIdx ≠ trN.length + 3 := fun he => h (shiftIdx_inj (he.trans hab.symm))
      simp only [h, hne, ↓reduceIte]; rw [← hown]; exact hr'.net_eq (tr0.length + 2)
  | _ => rfl

/-- `honestKeysOfKg` commutes with `shiftStep L₀ Δ`. -/
theorem honestKeysOfKg_shiftStep {L₀ Δ : Nat} :
    ∀ (ss : List Step) {tr0 trN : ExecTrace},
      ShiftTraceRel L₀ Δ tr0 trN → StepsWF ss tr0 → StepsShiftOk ss tr0 →
      honestKeysOfKg trN (ss.map (shiftStep L₀ Δ)) = (honestKeysOf tr0 ss).map (shiftTerm L₀ Δ)
  | [], _, _, _, _, _ => rfl
  | s :: ss, tr0, trN, hr, ⟨hpre, hloc, hwf⟩, ⟨hsh, hok, hrest⟩ => by
    have ⟨_, _, _, hr'⟩ := sim_step hr hsh hpre hloc hok
    simp only [List.map_cons, honestKeysOfKg, honestKeysOf, List.map_append]
    rw [publishedSpqrKey?_shiftStep hr hr', honestKeysOfKg_shiftStep ss hr' hwf hrest]
    cases s.publishedSpqrKey? tr0 <;> rfl

/-- `honestSaltsOfKeygen` equals `(honestSaltsOf r0 ss).map (shiftTerm L₀ Δ)`. -/
theorem honestSaltsOfKeygen_shiftStep {ks : KeygenSetup} {r0 : ProtocolSetup} {ss : List Step}
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hwf : StepsWF ss (setupTrace r0)) (hsh : StepsShiftOk ss (setupTrace r0)) :
    honestSaltsOfKeygen ks (ss.map (shiftStep (baseLen r0.withOpk) (extraDelta r0.withOpk))) =
      (honestSaltsOf r0 ss).map (shiftTerm (baseLen r0.withOpk) (extraDelta r0.withOpk)) := by
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  unfold honestSaltsOfKeygen honestSaltsOf; simp only [List.map_cons]
  have hzero : shiftTerm (baseLen r0.withOpk) (extraDelta r0.withOpk) DY.Spqr.zeroKey = DY.Spqr.zeroKey :=
    ShiftLiftCore.mapRandIdx_lit _ _
  rw [hzero, honestKeysOfKg_shiftStep ss hsetup hwf hsh]

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep
