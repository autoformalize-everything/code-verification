/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Trace Shift Relation, Attacker Knowledge Lift, and Query Commutation (`ShiftLiftTrace`)

Defines the forward `+Δ` shift on steps, visibility entries, local states, and protocol events,
proves `DhNormalized` closure under protocol operations and `AttackerKnows`, establishes the
trace relation `ShiftTraceRel L₀ Δ tr0 trN` on `setupTrace` / `setupTraceN` and under single-entry
lockstep appends, lifts `AttackerKnows` unconditionally (`shiftTerm_attackerKnows`), and proves
exact commutation of all composed-model trace queries and `stepView`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles HandshakeKeys PQXDHEvent PQXDHState PreKeyMsgHandles
   agree encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState KeyComponent MessageKeys RecvChain SessionInfo TREvent TRSignalMsg TRState
   chainKeyAt computeMac consumeMessageKey createChain findRecvChain initAliceState initBobState
   isCurrentSnapshot isSkippedChainCurrent kdfCk parseTrSignalMsg pushRecvChain recvHalfStep
   setRecvChain skippedKeyUsedB skippedSeeds trHonestWireMsg trMsgKeys)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step VisByteLayout VisEntry aliceDraws aliceVis bobDoneBaseKeys bobOpkPk bobVis
   decVis encDraws encSendEntry encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx eventIdx exposures
   lastSent newIndices newRandoms pendingPreKey pqExposureAt randTerm received receivedPlaintext
   rngEntry sessionBaseKeys sessionHandshakeEvents sessionHasDecrypted setupTrace stepView
   storedStates trExposureAt)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup bobDoneBaseKeysKg bobDoneLrBaseKeysKg bobDonePqPksKg setupTraceN storedStatesN)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
  (at?_append_cases at?_append_eq at?_append_of_lt baseAttackerKnows_append_cEv
   baseAttackerKnows_append_ev baseAttackerKnows_append_net baseAttackerKnows_append_rnd
   baseAttackerKnows_append_st baseAttackerKnows_append_trEv baseAttackerKnows_append_trSt proj_inj)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE StE at?_append_eq_of_proj setupTr4 setupTr5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (appendGenPq appendGenPq_at?_lt appendGenSpk appendGenSpk_at?_lt baseLen extraDelta
   setupTraceNExplicit setupTraceN_at?_lt setupTraceN_eq_explicit setupTraceN_length_eq
   setupTrace_eq_explicit setupTrace_length_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd (attackerKnows_concat)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
  (AlgHomCore AlgPredCore pred_normalizeX25519Key pred_parseTrSignalMsg pred_spqrRecv pred_spqrSend
   pred_x25519TorsionVariant)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (composed_attackerKnows_ind kemDecap_eq_some_iff)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized dhNormalized_concat dhNormalized_dh dhNormalized_dhPk dhNormalized_dh_pack
   dhNormalized_kdf dhNormalized_kemEncap dhNormalized_kemPk dhNormalized_kemRej dhNormalized_kemSS
   dhNormalized_lit dhNormalized_mapRandIdx dhNormalized_randTerm dhNormalized_sign
   dhNormalized_spqrChainKey dhNormalized_spqrInit dhNormalized_spqrRecvKey dhNormalized_spqrRecvSt
   dhNormalized_spqrSendKey dhNormalized_spqrSendMsg dhNormalized_spqrSendSt dhNormalized_sym
   dhNormalized_trWire dhNormalized_trunc dhNormalized_var dhNormalized_vk
   mapRandIdx mapRandIdx_agree mapRandIdx_chainKeyAt mapRandIdx_computeMac mapRandIdx_concat
   mapRandIdx_createChain mapRandIdx_dh mapRandIdx_dhPk mapRandIdx_encodeEC mapRandIdx_encodeKEM
   mapRandIdx_kdf mapRandIdx_kdfCk mapRandIdx_kemEncap mapRandIdx_kemPk mapRandIdx_kemRej
   mapRandIdx_kemSS mapRandIdx_lit mapRandIdx_literalToBytes mapRandIdx_normalizeX25519Key
   mapRandIdx_pqxdhIkm mapRandIdx_randTerm mapRandIdx_serializedIk mapRandIdx_sign
   mapRandIdx_spqrChainKey mapRandIdx_spqrInit mapRandIdx_spqrRecv mapRandIdx_spqrRecvKey
   mapRandIdx_spqrRecvSt mapRandIdx_spqrSend mapRandIdx_spqrSendKey mapRandIdx_spqrSendMsg
   mapRandIdx_spqrSendSt mapRandIdx_sym mapRandIdx_trHonestWireMsg mapRandIdx_trMsgKeys
   mapRandIdx_trWire mapRandIdx_trunc mapRandIdx_var mapRandIdx_vk
   shiftDRState shiftHandshakeKeys shiftIdx shiftIdx_inj shiftIdx_of_ge shiftIdx_of_lt
   shiftRecvChain shiftSessionInfo shiftTRSignalMsg shiftTRState shiftTerm
   shiftTerm_inj_of_dhNormalized shiftTerm_pqxdhKdf unshiftIdx_shiftIdx)

/-! ## 1. `+Δ` Shift Maps on Steps, Visibility Entries, States, and Events -/

@[expose] def shiftKeyComponent (L₀ Δ : Nat) : KeyComponent → KeyComponent
  | .rk => .rk
  | .dhs => .dhs
  | .cks => .cks
  | .ckr pk => .ckr (shiftTerm L₀ Δ pk)

@[expose] def shiftBundleHandles (L₀ Δ : Nat) (h : BundleHandles) : BundleHandles where
  spk := shiftIdx L₀ Δ h.spk
  spkSig := shiftIdx L₀ Δ h.spkSig
  pqpk := shiftIdx L₀ Δ h.pqpk
  pqpkSig := shiftIdx L₀ Δ h.pqpkSig
  opk := h.opk.map (shiftIdx L₀ Δ)

@[expose] def shiftBobKeyHandles (L₀ Δ : Nat) (kh : BobKeyHandles) : BobKeyHandles where
  ik := shiftIdx L₀ Δ kh.ik
  spk := shiftIdx L₀ Δ kh.spk
  pqspk := shiftIdx L₀ Δ kh.pqspk
  opk := kh.opk.map (shiftIdx L₀ Δ)

@[expose] def shiftPreKeyMsgHandles (L₀ Δ : Nat) (mh : PreKeyMsgHandles) : PreKeyMsgHandles where
  ek := shiftIdx L₀ Δ mh.ek
  ct := shiftIdx L₀ Δ mh.ct
  msg := shiftIdx L₀ Δ mh.msg

@[expose] def shiftStep (L₀ Δ : Nat) : Step → Step
  | .network msg => .network (shiftTerm L₀ Δ msg)
  | .registerIdentity p => .registerIdentity p
  | .registerCorruptIdentity p skIdx => .registerCorruptIdentity p (shiftIdx L₀ Δ skIdx)
  | .genSignedPrekey b i => .genSignedPrekey b (shiftIdx L₀ Δ i)
  | .genPQPrekey b i => .genPQPrekey b (shiftIdx L₀ Δ i)
  | .genOneTimePrekey b => .genOneTimePrekey b
  | .aliceStart a b idStateIdx regIdxB h =>
    .aliceStart a b (shiftIdx L₀ Δ idStateIdx) (shiftIdx L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)
  | .bobStart b a kh regIdxA mh pqIdx spqrMsgIdx =>
    .bobStart b a (shiftBobKeyHandles L₀ Δ kh) (shiftIdx L₀ Δ regIdxA)
      (shiftPreKeyMsgHandles L₀ Δ mh) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx
  | .messageEncrypt me stateIdx coinsLen pqIdx =>
    .messageEncrypt me (shiftIdx L₀ Δ stateIdx) coinsLen (shiftIdx L₀ Δ pqIdx)
  | .messageEncryptAbort me stateIdx => .messageEncryptAbort me (shiftIdx L₀ Δ stateIdx)
  | .messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    .messageDecrypt me (shiftIdx L₀ Δ stateIdx) (shiftIdx L₀ Δ msgIdx) (shiftIdx L₀ Δ pqIdx)
      spqrMsgIdx
  | .messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    .messageDecryptSkipped me (shiftIdx L₀ Δ stateIdx) (shiftIdx L₀ Δ msgIdx)
      (shiftIdx L₀ Δ skIdx) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx
  | .exposeKey me stateIdx k =>
    .exposeKey me (shiftIdx L₀ Δ stateIdx) (shiftKeyComponent L₀ Δ k)
  | .exposeSpqr me stateIdx => .exposeSpqr me (shiftIdx L₀ Δ stateIdx)
  | .exposeSkipped skIdx => .exposeSkipped (shiftIdx L₀ Δ skIdx)
  | .compromiseIK p stateIdx => .compromiseIK p (shiftIdx L₀ Δ stateIdx)
  | .compromiseSPK b stateIdx => .compromiseSPK b (shiftIdx L₀ Δ stateIdx)
  | .compromisePQSPK b stateIdx => .compromisePQSPK b (shiftIdx L₀ Δ stateIdx)
  | .compromiseOPK b stateIdx => .compromiseOPK b (shiftIdx L₀ Δ stateIdx)
  | .breakDH => .breakDH
  | .breakKEM => .breakKEM
  | .invertDH pkIdx => .invertDH (shiftIdx L₀ Δ pkIdx)
  | .invertKEM pkIdx => .invertKEM (shiftIdx L₀ Δ pkIdx)

@[expose] def shiftVisLayout (L₀ Δ : Nat) : VisByteLayout → VisByteLayout
  | .preKeyInner eks => .preKeyInner (eks.map (shiftTerm L₀ Δ))
  | l => l

@[expose] def shiftVisEntry (L₀ Δ : Nat) (v : VisEntry) : VisEntry :=
  { kind := v.kind
    terms := v.terms.map (shiftTerm L₀ Δ)
    layout := shiftVisLayout L₀ Δ v.layout
    anchor := v.anchor.map (shiftIdx L₀ Δ) }

@[expose] def shiftLocalTR (L₀ Δ : Nat) (ls : DY.PersistentLocalState.LocalState TRState) :
    DY.PersistentLocalState.LocalState TRState :=
  { ls with state := shiftTRState L₀ Δ ls.state }

@[expose] def shiftLocalPQXDH (L₀ Δ : Nat) (ls : DY.PersistentLocalState.LocalState PQXDHState) :
    DY.PersistentLocalState.LocalState PQXDHState :=
  { ls with state := { ls.state with sk := shiftTerm L₀ Δ ls.state.sk } }

@[expose] def shiftPQXDHEvent (L₀ Δ : Nat) : PQXDHEvent → PQXDHEvent
  | .IdentityRegistered p ik vk hon =>
    .IdentityRegistered p (shiftTerm L₀ Δ ik) (shiftTerm L₀ Δ vk) hon
  | .SignedPrekeyPublished b spk => .SignedPrekeyPublished b (shiftTerm L₀ Δ spk)
  | .PQPrekeyPublished b pq => .PQPrekeyPublished b (shiftTerm L₀ Δ pq)
  | .OneTimePrekeyPublished b opk => .OneTimePrekeyPublished b (shiftTerm L₀ Δ opk)
  | .AliceDone a b ikA ikB spk pqpk opk ek ct keys =>
    .AliceDone a b (shiftTerm L₀ Δ ikA) (shiftTerm L₀ Δ ikB) (shiftTerm L₀ Δ spk)
      (shiftTerm L₀ Δ pqpk) (opk.map (shiftTerm L₀ Δ)) (shiftTerm L₀ Δ ek) (shiftTerm L₀ Δ ct)
      (shiftHandshakeKeys L₀ Δ keys)
  | .BobDone b a ikB ikA spk pqpk opk ek ct keys =>
    .BobDone b a (shiftTerm L₀ Δ ikB) (shiftTerm L₀ Δ ikA) (shiftTerm L₀ Δ spk)
      (shiftTerm L₀ Δ pqpk) (opk.map (shiftTerm L₀ Δ)) (shiftTerm L₀ Δ ek) (shiftTerm L₀ Δ ct)
      (shiftHandshakeKeys L₀ Δ keys)
  | .CompromisedIK p ik => .CompromisedIK p (shiftTerm L₀ Δ ik)
  | .CompromisedSPK b spk => .CompromisedSPK b (shiftTerm L₀ Δ spk)
  | .CompromisedPQSPK b pq => .CompromisedPQSPK b (shiftTerm L₀ Δ pq)
  | .CompromisedOPK b opk => .CompromisedOPK b (shiftTerm L₀ Δ opk)
  | .BrokenDH => .BrokenDH
  | .BrokenKEM => .BrokenKEM
  | .OPKUsed b opk => .OPKUsed b (shiftTerm L₀ Δ opk)

@[expose] def shiftTREvent (L₀ Δ : Nat) : TREvent → TREvent
  | .InitSession a b pkA pkB => .InitSession a b (shiftTerm L₀ Δ pkA) (shiftTerm L₀ Δ pkB)
  | .Sent me peer pk n m => .Sent me peer (shiftTerm L₀ Δ pk) n (shiftTerm L₀ Δ m)
  | .Received me peer pk n m => .Received me peer (shiftTerm L₀ Δ pk) n (shiftTerm L₀ Δ m)
  | .DHRatchet me peer theirPk myPk =>
    .DHRatchet me peer (shiftTerm L₀ Δ theirPk) (shiftTerm L₀ Δ myPk)
  | .ExposedRK s rk rIdx => .ExposedRK (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ rk) rIdx
  | .ExposedDHs s dhs rIdx => .ExposedDHs (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ dhs) rIdx
  | .ExposedCKs s ck n rIdx => .ExposedCKs (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ ck) n rIdx
  | .ExposedCKr s ck n rIdx => .ExposedCKr (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ ck) n rIdx
  | .ExposedMK s seed n rIdx => .ExposedMK (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ seed) n rIdx
  | .ExposedSpqr s spqr rIdx => .ExposedSpqr (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ spqr) rIdx
  | .HonestDH s dhs rIdx => .HonestDH (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ dhs) rIdx
  | .MessageKey s dir seed pqSalt n rIdx parentIdx =>
    .MessageKey (shiftSessionInfo L₀ Δ s) dir (shiftTerm L₀ Δ seed) (shiftTerm L₀ Δ pqSalt) n rIdx
      (shiftIdx L₀ Δ parentIdx)
  | .SkippedKeyStored s pk n seed rIdx srcIdx =>
    .SkippedKeyStored (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ pk) n (shiftTerm L₀ Δ seed) rIdx
      (shiftIdx L₀ Δ srcIdx)
  | .SkippedKeyUsed s skIdx => .SkippedKeyUsed (shiftSessionInfo L₀ Δ s) (shiftIdx L₀ Δ skIdx)

@[expose] def shiftComposedEvent (L₀ Δ : Nat) : ComposedEvent → ComposedEvent
  | .HandshakeSession s d => .HandshakeSession (shiftSessionInfo L₀ Δ s) (shiftIdx L₀ Δ d)

theorem shiftStep_cls (L₀ Δ : Nat) (s : Step) : (shiftStep L₀ Δ s).cls = s.cls := by
  cases s <;> rfl

theorem shiftStep_party? (L₀ Δ : Nat) (s : Step) : (shiftStep L₀ Δ s).party? = s.party? := by
  cases s <;> rfl

theorem shiftStep_stateLoad? (L₀ Δ : Nat) (s : Step) :
    (shiftStep L₀ Δ s).stateLoad? =
      s.stateLoad?.map (fun x => (x.1, shiftIdx L₀ Δ x.2.1, x.2.2)) := by
  cases s <;> rfl

theorem shiftStep_decryptMsgIdx? (L₀ Δ : Nat) (s : Step) :
    (shiftStep L₀ Δ s).decryptMsgIdx? = s.decryptMsgIdx?.map (shiftIdx L₀ Δ) := by
  cases s <;> rfl

theorem shiftSessionInfo_inj (L₀ Δ : Nat) {s₁ s₂ : SessionInfo}
    (h1 : DhNormalized s₁.sid) (h2 : DhNormalized s₂.sid)
    (heq : shiftSessionInfo L₀ Δ s₁ = shiftSessionInfo L₀ Δ s₂) : s₁ = s₂ := by
  cases s₁; cases s₂
  unfold shiftSessionInfo at heq
  injection heq with hsid hinit hme hpeer
  have := shiftTerm_inj_of_dhNormalized L₀ Δ h1 h2 hsid
  subst this; subst hinit; subst hme; subst hpeer; rfl

theorem shiftTRState_sessionInfo (L₀ Δ : Nat) (st : TRState) (me : Participant) :
    (shiftTRState L₀ Δ st).sessionInfo me = shiftSessionInfo L₀ Δ (st.sessionInfo me) := rfl

/-! ## 2. `DhNormalized` Closure for Protocol Operations and `AttackerKnows` -/

private theorem dhNormalized_algCore : AlgPredCore DhNormalized where
  lit := dhNormalized_lit
  concat hl hr := dhNormalized_concat.mpr ⟨hl, hr⟩
  kdf ha hb := dhNormalized_kdf.mpr ⟨ha, hb⟩
  trunc ha := dhNormalized_trunc.mpr ha

theorem dhNormalized_normalizeX25519Key {t : DY.Bytes} (ht : DhNormalized t) :
    DhNormalized (DY.X25519.normalizeX25519Key t) :=
  pred_normalizeX25519Key (fun h => dhNormalized_var.mp h) ht

theorem dhNormalized_agree {a b : DY.Bytes} (ha : DhNormalized a) (hb : DhNormalized b) :
    DhNormalized (agree a b) :=
  dhNormalized_dh (dhNormalized_normalizeX25519Key ha) hb

theorem dhNormalized_encodeEC {k : DY.Bytes} (hk : DhNormalized k) : DhNormalized (encodeEC k) :=
  dhNormalized_algCore.encodeEC_ok hk

theorem dhNormalized_encodeKEM {k : DY.Bytes} (hk : DhNormalized k) : DhNormalized (encodeKEM k) :=
  dhNormalized_algCore.encodeKEM_ok hk

theorem dhNormalized_serializedIk {k : DY.Bytes} (hk : DhNormalized k) :
    DhNormalized (serializedIk k) := dhNormalized_algCore.serializedIk_ok hk

theorem dhNormalized_pqxdhIkm {d1 d2 d3 : DY.Bytes} {d4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : DhNormalized d1) (h2 : DhNormalized d2) (h3 : DhNormalized d3)
    (h4 : ∀ x, d4 = some x → DhNormalized x) (hss : DhNormalized ss) :
    DhNormalized (pqxdhIkm d1 d2 d3 d4 ss) :=
  dhNormalized_algCore.pqxdhIkm_ok h1 h2 h3 h4 hss

theorem dhNormalized_hkdfBlock1 {prk info : DY.Bytes} (hp : DhNormalized prk) (hi : DhNormalized info) :
    DhNormalized (DY.Libsignal.TripleRatchet.hkdfBlock1 prk info) :=
  dhNormalized_algCore.hkdfBlock1_ok hp hi

theorem dhNormalized_hkdfBlock2 {prk info : DY.Bytes} (hp : DhNormalized prk) (hi : DhNormalized info) :
    DhNormalized (DY.Libsignal.TripleRatchet.hkdfBlock2 prk info) :=
  dhNormalized_algCore.hkdfBlock2_ok hp hi

theorem dhNormalized_hkdfBlock3 {prk info : DY.Bytes} (hp : DhNormalized prk) (hi : DhNormalized info) :
    DhNormalized (DY.Libsignal.TripleRatchet.hkdfBlock3 prk info) :=
  dhNormalized_algCore.hkdfBlock3_ok hp hi

theorem dhNormalized_pqxdhKdf {ikm : DY.Bytes} (h : DhNormalized ikm) :
    DhNormalized (pqxdhKdf ikm).rk ∧ DhNormalized (pqxdhKdf ikm).ck ∧ DhNormalized (pqxdhKdf ikm).pqr :=
  dhNormalized_algCore.pqxdhKdf_ok h

theorem dhNormalized_createChain {rk theirPk ourSk : DY.Bytes}
    (hrk : DhNormalized rk) (hpk : DhNormalized theirPk) (hsk : DhNormalized ourSk) :
    DhNormalized (createChain rk theirPk ourSk).1 ∧ DhNormalized (createChain rk theirPk ourSk).2 :=
  dhNormalized_algCore.kdfRk_ok hrk (dhNormalized_agree hpk hsk)

theorem dhNormalized_kdfCk {ck : DY.Bytes} (h : DhNormalized ck) :
    DhNormalized (kdfCk ck).1 ∧ DhNormalized (kdfCk ck).2 :=
  dhNormalized_algCore.kdfCk_ok h

theorem dhNormalized_chainKeyAt {ck : DY.Bytes} (h : DhNormalized ck) :
    ∀ n, DhNormalized (chainKeyAt ck n) :=
  dhNormalized_algCore.chainKeyAt_ok h

theorem dhNormalized_trMsgKeys {pqSalt seed : DY.Bytes}
    (hpq : DhNormalized pqSalt) (hs : DhNormalized seed) :
    DhNormalized (trMsgKeys pqSalt seed).cipherKey ∧
    DhNormalized (trMsgKeys pqSalt seed).macKey ∧
    DhNormalized (trMsgKeys pqSalt seed).iv :=
  dhNormalized_algCore.trMsgKeys_ok hpq hs

theorem dhNormalized_computeMac {mk sIk rIk w : DY.Bytes}
    (h1 : DhNormalized mk) (h2 : DhNormalized sIk) (h3 : DhNormalized rIk) (h4 : DhNormalized w) :
    DhNormalized (computeMac mk sIk rIk w) :=
  dhNormalized_algCore.computeMac_ok h1 h2 h3 h4

theorem dhNormalized_spqrSend {st coins : DY.Bytes} (h1 : DhNormalized st) (h2 : DhNormalized coins) :
    DhNormalized (DY.Spqr.spqrSend st coins).1 ∧
    DhNormalized (DY.Spqr.spqrSend st coins).2.1 ∧
    DhNormalized (DY.Spqr.spqrSend st coins).2.2 :=
  pred_spqrSend dhNormalized_lit (fun h => dhNormalized_spqrInit.mp h)
    (fun h1 h2 => dhNormalized_spqrSendSt.mpr ⟨h1, h2⟩)
    (fun h1 h2 => dhNormalized_spqrSendKey.mpr ⟨h1, h2⟩)
    (fun h1 h2 => dhNormalized_spqrSendMsg.mpr ⟨h1, h2⟩)
    (fun h1 h2 h3 => dhNormalized_spqrChainKey.mpr ⟨h1, h2, h3⟩) h1 h2

theorem dhNormalized_spqrRecv {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (h1 : DhNormalized st) (h2 : DhNormalized msg) (hr : DY.Spqr.spqrRecv st msg idx = some r) :
    DhNormalized r.1 ∧ DhNormalized r.2 :=
  pred_spqrRecv dhNormalized_lit (fun h => dhNormalized_spqrInit.mp h)
    (fun h1 h2 => dhNormalized_spqrRecvSt.mpr ⟨h1, h2⟩)
    (fun h1 h2 => dhNormalized_spqrRecvKey.mpr ⟨h1, h2⟩)
    (fun h1 h2 h3 => dhNormalized_spqrChainKey.mpr ⟨h1, h2, h3⟩) h1 h2 hr

theorem dhNormalized_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : DhNormalized t) (hp : parseTrSignalMsg t = some msg) :
    DhNormalized msg.wire ∧ DhNormalized msg.mac ∧ DhNormalized msg.ratchetKey ∧
    DhNormalized msg.ciphertext ∧ DhNormalized msg.pqRatchet :=
  pred_parseTrSignalMsg (P := DhNormalized)
    (fun h => dhNormalized_concat.mp h) (fun h => dhNormalized_trWire.mp h) hp ht

theorem dhNormalized_of_attackerKnows {tr : ExecTrace}
    (hbase : ∀ b, tr.BaseAttackerKnows b → DhNormalized b)
    {b : DY.Bytes} (hk : b.AttackerKnows tr) : DhNormalized b :=
  composed_attackerKnows_ind (tr := tr) (P := DhNormalized)
    hbase dhNormalized_lit
    (fun _ _ h1 h2 => dhNormalized_concat.mpr ⟨h1, h2⟩)
    (fun _ _ h => (dhNormalized_concat.mp h).1)
    (fun _ _ h => (dhNormalized_concat.mp h).2)
    (fun _ h => dhNormalized_dhPk.mpr h)
    (fun _ _ h1 h2 => dhNormalized_dh h1 h2)
    (fun _ _ h1 h2 => dhNormalized_kdf.mpr ⟨h1, h2⟩)
    (fun _ _ _ h1 h2 h3 => dhNormalized_sym.mpr ⟨h1, h2, h3⟩)
    (fun _ _ _ _ _ h => (dhNormalized_sym.mp h).2.2)
    (fun _ h => dhNormalized_trunc.mpr h)
    (fun _ v t h => pred_x25519TorsionVariant (fun x => dhNormalized_var.mp x) (fun x => dhNormalized_var.mpr x) v t h)
    (fun _ h => dhNormalized_var.mp h)
    (fun _ h => dhNormalized_kemPk.mpr h)
    (fun _ _ h1 h2 => dhNormalized_kemEncap.mpr ⟨h1, h2⟩)
    (fun _ _ h1 h2 => dhNormalized_kemSS.mpr ⟨h1, h2⟩)
    (fun _ _ h1 h2 => dhNormalized_kemSS.mpr ⟨dhNormalized_kemPk.mpr h1, (dhNormalized_kemEncap.mp h2).2⟩)
    (fun _ _ h1 h2 => dhNormalized_kemRej.mpr ⟨h1, h2⟩)
    (fun _ h => dhNormalized_vk.mpr h)
    (fun _ _ _ h1 h2 h3 => dhNormalized_sign.mpr ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 => dhNormalized_spqrInit.mpr ⟨h1, h2⟩)
    (fun _ _ _ h1 h2 h3 => dhNormalized_spqrChainKey.mpr ⟨h1, h2, h3⟩)
    (fun _ _ h1 h2 => (dhNormalized_spqrSend h1 h2).1)
    (fun _ _ h1 h2 => (dhNormalized_spqrSend h1 h2).2.1)
    (fun _ _ h1 h2 => (dhNormalized_spqrSend h1 h2).2.2)
    (fun _ _ _ _ hr h1 h2 => (dhNormalized_spqrRecv h1 h2 hr).1)
    (fun _ _ _ _ hr h1 h2 => (dhNormalized_spqrRecv h1 h2 hr).2)
    (fun _ h => dhNormalized_spqrInit.mp h)
    (fun _ h => dhNormalized_spqrSendSt.mp h)
    (fun _ h => dhNormalized_spqrRecvSt.mp h)
    (fun _ h1 h2 h3 => dhNormalized_trWire.mpr ⟨h1, h2, h3⟩)
    (fun _ h => dhNormalized_trWire.mp h) hk

@[expose] def RecvChainDhNorm (c : RecvChain) : Prop :=
  DhNormalized c.ratchetKey ∧ DhNormalized c.chainKey

@[expose] def TRStateDhNorm (st : TRState) : Prop :=
  DhNormalized st.myIk ∧ DhNormalized st.peerIk ∧ DhNormalized st.rk ∧
  DhNormalized st.dhs ∧ DhNormalized st.cks ∧ DhNormalized st.sid ∧
  DhNormalized st.spqr ∧ ∀ c ∈ st.recv, RecvChainDhNorm c

@[expose] def HandshakeKeysDhNorm (k : HandshakeKeys) : Prop :=
  DhNormalized k.rk ∧ DhNormalized k.ck ∧ DhNormalized k.pqr

@[expose] def PQXDHEventDhNorm : PQXDHEvent → Prop
  | .IdentityRegistered _ ik vk _ => DhNormalized ik ∧ DhNormalized vk
  | .SignedPrekeyPublished _ spk => DhNormalized spk
  | .PQPrekeyPublished _ pq => DhNormalized pq
  | .OneTimePrekeyPublished _ opk => DhNormalized opk
  | .AliceDone _ _ ikA ikB spk pqpk opk ek ct keys =>
    DhNormalized ikA ∧ DhNormalized ikB ∧ DhNormalized spk ∧ DhNormalized pqpk ∧
    (∀ o, opk = some o → DhNormalized o) ∧ DhNormalized ek ∧ DhNormalized ct ∧
    HandshakeKeysDhNorm keys
  | .BobDone _ _ ikB ikA spk pqpk opk ek ct keys =>
    DhNormalized ikB ∧ DhNormalized ikA ∧ DhNormalized spk ∧ DhNormalized pqpk ∧
    (∀ o, opk = some o → DhNormalized o) ∧ DhNormalized ek ∧ DhNormalized ct ∧
    HandshakeKeysDhNorm keys
  | .CompromisedIK _ ik => DhNormalized ik
  | .CompromisedSPK _ spk => DhNormalized spk
  | .CompromisedPQSPK _ pq => DhNormalized pq
  | .CompromisedOPK _ opk => DhNormalized opk
  | .BrokenDH => True
  | .BrokenKEM => True
  | .OPKUsed _ opk => DhNormalized opk

@[expose] def TREventDhNorm : TREvent → Prop
  | .InitSession _ _ pkA pkB => DhNormalized pkA ∧ DhNormalized pkB
  | .Sent _ _ pk _ m => DhNormalized pk ∧ DhNormalized m
  | .Received _ _ pk _ m => DhNormalized pk ∧ DhNormalized m
  | .DHRatchet _ _ theirPk myPk => DhNormalized theirPk ∧ DhNormalized myPk
  | .ExposedRK s rk _ => DhNormalized s.sid ∧ DhNormalized rk
  | .ExposedDHs s dhs _ => DhNormalized s.sid ∧ DhNormalized dhs
  | .ExposedCKs s ck _ _ => DhNormalized s.sid ∧ DhNormalized ck
  | .ExposedCKr s ck _ _ => DhNormalized s.sid ∧ DhNormalized ck
  | .ExposedMK s seed _ _ => DhNormalized s.sid ∧ DhNormalized seed
  | .ExposedSpqr s spqr _ => DhNormalized s.sid ∧ DhNormalized spqr
  | .HonestDH s dhs _ => DhNormalized s.sid ∧ DhNormalized dhs
  | .MessageKey s _ seed pqSalt _ _ _ =>
    DhNormalized s.sid ∧ DhNormalized seed ∧ DhNormalized pqSalt
  | .SkippedKeyStored s pk _ seed _ _ =>
    DhNormalized s.sid ∧ DhNormalized pk ∧ DhNormalized seed
  | .SkippedKeyUsed s _ => DhNormalized s.sid

@[expose] def ComposedEventDhNorm : ComposedEvent → Prop
  | .HandshakeSession s _ => DhNormalized s.sid

/-! ### Protocol State-Helper Commutation Under `shiftTerm` -/

theorem shiftTerm_initAliceState (L₀ Δ : Nat) (peer : Participant) (myIk peerIk dhs theirPk rk ck pqr : DY.Bytes) :
    shiftTRState L₀ Δ (initAliceState peer myIk peerIk dhs theirPk rk ck pqr) =
      initAliceState peer (shiftTerm L₀ Δ myIk) (shiftTerm L₀ Δ peerIk) (shiftTerm L₀ Δ dhs)
        (shiftTerm L₀ Δ theirPk) (shiftTerm L₀ Δ rk) (shiftTerm L₀ Δ ck) (shiftTerm L₀ Δ pqr) := by
  unfold initAliceState shiftTRState shiftDRState
  have hcc := mapRandIdx_createChain (shiftIdx L₀ Δ) rk theirPk dhs
  dsimp only
  congr 1
  · congr 1
    · exact congrArg Prod.fst hcc
    · exact congrArg Prod.snd hcc
    · unfold shiftTerm; rw [mapRandIdx_concat, mapRandIdx_dhPk]
  · unfold shiftTerm DY.Spqr.spqrInit DY.Libsignal.TripleRatchet.spqrA2B DY.Spqr.encodeSpqrDirectionParams
    rw [mapRandIdx_spqrInit, mapRandIdx_literalToBytes]

theorem shiftTerm_initBobState (L₀ Δ : Nat) (peer : Participant) (myIk peerIk spkSk theirPk rk ck pqr : DY.Bytes) :
    shiftTRState L₀ Δ (initBobState peer myIk peerIk spkSk theirPk rk ck pqr) =
      initBobState peer (shiftTerm L₀ Δ myIk) (shiftTerm L₀ Δ peerIk) (shiftTerm L₀ Δ spkSk)
        (shiftTerm L₀ Δ theirPk) (shiftTerm L₀ Δ rk) (shiftTerm L₀ Δ ck) (shiftTerm L₀ Δ pqr) := by
  unfold initBobState shiftTRState shiftDRState
  dsimp only
  congr 1
  · congr 1
    unfold shiftTerm; rw [mapRandIdx_concat, mapRandIdx_normalizeX25519Key]
  · unfold shiftTerm DY.Spqr.spqrInit DY.Libsignal.TripleRatchet.spqrB2A DY.Spqr.encodeSpqrDirectionParams
    rw [mapRandIdx_spqrInit, mapRandIdx_literalToBytes]

theorem shiftTerm_findRecvChain (L₀ Δ : Nat) {cs : List RecvChain} {pk : DY.Bytes}
    (hcs : ∀ c ∈ cs, DhNormalized c.ratchetKey) (hpk : DhNormalized pk) :
    (findRecvChain cs pk).map (shiftRecvChain L₀ Δ) =
      findRecvChain (cs.map (shiftRecvChain L₀ Δ)) (shiftTerm L₀ Δ pk) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [findRecvChain, List.map_cons, List.find?_cons]
    have hc : DhNormalized c.ratchetKey := hcs c List.mem_cons_self
    by_cases heq : c.ratchetKey = pk
    · simp only [heq, beq_self_eq_true, Option.map_some, shiftRecvChain]
    · have hne : shiftTerm L₀ Δ c.ratchetKey ≠ shiftTerm L₀ Δ pk :=
        fun h => heq (shiftTerm_inj_of_dhNormalized L₀ Δ hc hpk h)
      have hb1 : (c.ratchetKey == pk) = false := beq_false_of_ne heq
      have hb2 : ((shiftRecvChain L₀ Δ c).ratchetKey == shiftTerm L₀ Δ pk) = false :=
        beq_false_of_ne hne
      simp only [hb1, hb2]
      exact ih (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))

theorem shiftTerm_pushRecvChain (L₀ Δ : Nat) (cs : List RecvChain) (c : RecvChain) :
    (pushRecvChain cs c).map (shiftRecvChain L₀ Δ) =
      pushRecvChain (cs.map (shiftRecvChain L₀ Δ)) (shiftRecvChain L₀ Δ c) := by
  unfold pushRecvChain
  rw [List.map_drop, List.map_append, List.map_singleton, List.length_map]

theorem shiftTerm_setRecvChain (L₀ Δ : Nat) {cs : List RecvChain} {c : RecvChain}
    (hcs : ∀ c' ∈ cs, DhNormalized c'.ratchetKey) (hc : DhNormalized c.ratchetKey) :
    (setRecvChain cs c).map (shiftRecvChain L₀ Δ) =
      setRecvChain (cs.map (shiftRecvChain L₀ Δ)) (shiftRecvChain L₀ Δ c) := by
  unfold setRecvChain
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro x hx
  dsimp only [Function.comp]
  by_cases heq : x.ratchetKey = c.ratchetKey
  · have hb2 : ((shiftRecvChain L₀ Δ x).ratchetKey == (shiftRecvChain L₀ Δ c).ratchetKey) = true := by
      simp [shiftRecvChain, heq]
    simp only [heq, beq_self_eq_true, hb2, ↓reduceIte]
  · have hne : shiftTerm L₀ Δ x.ratchetKey ≠ shiftTerm L₀ Δ c.ratchetKey :=
      fun h => heq (shiftTerm_inj_of_dhNormalized L₀ Δ (hcs x hx) hc h)
    have hb1 : (x.ratchetKey == c.ratchetKey) = false := beq_false_of_ne heq
    have hb2 : ((shiftRecvChain L₀ Δ x).ratchetKey == (shiftRecvChain L₀ Δ c).ratchetKey) = false :=
      beq_false_of_ne hne
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]

theorem shiftTerm_recvHalfStep (L₀ Δ : Nat) (st : DRState) (pk : DY.Bytes) :
    (recvHalfStep st pk).map (fun r => (shiftTerm L₀ Δ r.1, shiftRecvChain L₀ Δ r.2)) =
      recvHalfStep (shiftDRState L₀ Δ st) (shiftTerm L₀ Δ pk) := by
  unfold recvHalfStep
  have hlo : DY.X25519.x25519LowOrder (shiftTerm L₀ Δ pk) = DY.X25519.x25519LowOrder pk :=
    ShiftLiftCore.mapRandIdx_x25519LowOrder (shiftIdx L₀ Δ) pk
  simp only [shiftDRState, hlo]
  by_cases hlow : DY.X25519.x25519LowOrder pk = true
  · simp only [hlow, ↓reduceIte, Option.map_none]
  · simp only [hlow, Bool.false_eq_true, ↓reduceIte, Option.map_some, shiftRecvChain]
    have hcc := mapRandIdx_createChain (shiftIdx L₀ Δ) st.rk pk st.dhs
    have h1 := congrArg Prod.fst hcc; have h2 := congrArg Prod.snd hcc
    dsimp only at h1 h2
    simp only [shiftTerm] at h1 h2 ⊢
    rw [h1, h2]

theorem shiftTerm_consumeMessageKey (L₀ Δ : Nat) (c : RecvChain) (counter : UInt32) :
    (consumeMessageKey c counter).map (fun r => (shiftTerm L₀ Δ r.1, shiftRecvChain L₀ Δ r.2)) =
      consumeMessageKey (shiftRecvChain L₀ Δ c) counter :=
  (AlgHomCore.mk (mapRandIdx_literalToBytes _) (mapRandIdx_concat _)
    (mapRandIdx_kdf _) (mapRandIdx_trunc _)).consumeMessageKey_eq c counter

theorem shiftTerm_skippedSeeds (L₀ Δ : Nat) (c : RecvChain) (counter : UInt32) :
    (skippedSeeds c counter).map (shiftTerm L₀ Δ) =
      skippedSeeds (shiftRecvChain L₀ Δ c) counter := by
  unfold skippedSeeds
  dsimp only [shiftRecvChain]
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp]
  have h2 := congrArg Prod.snd (mapRandIdx_kdfCk (shiftIdx L₀ Δ) (chainKeyAt c.chainKey k))
  dsimp only at h2
  change mapRandIdx (shiftIdx L₀ Δ) (kdfCk (chainKeyAt c.chainKey k)).2 = _
  rw [h2, mapRandIdx_chainKeyAt]
  rfl

/-! ## 3. `ShiftTraceRel` and Unconditional `AttackerKnows` Lift -/

/-- Forward `+Δ` trace-shift simulation relation between a legacy trace `tr0` (length `≥ L₀`)
and its lifted keygen trace `trN` (length `tr0.length + Δ`). -/
structure ShiftTraceRel (L₀ Δ : Nat) (tr0 trN : ExecTrace) : Prop where
  len0_ge : L₀ ≤ tr0.length
  lenN_eq : trN.length = tr0.length + Δ
  net_eq : ∀ i, trN.getMessageSentAt (shiftIdx L₀ Δ i) =
    (tr0.getMessageSentAt i).map (shiftTerm L₀ Δ)
  net_dh : ∀ i m, tr0.getMessageSentAt i = some m → DhNormalized m
  base_knows : ∀ b, tr0.BaseAttackerKnows b → ∃ i, tr0.getMessageSentAt i = some b
  rnd_eq : ∀ i, (trN.at? (shiftIdx L₀ Δ i) : Option DY.Random.ExecEntryT) =
    (tr0.at? i : Option DY.Random.ExecEntryT)
  pqSt_eq : ∀ i, trN.getLocalStateAt PQXDHState (shiftIdx L₀ Δ i) =
    (tr0.getLocalStateAt PQXDHState i).map (shiftLocalPQXDH L₀ Δ)
  pqSt_dh : ∀ i ls, tr0.getLocalStateAt PQXDHState i = some ls → DhNormalized ls.state.sk
  trSt_eq : ∀ i, trN.getLocalStateAt TRState (shiftIdx L₀ Δ i) =
    (tr0.getLocalStateAt TRState i).map (shiftLocalTR L₀ Δ)
  trSt_dh : ∀ i ls, tr0.getLocalStateAt TRState i = some ls → TRStateDhNorm ls.state
  trSt_mid : ∀ j, L₀ ≤ j → j < L₀ + Δ → trN.getLocalStateAt TRState j = none
  trEv_eq : ∀ i, trN.getEventAt TREvent (shiftIdx L₀ Δ i) =
    (tr0.getEventAt TREvent i).map (shiftTREvent L₀ Δ)
  trEv_dh : ∀ i ev, tr0.getEventAt TREvent i = some ev → TREventDhNorm ev
  trEv_mid : ∀ j, L₀ ≤ j → j < L₀ + Δ → trN.getEventAt TREvent j = none
  pqEv_eq : ∀ i, trN.getEventAt PQXDHEvent (shiftIdx L₀ Δ i) =
    (tr0.getEventAt PQXDHEvent i).map (shiftPQXDHEvent L₀ Δ)
  pqEv_dh : ∀ i ev, tr0.getEventAt PQXDHEvent i = some ev → PQXDHEventDhNorm ev
  pqEv_mid : ∀ j ev, L₀ ≤ j → j < L₀ + Δ → trN.getEventAt PQXDHEvent j = some ev →
    (∃ b s, ev = .SignedPrekeyPublished b s) ∨ (∃ b s, ev = .PQPrekeyPublished b s)
  cEv_eq : ∀ i, trN.getEventAt ComposedEvent (shiftIdx L₀ Δ i) =
    (tr0.getEventAt ComposedEvent i).map (shiftComposedEvent L₀ Δ)
  cEv_dh : ∀ i ev, tr0.getEventAt ComposedEvent i = some ev → ComposedEventDhNorm ev
  cEv_mid : ∀ j, L₀ ≤ j → j < L₀ + Δ → trN.getEventAt ComposedEvent j = none

/-- Unconditional attacker-knowledge preservation under `shiftTerm L₀ Δ` (zero side-conditions!). -/
theorem shiftTerm_attackerKnows {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {t : DY.Bytes} (hk : t.AttackerKnows tr0) :
    (shiftTerm L₀ Δ t).AttackerKnows trN := by
  refine composed_attackerKnows_ind (tr := tr0) (P := fun b => (shiftTerm L₀ Δ b).AttackerKnows trN)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hk
  · intro m hbm; obtain ⟨i, hm⟩ := hr.base_knows m hbm
    exact DY.Trace.MessageSentAt_implies_AttackerKnows trN (shiftTerm L₀ Δ m) (shiftIdx L₀ Δ i)
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt _ _ trN).mpr (by rw [hr.net_eq i, hm]; rfl))
  · intro bs; change (mapRandIdx (shiftIdx L₀ Δ) (DY.Literal.literalToBytes bs)).AttackerKnows trN
    rw [mapRandIdx_literalToBytes]; exact DY.Literal.attacker_knows_literalToBytes bs trN
  · intro l r hl hr'; change (mapRandIdx (shiftIdx L₀ Δ) (DY.Concat.concat l r)).AttackerKnows trN
    rw [mapRandIdx_concat]; exact DY.Concat.attacker_knows_concat _ _ trN hl hr'
  · intro l r hlr; change (mapRandIdx (shiftIdx L₀ Δ) (DY.Concat.concat l r)).AttackerKnows trN at hlr; rw [mapRandIdx_concat] at hlr
    exact DY.Bytes.AttackerKnows.prove DY.Concat.splitLeft.attackerKnowledge _ trN
      ((DY.Concat.splitLeft.attackerKnowledge_pred _ _).mpr ⟨_, shiftTerm L₀ Δ r, (shiftTerm L₀ Δ l).length, (DY.Concat.split_concat _ _).symm, hlr⟩)
  · intro l r hlr; change (mapRandIdx (shiftIdx L₀ Δ) (DY.Concat.concat l r)).AttackerKnows trN at hlr; rw [mapRandIdx_concat] at hlr
    exact DY.Bytes.AttackerKnows.prove DY.Concat.splitRight.attackerKnowledge _ trN
      ((DY.Concat.splitRight.attackerKnowledge_pred _ _).mpr ⟨_, shiftTerm L₀ Δ l, (shiftTerm L₀ Δ l).length, (DY.Concat.split_concat _ _).symm, hlr⟩)
  · intro sk hsk; change (mapRandIdx (shiftIdx L₀ Δ) (DY.DiffieHellman.dhPk sk)).AttackerKnows trN; rw [mapRandIdx_dhPk]; exact DY.DiffieHellman.attacker_knows_dhPk _ trN hsk
  · intro pk sk hpk hsk; change (mapRandIdx (shiftIdx L₀ Δ) (DY.DiffieHellman.dh pk sk)).AttackerKnows trN; rw [mapRandIdx_dh]; exact DY.DiffieHellman.attacker_knows_dh _ _ trN hpk hsk
  · intro s i hs hi; change (mapRandIdx (shiftIdx L₀ Δ) (DY.KdfExtract.kdfExtract s i)).AttackerKnows trN; rw [mapRandIdx_kdf]; exact DY.KdfExtract.attacker_knows_kdfExtract _ _ trN hs hi
  · intro k i m hk' hi hm; change (mapRandIdx (shiftIdx L₀ Δ) (DY.SymEnc.symEnc k i m)).AttackerKnows trN; rw [mapRandIdx_sym]; exact DY.SymEnc.attacker_knows_symEnc _ _ _ trN hk' hi hm
  · intro k i m hk' hi hct; change (mapRandIdx (shiftIdx L₀ Δ) (DY.SymEnc.symEnc k i m)).AttackerKnows trN at hct; rw [mapRandIdx_sym] at hct
    exact DY.SymEnc.attacker_knows_symDec _ _ _ _ trN hk' hi hct (DY.SymEnc.symDec_symEnc _ _ _)
  · intro m hm; change (mapRandIdx (shiftIdx L₀ Δ) (DY.Trunc.trunc8 m)).AttackerKnows trN; rw [mapRandIdx_trunc]; exact DY.Trunc.attacker_knows_trunc8 _ trN hm
  · intro k v tor hk'
    have hvar_eq : shiftTerm L₀ Δ (DY.X25519.x25519TorsionVariant k v tor) = DY.X25519.x25519TorsionVariant (shiftTerm L₀ Δ k) v tor := by
      unfold DY.X25519.x25519TorsionVariant shiftTerm; split
      · exact mapRandIdx_normalizeX25519Key (shiftIdx L₀ Δ) k
      · rw [mapRandIdx_var, mapRandIdx_normalizeX25519Key]
    rw [hvar_eq]; exact DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ trN ⟨_, v, tor, rfl, hk'⟩
  · intro y hy; change (mapRandIdx (shiftIdx L₀ Δ) y.pack).AttackerKnows trN at hy; rw [mapRandIdx_var] at hy
    exact DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ trN ⟨_, hy, rfl⟩
  · intro sk hsk; change (mapRandIdx (shiftIdx L₀ Δ) (DY.PQKem.kemPk sk)).AttackerKnows trN; rw [mapRandIdx_kemPk]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ trN ⟨_, rfl, hsk⟩
  · intro pk e hpk he; change (mapRandIdx (shiftIdx L₀ Δ) ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows trN; rw [mapRandIdx_kemEncap]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ trN ⟨_, _, _, rfl, hpk, he⟩
  · intro pk e hpk he; change (mapRandIdx (shiftIdx L₀ Δ) ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows trN; rw [mapRandIdx_kemSS]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ trN ⟨_, _, _, rfl, hpk, he⟩
  · intro sk e hsk hct
    change (mapRandIdx (shiftIdx L₀ Δ) ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows trN at hct
    rw [mapRandIdx_kemEncap, mapRandIdx_kemPk] at hct
    change (mapRandIdx (shiftIdx L₀ Δ) ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows trN
    rw [mapRandIdx_kemSS, mapRandIdx_kemPk]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ trN ⟨shiftTerm L₀ Δ sk, _, (kemDecap_eq_some_iff.mpr ⟨shiftTerm L₀ Δ e, rfl, rfl⟩).symm, hsk, hct⟩
  · intro sk ct hsk hct; change (mapRandIdx (shiftIdx L₀ Δ) ({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).AttackerKnows trN; rw [mapRandIdx_kemRej]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ trN ⟨_, _, rfl, hsk, hct⟩
  · intro sk hsk; change (mapRandIdx (shiftIdx L₀ Δ) (DY.Signature.vk sk)).AttackerKnows trN; rw [mapRandIdx_vk]; exact DY.Signature.attacker_knows_vk _ trN hsk
  · intro sk n m hsk hn hm; change (mapRandIdx (shiftIdx L₀ Δ) ({ sk := sk, nonce := n, msg := m } : DY.Signature.Sign.SubF DY.Bytes).pack).AttackerKnows trN; rw [mapRandIdx_sign]
    exact DY.Signature.attacker_knows_sign _ _ _ trN hsk hn hm
  · intro a p ha hp; unfold DY.Spqr.spqrInit; change (mapRandIdx (shiftIdx L₀ Δ) ({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes).pack).AttackerKnows trN; rw [mapRandIdx_spqrInit]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ trN ⟨_, _, rfl, ha, hp⟩
  · intro a p i ha hp hi; unfold DY.Spqr.spqrChainKey; change (mapRandIdx (shiftIdx L₀ Δ) ({ authKey := a, params := p, idx := i } : DY.Spqr.ChainKey.SubF DY.Bytes).pack).AttackerKnows trN; rw [mapRandIdx_spqrChainKey]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ trN ⟨_, _, _, rfl, ha, hp, hi⟩
  · intro st c hst hc; have h1 := congrArg Prod.fst (mapRandIdx_spqrSend (shiftIdx L₀ Δ) st c); dsimp only at h1
    change (mapRandIdx (shiftIdx L₀ Δ) (DY.Spqr.spqrSend st c).1).AttackerKnows trN; rw [h1]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ trN ⟨_, _, rfl, hst, hc⟩
  · intro st c hst hc; have h2 := congrArg (fun r => r.2.1) (mapRandIdx_spqrSend (shiftIdx L₀ Δ) st c); dsimp only at h2
    change (mapRandIdx (shiftIdx L₀ Δ) (DY.Spqr.spqrSend st c).2.1).AttackerKnows trN; rw [h2]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ trN ⟨_, _, rfl, hst, hc⟩
  · intro st c hst hc; have h2 := congrArg (fun r => r.2.2) (mapRandIdx_spqrSend (shiftIdx L₀ Δ) st c); dsimp only at h2
    change (mapRandIdx (shiftIdx L₀ Δ) (DY.Spqr.spqrSend st c).2.2).AttackerKnows trN; rw [h2]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ trN ⟨_, _, rfl, hst, hc⟩
  · intro st m i r hrecv hst hm
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ trN ⟨_, _, i, _, by have h := mapRandIdx_spqrRecv (shiftIdx L₀ Δ) st m i; rw [hrecv] at h; exact h.symm, rfl, hst, hm⟩
  · intro st m i r hrecv hst hm
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ trN ⟨_, _, i, _, by have h := mapRandIdx_spqrRecv (shiftIdx L₀ Δ) st m i; rw [hrecv] at h; exact h.symm, rfl, hst, hm⟩
  · intro y hy; change (mapRandIdx (shiftIdx L₀ Δ) y.pack).AttackerKnows trN at hy; rw [mapRandIdx_spqrInit] at hy
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inl ⟨_, hy, Or.inl rfl⟩),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inl ⟨_, hy, Or.inr rfl⟩)⟩
  · intro y hy; change (mapRandIdx (shiftIdx L₀ Δ) y.pack).AttackerKnows trN at hy; rw [mapRandIdx_spqrSendSt] at hy
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inl ⟨_, hy, Or.inl rfl⟩)),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inl ⟨_, hy, Or.inr rfl⟩))⟩
  · intro y hy; change (mapRandIdx (shiftIdx L₀ Δ) y.pack).AttackerKnows trN at hy; rw [mapRandIdx_spqrRecvSt] at hy
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inr ⟨_, hy, Or.inl rfl⟩)),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inr ⟨_, hy, Or.inr rfl⟩))⟩
  · intro y h1 h2 h3; change (mapRandIdx (shiftIdx L₀ Δ) y.pack).AttackerKnows trN; rw [mapRandIdx_trWire]; exact DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ trN h1 h2 h3
  · intro y hy; change (mapRandIdx (shiftIdx L₀ Δ) y.pack).AttackerKnows trN at hy; rw [mapRandIdx_trWire] at hy; exact DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ trN hy

/-! ### 6 Single-Entry Lockstep Append Lemmas -/

private theorem getMessageSentAt_eq_map (tr : ExecTrace) (i : Nat) :
    tr.getMessageSentAt i = (tr.at? i : Option DY.Network.ExecEntryT).map (·.msg) := by
  rw [DY.Trace.getMessageSentAt_eq_1]; cases (tr.at? i : Option DY.Network.ExecEntryT) <;> rfl

private theorem getEventAt_eq_map (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] (tr : ExecTrace) (i : Nat) :
    tr.getEventAt Ev i = (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)).map (·.ev) := by
  rw [DY.Trace.getEventAt_eq_1]; cases (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)) <;> rfl

private theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem at?_ge_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) {i : Nat} (h : tr.length ≤ i) :
    (tr.at? i : Option E) = none := by
  have hlt : ¬ i < tr.length := by omega
  simp only [DY.Trace.at?, hlt, ↓reduceDIte]

private theorem at?_nil {E : Type} [ExecTraceTypes.Has E] (i : Nat) :
    ((Trace.nil : ExecTrace).at? i : Option E) = none :=
  at?_ge_len (Trace.nil : ExecTrace) (by rw [DY.Trace.length_eq_1]; exact Nat.zero_le i)

private theorem at?_append_none_all {E₁ E₂ : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    (tr : ExecTrace) (e : E₁) (hprev : ∀ i, (tr.at? i : Option E₂) = none)
    (he : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E₂) = none) (i : Nat) :
    ((tr.append e).at? i : Option E₂) = none := by
  rcases lt_trichotomy i tr.length with hlt | rfl | hgt
  · rw [at?_append_of_lt tr e hlt]; exact hprev i
  · exact at?_append_eq_of_proj tr e rfl none he
  · exact at?_ge_len _ (by rw [append_len]; omega)

private theorem option_map_inj_lift {α β : Type} {f : α → β} {g : β → β} {h : α → α}
    (hinj : Function.Injective f) (hcomm : ∀ a, f (h a) = g (f a))
    {o1 o2 : Option α} (heq : o1.map f = (o2.map f).map g) : o1 = o2.map h := by
  cases o1 <;> cases o2 <;> simp only [Option.map_none, Option.map_some, Option.some.injEq] at heq ⊢
  · cases heq
  · cases heq
  · exact hinj (heq.trans (hcomm _).symm)

private theorem shiftIdx_lt_len_iff {L₀ Δ tr0Len i : Nat} (hge : L₀ ≤ tr0Len) :
    shiftIdx L₀ Δ i < tr0Len + Δ ↔ i < tr0Len := by unfold shiftIdx; split <;> omega

private theorem at?_append_shift {E₁ E₂ : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} (hge : L₀ ≤ tr0.length) (hlen : trN.length = tr0.length + Δ)
    (e0 : E₁) (eN : E₁) (f : E₂ → E₂)
    (hprev : ∀ i, (trN.at? (shiftIdx L₀ Δ i) : Option E₂) = (tr0.at? i : Option E₂).map f)
    (hcross : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) : Option E₂) =
              (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option E₂).map f) (i : Nat) :
    ((trN.append eN).at? (shiftIdx L₀ Δ i) : Option E₂) = ((tr0.append e0).at? i : Option E₂).map f := by
  rcases lt_trichotomy i tr0.length with hlt | rfl | hgt
  · rw [at?_append_of_lt trN eN (by rw [hlen]; exact (shiftIdx_lt_len_iff hge).mpr hlt), at?_append_of_lt tr0 e0 hlt, hprev i]
  · rw [show shiftIdx L₀ Δ tr0.length = trN.length by rw [hlen, shiftIdx_of_ge hge],
        at?_append_eq_of_proj trN eN rfl _ rfl, at?_append_eq_of_proj tr0 e0 rfl _ rfl, hcross]
  · rw [at?_ge_len _ (by rw [append_len, hlen, shiftIdx_of_ge (by omega : L₀ ≤ i)]; omega),
        at?_ge_len _ (by rw [append_len]; omega)]; rfl

private theorem map_at?_append_shift {E₁ E₂ β : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} (hge : L₀ ≤ tr0.length) (hlen : trN.length = tr0.length + Δ)
    (e0 eN : E₁) (ext : E₂ → β) (g : β → β) (f : E₂ → E₂)
    (hinj : Function.Injective ext) (hcomm : ∀ a, ext (f a) = g (ext a))
    (hprev : ∀ i, (trN.at? (shiftIdx L₀ Δ i) : Option E₂).map ext = ((tr0.at? i : Option E₂).map ext).map g)
    (hcross : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) : Option E₂) =
              (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option E₂).map f) (i : Nat) :
    ((trN.append eN).at? (shiftIdx L₀ Δ i) : Option E₂).map ext = (((tr0.append e0).at? i : Option E₂).map ext).map g := by
  rw [at?_append_shift hge hlen e0 eN f (fun k => option_map_inj_lift hinj hcomm (hprev k)) hcross i]
  cases ((tr0.append e0).at? i : Option E₂) with | none => rfl | some a => exact congrArg some (hcomm a)

private theorem base_knows_append_of_other {E : Type} [ExecTraceTypes.Has E]
    {tr0 : ExecTrace} {e0 : E}
    (hprev : ∀ b, tr0.BaseAttackerKnows b → ∃ i, tr0.getMessageSentAt i = some b)
    (hbase : ∀ b, (tr0.append e0).BaseAttackerKnows b → tr0.BaseAttackerKnows b)
    (b : DY.Bytes) (hb : (tr0.append e0).BaseAttackerKnows b) :
    ∃ i, (tr0.append e0).getMessageSentAt i = some b := by
  obtain ⟨i, hi⟩ := hprev b (hbase b hb)
  have hlt : i < tr0.length := by by_contra hge; rw [getMessageSentAt_eq_map, at?_ge_len tr0 (by omega)] at hi; cases hi
  exact ⟨i, by rw [getMessageSentAt_eq_map, at?_append_of_lt tr0 _ hlt]; simp only [getMessageSentAt_eq_map] at hi; exact hi⟩

private theorem base_knows_append_net {tr0 : ExecTrace} {m : DY.Bytes}
    (hprev : ∀ b, tr0.BaseAttackerKnows b → ∃ i, tr0.getMessageSentAt i = some b)
    (b : DY.Bytes) (hb : (tr0.append (NetE m)).BaseAttackerKnows b) :
    ∃ i, (tr0.append (NetE m)).getMessageSentAt i = some b := by
  rcases (baseAttackerKnows_append_net tr0 m b).mp hb with rfl | hb0
  · exact ⟨tr0.length, by
      rw [getMessageSentAt_eq_map,
        at?_append_eq_of_proj tr0 (NetE b) rfl (some (NetE b)) (by simp [NetE, proj_inj])]; rfl⟩
  · obtain ⟨i, hi⟩ := hprev b hb0
    rw [getMessageSentAt_eq_map] at hi
    rcases Option.map_eq_some_iff.mp hi with ⟨x, hx, hxm⟩
    have hlt : i < tr0.length :=
      Nat.lt_of_not_le fun h => by rw [at?_ge_len tr0 h] at hx; cases hx
    exact ⟨i, by rw [getMessageSentAt_eq_map, at?_append_of_lt _ _ hlt, hx, Option.map_some, hxm]⟩

private theorem map_at?_append_pred {E₁ E₂ β : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    {tr0 : ExecTrace} {e0 : E₁} {ext : E₂ → β} {P : β → Prop}
    (hprev : ∀ i y, (tr0.at? i : Option E₂).map ext = some y → P y)
    (hnew : ∀ x : E₂, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) :
        Option E₂) = some x → P (ext x))
    (i : Nat) (y : β) (hy : ((tr0.append e0).at? i : Option E₂).map ext = some y) : P y := by
  rcases Option.map_eq_some_iff.mp hy with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx0⟩ | ⟨_, hxq⟩
  · exact hprev i (ext x) (by rw [hx0]; rfl)
  · exact hnew x hxq

private theorem proj_inj_imp {E : Type} [ExecTraceTypes.Has E] {e : E} {P : E → Prop} (h : P e) :
    ∀ x : E, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E) =
      some x → P x := fun x hx => by
  rw [proj_inj] at hx; injection hx with hx; subst hx; exact h

/-- Generic lockstep append lemma parameterized by a single matching entry pair `(e0, eN)`. -/
private theorem shiftTraceRel_append_gen {E : Type} [ExecTraceTypes.Has E]
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} (hr : ShiftTraceRel L₀ Δ tr0 trN) (e0 eN : E)
    (hbase : ∀ b, (tr0.append e0).BaseAttackerKnows b → ∃ i, (tr0.append e0).getMessageSentAt i = some b)
    (hnet : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) : Option DY.Network.ExecEntryT) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option DY.Network.ExecEntryT).map
        fun x => { msg := shiftTerm L₀ Δ x.msg } := by rfl)
    (hnet_dh : ∀ x : DY.Network.ExecEntryT,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option DY.Network.ExecEntryT) = some x →
      DhNormalized x.msg := by intro _ h; cases h)
    (hrnd : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) : Option DY.Random.ExecEntryT) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option DY.Random.ExecEntryT) := by rfl)
    (hpqSt : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))).map
        fun x => { st := shiftLocalPQXDH L₀ Δ x.st } := by rfl)
    (hpqSt_dh : ∀ x : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState),
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = some x →
      DhNormalized x.st.state.sk := by intro _ h; cases h)
    (htrSt : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))).map
        fun x => { st := shiftLocalTR L₀ Δ x.st } := by rfl)
    (htrSt_dh : ∀ x : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState),
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) = some x →
      TRStateDhNorm x.st.state := by intro _ h; cases h)
    (htrEv : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT TREvent)).map
        fun x => { ev := shiftTREvent L₀ Δ x.ev } := by rfl)
    (htrEv_dh : ∀ x : DY.ProtocolEvent.ExecEntryT TREvent,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = some x →
      TREventDhNorm x.ev := by intro _ h; cases h)
    (hpqEv : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).map
        fun x => { ev := shiftPQXDHEvent L₀ Δ x.ev } := by rfl)
    (hpqEv_dh : ∀ x : DY.ProtocolEvent.ExecEntryT PQXDHEvent,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = some x →
      PQXDHEventDhNorm x.ev := by intro _ h; cases h)
    (hcEv : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)).map
        fun x => { ev := shiftComposedEvent L₀ Δ x.ev } := by rfl)
    (hcEv_dh : ∀ x : DY.ProtocolEvent.ExecEntryT ComposedEvent,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = some x →
      ComposedEventDhNorm x.ev := by intro _ h; cases h) :
    ShiftTraceRel L₀ Δ (tr0.append e0) (trN.append eN) where
  len0_ge := by rw [append_len]; have := hr.len0_ge; omega
  lenN_eq := by rw [append_len, append_len, hr.lenN_eq]; omega
  net_eq i := by
    simp only [getMessageSentAt_eq_map]
    exact map_at?_append_shift hr.len0_ge hr.lenN_eq e0 eN (fun x : DY.Network.ExecEntryT => x.msg)
      (shiftTerm L₀ Δ) (fun x => { msg := shiftTerm L₀ Δ x.msg })
      (fun a b h => by cases a; cases b; cases h; rfl) (fun _ => rfl)
      (fun k => by simpa only [getMessageSentAt_eq_map] using hr.net_eq k) hnet i
  net_dh i m' hm' :=
    map_at?_append_pred (fun k m hm => hr.net_dh k m (by simpa only [getMessageSentAt_eq_map]))
      hnet_dh i m' (by simpa only [getMessageSentAt_eq_map] using hm')
  base_knows := hbase
  rnd_eq i := by
    simpa using at?_append_shift hr.len0_ge hr.lenN_eq e0 eN (id : DY.Random.ExecEntryT → _)
      (fun k => by simp [hr.rnd_eq k]) (by simpa using hrnd) i
  pqSt_eq i :=
    map_at?_append_shift hr.len0_ge hr.lenN_eq e0 eN
      (fun x : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState) => x.st)
      (shiftLocalPQXDH L₀ Δ) (fun x => { st := shiftLocalPQXDH L₀ Δ x.st })
      (fun a b h => by cases a; cases b; cases h; rfl) (fun _ => rfl) hr.pqSt_eq hpqSt i
  pqSt_dh := map_at?_append_pred hr.pqSt_dh hpqSt_dh
  trSt_eq i :=
    map_at?_append_shift hr.len0_ge hr.lenN_eq e0 eN
      (fun x : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState) => x.st)
      (shiftLocalTR L₀ Δ) (fun x => { st := shiftLocalTR L₀ Δ x.st })
      (fun a b h => by cases a; cases b; cases h; rfl) (fun _ => rfl) hr.trSt_eq htrSt i
  trSt_dh := map_at?_append_pred hr.trSt_dh htrSt_dh
  trSt_mid j h1 h2 := by
    unfold DY.ExecTrace.getLocalStateAt
    rw [at?_append_of_lt trN _ (by have := hr.len0_ge; have := hr.lenN_eq; omega)]
    exact hr.trSt_mid j h1 h2
  trEv_eq i := by
    simp only [getEventAt_eq_map]
    exact map_at?_append_shift hr.len0_ge hr.lenN_eq e0 eN (fun x : DY.ProtocolEvent.ExecEntryT TREvent => x.ev)
      (shiftTREvent L₀ Δ) (fun x => { ev := shiftTREvent L₀ Δ x.ev })
      (fun a b h => by cases a; cases b; cases h; rfl) (fun _ => rfl)
      (fun k => by simpa only [getEventAt_eq_map] using hr.trEv_eq k) htrEv i
  trEv_dh i ev hev :=
    map_at?_append_pred (fun k e he => hr.trEv_dh k e (by simpa only [getEventAt_eq_map]))
      htrEv_dh i ev (by simpa only [getEventAt_eq_map] using hev)
  trEv_mid j h1 h2 := by
    simp only [getEventAt_eq_map]
    rw [at?_append_of_lt trN _ (by have := hr.len0_ge; have := hr.lenN_eq; omega), ← getEventAt_eq_map]
    exact hr.trEv_mid j h1 h2
  pqEv_eq i := by
    simp only [getEventAt_eq_map]
    exact map_at?_append_shift hr.len0_ge hr.lenN_eq e0 eN (fun x : DY.ProtocolEvent.ExecEntryT PQXDHEvent => x.ev)
      (shiftPQXDHEvent L₀ Δ) (fun x => { ev := shiftPQXDHEvent L₀ Δ x.ev })
      (fun a b h => by cases a; cases b; cases h; rfl) (fun _ => rfl)
      (fun k => by simpa only [getEventAt_eq_map] using hr.pqEv_eq k) hpqEv i
  pqEv_dh i ev hev :=
    map_at?_append_pred (fun k e he => hr.pqEv_dh k e (by simpa only [getEventAt_eq_map]))
      hpqEv_dh i ev (by simpa only [getEventAt_eq_map] using hev)
  pqEv_mid j ev h1 h2 hev := by
    simp only [getEventAt_eq_map] at hev
    rw [at?_append_of_lt trN _ (by have := hr.len0_ge; have := hr.lenN_eq; omega), ← getEventAt_eq_map] at hev
    exact hr.pqEv_mid j ev h1 h2 hev
  cEv_eq i := by
    simp only [getEventAt_eq_map]
    exact map_at?_append_shift hr.len0_ge hr.lenN_eq e0 eN (fun x : DY.ProtocolEvent.ExecEntryT ComposedEvent => x.ev)
      (shiftComposedEvent L₀ Δ) (fun x => { ev := shiftComposedEvent L₀ Δ x.ev })
      (fun a b h => by cases a; cases b; cases h; rfl) (fun _ => rfl)
      (fun k => by simpa only [getEventAt_eq_map] using hr.cEv_eq k) hcEv i
  cEv_dh i ev hev :=
    map_at?_append_pred (fun k e he => hr.cEv_dh k e (by simpa only [getEventAt_eq_map]))
      hcEv_dh i ev (by simpa only [getEventAt_eq_map] using hev)
  cEv_mid j h1 h2 := by
    simp only [getEventAt_eq_map]
    rw [at?_append_of_lt trN _ (by have := hr.len0_ge; have := hr.lenN_eq; omega), ← getEventAt_eq_map]
    exact hr.cEv_mid j h1 h2

theorem shiftTraceRel_append_net {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {m : DY.Bytes} (hm : DhNormalized m) :
    ShiftTraceRel L₀ Δ (tr0.append (NetE m)) (trN.append (NetE (shiftTerm L₀ Δ m))) :=
  shiftTraceRel_append_gen hr (NetE m) (NetE (shiftTerm L₀ Δ m))
    (base_knows_append_net hr.base_knows) (hnet := by simp [NetE, proj_inj]) (hnet_dh := proj_inj_imp hm)

theorem shiftTraceRel_append_rnd {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (len : Nat) :
    ShiftTraceRel L₀ Δ (tr0.append (RndE len)) (trN.append (RndE len)) :=
  shiftTraceRel_append_gen hr (RndE len) (RndE len)
    (base_knows_append_of_other hr.base_knows fun b hb => (baseAttackerKnows_append_rnd tr0 len b).mp hb)

theorem shiftTraceRel_append_trEv {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {ev : TREvent} (hev : TREventDhNorm ev) :
    ShiftTraceRel L₀ Δ (tr0.append ({ ev := ev } : DY.ProtocolEvent.ExecEntryT TREvent))
      (trN.append ({ ev := shiftTREvent L₀ Δ ev } : DY.ProtocolEvent.ExecEntryT TREvent)) :=
  shiftTraceRel_append_gen hr ({ ev := ev } : DY.ProtocolEvent.ExecEntryT TREvent)
    ({ ev := shiftTREvent L₀ Δ ev } : DY.ProtocolEvent.ExecEntryT TREvent)
    (base_knows_append_of_other hr.base_knows fun b hb => (baseAttackerKnows_append_trEv tr0 ev b).mp hb)
    (htrEv := by simp [proj_inj]) (htrEv_dh := proj_inj_imp hev)

theorem shiftTraceRel_append_pqEv {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {ev : PQXDHEvent} (hev : PQXDHEventDhNorm ev) :
    ShiftTraceRel L₀ Δ (tr0.append (EvE ev)) (trN.append (EvE (shiftPQXDHEvent L₀ Δ ev))) :=
  shiftTraceRel_append_gen hr (EvE ev) (EvE (shiftPQXDHEvent L₀ Δ ev))
    (base_knows_append_of_other hr.base_knows fun b hb => (baseAttackerKnows_append_ev tr0 ev b).mp hb)
    (hpqEv := by simp [EvE, proj_inj]) (hpqEv_dh := proj_inj_imp hev)

theorem shiftTraceRel_append_cEv {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {ev : ComposedEvent} (hev : ComposedEventDhNorm ev) :
    ShiftTraceRel L₀ Δ (tr0.append ({ ev := ev } : DY.ProtocolEvent.ExecEntryT ComposedEvent))
      (trN.append ({ ev := shiftComposedEvent L₀ Δ ev } : DY.ProtocolEvent.ExecEntryT ComposedEvent)) :=
  shiftTraceRel_append_gen hr ({ ev := ev } : DY.ProtocolEvent.ExecEntryT ComposedEvent)
    ({ ev := shiftComposedEvent L₀ Δ ev } : DY.ProtocolEvent.ExecEntryT ComposedEvent)
    (base_knows_append_of_other hr.base_knows fun b hb => (baseAttackerKnows_append_cEv tr0 ev b).mp hb)
    (hcEv := by simp [proj_inj]) (hcEv_dh := proj_inj_imp hev)

theorem shiftTraceRel_append_trSt {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {ls : DY.PersistentLocalState.LocalState TRState} (hls : TRStateDhNorm ls.state) :
    ShiftTraceRel L₀ Δ (tr0.append ({ st := ls } : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)))
      (trN.append ({ st := shiftLocalTR L₀ Δ ls } : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) :=
  shiftTraceRel_append_gen hr ({ st := ls } : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))
    ({ st := shiftLocalTR L₀ Δ ls } : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))
    (base_knows_append_of_other hr.base_knows fun b hb => (baseAttackerKnows_append_trSt tr0 ls.participant ls.state b).mp hb)
    (htrSt := by simp [proj_inj]) (htrSt_dh := proj_inj_imp hls)

/-! ## 4. Initial `shiftTraceRel_setup` -/

private theorem shiftTerm_rand_lt {L₀ Δ ts sz : Nat} (h : ts < L₀) : shiftTerm L₀ Δ (randTerm ts sz) = randTerm ts sz := by
  unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt h]

private theorem shiftTerm_setup_dhPk {L₀ Δ ts sz : Nat} (h : ts < L₀) :
    shiftTerm L₀ Δ (DY.DiffieHellman.dhPk (randTerm ts sz)) = DY.DiffieHellman.dhPk (randTerm ts sz) := by
  unfold shiftTerm; rw [mapRandIdx_dhPk, mapRandIdx_randTerm, shiftIdx_of_lt h]

private theorem shiftTerm_setup_vk {L₀ Δ ts sz : Nat} (h : ts < L₀) :
    shiftTerm L₀ Δ (DY.Signature.vk (randTerm ts sz)) = DY.Signature.vk (randTerm ts sz) := by
  unfold shiftTerm; rw [mapRandIdx_vk, mapRandIdx_randTerm, shiftIdx_of_lt h]

private theorem shiftTerm_setup_kemPk {L₀ Δ ts sz : Nat} (h : ts < L₀) :
    shiftTerm L₀ Δ (DY.PQKem.kemPk (randTerm ts sz)) = DY.PQKem.kemPk (randTerm ts sz) := by
  unfold shiftTerm; rw [mapRandIdx_kemPk, mapRandIdx_randTerm, shiftIdx_of_lt h]

private theorem setupTr_props_ind {L₀ : Nat} {P : ExecTrace → Prop}
    (hnil : P Trace.nil) (hrnd : ∀ tr n, P tr → P (tr.append (RndE n)))
    (hnet : ∀ tr m, P tr → DhNormalized m → (∀ Δ, shiftTerm L₀ Δ m = m) → P (tr.append (NetE m)))
    (hst : ∀ tr p st, P tr → DhNormalized st.sk → (∀ Δ, shiftTerm L₀ Δ st.sk = st.sk) → P (tr.append (StE p st)))
    (hev : ∀ tr ev, P tr → PQXDHEventDhNorm ev → (∀ Δ, shiftPQXDHEvent L₀ Δ ev = ev) → P (tr.append (EvE ev)))
    (a b : Participant) (withOpk : Bool) (hL₀ : (if withOpk then 23 else 18) ≤ L₀) :
    P (if withOpk then setupTr5 a b else setupTr4 a b) := by
  have h18 : 18 ≤ L₀ := by cases withOpk <;> simp at hL₀ <;> omega
  have hreg : ∀ (tr : ExecTrace) (p : Participant) (ts : Nat), ts < L₀ → P tr →
      P ((((tr.append (RndE 32)).append (EvE (.IdentityRegistered p (DY.DiffieHellman.dhPk (randTerm ts 32)) (DY.Signature.vk (randTerm ts 32)) true))).append
          (NetE (DY.DiffieHellman.dhPk (randTerm ts 32)))).append (NetE (DY.Signature.vk (randTerm ts 32))) |>.append
          (StE p { kind := .identity, sk := randTerm ts 32 })) := fun tr p ts hts htr =>
    hst _ p _ (hnet _ _ (hnet _ _ (hev _ _ (hrnd tr 32 htr)
      ⟨dhNormalized_dhPk.mpr (dhNormalized_randTerm ts 32), dhNormalized_vk.mpr (dhNormalized_randTerm ts 32)⟩
      (fun Δ => by dsimp only [shiftPQXDHEvent]; rw [shiftTerm_setup_dhPk hts, shiftTerm_setup_vk hts]))
      (dhNormalized_dhPk.mpr (dhNormalized_randTerm ts 32)) (fun _ => shiftTerm_setup_dhPk hts))
      (dhNormalized_vk.mpr (dhNormalized_randTerm ts 32)) (fun _ => shiftTerm_setup_vk hts))
      (dhNormalized_randTerm ts 32) (fun _ => shiftTerm_rand_lt hts)
  have htr1 : P (Symbolic.Swarm.CREF.TR.setupTr1 a) := hreg Trace.nil a 0 (by omega) hnil
  have htr2 : P (Symbolic.Swarm.CREF.TR.setupTr2 a b) := hreg _ b 5 (by omega) htr1
  have htr3 : P (Symbolic.Swarm.CREF.TR.setupTr3 a b) :=
    hnet _ _ (hnet _ _ (hst _ b _ (hev _ _ (hrnd _ 64 (hrnd _ 32 htr2))
      (dhNormalized_dhPk.mpr (dhNormalized_randTerm 10 32)) (fun _ => by dsimp only [shiftPQXDHEvent]; rw [shiftTerm_setup_dhPk (by omega)]))
      (dhNormalized_randTerm 10 32) (fun _ => shiftTerm_rand_lt (by omega)))
      (dhNormalized_dhPk.mpr (dhNormalized_randTerm 10 32)) (fun _ => shiftTerm_setup_dhPk (by omega)))
      (dhNormalized_sign.mpr ⟨dhNormalized_randTerm 5 32, dhNormalized_randTerm 11 64, dhNormalized_encodeEC (dhNormalized_dhPk.mpr (dhNormalized_randTerm 10 32))⟩)
      (fun _ => by unfold shiftTerm encodeEC; dsimp only [DY.Signature.sign, DY.Libsignal.TripleRatchet.litByte]; rw [mapRandIdx_sign, mapRandIdx_concat, mapRandIdx_literalToBytes, mapRandIdx_dhPk, mapRandIdx_randTerm, mapRandIdx_randTerm, mapRandIdx_randTerm, shiftIdx_of_lt (by omega), shiftIdx_of_lt (by omega), shiftIdx_of_lt (by omega)]; rfl)
  have htr4 : P (setupTr4 a b) :=
    hnet _ _ (hnet _ _ (hst _ b _ (hev _ _ (hrnd _ 64 (hrnd _ 64 htr3))
      (dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64)) (fun _ => by dsimp only [shiftPQXDHEvent]; rw [shiftTerm_setup_kemPk (by omega)]))
      (dhNormalized_randTerm 16 64) (fun _ => shiftTerm_rand_lt (by omega)))
      (dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64)) (fun _ => shiftTerm_setup_kemPk (by omega)))
      (dhNormalized_sign.mpr ⟨dhNormalized_randTerm 5 32, dhNormalized_randTerm 17 64, dhNormalized_encodeKEM (dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64))⟩)
      (fun _ => by unfold shiftTerm encodeKEM; dsimp only [DY.Signature.sign, DY.Libsignal.TripleRatchet.litByte]; rw [mapRandIdx_sign, mapRandIdx_concat, mapRandIdx_literalToBytes, mapRandIdx_kemPk, mapRandIdx_randTerm, mapRandIdx_randTerm, mapRandIdx_randTerm, shiftIdx_of_lt (by omega), shiftIdx_of_lt (by omega), shiftIdx_of_lt (by omega)]; rfl)
  cases withOpk
  · exact htr4
  · simp only [↓reduceIte] at hL₀ ⊢
    exact hnet _ _ (hst _ b _ (hev _ _ (hrnd _ 32 htr4)
      (dhNormalized_dhPk.mpr (dhNormalized_randTerm 22 32)) (fun _ => by dsimp only [shiftPQXDHEvent]; rw [shiftTerm_setup_dhPk (by omega)]))
      (dhNormalized_randTerm 22 32) (fun _ => shiftTerm_rand_lt (by omega)))
      (dhNormalized_dhPk.mpr (dhNormalized_randTerm 22 32)) (fun _ => shiftTerm_setup_dhPk (by omega))

private theorem setupTr_props_L0 (a b : Participant) (withOpk : Bool) :
    let tr := if withOpk then setupTr5 a b else setupTr4 a b
    let L₀ := baseLen withOpk
    (∀ i m, tr.getMessageSentAt i = some m → DhNormalized m ∧ ∀ Δ, shiftTerm L₀ Δ m = m) ∧
    (∀ i ls, tr.getLocalStateAt PQXDHState i = some ls → DhNormalized ls.state.sk ∧ ∀ Δ, shiftLocalPQXDH L₀ Δ ls = ls) ∧
    (∀ i, tr.getLocalStateAt TRState i = none) ∧
    (∀ i, tr.getEventAt TREvent i = none) ∧
    (∀ i, tr.getEventAt ComposedEvent i = none) ∧
    (∀ i ev, tr.getEventAt PQXDHEvent i = some ev → PQXDHEventDhNorm ev ∧ ∀ Δ, shiftPQXDHEvent L₀ Δ ev = ev) := by
  let L₀ := baseLen withOpk
  let Inv (tr : ExecTrace) : Prop :=
    (∀ i m, tr.getMessageSentAt i = some m → DhNormalized m ∧ ∀ Δ, shiftTerm L₀ Δ m = m) ∧
    (∀ i ls, tr.getLocalStateAt PQXDHState i = some ls → DhNormalized ls.state.sk ∧ ∀ Δ, shiftLocalPQXDH L₀ Δ ls = ls) ∧
    (∀ i, tr.getLocalStateAt TRState i = none) ∧ (∀ i, tr.getEventAt TREvent i = none) ∧
    (∀ i, tr.getEventAt ComposedEvent i = none) ∧
    (∀ i ev, tr.getEventAt PQXDHEvent i = some ev → PQXDHEventDhNorm ev ∧ ∀ Δ, shiftPQXDHEvent L₀ Δ ev = ev)
  have hstep : ∀ {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E), Inv tr →
      (∀ x : DY.Network.ExecEntryT, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Network.ExecEntryT) = some x → DhNormalized x.msg ∧ ∀ Δ, shiftTerm L₀ Δ x.msg = x.msg) →
      (∀ x : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState),
        (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = some x →
        DhNormalized x.st.state.sk ∧ ∀ Δ, shiftLocalPQXDH L₀ Δ x.st = x.st) →
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))) = none →
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none →
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = none →
      (∀ x : DY.ProtocolEvent.ExecEntryT PQXDHEvent, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = some x →
        PQXDHEventDhNorm x.ev ∧ ∀ Δ, shiftPQXDHEvent L₀ Δ x.ev = x.ev) → Inv (tr.append e) :=
    fun tr e ih h1 h2 h3 h4 h5 h6 =>
    ⟨fun i m hm => map_at?_append_pred (fun k x hx => ih.1 k x (by simpa only [getMessageSentAt_eq_map])) h1 i m (by simpa only [getMessageSentAt_eq_map] using hm),
     map_at?_append_pred ih.2.1 h2,
     fun i => by unfold DY.ExecTrace.getLocalStateAt; rw [at?_append_none_all tr e (fun k => Option.map_eq_none_iff.mp (ih.2.2.1 k)) h3 i]; rfl,
     fun i => by rw [getEventAt_eq_map, at?_append_none_all tr e (fun k => Option.map_eq_none_iff.mp (by rw [← getEventAt_eq_map]; exact ih.2.2.2.1 k)) h4 i]; rfl,
     fun i => by rw [getEventAt_eq_map, at?_append_none_all tr e (fun k => Option.map_eq_none_iff.mp (by rw [← getEventAt_eq_map]; exact ih.2.2.2.2.1 k)) h5 i]; rfl,
     fun i ev hev => map_at?_append_pred (fun k x hx => ih.2.2.2.2.2 k x (by simpa only [getEventAt_eq_map])) h6 i ev (by simpa only [getEventAt_eq_map] using hev)⟩
  refine setupTr_props_ind (L₀ := L₀) (P := Inv)
    ⟨fun i _ h => (by simp only [getMessageSentAt_eq_map, at?_nil i] at h; cases h),
     fun i _ h => (by simp [DY.ExecTrace.getLocalStateAt, at?_nil i] at h),
     fun i => (by simp [DY.ExecTrace.getLocalStateAt, at?_nil i]),
     fun i => (by simp only [getEventAt_eq_map, at?_nil i]; rfl),
     fun i => (by simp only [getEventAt_eq_map, at?_nil i]; rfl),
     fun i _ h => (by simp only [getEventAt_eq_map, at?_nil i] at h; cases h)⟩
    (fun tr n ih => hstep tr (RndE n) ih (fun _ h => by cases h) (fun _ h => by cases h) rfl rfl rfl (fun _ h => by cases h))
    (fun tr m ih hd hsh => hstep tr (NetE m) ih (proj_inj_imp ⟨hd, hsh⟩) (fun _ h => by cases h) rfl rfl rfl (fun _ h => by cases h))
    (fun tr p st ih hd hsh => hstep tr (StE p st) ih (fun _ h => by cases h)
      (proj_inj_imp ⟨hd, fun Δ => by unfold shiftLocalPQXDH; dsimp only; rw [hsh Δ]⟩) rfl rfl rfl (fun _ h => by cases h))
    (fun tr ev ih hd hsh => hstep tr (EvE ev) ih (fun _ h => by cases h) (fun _ h => by cases h) rfl rfl rfl (proj_inj_imp ⟨hd, hsh⟩))
    a b withOpk (by cases withOpk <;> simp [L₀, baseLen])

private theorem appendGen6_mid_props (tr : ExecTrace) (n1 n2 : Nat) (ev : PQXDHEvent)
    (p : Participant) (st : PQXDHState) (m1 m2 : DY.Bytes)
    (hev_ok : (∃ b s, ev = .SignedPrekeyPublished b s) ∨ (∃ b s, ev = .PQPrekeyPublished b s))
    (h1 : ∀ i, tr.getLocalStateAt TRState i = none) (h2 : ∀ i, tr.getEventAt TREvent i = none) (h3 : ∀ i, tr.getEventAt ComposedEvent i = none) :
    let tr' : ExecTrace := (((((tr.append (RndE n1)).append (RndE n2)).append (EvE ev)).append (StE p st)).append (NetE m1)).append (NetE m2)
    (∀ i, tr'.getLocalStateAt TRState i = none) ∧ (∀ i, tr'.getEventAt TREvent i = none) ∧ (∀ i, tr'.getEventAt ComposedEvent i = none) ∧
    (∀ j e, tr.length ≤ j → tr'.getEventAt PQXDHEvent j = some e → (∃ b s, e = .SignedPrekeyPublished b s) ∨ (∃ b s, e = .PQPrekeyPublished b s)) := by
  have hnone : ∀ {E₂ : Type} [ExecTraceTypes.Has E₂] (ht : ∀ i, (tr.at? i : Option E₂) = none)
      (h1 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (RndE n1) : ExecTrace.Entry) : Option E₂) = none)
      (h2 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (RndE n2) : ExecTrace.Entry) : Option E₂) = none)
      (h3 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (EvE ev) : ExecTrace.Entry) : Option E₂) = none)
      (h4 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (StE p st) : ExecTrace.Entry) : Option E₂) = none)
      (h5 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (NetE m1) : ExecTrace.Entry) : Option E₂) = none)
      (h6 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (NetE m2) : ExecTrace.Entry) : Option E₂) = none) (i : Nat),
      ((((((tr.append (RndE n1)).append (RndE n2)).append (EvE ev)).append (StE p st)).append (NetE m1)).append (NetE m2) |>.at? i : Option E₂) = none :=
    fun ht h1 h2 h3 h4 h5 h6 => at?_append_none_all _ _ (at?_append_none_all _ _ (at?_append_none_all _ _ (at?_append_none_all _ _ (at?_append_none_all _ _ (at?_append_none_all _ _ ht h1) h2) h3) h4) h5) h6
  refine ⟨fun i => by unfold DY.ExecTrace.getLocalStateAt; rw [hnone (fun k => Option.map_eq_none_iff.mp (h1 k)) rfl rfl rfl rfl rfl rfl i]; rfl,
    fun i => by rw [getEventAt_eq_map, hnone (fun k => Option.map_eq_none_iff.mp (by rw [← getEventAt_eq_map]; exact h2 k)) rfl rfl rfl rfl rfl rfl i]; rfl,
    fun i => by rw [getEventAt_eq_map, hnone (fun k => Option.map_eq_none_iff.mp (by rw [← getEventAt_eq_map]; exact h3 k)) rfl rfl rfl rfl rfl rfl i]; rfl, ?_⟩
  intro j e hj hev; simp only [getEventAt_eq_map] at hev; rcases Option.map_eq_some_iff.mp hev with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩
  · rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
    rcases at?_append_cases hx with ⟨hlt, _⟩ | ⟨_, hq⟩
    · omega
    · cases hq
  · rw [proj_inj] at hq; injection hq with hq; subst hq; exact hev_ok

private theorem appendGenSpk_mid_props (tr : ExecTrace) (p : Participant) (ik : DY.Bytes)
    (h1 : ∀ i, tr.getLocalStateAt TRState i = none) (h2 : ∀ i, tr.getEventAt TREvent i = none) (h3 : ∀ i, tr.getEventAt ComposedEvent i = none) :
    (∀ i, (appendGenSpk tr p ik).getLocalStateAt TRState i = none) ∧
    (∀ i, (appendGenSpk tr p ik).getEventAt TREvent i = none) ∧
    (∀ i, (appendGenSpk tr p ik).getEventAt ComposedEvent i = none) ∧
    (∀ j e, tr.length ≤ j → (appendGenSpk tr p ik).getEventAt PQXDHEvent j = some e →
      (∃ b s, e = .SignedPrekeyPublished b s) ∨ (∃ b s, e = .PQPrekeyPublished b s)) := by
  unfold appendGenSpk; exact appendGen6_mid_props tr 32 64 _ p _ _ _ (Or.inl ⟨p, _, rfl⟩) h1 h2 h3

private theorem appendGenPq_mid_props (tr : ExecTrace) (p : Participant) (ik : DY.Bytes)
    (h1 : ∀ i, tr.getLocalStateAt TRState i = none) (h2 : ∀ i, tr.getEventAt TREvent i = none) (h3 : ∀ i, tr.getEventAt ComposedEvent i = none) :
    (∀ i, (appendGenPq tr p ik).getLocalStateAt TRState i = none) ∧
    (∀ i, (appendGenPq tr p ik).getEventAt TREvent i = none) ∧
    (∀ i, (appendGenPq tr p ik).getEventAt ComposedEvent i = none) ∧
    (∀ j e, tr.length ≤ j → (appendGenPq tr p ik).getEventAt PQXDHEvent j = some e →
      (∃ b s, e = .SignedPrekeyPublished b s) ∨ (∃ b s, e = .PQPrekeyPublished b s)) := by
  unfold appendGenPq; exact appendGen6_mid_props tr 64 64 _ p _ _ _ (Or.inr ⟨p, _, rfl⟩) h1 h2 h3

/-- Initial trace-shift relation connecting `setupTrace r0` and `setupTraceN ks` for
`ks.nA = 0`, `ks.nB = if r0.withOpk then 1 else 0`. -/
theorem shiftTraceRel_setup (ks : KeygenSetup) (r0 : ProtocolSetup)
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0) :
    ShiftTraceRel (baseLen r0.withOpk) (extraDelta r0.withOpk) (setupTrace r0) (setupTraceN ks) := by
  have hNe' : ks.alice ≠ ks.bob := by rwa [hA, hB]
  have hlen0 : (setupTrace r0).length = baseLen r0.withOpk := setupTrace_length_eq r0 hNe
  have hlenN : (setupTraceN ks).length = baseLen r0.withOpk + extraDelta r0.withOpk := setupTraceN_length_eq ks hNe' hnA hnB
  have hprops := setupTr_props_L0 r0.alice r0.bob r0.withOpk
  rw [← setupTrace_eq_explicit r0 hNe] at hprops
  have hmid : (∀ i, (setupTraceN ks).getLocalStateAt TRState i = none) ∧
      (∀ i, (setupTraceN ks).getEventAt TREvent i = none) ∧ (∀ i, (setupTraceN ks).getEventAt ComposedEvent i = none) ∧
      (∀ j ev, baseLen r0.withOpk ≤ j → (setupTraceN ks).getEventAt PQXDHEvent j = some ev →
        (∃ b s, ev = .SignedPrekeyPublished b s) ∨ (∃ b s, ev = .PQPrekeyPublished b s)) := by
    rw [setupTraceN_eq_explicit ks hNe' hnA hnB, hA, hB]
    have h4 := hprops.2.2
    have hlen_exp : (if r0.withOpk then setupTr5 r0.alice r0.bob else setupTr4 r0.alice r0.bob).length = baseLen r0.withOpk := by
      rw [← setupTrace_eq_explicit r0 hNe]; exact hlen0
    rw [setupTrace_eq_explicit r0 hNe] at h4
    cases hw : r0.withOpk
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, setupTraceNExplicit, baseLen] at h4 hlen_exp ⊢
      have p1 := appendGenSpk_mid_props (setupTr4 r0.alice r0.bob) r0.alice (randTerm 0 32) h4.1 h4.2.1 h4.2.2.1
      have p2 := appendGenPq_mid_props (appendGenSpk (setupTr4 r0.alice r0.bob) r0.alice (randTerm 0 32)) r0.alice (randTerm 0 32) p1.1 p1.2.1 p1.2.2.1
      refine ⟨p2.1, p2.2.1, p2.2.2.1, fun j ev hj hev => ?_⟩
      by_cases hj1 : (appendGenSpk (setupTr4 r0.alice r0.bob) r0.alice (randTerm 0 32)).length ≤ j
      · exact p2.2.2.2 j ev hj1 hev
      · exact p1.2.2.2 j ev (by omega) (by simp only [getEventAt_eq_map] at hev ⊢; rwa [← appendGenPq_at?_lt _ _ _ (by omega : j < _)])
    · simp only [hw, ↓reduceIte, setupTraceNExplicit, baseLen] at h4 hlen_exp ⊢
      have p0 := appendGenPq_mid_props (setupTr5 r0.alice r0.bob) r0.bob (randTerm 5 32) h4.1 h4.2.1 h4.2.2.1
      have p1 := appendGenSpk_mid_props (appendGenPq (setupTr5 r0.alice r0.bob) r0.bob (randTerm 5 32)) r0.alice (randTerm 0 32) p0.1 p0.2.1 p0.2.2.1
      have p2 := appendGenPq_mid_props (appendGenSpk (appendGenPq (setupTr5 r0.alice r0.bob) r0.bob (randTerm 5 32)) r0.alice (randTerm 0 32)) r0.alice (randTerm 0 32) p1.1 p1.2.1 p1.2.2.1
      refine ⟨p2.1, p2.2.1, p2.2.2.1, fun j ev hj hev => ?_⟩
      by_cases hj2 : (appendGenSpk (appendGenPq (setupTr5 r0.alice r0.bob) r0.bob (randTerm 5 32)) r0.alice (randTerm 0 32)).length ≤ j
      · exact p2.2.2.2 j ev hj2 hev
      · have hev1 : (appendGenSpk (appendGenPq (setupTr5 r0.alice r0.bob) r0.bob (randTerm 5 32)) r0.alice (randTerm 0 32)).getEventAt PQXDHEvent j = some ev := by
          simp only [getEventAt_eq_map] at hev ⊢; rwa [← appendGenPq_at?_lt _ _ _ (by omega : j < _)]
        by_cases hj1 : (appendGenPq (setupTr5 r0.alice r0.bob) r0.bob (randTerm 5 32)).length ≤ j
        · exact p1.2.2.2 j ev hj1 hev1
        · exact p0.2.2.2 j ev (by omega) (by simp only [getEventAt_eq_map] at hev1 ⊢; rwa [← appendGenSpk_at?_lt _ _ _ (by omega : j < _)])
  have hat_shift : ∀ {E : Type} [ExecTraceTypes.Has E] {β : Type} (ext : E → β) (f : β → β)
      (hf : ∀ i x, ((setupTrace r0).at? i : Option E).map ext = some x → f x = x) (i : Nat),
      ((setupTraceN ks).at? (shiftIdx (baseLen r0.withOpk) (extraDelta r0.withOpk) i) : Option E).map ext =
        (((setupTrace r0).at? i : Option E).map ext).map f := by
    intro E _ β ext f hf i
    by_cases hi : i < baseLen r0.withOpk
    · rw [shiftIdx_of_lt hi, setupTraceN_at?_lt ks r0 hA hB hNe hnA hnB hi]
      cases hm : ((setupTrace r0).at? i : Option E).map ext with
      | none => rfl
      | some x => simp only [Option.map_some, hf i x hm]
    · rw [at?_ge_len _ (by rw [shiftIdx_of_ge (by omega)]; omega), at?_ge_len _ (by omega)]; rfl
  refine
    { len0_ge := by omega, lenN_eq := by omega,
      net_eq := fun i => by simp only [getMessageSentAt_eq_map]; exact hat_shift (fun x : DY.Network.ExecEntryT => x.msg) (shiftTerm _ _) (fun k m hm => (hprops.1 k m (by rw [getMessageSentAt_eq_map]; exact hm)).2 _) i,
      net_dh := fun i m hm => (hprops.1 i m hm).1,
      base_knows := by
        rw [setupTrace_eq_explicit r0 hNe]
        exact setupTr_props_ind (L₀ := 26) (P := fun tr => ∀ x, tr.BaseAttackerKnows x → ∃ i, tr.getMessageSentAt i = some x)
          (fun _ hx => by simp [DY.Trace.BaseAttackerKnows_eq_1] at hx)
          (fun tr n ih => base_knows_append_of_other ih (fun x hx => (baseAttackerKnows_append_rnd tr n x).mp hx))
          (fun tr m ih _ _ => base_knows_append_net ih)
          (fun tr p st ih _ _ => base_knows_append_of_other ih (fun x hx => (baseAttackerKnows_append_st tr p st x).mp hx))
          (fun tr ev ih _ _ => base_knows_append_of_other ih (fun x hx => (baseAttackerKnows_append_ev tr ev x).mp hx))
          r0.alice r0.bob r0.withOpk (by cases r0.withOpk <;> simp),
      rnd_eq := fun i => by
        by_cases hi : i < baseLen r0.withOpk
        · rw [shiftIdx_of_lt hi]; exact setupTraceN_at?_lt ks r0 hA hB hNe hnA hnB hi
        · rw [at?_ge_len _ (by rw [shiftIdx_of_ge (by omega)]; omega), at?_ge_len _ (by omega)],
      pqSt_eq := fun i => (by unfold DY.ExecTrace.getLocalStateAt; exact hat_shift (fun x : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState) => x.st) (shiftLocalPQXDH _ _) (fun k ls hls => (hprops.2.1 k ls hls).2 _) i),
      pqSt_dh := fun i ls hls => (hprops.2.1 i ls hls).1,
      trSt_eq := fun i => (by rw [hmid.1, hprops.2.2.1]; rfl),
      trSt_dh := fun i ls hls => (by rw [hprops.2.2.1] at hls; cases hls),
      trSt_mid := fun j _ _ => hmid.1 j,
      trEv_eq := fun i => (by rw [hmid.2.1, hprops.2.2.2.1]; rfl),
      trEv_dh := fun i ev hev => (by rw [hprops.2.2.2.1] at hev; cases hev),
      trEv_mid := fun j _ _ => hmid.2.1 j,
      pqEv_eq := fun i => (by simp only [getEventAt_eq_map]; exact hat_shift (fun x : DY.ProtocolEvent.ExecEntryT PQXDHEvent => x.ev) (shiftPQXDHEvent _ _) (fun k ev hev => (hprops.2.2.2.2.2 k ev (by rw [getEventAt_eq_map]; exact hev)).2 _) i),
      pqEv_dh := fun i ev hev => (hprops.2.2.2.2.2 i ev hev).1,
      pqEv_mid := fun j ev h1 _ hev => hmid.2.2.2 j ev h1 hev,
      cEv_eq := fun i => (by rw [hmid.2.2.1, hprops.2.2.2.2.1]; rfl),
      cEv_dh := fun i ev hev => (by rw [hprops.2.2.2.2.1] at hev; cases hev),
      cEv_mid := fun j _ _ => hmid.2.2.1 j }

/-! ## 5. Trace-Query Commutation and `stepView_shiftStep` -/

private theorem map_filterMap_eq {α β γ : Type} (l : List α) (f : α → Option β) (g : β → γ) :
    (l.filterMap f).map g = l.filterMap (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons]
    cases f a <;> simp [ih]

private theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem range'_add_eq (a s n : Nat) :
    List.range' (s + a) n = (List.range' s n).map (· + a) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons]
    rw [show s + a + 1 = s + 1 + a by omega]
    exact congrArg _ (ih (s + 1))

/-- Splits `List.range (n + Δ)` (for `L₀ ≤ n`) into `[0..L₀) ++ [L₀..L₀+Δ) ++ [L₀+Δ..n+Δ)`. -/
theorem range_add_split {L₀ Δ n : Nat} (hge : L₀ ≤ n) :
    List.range (n + Δ) =
      List.range L₀ ++ List.range' L₀ Δ ++ (List.range' L₀ (n - L₀)).map (· + Δ) := by
  have h1 : List.range (n + Δ) = List.range' 0 (n + Δ) := List.range_eq_range'
  have h2 : n + Δ = L₀ + (Δ + (n - L₀)) := by omega
  rw [h1, h2, ← List.range'_append, ← List.range'_append, ← List.range_eq_range', ← List.append_assoc]
  simp only [Nat.zero_add, Nat.one_mul]
  rw [range'_add_eq Δ L₀ (n - L₀)]

theorem range_split_L0 {L₀ n : Nat} (hge : L₀ ≤ n) :
    List.range n = List.range L₀ ++ List.range' L₀ (n - L₀) := by
  have h1 : List.range n = List.range' 0 n := List.range_eq_range'
  have h2 : n = L₀ + (n - L₀) := by omega
  rw [h1, h2, ← List.range'_append, ← List.range_eq_range']
  simp

/-- Generic `List.range` `any` transfer across `shiftIdx L₀ Δ` when the middle `[L₀, L₀ + Δ)`
evaluates to `false`. -/
theorem range_any_shift {L₀ Δ n : Nat} (hge : L₀ ≤ n) (p0 pN : Nat → Bool)
    (hmid : ∀ j, L₀ ≤ j → j < L₀ + Δ → pN j = false)
    (heq : ∀ i, i < n → pN (shiftIdx L₀ Δ i) = p0 i) :
    (List.range (n + Δ)).any pN = (List.range n).any p0 := by
  rw [range_add_split hge, range_split_L0 hge]
  simp only [List.any_append, List.any_map]
  have h1 : (List.range L₀).any pN = (List.range L₀).any p0 := by
    apply list_any_congr
    intro i hi; rw [List.mem_range] at hi
    have hsi := shiftIdx_of_lt (Δ := Δ) hi
    conv_lhs => rw [← hsi]
    exact heq i (by omega)
  have h2 : (List.range' L₀ Δ).any pN = false := by
    rw [List.any_eq_false]
    intro j hj; rw [List.mem_range'_1] at hj
    simp [hmid j hj.1 hj.2]
  have h3 : (List.range' L₀ (n - L₀)).any (pN ∘ (· + Δ)) = (List.range' L₀ (n - L₀)).any p0 := by
    apply list_any_congr
    intro i hi; rw [List.mem_range'_1] at hi
    dsimp only [Function.comp]
    have hsi := shiftIdx_of_ge (Δ := Δ) hi.1
    conv_lhs => rw [← hsi]
    exact heq i (by omega)
  rw [h1, h2, h3, Bool.or_false]

/-- Generic `List.range` `filterMap` transfer across `shiftIdx L₀ Δ` when the middle `[L₀, L₀ + Δ)`
evaluates to `none`. -/
theorem range_filterMap_shift {α β : Type} {L₀ Δ n : Nat} (hge : L₀ ≤ n)
    (f0 : Nat → Option α) (fN : Nat → Option β) (g : α → β)
    (hmid : ∀ j, L₀ ≤ j → j < L₀ + Δ → fN j = none)
    (heq : ∀ i, i < n → fN (shiftIdx L₀ Δ i) = (f0 i).map g) :
    (List.range (n + Δ)).filterMap fN = ((List.range n).filterMap f0).map g := by
  rw [range_add_split hge, range_split_L0 hge]
  simp only [List.filterMap_append, List.map_append, List.filterMap_map]
  have h1 : (List.range L₀).filterMap fN = ((List.range L₀).filterMap f0).map g := by
    rw [map_filterMap_eq]
    apply List.filterMap_congr
    intro i hi; rw [List.mem_range] at hi
    have hsi := shiftIdx_of_lt (Δ := Δ) hi
    conv_lhs => rw [← hsi]
    exact heq i (by omega)
  have h2 : (List.range' L₀ Δ).filterMap fN = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro j hj; rw [List.mem_range'_1] at hj; exact hmid j hj.1 hj.2
  have h3 : (List.range' L₀ (n - L₀)).filterMap (fN ∘ (· + Δ)) =
      ((List.range' L₀ (n - L₀)).filterMap f0).map g := by
    rw [map_filterMap_eq]
    apply List.filterMap_congr
    intro i hi; rw [List.mem_range'_1] at hi
    dsimp only [Function.comp]
    have hsi := shiftIdx_of_ge (Δ := Δ) hi.1
    conv_lhs => rw [← hsi]
    exact heq i (by omega)
  rw [h1, h2, List.append_nil, h3]

private theorem option_map_shift_cases {E β : Type} {f : E → β} {g : β → β}
    {o0 oN : Option E} (heq : oN.map f = (o0.map f).map g) :
    (o0 = none ∧ oN = none) ∨ ∃ e0 eN, o0 = some e0 ∧ oN = some eN ∧ f eN = g (f e0) := by
  cases o0 <;> cases oN <;> simp only [Option.map_none, Option.map_some] at heq
  · exact Or.inl ⟨rfl, rfl⟩
  · cases heq
  · cases heq
  · exact Or.inr ⟨_, _, rfl, rfl, Option.some.inj heq⟩

private theorem anyEvent_shift {Ev : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} (hr : ShiftTraceRel L₀ Δ tr0 trN)
    {sh : Ev → Ev} {p0 pN : Ev → Bool}
    (heq : ∀ i, trN.getEventAt Ev (shiftIdx L₀ Δ i) = (tr0.getEventAt Ev i).map sh)
    (hmid : ∀ j ev, L₀ ≤ j → j < L₀ + Δ → trN.getEventAt Ev j = some ev → pN ev = false)
    (hmatch : ∀ i ev, tr0.getEventAt Ev i = some ev → pN (sh ev) = p0 ev) :
    DY.Libsignal.TripleRatchet.anyEventOnTrace Ev trN pN =
    DY.Libsignal.TripleRatchet.anyEventOnTrace Ev tr0 p0 := by
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
      DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.lenN_eq]
  refine range_any_shift hr.len0_ge _ _ (fun j hj1 hj2 => ?_) (fun i _ => ?_)
  · cases hev : (trN.at? j : Option (DY.ProtocolEvent.ExecEntryT Ev)) with
    | none => rfl
    | some e => exact hmid j e.ev hj1 hj2 (by simp only [getEventAt_eq_map, hev]; rfl)
  · rcases option_map_shift_cases (f := fun e : DY.ProtocolEvent.ExecEntryT Ev => e.ev) (g := sh)
        (by simpa only [getEventAt_eq_map] using heq i) with ⟨h0, hN⟩ | ⟨e0, eN, h0, hN, hfe⟩
    · rw [h0, hN]
    · rw [h0, hN]; dsimp only; rw [hfe]
      exact hmatch i e0.ev (by simp only [getEventAt_eq_map, h0]; rfl)

theorem shiftTraceRel_isCurrentSnapshot {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (stateIdx : Nat) :
    isCurrentSnapshot trN (shiftIdx L₀ Δ stateIdx) = isCurrentSnapshot tr0 stateIdx := by
  unfold isCurrentSnapshot DY.Libsignal.TripleRatchet.getStoredLocalStateAt?
  have hget : ∀ k, (trN.at? (shiftIdx L₀ Δ k) : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).map (·.st) =
      ((tr0.at? k : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).map (·.st)).map (shiftLocalTR L₀ Δ) :=
    hr.trSt_eq
  rw [hr.lenN_eq, hget stateIdx]
  cases h : (tr0.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))).map (·.st) with
  | none => rfl
  | some ls =>
    simp only [Option.map_some]
    by_cases hlt : stateIdx < L₀
    · rw [shiftIdx_of_lt hlt]
      have hlen0 := hr.len0_ge
      rw [show tr0.length + Δ - (stateIdx + 1) = (L₀ - (stateIdx + 1)) + (Δ + (tr0.length - L₀)) by omega,
          show tr0.length - (stateIdx + 1) = (L₀ - (stateIdx + 1)) + (tr0.length - L₀) by omega,
          ← List.range'_append, ← List.range'_append, ← List.range'_append]
      simp only [Nat.one_mul, show stateIdx + 1 + (L₀ - (stateIdx + 1)) = L₀ by omega]
      rw [range'_add_eq Δ L₀ (tr0.length - L₀)]
      simp only [List.all_append, List.all_map]
      congr 1
      · exact list_all_congr fun i hi => by
          rw [List.mem_range'_1] at hi
          have hsi := shiftIdx_of_lt (Δ := Δ) (show i < L₀ by omega)
          conv_lhs => rw [← hsi]
          rw [hget i]; cases (tr0.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))).map (·.st) <;> rfl
      · rw [List.all_eq_true.mpr (fun j hj => by
            rw [List.mem_range'_1] at hj
            have hnone := hr.trSt_mid j hj.1 hj.2
            unfold DY.ExecTrace.getLocalStateAt at hnone; rw [hnone]), Bool.true_and]
        exact list_all_congr fun i hi => by
          rw [List.mem_range'_1] at hi; dsimp only [Function.comp]
          have hsi := shiftIdx_of_ge (Δ := Δ) hi.1
          conv_lhs => rw [← hsi]
          rw [hget i]; cases (tr0.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))).map (·.st) <;> rfl
    · rw [shiftIdx_of_ge (by omega : L₀ ≤ stateIdx),
          show tr0.length + Δ - (stateIdx + Δ + 1) = tr0.length - (stateIdx + 1) by omega,
          show stateIdx + Δ + 1 = (stateIdx + 1) + Δ by omega,
          range'_add_eq Δ (stateIdx + 1) (tr0.length - (stateIdx + 1)), List.all_map]
      exact list_all_congr fun i hi => by
        rw [List.mem_range'_1] at hi; dsimp only [Function.comp]
        have hsi := shiftIdx_of_ge (Δ := Δ) (show L₀ ≤ i by omega)
        conv_lhs => rw [← hsi]
        rw [hget i]; cases (tr0.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))).map (·.st) <;> rfl

theorem shiftTraceRel_isSkippedChainCurrent {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (skIdx : Nat) :
    isSkippedChainCurrent trN (shiftIdx L₀ Δ skIdx) = isSkippedChainCurrent tr0 skIdx := by
  unfold isSkippedChainCurrent
  rw [hr.trEv_eq skIdx, hr.lenN_eq]
  cases hev : tr0.getEventAt TREvent skIdx with
  | none => rfl
  | some ev =>
    have hevdh := hr.trEv_dh skIdx ev hev
    cases ev with
    | SkippedKeyStored s pk n seed rIdx srcIdx =>
      simp only [Option.map_some, shiftTREvent]
      refine range_any_shift hr.len0_ge _ _ (fun j hj1 hj2 => ?_) (fun i _ => ?_)
      · have hnone := hr.trSt_mid j hj1 hj2; unfold DY.ExecTrace.getLocalStateAt at hnone
        cases hat : (trN.at? j : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))) with
        | none => simp | some _ => rw [hat] at hnone; cases hnone
      · rw [shiftTraceRel_isCurrentSnapshot hr i]; congr 1
        rcases option_map_shift_cases
            (f := fun e : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState) => e.st)
            (g := shiftLocalTR L₀ Δ) (hr.trSt_eq i) with ⟨h0, hN⟩ | ⟨e0, eN, h0, hN, hfe⟩
        · rw [h0, hN]
        · rw [h0, hN]; dsimp only
          have hdh0 := hr.trSt_dh i e0.st (by simp [DY.ExecTrace.getLocalStateAt, h0])
          simp only [hfe, shiftLocalTR]
          congr 1
          · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            refine and_congr_right fun _ => ?_
            rw [shiftTRState_sessionInfo]
            exact ⟨shiftSessionInfo_inj L₀ Δ hdh0.2.2.2.2.2.1 hevdh.1,
                   congrArg (shiftSessionInfo L₀ Δ)⟩
          · dsimp only [shiftTRState, shiftDRState]
            rw [← shiftTerm_findRecvChain L₀ Δ (fun c hc => (hdh0.2.2.2.2.2.2.2 c hc).1) hevdh.2.1]
            cases findRecvChain e0.st.state.toDRState.recv pk <;> rfl
    | _ => simp [shiftTREvent]

theorem shiftTraceRel_opkUsedB {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (b : Participant) {opk : DY.Bytes} (hopk : DhNormalized opk) :
    DY.Libsignal.PQXDH.opkUsedB trN b (shiftTerm L₀ Δ opk) = DY.Libsignal.PQXDH.opkUsedB tr0 b opk :=
  anyEvent_shift hr hr.pqEv_eq
    (fun j ev hj1 hj2 hev => by rcases hr.pqEv_mid j ev hj1 hj2 hev with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    (fun i ev hev => by
      have hdh := hr.pqEv_dh i ev hev
      cases ev with
      | OPKUsed b' opk' =>
        simp only [shiftPQXDHEvent]; apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact and_congr_right fun _ => ⟨shiftTerm_inj_of_dhNormalized L₀ Δ hdh hopk, congrArg _⟩
      | _ => simp [shiftPQXDHEvent])

theorem shiftTraceRel_skippedKeyUsedB {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (skIdx : Nat) :
    skippedKeyUsedB trN (shiftIdx L₀ Δ skIdx) = skippedKeyUsedB tr0 skIdx :=
  anyEvent_shift hr hr.trEv_eq
    (fun j _ hj1 hj2 hev => by rw [hr.trEv_mid j hj1 hj2] at hev; cases hev)
    (fun _ ev _ => by
      cases ev with
      | SkippedKeyUsed _ idx' =>
        simp only [shiftTREvent]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        exact ⟨shiftIdx_inj, congrArg _⟩
      | _ => simp [shiftTREvent])

theorem shiftTraceRel_receiverKeyUsedB {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {s : SessionInfo} {seed : DY.Bytes}
    (hs : DhNormalized s.sid) (hseed : DhNormalized seed) (n : UInt32) (rIdx : Nat) :
    DY.Libsignal.TripleRatchet.receiverKeyUsedB trN (shiftSessionInfo L₀ Δ s)
        (shiftTerm L₀ Δ seed) n rIdx =
      DY.Libsignal.TripleRatchet.receiverKeyUsedB tr0 s seed n rIdx :=
  anyEvent_shift hr hr.trEv_eq
    (fun j _ hj1 hj2 hev => by rw [hr.trEv_mid j hj1 hj2] at hev; cases hev)
    (fun i ev hev => by
      have hdh := hr.trEv_dh i ev hev
      cases ev with
      | MessageKey s' dir seed' _ _ _ _ =>
        cases dir with
        | sender => rfl
        | receiver =>
          simp only [shiftTREvent]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          exact and_congr ⟨shiftSessionInfo_inj L₀ Δ hdh.1 hs, congrArg _⟩
            (and_congr ⟨shiftTerm_inj_of_dhNormalized L₀ Δ hdh.2.1 hseed, congrArg _⟩ Iff.rfl)
      | _ => simp [shiftTREvent])

theorem shiftTraceRel_sessionHasDecrypted {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {s : SessionInfo} (hs : DhNormalized s.sid)
    {stateIdx : Nat} (_hle : stateIdx ≤ tr0.length) :
    sessionHasDecrypted trN (shiftSessionInfo L₀ Δ s) (shiftIdx L₀ Δ stateIdx) =
      sessionHasDecrypted tr0 s stateIdx := by
  unfold sessionHasDecrypted
  have hpt : ∀ i,
      (match trN.getEventAt TREvent (shiftIdx L₀ Δ i) with
        | some (.MessageKey s' .receiver _ _ _ _ _) => decide (s' = shiftSessionInfo L₀ Δ s)
        | _ => false) =
      (match tr0.getEventAt TREvent i with
        | some (.MessageKey s' .receiver _ _ _ _ _) => decide (s' = s)
        | _ => false) := fun i => by
    rw [hr.trEv_eq i]
    cases hev : tr0.getEventAt TREvent i with
    | none => rfl
    | some ev =>
      have hdh := hr.trEv_dh i ev hev
      cases ev with
      | MessageKey s' dir _ _ _ _ _ =>
        cases dir with
        | sender => rfl
        | receiver =>
          simp only [Option.map_some, shiftTREvent]; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact ⟨shiftSessionInfo_inj L₀ Δ hdh.1 hs, congrArg _⟩
      | _ => rfl
  by_cases hlt : stateIdx < L₀
  · rw [shiftIdx_of_lt hlt]
    exact list_any_congr fun j hj => by
      rw [List.mem_range] at hj
      have hsj := shiftIdx_of_lt (Δ := Δ) (show j < L₀ by omega)
      conv_lhs => rw [← hsj]
      exact hpt j
  · rw [shiftIdx_of_ge (by omega : L₀ ≤ stateIdx)]
    exact range_any_shift (by omega : L₀ ≤ stateIdx) _ _
      (fun j hj1 hj2 => by rw [hr.trEv_mid j hj1 hj2]) (fun i _ => hpt i)

theorem shiftTraceRel_sessionHandshakeEvents {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) {s : SessionInfo} (hs : DhNormalized s.sid) :
    sessionHandshakeEvents trN (shiftSessionInfo L₀ Δ s) =
      (sessionHandshakeEvents tr0 s).map (shiftPQXDHEvent L₀ Δ) := by
  unfold sessionHandshakeEvents
  rw [hr.lenN_eq]
  refine range_filterMap_shift hr.len0_ge _ _ (shiftPQXDHEvent L₀ Δ) (fun j hj1 hj2 => ?_) (fun i _ => ?_)
  · rw [hr.cEv_mid j hj1 hj2]
  · rw [hr.cEv_eq i]
    cases hev : tr0.getEventAt ComposedEvent i with
    | none => rfl
    | some ev =>
      have hdh := hr.cEv_dh i ev hev
      cases ev with
      | HandshakeSession s' d =>
        simp only [Option.map_some, shiftComposedEvent]
        by_cases heq : s' = s
        · subst heq; simp only [↓reduceIte, hr.pqEv_eq d]
        · have hne : shiftSessionInfo L₀ Δ s' ≠ shiftSessionInfo L₀ Δ s :=
            fun h => heq (shiftSessionInfo_inj L₀ Δ hdh hs h)
          simp only [heq, hne, ↓reduceIte, Option.map_none]

theorem shiftTraceRel_pendingPreKey {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (stateIdx : Nat) :
    pendingPreKey trN (shiftIdx L₀ Δ stateIdx) =
      (pendingPreKey tr0 stateIdx).map (fun p => (shiftTerm L₀ Δ p.1, shiftTerm L₀ Δ p.2)) := by
  unfold pendingPreKey
  rw [hr.trSt_eq stateIdx]
  cases hls : tr0.getLocalStateAt TRState stateIdx with
  | none => rfl
  | some ls =>
    have hlt : stateIdx < tr0.length := by
      by_contra hge
      have hnone : tr0.getLocalStateAt TRState stateIdx = none := by
        unfold DY.ExecTrace.getLocalStateAt; rw [at?_ge_len tr0 (by omega)]; rfl
      rw [hnone] at hls; cases hls
    have hdh := hr.trSt_dh stateIdx ls hls
    have hdec := shiftTraceRel_sessionHasDecrypted hr (s := ls.state.sessionInfo ls.participant)
      hdh.2.2.2.2.2.1 (stateIdx := stateIdx) (by omega)
    have hhs := shiftTraceRel_sessionHandshakeEvents hr (s := ls.state.sessionInfo ls.participant)
      hdh.2.2.2.2.2.1
    dsimp only [Option.map_some, shiftLocalTR]
    rw [shiftTRState_sessionInfo, hdec, hhs]
    cases sessionHasDecrypted tr0 (ls.state.sessionInfo ls.participant) stateIdx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      induction sessionHandshakeEvents tr0 (ls.state.sessionInfo ls.participant) with
      | nil => rfl
      | cons e es ih =>
        cases e <;> simp [shiftPQXDHEvent, ih]
    · rfl

theorem shiftTraceRel_sessionBaseKeys {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (stateIdx : Nat) :
    sessionBaseKeys trN (shiftIdx L₀ Δ stateIdx) =
      (sessionBaseKeys tr0 stateIdx).map (shiftTerm L₀ Δ) := by
  unfold sessionBaseKeys
  rw [hr.trSt_eq stateIdx]
  cases hls : tr0.getLocalStateAt TRState stateIdx with
  | none => rfl
  | some ls =>
    have hdh := hr.trSt_dh stateIdx ls hls
    simp only [Option.map_some, shiftLocalTR, shiftTRState_sessionInfo]
    rw [shiftTraceRel_sessionHandshakeEvents hr (s := ls.state.sessionInfo ls.participant)
      hdh.2.2.2.2.2.1]
    induction sessionHandshakeEvents tr0 (ls.state.sessionInfo ls.participant) with
    | nil => rfl
    | cons e es ih =>
      cases e <;> simp [shiftPQXDHEvent, ih]

theorem shiftTraceRel_bobDoneBaseKeys {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) :
    bobDoneBaseKeysKg trN = (bobDoneBaseKeys tr0).map (shiftTerm L₀ Δ) := by
  unfold bobDoneBaseKeysKg bobDoneBaseKeys
  rw [hr.lenN_eq]
  refine range_filterMap_shift hr.len0_ge _ _ (shiftTerm L₀ Δ) (fun j hj1 hj2 => ?_) (fun i _ => ?_)
  · cases hev : trN.getEventAt PQXDHEvent j with
    | none => rfl
    | some ev =>
      rcases hr.pqEv_mid j ev hj1 hj2 hev with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · rw [hr.pqEv_eq i]
    cases tr0.getEventAt PQXDHEvent i with
    | none => rfl
    | some ev => cases ev <;> rfl

theorem shiftTraceRel_bobDoneLrBaseKeys {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hL0 : 18 ≤ L₀)
    (hlr : ∀ i b a ikB ikA spk pqpk opk ek ct keys,
      tr0.getEventAt PQXDHEvent i = some (.BobDone b a ikB ikA spk pqpk opk ek ct keys) →
      pqpk = DY.PQKem.kemPk (randTerm 16 64)) :
    bobDoneLrBaseKeysKg trN = (bobDoneBaseKeys tr0).map (shiftTerm L₀ Δ) := by
  unfold bobDoneLrBaseKeysKg bobDoneBaseKeys
  rw [hr.lenN_eq]
  refine range_filterMap_shift hr.len0_ge _ _ (shiftTerm L₀ Δ) (fun j hj1 hj2 => ?_) (fun i _ => ?_)
  · cases hev : trN.getEventAt PQXDHEvent j with
    | none => rfl
    | some ev =>
      rcases hr.pqEv_mid j ev hj1 hj2 hev with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · rw [hr.pqEv_eq i]
    cases hev : tr0.getEventAt PQXDHEvent i with
    | none => rfl
    | some ev =>
      cases ev with
      | BobDone b a ikB ikA spk pqpk opk ek ct keys =>
        have hpq := hlr i b a ikB ikA spk pqpk opk ek ct keys hev
        rw [hpq]; dsimp only [Option.map_some, shiftPQXDHEvent]
        rw [shiftTerm_setup_kemPk (by omega)]; simp
      | _ => rfl

theorem shiftTraceRel_newIndices {L₀ Δ : Nat} {tr0 tr0' trN trN' : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hr' : ShiftTraceRel L₀ Δ tr0' trN') :
    newIndices trN trN' = (newIndices tr0 tr0').map (shiftIdx L₀ Δ) := by
  unfold newIndices
  rw [hr.lenN_eq, hr'.lenN_eq, show tr0'.length + Δ - (tr0.length + Δ) = tr0'.length - tr0.length by omega,
      range'_add_eq Δ tr0.length (tr0'.length - tr0.length)]
  apply List.map_congr_left
  intro i hi; rw [List.mem_range'_1] at hi
  exact (shiftIdx_of_ge (by have := hr.len0_ge; omega)).symm

theorem shiftTraceRel_newRandoms {L₀ Δ : Nat} {tr0 tr0' trN trN' : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hr' : ShiftTraceRel L₀ Δ tr0' trN') :
    newRandoms trN trN' = (newRandoms tr0 tr0').map (fun r => (shiftTerm L₀ Δ r.1, r.2)) := by
  unfold newRandoms
  rw [shiftTraceRel_newIndices hr hr', List.filterMap_map, map_filterMap_eq]
  apply List.filterMap_congr
  intro i _
  dsimp only [Function.comp]
  rw [hr'.rnd_eq i]
  cases (tr0'.at? i : Option DY.Random.ExecEntryT) with
  | none => rfl
  | some e =>
    simp only [Option.map_some]; congr 1
    exact Prod.ext (by unfold shiftTerm; rw [mapRandIdx_randTerm]) rfl

theorem shiftTraceRel_received {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hs : List Nat) :
    received trN (hs.map (shiftIdx L₀ Δ)) = (received tr0 hs).map (shiftTerm L₀ Δ) := by
  unfold received
  rw [List.filterMap_map, map_filterMap_eq]
  apply List.filterMap_congr
  intro i _; exact hr.net_eq i

theorem shiftTraceRel_bobOpkPk {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (b : Participant) (kh : BobKeyHandles) :
    bobOpkPk b (shiftBobKeyHandles L₀ Δ kh) trN = (bobOpkPk b kh tr0).map (shiftTerm L₀ Δ) := by
  unfold bobOpkPk shiftBobKeyHandles
  cases hopk : kh.opk with
  | none => rfl
  | some i =>
    simp only [Option.map_some, Option.bind_some]
    have hget : ∀ (tr : ExecTrace) (k : Nat),
        ((DY.Libsignal.PQXDH.getKey b k .oneTimePrekey).run tr).1 =
        match tr.getLocalStateAt PQXDHState k with
        | some ls => if ls.participant = b ∧ ls.state.kind = .oneTimePrekey then some ls.state.sk else none
        | none => none := fun tr k => by
      simp only [DY.Libsignal.PQXDH.getKey, DY.ExecTrace.getLocalStateAt,
        DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1,
        DY.Traceful.run_bind, DY.getEntry_eq_1, DY.Traceful.run_mk, _root_.guard]
      cases (tr.at? k : Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) with
      | none => rfl
      | some e =>
        simp only [Option.map_some, DY.Traceful.run_pure, DY.Traceful.run_mk]
        by_cases hp : e.st.participant = b <;> by_cases hk : e.st.state.kind = .oneTimePrekey <;>
          simp [hp, hk, DY.Traceful.run_pure, DY.Traceful.run_failure, DY.Traceful.run_bind]
    rw [hget trN (shiftIdx L₀ Δ i), hget tr0 i, hr.pqSt_eq i]
    cases tr0.getLocalStateAt PQXDHState i with
    | none => rfl
    | some ls =>
      simp only [Option.map_some, shiftLocalPQXDH]
      split
      · simp only [Option.map_some]; unfold shiftTerm; rw [mapRandIdx_dhPk]
      · rfl

theorem shiftTraceRel_exposures {L₀ Δ : Nat} {tr0 tr0' trN trN' : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hr' : ShiftTraceRel L₀ Δ tr0' trN') :
    exposures trN trN' = (exposures tr0 tr0').map (shiftVisEntry L₀ Δ) := by
  have hj1 : ∀ j ∈ newIndices tr0 tr0', shiftIdx L₀ Δ j + 1 = shiftIdx L₀ Δ (j + 1) := fun j hj => by
    simp only [newIndices, List.mem_range'_1] at hj; have := hr.len0_ge
    rw [shiftIdx_of_ge (by omega), shiftIdx_of_ge (by omega)]; omega
  unfold exposures
  rw [shiftTraceRel_newIndices hr hr', List.map_append]
  congr 1 <;> (rw [List.filterMap_map, map_filterMap_eq]; apply List.filterMap_congr; intro j hj; dsimp only [Function.comp])
  · unfold pqExposureAt; rw [hj1 j hj, hr'.pqEv_eq j, hr'.net_eq (j + 1)]
    cases tr0'.getEventAt PQXDHEvent j with
    | none => rfl | some ev => cases ev <;> try rfl
                               all_goals cases tr0'.getMessageSentAt (j + 1) <;> rfl
  · unfold trExposureAt; rw [hj1 j hj, hr'.trEv_eq j, hr'.net_eq (j + 1)]
    cases tr0'.getEventAt TREvent j with
    | none => rfl | some ev => cases ev <;> try rfl
                               all_goals cases tr0'.getMessageSentAt (j + 1) <;> rfl

theorem shiftTraceRel_storedStates (ks : KeygenSetup) (r0 : ProtocolSetup)
    {tr0 trN : ExecTrace}
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hr : ShiftTraceRel (baseLen r0.withOpk) (extraDelta r0.withOpk) tr0 trN) :
    storedStatesN ks trN =
      (storedStates r0 tr0).map (shiftLocalTR (baseLen r0.withOpk) (extraDelta r0.withOpk)) := by
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  unfold storedStatesN storedStates
  rw [shiftTraceRel_newIndices hsetup hr, List.filterMap_map, map_filterMap_eq]
  apply List.filterMap_congr
  intro i _; exact hr.trSt_eq i

/-- Unified `stepView` commutation across all steps under `ShiftTraceRel`. -/
theorem stepView_shiftStep {L₀ Δ : Nat} {tr0 trN : ExecTrace} {s : Step} (wrapped : Bool)
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hr' : ShiftTraceRel L₀ Δ (s.next tr0) ((shiftStep L₀ Δ s).next trN))
    (hok : (shiftStep L₀ Δ s).ok trN = s.ok tr0) :
    stepView (shiftStep L₀ Δ s) trN wrapped = (stepView s tr0 wrapped).map (shiftVisEntry L₀ Δ) := by
  have hind := shiftTraceRel_newIndices hr hr'
  have hrnd := shiftTraceRel_newRandoms hr hr'
  have hexp := shiftTraceRel_exposures hr hr'
  have hevIdx : ∀ (p : PQXDHEvent → Bool), (∀ e, p (shiftPQXDHEvent L₀ Δ e) = p e) →
      eventIdx p trN ((shiftStep L₀ Δ s).next trN) =
        (eventIdx p tr0 (s.next tr0)).map (shiftIdx L₀ Δ) := by
    intro p hp; unfold eventIdx; rw [hind]
    induction newIndices tr0 (s.next tr0) with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.find?_cons, hr'.pqEv_eq i]
      cases (s.next tr0).getEventAt PQXDHEvent i with
      | none => exact ih
      | some e =>
        simp only [Option.map_some, hp, Option.getD_some]
        cases p e <;> simp [ih]
  have hrecPt : receivedPlaintext trN ((shiftStep L₀ Δ s).next trN) =
      (receivedPlaintext tr0 (s.next tr0)).map (shiftTerm L₀ Δ) := by
    unfold receivedPlaintext; rw [hind]
    induction newIndices tr0 (s.next tr0) with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.findSome?_cons, hr'.trEv_eq i]
      cases (s.next tr0).getEventAt TREvent i with
      | none => exact ih
      | some ev => cases ev <;> simp [shiftTREvent, ih]
  have hlast : lastSent trN ((shiftStep L₀ Δ s).next trN) =
      (lastSent tr0 (s.next tr0)).map (shiftTerm L₀ Δ) := by
    unfold lastSent
    rw [hr.lenN_eq, hr'.lenN_eq]
    by_cases hlt : tr0.length < (s.next tr0).length
    · have hltN : tr0.length + Δ < (s.next tr0).length + Δ := by omega
      simp only [hlt, hltN, ↓reduceIte]
      have hidx : (s.next tr0).length + Δ - 1 = shiftIdx L₀ Δ ((s.next tr0).length - 1) := by
        rw [shiftIdx_of_ge (by have := hr.len0_ge; omega)]; omega
      rw [hidx, hr'.net_eq]
    · have hltN : ¬ (tr0.length + Δ < (s.next tr0).length + Δ) := by omega
      simp only [hlt, hltN, ↓reduceIte]; rfl
  have hmap_draws : ∀ done xs,
      aliceDraws (done.map (shiftIdx L₀ Δ)) (xs.map (shiftTerm L₀ Δ)) =
        (aliceDraws done xs).map (shiftVisEntry L₀ Δ) := by
    intro done xs
    rcases xs with _ | ⟨ek, _ | ⟨ent, rest⟩⟩
    · rfl
    · rfl
    · simp only [aliceDraws, List.map_cons, List.map_append, List.map_take]
      congr 1; congr 1
      · rw [List.map_map, List.map_map]; rfl
  have hmap_encDraws : ∀ xs : List (DY.Bytes × Nat),
      encDraws (xs.map fun r => (shiftTerm L₀ Δ r.1, r.2)) = (encDraws xs).map (shiftVisEntry L₀ Δ) := by
    intro xs
    rcases xs with _ | ⟨⟨m, n⟩, rest⟩
    · rfl
    · simp only [encDraws, List.map_cons]
      congr 1
      induction rest with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.map_cons, List.filter_cons]
        cases hb : (r.2 != 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.map_cons]; rw [ih]; rfl
  have hown : ∀ (own0 ownN : List VisEntry), ownN = own0.map (shiftVisEntry L₀ Δ) →
      (if (shiftStep L₀ Δ s).ok trN then ownN else ownN.filter fun v => v.kind != .send && v.kind != .accept) ++
          exposures trN ((shiftStep L₀ Δ s).next trN) =
        ((if s.ok tr0 then own0 else own0.filter fun v => v.kind != .send && v.kind != .accept) ++
          exposures tr0 (s.next tr0)).map (shiftVisEntry L₀ Δ) := by
    intro own0 ownN h
    rw [hok, hexp, h, List.map_append]
    congr 1
    cases s.ok tr0
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map]; rfl
    · rfl
  unfold stepView
  apply hown
  cases s with
  | aliceStart a b idI regB h =>
    dsimp only [shiftStep] at hrnd hevIdx ⊢
    dsimp only [aliceVis]
    have hlist : ([ (shiftBundleHandles L₀ Δ h).spk, (shiftBundleHandles L₀ Δ h).spkSig,
        (shiftBundleHandles L₀ Δ h).pqpk, (shiftBundleHandles L₀ Δ h).pqpkSig ] ++
        (shiftBundleHandles L₀ Δ h).opk.toList) =
        ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList).map (shiftIdx L₀ Δ) := by
      rcases h with ⟨_, _, _, _, opk⟩; cases opk <;> rfl
    rw [hlist, shiftTraceRel_received hr, hrnd, List.map_map,
        hevIdx _ (fun e => by cases e <;> rfl)]
    have hmap1 : ((newRandoms tr0 ((Step.aliceStart a b idI regB h).next tr0)).map
          (Prod.fst ∘ fun r => (shiftTerm L₀ Δ r.1, r.2))) =
        ((newRandoms tr0 ((Step.aliceStart a b idI regB h).next tr0)).map Prod.fst).map
          (shiftTerm L₀ Δ) := by
      rw [List.map_map]; rfl
    rw [hmap1, hmap_draws]; rfl
  | bobStart b a kh regA mh pqI sI =>
    dsimp only [shiftStep] at hrnd hrecPt hevIdx ⊢
    dsimp only [bobVis]
    have hlist : [(shiftPreKeyMsgHandles L₀ Δ mh).ek, (shiftPreKeyMsgHandles L₀ Δ mh).ct,
        (shiftPreKeyMsgHandles L₀ Δ mh).msg] = [mh.ek, mh.ct, mh.msg].map (shiftIdx L₀ Δ) := rfl
    rw [hlist, shiftTraceRel_received hr, shiftTraceRel_bobOpkPk hr b kh, hrnd, hrecPt,
        hevIdx _ (fun e => by cases e <;> rfl)]
    simp only [List.map_cons, List.map_append, List.map_map]
    congr 1
    · simp only [shiftVisEntry, shiftVisLayout, List.map_append]
      cases bobOpkPk b kh tr0 <;> rfl
    · cases receivedPlaintext tr0 _ <;> rfl
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    dsimp only [shiftStep] at hrnd hlast ⊢
    rw [hrnd, hmap_encDraws, List.map_append]; congr 1
    unfold encSendEntry
    rw [hlast, shiftTraceRel_pendingPreKey hr stateIdx]
    cases lastSent tr0 _ with
    | none => rfl
    | some w =>
      cases pendingPreKey tr0 stateIdx with
      | none => cases wrapped <;> rfl
      | some p => cases wrapped <;> rfl
  | messageEncryptAbort me stateIdx =>
    dsimp only [shiftStep] at hrnd ⊢
    rw [hrnd, hmap_encDraws]
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx
  | messageDecryptSkipped me stateIdx msgIdx _ pqIdx spqrMsgIdx =>
    dsimp only [shiftStep] at hrnd hrecPt ⊢
    dsimp only [decVis]
    rw [hr.net_eq msgIdx, shiftTraceRel_sessionBaseKeys hr stateIdx, hrnd, hrecPt]
    simp only [List.map_append, List.map_map]
    congr 1; congr 1
    · cases tr0.getMessageSentAt msgIdx <;> cases wrapped <;> rfl
    · cases receivedPlaintext tr0 _ <;> rfl
  | _ => rfl

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
