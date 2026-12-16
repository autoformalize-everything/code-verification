/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Step-Level Forward Simulation for `KeygenSpecBridge`

Connects `setupTraceN ks` (`nA = 0`, `nB ∈ {0, 1}`) to `setupTrace r0` extended with `padNetSteps`
(yielding equal trace lengths and lockstep indices for every post-setup step), proves `projTerm`
preserves `Bytes.length` and `parseTrSignalMsg`, and provides lockstep append, setup, and
`stepView` commutation theorems.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (BobKeyHandles PQXDHEvent PQXDHState encodeEC encodeKEM pqxdhIkm pqxdhKdf)
open DY.Libsignal.TripleRatchet
  (KeyComponent RecvChain SessionInfo TREvent TRSignalMsg TRState chainKeyAt computeMac createChain
   isCurrentSnapshot isSkippedChainCurrent kdfCk parseTrSignalMsg skippedKeyUsedB trMsgKeys)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step VisByteLayout VisEntry aliceDraws aliceVis bobDoneBaseKeys bobOpkPk bobVis
   decVis encDraws encSendEntry eventIdx exposures isAliceDone isBobDone lastSent litOf newIndices
   newRandoms pendingPreKey pqExposureAt randTerm received receivedPlaintext rngEntry runSteps
   sessionBaseKeys sessionHandshakeEvents sessionHasDecrypted setupTrace stepView trExposureAt)
open DY.Libsignal.Composed.Refinement.Keygen (bobDoneBaseKeysKg bobDoneLrBaseKeysKg setupTraceN)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
  (at?_append_eq at?_append_of_lt baseAttackerKnows_append_cEv baseAttackerKnows_append_ev
   baseAttackerKnows_append_net baseAttackerKnows_append_rnd baseAttackerKnows_append_st
   baseAttackerKnows_append_trEv baseAttackerKnows_append_trSt)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE StE setupTr4 setupTr5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
  (AlgPredCore pred_normalizeX25519Key pred_parseTrSignalMsg pred_spqrRecv pred_spqrSend pred_symDec)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (appendGenPq appendGenSpk baseLen extraDelta setupTr4_length setupTr5_length
   setupTraceNExplicit setupTraceN_at?_lt setupTraceN_eq_explicit setupTraceN_length_eq
   setupTrace_eq_explicit setupTrace_length_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (CEvE TREvE TRStE appendGenPq_le appendGenPq_len appendGenSpk_le appendGenSpk_len append_length
   at?_append_other_same at?_map_le at?_map_lt at?_setupTr4_none at?_setupTr5_none
   at?_setupTraceNExplicit_none baseAttackerKnows_appendGenPq baseAttackerKnows_appendGenSpk
   baseAttackerKnows_setupTr4 baseAttackerKnows_setupTr5 getEventAt_append_of_lt
   getEventAt_append_other getEventAt_eq_map getLocalStateAt_append_other
   getMessageSentAt_append_of_lt getMessageSentAt_append_other getMessageSentAt_append_self
   getMessageSentAt_eq_map randTerm_ne_of_ts_ne stepIn_next_eq stepIn_ok_eq stepIn_preCond_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (tagTerm termDepth termDepth_concat termDepth_dhPk termDepth_kemPk termDepth_lit termDepth_rand
   termDepth_sign termDepth_trWire termDepth_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm isFillKemRej isFillSign projTerm projTerm_concat projTerm_dhPk projTerm_kdf
   projTerm_kemPk projTerm_sign projTerm_trunc projTerm_vk safeTerm_concat safeTerm_dhPk
   safeTerm_kdf safeTerm_kemEncap safeTerm_kemPk safeTerm_kemRej safeTerm_kemSS safeTerm_sign
   safeTerm_spqrChainKey safeTerm_spqrInit safeTerm_spqrRecvKey safeTerm_spqrRecvSt
   safeTerm_spqrSendKey safeTerm_spqrSendMsg safeTerm_spqrSendSt safeTerm_sym safeTerm_trWire
   safeTerm_trunc safeTerm_var safeTerm_vk unprojTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
  (FillAllowed fillAllowed_concat fillAllowed_dhPk fillAllowed_kdf fillAllowed_kemEncap
   fillAllowed_kemPk fillAllowed_kemRej fillAllowed_kemSS fillAllowed_rand fillAllowed_sign
   fillAllowed_spqrChainKey fillAllowed_spqrInit fillAllowed_spqrRecvKey fillAllowed_spqrRecvSt
   fillAllowed_spqrSendKey fillAllowed_spqrSendMsg fillAllowed_spqrSendSt fillAllowed_sym
   fillAllowed_trWire fillAllowed_trunc fillAllowed_var fillAllowed_vk projTerm_inj
   projTerm_literalToBytes projTerm_randTerm safeTerm_randTerm unprojTerm_projTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (EncapKnown ExtraSetupKnown NoIkBInUnwrap ProjKnowsInv PureLitConcat encapKnown_concat
   encapKnown_dh encapKnown_dhPk encapKnown_kdf encapKnown_kemEncap encapKnown_kemPk
   encapKnown_kemRej encapKnown_kemSS encapKnown_lit encapKnown_mono encapKnown_rand
   encapKnown_sign encapKnown_spqrChainKey encapKnown_spqrInit encapKnown_spqrRecvKey
   encapKnown_spqrRecvSt encapKnown_spqrSendKey encapKnown_spqrSendMsg encapKnown_spqrSendSt
   encapKnown_sym encapKnown_trWire encapKnown_trunc encapKnown_var encapKnown_vk
   fillAllowed_agree fillAllowed_createChain fillAllowed_litByte fillAllowed_literalToBytes
   fillAllowed_mono kdfExtract_length kemDecap_eq_some_iff noIkB_concat noIkB_dh noIkB_dhPk
   noIkB_kdf noIkB_kemEncap noIkB_kemPk noIkB_kemRej noIkB_kemSS noIkB_lit noIkB_rand noIkB_sign
   noIkB_spqrChainKey noIkB_spqrInit noIkB_spqrRecvKey noIkB_spqrRecvSt noIkB_spqrSendKey
   noIkB_spqrSendMsg noIkB_spqrSendSt noIkB_sym noIkB_trWire noIkB_trunc noIkB_var noIkB_vk
   projDRState projHandshakeKeys projRecvChain projSessionInfo projTRSignalMsg projTRState
   projTerm_attackerKnows_inv projTerm_kemPk_eq_bob_iff projTerm_parseTrSignalMsg_of_mac_length8
   pureLitConcat_litOf pureLitConcat_setupPayload pureLitConcat_zeroPad safeTerm_agree
   safeTerm_createChain safeTerm_literalToBytes unprojTerm_attackerKnows
   unprojTerm_pureLitConcat_attackerKnows)

/-! ## 1. `parseTrSignalMsg` Commutation & Subterm Depth Lemmas -/

theorem projTerm_parseTrSignalMsg_of_trunc8_kdf (cfg : ProjCfg) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg)
    (hmac : ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) :
    parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) := by
  obtain ⟨a, b, hu⟩ := hmac
  exact projTerm_parseTrSignalMsg_of_mac_length8 cfg hp (by
    rw [hu, projTerm_trunc, projTerm_kdf, DY.Trunc.length_trunc8, kdfExtract_length]; rfl)

theorem parseTrSignalMsg_subterms {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) :
    t = DY.Concat.concat msg.wire msg.mac ∧
    ∃ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      msg.wire = x.pack ∧ x.senderRatchetKey = msg.ratchetKey ∧
      x.ciphertext = msg.ciphertext ∧ x.pqRatchet = msg.pqRatchet := by
  unfold parseTrSignalMsg at hp
  rcases hsp : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsp] at hp; cases hp
  · rw [hsp] at hp; dsimp only [bind, Option.bind] at hp
    rcases hwf : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp; injection hp with hmsg; subst hmsg
      have hcat := DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp
      have hwp := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
      unfold DY.TrWire.trWireMsgFields? at hwf; rw [hwf] at hwp
      exact ⟨hcat.symm, x, hwp.symm, rfl, rfl, rfl⟩

theorem parseTrSignalMsg_termDepth_lt {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) :
    termDepth msg.wire < termDepth t ∧ termDepth msg.mac < termDepth t ∧
    termDepth msg.ratchetKey < termDepth t ∧ termDepth msg.ciphertext < termDepth t ∧
    termDepth msg.pqRatchet < termDepth t := by
  obtain ⟨ht, x, hwire, hrk, hct, hpq⟩ := parseTrSignalMsg_subterms hp
  have hdt : termDepth t = 1 + max (termDepth msg.wire) (termDepth msg.mac) := by
    rw [ht, termDepth_concat]
  have hdw : termDepth msg.wire =
      1 + max (termDepth msg.ratchetKey) (max (termDepth msg.ciphertext) (termDepth msg.pqRatchet)) := by
    rw [hwire, termDepth_trWire, hrk, hct, hpq]
  omega

theorem safeTerm_ne_baseA (cfg : ProjCfg) {t : DY.Bytes} (h : SafeTerm cfg t) :
    t ≠ randTerm cfg.baseA 32 := fun heq => by
  rw [heq, safeTerm_randTerm] at h; exact h.2.2.2.1 rfl

/-! ## 2. Step, Event, and Visibility Projections + Trace Depth Bounds -/

@[expose] def baseTotal (withOpk : Bool) : Nat := baseLen withOpk + extraDelta withOpk

@[expose] noncomputable def projKeyComponent (cfg : ProjCfg) : KeyComponent → KeyComponent
  | .rk => .rk | .dhs => .dhs | .cks => .cks | .ckr pk => .ckr (projTerm cfg pk)

@[expose] noncomputable def projStep (cfg : ProjCfg) : Step → Step
  | .network msg => .network (projTerm cfg msg)
  | .exposeKey me stateIdx k => .exposeKey me stateIdx (projKeyComponent cfg k)
  | s => s

@[expose] noncomputable def projPQXDHEvent (cfg : ProjCfg) : PQXDHEvent → PQXDHEvent
  | .IdentityRegistered p ik vk hon => .IdentityRegistered p (projTerm cfg ik) (projTerm cfg vk) hon
  | .SignedPrekeyPublished b spk => .SignedPrekeyPublished b (projTerm cfg spk)
  | .PQPrekeyPublished b pq => .PQPrekeyPublished b (projTerm cfg pq)
  | .OneTimePrekeyPublished b opk => .OneTimePrekeyPublished b (projTerm cfg opk)
  | .AliceDone a b ikA ikB spk pqpk opk ek ct keys =>
    .AliceDone a b (projTerm cfg ikA) (projTerm cfg ikB) (projTerm cfg spk) (projTerm cfg pqpk)
      (opk.map (projTerm cfg)) (projTerm cfg ek) (projTerm cfg ct) (projHandshakeKeys cfg keys)
  | .BobDone b a ikB ikA spk pqpk opk ek ct keys =>
    .BobDone b a (projTerm cfg ikB) (projTerm cfg ikA) (projTerm cfg spk) (projTerm cfg pqpk)
      (opk.map (projTerm cfg)) (projTerm cfg ek) (projTerm cfg ct) (projHandshakeKeys cfg keys)
  | .CompromisedIK p ik => .CompromisedIK p (projTerm cfg ik)
  | .CompromisedSPK b spk => .CompromisedSPK b (projTerm cfg spk)
  | .CompromisedPQSPK b pq => .CompromisedPQSPK b (projTerm cfg pq)
  | .CompromisedOPK b opk => .CompromisedOPK b (projTerm cfg opk)
  | .BrokenDH => .BrokenDH | .BrokenKEM => .BrokenKEM
  | .OPKUsed b opk => .OPKUsed b (projTerm cfg opk)

@[expose] noncomputable def projTREvent (cfg : ProjCfg) : TREvent → TREvent
  | .InitSession a b pkA pkB => .InitSession a b (projTerm cfg pkA) (projTerm cfg pkB)
  | .Sent me peer pk n m => .Sent me peer (projTerm cfg pk) n (projTerm cfg m)
  | .Received me peer pk n m => .Received me peer (projTerm cfg pk) n (projTerm cfg m)
  | .DHRatchet me peer theirPk myPk => .DHRatchet me peer (projTerm cfg theirPk) (projTerm cfg myPk)
  | .ExposedRK s rk rIdx => .ExposedRK (projSessionInfo cfg s) (projTerm cfg rk) rIdx
  | .ExposedDHs s dhs rIdx => .ExposedDHs (projSessionInfo cfg s) (projTerm cfg dhs) rIdx
  | .ExposedCKs s ck n rIdx => .ExposedCKs (projSessionInfo cfg s) (projTerm cfg ck) n rIdx
  | .ExposedCKr s ck n rIdx => .ExposedCKr (projSessionInfo cfg s) (projTerm cfg ck) n rIdx
  | .ExposedMK s seed n rIdx => .ExposedMK (projSessionInfo cfg s) (projTerm cfg seed) n rIdx
  | .ExposedSpqr s spqr rIdx => .ExposedSpqr (projSessionInfo cfg s) (projTerm cfg spqr) rIdx
  | .HonestDH s dhs rIdx => .HonestDH (projSessionInfo cfg s) (projTerm cfg dhs) rIdx
  | .MessageKey s dir seed pqSalt n rIdx parentIdx =>
    .MessageKey (projSessionInfo cfg s) dir (projTerm cfg seed) (projTerm cfg pqSalt) n rIdx parentIdx
  | .SkippedKeyStored s pk n seed rIdx srcIdx =>
    .SkippedKeyStored (projSessionInfo cfg s) (projTerm cfg pk) n (projTerm cfg seed) rIdx srcIdx
  | .SkippedKeyUsed s skIdx => .SkippedKeyUsed (projSessionInfo cfg s) skIdx

@[expose] noncomputable def projComposedEvent (cfg : ProjCfg) : ComposedEvent → ComposedEvent
  | .HandshakeSession s d => .HandshakeSession (projSessionInfo cfg s) d

@[expose] noncomputable def projVisLayout (cfg : ProjCfg) : VisByteLayout → VisByteLayout
  | .preKeyInner eks => .preKeyInner (eks.map (projTerm cfg))
  | l => l

@[expose] noncomputable def projVisEntry (cfg : ProjCfg) (v : VisEntry) : VisEntry :=
  { v with terms := v.terms.map (projTerm cfg), layout := projVisLayout cfg v.layout }

theorem projStep_cls (cfg : ProjCfg) (s : Step) : (projStep cfg s).cls = s.cls := by cases s <;> rfl
theorem projStep_party? (cfg : ProjCfg) (s : Step) : (projStep cfg s).party? = s.party? := by cases s <;> rfl
theorem projStep_stateLoad? (cfg : ProjCfg) (s : Step) : (projStep cfg s).stateLoad? = s.stateLoad? := by
  cases s <;> rfl

/-! ### Hereditary Term-Depth Bounds over Traces and Visibility Lists -/

@[expose] def listMax (ns : List Nat) : Nat := ns.foldl max 0

theorem le_listMax {ns : List Nat} {n : Nat} (h : n ∈ ns) : n ≤ listMax ns := by
  suffices ∀ (acc : Nat) (xs : List Nat), (n ≤ acc ∨ n ∈ xs) → n ≤ xs.foldl max acc from
    this 0 ns (Or.inr h)
  intro acc xs; induction xs generalizing acc with
  | nil => rintro (h1 | h2); exact h1; cases h2
  | cons x xs ih =>
    rintro (h1 | h2)
    · exact ih _ (Or.inl (Nat.le_trans h1 (Nat.le_max_left _ _)))
    · rcases List.mem_cons.mp h2 with rfl | hmem
      · exact ih _ (Or.inl (Nat.le_max_right _ _))
      · exact ih _ (Or.inr hmem)

@[expose] def maxDepthRecvChain (c : RecvChain) : Nat :=
  max (termDepth c.ratchetKey) (termDepth c.chainKey)

@[expose] def maxDepthTRState (st : TRState) : Nat :=
  listMax ([termDepth st.myIk, termDepth st.peerIk, termDepth st.rk, termDepth st.dhs,
    termDepth st.cks, termDepth st.sid, termDepth st.spqr] ++ st.recv.map maxDepthRecvChain)

@[expose] def maxDepthTREvent : TREvent → Nat
  | .InitSession _ _ a b | .Sent _ _ a _ b | .Received _ _ a _ b | .DHRatchet _ _ a b =>
    max (termDepth a) (termDepth b)
  | .ExposedRK s a _ | .ExposedDHs s a _ | .ExposedCKs s a _ _ | .ExposedCKr s a _ _
  | .ExposedMK s a _ _ | .ExposedSpqr s a _ | .HonestDH s a _ => max (termDepth s.sid) (termDepth a)
  | .MessageKey s _ a b _ _ _ | .SkippedKeyStored s a _ b _ _ =>
    max (termDepth s.sid) (max (termDepth a) (termDepth b))
  | .SkippedKeyUsed s _ => termDepth s.sid

@[expose] def maxDepthPQXDHEvent : PQXDHEvent → Nat
  | .IdentityRegistered _ a b _ => max (termDepth a) (termDepth b)
  | .SignedPrekeyPublished _ a | .PQPrekeyPublished _ a | .OneTimePrekeyPublished _ a
  | .CompromisedIK _ a | .CompromisedSPK _ a | .CompromisedPQSPK _ a | .CompromisedOPK _ a
  | .OPKUsed _ a => termDepth a
  | .AliceDone _ _ a b c d o e f k | .BobDone _ _ a b c d o e f k =>
    listMax ([termDepth a, termDepth b, termDepth c, termDepth d, termDepth e, termDepth f,
      termDepth k.rk, termDepth k.ck, termDepth k.pqr] ++ (o.map termDepth).toList)
  | .BrokenDH | .BrokenKEM => 0

@[expose] def maxDepthComposedEvent : ComposedEvent → Nat
  | .HandshakeSession s _ => termDepth s.sid

@[expose] def maxDepthAt (tr : ExecTrace) (i : Nat) : Nat :=
  listMax
    [ ((tr.getMessageSentAt i).map termDepth).getD 0
    , ((tr.getLocalStateAt TRState i).map fun ls => maxDepthTRState ls.state).getD 0
    , ((tr.getEventAt TREvent i).map maxDepthTREvent).getD 0
    , ((tr.getEventAt PQXDHEvent i).map maxDepthPQXDHEvent).getD 0
    , ((tr.getEventAt ComposedEvent i).map maxDepthComposedEvent).getD 0 ]

@[expose] def maxDepthOfTrace (tr : ExecTrace) : Nat :=
  listMax ((List.range tr.length).map (maxDepthAt tr))

@[expose] def maxDepthVisEntry (v : VisEntry) : Nat :=
  listMax (v.terms.map termDepth ++ match v.layout with | .preKeyInner eks => eks.map termDepth | _ => [])

@[expose] def maxDepthOfVis (vis : List VisEntry) : Nat := listMax (vis.map maxDepthVisEntry)

/-- Hereditary term-depth bound on all entries stored in `tr`. -/
@[expose] def TraceDepthLe (M : Nat) (tr : ExecTrace) : Prop :=
  (∀ i m, tr.getMessageSentAt i = some m → termDepth m ≤ M) ∧
  (∀ i ls, tr.getLocalStateAt TRState i = some ls → maxDepthTRState ls.state ≤ M) ∧
  (∀ i ev, tr.getEventAt TREvent i = some ev → maxDepthTREvent ev ≤ M) ∧
  (∀ i ev, tr.getEventAt PQXDHEvent i = some ev → maxDepthPQXDHEvent ev ≤ M) ∧
  (∀ i ev, tr.getEventAt ComposedEvent i = some ev → maxDepthComposedEvent ev ≤ M)

theorem traceDepthLe_mono_M {M₁ M₂ : Nat} (h : M₁ ≤ M₂) {tr : ExecTrace}
    (ht : TraceDepthLe M₁ tr) : TraceDepthLe M₂ tr :=
  ⟨fun i m hm => Nat.le_trans (ht.1 i m hm) h, fun i ls hls => Nat.le_trans (ht.2.1 i ls hls) h,
   fun i ev hev => Nat.le_trans (ht.2.2.1 i ev hev) h,
   fun i ev hev => Nat.le_trans (ht.2.2.2.1 i ev hev) h,
   fun i ev hev => Nat.le_trans (ht.2.2.2.2 i ev hev) h⟩

theorem traceDepthLe_of_le {M : Nat} {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂)
    (ht : TraceDepthLe M tr₂) : TraceDepthLe M tr₁ :=
  ⟨fun i m hm => ht.1 i m (by rw [getMessageSentAt_eq_map] at hm ⊢; exact at?_map_le hle hm),
   fun i ls hls => ht.2.1 i ls (at?_map_le hle hls),
   fun i ev hev => ht.2.2.1 i ev (by rw [getEventAt_eq_map] at hev ⊢; exact at?_map_le hle hev),
   fun i ev hev => ht.2.2.2.1 i ev (by rw [getEventAt_eq_map] at hev ⊢; exact at?_map_le hle hev),
   fun i ev hev => ht.2.2.2.2 i ev (by rw [getEventAt_eq_map] at hev ⊢; exact at?_map_le hle hev)⟩

theorem traceDepthLe_maxDepthOfTrace (tr : ExecTrace) : TraceDepthLe (maxDepthOfTrace tr) tr := by
  have hi_mem : ∀ i, i < tr.length → maxDepthAt tr i ≤ maxDepthOfTrace tr := fun i hi =>
    le_listMax (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  refine ⟨fun i m hm => Nat.le_trans (le_listMax (by simp [hm])) (hi_mem i (by rw [getMessageSentAt_eq_map] at hm; exact at?_map_lt hm)),
    fun i ls hls => Nat.le_trans (le_listMax (by simp [hls])) (hi_mem i (at?_map_lt hls)),
    fun i ev hev => Nat.le_trans (le_listMax (by simp [hev])) (hi_mem i (by rw [getEventAt_eq_map] at hev; exact at?_map_lt hev)),
    fun i ev hev => Nat.le_trans (le_listMax (by simp [hev])) (hi_mem i (by rw [getEventAt_eq_map] at hev; exact at?_map_lt hev)),
    fun i ev hev => Nat.le_trans (le_listMax (by simp [hev])) (hi_mem i (by rw [getEventAt_eq_map] at hev; exact at?_map_lt hev))⟩

theorem trState_field_depths {M : Nat} {st : TRState} (h : maxDepthTRState st ≤ M) :
    termDepth st.myIk ≤ M ∧ termDepth st.peerIk ≤ M ∧ termDepth st.rk ≤ M ∧
    termDepth st.dhs ≤ M ∧ termDepth st.cks ≤ M ∧ termDepth st.sid ≤ M ∧ termDepth st.spqr ≤ M ∧
    ∀ c ∈ st.recv, termDepth c.ratchetKey ≤ M ∧ termDepth c.chainKey ≤ M := by
  have hmem : ∀ n ∈ [termDepth st.myIk, termDepth st.peerIk, termDepth st.rk, termDepth st.dhs,
      termDepth st.cks, termDepth st.sid, termDepth st.spqr] ++ st.recv.map maxDepthRecvChain, n ≤ M :=
    fun n hn => Nat.le_trans (le_listMax hn) h
  refine ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp),
    hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), fun c hc => ?_⟩
  have hcm := hmem _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) hcm, Nat.le_trans (Nat.le_max_right _ _) hcm⟩

theorem visEntry_term_depth {vis : List VisEntry} {v : VisEntry} (hv : v ∈ vis) {t : DY.Bytes}
    (ht : t ∈ v.terms) : termDepth t ≤ maxDepthOfVis vis :=
  Nat.le_trans (le_listMax (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    (le_listMax (List.mem_map.mpr ⟨v, hv, rfl⟩))

theorem visEntry_preKeyInner_depth {vis : List VisEntry} {v : VisEntry} {eks : List DY.Bytes}
    (hv : v ∈ vis) (hl : v.layout = .preKeyInner eks) {ek : DY.Bytes} (hek : ek ∈ eks) :
    termDepth ek ≤ maxDepthOfVis vis := by
  refine Nat.le_trans ?_ (le_listMax (List.mem_map.mpr ⟨v, hv, rfl⟩))
  unfold maxDepthVisEntry; rw [hl]
  exact le_listMax (List.mem_append_right _ (List.mem_map.mpr ⟨ek, hek, rfl⟩))

/-! ## 3. Term / State / Event Safety Predicates and `TraceRel` -/

/-- Structural safety invariant maintained on every term stored inside `trN` states and events. -/
@[expose] def TermSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) (t : DY.Bytes) : Prop :=
  SafeTerm cfg t ∧ NoIkBInUnwrap t ∧ FillAllowed cfg (·.AttackerKnows trN) t ∧ EncapKnown cfg tr0 t

theorem termSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {t : DY.Bytes} (h : TermSafe cfg trN tr0 t) :
    TermSafe cfg trN' tr0' t :=
  ⟨h.1, h.2.1, fillAllowed_mono cfg (fun _ hk => DY.Bytes.AttackerKnows_le _ trN trN' hN hk) t h.2.2.1,
   encapKnown_mono cfg h0 t h.2.2.2⟩

theorem termSafe_of_projKnowsInv (cfg : ProjCfg) {trN tr0 : ExecTrace} {t : DY.Bytes}
    (h : ProjKnowsInv cfg trN tr0 t) : TermSafe cfg trN tr0 t := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem projKnowsInv_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {t : DY.Bytes} (h : ProjKnowsInv cfg trN tr0 t) :
    ProjKnowsInv cfg trN' tr0' t :=
  ⟨h.1, h.2.1, fillAllowed_mono cfg (fun _ hk => DY.Bytes.AttackerKnows_le _ trN trN' hN hk) t h.2.2.1,
   encapKnown_mono cfg h0 t h.2.2.2.1, DY.Bytes.AttackerKnows_le _ tr0 tr0' h0 h.2.2.2.2⟩

private theorem extraSetupKnown_mono (cfg : ProjCfg) {trN trN' : ExecTrace} (hN : trN ≤ trN')
    (h : ExtraSetupKnown cfg trN) : ExtraSetupKnown cfg trN' :=
  ⟨DY.Bytes.AttackerKnows_le _ _ _ hN h.1, DY.Bytes.AttackerKnows_le _ _ _ hN h.2.1,
   DY.Bytes.AttackerKnows_le _ _ _ hN h.2.2.1, DY.Bytes.AttackerKnows_le _ _ _ hN h.2.2.2.1,
   fun hw => ⟨DY.Bytes.AttackerKnows_le _ _ _ hN (h.2.2.2.2 hw).1,
              DY.Bytes.AttackerKnows_le _ _ _ hN (h.2.2.2.2 hw).2⟩⟩

private theorem safeTerm_randTerm_of_ne (cfg : ProjCfg) {ts n : Nat}
    (h11 : ts ≠ 11) (h16 : ts ≠ 16) (h17 : ts ≠ 17) (hA0 : ts ≠ cfg.baseA)
    (hA1 : ts ≠ cfg.baseA + 1) (hA6 : ts ≠ cfg.baseA + 6) (hA7 : ts ≠ cfg.baseA + 7)
    (hOpk : cfg.w.withOpk = true → ts ≠ 26 ∧ ts ≠ 27) : SafeTerm cfg (randTerm ts n) :=
  (safeTerm_randTerm cfg ts n).mpr
    ⟨randTerm_ne_of_ts_ne h11, randTerm_ne_of_ts_ne h16, randTerm_ne_of_ts_ne h17,
     randTerm_ne_of_ts_ne hA0, randTerm_ne_of_ts_ne hA1, randTerm_ne_of_ts_ne hA6,
     randTerm_ne_of_ts_ne hA7, fun hw => ⟨randTerm_ne_of_ts_ne (hOpk hw).1, randTerm_ne_of_ts_ne (hOpk hw).2⟩⟩

private theorem termSafe_randTerm_of_safe (cfg : ProjCfg) (trN tr0 : ExecTrace) {ts n : Nat}
    (hs : SafeTerm cfg (randTerm ts n)) (h5 : ts ≠ 5) : TermSafe cfg trN tr0 (randTerm ts n) :=
  ⟨hs, (noIkB_rand ⟨ts, n⟩).mpr (randTerm_ne_of_ts_ne h5),
   (fillAllowed_rand cfg _ ⟨ts, n⟩).mpr trivial, (encapKnown_rand cfg tr0 ⟨ts, n⟩).mpr trivial⟩

private theorem baseA_ge_22 (cfg : ProjCfg) : 22 ≤ cfg.baseA := by
  unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide

theorem safeTerm_randTerm_ge (cfg : ProjCfg) {ts n : Nat} (hts : baseTotal cfg.w.withOpk ≤ ts) :
    SafeTerm cfg (randTerm ts n) := by
  have hba : cfg.baseA + 7 < baseTotal cfg.w.withOpk ∧ 27 < baseTotal cfg.w.withOpk := by
    unfold ProjCfg.baseA baseTotal baseLen extraDelta; cases cfg.w.withOpk <;> decide
  exact safeTerm_randTerm_of_ne cfg (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩)

theorem termSafe_randTerm_ge (cfg : ProjCfg) (trN tr0 : ExecTrace) {ts n : Nat}
    (hts : baseTotal cfg.w.withOpk ≤ ts) : TermSafe cfg trN tr0 (randTerm ts n) := by
  have h5 : 5 < baseTotal cfg.w.withOpk := by unfold baseTotal baseLen extraDelta; cases cfg.w.withOpk <;> decide
  exact termSafe_randTerm_of_safe cfg trN tr0 (safeTerm_randTerm_ge cfg hts) (by omega)

theorem termSafe_randTerm_0 (cfg : ProjCfg) (trN tr0 : ExecTrace) : TermSafe cfg trN tr0 (randTerm 0 32) := by
  have hba := baseA_ge_22 cfg
  exact termSafe_randTerm_of_safe cfg trN tr0
    (safeTerm_randTerm_of_ne cfg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega⟩)) (by omega)

theorem termSafe_randTerm_10 (cfg : ProjCfg) (trN tr0 : ExecTrace) : TermSafe cfg trN tr0 (randTerm 10 32) := by
  have hba := baseA_ge_22 cfg
  exact termSafe_randTerm_of_safe cfg trN tr0
    (safeTerm_randTerm_of_ne cfg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega⟩)) (by omega)

theorem safeTerm_randTerm_5 (cfg : ProjCfg) : SafeTerm cfg (randTerm 5 32) := by
  have hba := baseA_ge_22 cfg
  exact safeTerm_randTerm_of_ne cfg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun _ => ⟨by omega, by omega⟩)

theorem termSafe_randTerm_22 (cfg : ProjCfg) (trN tr0 : ExecTrace) (hw : cfg.w.withOpk = true) :
    TermSafe cfg trN tr0 (randTerm 22 32) := by
  have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
  exact termSafe_randTerm_of_safe cfg trN tr0
    (safeTerm_randTerm_of_ne cfg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega⟩)) (by omega)

theorem termSafe_literalToBytes (cfg : ProjCfg) (trN tr0 : ExecTrace) (b : ByteArray) :
    TermSafe cfg trN tr0 (DY.Literal.literalToBytes b) :=
  ⟨safeTerm_literalToBytes cfg b, (noIkB_lit ⟨b⟩).mpr trivial,
   fillAllowed_literalToBytes cfg _ b, (encapKnown_lit cfg tr0 ⟨b⟩).mpr trivial⟩

theorem termSafe_concat (cfg : ProjCfg) {trN tr0 : ExecTrace} {l r : DY.Bytes}
    (hl : TermSafe cfg trN tr0 l) (hr : TermSafe cfg trN tr0 r) :
    TermSafe cfg trN tr0 (DY.Concat.concat l r) :=
  ⟨(safeTerm_concat cfg l r).mpr ⟨hl.1, hr.1⟩, (noIkB_concat l r).mpr ⟨hl.2.1, hr.2.1⟩,
   (fillAllowed_concat cfg _ l r).mpr ⟨hl.2.2.1, hr.2.2.1⟩,
   (encapKnown_concat cfg tr0 l r).mpr ⟨hl.2.2.2, hr.2.2.2⟩⟩

private theorem termSafe_algPredCore (cfg : ProjCfg) (trN tr0 : ExecTrace) :
    AlgPredCore (TermSafe cfg trN tr0) where
  lit := termSafe_literalToBytes cfg trN tr0
  concat := termSafe_concat cfg
  kdf ha hb := ⟨(safeTerm_kdf cfg _ _).mpr ⟨ha.1, hb.1⟩, (noIkB_kdf _ _).mpr trivial,
    (fillAllowed_kdf cfg _ _ _).mpr ⟨ha.2.2.1, hb.2.2.1⟩, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩
  trunc ha := ⟨(safeTerm_trunc cfg _).mpr ha.1, (noIkB_trunc _).mpr trivial,
    (fillAllowed_trunc cfg _ _).mpr ha.2.2.1, (encapKnown_trunc cfg tr0 _).mpr trivial⟩

theorem termSafe_dhPk (cfg : ProjCfg) {trN tr0 : ExecTrace} {s : DY.Bytes}
    (hs : SafeTerm cfg s) (hf : FillAllowed cfg (·.AttackerKnows trN) s) :
    TermSafe cfg trN tr0 (DY.DiffieHellman.dhPk s) :=
  ⟨(safeTerm_dhPk cfg s).mpr (Or.inr hs), (noIkB_dhPk s).mpr trivial,
   (fillAllowed_dhPk cfg _ s).mpr hf, (encapKnown_dhPk cfg tr0 s).mpr trivial⟩

theorem termSafe_agree (cfg : ProjCfg) {trN tr0 : ExecTrace} {a b : DY.Bytes}
    (ha : SafeTerm cfg a) (hb : SafeTerm cfg b)
    (hfa : FillAllowed cfg (·.AttackerKnows trN) a) (hfb : FillAllowed cfg (·.AttackerKnows trN) b) :
    TermSafe cfg trN tr0 (DY.X25519.agree a b) :=
  ⟨safeTerm_agree cfg ha hb, noIkB_dh _ _, fillAllowed_agree cfg _ hfa hfb, encapKnown_dh cfg tr0 _ _⟩

theorem termSafe_pqxdhIkm (cfg : ProjCfg) {trN tr0 : ExecTrace}
    {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
    (h1 : TermSafe cfg trN tr0 dh1) (h2 : TermSafe cfg trN tr0 dh2) (h3 : TermSafe cfg trN tr0 dh3)
    (h4 : ∀ d, dh4 = some d → TermSafe cfg trN tr0 d) (hss : TermSafe cfg trN tr0 ss) :
    TermSafe cfg trN tr0 (pqxdhIkm dh1 dh2 dh3 dh4 ss) :=
  (termSafe_algPredCore cfg trN tr0).pqxdhIkm_ok h1 h2 h3 h4 hss

theorem termSafe_pqxdhKdf (cfg : ProjCfg) {trN tr0 : ExecTrace} {ikm : DY.Bytes}
    (hikm : TermSafe cfg trN tr0 ikm) :
    TermSafe cfg trN tr0 (pqxdhKdf ikm).rk ∧ TermSafe cfg trN tr0 (pqxdhKdf ikm).ck ∧
    TermSafe cfg trN tr0 (pqxdhKdf ikm).pqr :=
  (termSafe_algPredCore cfg trN tr0).pqxdhKdf_ok hikm

theorem termSafe_createChain (cfg : ProjCfg) {trN tr0 : ExecTrace} {rk theirPk ourSk : DY.Bytes}
    (h1 : TermSafe cfg trN tr0 rk) (h2 : TermSafe cfg trN tr0 theirPk)
    (h3 : TermSafe cfg trN tr0 ourSk) :
    TermSafe cfg trN tr0 (createChain rk theirPk ourSk).1 ∧
    TermSafe cfg trN tr0 (createChain rk theirPk ourSk).2 :=
  let hs := safeTerm_createChain cfg h1.1 h2.1 h3.1
  let hf := fillAllowed_createChain cfg _ h1.2.2.1 h2.2.2.1 h3.2.2.1
  ⟨⟨hs.1, (noIkB_kdf _ _).mpr trivial, hf.1, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩,
   ⟨hs.2, (noIkB_kdf _ _).mpr trivial, hf.2, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩⟩

theorem termSafe_kdfCk (cfg : ProjCfg) {trN tr0 : ExecTrace} {ck : DY.Bytes}
    (h : TermSafe cfg trN tr0 ck) :
    TermSafe cfg trN tr0 (kdfCk ck).1 ∧ TermSafe cfg trN tr0 (kdfCk ck).2 :=
  (termSafe_algPredCore cfg trN tr0).kdfCk_ok h

theorem termSafe_chainKeyAt (cfg : ProjCfg) {trN tr0 : ExecTrace} {ck : DY.Bytes}
    (h : TermSafe cfg trN tr0 ck) : ∀ n, TermSafe cfg trN tr0 (chainKeyAt ck n) :=
  (termSafe_algPredCore cfg trN tr0).chainKeyAt_ok h

theorem termSafe_consumeMessageKey (cfg : ProjCfg) {trN tr0 : ExecTrace}
    {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hc : TermSafe cfg trN tr0 c.ratchetKey ∧ TermSafe cfg trN tr0 c.chainKey)
    (hres : DY.Libsignal.TripleRatchet.consumeMessageKey c counter = some (seed, c')) :
    TermSafe cfg trN tr0 seed ∧ TermSafe cfg trN tr0 c'.ratchetKey ∧
    TermSafe cfg trN tr0 c'.chainKey ∧ c'.ratchetKey = c.ratchetKey := by
  have h1 := (termSafe_algPredCore cfg trN tr0).consumeMessageKey_ok hc.1 hc.2 hres
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
  unfold DY.Libsignal.TripleRatchet.consumeMessageKey at hres
  split at hres; cases hres; split at hres; cases hres; split at hres; cases hres
  injection hres with hp; exact (congrArg (·.2.ratchetKey) hp).symm

theorem termSafe_trMsgKeys (cfg : ProjCfg) {trN tr0 : ExecTrace} {pqSalt seed : DY.Bytes}
    (hp : TermSafe cfg trN tr0 pqSalt) (hs : TermSafe cfg trN tr0 seed) :
    TermSafe cfg trN tr0 (trMsgKeys pqSalt seed).cipherKey ∧
    TermSafe cfg trN tr0 (trMsgKeys pqSalt seed).macKey ∧
    TermSafe cfg trN tr0 (trMsgKeys pqSalt seed).iv :=
  (termSafe_algPredCore cfg trN tr0).trMsgKeys_ok hp hs

theorem termSafe_computeMac (cfg : ProjCfg) {trN tr0 : ExecTrace} {mk sIk rIk w : DY.Bytes}
    (h1 : TermSafe cfg trN tr0 mk) (h2 : TermSafe cfg trN tr0 sIk)
    (h3 : TermSafe cfg trN tr0 rIk) (h4 : TermSafe cfg trN tr0 w) :
    TermSafe cfg trN tr0 (computeMac mk sIk rIk w) :=
  (termSafe_algPredCore cfg trN tr0).computeMac_ok h1 h2 h3 h4

theorem termSafe_spqrInit (cfg : ProjCfg) {trN tr0 : ExecTrace} {a p : DY.Bytes}
    (ha : TermSafe cfg trN tr0 a) (hp : TermSafe cfg trN tr0 p) :
    TermSafe cfg trN tr0 (DY.Spqr.spqrInit a p) :=
  ⟨(safeTerm_spqrInit cfg ⟨a, p⟩).mpr ⟨ha.1, hp.1⟩, (noIkB_spqrInit ⟨a, p⟩).mpr ⟨ha.2.1, hp.2.1⟩,
   (fillAllowed_spqrInit cfg _ ⟨a, p⟩).mpr ⟨ha.2.2.1, hp.2.2.1⟩,
   (encapKnown_spqrInit cfg tr0 ⟨a, p⟩).mpr ⟨ha.2.2.2, hp.2.2.2⟩⟩

theorem termSafe_spqrSend (cfg : ProjCfg) {trN tr0 : ExecTrace} {st coins : DY.Bytes}
    (hst : TermSafe cfg trN tr0 st) (hc : TermSafe cfg trN tr0 coins) :
    TermSafe cfg trN tr0 (DY.Spqr.spqrSend st coins).1 ∧
    TermSafe cfg trN tr0 (DY.Spqr.spqrSend st coins).2.1 ∧
    TermSafe cfg trN tr0 (DY.Spqr.spqrSend st coins).2.2 :=
  pred_spqrSend (termSafe_literalToBytes cfg trN tr0)
    (fun h => let s := (safeTerm_spqrInit cfg _).mp h.1; let n := (noIkB_spqrInit _).mp h.2.1
      let f := (fillAllowed_spqrInit cfg _ _).mp h.2.2.1; let e := (encapKnown_spqrInit cfg tr0 _).mp h.2.2.2
      ⟨⟨s.1, n.1, f.1, e.1⟩, ⟨s.2, n.2, f.2, e.2⟩⟩)
    (fun h1 h2 => ⟨(safeTerm_spqrSendSt cfg _).mpr ⟨h1.1, h2.1⟩, (noIkB_spqrSendSt _).mpr ⟨h1.2.1, h2.2.1⟩,
      (fillAllowed_spqrSendSt cfg _ _).mpr ⟨h1.2.2.1, h2.2.2.1⟩, (encapKnown_spqrSendSt cfg tr0 _).mpr ⟨h1.2.2.2, h2.2.2.2⟩⟩)
    (fun h1 h2 => ⟨(safeTerm_spqrSendKey cfg _).mpr ⟨h1.1, h2.1⟩, (noIkB_spqrSendKey _).mpr trivial,
      (fillAllowed_spqrSendKey cfg _ _).mpr ⟨h1.2.2.1, h2.2.2.1⟩, (encapKnown_spqrSendKey cfg tr0 _).mpr trivial⟩)
    (fun h1 h2 => ⟨(safeTerm_spqrSendMsg cfg _).mpr ⟨h1.1, h2.1⟩, (noIkB_spqrSendMsg _).mpr trivial,
      (fillAllowed_spqrSendMsg cfg _ _).mpr ⟨h1.2.2.1, h2.2.2.1⟩, (encapKnown_spqrSendMsg cfg tr0 _).mpr trivial⟩)
    (fun h1 h2 h3 => ⟨(safeTerm_spqrChainKey cfg _).mpr ⟨h1.1, h2.1, h3.1⟩, (noIkB_spqrChainKey _).mpr trivial,
      (fillAllowed_spqrChainKey cfg _ _).mpr ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩, (encapKnown_spqrChainKey cfg tr0 _).mpr trivial⟩)
    hst hc

theorem termSafe_spqrRecv (cfg : ProjCfg) {trN tr0 : ExecTrace} {st msg : DY.Bytes}
    {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (hst : TermSafe cfg trN tr0 st) (hm : TermSafe cfg trN tr0 msg)
    (h : DY.Spqr.spqrRecv st msg idx = some r) :
    TermSafe cfg trN tr0 r.1 ∧ TermSafe cfg trN tr0 r.2 :=
  pred_spqrRecv (termSafe_literalToBytes cfg trN tr0)
    (fun h => let s := (safeTerm_spqrInit cfg _).mp h.1; let n := (noIkB_spqrInit _).mp h.2.1
      let f := (fillAllowed_spqrInit cfg _ _).mp h.2.2.1; let e := (encapKnown_spqrInit cfg tr0 _).mp h.2.2.2
      ⟨⟨s.1, n.1, f.1, e.1⟩, ⟨s.2, n.2, f.2, e.2⟩⟩)
    (fun h1 h2 => ⟨(safeTerm_spqrRecvSt cfg _).mpr ⟨h1.1, h2.1⟩, (noIkB_spqrRecvSt _).mpr ⟨h1.2.1, h2.2.1⟩,
      (fillAllowed_spqrRecvSt cfg _ _).mpr ⟨h1.2.2.1, h2.2.2.1⟩, (encapKnown_spqrRecvSt cfg tr0 _).mpr ⟨h1.2.2.2, h2.2.2.2⟩⟩)
    (fun h1 h2 => ⟨(safeTerm_spqrRecvKey cfg _).mpr ⟨h1.1, h2.1⟩, (noIkB_spqrRecvKey _).mpr trivial,
      (fillAllowed_spqrRecvKey cfg _ _).mpr ⟨h1.2.2.1, h2.2.2.1⟩, (encapKnown_spqrRecvKey cfg tr0 _).mpr trivial⟩)
    (fun h1 h2 h3 => ⟨(safeTerm_spqrChainKey cfg _).mpr ⟨h1.1, h2.1, h3.1⟩, (noIkB_spqrChainKey _).mpr trivial,
      (fillAllowed_spqrChainKey cfg _ _).mpr ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩, (encapKnown_spqrChainKey cfg tr0 _).mpr trivial⟩)
    hst hm h

theorem termSafe_normalizeX25519Key (cfg : ProjCfg) {trN tr0 : ExecTrace} {t : DY.Bytes}
    (ht : TermSafe cfg trN tr0 t) : TermSafe cfg trN tr0 (DY.X25519.normalizeX25519Key t) :=
  pred_normalizeX25519Key
    (fun h => ⟨(safeTerm_var cfg _).mp h.1, (noIkB_var _).mp h.2.1,
      (fillAllowed_var cfg _ _).mp h.2.2.1, (encapKnown_var cfg tr0 _).mp h.2.2.2⟩) ht

theorem termSafe_parseTrSignalMsg (cfg : ProjCfg) {trN tr0 : ExecTrace} {t : DY.Bytes}
    {msg : TRSignalMsg} (hp : parseTrSignalMsg t = some msg) (ht : TermSafe cfg trN tr0 t) :
    TermSafe cfg trN tr0 msg.wire ∧ TermSafe cfg trN tr0 msg.mac ∧
    TermSafe cfg trN tr0 msg.ratchetKey ∧ TermSafe cfg trN tr0 msg.ciphertext ∧
    TermSafe cfg trN tr0 msg.pqRatchet :=
  pred_parseTrSignalMsg
    (fun h => let s := (safeTerm_concat cfg _ _).mp h.1; let n := (noIkB_concat _ _).mp h.2.1
      let f := (fillAllowed_concat cfg _ _ _).mp h.2.2.1; let e := (encapKnown_concat cfg tr0 _ _).mp h.2.2.2
      ⟨⟨s.1, n.1, f.1, e.1⟩, ⟨s.2, n.2, f.2, e.2⟩⟩)
    (fun h => let s := (safeTerm_trWire cfg _).mp h.1; let n := (noIkB_trWire _).mp h.2.1
      let f := (fillAllowed_trWire cfg _ _).mp h.2.2.1; let e := (encapKnown_trWire cfg tr0 _).mp h.2.2.2
      ⟨⟨s.1, n.1, f.1, e.1⟩, ⟨s.2.1, n.2.1, f.2.1, e.2.1⟩, ⟨s.2.2, n.2.2, f.2.2, e.2.2⟩⟩)
    hp ht

theorem termSafe_symDec (cfg : ProjCfg) {trN tr0 : ExecTrace} {k iv ct pt : DY.Bytes}
    (hct : TermSafe cfg trN tr0 ct) (hdec : (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt) :
    TermSafe cfg trN tr0 pt :=
  pred_symDec (fun h => ⟨((safeTerm_sym cfg _ _ _).mp h.1).2.2, (noIkB_sym _ _ _).mp h.2.1,
    ((fillAllowed_sym cfg _ _ _ _).mp h.2.2.1).2.2, (encapKnown_sym cfg tr0 _ _ _).mp h.2.2.2⟩) hdec hct

theorem termSafe_bobKemSS (cfg : ProjCfg) {trN tr0 : ExecTrace} {ct : DY.Bytes}
    (hct : TermSafe cfg trN tr0 ct) :
    TermSafe cfg trN tr0
      ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (randTerm 16 64) ct)).getD
        (DY.PQKem.kemRejKey (randTerm 16 64) ct)) := by
  cases hd : (DY.PQKem.kemDecap (randTerm 16 64) ct : Option DY.Bytes) with
  | none =>
    simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_none]
    exact ⟨(safeTerm_kemRej cfg ⟨randTerm 16 64, ct⟩).mpr ⟨Or.inl rfl, hct.1⟩,
      (noIkB_kemRej _).mpr trivial,
      (fillAllowed_kemRej cfg _ ⟨randTerm 16 64, ct⟩).mpr
        ⟨fun hf => False.elim (hf.1 rfl), (fillAllowed_rand cfg _ ⟨16, 64⟩).mpr trivial, hct.2.2.1⟩,
      (encapKnown_kemRej cfg tr0 _).mpr trivial⟩
  | some out =>
    simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_some]
    obtain ⟨e, hct_eq, hout⟩ := kemDecap_eq_some_iff.mp hd
    rw [hct_eq] at hct; rw [hout]
    exact ⟨(safeTerm_kemSS cfg ⟨_, e⟩).mpr ((safeTerm_kemEncap cfg ⟨_, e⟩).mp hct.1),
      (noIkB_kemSS _).mpr trivial,
      (fillAllowed_kemSS cfg _ ⟨_, e⟩).mpr ((fillAllowed_kemEncap cfg _ ⟨_, e⟩).mp hct.2.2.1),
      (encapKnown_kemSS cfg tr0 _).mpr trivial⟩

@[expose] def RecvChainSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) (c : RecvChain) : Prop :=
  TermSafe cfg trN tr0 c.ratchetKey ∧ TermSafe cfg trN tr0 c.chainKey

@[expose] def TRStateSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) (st : TRState) : Prop :=
  TermSafe cfg trN tr0 st.myIk ∧ TermSafe cfg trN tr0 st.peerIk ∧ TermSafe cfg trN tr0 st.rk ∧
  TermSafe cfg trN tr0 st.dhs ∧ TermSafe cfg trN tr0 st.cks ∧ TermSafe cfg trN tr0 st.sid ∧
  TermSafe cfg trN tr0 st.spqr ∧ ∀ c ∈ st.recv, RecvChainSafe cfg trN tr0 c

theorem trStateSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {st : TRState} (h : TRStateSafe cfg trN tr0 st) :
    TRStateSafe cfg trN' tr0' st :=
  ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2.1, termSafe_mono cfg hN h0 h.2.2.1,
   termSafe_mono cfg hN h0 h.2.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.2.1,
   termSafe_mono cfg hN h0 h.2.2.2.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.2.2.2.1,
   fun c hc => ⟨termSafe_mono cfg hN h0 (h.2.2.2.2.2.2.2 c hc).1,
                termSafe_mono cfg hN h0 (h.2.2.2.2.2.2.2 c hc).2⟩⟩

@[expose] def TREventSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) : TREvent → Prop
  | .InitSession _ _ a b | .Sent _ _ a _ b | .Received _ _ a _ b | .DHRatchet _ _ a b =>
    TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .ExposedRK s a _ | .ExposedDHs s a _ | .ExposedCKs s a _ _ | .ExposedCKr s a _ _
  | .ExposedMK s a _ _ | .ExposedSpqr s a _ | .HonestDH s a _ =>
    TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a
  | .MessageKey s _ a b _ _ _ | .SkippedKeyStored s a _ b _ _ =>
    TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .SkippedKeyUsed s _ => TermSafe cfg trN tr0 s.sid

private theorem trEventSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {ev : TREvent} (h : TREventSafe cfg trN tr0 ev) :
    TREventSafe cfg trN' tr0' ev := by
  cases ev <;> simp only [TREventSafe] at h ⊢
  all_goals first
    | exact termSafe_mono cfg hN h0 h
    | exact ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2⟩
    | exact ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2.1, termSafe_mono cfg hN h0 h.2.2⟩

@[expose] def PQXDHEventSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) : PQXDHEvent → Prop
  | .IdentityRegistered _ a b _ => TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .SignedPrekeyPublished _ a | .PQPrekeyPublished _ a | .OneTimePrekeyPublished _ a
  | .CompromisedIK _ a | .CompromisedSPK _ a | .CompromisedPQSPK _ a | .CompromisedOPK _ a
  | .OPKUsed _ a => TermSafe cfg trN tr0 a
  | .AliceDone _ _ a b c d o e f k | .BobDone _ _ a b c d o e f k =>
    TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b ∧ TermSafe cfg trN tr0 c ∧
    TermSafe cfg trN tr0 d ∧ (∀ x, o = some x → TermSafe cfg trN tr0 x) ∧
    TermSafe cfg trN tr0 e ∧ TermSafe cfg trN tr0 f ∧
    TermSafe cfg trN tr0 k.rk ∧ TermSafe cfg trN tr0 k.ck ∧ TermSafe cfg trN tr0 k.pqr
  | .BrokenDH | .BrokenKEM => True

private theorem pqxdhEventSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {ev : PQXDHEvent} (h : PQXDHEventSafe cfg trN tr0 ev) :
    PQXDHEventSafe cfg trN' tr0' ev := by
  cases ev <;> simp only [PQXDHEventSafe] at h ⊢
  all_goals first
    | exact termSafe_mono cfg hN h0 h
    | exact ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2⟩
    | exact ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2.1,
        termSafe_mono cfg hN h0 h.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.1,
        fun x hx => termSafe_mono cfg hN h0 (h.2.2.2.2.1 x hx),
        termSafe_mono cfg hN h0 h.2.2.2.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.2.2.2.1,
        termSafe_mono cfg hN h0 h.2.2.2.2.2.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.2.2.2.2.2.1,
        termSafe_mono cfg hN h0 h.2.2.2.2.2.2.2.2.2⟩

@[expose] def ComposedEventSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) : ComposedEvent → Prop
  | .HandshakeSession s _ => TermSafe cfg trN tr0 s.sid

private theorem composedEventSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {ev : ComposedEvent}
    (h : ComposedEventSafe cfg trN tr0 ev) : ComposedEventSafe cfg trN' tr0' ev := by
  cases ev; exact termSafe_mono cfg hN h0 h

/-- Lockstep trace simulation relation between keygen trace `trN` and padded legacy trace `tr0`. -/
structure TraceRel (cfg : ProjCfg) (trN tr0 : ExecTrace) : Prop where
  len_eq : tr0.length = trN.length
  base_le : baseTotal cfg.w.withOpk ≤ trN.length
  net_proj : ∀ i m, trN.getMessageSentAt i = some m → tr0.getMessageSentAt i = some (projTerm cfg m)
  net_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
    tr0.getMessageSentAt i = (trN.getMessageSentAt i).map (projTerm cfg)
  base_knows_fwd : ∀ b, trN.BaseAttackerKnows b → ProjKnowsInv cfg trN tr0 b
  net_bwd : ∀ b, tr0.BaseAttackerKnows b →
    PureLitConcat b ∨ ∃ m, b = projTerm cfg m ∧ m.AttackerKnows trN ∧
      SafeTerm cfg m ∧ termDepth m ≤ cfg.M ∧ FillAllowed cfg (·.AttackerKnows trN) m
  extra_known : ExtraSetupKnown cfg trN
  rnd_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
    (tr0.at? i : Option DY.Random.ExecEntryT) = (trN.at? i : Option DY.Random.ExecEntryT)
  pqSt_lt : ∀ i, i < baseLen cfg.w.withOpk →
    tr0.getLocalStateAt PQXDHState i = trN.getLocalStateAt PQXDHState i
  pqSt_ge : ∀ i, baseLen cfg.w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none
  pqSt_trN : ∀ i ls, trN.getLocalStateAt PQXDHState i = some ls →
    (i = 4 ∧ ls = ⟨cfg.ks.alice, { kind := .identity, sk := randTerm 0 32 }⟩) ∨
    (i = 9 ∧ ls = ⟨cfg.ks.bob, { kind := .identity, sk := randTerm 5 32 }⟩) ∨
    (i = 13 ∧ ls = ⟨cfg.ks.bob, { kind := .signedPrekey, sk := randTerm 10 32 }⟩) ∨
    (i = 19 ∧ ls = ⟨cfg.ks.bob, { kind := .pqPrekey, sk := randTerm 16 64 }⟩) ∨
    (cfg.w.withOpk = true ∧ i = 24 ∧ ls = ⟨cfg.ks.bob, { kind := .oneTimePrekey, sk := randTerm 22 32 }⟩) ∨
    (cfg.w.withOpk = true ∧ i = 29 ∧ ls = ⟨cfg.ks.bob, { kind := .pqPrekey, sk := randTerm 26 64 }⟩) ∨
    (i = cfg.baseA + 3 ∧ ls = ⟨cfg.ks.alice, { kind := .signedPrekey, sk := randTerm cfg.baseA 32 }⟩) ∨
    (i = cfg.baseA + 9 ∧ ls = ⟨cfg.ks.alice, { kind := .pqPrekey, sk := randTerm (cfg.baseA + 6) 64 }⟩)
  trSt_eq : ∀ i, tr0.getLocalStateAt TRState i =
    (trN.getLocalStateAt TRState i).map (fun ls => { ls with state := projTRState cfg ls.state })
  trSt_safe : ∀ i ls, trN.getLocalStateAt TRState i = some ls → TRStateSafe cfg trN tr0 ls.state
  trEv_eq : ∀ i, tr0.getEventAt TREvent i = (trN.getEventAt TREvent i).map (projTREvent cfg)
  trEv_safe : ∀ i ev, trN.getEventAt TREvent i = some ev → TREventSafe cfg trN tr0 ev
  cEv_eq : ∀ i, tr0.getEventAt ComposedEvent i =
    (trN.getEventAt ComposedEvent i).map (projComposedEvent cfg)
  cEv_safe : ∀ i ev, trN.getEventAt ComposedEvent i = some ev → ComposedEventSafe cfg trN tr0 ev
  pqEv_lt : ∀ i, i < baseLen cfg.w.withOpk →
    tr0.getEventAt PQXDHEvent i = (trN.getEventAt PQXDHEvent i).map (projPQXDHEvent cfg)
  pqEv_mid : ∀ i, baseLen cfg.w.withOpk ≤ i → i < baseTotal cfg.w.withOpk →
    tr0.getEventAt PQXDHEvent i = none ∧
    ∀ ev, trN.getEventAt PQXDHEvent i = some ev →
      (∃ b s, ev = .SignedPrekeyPublished b s) ∨ (∃ b s, ev = .PQPrekeyPublished b s)
  pqEv_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
    tr0.getEventAt PQXDHEvent i = (trN.getEventAt PQXDHEvent i).map (projPQXDHEvent cfg)
  pqEv_safe : ∀ i ev, trN.getEventAt PQXDHEvent i = some ev →
    (i < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ i) → PQXDHEventSafe cfg trN tr0 ev
  idReg_eq : ∀ i p ik vk hon, trN.getEventAt PQXDHEvent i = some (.IdentityRegistered p ik vk hon) →
    (i = 1 ∧ p = cfg.ks.alice ∧ ik = DY.DiffieHellman.dhPk (randTerm 0 32) ∧
      vk = DY.Signature.vk (randTerm 0 32) ∧ hon = true) ∨
    (i = 6 ∧ p = cfg.ks.bob ∧ ik = DY.DiffieHellman.dhPk (randTerm 5 32) ∧
      vk = DY.Signature.vk (randTerm 5 32) ∧ hon = true)
  bobDone_lr : ∀ i b a ikB ikA spk pqpk opk ek ct keys,
    trN.getEventAt PQXDHEvent i = some (.BobDone b a ikB ikA spk pqpk opk ek ct keys) →
    pqpk = DY.PQKem.kemPk (randTerm 16 64)

theorem traceRel_attackerKnows_fwd {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {b : DY.Bytes} (hk : b.AttackerKnows trN) :
    ProjKnowsInv cfg trN tr0 b := projTerm_attackerKnows_inv cfg hr.base_knows_fwd hk

theorem traceRel_attackerKnows_bwd {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) {b : DY.Bytes} (hk : b.AttackerKnows tr0) :
    (unprojTerm cfg (·.AttackerKnows trN) b).AttackerKnows trN :=
  unprojTerm_attackerKnows cfg hr.extra_known (fun x hx =>
    (hr.net_bwd x hx).elim (unprojTerm_pureLitConcat_attackerKnows cfg hr.extra_known)
      fun ⟨m, hm, hkm, hs, hd, hf⟩ => by rw [hm, unprojTerm_projTerm cfg _ hM m hs hd hf]; exact hkm) hk

theorem traceRel_getMessageSentAt_inv {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {i : Nat} {m : DY.Bytes} (hm : trN.getMessageSentAt i = some m) :
    ProjKnowsInv cfg trN tr0 m :=
  traceRel_attackerKnows_fwd hr (DY.Trace.MessageSentAt_implies_AttackerKnows trN m i
    ((DY.Trace.MessageSentAt_eq_getMessageSentAt m i trN).mpr hm))

/-! ### 6 Single-Entry Lockstep Append Lemmas -/

private theorem traceRel_net_bwd_mono {cfg : ProjCfg} {trN tr0 : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    (hr : TraceRel cfg trN tr0) (eN : E) {b : DY.Bytes} (hb : tr0.BaseAttackerKnows b) :
    PureLitConcat b ∨ ∃ u, b = projTerm cfg u ∧ u.AttackerKnows (trN.append eN) ∧
      SafeTerm cfg u ∧ termDepth u ≤ cfg.M ∧ FillAllowed cfg (·.AttackerKnows (trN.append eN)) u :=
  (hr.net_bwd b hb).imp_right fun ⟨u, hu, hku, hs, hdu, hf⟩ =>
    let hleN := DY.Trace.append_le trN eN
    ⟨u, hu, DY.Bytes.AttackerKnows_le _ _ _ hleN hku, hs, hdu,
     fillAllowed_mono cfg (fun _ h => DY.Bytes.AttackerKnows_le _ _ _ hleN h) u hf⟩

private theorem at?_map_append_lockstep {E α : Type} [ExecTraceTypes.Has E]
    {trN tr0 : ExecTrace} (hlen : tr0.length = trN.length) (eN e0 : E)
    (g : E → α) (f : α → α) (hself : g e0 = f (g eN))
    {i : Nat} (hprev : i < trN.length → (tr0.at? i : Option E).map g = ((trN.at? i : Option E).map g).map f) :
    ((tr0.append e0).at? i : Option E).map g = (((trN.append eN).at? i : Option E).map g).map f := by
  by_cases hlt : i < trN.length
  · rw [at?_append_of_lt tr0 e0 (by rw [hlen]; exact hlt), at?_append_of_lt trN eN hlt]; exact hprev hlt
  · by_cases heq : i = trN.length
    · subst heq; rw [at?_append_eq trN eN, ← hlen, at?_append_eq tr0 e0]; simp only [Option.map_some, hself]
    · simp only [DY.Trace.at?, show ¬ i < (trN.append eN).length by rw [append_length]; omega,
        show ¬ i < (tr0.append e0).length by rw [append_length, hlen]; omega, ↓reduceDIte, Option.map_none]

private theorem at?_map_append_cases {E α : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e₀ : E} {i : Nat} {g : E → α} {x : α}
    (h : ((tr.append e₀).at? i : Option E).map g = some x) :
    (i < tr.length ∧ (tr.at? i : Option E).map g = some x) ∨ (i = tr.length ∧ x = g e₀) := by
  by_cases hlt : i < tr.length
  · rw [at?_append_of_lt tr e₀ hlt] at h; exact Or.inl ⟨hlt, h⟩
  · by_cases heq : i = tr.length
    · subst heq; rw [at?_append_eq tr e₀, Option.map_some, Option.some.injEq] at h; exact Or.inr ⟨rfl, h.symm⟩
    · simp only [DY.Trace.at?, show ¬ i < (tr.append e₀).length by rw [append_length]; omega,
        ↓reduceDIte, Option.map_none] at h; cases h

private theorem traceRel_append_gen {cfg : ProjCfg} {trN tr0 : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    (hr : TraceRel cfg trN tr0) (eN e0 : E)
    (hnet_proj : ∀ i m, (trN.append eN).getMessageSentAt i = some m →
      (tr0.append e0).getMessageSentAt i = some (projTerm cfg m) := by
      intro i m hm; rw [getMessageSentAt_append_other trN _ rfl] at hm; rw [getMessageSentAt_append_other tr0 _ rfl]; exact hr.net_proj i m hm)
    (hnet_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
      (tr0.append e0).getMessageSentAt i = ((trN.append eN).getMessageSentAt i).map (projTerm cfg) := by
      intro i hi; rw [getMessageSentAt_append_other tr0 _ rfl, getMessageSentAt_append_other trN _ rfl]; exact hr.net_ge i hi)
    (hbase_fwd : ∀ b, (trN.append eN).BaseAttackerKnows b → ProjKnowsInv cfg (trN.append eN) (tr0.append e0) b)
    (hnet_bwd : ∀ b, (tr0.append e0).BaseAttackerKnows b →
      PureLitConcat b ∨ ∃ u, b = projTerm cfg u ∧ u.AttackerKnows (trN.append eN) ∧
        SafeTerm cfg u ∧ termDepth u ≤ cfg.M ∧ FillAllowed cfg (·.AttackerKnows (trN.append eN)) u)
    (hrnd_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
      ((tr0.append e0).at? i : Option DY.Random.ExecEntryT) = ((trN.append eN).at? i : Option DY.Random.ExecEntryT) := by
      intro i hi; rw [at?_append_other_same tr0 _ rfl, at?_append_other_same trN _ rfl]; exact hr.rnd_ge i hi)
    (htrSt_eq : ∀ i, DY.ExecTrace.getLocalStateAt TRState (tr0.append e0) i =
      (DY.ExecTrace.getLocalStateAt TRState (trN.append eN) i).map (fun ls => { ls with state := projTRState cfg ls.state }) := by
      intro i; rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]; exact hr.trSt_eq i)
    (htrSt_safe : ∀ i ls, DY.ExecTrace.getLocalStateAt TRState (trN.append eN) i = some ls →
      TRStateSafe cfg (trN.append eN) (tr0.append e0) ls.state := by
      intro i ls hls; rw [getLocalStateAt_append_other trN _ rfl] at hls
      exact trStateSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) (hr.trSt_safe i ls hls))
    (htrEv_eq : ∀ i, (tr0.append e0).getEventAt TREvent i = ((trN.append eN).getEventAt TREvent i).map (projTREvent cfg) := by
      intro i; rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]; exact hr.trEv_eq i)
    (htrEv_safe : ∀ i ev, (trN.append eN).getEventAt TREvent i = some ev → TREventSafe cfg (trN.append eN) (tr0.append e0) ev := by
      intro i ev hev; rw [getEventAt_append_other trN _ rfl] at hev
      exact trEventSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) (hr.trEv_safe i ev hev))
    (hcEv_eq : ∀ i, (tr0.append e0).getEventAt ComposedEvent i =
      ((trN.append eN).getEventAt ComposedEvent i).map (projComposedEvent cfg) := by
      intro i; rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]; exact hr.cEv_eq i)
    (hcEv_safe : ∀ i ev, (trN.append eN).getEventAt ComposedEvent i = some ev →
      ComposedEventSafe cfg (trN.append eN) (tr0.append e0) ev := by
      intro i ev hev; rw [getEventAt_append_other trN _ rfl] at hev
      exact composedEventSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) (hr.cEv_safe i ev hev))
    (hpqEv_lt : ∀ i, i < baseLen cfg.w.withOpk →
      (tr0.append e0).getEventAt PQXDHEvent i = ((trN.append eN).getEventAt PQXDHEvent i).map (projPQXDHEvent cfg) := by
      intro i hi; rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]; exact hr.pqEv_lt i hi)
    (hpqEv_mid : ∀ i, baseLen cfg.w.withOpk ≤ i → i < baseTotal cfg.w.withOpk →
      (tr0.append e0).getEventAt PQXDHEvent i = none ∧
      ∀ ev, (trN.append eN).getEventAt PQXDHEvent i = some ev →
        (∃ b s, ev = .SignedPrekeyPublished b s) ∨ (∃ b s, ev = .PQPrekeyPublished b s) := by
      intro i h1 h2; rw [getEventAt_append_other tr0 _ rfl]
      exact ⟨(hr.pqEv_mid i h1 h2).1, fun ev hev => by rw [getEventAt_append_other trN _ rfl] at hev; exact (hr.pqEv_mid i h1 h2).2 ev hev⟩)
    (hpqEv_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
      (tr0.append e0).getEventAt PQXDHEvent i = ((trN.append eN).getEventAt PQXDHEvent i).map (projPQXDHEvent cfg) := by
      intro i hi; rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]; exact hr.pqEv_ge i hi)
    (hpqEv_safe : ∀ i ev, (trN.append eN).getEventAt PQXDHEvent i = some ev →
      (i < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ i) → PQXDHEventSafe cfg (trN.append eN) (tr0.append e0) ev := by
      intro i ev hev hrange; rw [getEventAt_append_other trN _ rfl] at hev
      exact pqxdhEventSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) (hr.pqEv_safe i ev hev hrange))
    (hidReg_eq : ∀ i p ik vk hon, (trN.append eN).getEventAt PQXDHEvent i = some (.IdentityRegistered p ik vk hon) →
      (i = 1 ∧ p = cfg.ks.alice ∧ ik = DY.DiffieHellman.dhPk (randTerm 0 32) ∧ vk = DY.Signature.vk (randTerm 0 32) ∧ hon = true) ∨
      (i = 6 ∧ p = cfg.ks.bob ∧ ik = DY.DiffieHellman.dhPk (randTerm 5 32) ∧ vk = DY.Signature.vk (randTerm 5 32) ∧ hon = true) := by
      intro i p ik vk hon h; rw [getEventAt_append_other trN _ rfl] at h; exact hr.idReg_eq i p ik vk hon h)
    (hbobDone_lr : ∀ i b a ikB ikA spk pqpk opk ek ct keys,
      (trN.append eN).getEventAt PQXDHEvent i = some (.BobDone b a ikB ikA spk pqpk opk ek ct keys) →
      pqpk = DY.PQKem.kemPk (randTerm 16 64) := by
      intro i b a ikB ikA spk pqpk opk ek ct keys h
      rw [getEventAt_append_other trN _ rfl] at h; exact hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys h)
    (hpqSt_other : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj eN : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = none := by rfl)
    (hpqSt_other0 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e0 : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = none := by rfl) :
    TraceRel cfg (trN.append eN) (tr0.append e0) :=
  { len_eq := by rw [append_length, append_length, hr.len_eq]
    base_le := by rw [append_length]; have := hr.base_le; omega
    net_proj := hnet_proj, net_ge := hnet_ge, base_knows_fwd := hbase_fwd, net_bwd := hnet_bwd
    extra_known := extraSetupKnown_mono cfg (DY.Trace.append_le trN eN) hr.extra_known
    rnd_ge := hrnd_ge
    pqSt_lt := fun i hi => by rw [getLocalStateAt_append_other tr0 _ hpqSt_other0, getLocalStateAt_append_other trN _ hpqSt_other]; exact hr.pqSt_lt i hi
    pqSt_ge := fun i hi => by rw [getLocalStateAt_append_other tr0 _ hpqSt_other0]; exact hr.pqSt_ge i hi
    pqSt_trN := fun i ls hls => by rw [getLocalStateAt_append_other trN _ hpqSt_other] at hls; exact hr.pqSt_trN i ls hls
    trSt_eq := htrSt_eq, trSt_safe := htrSt_safe, trEv_eq := htrEv_eq, trEv_safe := htrEv_safe
    cEv_eq := hcEv_eq, cEv_safe := hcEv_safe, pqEv_lt := hpqEv_lt, pqEv_mid := hpqEv_mid
    pqEv_ge := hpqEv_ge, pqEv_safe := hpqEv_safe, idReg_eq := hidReg_eq, bobDone_lr := hbobDone_lr }

theorem traceRel_append_net {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {m : DY.Bytes} (hm : TermSafe cfg trN tr0 m) (hd : termDepth m ≤ cfg.M) :
    TraceRel cfg (trN.append (NetE m)) (tr0.append (NetE (projTerm cfg m))) := by
  have hleN := DY.Trace.append_le trN (NetE m); have hle0 := DY.Trace.append_le tr0 (NetE (projTerm cfg m))
  have hm' := termSafe_mono cfg hleN hle0 hm
  have hkmN : m.AttackerKnows (trN.append (NetE m)) :=
    DY.Trace.MessageSentAt_implies_AttackerKnows _ m trN.length
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt _ _ _).mpr (getMessageSentAt_append_self trN m))
  have hkm0 : (projTerm cfg m).AttackerKnows (tr0.append (NetE (projTerm cfg m))) :=
    DY.Trace.MessageSentAt_implies_AttackerKnows _ (projTerm cfg m) tr0.length
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt _ _ _).mpr (getMessageSentAt_append_self tr0 _))
  exact traceRel_append_gen hr (NetE m) (NetE (projTerm cfg m))
    (hnet_proj := fun i x hx => by
      rw [getMessageSentAt_eq_map] at hx
      rcases at?_map_append_cases hx with ⟨hi, h'⟩ | ⟨rfl, rfl⟩
      · rw [getMessageSentAt_append_of_lt tr0 _ (by rw [hr.len_eq]; exact hi)]
        exact hr.net_proj i x (by rw [getMessageSentAt_eq_map]; exact h')
      · rw [← hr.len_eq, getMessageSentAt_append_self])
    (hnet_ge := fun i hi => by
      rw [getMessageSentAt_eq_map, getMessageSentAt_eq_map]
      exact at?_map_append_lockstep hr.len_eq _ _ DY.Network.ExecEntryT.msg (projTerm cfg) rfl
        (fun _ => by have := hr.net_ge i hi; rwa [getMessageSentAt_eq_map, getMessageSentAt_eq_map] at this))
    (hbase_fwd := fun b hb => ((baseAttackerKnows_append_net trN m b).mp hb).elim
      (fun h => by subst h; exact ⟨hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2, hkm0⟩)
      (fun hb' => projKnowsInv_mono cfg hleN hle0 (hr.base_knows_fwd b hb')))
    (hnet_bwd := fun b hb => ((baseAttackerKnows_append_net tr0 (projTerm cfg m) b).mp hb).elim
      (fun h => Or.inr ⟨m, h, hkmN, hm'.1, hd, hm'.2.2.1⟩) (traceRel_net_bwd_mono hr (NetE m)))

theorem traceRel_append_rnd {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (n : Nat) :
    TraceRel cfg (trN.append (RndE n)) (tr0.append (RndE n)) :=
  traceRel_append_gen hr (RndE n) (RndE n)
    (hbase_fwd := fun b hb => projKnowsInv_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _)
      (hr.base_knows_fwd b ((baseAttackerKnows_append_rnd trN n b).mp hb)))
    (hnet_bwd := fun b hb => traceRel_net_bwd_mono hr (RndE n) ((baseAttackerKnows_append_rnd tr0 n b).mp hb))
    (hrnd_ge := fun i hi => by
      have h := at?_map_append_lockstep (E := DY.Random.ExecEntryT) hr.len_eq (RndE n) (RndE n)
        id id rfl (i := i) (fun _ => by simpa only [Option.map_id, id] using hr.rnd_ge i hi)
      simpa only [Option.map_id, id] using h)

theorem traceRel_append_trEv {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {ev : TREvent} (hev : TREventSafe cfg trN tr0 ev) :
    TraceRel cfg (trN.append (TREvE ev)) (tr0.append (TREvE (projTREvent cfg ev))) :=
  traceRel_append_gen hr (TREvE ev) (TREvE (projTREvent cfg ev))
    (hbase_fwd := fun b hb => projKnowsInv_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _)
      (hr.base_knows_fwd b ((baseAttackerKnows_append_trEv trN ev b).mp hb)))
    (hnet_bwd := fun b hb => traceRel_net_bwd_mono hr (TREvE ev) ((baseAttackerKnows_append_trEv tr0 _ b).mp hb))
    (htrEv_eq := fun i => by
      rw [getEventAt_eq_map, getEventAt_eq_map]
      exact at?_map_append_lockstep hr.len_eq _ _ DY.ProtocolEvent.ExecEntryT.ev (projTREvent cfg) rfl
        (fun _ => by have := hr.trEv_eq i; rwa [getEventAt_eq_map, getEventAt_eq_map] at this))
    (htrEv_safe := fun i e he => by
      rw [getEventAt_eq_map] at he
      exact trEventSafe_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _) <|
        (at?_map_append_cases he).elim (fun ⟨_, h'⟩ => hr.trEv_safe i e (by rw [getEventAt_eq_map]; exact h'))
          (fun ⟨_, h'⟩ => h' ▸ hev))

theorem traceRel_append_pqEv {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {ev : PQXDHEvent} (hev : PQXDHEventSafe cfg trN tr0 ev)
    (hNoId : ∀ p ik vk hon, ev ≠ .IdentityRegistered p ik vk hon)
    (hBobLr : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev = .BobDone b a ikB ikA spk pqpk opk ek ct keys → pqpk = DY.PQKem.kemPk (randTerm 16 64)) :
    TraceRel cfg (trN.append (EvE ev)) (tr0.append (EvE (projPQXDHEvent cfg ev))) := by
  have hbt := hr.base_le
  have hbl_lt : baseLen cfg.w.withOpk < baseTotal cfg.w.withOpk := by
    unfold baseTotal extraDelta; cases cfg.w.withOpk <;> decide
  exact traceRel_append_gen hr (EvE ev) (EvE (projPQXDHEvent cfg ev))
    (hbase_fwd := fun b hb => projKnowsInv_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _)
      (hr.base_knows_fwd b ((baseAttackerKnows_append_ev trN ev b).mp hb)))
    (hnet_bwd := fun b hb => traceRel_net_bwd_mono hr (EvE ev) ((baseAttackerKnows_append_ev tr0 _ b).mp hb))
    (hpqEv_lt := fun i hi => by
      rw [getEventAt_append_of_lt tr0 _ (by rw [hr.len_eq]; omega), getEventAt_append_of_lt trN _ (by omega)]
      exact hr.pqEv_lt i hi)
    (hpqEv_mid := fun i h1 h2 => by
      rw [getEventAt_append_of_lt tr0 _ (by rw [hr.len_eq]; omega)]
      exact ⟨(hr.pqEv_mid i h1 h2).1, fun ev' hev' => by
        rw [getEventAt_append_of_lt trN _ (by omega)] at hev'; exact (hr.pqEv_mid i h1 h2).2 ev' hev'⟩)
    (hpqEv_ge := fun i hi => by
      rw [getEventAt_eq_map, getEventAt_eq_map]
      exact at?_map_append_lockstep hr.len_eq _ _ DY.ProtocolEvent.ExecEntryT.ev (projPQXDHEvent cfg) rfl
        (fun _ => by have := hr.pqEv_ge i hi; rwa [getEventAt_eq_map, getEventAt_eq_map] at this))
    (hpqEv_safe := fun i ev' hev' hrange => by
      rw [getEventAt_eq_map] at hev'
      exact pqxdhEventSafe_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _) <|
        (at?_map_append_cases hev').elim (fun ⟨_, h'⟩ => hr.pqEv_safe i ev' (by rw [getEventAt_eq_map]; exact h') hrange)
          (fun ⟨_, h'⟩ => h' ▸ hev))
    (hidReg_eq := fun i p ik vk hon h => by
      rw [getEventAt_eq_map] at h
      exact (at?_map_append_cases h).elim
        (fun ⟨_, h'⟩ => hr.idReg_eq i p ik vk hon (by rw [getEventAt_eq_map]; exact h'))
        (fun ⟨_, h'⟩ => absurd h'.symm (hNoId p ik vk hon)))
    (hbobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
      rw [getEventAt_eq_map] at h
      exact (at?_map_append_cases h).elim
        (fun ⟨_, h'⟩ => hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys (by rw [getEventAt_eq_map]; exact h'))
        (fun ⟨_, h'⟩ => hBobLr b a ikB ikA spk pqpk opk ek ct keys h'.symm))

theorem traceRel_append_cEv {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {ev : ComposedEvent} (hev : ComposedEventSafe cfg trN tr0 ev) :
    TraceRel cfg (trN.append (CEvE ev)) (tr0.append (CEvE (projComposedEvent cfg ev))) :=
  traceRel_append_gen hr (CEvE ev) (CEvE (projComposedEvent cfg ev))
    (hbase_fwd := fun b hb => projKnowsInv_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _)
      (hr.base_knows_fwd b ((baseAttackerKnows_append_cEv trN ev b).mp hb)))
    (hnet_bwd := fun b hb => traceRel_net_bwd_mono hr (CEvE ev) ((baseAttackerKnows_append_cEv tr0 _ b).mp hb))
    (hcEv_eq := fun i => by
      rw [getEventAt_eq_map, getEventAt_eq_map]
      exact at?_map_append_lockstep hr.len_eq _ _ DY.ProtocolEvent.ExecEntryT.ev (projComposedEvent cfg) rfl
        (fun _ => by have := hr.cEv_eq i; rwa [getEventAt_eq_map, getEventAt_eq_map] at this))
    (hcEv_safe := fun i e he => by
      rw [getEventAt_eq_map] at he
      exact composedEventSafe_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _) <|
        (at?_map_append_cases he).elim (fun ⟨_, h'⟩ => hr.cEv_safe i e (by rw [getEventAt_eq_map]; exact h'))
          (fun ⟨_, h'⟩ => h' ▸ hev))

theorem traceRel_append_trSt {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (me : Participant) {st : TRState} (hst : TRStateSafe cfg trN tr0 st) :
    TraceRel cfg (trN.append (TRStE me st)) (tr0.append (TRStE me (projTRState cfg st))) :=
  traceRel_append_gen hr (TRStE me st) (TRStE me (projTRState cfg st))
    (hbase_fwd := fun b hb => projKnowsInv_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _)
      (hr.base_knows_fwd b ((baseAttackerKnows_append_trSt trN me st b).mp hb)))
    (hnet_bwd := fun b hb => traceRel_net_bwd_mono hr (TRStE me st) ((baseAttackerKnows_append_trSt tr0 me _ b).mp hb))
    (htrSt_eq := fun i => at?_map_append_lockstep hr.len_eq (TRStE me st) (TRStE me (projTRState cfg st))
      DY.PersistentGlobalState.State.ExecEntryT.st
      (fun ls : DY.PersistentLocalState.LocalState TRState => { ls with state := projTRState cfg ls.state })
      rfl (fun _ => hr.trSt_eq i))
    (htrSt_safe := fun i ls hls => trStateSafe_mono cfg (DY.Trace.append_le trN _) (DY.Trace.append_le tr0 _) <|
      (at?_map_append_cases hls).elim (fun ⟨_, h'⟩ => hr.trSt_safe i ls h') (fun ⟨_, h'⟩ => h' ▸ hst))

/-! ## 4. Padding Network Prefix (`padNetSteps`) and Initial `traceRel_setup` -/

@[expose] noncomputable def padNetMsgs (cfg : ProjCfg) : List DY.Bytes :=
  (if cfg.w.withOpk then [litOf [], litOf [], litOf [], litOf [], cfg.tOtB, cfg.tSigOtB] else []) ++
  [litOf [], litOf [], litOf [], litOf [], cfg.tSpkA, cfg.tSigSpkA,
   litOf [], litOf [], litOf [], litOf [], cfg.tPqA, cfg.tSigPqA]

/-- `12` (`withOpk = false`) or `18` (`withOpk = true`) invisible `.network` steps appended to
`setupTrace r0` so its length matches `setupTraceN ks` with projected extra setup public messages. -/
@[expose] noncomputable def padNetSteps (cfg : ProjCfg) : List Step :=
  (padNetMsgs cfg).map .network

theorem padNetSteps_invisible (cfg : ProjCfg) : ∀ s ∈ padNetSteps cfg, s.cls = .invisible := by
  intro s hs; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl

theorem padNetSteps_stateLoad?_none (cfg : ProjCfg) : ∀ s ∈ padNetSteps cfg, s.stateLoad? = none := by
  intro s hs; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl

theorem step_network_preCond (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).PreCond tr = msg.AttackerKnows tr :=
  stepIn_preCond_eq DY.Network.reachability msg tr

theorem step_network_next (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (NetE msg) := by
  unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Network.reachability msg tr]
  dsimp only [DY.Network.reachability]
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]

theorem step_network_ok (msg : DY.Bytes) (tr : ExecTrace) : (Step.network msg).ok tr = true := by
  unfold Step.ok Step.toInput; rw [stepIn_ok_eq DY.Network.reachability msg tr]
  dsimp only [DY.Network.reachability]
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]; rfl

private theorem pureLitConcat_attackerKnows (tr : ExecTrace) {t : DY.Bytes} (h : PureLitConcat t) :
    t.AttackerKnows tr := by
  induction h with
  | lit b =>
    refine DY.Bytes.AttackerKnows.prove DY.Literal.literalToBytes.attackerKnowledge _ tr ?_
    rw [DY.Literal.literalToBytes.attackerKnowledge_pred]; exact ⟨b, rfl⟩
  | concat _ _ ihl ihr => exact DY.Concat.attacker_knows_concat _ _ tr ihl ihr

private theorem pureLitConcat_tagSetup (M k : Nat) (v : HwBytes) :
    PureLitConcat (tagTerm M (ProjCfg.setupPayload k) v) :=
  .concat (pureLitConcat_litOf v) (.concat (pureLitConcat_zeroPad M) (pureLitConcat_setupPayload k))

private theorem padNetMsgs_pure (cfg : ProjCfg) {m : DY.Bytes} (hm : m ∈ padNetMsgs cfg) :
    PureLitConcat m := by
  unfold padNetMsgs at hm
  cases hw : cfg.w.withOpk <;> simp only [hw, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact pureLitConcat_litOf _ | exact pureLitConcat_tagSetup _ _ _
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact pureLitConcat_litOf _ | exact pureLitConcat_tagSetup _ _ _

theorem stepsWF_padNetSteps (cfg : ProjCfg) (tr : ExecTrace) :
    DY.Libsignal.Composed.Refinement.StepsWF (padNetSteps cfg) tr := by
  suffices ∀ (ms : List DY.Bytes) (t : ExecTrace), (∀ m ∈ ms, PureLitConcat m) →
      DY.Libsignal.Composed.Refinement.StepsWF (ms.map .network) t from
    this (padNetMsgs cfg) tr fun _ => padNetMsgs_pure cfg
  intro ms; induction ms with
  | nil => intro _ _; trivial
  | cons m ms ih =>
    intro t hms
    refine ⟨by rw [step_network_preCond]; exact pureLitConcat_attackerKnows t (hms m List.mem_cons_self),
      trivial, by rw [step_network_next]; exact ih _ fun q hq => hms q (List.mem_cons_of_mem _ hq)⟩

open scoped Classical in
private theorem projTerm_sign' (cfg : ProjCfg) (sk nonce msg : DY.Bytes) :
    projTerm cfg (DY.Signature.sign sk nonce msg) =
      if DY.Signature.sign sk nonce msg = cfg.extraSigSpkA then cfg.tSigSpkA
      else if DY.Signature.sign sk nonce msg = cfg.extraSigPqA then cfg.tSigPqA
      else if cfg.w.withOpk = true ∧ DY.Signature.sign sk nonce msg = ProjCfg.extraSigOtB then cfg.tSigOtB
      else if isFillSign cfg nonce then
        tagTerm cfg.M (ProjCfg.fillPayload (DY.Signature.sign sk nonce msg))
          (cfg.SN.sign (DY.Libsignal.Composed.Refinement.gamma cfg.interp cfg.SN cfg.gN sk)
            (DY.Libsignal.Composed.Refinement.gamma cfg.interp cfg.SN cfg.gN nonce)
            (DY.Libsignal.Composed.Refinement.gamma cfg.interp cfg.SN cfg.gN msg))
      else DY.Signature.sign (projTerm cfg sk) (projTerm cfg nonce) (projTerm cfg msg) :=
  projTerm_sign cfg ⟨sk, nonce, msg⟩

private theorem projTerm_id_base_dhPk (cfg : ProjCfg) {ts : Nat} (hne : ts ≠ cfg.baseA) :
    projTerm cfg (DY.DiffieHellman.dhPk (randTerm ts 32)) = DY.DiffieHellman.dhPk (randTerm ts 32) := by
  rw [projTerm_dhPk]; simp only [randTerm_ne_of_ts_ne hne, ↓reduceIte, projTerm_randTerm]

private theorem sign_ne_of_nonce_ne {sk₁ n₁ m₁ sk₂ n₂ m₂ : DY.Bytes} (h : n₁ ≠ n₂) :
    DY.Signature.sign sk₁ n₁ m₁ ≠ DY.Signature.sign sk₂ n₂ m₂ :=
  fun he => h (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp he))

private theorem projTerm_id_bobSig (cfg : ProjCfg) {ts : Nat} {msg : DY.Bytes}
    (hts : ts ≠ cfg.baseA + 1 ∧ ts ≠ cfg.baseA + 7 ∧ ts ≠ 27)
    (hnf : ¬ isFillSign cfg (randTerm ts 64)) (hmsg : projTerm cfg msg = msg) :
    projTerm cfg (DY.Signature.sign (randTerm 5 32) (randTerm ts 64) msg) =
      DY.Signature.sign (randTerm 5 32) (randTerm ts 64) msg := by
  have h1 : DY.Signature.sign (randTerm 5 32) (randTerm ts 64) msg ≠ cfg.extraSigSpkA :=
    sign_ne_of_nonce_ne (randTerm_ne_of_ts_ne hts.1)
  have h2 : DY.Signature.sign (randTerm 5 32) (randTerm ts 64) msg ≠ cfg.extraSigPqA :=
    sign_ne_of_nonce_ne (randTerm_ne_of_ts_ne hts.2.1)
  have h3 : ¬ (cfg.w.withOpk = true ∧ DY.Signature.sign (randTerm 5 32) (randTerm ts 64) msg = ProjCfg.extraSigOtB) :=
    fun ⟨_, h⟩ => sign_ne_of_nonce_ne (randTerm_ne_of_ts_ne hts.2.2) h
  rw [projTerm_sign']; simp only [h1, h2, h3, hnf, ↓reduceIte, projTerm_randTerm, hmsg]

private theorem projTerm_extra_eqs (cfg : ProjCfg) :
    projTerm cfg cfg.extraPubSpkA = cfg.tSpkA ∧ projTerm cfg cfg.extraSigSpkA = cfg.tSigSpkA ∧
    projTerm cfg cfg.extraPubPqA = cfg.tPqA ∧ projTerm cfg cfg.extraSigPqA = cfg.tSigPqA ∧
    (cfg.w.withOpk = true →
      projTerm cfg ProjCfg.extraPubOtB = cfg.tOtB ∧ projTerm cfg ProjCfg.extraSigOtB = cfg.tSigOtB) := by
  have hnePq : cfg.extraSigPqA ≠ cfg.extraSigSpkA := sign_ne_of_nonce_ne (randTerm_ne_of_ts_ne (by omega))
  refine ⟨by unfold ProjCfg.extraPubSpkA; rw [projTerm_dhPk]; simp,
    by unfold ProjCfg.extraSigSpkA; rw [projTerm_sign']; simp [ProjCfg.extraSigSpkA],
    by unfold ProjCfg.extraPubPqA; rw [projTerm_kemPk]; simp,
    by unfold ProjCfg.extraSigPqA; rw [projTerm_sign']
       change (if cfg.extraSigPqA = cfg.extraSigSpkA then _ else if cfg.extraSigPqA = cfg.extraSigPqA then _ else _) = _
       simp [hnePq],
    fun hw => ?_⟩
  have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
  have h1 : ProjCfg.extraSigOtB ≠ cfg.extraSigSpkA := sign_ne_of_nonce_ne (randTerm_ne_of_ts_ne (by omega))
  have h2 : ProjCfg.extraSigOtB ≠ cfg.extraSigPqA := sign_ne_of_nonce_ne (randTerm_ne_of_ts_ne (by omega))
  refine ⟨by unfold ProjCfg.extraPubOtB; rw [projTerm_kemPk]; simp [randTerm_ne_of_ts_ne (by omega : 26 ≠ cfg.baseA + 6), hw], ?_⟩
  unfold ProjCfg.extraSigOtB; rw [projTerm_sign']
  change (if ProjCfg.extraSigOtB = cfg.extraSigSpkA then _ else if ProjCfg.extraSigOtB = cfg.extraSigPqA then _
    else if cfg.w.withOpk = true ∧ ProjCfg.extraSigOtB = ProjCfg.extraSigOtB then _ else _) = _
  simp [h1, h2, hw]

private theorem setupBase_term_inv (cfg : ProjCfg) {trN tr0 : ExecTrace} (hM : 4 ≤ cfg.M) {m : DY.Bytes}
    (hcases :
      m = DY.DiffieHellman.dhPk (randTerm 0 32) ∨ m = DY.Signature.vk (randTerm 0 32) ∨
      m = DY.DiffieHellman.dhPk (randTerm 5 32) ∨ m = DY.Signature.vk (randTerm 5 32) ∨
      m = DY.DiffieHellman.dhPk (randTerm 10 32) ∨ m = ProjCfg.bobSpkSigTerm ∨
      m = DY.PQKem.kemPk (randTerm 16 64) ∨ m = ProjCfg.bobLrPqSigTerm ∨
      (cfg.w.withOpk = true ∧ m = DY.DiffieHellman.dhPk (randTerm 22 32))) :
    projTerm cfg m = m ∧ TermSafe cfg trN tr0 m ∧ termDepth m ≤ cfg.M := by
  have hba := baseA_ge_22 cfg
  have hvk : ∀ {s}, SafeTerm cfg s → FillAllowed cfg (·.AttackerKnows trN) s →
      TermSafe cfg trN tr0 (DY.Signature.vk s) := fun hs hf =>
    ⟨(safeTerm_vk cfg _).mpr hs, (noIkB_vk _).mpr trivial, (fillAllowed_vk cfg _ _).mpr hf, (encapKnown_vk cfg tr0 _).mpr trivial⟩
  have hfr : ∀ ts n, FillAllowed cfg (·.AttackerKnows trN) (randTerm ts n) :=
    fun ts n => (fillAllowed_rand cfg _ ⟨ts, n⟩).mpr trivial
  have hdr : ∀ ts n, termDepth (randTerm ts n) = 1 := fun ts n => termDepth_rand ⟨ts, n⟩
  have hdl : ∀ b, termDepth (DY.Literal.literalToBytes b) = 1 := fun b => termDepth_lit ⟨b⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hw, rfl⟩
  · exact ⟨projTerm_id_base_dhPk cfg (by omega), termSafe_dhPk cfg (termSafe_randTerm_0 cfg trN tr0).1 (hfr 0 32),
      by rw [termDepth_dhPk, hdr]; omega⟩
  · exact ⟨by rw [projTerm_vk, projTerm_randTerm], hvk (termSafe_randTerm_0 cfg trN tr0).1 (hfr 0 32),
      by rw [termDepth_vk, hdr]; omega⟩
  · exact ⟨projTerm_id_base_dhPk cfg (by omega), termSafe_dhPk cfg (safeTerm_randTerm_5 cfg) (hfr 5 32),
      by rw [termDepth_dhPk, hdr]; omega⟩
  · exact ⟨by rw [projTerm_vk, projTerm_randTerm], hvk (safeTerm_randTerm_5 cfg) (hfr 5 32),
      by rw [termDepth_vk, hdr]; omega⟩
  · exact ⟨projTerm_id_base_dhPk cfg (by omega), termSafe_dhPk cfg (termSafe_randTerm_10 cfg trN tr0).1 (hfr 10 32),
      by rw [termDepth_dhPk, hdr]; omega⟩
  · refine ⟨projTerm_id_bobSig cfg ⟨by omega, by omega, by omega⟩ (fun h => h.1 rfl) (by
        unfold encodeEC DY.Libsignal.TripleRatchet.litByte
        rw [projTerm_concat, projTerm_literalToBytes, projTerm_id_base_dhPk cfg (by omega)]),
      ⟨(safeTerm_sign cfg _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), (noIkB_sign _).mpr trivial,
       (fillAllowed_sign cfg _ _).mpr ⟨fun hf => False.elim (hf.1 rfl), hfr 5 32, hfr 11 64,
         (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _, (fillAllowed_dhPk cfg _ _).mpr (hfr 10 32)⟩⟩,
       (encapKnown_sign cfg tr0 _).mpr trivial⟩, ?_⟩
    unfold ProjCfg.bobSpkSigTerm encodeEC DY.Libsignal.TripleRatchet.litByte
    change termDepth ({ sk := _, nonce := _, msg := _ } : DY.Signature.Sign.SubF DY.Bytes).pack ≤ cfg.M
    rw [termDepth_sign, hdr, hdr, termDepth_concat, hdl, termDepth_dhPk, hdr]; omega
  · exact ⟨(projTerm_kemPk_eq_bob_iff cfg _).mpr rfl,
      ⟨(safeTerm_kemPk cfg _).mpr (Or.inl rfl), (noIkB_kemPk _).mpr trivial,
       (fillAllowed_kemPk cfg _ _).mpr ⟨fun hf => False.elim (hf.1 rfl), hfr 16 64⟩, (encapKnown_kemPk cfg tr0 _).mpr trivial⟩,
      by rw [termDepth_kemPk, hdr]; omega⟩
  · refine ⟨projTerm_id_bobSig cfg ⟨by omega, by omega, by omega⟩ (fun h => h.2.1 rfl) (by
        unfold encodeKEM DY.Libsignal.TripleRatchet.litByte
        rw [projTerm_concat, projTerm_literalToBytes, (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl]),
      ⟨(safeTerm_sign cfg _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), (noIkB_sign _).mpr trivial,
       (fillAllowed_sign cfg _ _).mpr ⟨fun hf => False.elim (hf.2.1 rfl), hfr 5 32, hfr 17 64,
         (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _,
           (fillAllowed_kemPk cfg _ _).mpr ⟨fun hf => False.elim (hf.1 rfl), hfr 16 64⟩⟩⟩,
       (encapKnown_sign cfg tr0 _).mpr trivial⟩, ?_⟩
    unfold ProjCfg.bobLrPqSigTerm encodeKEM DY.Libsignal.TripleRatchet.litByte
    change termDepth ({ sk := _, nonce := _, msg := _ } : DY.Signature.Sign.SubF DY.Bytes).pack ≤ cfg.M
    rw [termDepth_sign, hdr, hdr, termDepth_concat, hdl, termDepth_kemPk, hdr]; omega
  · have hba32 : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
    exact ⟨projTerm_id_base_dhPk cfg (by omega), termSafe_dhPk cfg (termSafe_randTerm_22 cfg trN tr0 hw).1 (hfr 22 32),
      by rw [termDepth_dhPk, hdr]; omega⟩

private theorem setupExtra_term_inv (cfg : ProjCfg) {trN tr0 : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {m : DY.Bytes}
    (hcases :
      m = cfg.extraPubSpkA ∨ m = cfg.extraSigSpkA ∨ m = cfg.extraPubPqA ∨ m = cfg.extraSigPqA ∨
      (cfg.w.withOpk = true ∧ m = ProjCfg.extraPubOtB) ∨ (cfg.w.withOpk = true ∧ m = ProjCfg.extraSigOtB)) :
    SafeTerm cfg m ∧ NoIkBInUnwrap m ∧ FillAllowed cfg (·.AttackerKnows trN) m ∧
    EncapKnown cfg tr0 m ∧ PureLitConcat (projTerm cfg m) := by
  have hfr : ∀ ts n, FillAllowed cfg (·.AttackerKnows trN) (randTerm ts n) :=
    fun ts n => (fillAllowed_rand cfg _ ⟨ts, n⟩).mpr trivial
  have he := projTerm_extra_eqs cfg
  rcases hcases with rfl | rfl | rfl | rfl | ⟨hw, rfl⟩ | ⟨hw, rfl⟩
  · exact ⟨(safeTerm_dhPk cfg _).mpr (Or.inl rfl), (noIkB_dhPk _).mpr trivial,
      (fillAllowed_dhPk cfg _ _).mpr (hfr cfg.baseA 32), (encapKnown_dhPk cfg tr0 _).mpr trivial,
      by rw [he.1]; exact pureLitConcat_tagSetup cfg.M 0 _⟩
  · exact ⟨(safeTerm_sign cfg _).mpr (Or.inl rfl), (noIkB_sign _).mpr trivial,
      (fillAllowed_sign cfg _ _).mpr ⟨fun _ => hExtra.2.1, hfr 0 32, hfr (cfg.baseA + 1) 64,
        (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _, (fillAllowed_dhPk cfg _ _).mpr (hfr cfg.baseA 32)⟩⟩,
      (encapKnown_sign cfg tr0 _).mpr trivial, by rw [he.2.1]; exact pureLitConcat_tagSetup cfg.M 1 _⟩
  · exact ⟨(safeTerm_kemPk cfg _).mpr (Or.inr (Or.inl rfl)), (noIkB_kemPk _).mpr trivial,
      (fillAllowed_kemPk cfg _ _).mpr ⟨fun _ => hExtra.2.2.1, hfr (cfg.baseA + 6) 64⟩,
      (encapKnown_kemPk cfg tr0 _).mpr trivial, by rw [he.2.2.1]; exact pureLitConcat_tagSetup cfg.M 2 _⟩
  · exact ⟨(safeTerm_sign cfg _).mpr (Or.inr (Or.inl rfl)), (noIkB_sign _).mpr trivial,
      (fillAllowed_sign cfg _ _).mpr ⟨fun _ => hExtra.2.2.2.1, hfr 0 32, hfr (cfg.baseA + 7) 64,
        (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _,
          (fillAllowed_kemPk cfg _ _).mpr ⟨fun _ => hExtra.2.2.1, hfr (cfg.baseA + 6) 64⟩⟩⟩,
      (encapKnown_sign cfg tr0 _).mpr trivial, by rw [he.2.2.2.1]; exact pureLitConcat_tagSetup cfg.M 3 _⟩
  · exact ⟨(safeTerm_kemPk cfg _).mpr (Or.inr (Or.inr (Or.inl ⟨hw, rfl⟩))), (noIkB_kemPk _).mpr trivial,
      (fillAllowed_kemPk cfg _ _).mpr ⟨fun _ => (hExtra.2.2.2.2 hw).1, hfr 26 64⟩,
      (encapKnown_kemPk cfg tr0 _).mpr trivial, by rw [(he.2.2.2.2 hw).1]; exact pureLitConcat_tagSetup cfg.M 4 _⟩
  · exact ⟨(safeTerm_sign cfg _).mpr (Or.inr (Or.inr (Or.inl ⟨hw, rfl⟩))), (noIkB_sign _).mpr trivial,
      (fillAllowed_sign cfg _ _).mpr ⟨fun _ => (hExtra.2.2.2.2 hw).2, hfr 5 32, hfr 27 64,
        (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _,
          (fillAllowed_kemPk cfg _ _).mpr ⟨fun _ => (hExtra.2.2.2.2 hw).1, hfr 26 64⟩⟩⟩,
      (encapKnown_sign cfg tr0 _).mpr trivial, by rw [(he.2.2.2.2 hw).2]; exact pureLitConcat_tagSetup cfg.M 5 _⟩

private theorem runSteps_network_list (ms : List DY.Bytes) (tr : ExecTrace) :
    runSteps (ms.map .network) tr = ms.foldl (fun t m => t.append (NetE m)) tr := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons, runSteps, step_network_next, List.foldl_cons]; exact ih _

private theorem foldl_net_length (ms : List DY.Bytes) (tr : ExecTrace) :
    (ms.foldl (fun t m => t.append (NetE m)) tr).length = tr.length + ms.length := by
  induction ms generalizing tr with
  | nil => simp
  | cons m ms ih => simp only [List.foldl_cons, List.length_cons]; rw [ih, append_length]; omega

private theorem foldl_net_le (ms : List DY.Bytes) (tr : ExecTrace) :
    tr ≤ ms.foldl (fun t m => t.append (NetE m)) tr := by
  induction ms generalizing tr with
  | nil => exact DY.Trace.le_refl tr
  | cons m ms ih => exact DY.Trace.le_trans tr (tr.append (NetE m)) _ (DY.Trace.append_le tr _) (ih _)

private theorem foldl_net_at?_lt {E : Type} [ExecTraceTypes.Has E]
    (ms : List DY.Bytes) (tr : ExecTrace) {i : Nat} (hi : i < tr.length) :
    ((ms.foldl (fun t m => t.append (NetE m)) tr).at? i : Option E) = (tr.at? i : Option E) := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldl_cons]; rw [ih _ (by rw [append_length]; omega), at?_append_of_lt tr _ hi]

private theorem foldl_net_getMessageSentAt_ge (ms : List DY.Bytes) (tr : ExecTrace) (k : Nat) :
    (ms.foldl (fun t m => t.append (NetE m)) tr).getMessageSentAt (tr.length + k) = ms[k]? := by
  induction ms generalizing tr k with
  | nil =>
    rw [List.foldl_nil, List.getElem?_nil, DY.Trace.getMessageSentAt_eq_1]
    simp [DY.Trace.at?, show ¬ (tr.length + k < tr.length) by omega]
  | cons m ms ih =>
    simp only [List.foldl_cons]
    cases k with
    | zero =>
      rw [Nat.add_zero, List.getElem?_cons_zero, DY.Trace.getMessageSentAt_eq_1,
        foldl_net_at?_lt ms _ (by rw [append_length]; omega), at?_append_eq]
    | succ k' =>
      rw [show tr.length + (k' + 1) = (tr.append (NetE m)).length + k' by rw [append_length]; omega, ih]; rfl

private theorem foldl_net_at?_nonNet {E : Type} [ExecTraceTypes.Has E]
    (hnone : ∀ m : DY.Bytes,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (NetE m) : ExecTrace.Entry) : Option E) = none)
    (ms : List DY.Bytes) (tr : ExecTrace) (i : Nat) :
    ((ms.foldl (fun t m => t.append (NetE m)) tr).at? i : Option E) = (tr.at? i : Option E) := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons]; rw [ih, at?_append_other_same tr (NetE m) (hnone m)]

private theorem foldl_net_baseAttackerKnows (ms : List DY.Bytes) (tr : ExecTrace) (b : DY.Bytes) :
    (ms.foldl (fun t m => t.append (NetE m)) tr).BaseAttackerKnows b ↔ b ∈ ms ∨ tr.BaseAttackerKnows b := by
  induction ms generalizing tr with
  | nil => simp
  | cons m ms ih => simp only [List.foldl_cons, List.mem_cons]; rw [ih, baseAttackerKnows_append_net]; tauto

local macro "peel_pq_st" h:ident : tactic =>
  `(tactic| repeat' (first
    | rw [getLocalStateAt_append_other (S := PQXDHState) _ (NetE _) rfl] at $h:ident
    | rw [getLocalStateAt_append_other (S := PQXDHState) _ (RndE _) rfl] at $h:ident
    | rw [getLocalStateAt_append_other (S := PQXDHState) _ (EvE _) rfl] at $h:ident))
local macro "peel_pq_ev" h:ident : tactic =>
  `(tactic| repeat' (first
    | rw [getEventAt_append_other (Ev := PQXDHEvent) _ (NetE _) rfl] at $h:ident
    | rw [getEventAt_append_other (Ev := PQXDHEvent) _ (RndE _) rfl] at $h:ident
    | rw [getEventAt_append_other (Ev := PQXDHEvent) _ (StE _ _) rfl] at $h:ident))
local macro "peel_net" h:ident : tactic =>
  `(tactic| repeat' (first
    | rw [getMessageSentAt_append_other _ (RndE _) rfl] at $h:ident
    | rw [getMessageSentAt_append_other _ (EvE _) rfl] at $h:ident
    | rw [getMessageSentAt_append_other _ (StE _ _) rfl] at $h:ident))

private theorem getLocalStateAt_pq_append_st_cases {tr : ExecTrace} {p : Participant}
    {st : PQXDHState} {i : Nat} {ls : DY.PersistentLocalState.LocalState PQXDHState}
    (h : DY.ExecTrace.getLocalStateAt PQXDHState (tr.append (StE p st)) i = some ls) :
    (i < tr.length ∧ tr.getLocalStateAt PQXDHState i = some ls) ∨ (i = tr.length ∧ ls = ⟨p, st⟩) :=
  at?_map_append_cases h

private theorem getEventAt_pq_append_ev_cases {tr : ExecTrace} {ev₀ ev : PQXDHEvent} {i : Nat}
    (h : (tr.append (EvE ev₀)).getEventAt PQXDHEvent i = some ev) :
    (i < tr.length ∧ tr.getEventAt PQXDHEvent i = some ev) ∨ (i = tr.length ∧ ev = ev₀) := by
  rw [getEventAt_eq_map] at h; simpa only [getEventAt_eq_map] using at?_map_append_cases h

private theorem getMessageSentAt_append_net_cases {tr : ExecTrace} {m₀ m : DY.Bytes} {i : Nat}
    (h : (tr.append (NetE m₀)).getMessageSentAt i = some m) :
    (i < tr.length ∧ tr.getMessageSentAt i = some m) ∨ (i = tr.length ∧ m = m₀) := by
  rw [getMessageSentAt_eq_map] at h; simpa only [getMessageSentAt_eq_map] using at?_map_append_cases h

private def setupMidTrace (cfg : ProjCfg) : ExecTrace :=
  if cfg.w.withOpk then appendGenPq (setupTr5 cfg.ks.alice cfg.ks.bob) cfg.ks.bob (randTerm 5 32)
  else setupTr4 cfg.ks.alice cfg.ks.bob

private theorem setupTraceNExplicit_eq_mid (cfg : ProjCfg) :
    setupTraceNExplicit cfg.ks.alice cfg.ks.bob cfg.w.withOpk =
      appendGenPq (appendGenSpk (setupMidTrace cfg) cfg.ks.alice (randTerm 0 32)) cfg.ks.alice (randTerm 0 32) := by
  unfold setupTraceNExplicit setupMidTrace; cases cfg.w.withOpk <;> rfl

private theorem setupMidTrace_length (cfg : ProjCfg) : (setupMidTrace cfg).length = cfg.baseA := by
  unfold setupMidTrace ProjCfg.baseA
  cases cfg.w.withOpk <;> simp [appendGenPq_len, setupTr4_length, setupTr5_length]

private theorem setupTr4_pqSt_cases {a b : Participant} {i : Nat}
    {ls : DY.PersistentLocalState.LocalState PQXDHState}
    (h : (setupTr4 a b).getLocalStateAt PQXDHState i = some ls) :
    (i = 4 ∧ ls = ⟨a, { kind := .identity, sk := randTerm 0 32 }⟩) ∨
    (i = 9 ∧ ls = ⟨b, { kind := .identity, sk := randTerm 5 32 }⟩) ∨
    (i = 13 ∧ ls = ⟨b, { kind := .signedPrekey, sk := randTerm 10 32 }⟩) ∨
    (i = 19 ∧ ls = ⟨b, { kind := .pqPrekey, sk := randTerm 16 64 }⟩) := by
  unfold setupTr4 at h; peel_pq_st h
  rcases getLocalStateAt_pq_append_st_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
  · peel_pq_st h; unfold Symbolic.Swarm.CREF.TR.setupTr3 at h; peel_pq_st h
    rcases getLocalStateAt_pq_append_st_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
    · peel_pq_st h; unfold Symbolic.Swarm.CREF.TR.setupTr2 at h
      rcases getLocalStateAt_pq_append_st_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
      · peel_pq_st h; unfold Symbolic.Swarm.CREF.TR.setupTr1 at h
        rcases getLocalStateAt_pq_append_st_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
        · peel_pq_st h; simp [DY.ExecTrace.getLocalStateAt, DY.Trace.at?, DY.Trace.length_eq_1] at h
        · exact Or.inl ⟨by simp only [append_length, DY.Trace.length_eq_1] at hi; omega, rfl⟩
      · exact Or.inr (Or.inl ⟨by simp only [Symbolic.Swarm.CREF.TR.setupTr1, append_length, DY.Trace.length_eq_1] at hi; omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp only [Symbolic.Swarm.CREF.TR.setupTr2_length, append_length] at hi; omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp only [Symbolic.Swarm.CREF.TR.setupTr3, Symbolic.Swarm.CREF.TR.setupTr2_length, append_length] at hi; omega, rfl⟩))

private theorem setupTr4_pqEv_cases {a b : Participant} {i : Nat} {ev : PQXDHEvent}
    (h : (setupTr4 a b).getEventAt PQXDHEvent i = some ev) :
    (i = 1 ∧ ev = .IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32)) (DY.Signature.vk (randTerm 0 32)) true) ∨
    (i = 6 ∧ ev = .IdentityRegistered b (DY.DiffieHellman.dhPk (randTerm 5 32)) (DY.Signature.vk (randTerm 5 32)) true) ∨
    (i = 12 ∧ ev = .SignedPrekeyPublished b (DY.DiffieHellman.dhPk (randTerm 10 32))) ∨
    (i = 18 ∧ ev = .PQPrekeyPublished b (DY.PQKem.kemPk (randTerm 16 64))) := by
  unfold setupTr4 at h; peel_pq_ev h
  rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
  · peel_pq_ev h; unfold Symbolic.Swarm.CREF.TR.setupTr3 at h; peel_pq_ev h
    rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
    · peel_pq_ev h; unfold Symbolic.Swarm.CREF.TR.setupTr2 at h; peel_pq_ev h
      rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
      · peel_pq_ev h; unfold Symbolic.Swarm.CREF.TR.setupTr1 at h; peel_pq_ev h
        rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
        · peel_pq_ev h; simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, DY.Trace.length_eq_1] at h
        · exact Or.inl ⟨by simp only [append_length, DY.Trace.length_eq_1] at hi; omega, rfl⟩
      · exact Or.inr (Or.inl ⟨by simp only [Symbolic.Swarm.CREF.TR.setupTr1, append_length, DY.Trace.length_eq_1] at hi; omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp only [Symbolic.Swarm.CREF.TR.setupTr2_length, append_length] at hi; omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp only [Symbolic.Swarm.CREF.TR.setupTr3, Symbolic.Swarm.CREF.TR.setupTr2_length, append_length] at hi; omega, rfl⟩))

private theorem setupTraceNExplicit_extra_known (cfg : ProjCfg) :
    ExtraSetupKnown cfg (setupTraceNExplicit cfg.ks.alice cfg.ks.bob cfg.w.withOpk) := by
  set trN := setupTraceNExplicit cfg.ks.alice cfg.ks.bob cfg.w.withOpk
  have htrN_knows_mid : ∀ x, trN.BaseAttackerKnows x ↔
      x = cfg.extraPubPqA ∨ x = cfg.extraSigPqA ∨ x = cfg.extraPubSpkA ∨ x = cfg.extraSigSpkA ∨
      (setupMidTrace cfg).BaseAttackerKnows x := fun x => by
    rw [show trN = _ from setupTraceNExplicit_eq_mid cfg, baseAttackerKnows_appendGenPq,
      baseAttackerKnows_appendGenSpk, appendGenSpk_len, setupMidTrace_length, Nat.add_assoc]; rfl
  have hm : ∀ x, trN.BaseAttackerKnows x → x.AttackerKnows trN :=
    fun x hx => DY.Bytes.AttackerKnows.prove_from_base x trN hx
  refine ⟨hm _ ((htrN_knows_mid _).mpr (by tauto)), hm _ ((htrN_knows_mid _).mpr (by tauto)),
    hm _ ((htrN_knows_mid _).mpr (by tauto)), hm _ ((htrN_knows_mid _).mpr (by tauto)), fun hw => ?_⟩
  have hmid : ∀ x, (setupMidTrace cfg).BaseAttackerKnows x → x.AttackerKnows trN :=
    fun x hx => hm x ((htrN_knows_mid x).mpr (by tauto))
  unfold setupMidTrace at hmid; simp only [hw, ↓reduceIte] at hmid
  exact ⟨hmid _ (by rw [baseAttackerKnows_appendGenPq, setupTr5_length]; exact Or.inl rfl),
         hmid _ (by rw [baseAttackerKnows_appendGenPq, setupTr5_length]; exact Or.inr (Or.inl rfl))⟩

private theorem setupTraceNExplicit_pqEv_mid_cases (cfg : ProjCfg) (i : Nat) (ev : PQXDHEvent)
    (h1 : baseLen cfg.w.withOpk ≤ i)
    (hev : (setupTraceNExplicit cfg.ks.alice cfg.ks.bob cfg.w.withOpk).getEventAt PQXDHEvent i = some ev) :
    (∃ p k, ev = .SignedPrekeyPublished p k) ∨ (∃ p k, ev = .PQPrekeyPublished p k) := by
  rw [setupTraceNExplicit_eq_mid cfg] at hev; unfold appendGenPq appendGenSpk at hev; peel_pq_ev hev
  rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
  · peel_pq_ev hev
    rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
    · peel_pq_ev hev; unfold setupMidTrace at hev
      cases hw : cfg.w.withOpk <;> simp only [hw, baseLen, Bool.false_eq_true, ↓reduceIte] at h1 hev
      · rcases setupTr4_pqEv_cases hev with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · unfold appendGenPq at hev; peel_pq_ev hev
        rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
        · peel_pq_ev hev; unfold setupTr5 at hev; peel_pq_ev hev
          rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨hi, _⟩
          · peel_pq_ev hev; rcases setupTr4_pqEv_cases hev with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          · simp only [append_length, setupTr4_length] at hi; omega
        · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩

private theorem setupTraceNExplicit_pqSt_cases (cfg : ProjCfg) (i : Nat)
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hls : (setupTraceNExplicit cfg.ks.alice cfg.ks.bob cfg.w.withOpk).getLocalStateAt PQXDHState i = some ls) :
    (i = 4 ∧ ls = ⟨cfg.ks.alice, { kind := .identity, sk := randTerm 0 32 }⟩) ∨
    (i = 9 ∧ ls = ⟨cfg.ks.bob, { kind := .identity, sk := randTerm 5 32 }⟩) ∨
    (i = 13 ∧ ls = ⟨cfg.ks.bob, { kind := .signedPrekey, sk := randTerm 10 32 }⟩) ∨
    (i = 19 ∧ ls = ⟨cfg.ks.bob, { kind := .pqPrekey, sk := randTerm 16 64 }⟩) ∨
    (cfg.w.withOpk = true ∧ i = 24 ∧ ls = ⟨cfg.ks.bob, { kind := .oneTimePrekey, sk := randTerm 22 32 }⟩) ∨
    (cfg.w.withOpk = true ∧ i = 29 ∧ ls = ⟨cfg.ks.bob, { kind := .pqPrekey, sk := randTerm 26 64 }⟩) ∨
    (i = cfg.baseA + 3 ∧ ls = ⟨cfg.ks.alice, { kind := .signedPrekey, sk := randTerm cfg.baseA 32 }⟩) ∨
    (i = cfg.baseA + 9 ∧ ls = ⟨cfg.ks.alice, { kind := .pqPrekey, sk := randTerm (cfg.baseA + 6) 64 }⟩) := by
  have hlenMid := setupMidTrace_length cfg
  rw [setupTraceNExplicit_eq_mid cfg] at hls; unfold appendGenPq appendGenSpk at hls; peel_pq_st hls
  rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
  · peel_pq_st hls
    rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
    · peel_pq_st hls; unfold setupMidTrace at hls
      cases hw : cfg.w.withOpk <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hls
      · have := setupTr4_pqSt_cases hls; tauto
      · unfold appendGenPq at hls; peel_pq_st hls
        rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
        · peel_pq_st hls; unfold setupTr5 at hls; peel_pq_st hls
          rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
          · peel_pq_st hls; have := setupTr4_pqSt_cases hls; tauto
          · simp only [append_length, setupTr4_length] at hi; right; right; right; right; left; exact ⟨rfl, by omega, by simp⟩
        · simp only [append_length, setupTr5_length] at hi; right; right; right; right; right; left; exact ⟨rfl, by omega, by simp [setupTr5_length]⟩
    · simp only [append_length, hlenMid] at hi; right; right; right; right; right; right; left; exact ⟨by omega, by simp [hlenMid]⟩
  · simp only [append_length, hlenMid] at hi
    right; right; right; right; right; right; right
    refine ⟨by omega, ?_⟩
    simp only [append_length, hlenMid]

private theorem setupTraceNExplicit_net_proj_ge (cfg : ProjCfg) (base : ExecTrace)
    (hlenBase : base.length = baseLen cfg.w.withOpk) (i : Nat) (m : DY.Bytes)
    (hlt : ¬ i < baseLen cfg.w.withOpk)
    (hm : (setupTraceNExplicit cfg.ks.alice cfg.ks.bob cfg.w.withOpk).getMessageSentAt i = some m) :
    ((padNetMsgs cfg).foldl (fun t m => t.append (NetE m)) base).getMessageSentAt i = some (projTerm cfg m) := by
  have hlenMid := setupMidTrace_length cfg
  have he := projTerm_extra_eqs cfg
  set alicePad : List DY.Bytes :=
    [litOf [], litOf [], litOf [], litOf [], cfg.tSpkA, cfg.tSigSpkA,
     litOf [], litOf [], litOf [], litOf [], cfg.tPqA, cfg.tSigPqA]
  have hpad_alice : ∀ k, (padNetMsgs cfg)[cfg.baseA - baseLen cfg.w.withOpk + k]? = alicePad[k]? := fun k => by
    unfold padNetMsgs ProjCfg.baseA baseLen; cases cfg.w.withOpk
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_add, List.nil_append]; rfl
    · simp only [↓reduceIte]
      have hlen6 : ([litOf [], litOf [], litOf [], litOf [], cfg.tOtB, cfg.tSigOtB] : List DY.Bytes).length = 6 := rfl
      rw [List.getElem?_append_right (by rw [hlen6]; omega), hlen6]; congr 1; omega
  have hbaseA_ge : baseLen cfg.w.withOpk ≤ cfg.baseA := by unfold ProjCfg.baseA baseLen; cases cfg.w.withOpk <;> decide
  rw [show i = base.length + (i - baseLen cfg.w.withOpk) by rw [hlenBase]; omega, foldl_net_getMessageSentAt_ge]
  rw [setupTraceNExplicit_eq_mid cfg] at hm; unfold appendGenPq appendGenSpk at hm
  rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
  · rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
    · peel_net hm
      rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
      · rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
        · peel_net hm; unfold setupMidTrace at hm
          cases hw : cfg.w.withOpk <;> simp only [hw, baseLen, Bool.false_eq_true, ↓reduceIte] at hlt hm ⊢
          · exfalso; rw [getMessageSentAt_eq_map] at hm; have := at?_map_lt hm; rw [setupTr4_length] at this; omega
          · unfold appendGenPq at hm
            rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
            · rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
              · peel_net hm; exfalso; rw [getMessageSentAt_eq_map] at hm; have := at?_map_lt hm; rw [setupTr5_length] at this; omega
              · simp only [append_length, setupTr5_length] at hi ⊢; subst hi
                simp only [padNetMsgs, hw, ↓reduceIte]
                change some cfg.tOtB = some (projTerm cfg ProjCfg.extraPubOtB); rw [(he.2.2.2.2 hw).1]
            · simp only [append_length, setupTr5_length] at hi ⊢; subst hi
              simp only [padNetMsgs, hw, ↓reduceIte]
              change some cfg.tSigOtB = some (projTerm cfg ProjCfg.extraSigOtB); rw [(he.2.2.2.2 hw).2]
        · simp only [append_length, hlenMid] at hi ⊢
          rw [show i - baseLen cfg.w.withOpk = cfg.baseA - baseLen cfg.w.withOpk + 4 by omega, hpad_alice 4]
          change some cfg.tSpkA = some (projTerm cfg cfg.extraPubSpkA); rw [he.1]
      · simp only [append_length, hlenMid] at hi ⊢
        rw [show i - baseLen cfg.w.withOpk = cfg.baseA - baseLen cfg.w.withOpk + 5 by omega, hpad_alice 5]
        change some cfg.tSigSpkA = some (projTerm cfg cfg.extraSigSpkA); rw [he.2.1]
    · simp only [append_length, hlenMid] at hi ⊢
      rw [show i - baseLen cfg.w.withOpk = cfg.baseA - baseLen cfg.w.withOpk + 10 by omega, hpad_alice 10,
        show cfg.baseA + 1 + 1 + 1 + 1 + 1 + 1 = cfg.baseA + 6 by omega]
      change some cfg.tPqA = some (projTerm cfg cfg.extraPubPqA); rw [he.2.2.1]
  · simp only [append_length, hlenMid] at hi ⊢
    rw [show i - baseLen cfg.w.withOpk = cfg.baseA - baseLen cfg.w.withOpk + 11 by omega, hpad_alice 11,
      show cfg.baseA + 1 + 1 + 1 + 1 + 1 + 1 = cfg.baseA + 6 by omega, show cfg.baseA + 6 + 1 = cfg.baseA + 7 by omega]
    change some cfg.tSigPqA = some (projTerm cfg cfg.extraSigPqA); rw [he.2.2.2.1]

/-- Initial simulation relation connecting `setupTraceN cfg.ks` and `runSteps (padNetSteps cfg) (setupTrace r0)`. -/
theorem traceRel_setup (cfg : ProjCfg) (r0 : ProtocolSetup)
    (hA : cfg.ks.alice = r0.alice) (hB : cfg.ks.bob = r0.bob)
    (hNe : r0.alice ≠ r0.bob) (hOpk : r0.withOpk = cfg.w.withOpk)
    (hnA : cfg.ks.nA = 0) (hnB : cfg.ks.nB = if cfg.w.withOpk then 1 else 0) (hM : 4 ≤ cfg.M) :
    TraceRel cfg (setupTraceN cfg.ks) (runSteps (padNetSteps cfg) (setupTrace r0)) := by
  have hNeKg : cfg.ks.alice ≠ cfg.ks.bob := by rwa [hA, hB]
  set trN := setupTraceN cfg.ks; set tr0 := runSteps (padNetSteps cfg) (setupTrace r0)
  have htrN_eq : trN = setupTraceNExplicit cfg.ks.alice cfg.ks.bob cfg.w.withOpk :=
    setupTraceN_eq_explicit cfg.ks hNeKg hnA hnB
  have htrBase_eq : setupTrace r0 =
      if cfg.w.withOpk then setupTr5 cfg.ks.alice cfg.ks.bob else setupTr4 cfg.ks.alice cfg.ks.bob := by
    rw [setupTrace_eq_explicit r0 hNe, hA, hB, hOpk]
  have htrN_mid : trN = appendGenPq (appendGenSpk (setupMidTrace cfg) cfg.ks.alice (randTerm 0 32)) cfg.ks.alice (randTerm 0 32) :=
    htrN_eq.trans (setupTraceNExplicit_eq_mid cfg)
  have htr0_eq : tr0 = (padNetMsgs cfg).foldl (fun t m => t.append (NetE m)) (setupTrace r0) :=
    runSteps_network_list (padNetMsgs cfg) (setupTrace r0)
  have hpadLen : (padNetMsgs cfg).length = extraDelta cfg.w.withOpk := by
    unfold padNetMsgs extraDelta; cases cfg.w.withOpk <;> rfl
  have hlenBase : (setupTrace r0).length = baseLen cfg.w.withOpk := by rw [setupTrace_length_eq r0 hNe, hOpk]
  have hlenN : trN.length = baseTotal cfg.w.withOpk := setupTraceN_length_eq cfg.ks hNeKg hnA hnB
  have hlen0 : tr0.length = baseTotal cfg.w.withOpk := by rw [htr0_eq, foldl_net_length, hlenBase, hpadLen]; rfl
  have hle_base_tr0 : setupTrace r0 ≤ tr0 := htr0_eq ▸ foldl_net_le (padNetMsgs cfg) (setupTrace r0)
  have hle_base_trN : setupTrace r0 ≤ trN := by
    rw [htrN_mid, htrBase_eq]
    refine DY.Trace.le_trans _ (setupMidTrace cfg) _ ?_ (DY.Trace.le_trans _ _ _ (appendGenSpk_le _ _ _) (appendGenPq_le _ _ _))
    unfold setupMidTrace; cases cfg.w.withOpk; exact DY.Trace.le_refl _; exact appendGenPq_le _ _ _
  have hExtra : ExtraSetupKnown cfg trN := htrN_eq ▸ setupTraceNExplicit_extra_known cfg
  have htrN_lt : ∀ {E : Type} [ExecTraceTypes.Has E] (i : Nat), i < baseLen cfg.w.withOpk →
      (trN.at? i : Option E) = ((setupTrace r0).at? i : Option E) := fun i hi =>
    setupTraceN_at?_lt cfg.ks r0 hA hB hNe hnA (by rwa [hOpk]) (by rwa [hOpk])
  have htr0_lt : ∀ {E : Type} [ExecTraceTypes.Has E] (i : Nat), i < baseLen cfg.w.withOpk →
      (tr0.at? i : Option E) = ((setupTrace r0).at? i : Option E) := fun i hi => by
    rw [htr0_eq]; exact foldl_net_at?_lt (padNetMsgs cfg) (setupTrace r0) (by rw [hlenBase]; exact hi)
  have htrN_knows : ∀ b, trN.BaseAttackerKnows b →
      (setupTrace r0).BaseAttackerKnows b ∨ b = cfg.extraPubSpkA ∨ b = cfg.extraSigSpkA ∨
      b = cfg.extraPubPqA ∨ b = cfg.extraSigPqA ∨
      (cfg.w.withOpk = true ∧ b = ProjCfg.extraPubOtB) ∨ (cfg.w.withOpk = true ∧ b = ProjCfg.extraSigOtB) := by
    intro b hb
    rw [htrN_mid, baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk,
      appendGenSpk_len, setupMidTrace_length, Nat.add_assoc] at hb
    rcases hb with rfl | rfl | rfl | rfl | hmid
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · unfold setupMidTrace at hmid; rw [htrBase_eq]
      cases hw : cfg.w.withOpk <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hmid ⊢
      · exact Or.inl hmid
      · rw [baseAttackerKnows_appendGenPq, setupTr5_length] at hmid
        rcases hmid with rfl | rfl | hb' <;> tauto
  have hbase_net : ∀ b, (setupTrace r0).BaseAttackerKnows b →
      b = DY.DiffieHellman.dhPk (randTerm 0 32) ∨ b = DY.Signature.vk (randTerm 0 32) ∨
      b = DY.DiffieHellman.dhPk (randTerm 5 32) ∨ b = DY.Signature.vk (randTerm 5 32) ∨
      b = DY.DiffieHellman.dhPk (randTerm 10 32) ∨ b = ProjCfg.bobSpkSigTerm ∨
      b = DY.PQKem.kemPk (randTerm 16 64) ∨ b = ProjCfg.bobLrPqSigTerm ∨
      (cfg.w.withOpk = true ∧ b = DY.DiffieHellman.dhPk (randTerm 22 32)) := by
    intro b hb; rw [htrBase_eq] at hb
    cases hw : cfg.w.withOpk <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hb
    · rcases (baseAttackerKnows_setupTr4 cfg.ks.alice cfg.ks.bob b).mp hb with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [ProjCfg.bobSpkSigTerm, ProjCfg.bobLrPqSigTerm]
    · rcases (baseAttackerKnows_setupTr5 cfg.ks.alice cfg.ks.bob b).mp hb with h | rfl
      · rcases (baseAttackerKnows_setupTr4 cfg.ks.alice cfg.ks.bob b).mp h with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [ProjCfg.bobSpkSigTerm, ProjCfg.bobLrPqSigTerm]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
  have hno_at? : ∀ {E : Type} [ExecTraceTypes.Has E],
      (∀ m : DY.Bytes, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (NetE m) : ExecTrace.Entry) : Option E) = none) →
      (∀ n : Nat, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (RndE n) : ExecTrace.Entry) : Option E) = none) →
      (∀ e : PQXDHEvent, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (EvE e) : ExecTrace.Entry) : Option E) = none) →
      (∀ p s, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (StE p s) : ExecTrace.Entry) : Option E) = none) →
      ∀ i, (trN.at? i : Option E) = none ∧ (tr0.at? i : Option E) = none := fun hnet hrnd hev hst i =>
    ⟨htrN_eq ▸ at?_setupTraceNExplicit_none hnet hrnd hev hst _ _ _ i,
     by rw [htr0_eq, foldl_net_at?_nonNet hnet (padNetMsgs cfg) (setupTrace r0) i, htrBase_eq]
        cases cfg.w.withOpk; exact at?_setupTr4_none hnet hrnd hev hst _ _ i
        exact at?_setupTr5_none hnet hrnd hev hst _ _ i⟩
  have hnoTrSt := hno_at? (E := DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  have hnoTrEv := hno_at? (E := DY.ProtocolEvent.ExecEntryT TREvent) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  have hnoCEv := hno_at? (E := DY.ProtocolEvent.ExecEntryT ComposedEvent) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  have hpqEv_base : ∀ i ev, (setupTrace r0).getEventAt PQXDHEvent i = some ev →
      (i = 1 ∧ ev = .IdentityRegistered cfg.ks.alice (DY.DiffieHellman.dhPk (randTerm 0 32)) (DY.Signature.vk (randTerm 0 32)) true) ∨
      (i = 6 ∧ ev = .IdentityRegistered cfg.ks.bob (DY.DiffieHellman.dhPk (randTerm 5 32)) (DY.Signature.vk (randTerm 5 32)) true) ∨
      (i = 12 ∧ ev = .SignedPrekeyPublished cfg.ks.bob (DY.DiffieHellman.dhPk (randTerm 10 32))) ∨
      (i = 18 ∧ ev = .PQPrekeyPublished cfg.ks.bob (DY.PQKem.kemPk (randTerm 16 64))) ∨
      (cfg.w.withOpk = true ∧ i = 23 ∧ ev = .OneTimePrekeyPublished cfg.ks.bob (DY.DiffieHellman.dhPk (randTerm 22 32))) := by
    intro i ev hev; rw [htrBase_eq] at hev
    cases hw : cfg.w.withOpk <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hev
    · rcases setupTr4_pqEv_cases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · unfold setupTr5 at hev; peel_pq_ev hev
      rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨hi, rfl⟩
      · peel_pq_ev hev
        rcases setupTr4_pqEv_cases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · simp only [append_length, setupTr4_length] at hi
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by simp⟩)))
  have hpqEv_mid_c : ∀ i ev, baseLen cfg.w.withOpk ≤ i → trN.getEventAt PQXDHEvent i = some ev →
      (∃ p k, ev = .SignedPrekeyPublished p k) ∨ (∃ p k, ev = .PQPrekeyPublished p k) := fun i ev h1 hev =>
    setupTraceNExplicit_pqEv_mid_cases cfg i ev h1 (htrN_eq ▸ hev)
  refine
    { len_eq := by rw [hlen0, hlenN], base_le := by omega, extra_known := hExtra
      net_proj := fun i m hm => by
        by_cases hlt : i < baseLen cfg.w.withOpk
        · have h0 : tr0.getMessageSentAt i = (setupTrace r0).getMessageSentAt i := by
            simp only [DY.Trace.getMessageSentAt_eq_1, htr0_lt i hlt]
          have hN : trN.getMessageSentAt i = (setupTrace r0).getMessageSentAt i := by
            simp only [DY.Trace.getMessageSentAt_eq_1, htrN_lt i hlt]
          rw [hN] at hm
          have hbm : (setupTrace r0).BaseAttackerKnows m :=
            DY.Trace.prove_BaseAttackerKnows DY.Network.baseAttackerKnowledge _ (NetE m) m i
              ((DY.Trace.MessageSentAt_eq_1 _ m i).mp ((DY.Trace.MessageSentAt_eq_getMessageSentAt m i _).mpr hm))
              ((DY.Network.baseAttackerKnowledge_attackerKnows _ _ _).mpr rfl)
          rw [h0, hm, (setupBase_term_inv cfg hM (hbase_net m hbm) (trN := trN) (tr0 := tr0)).1]
        · rw [htr0_eq]; exact setupTraceNExplicit_net_proj_ge cfg (setupTrace r0) hlenBase i m hlt (htrN_eq ▸ hm)
      net_ge := fun i hi => by
        simp [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?, show ¬ i < trN.length by omega, show ¬ i < tr0.length by omega]
      base_knows_fwd := fun b hb => (htrN_knows b hb).elim
        (fun hbase => let ⟨hpid, hts, _⟩ := setupBase_term_inv cfg hM (hbase_net b hbase) (trN := trN) (tr0 := tr0)
          ⟨hts.1, hts.2.1, hts.2.2.1, hts.2.2.2, by
            rw [hpid]; exact DY.Bytes.AttackerKnows_le b _ tr0 hle_base_tr0 (DY.Bytes.AttackerKnows.prove_from_base b _ hbase)⟩)
        (fun hextra => let ⟨hs, hn, hf, he, hpure⟩ := setupExtra_term_inv cfg (tr0 := tr0) hExtra hextra
          ⟨hs, hn, hf, he, pureLitConcat_attackerKnows tr0 hpure⟩)
      net_bwd := fun b hb => by
        rw [htr0_eq, foldl_net_baseAttackerKnows] at hb
        exact hb.elim (fun hmem => Or.inl (padNetMsgs_pure cfg hmem)) fun hbase =>
          let ⟨hpid, hts, hd⟩ := setupBase_term_inv cfg hM (hbase_net b hbase) (trN := trN) (tr0 := tr0)
          Or.inr ⟨b, hpid.symm, DY.Bytes.AttackerKnows_le b _ trN hle_base_trN
            (DY.Bytes.AttackerKnows.prove_from_base b _ hbase), hts.1, hd, hts.2.2.1⟩
      rnd_ge := fun i hi => by simp [DY.Trace.at?, show ¬ i < trN.length by omega, show ¬ i < tr0.length by omega]
      pqSt_lt := fun i hi => by unfold DY.ExecTrace.getLocalStateAt; rw [htr0_lt i hi, htrN_lt i hi]
      pqSt_ge := fun i hi => by
        unfold DY.ExecTrace.getLocalStateAt
        rw [htr0_eq, foldl_net_at?_nonNet (fun _ => rfl) (padNetMsgs cfg) (setupTrace r0) i]
        simp [DY.Trace.at?, show ¬ i < (setupTrace r0).length by omega]
      pqSt_trN := fun i ls hls => setupTraceNExplicit_pqSt_cases cfg i ls (htrN_eq ▸ hls)
      trSt_eq := fun i => by unfold DY.ExecTrace.getLocalStateAt; rw [(hnoTrSt i).1, (hnoTrSt i).2]; rfl
      trSt_safe := fun i _ hls => by unfold DY.ExecTrace.getLocalStateAt at hls; rw [(hnoTrSt i).1] at hls; cases hls
      trEv_eq := fun i => by rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1, (hnoTrEv i).1, (hnoTrEv i).2]; rfl
      trEv_safe := fun i _ hev => by rw [DY.Trace.getEventAt_eq_1, (hnoTrEv i).1] at hev; cases hev
      cEv_eq := fun i => by rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1, (hnoCEv i).1, (hnoCEv i).2]; rfl
      cEv_safe := fun i _ hev => by rw [DY.Trace.getEventAt_eq_1, (hnoCEv i).1] at hev; cases hev
      pqEv_lt := fun i hi => by
        rw [DY.Trace.getEventAt_eq_1, htr0_lt i hi, DY.Trace.getEventAt_eq_1, htrN_lt i hi, ← DY.Trace.getEventAt_eq_1]
        cases hev : (setupTrace r0).getEventAt PQXDHEvent i with
        | none => rfl
        | some ev =>
          have hba := baseA_ge_22 cfg; simp only [Option.map_some, Option.some.injEq]
          rcases hpqEv_base i ev hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hw, _, rfl⟩
          · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 0) (by omega), projTerm_vk, projTerm_randTerm]
          · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 5) (by omega), projTerm_vk, projTerm_randTerm]
          · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 10) (by omega)]
          · simp [projPQXDHEvent, (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl]
          · have hba32 : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
            simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 22) (by omega)]
      pqEv_mid := fun i h1 _ => ⟨by
        rw [DY.Trace.getEventAt_eq_1, htr0_eq, foldl_net_at?_nonNet (fun _ => rfl) (padNetMsgs cfg) (setupTrace r0) i]
        simp [DY.Trace.at?, show ¬ i < (setupTrace r0).length by omega], fun ev hev => hpqEv_mid_c i ev h1 hev⟩
      pqEv_ge := fun i hi => by
        simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, show ¬ i < trN.length by omega, show ¬ i < tr0.length by omega]
      pqEv_safe := fun i ev hev hrange => hrange.elim
        (fun hlt => by
          rw [DY.Trace.getEventAt_eq_1, htrN_lt i hlt, ← DY.Trace.getEventAt_eq_1] at hev
          rcases hpqEv_base i ev hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hw, _, rfl⟩
          · exact ⟨(setupBase_term_inv cfg hM (by tauto)).2.1, (setupBase_term_inv cfg hM (by tauto)).2.1⟩
          · exact ⟨(setupBase_term_inv cfg hM (by tauto)).2.1, (setupBase_term_inv cfg hM (by tauto)).2.1⟩
          · exact (setupBase_term_inv cfg hM (by tauto)).2.1
          · exact (setupBase_term_inv cfg hM (by tauto)).2.1
          · exact (setupBase_term_inv cfg hM (by tauto)).2.1)
        (fun hge => by simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, show ¬ i < trN.length by omega] at hev)
      idReg_eq := fun i p ik vk hon h => by
        by_cases hlt : i < baseLen cfg.w.withOpk
        · rw [DY.Trace.getEventAt_eq_1, htrN_lt i hlt, ← DY.Trace.getEventAt_eq_1] at h
          rcases hpqEv_base i _ h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
          · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rcases hpqEv_mid_c i _ (by omega) h with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
      bobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
        by_cases hlt : i < baseLen cfg.w.withOpk
        · rw [DY.Trace.getEventAt_eq_1, htrN_lt i hlt, ← DY.Trace.getEventAt_eq_1] at h
          rcases hpqEv_base i _ h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
        · rcases hpqEv_mid_c i _ (by omega) h with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h' }

/-! ## 5. Trace-Query Commutation and Unified `stepView_projStep` -/

private theorem projSessionInfo_inj (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {s₁ s₂ : SessionInfo}
    (hs1 : SafeTerm cfg s₁.sid) (hd1 : termDepth s₁.sid ≤ cfg.M)
    (hs2 : SafeTerm cfg s₂.sid) (hd2 : termDepth s₂.sid ≤ cfg.M)
    (h : projSessionInfo cfg s₁ = projSessionInfo cfg s₂) : s₁ = s₂ := by
  cases s₁; cases s₂; unfold projSessionInfo at h; injection h with hsid hinit hme hpeer
  have := projTerm_inj cfg hM hs1 hd1 hs2 hd2 hsid; subst this hinit hme hpeer; rfl

theorem traceRel_isCurrentSnapshot {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (stateIdx : Nat) :
    isCurrentSnapshot tr0 stateIdx = isCurrentSnapshot trN stateIdx := by
  unfold isCurrentSnapshot DY.Libsignal.TripleRatchet.getStoredLocalStateAt?
  have hget : ∀ k, (tr0.at? k : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).map (·.st) =
      ((trN.at? k : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).map (·.st)).map
        (fun ls => { ls with state := projTRState cfg ls.state }) := hr.trSt_eq
  rw [hr.len_eq, hget stateIdx]
  cases ((trN.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))).map (·.st)) with
  | none => rfl
  | some _ =>
    simp only [Option.map_some]; congr 1; funext j; rw [hget j]
    cases ((trN.at? j : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).map (·.st)) <;> rfl

theorem traceRel_isSkippedChainCurrent {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (skIdx : Nat) (h : isSkippedChainCurrent trN skIdx = true) :
    isSkippedChainCurrent tr0 skIdx = true := by
  unfold isSkippedChainCurrent at h ⊢; rw [hr.trEv_eq skIdx, hr.len_eq]
  cases hev : trN.getEventAt TREvent skIdx with
  | none => rw [hev] at h; cases h
  | some ev =>
    rw [hev] at h
    cases ev with
    | SkippedKeyStored s pk n seed rIdx src =>
      simp only [Option.map_some, projTREvent, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h ⊢
      obtain ⟨stateIdx, hlt, hcur, hmatch⟩ := h
      refine ⟨stateIdx, hlt, by rw [traceRel_isCurrentSnapshot hr]; exact hcur, ?_⟩
      have hst := hr.trSt_eq stateIdx; unfold DY.ExecTrace.getLocalStateAt at hst
      cases hatN : (trN.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) with
      | none => rw [hatN] at hmatch; cases hmatch
      | some e =>
        rw [hatN, Option.map_some] at hst
        cases hat0 : (tr0.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))) with
        | none => rw [hat0, Option.map_none] at hst; cases hst
        | some e0 =>
          rw [hat0, Option.map_some, Option.map_some, Option.some.injEq] at hst
          rw [hatN] at hmatch; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch ⊢
          obtain ⟨⟨hp, hsi⟩, hfind⟩ := hmatch; rw [hst]
          refine ⟨⟨hp, by dsimp only [DY.Libsignal.TripleRatchet.DRState.sessionInfo, projTRState, projDRState, projSessionInfo] at hsi ⊢; rw [← hsi]⟩, ?_⟩
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hfind
          exact List.find?_isSome.mpr ⟨projRecvChain cfg c, List.mem_map.mpr ⟨c, List.mem_of_find?_eq_some hc, rfl⟩,
            by simp [projRecvChain, beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == pk) hc)]⟩
    | _ => simp at h

private theorem at?_eq_map_getEventAt (Ev : Type)
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] (tr : ExecTrace) (i : Nat) :
    (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)) = (tr.getEventAt Ev i).map (⟨·⟩) := by
  rw [DY.Trace.getEventAt_eq_1]; cases (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)) <;> rfl

theorem traceRel_opkUsedB {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    (b : Participant) {opk : DY.Bytes} (hs : SafeTerm cfg opk) (hdopk : termDepth opk ≤ cfg.M) :
    DY.Libsignal.PQXDH.opkUsedB tr0 b (projTerm cfg opk) = DY.Libsignal.PQXDH.opkUsedB trN b opk := by
  unfold DY.Libsignal.PQXDH.opkUsedB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.len_eq]
  congr 1; funext i; rw [at?_eq_map_getEventAt PQXDHEvent tr0 i, at?_eq_map_getEventAt PQXDHEvent trN i]
  by_cases hmid : baseLen cfg.w.withOpk ≤ i ∧ i < baseTotal cfg.w.withOpk
  · obtain ⟨h0none, hNmid⟩ := hr.pqEv_mid i hmid.1 hmid.2; rw [h0none]
    cases hev : trN.getEventAt PQXDHEvent i with
    | none => rfl | some ev => rcases hNmid ev hev with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · have hrange : i < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ i := by omega
    rw [hrange.elim (hr.pqEv_lt i) (hr.pqEv_ge i)]
    cases hev : trN.getEventAt PQXDHEvent i with
    | none => rfl
    | some ev => cases ev with
      | OPKUsed b' o =>
        simp only [Option.map_some, projPQXDHEvent]; congr 1
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        exact ⟨projTerm_inj cfg hM (hr.pqEv_safe i _ hev hrange).1 (hd.2.2.2.1 i _ hev) hs hdopk, congrArg _⟩
      | _ => rfl

theorem traceRel_skippedKeyUsedB {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (skIdx : Nat) :
    skippedKeyUsedB tr0 skIdx = skippedKeyUsedB trN skIdx := by
  unfold skippedKeyUsedB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.len_eq]
  congr 1; funext i
  rw [at?_eq_map_getEventAt TREvent tr0 i, at?_eq_map_getEventAt TREvent trN i, hr.trEv_eq i]
  cases trN.getEventAt TREvent i with | none => rfl | some ev => cases ev <;> rfl

theorem traceRel_receiverKeyUsedB {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    {s : SessionInfo} {seed : DY.Bytes} (hss : SafeTerm cfg s.sid) (hds : termDepth s.sid ≤ cfg.M)
    (hsd : SafeTerm cfg seed) (hdd : termDepth seed ≤ cfg.M) (n : UInt32) (rIdx : Nat) :
    DY.Libsignal.TripleRatchet.receiverKeyUsedB tr0 (projSessionInfo cfg s) (projTerm cfg seed) n rIdx =
      DY.Libsignal.TripleRatchet.receiverKeyUsedB trN s seed n rIdx := by
  unfold DY.Libsignal.TripleRatchet.receiverKeyUsedB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.len_eq]
  congr 1; funext i
  rw [at?_eq_map_getEventAt TREvent tr0 i, at?_eq_map_getEventAt TREvent trN i, hr.trEv_eq i]
  cases hev : trN.getEventAt TREvent i with
  | none => rfl
  | some ev => cases ev with
    | MessageKey s' dir seed' _ _ _ _ => cases dir with
      | sender => rfl
      | receiver =>
        simp only [Option.map_some, projTREvent]
        have hs' := hr.trEv_safe i _ hev; have hd' := hd.2.2.1 i _ hev
        simp only [TREventSafe, maxDepthTREvent] at hs' hd'
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ =>
          ⟨projSessionInfo_inj cfg hM hs'.1.1 (Nat.le_trans (Nat.le_max_left _ _) hd') hss hds h1,
           projTerm_inj cfg hM hs'.2.1.1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hd')) hsd hdd h2,
           h3, h4⟩, fun ⟨rfl, rfl, rfl, rfl⟩ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | _ => rfl

private theorem traceRel_sessionHasDecrypted {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    {s : SessionInfo} (hss : SafeTerm cfg s.sid) (hds : termDepth s.sid ≤ cfg.M) (stateIdx : Nat) :
    sessionHasDecrypted tr0 (projSessionInfo cfg s) stateIdx = sessionHasDecrypted trN s stateIdx := by
  unfold sessionHasDecrypted; congr 1; funext j; rw [hr.trEv_eq j]
  cases hev : trN.getEventAt TREvent j with
  | none => rfl
  | some ev => cases ev with
    | MessageKey s' dir _ _ _ _ _ => cases dir with
      | sender => rfl
      | receiver =>
        simp only [Option.map_some, projTREvent]
        have hs' := hr.trEv_safe j _ hev; have hd' := hd.2.2.1 j _ hev
        simp only [TREventSafe, maxDepthTREvent] at hs' hd'
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        exact ⟨projSessionInfo_inj cfg hM hs'.1.1 (Nat.le_trans (Nat.le_max_left _ _) hd') hss hds, congrArg _⟩
    | _ => rfl

private theorem filterMap_map_congr {α β γ : Type} (xs : List α) (f : α → Option β)
    (g : α → Option γ) (h : β → γ) (heq : ∀ x ∈ xs, g x = (f x).map h) :
    xs.filterMap g = (xs.filterMap f).map h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, heq x List.mem_cons_self]
    cases f x <;> simp [ih fun y hy => heq y (List.mem_cons_of_mem _ hy)]

private theorem traceRel_sessionHandshakeEvents_filterMap {α : Type} {cfg : ProjCfg}
    {trN tr0 : ExecTrace} (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    {s0 : SessionInfo} (hss : SafeTerm cfg s0.sid) (hds : termDepth s0.sid ≤ cfg.M)
    (f : PQXDHEvent → Option α) (g : α → α)
    (hmap : ∀ e, f (projPQXDHEvent cfg e) = (f e).map g)
    (hmid : ∀ p k, f (.SignedPrekeyPublished p k) = none ∧ f (.PQPrekeyPublished p k) = none) :
    (sessionHandshakeEvents tr0 (projSessionInfo cfg s0)).filterMap f =
      ((sessionHandshakeEvents trN s0).filterMap f).map g := by
  have haux : ∀ (tr : ExecTrace) (si : SessionInfo), (sessionHandshakeEvents tr si).filterMap f =
      (List.range tr.length).filterMap fun i => match tr.getEventAt ComposedEvent i with
        | some (.HandshakeSession s d) => if s = si then (tr.getEventAt PQXDHEvent d).bind f else none
        | none => none := fun tr si => by
    unfold sessionHandshakeEvents
    suffices ∀ is : List Nat,
        (is.filterMap fun i => match tr.getEventAt ComposedEvent i with
          | some (.HandshakeSession s d) => if s = si then tr.getEventAt PQXDHEvent d else none | none => none).filterMap f =
        is.filterMap fun i => match tr.getEventAt ComposedEvent i with
          | some (.HandshakeSession s d) => if s = si then (tr.getEventAt PQXDHEvent d).bind f else none | none => none from this _
    intro is; induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.filterMap_cons]
      cases tr.getEventAt ComposedEvent i with
      | none => exact ih
      | some ev => cases ev with
        | HandshakeSession s d =>
          by_cases hs : s = si <;> simp only [hs, ↓reduceIte]
          · cases tr.getEventAt PQXDHEvent d with
            | none => exact ih | some e => cases hf : f e <;> simp [hf, ih]
          · exact ih
  rw [haux tr0, haux trN, hr.len_eq]; apply filterMap_map_congr; intro i _; rw [hr.cEv_eq i]
  cases hev : trN.getEventAt ComposedEvent i with
  | none => rfl
  | some ev => cases ev with
    | HandshakeSession s d =>
      simp only [Option.map_some, projComposedEvent]
      have hiff : projSessionInfo cfg s = projSessionInfo cfg s0 ↔ s = s0 :=
        ⟨projSessionInfo_inj cfg hM (hr.cEv_safe i _ hev).1 (hd.2.2.2.2 i _ hev) hss hds, congrArg _⟩
      by_cases heq : s = s0
      · simp only [heq, ↓reduceIte]
        by_cases hdlt : d < baseLen cfg.w.withOpk
        · rw [hr.pqEv_lt d hdlt]; cases trN.getEventAt PQXDHEvent d <;> simp [hmap]
        · by_cases hdmid : d < baseTotal cfg.w.withOpk
          · obtain ⟨h0none, hNmid⟩ := hr.pqEv_mid d (by omega) hdmid; rw [h0none]
            cases he : trN.getEventAt PQXDHEvent d with
            | none => rfl | some e => rcases hNmid e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [(hmid _ _).1, (hmid _ _).2]
          · rw [hr.pqEv_ge d (by omega)]; cases trN.getEventAt PQXDHEvent d <;> simp [hmap]
      · simp only [heq, show projSessionInfo cfg s ≠ projSessionInfo cfg s0 from fun h => heq (hiff.mp h),
          ↓reduceIte, Option.map_none]

private theorem findSome?_eq_head?_filterMap {α β : Type} (xs : List α) (f : α → Option β) :
    xs.findSome? f = (xs.filterMap f).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.findSome?_cons, List.filterMap_cons]; cases f x <;> [exact ih; rfl]

private theorem traceRel_pendingPreKey {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN) (stateIdx : Nat) :
    pendingPreKey tr0 stateIdx = (pendingPreKey trN stateIdx).map (fun p => (projTerm cfg p.1, projTerm cfg p.2)) := by
  unfold pendingPreKey; rw [hr.trSt_eq stateIdx]
  cases hls : trN.getLocalStateAt TRState stateIdx with
  | none => rfl
  | some ls =>
    simp only [Option.map_some]
    have hss := (hr.trSt_safe stateIdx ls hls).2.2.2.2.2.1.1
    have hds := (trState_field_depths (hd.2.1 stateIdx ls hls)).2.2.2.2.2.1
    change (if sessionHasDecrypted tr0 (projSessionInfo cfg (ls.state.sessionInfo ls.participant)) stateIdx then none else _) = _
    rw [traceRel_sessionHasDecrypted hM hr hd hss hds stateIdx]
    cases sessionHasDecrypted trN (ls.state.sessionInfo ls.participant) stateIdx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [findSome?_eq_head?_filterMap, findSome?_eq_head?_filterMap, ← List.head?_map]; congr 1
      exact traceRel_sessionHandshakeEvents_filterMap hM hr hd (s0 := ls.state.sessionInfo ls.participant)
        hss hds _ _ (fun e => by cases e <;> rfl) (fun _ _ => ⟨rfl, rfl⟩)
    · simp only [↓reduceIte, Option.map_none]

private theorem traceRel_sessionBaseKeys {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN) (stateIdx : Nat) :
    sessionBaseKeys tr0 stateIdx = (sessionBaseKeys trN stateIdx).map (projTerm cfg) := by
  unfold sessionBaseKeys; rw [hr.trSt_eq stateIdx]
  cases hls : trN.getLocalStateAt TRState stateIdx with
  | none => rfl
  | some ls =>
    simp only [Option.map_some]
    exact traceRel_sessionHandshakeEvents_filterMap hM hr hd (s0 := ls.state.sessionInfo ls.participant)
      (hr.trSt_safe stateIdx ls hls).2.2.2.2.2.1.1 (trState_field_depths (hd.2.1 stateIdx ls hls)).2.2.2.2.2.1
      _ _ (fun e => by cases e <;> rfl) (fun _ _ => ⟨rfl, rfl⟩)

theorem traceRel_bobDoneBaseKeys {cfg : ProjCfg} {trN tr0 : ExecTrace} (hr : TraceRel cfg trN tr0) :
    bobDoneBaseKeys tr0 = (bobDoneBaseKeysKg trN).map (projTerm cfg) ∧
    bobDoneLrBaseKeysKg trN = bobDoneBaseKeysKg trN := by
  refine ⟨by
    unfold bobDoneBaseKeys bobDoneBaseKeysKg; rw [hr.len_eq]; apply filterMap_map_congr; intro i _
    by_cases hlt : i < baseLen cfg.w.withOpk
    · rw [hr.pqEv_lt i hlt]; cases trN.getEventAt PQXDHEvent i with | none => rfl | some e => cases e <;> rfl
    · by_cases hmid : i < baseTotal cfg.w.withOpk
      · obtain ⟨h0none, hNmid⟩ := hr.pqEv_mid i (by omega) hmid; rw [h0none]
        cases he : trN.getEventAt PQXDHEvent i with
        | none => rfl | some e => rcases hNmid e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      · rw [hr.pqEv_ge i (by omega)]; cases trN.getEventAt PQXDHEvent i with | none => rfl | some e => cases e <;> rfl,
    by
    unfold bobDoneLrBaseKeysKg bobDoneBaseKeysKg; apply List.filterMap_congr; intro i _
    cases he : trN.getEventAt PQXDHEvent i with
    | none => rfl
    | some e => cases e with
      | BobDone b a ikB ikA spk pqpk opk ek ct keys => simp [hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys he]
      | _ => rfl⟩

private theorem traceRel_newIndices {cfg : ProjCfg} {trN trN' tr0 tr0' : ExecTrace}
    (hr : TraceRel cfg trN tr0) (hr' : TraceRel cfg trN' tr0') :
    newIndices tr0 tr0' = newIndices trN trN' := by simp [newIndices, hr.len_eq, hr'.len_eq]

private theorem traceRel_newRandoms {cfg : ProjCfg} {trN trN' tr0 tr0' : ExecTrace}
    (hr : TraceRel cfg trN tr0) (hr' : TraceRel cfg trN' tr0') :
    newRandoms tr0 tr0' = newRandoms trN trN' := by
  unfold newRandoms; rw [traceRel_newIndices hr hr']
  exact List.filterMap_congr fun i hi => by
    simp only [newIndices, List.mem_range'_1] at hi; rw [hr'.rnd_ge i (by have := hr.base_le; omega)]

private theorem traceRel_received {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {hs : List Nat} (hall : ∀ i ∈ hs, (trN.getMessageSentAt i).isSome = true) :
    received tr0 hs = (received trN hs).map (projTerm cfg) :=
  filterMap_map_congr hs _ _ _ fun i hi => by
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hall i hi); rw [hm, hr.net_proj i m hm]; rfl

private theorem traceRel_bobOpkPk {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (b : Participant) (kh : BobKeyHandles) :
    bobOpkPk b kh tr0 = (bobOpkPk b kh trN).map (projTerm cfg) := by
  unfold bobOpkPk
  cases kh.opk with
  | none => rfl
  | some i =>
    simp only [Option.bind_some]
    have hget : ∀ tr : ExecTrace, ((DY.Libsignal.PQXDH.getKey b i .oneTimePrekey).run tr).1 =
        match tr.getLocalStateAt PQXDHState i with
        | some ls => if ls.participant = b ∧ ls.state.kind = .oneTimePrekey then some ls.state.sk else none
        | none => none := fun tr => by
      unfold DY.Libsignal.PQXDH.getKey DY.ExecTrace.getLocalStateAt
      simp only [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1,
        DY.Traceful.run_bind, DY.getEntry_eq_1, DY.Traceful.run_mk]
      cases (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) with
      | none => rfl
      | some e =>
        simp only [Option.map_some, DY.Traceful.run_pure, _root_.guard]
        by_cases hp : e.st.participant = b
        · simp only [hp, true_and, ↓reduceIte, DY.Traceful.run_pure, DY.Traceful.run_bind]
          by_cases hk : e.st.state.kind = .oneTimePrekey <;> simp [hk, DY.Traceful.run_pure, DY.Traceful.run_failure]
        · simp [hp, DY.Traceful.run_failure]
    rw [hget tr0, hget trN]
    by_cases hlt : i < baseLen cfg.w.withOpk
    · rw [hr.pqSt_lt i hlt]
      cases hst : trN.getLocalStateAt PQXDHState i with
      | none => rfl
      | some ls =>
        by_cases hcond : ls.participant = b ∧ ls.state.kind = .oneTimePrekey
        · simp only [hcond, and_self, ↓reduceIte, Option.map_some]
          rcases hr.pqSt_trN i ls hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hw, _, rfl⟩ |
            ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcond.2
          have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
          rw [projTerm_id_base_dhPk cfg (by omega)]
        · simp [hcond]
    · rw [hr.pqSt_ge i (by omega)]
      cases hst : trN.getLocalStateAt PQXDHState i with
      | none => rfl
      | some ls =>
        rcases hr.pqSt_trN i ls hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨hw, rfl, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          first | (simp only [baseLen] at hlt; split at hlt <;> omega) | simp

private theorem traceRel_exposures {cfg : ProjCfg} {trN trN' tr0 tr0' : ExecTrace}
    (hr : TraceRel cfg trN tr0) (hr' : TraceRel cfg trN' tr0') :
    exposures tr0 tr0' = (exposures trN trN').map (projVisEntry cfg) := by
  unfold exposures; rw [traceRel_newIndices hr hr', List.map_append]; congr 1
  · refine filterMap_map_congr _ _ _ _ fun j hj => ?_
    simp only [newIndices, List.mem_range'_1] at hj
    have hge : baseTotal cfg.w.withOpk ≤ j := by have := hr.base_le; omega
    unfold pqExposureAt; rw [hr'.pqEv_ge j hge, hr'.net_ge (j + 1) (by omega)]
    cases trN'.getEventAt PQXDHEvent j with
    | none => rfl
    | some ev => cases ev <;> cases trN'.getMessageSentAt (j + 1) <;> simp [projPQXDHEvent, projVisEntry, projVisLayout]
  · refine filterMap_map_congr _ _ _ _ fun j hj => ?_
    simp only [newIndices, List.mem_range'_1] at hj
    unfold trExposureAt; rw [hr'.trEv_eq j, hr'.net_ge (j + 1) (by have := hr.base_le; omega)]
    cases trN'.getEventAt TREvent j with
    | none => rfl
    | some ev => cases ev <;> cases trN'.getMessageSentAt (j + 1) <;> simp [projTREvent, projVisEntry, projVisLayout]

/-- Unified `stepView` commutation across all 9 reachable steps. -/
theorem stepView_projStep {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step} (wrapped : Bool)
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    (hr' : TraceRel cfg (s.next trN) ((projStep cfg s).next tr0))
    (hokN : s.ok trN = true) (hok0 : (projStep cfg s).ok tr0 = true)
    (hAlice : ∀ a b idI regB h, s = .aliceStart a b idI regB h →
      ∀ i ∈ [h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList, (trN.getMessageSentAt i).isSome = true)
    (hBob : ∀ b a kh regA mh pqI sI, s = .bobStart b a kh regA mh pqI sI →
      ∀ i ∈ [mh.ek, mh.ct, mh.msg], (trN.getMessageSentAt i).isSome = true)
    (hDec : ∀ me sI mI pqI sI', s = .messageDecrypt me sI mI pqI sI' →
      (trN.getMessageSentAt mI).isSome = true)
    (hDecSk : ∀ me sI mI skI pqI sI', s = .messageDecryptSkipped me sI mI skI pqI sI' →
      (trN.getMessageSentAt mI).isSome = true) :
    stepView (projStep cfg s) tr0 wrapped = (stepView s trN wrapped).map (projVisEntry cfg) := by
  have hrnd := traceRel_newRandoms hr hr'; have hind := traceRel_newIndices hr hr'
  have hexp := traceRel_exposures hr hr'
  have hevIdx : ∀ p : PQXDHEvent → Bool, (∀ e, p (projPQXDHEvent cfg e) = p e) →
      eventIdx p tr0 ((projStep cfg s).next tr0) = eventIdx p trN (s.next trN) := fun p hp => by
    unfold eventIdx; rw [hind]
    suffices ∀ xs : List Nat, (∀ i ∈ xs, baseTotal cfg.w.withOpk ≤ i) →
        xs.find? (fun i => (((projStep cfg s).next tr0).getEventAt PQXDHEvent i |>.map p).getD false) =
        xs.find? (fun i => ((s.next trN).getEventAt PQXDHEvent i |>.map p).getD false) from
      this _ fun i hi => by simp only [newIndices, List.mem_range'_1] at hi; have := hr.base_le; omega
    intro xs hxs; induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.find?_cons, hr'.pqEv_ge i (hxs i List.mem_cons_self)]
      cases (s.next trN).getEventAt PQXDHEvent i with
      | none => exact ih fun j hj => hxs j (List.mem_cons_of_mem _ hj)
      | some e => simp only [Option.map_some, hp, Option.getD_some]; cases p e <;> simp [ih fun j hj => hxs j (List.mem_cons_of_mem _ hj)]
  have hrecPt : receivedPlaintext tr0 ((projStep cfg s).next tr0) =
      (receivedPlaintext trN (s.next trN)).map (projTerm cfg) := by
    unfold receivedPlaintext; rw [hind, findSome?_eq_head?_filterMap, findSome?_eq_head?_filterMap, ← List.head?_map]
    congr 1; refine filterMap_map_congr _ _ _ _ fun i _ => ?_
    rw [hr'.trEv_eq i]; cases (s.next trN).getEventAt TREvent i with | none => rfl | some e => cases e <;> rfl
  have hlastSent : lastSent tr0 ((projStep cfg s).next tr0) = (lastSent trN (s.next trN)).map (projTerm cfg) := by
    unfold lastSent; rw [hr.len_eq, hr'.len_eq]
    by_cases hlt : trN.length < (s.next trN).length
    · simp only [hlt, ↓reduceIte]; exact hr'.net_ge ((s.next trN).length - 1) (by have := hr.base_le; omega)
    · simp only [hlt, ↓reduceIte, Option.map_none]
  have hrs_id : ∀ r ∈ newRandoms trN (s.next trN), projTerm cfg r.1 = r.1 := fun r hr_mem => by
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hr_mem
    cases hat : ((s.next trN).at? i : Option DY.Random.ExecEntryT) with
    | none => rw [hat] at hi; cases hi
    | some e => rw [hat, Option.map_some, Option.some.injEq] at hi; subst hi; exact projTerm_randTerm cfg i e.length
  have hencDraws : ∀ rs : List (DY.Bytes × Nat), (∀ r ∈ rs, projTerm cfg r.1 = r.1) →
      encDraws rs = (encDraws rs).map (projVisEntry cfg) := fun rs hrs => by
    cases rs with
    | nil => rfl
    | cons r rs =>
      simp only [encDraws, List.map_cons, projVisEntry, projVisLayout, hrs r List.mem_cons_self, List.map_map]
      congr 1; symm; exact List.map_congr_left fun x hx => by
        simp [rngEntry, projVisEntry, projVisLayout, hrs x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)]
  unfold stepView; simp only [hokN, hok0, ↓reduceIte, List.map_append, hexp]; congr 1
  cases s with
  | aliceStart a b idI regB h =>
    dsimp only [projStep] at hrnd hevIdx ⊢; simp only [aliceVis, List.map_cons, projVisEntry, projVisLayout]
    congr 1
    · congr 1; exact traceRel_received hr (hAlice a b idI regB h rfl)
    · rw [hevIdx isAliceDone (fun e => by cases e <;> rfl), hrnd]
      have haliceDraws : ∀ (anc : Option Nat) (xs : List DY.Bytes), (∀ x ∈ xs, projTerm cfg x = x) →
          aliceDraws anc xs = (aliceDraws anc xs).map (projVisEntry cfg) := fun anc xs hxs => by
        cases xs with
        | nil => rfl
        | cons ek rest => cases rest with
          | nil => simp [aliceDraws, rngEntry, projVisEntry, projVisLayout, hxs ek (by simp)]
          | cons ent rest' =>
            simp only [aliceDraws, List.map_cons, List.map_nil, List.map_append, List.map_map,
              rngEntry, projVisEntry, projVisLayout, hxs ek (by simp)]
            congr 1
            · congr 1; unfold DY.Libsignal.Composed.Refinement.kyberCoinEntries; rw [List.map_map]
              symm; exact List.map_congr_left fun j _ => by simp [projVisEntry, projVisLayout, hxs ent (by simp)]
            · symm; exact List.map_congr_left fun d hd' => by
                simp [projVisEntry, projVisLayout, hxs d (by simp [List.mem_of_mem_take hd'])]
      exact haliceDraws _ _ fun x hx => by obtain ⟨r, hr_m, rfl⟩ := List.mem_map.mp hx; exact hrs_id r hr_m
  | bobStart b a kh regA mh pqI sI =>
    dsimp only [projStep] at hrnd hrecPt hevIdx ⊢
    simp only [bobVis, List.map_cons, List.map_append, projVisEntry, projVisLayout]
    rw [traceRel_received hr (hBob b a kh regA mh pqI sI rfl), traceRel_bobOpkPk hr b kh,
        hrnd, hrecPt, hevIdx isBobDone (fun e => by cases e <;> rfl)]
    congr 1
    · congr 1
      · congr 1; cases bobOpkPk b kh trN <;> simp
      · symm; rw [List.map_map]; exact List.map_congr_left fun r hr_m => by simp [rngEntry, projVisEntry, projVisLayout, hrs_id r hr_m]
    · cases receivedPlaintext trN _ <;> simp [projVisEntry, projVisLayout]
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    dsimp only [projStep] at hrnd hlastSent ⊢; simp only [List.map_append]; rw [hrnd]; congr 1
    · exact hencDraws _ hrs_id
    · unfold encSendEntry; rw [hlastSent, traceRel_pendingPreKey hM hr hd stateIdx]
      cases lastSent trN _ with
      | none => rfl
      | some w => cases wrapped <;> cases pendingPreKey trN stateIdx <;> simp [projVisEntry, projVisLayout]
  | messageEncryptAbort me stateIdx => dsimp only [projStep] at hrnd ⊢; rw [hrnd]; exact hencDraws _ hrs_id
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx
  | messageDecryptSkipped me stateIdx msgIdx _ pqIdx spqrMsgIdx =>
    dsimp only [projStep] at hrnd hrecPt ⊢; simp only [decVis, List.map_append]
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (by first | exact hDec _ _ _ _ _ rfl | exact hDecSk _ _ _ _ _ _ rfl)
    rw [hm, hr.net_proj msgIdx m hm, hrnd, hrecPt, traceRel_sessionBaseKeys hM hr hd stateIdx]
    congr 1
    · congr 1
      · cases wrapped <;> simp [projVisEntry, projVisLayout]
      · symm; rw [List.map_map]; exact List.map_congr_left fun r hr_m => by simp [rngEntry, projVisEntry, projVisLayout, hrs_id r hr_m]
    · cases receivedPlaintext trN _ <;> simp [projVisEntry, projVisLayout]
  | _ => rfl

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
