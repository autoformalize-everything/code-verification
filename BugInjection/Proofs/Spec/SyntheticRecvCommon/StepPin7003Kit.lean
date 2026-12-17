/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad

/-!
# Shared 7003-Style Step-Pinning Lemmas (`StepPin7003Kit`)

Consolidates `setupTrace_eq_b1`, `setupTr4_pqxdhState_cases`, `step0_aliceStart_core`,
`step2_bobStart_core`, and `messageDecrypt_inv_gen` across 7003-layout `RealNoExplains` proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.StepPin7003Kit

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace Participant Traceful)
open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState HandshakeKeys bobAgreement errToOption)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState TREvent computeMac consumeMessageKey createChain
   findRecvChain kdfCk parseTrSignalMsg recvChainFor setRecvChain spqrB2A trMsgKeys
   maxReceiverChains)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch Ghost OpaqueSymbolSemantics
   PreKeyBundleLayoutMatches ProtocolSetup ReadsFaithfully RunMatches Step VisEntry
   aliceDraws aliceVis bobDoneBaseKeys bobOpkPk bobVis decVis exposures gamma
   newIndices newRandoms pqExposureAt randTerm received rngEntry runSteps runWrapped
   sessionBaseKeys setupTrace stepView trExposureAt)
open Symbolic.Swarm.CREF (b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next stepIn_ok)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (EvP EvT NetE RndE Runs StP StT aliceTr aliceTrOpt bobSt0 ratchetState rnd skipTr)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (setupTrace_false_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003
  (runSteps_invisible_at?_pqxdhState runSteps_invisible_getEventAt_pqxdh)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003 (setupTrace_eq_t4)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (at?_append_other_eq at?_append_same_eq at?_ge_length_eq bind_some_inv
   getKey_some_inv getLocalState_tr_some_inv getMessageSentAt_of_at?_net guard_some_inv
   if_neg' if_pos' isSome_iff_exists length_append_eq lookupIdentity_some_inv
   receiveMessage_some_inv receiveSignalMsg_some_inv setupTr4_pqxdhEvent_eq
   setupTr4_pqxdhState_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B (bobTr0)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003 (aliceTr_pqxdhEvent_eq)

theorem setupTrace_eq_b1 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = b1_setupTr4 "alice" "bob" := by
  rw [setupTrace_eq_t4 ha hb hopk, ← setupTrace_false_eq]
  exact Symbolic.Swarm.CREF.b1_setupTrace_eq _ (by decide)

theorem setupTr4_length : (b1_setupTr4 "alice" "bob").length = 22 := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1
    Symbolic.Swarm.CREF.b1_RndE Symbolic.Swarm.CREF.b1_NetE
    Symbolic.Swarm.CREF.b1_EvE Symbolic.Swarm.CREF.b1_StE
  simp only [length_append_eq, DY.Trace.length_eq_1]

theorem setupTr4_pqxdhState_cases {i : Nat} {me : Participant} {st : PQXDHState}
    (h : ((b1_setupTr4 "alice" "bob").at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = some (StP me st)) :
    (me = "alice" ∧ st = { kind := .identity, sk := randTerm 0 32 }) ∨
    (me = "bob" ∧ st = { kind := .identity, sk := randTerm 5 32 }) ∨
    (me = "bob" ∧ st = { kind := .signedPrekey, sk := randTerm 10 32 }) ∨
    (me = "bob" ∧ st = { kind := .pqPrekey, sk := randTerm 16 64 }) := by
  rw [setupTr4_pqxdhState_eq] at h
  split at h <;> try (split at h <;> try (split at h <;> try (split at h)))
  all_goals simp [StP] at h
  · exact .inr (.inr (.inr ⟨h.1.symm, h.2.symm⟩))
  · exact .inr (.inr (.inl ⟨h.1.symm, h.2.symm⟩))
  · exact .inr (.inl ⟨h.1.symm, h.2.symm⟩)
  · exact .inl ⟨h.1.symm, h.2.symm⟩

theorem consumeMessageKey_zero_eq {c c' : RecvChain} {cnt : UInt32} {seed : Bytes}
    (h0 : c.index = 0) (hc0 : cnt = 0) (hcons : consumeMessageKey c cnt = some (seed, c')) :
    (seed, c') = ((kdfCk c.chainKey).2,
      { ratchetKey := c.ratchetKey, chainKey := (kdfCk c.chainKey).1,
        index := 1, rIdx := c.rIdx }) := by
  unfold consumeMessageKey at hcons; rw [hc0, h0] at hcons
  rw [if_neg' (by decide : ¬ ((0 : UInt32) < 0)),
      if_neg' (by decide : ¬ ((0 : UInt32).toNat - (0 : UInt32).toNat >
        DY.Libsignal.TripleRatchet.maxForwardJumps)),
      if_neg' (by decide : ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max))] at hcons
  exact (Option.some.inj hcons).symm

private theorem aliceTr_at?_rnd (tr₀ : ExecTrace) (a b : Participant) (ikA ikB spk pq : Bytes)
    (j : Nat) :
    ((aliceTr tr₀ a b ikA ikB spk pq).at? j : Option DY.Random.ExecEntryT) =
      if j = tr₀.length + 2 then some (RndE 32)
      else if j = tr₀.length + 1 then some (RndE 32)
      else if j = tr₀.length then some (RndE 32)
      else tr₀.at? j := by
  dsimp only [aliceTr, aliceTrOpt]
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.Random.ExecEntryT) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc, Nat.reduceAdd]

private theorem aliceTr_at?_trEv (tr₀ : ExecTrace) (a b : Participant) (ikA ikB spk pq : Bytes)
    (j : Nat) :
    ((aliceTr tr₀ a b ikA ikB spk pq).at? j : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      if j = tr₀.length + 6 then
        some (EvT (.InitSession a b (DY.DiffieHellman.dhPk (rnd (tr₀.length + 2) 32))
          (Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt tr₀ ikA ikB spk pq none).spk))
      else tr₀.at? j := by
  dsimp only [aliceTr, aliceTrOpt]
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc, Nat.reduceAdd]

theorem aliceTr_exposures_nil (tr₀ : ExecTrace) (a b : Participant) (ikA ikB spk pq : Bytes) :
    exposures tr₀ (aliceTr tr₀ a b ikA ikB spk pq) = [] := by
  set trA := aliceTr tr₀ a b ikA ikB spk pq
  have hlen : trA.length = tr₀.length + 9 := by
    simp only [trA, aliceTrOpt, length_append_eq, Nat.add_assoc]
  unfold exposures newIndices; rw [hlen, Nat.add_sub_cancel_left]
  have hpq : (List.range' tr₀.length 9).filterMap (pqExposureAt trA) = [] :=
    List.filterMap_eq_nil_iff.mpr fun j hj => by
      rw [List.mem_range'_1] at hj; unfold pqExposureAt
      rw [DY.Trace.getEventAt_eq_1]; dsimp only [trA]; rw [aliceTr_pqxdhEvent_eq]
      by_cases h5 : j = tr₀.length + 5
      · rw [if_pos' h5]
      · rw [if_neg' h5, at?_ge_length_eq tr₀ hj.1]
  have htr : (List.range' tr₀.length 9).filterMap (trExposureAt trA) = [] :=
    List.filterMap_eq_nil_iff.mpr fun j hj => by
      rw [List.mem_range'_1] at hj; unfold trExposureAt
      rw [DY.Trace.getEventAt_eq_1]; dsimp only [trA]; rw [aliceTr_at?_trEv]
      by_cases h6 : j = tr₀.length + 6
      · rw [if_pos' h6]
      · rw [if_neg' h6, at?_ge_length_eq tr₀ hj.1]
  rw [hpq, htr]; rfl

theorem aliceTr_newRandoms_map (tr₀ : ExecTrace) (a b : Participant) (ikA ikB spk pq : Bytes) :
    (newRandoms tr₀ (aliceTr tr₀ a b ikA ikB spk pq)).map (·.1) =
      [randTerm tr₀.length 32, randTerm (tr₀.length + 1) 32, randTerm (tr₀.length + 2) 32] := by
  set trA := aliceTr tr₀ a b ikA ikB spk pq
  have hlen : trA.length = tr₀.length + 9 := by
    simp only [trA, aliceTrOpt, length_append_eq, Nat.add_assoc]
  unfold newRandoms newIndices; rw [hlen, Nat.add_sub_cancel_left]
  have hstep : ∀ k, (if tr₀.length + k = tr₀.length + 2 then some (RndE 32)
      else if tr₀.length + k = tr₀.length + 1 then some (RndE 32)
      else if tr₀.length + k = tr₀.length then some (RndE 32)
      else (tr₀.at? (tr₀.length + k) : Option DY.Random.ExecEntryT)) =
      if k < 3 then some (RndE 32) else none := fun k => by
    have hnone := at?_ge_length_eq (E := DY.Random.ExecEntryT) tr₀ (Nat.le_add_right tr₀.length k)
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp only [Nat.add_left_cancel_iff, Nat.add_eq_left, Nat.reduceEqDiff,
        show ¬ (k + 3 < 3) by omega, ↓reduceIte, hnone]
  change (([tr₀.length + 0, tr₀.length + 1, tr₀.length + 2, tr₀.length + 3, tr₀.length + 4,
    tr₀.length + 5, tr₀.length + 6, tr₀.length + 7, tr₀.length + 8] : List Nat).filterMap _).map _ = _
  dsimp only [List.filterMap, trA]
  simp only [aliceTr_at?_rnd, hstep, Nat.reduceLT, ↓reduceIte, ite_self, Option.map, List.map]
  rfl

private theorem bind_inv_same {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} {b : β} {P : α → Prop}
    (hx : ∀ a, (x.run tr).1 = some a → P a ∧ (x.run tr).2.val = tr)
    (h : ((x >>= f).run tr).1 = some b) :
    ∃ a, P a ∧ ((f a).run tr).1 = some b := by
  obtain ⟨a, _, ha, htr, hf, _⟩ := bind_some_inv h
  obtain ⟨hp, htr'⟩ := hx a ha; rw [htr'] at htr; subst htr; exact ⟨a, hp, hf⟩

private theorem bind_guard_same {p : Prop} [Decidable p] {β : Type} {f : Unit → Traceful β}
    {tr : ExecTrace} {b : β} (h : ((_root_.guard p >>= f).run tr).1 = some b) :
    p ∧ ((f ()).run tr).1 = some b := by
  obtain ⟨⟨⟩, _, hg, htr, hf, _⟩ := bind_some_inv h
  have hp := guard_some_inv hg; rw [_root_.guard, if_pos' hp, Traceful.run_pure] at htr; subst htr
  exact ⟨hp, hf⟩

private theorem bind_lookup_same {β : Type} {p : Participant} {i : Nat}
    {f : Bytes × Bytes → Traceful β} {tr : ExecTrace} {b : β}
    (h : ((DY.Libsignal.PQXDH.lookupIdentity p i >>= f).run tr).1 = some b) :
    ∃ ik vk hon, tr.at? i = some (EvP (.IdentityRegistered p ik vk hon)) ∧
      ((f (ik, vk)).run tr).1 = some b := by
  obtain ⟨⟨ik, vk⟩, _, hl, htr, hf, _⟩ := bind_some_inv h
  obtain ⟨hon, ha, htr'⟩ := lookupIdentity_some_inv hl; rw [htr'] at htr; subst htr
  exact ⟨ik, vk, hon, ha, hf⟩

private theorem bind_recvMsg_same {β : Type} {i : Nat}
    {f : TRSignalMsg → Traceful β} {tr : ExecTrace} {b : β}
    (h : ((DY.Libsignal.TripleRatchet.receiveSignalMsg i >>= f).run tr).1 = some b) :
    ∃ msg raw, tr.at? i = some (NetE raw) ∧ parseTrSignalMsg raw = some msg ∧
      msg.version = DY.Libsignal.TripleRatchet.messageVersion ∧ ((f msg).run tr).1 = some b := by
  obtain ⟨msg, _, hm, htr, hf, _⟩ := bind_some_inv h
  obtain ⟨raw, ha, hp, hv, htr'⟩ := receiveSignalMsg_some_inv hm; rw [htr'] at htr; subst htr
  exact ⟨msg, raw, ha, hp, hv, hf⟩

theorem step0_aliceStart_core
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre₀ : List Step} {s₀ : Step} {ev : RunEvent} {v₀ : List VisEntry}
    {peer : CryptoVerification.SignalSession.Address} {bundle : String}
    (hb : r.bob = "bob") (hst_b1 : setupTrace r = b1_setupTr4 "alice" "bob")
    (hinv₀ : ∀ x ∈ pre₀, x.cls = .invisible)
    (hp0 : ev.party = "alice") (hcmd0 : ev.cmd = .init peer bundle) (hex0 : ev.exit = some (0, []))
    (hb4 : DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte ev.input = some 0#8)
    (hrm₀ : RunMatches interp r S g (runSteps pre₀ (setupTrace r)) s₀ ev v₀ none) :
    let tr₀ := runSteps pre₀ (setupTrace r)
    ∃ spkPk spkSig pqPk pqSig,
      s₀.next tr₀ = aliceTr tr₀ "alice" "bob" (randTerm 0 32)
        (DY.DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk ∧
      BytesMatchEntry interp r S g .recv ev.input
        ⟨.recv, [spkPk, spkSig, pqPk, pqSig], .bundle, none⟩ none ∧
      DrawsMatch interp r S g
        (aliceDraws (DY.Libsignal.Composed.Refinement.eventIdx
          DY.Libsignal.Composed.Refinement.isAliceDone tr₀ (s₀.next tr₀))
          [randTerm tr₀.length 32, randTerm (tr₀.length + 1) 32, randTerm (tr₀.length + 2) 32])
        ev.coins ∧
      v₀ = ⟨.recv, [spkPk, spkSig, pqPk, pqSig], .bundle, none⟩ ::
        aliceDraws (DY.Libsignal.Composed.Refinement.eventIdx
          DY.Libsignal.Composed.Refinement.isAliceDone tr₀ (s₀.next tr₀))
          [randTerm tr₀.length 32, randTerm (tr₀.length + 1) 32, randTerm (tr₀.length + 2) 32] := by
  set tr₀ := runSteps pre₀ (setupTrace r)
  obtain ⟨_, hparty, hfits, hpeer, hok, _, hv_eq, inp, drs, outs, hv_split,
    hinp, hdrs, houts, _, _⟩ := hrm₀
  rw [hp0] at hparty; rw [hcmd0] at hfits
  cases s₀ with
  | aliceStart a b idH regB bh =>
    obtain rfl : a = "alice" := Option.some.inj hparty
    dsimp only [Step.MatchesSetupPeer] at hpeer; rw [hb] at hpeer; subst hpeer
    have hok' : ((DY.Libsignal.Composed.aliceStart "alice" "bob" idH regB bh).run tr₀).1.isSome = true := by
      dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
    obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
      only [DY.Libsignal.Composed.aliceStart_eq_inline] at hrun
    obtain ⟨_, _, hhs, _, _⟩ := bind_some_inv hrun
    unfold DY.Libsignal.PQXDH.aliceHandshake at hhs
    obtain ⟨ikA, hat_ik, hhs⟩ := bind_inv_same (fun _ => getKey_some_inv) hhs
    obtain ⟨ikBPk, vkB, honB, hat_reg, hhs⟩ := bind_lookup_same hhs
    obtain ⟨spkPk, hat_spk, hhs⟩ := bind_inv_same (fun _ => receiveMessage_some_inv) hhs
    obtain ⟨spkSig, hat_ss, hhs⟩ := bind_inv_same (fun _ => receiveMessage_some_inv) hhs
    obtain ⟨pqPk, hat_pq, hhs⟩ := bind_inv_same (fun _ => receiveMessage_some_inv) hhs
    obtain ⟨pqSig, hat_ps, hhs⟩ := bind_inv_same (fun _ => receiveMessage_some_inv) hhs
    obtain ⟨hv1, hhs⟩ := bind_guard_same hhs
    obtain ⟨hv2, hhs⟩ := bind_guard_same hhs
    have hikA_eq : ikA = randTerm 0 32 := by
      have h := hat_ik; dsimp only [tr₀] at h
      rw [runSteps_invisible_at?_pqxdhState hinv₀, hst_b1] at h
      rcases setupTr4_pqxdhState_cases h with ⟨_, hst⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact congrArg PQXDHState.sk hst
      all_goals exact absurd h0 (by decide)
    subst hikA_eq
    have hikB_eq : ikBPk = DY.DiffieHellman.dhPk (randTerm 5 32) := by
      have hat_ev : tr₀.getEventAt DY.Libsignal.PQXDH.PQXDHEvent regB =
          some (.IdentityRegistered "bob" ikBPk vkB honB) := by rw [DY.Trace.getEventAt_eq_1, hat_reg]
      dsimp only [tr₀] at hat_ev
      rw [runSteps_invisible_getEventAt_pqxdh hinv₀, hst_b1, DY.Trace.getEventAt_eq_1,
          setupTr4_pqxdhEvent_eq] at hat_ev
      by_cases h18 : regB = 18 <;> simp [h18, EvP] at hat_ev
      by_cases h12 : regB = 12 <;> simp [h12] at hat_ev
      by_cases h6 : regB = 6 <;> simp [h6] at hat_ev
      · exact hat_ev.1.symm
      · by_cases h1 : regB = 1 <;> simp [h1] at hat_ev
    subst hikB_eq
    have hopk_none : bh.opk = none := by
      cases hopk_bh : bh.opk with
      | none => rfl
      | some oi =>
        rw [hopk_bh] at hhs; dsimp only at hhs
        obtain ⟨_, _, hopk_m, _, _, _⟩ := bind_some_inv hhs
        obtain ⟨hat_opk, _⟩ := receiveMessage_some_inv hopk_m
        dsimp only [stepView] at hv_eq
        rw [ite_eq_left_iff.mpr (fun h => absurd hok h)] at hv_eq
        dsimp only [aliceVis] at hv_eq; rw [List.cons_append] at hv_eq
        rw [(List.cons.inj (hv_split.symm.trans hv_eq)).1, hopk_bh] at hinp
        simp only [BytesMatchEntry, received, Option.toList, List.cons_append, List.nil_append,
          List.filterMap, getMessageSentAt_of_at?_net hat_spk, getMessageSentAt_of_at?_net hat_ss,
          getMessageSentAt_of_at?_net hat_pq, getMessageSentAt_of_at?_net hat_ps,
          getMessageSentAt_of_at?_net hat_opk, PreKeyBundleLayoutMatches] at hinp
        rw [hinp.2.2.1] at hb4; cases hb4
    rw [hopk_none] at hhs; dsimp only at hhs
    obtain ⟨_, _, _, htr_p, hhs, _⟩ := bind_some_inv hhs; rw [Traceful.run_pure] at htr_p; subst htr_p
    obtain ⟨_, _, _, htr_ek, hhs, _⟩ := bind_some_inv hhs; rw [(Runs.genRand tr₀ 32).2] at htr_ek; subst htr_ek
    obtain ⟨hlow_b, _⟩ := bind_guard_same hhs
    have hlow : DY.Libsignal.PQXDH.x25519LowOrder spkPk = false := by
      cases hx : DY.Libsignal.PQXDH.x25519LowOrder spkPk <;> simp [hx] at hlow_b ⊢
    have hnext0 : (Step.aliceStart "alice" "bob" idH regB bh).next tr₀ =
        aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk := by
      dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
      exact (Runs.aliceStart hat_ik hat_reg hat_spk hat_ss hat_pq hat_ps hv1 hv2 hopk_none hlow).2
    have houts0_nil : outs = [] := by
      unfold DY.Libsignal.Composed.Refinement.OutputsMatch at houts; rw [hex0, hcmd0] at houts; exact houts
    subst houts0_nil; rw [List.append_nil] at hv_split
    dsimp only [stepView] at hv_eq
    rw [ite_eq_left_iff.mpr (fun h => absurd hok h), hnext0, aliceTr_exposures_nil, List.append_nil] at hv_eq
    dsimp only [aliceVis] at hv_eq
    rw [hopk_none, Option.toList, List.append_nil, aliceTr_newRandoms_map] at hv_eq
    simp only [received, List.filterMap, getMessageSentAt_of_at?_net hat_spk,
      getMessageSentAt_of_at?_net hat_ss, getMessageSentAt_of_at?_net hat_pq,
      getMessageSentAt_of_at?_net hat_ps] at hv_eq
    obtain ⟨hinp_eq, hdrs_eq⟩ := List.cons.inj (hv_split.symm.trans hv_eq)
    rw [hinp_eq] at hinp; rw [hdrs_eq] at hdrs
    unfold DY.Libsignal.Composed.Refinement.inputKind at hinp; rw [hcmd0] at hinp
    exact ⟨spkPk, spkSig, pqPk, pqSig, hnext0, hinp, hnext0.symm ▸ hdrs, hnext0.symm ▸ hv_eq⟩
  | _ => cases hfits

theorem step2_bobStart_core
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr₂ : ExecTrace} {s₂ : Step} {ev : RunEvent} {v₂ : List VisEntry}
    {initIds : Option BundlePreKeyIds} {peer : CryptoVerification.SignalSession.Address}
    {p : PreKeyFields}
    (ha : r.alice = "alice") (htr₂_bobDone : bobDoneBaseKeys tr₂ = [])
    (htr₂_pqState : ∀ i, (tr₂.at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) =
      (b1_setupTr4 "alice" "bob").at? i)
    (htr₂_regA : ∀ i ik vk hon,
      (tr₂.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
        some (EvP (.IdentityRegistered "alice" ik vk hon)) →
      ik = DY.DiffieHellman.dhPk (randTerm 0 32))
    (hp_ev : ev.party = "bob") (hcmd_ev : ev.cmd = .recv peer)
    (hp_parse : parsePreKeyWire ev.input = some p) (hp_cnt : p.inner.counter = 0)
    (hrm₂ : RunMatches interp r S g tr₂ s₂ ev v₂ initIds) :
    ∃ (ek₂ ct₂ : Bytes) (keys₂ : HandshakeKeys) (t₂ : Bytes)
      (msg₂ : TRSignalMsg) (seed₂ pq₂ m₂ key₂ spqr'₂ : Bytes) (st'₂ stB₁ : TRState)
      (c₂ c'₂ : RecvChain) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (spqrIdx : UInt32),
      p.baseKey.take 33 = DY.Libsignal.Composed.Refinement.ecKey (gamma interp S g ek₂) ∧
      s₂.next tr₂ = bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ ∧
      tr₂.at? mh.ek = some (NetE ek₂) ∧ tr₂.at? mh.ct = some (NetE ct₂) ∧
      tr₂.at? mh.msg = some (NetE t₂) ∧ parseTrSignalMsg t₂ = some msg₂ ∧
      bobAgreement (randTerm 5 32) (randTerm 10 32) (randTerm 16 64) none
        (DY.DiffieHellman.dhPk (randTerm 0 32)) ek₂ ct₂ = some keys₂ ∧
      st'₂.spqr = DY.Spqr.spqrInit keys₂.pqr spqrB2A ∧
      DY.Spqr.spqrRecv st'₂.spqr msg₂.pqRatchet spqrIdx = some (spqr'₂, key₂) ∧
      stB₁.dhs = randTerm tr₂.length 32 ∧ stB₁.recv = [c'₂] ∧ c'₂.index = 1 := by
  obtain ⟨_, hparty, hfits, hpeer, hok, _, hv_eq, inp, _, _, hv_split, _, _, _, hrf, hpf⟩ := hrm₂
  rw [hp_ev] at hparty; rw [hcmd_ev] at hfits
  have hpf_p := hpf p hp_parse; rw [htr₂_bobDone] at hpf_p
  cases s₂ with
  | messageDecrypt _ _ _ _ _ => simp at hpf_p
  | messageDecryptSkipped _ _ _ _ _ _ => simp at hpf_p
  | bobStart b a kh regA mh pqH spqrIdx =>
    obtain rfl : b = "bob" := Option.some.inj hparty
    dsimp only [Step.MatchesSetupPeer] at hpeer; rw [ha] at hpeer; subst hpeer
    have hok' : ((DY.Libsignal.Composed.bobStart "bob" "alice" kh regA mh pqH spqrIdx).run tr₂).1.isSome = true := by
      dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
    obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
      only [DY.Libsignal.Composed.bobStart_eq_inline] at hrun
    obtain ⟨o_hs, tr_hs, hhs, htr_hs, hr1, _⟩ := bind_some_inv hrun
    have hhs_orig := hhs; unfold DY.Libsignal.PQXDH.bobHandshake at hhs
    obtain ⟨ikB, hat_ik, hhs⟩ := bind_inv_same (fun _ => getKey_some_inv) hhs
    obtain ⟨spkSk, hat_spk, hhs⟩ := bind_inv_same (fun _ => getKey_some_inv) hhs
    obtain ⟨pqsk, hat_pqk, hhs⟩ := bind_inv_same (fun _ => getKey_some_inv) hhs
    have hopk_none : kh.opk = none := by
      cases hopk_kh : kh.opk with
      | none => rfl
      | some _ =>
        rw [hopk_kh] at hhs; dsimp only at hhs
        obtain ⟨_, _, hopk_g, _, _, _⟩ := bind_some_inv hhs
        obtain ⟨hat_opk, _⟩ := getKey_some_inv hopk_g; rw [htr₂_pqState] at hat_opk
        rcases setupTr4_pqxdhState_cases hat_opk with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> cases hs
    rw [hopk_none] at hhs; dsimp only at hhs
    obtain ⟨opkSk, tr_opk, hopk_p, htr_opk, hhs, _⟩ := bind_some_inv hhs
    rw [Traceful.run_pure] at hopk_p htr_opk; injection hopk_p with hopk_p; subst opkSk tr_opk
    obtain ⟨ikAPk, vkA, honA, hat_reg, hhs⟩ := bind_lookup_same hhs
    obtain ⟨ek₂, hat_ek, hhs⟩ := bind_inv_same (fun _ => receiveMessage_some_inv) hhs
    obtain ⟨ct₂, hat_ct, hhs⟩ := bind_inv_same (fun _ => receiveMessage_some_inv) hhs
    obtain ⟨hcan, hhs⟩ := bind_guard_same hhs; dsimp only at hhs
    rcases hagree : bobAgreement ikB spkSk pqsk none ikAPk ek₂ ct₂ with _ | keys₂ <;> rw [hagree] at hhs
    · simp [Traceful.run_failure] at hhs
    · dsimp only at hhs
      have hikB_eq : ikB = randTerm 5 32 := by
        rcases setupTr4_pqxdhState_cases (htr₂_pqState _ ▸ hat_ik) with ⟨h0, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
        · exact absurd h0 (by decide)
        · exact congrArg PQXDHState.sk hs
        all_goals cases hs
      have hspk_eq : spkSk = randTerm 10 32 := by
        rcases setupTr4_pqxdhState_cases (htr₂_pqState _ ▸ hat_spk) with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> cases hs; rfl
      have hpqsk_eq : pqsk = randTerm 16 64 := by
        rcases setupTr4_pqxdhState_cases (htr₂_pqState _ ▸ hat_pqk) with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> cases hs; rfl
      have hikA_eq : ikAPk = DY.DiffieHellman.dhPk (randTerm 0 32) := htr₂_regA _ _ _ _ hat_reg
      subst hikB_eq hspk_eq hpqsk_eq hikA_eq
      have hh_runs := Runs.bobHandshake hat_ik hat_spk hat_pqk hopk_none hat_reg hat_ek hat_ct hcan hagree
      rw [Option.some.inj (hhs_orig.symm.trans hh_runs.1), htr_hs.symm.trans hh_runs.2] at hr1
      obtain ⟨msg₂, t₂, hat_msg, hparse₂, hver₂, hr2⟩ := bind_recvMsg_same hr1
      set st0 := bobSt0 "alice" (randTerm 5 32) (randTerm 10 32) (DY.DiffieHellman.dhPk (randTerm 0 32)) keys₂ msg₂
      obtain ⟨⟨st'₂, c₂, _⟩, tr_erc, herc, htr_erc, hr3, _⟩ := bind_some_inv hr2
      have hlow₂ : DY.Libsignal.TripleRatchet.x25519LowOrder msg₂.ratchetKey = false := by
        cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder msg₂.ratchetKey
        · rfl
        · rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc
          unfold recvChainFor findRecvChain at herc; dsimp only [List.find?] at herc
          rw [hlo] at herc; simp [Traceful.run_failure] at herc
      have herc_runs := Runs.ensureReceiverChain_ratchet (tr := tr₂) (st := st0) (pk := msg₂.ratchetKey) rfl hlow₂
      have herc_pair := Option.some.inj (herc.symm.trans herc_runs.1)
      have hrs₂ : ratchetState st0 msg₂.ratchetKey (rnd tr₂.length 32) = (st'₂, c₂) :=
        Prod.ext (congrArg Prod.fst herc_pair).symm (congrArg (fun x => x.2.1) herc_pair).symm
      rw [htr_erc.symm.trans herc_runs.2] at hr3; dsimp only at hr3
      rcases hcons₂ : consumeMessageKey c₂ msg₂.counter with _ | ⟨seed₂, c'₂⟩ <;> rw [hcons₂] at hr3
      · simp [Traceful.run_failure] at hr3
      · dsimp only at hr3
        rcases hrecv₂ : DY.Spqr.spqrRecv st'₂.spqr msg₂.pqRatchet spqrIdx with _ | ⟨spqr'₂, key₂⟩ <;> rw [hrecv₂] at hr3
        · simp [Traceful.run_failure] at hr3
        · dsimp only at hr3
          obtain ⟨_, tr_k2, _, htr_k2, hr4, _⟩ := bind_some_inv hr3; rw [(Runs.sendMessage _ _).2] at htr_k2; subst htr_k2
          obtain ⟨pq₂, hat_pq₂, hr5⟩ := bind_inv_same (fun _ => receiveMessage_some_inv) hr4
          obtain ⟨m₂, _, hvmd, _, _, _⟩ := bind_some_inv hr5
          unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at hvmd
          obtain ⟨hmac₂, hdec_r⟩ := bind_guard_same hvmd
          have hdec₂ : DY.SymEnc.symDec (trMsgKeys pq₂ seed₂).cipherKey (trMsgKeys pq₂ seed₂).iv msg₂.ciphertext = some m₂ := by
            rcases hd : DY.SymEnc.symDec _ _ msg₂.ciphertext with _ | x <;> rw [hd] at hdec_r
            · simp [errToOption] at hdec_r
            · simp [errToOption] at hdec_r; exact congrArg some hdec_r
          set stB₁ : TRState := { st'₂ with recv := setRecvChain st'₂.recv c'₂, spqr := spqr'₂ }
          have hruns₂ := Runs.bobStart hat_ik hat_spk hat_pqk hopk_none hat_reg hat_ek hat_ct hcan hagree
            hat_msg hparse₂ hver₂ hlow₂ hrs₂ hcons₂ hrecv₂ hat_pq₂ hmac₂ hdec₂ (stOut := stB₁) rfl
          dsimp only [stepView] at hv_eq
          rw [ite_eq_left_iff.mpr (fun h => absurd hok h),
            show bobOpkPk "bob" kh tr₂ = none by simp [bobOpkPk, hopk_none]] at hv_eq
          dsimp only [bobVis, Option.toList] at hv_eq
          simp only [received, List.filterMap, getMessageSentAt_of_at?_net hat_ek,
            getMessageSentAt_of_at?_net hat_ct, getMessageSentAt_of_at?_net hat_msg,
            List.append_nil, List.cons_append] at hv_eq
          rw [(List.cons.inj (hv_split.symm.trans hv_eq)).1] at hrf
          dsimp only [ReadsFaithfully] at hrf
          obtain ⟨_, _, _, ⟨p'', hp''_parse, hp_ek', _, _, _⟩, p', hp'_parse,
            ⟨msg₂', hparse₂', _, _, _, _, _, _, hfi_cnt, _⟩⟩ := hrf
          cases hp'_parse.symm.trans hp_parse; cases hp''_parse.symm.trans hp_parse
          cases hparse₂'.symm.trans hparse₂
          have hcnt₀ : msg₂.counter = 0 := by
            rw [hp_cnt] at hfi_cnt; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hfi_cnt)
          have hst'₂_eq : st'₂ = (ratchetState st0 msg₂.ratchetKey (rnd tr₂.length 32)).1 :=
            (Prod.mk.inj hrs₂.symm).1
          have hc₂_def : c₂ =
              { ratchetKey := msg₂.ratchetKey
                chainKey := (createChain keys₂.rk msg₂.ratchetKey (randTerm 10 32)).2
                index := 0, rIdx := 2 } := (Prod.mk.inj hrs₂.symm).2
          have hc'₂_pair := consumeMessageKey_zero_eq (by rw [hc₂_def]) hcnt₀ hcons₂
          refine ⟨ek₂, ct₂, keys₂, t₂, msg₂, seed₂, pq₂, m₂, key₂, spqr'₂, st'₂, stB₁, c₂, c'₂,
            mh, spqrIdx, hp_ek', ?_, hat_ek, hat_ct, hat_msg, hparse₂, hagree,
            by rw [hst'₂_eq]; rfl, hrecv₂, by dsimp only [stB₁]; rw [hst'₂_eq]; rfl,
            by dsimp only [stB₁]; rw [hst'₂_eq]
               dsimp only [ratchetState, st0, bobSt0, setRecvChain, maxReceiverChains]
               simp [show c'₂.ratchetKey = msg₂.ratchetKey by rw [(Prod.mk.inj hc'₂_pair).2, hc₂_def]],
            by rw [(Prod.mk.inj hc'₂_pair).2]⟩
          dsimp only [Step.next, Step.toInput]; erw [stepIn_next, hruns₂.2]
          dsimp only [bobTr0, skipTr]; rw [hcnt₀, show c₂.index = 0 by rw [hc₂_def]]
          simp [DY.Libsignal.TripleRatchet.logSkippedKeys, Traceful.run_pure]
  | _ => cases hfits

theorem messageDecrypt_inv_gen
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {me : Participant} {stH msgH pqH : Nat} {idx : UInt32}
    {ev : RunEvent} {vis : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hrm : RunMatches interp r S g tr (Step.messageDecrypt me stH msgH pqH idx) ev vis initIds) :
    ∃ st raw msg,
      me = ev.party ∧ tr.at? stH = some (StT me st) ∧ tr.at? msgH = some (NetE raw) ∧
      parseTrSignalMsg raw = some msg ∧
      ReadsFaithfully interp r S g tr
        ⟨.recv, [raw], if runWrapped ev then .preKeyInner (sessionBaseKeys tr stH) else .whisper, none⟩
        ev.input ∧
      ((∃ c seed c' pq, findRecvChain st.recv msg.ratchetKey = some c ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          msg.mac = computeMac (trMsgKeys pq seed).macKey st.peerIk st.myIk msg.wire) ∨
       (∃ st' c seed c' pq, findRecvChain st.recv msg.ratchetKey = none ∧
          ratchetState st msg.ratchetKey (rnd tr.length 32) = (st', c) ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire)) := by
  obtain ⟨_, hparty, _, _, hok, _, hv_eq, inp, _, _, hv_split, _, _, _, hrf, _⟩ := hrm
  have hok' : ((DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqH idx).run tr).1.isSome = true := by
    dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
  obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline] at hrun
  obtain ⟨st, hat_st, hr1⟩ := bind_inv_same (fun _ => getLocalState_tr_some_inv) hrun
  obtain ⟨msg, raw, hat_msg, hparse, _, hr2⟩ := bind_recvMsg_same hr1
  dsimp only [stepView] at hv_eq
  rw [ite_eq_left_iff.mpr (fun h => absurd hok h)] at hv_eq
  dsimp only [decVis] at hv_eq; rw [getMessageSentAt_of_at?_net hat_msg] at hv_eq
  simp only [Option.map, Option.toList, List.cons_append] at hv_eq
  have hinp_eq := (List.cons.inj (hv_split.symm.trans hv_eq)).1; subst hinp_eq
  obtain ⟨⟨st', c, _⟩, _, herc, _, hr3, _⟩ := bind_some_inv hr2; dsimp only at hr3
  rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> rw [hcons] at hr3
  · simp [Traceful.run_failure] at hr3
  · dsimp only at hr3
    rcases hrecv : DY.Spqr.spqrRecv st'.spqr msg.pqRatchet idx with _ | ⟨_, _⟩ <;> rw [hrecv] at hr3
    · simp [Traceful.run_failure] at hr3
    · dsimp only at hr3
      obtain ⟨_, _, _, _, hr4, _⟩ := bind_some_inv hr3
      obtain ⟨pq, _, _, _, hr5, _⟩ := bind_some_inv hr4
      obtain ⟨_, _, hvmd, _, _, _⟩ := bind_some_inv hr5
      unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at hvmd
      obtain ⟨hmac, _⟩ := bind_guard_same hvmd
      refine ⟨st, raw, msg, Option.some.inj hparty, hat_st, hat_msg, hparse, hrf, ?_⟩
      rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc
      unfold recvChainFor at herc
      rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c0 <;> rw [hfind] at herc
      · dsimp only at herc
        by_cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey
        · rw [if_pos' hlo] at herc; simp [Traceful.run_failure] at herc
        · have hlo_f : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false := by
            cases hx : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey <;> simp [hx] at hlo ⊢
          have herc_rat := (Runs.ensureReceiverChain_ratchet (tr := tr) hfind hlo_f).1
          rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc_rat
          unfold recvChainFor at herc_rat; rw [hfind] at herc_rat; dsimp only at herc_rat
          have hpair := Option.some.inj (herc.symm.trans herc_rat)
          injection hpair with hst' hp2; injection hp2 with hc _
          exact .inr ⟨st', c, seed, c', pq, rfl, Prod.ext hst'.symm hc.symm, hcons, hmac⟩
      · dsimp only at herc; rw [Traceful.run_pure] at herc; injection herc with hpair
        injection hpair with hst' hp2; injection hp2 with hc _; subst hst' hc
        exact .inl ⟨c0, seed, c', pq, rfl, hcons, hmac⟩

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.StepPin7003Kit
