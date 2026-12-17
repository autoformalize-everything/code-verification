/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.ProofHubsPure -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.ModelBridge
public import Symbolic.Proofs.Swarm.CREF.OooPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Refinement.RecordBytesBridge
public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Session Initiation Trace and Postcondition Lemmas

Trace evaluation and visible-entry lemmas for `aliceStart`, concretization of `aliceAgreement`
under `gamma`, pending-record serialization (`recordBytes_sessionToRecordRecPending`), and the
initial state invariants `aliceStart_stateRel_pending` and `trKeyShape_aliceStartState`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.COMPOSED

/-! ## `aliceStart` trace evaluation and visible entries -/

/-- Initial `TRState` stored by `aliceStart` at `tr.length + 8` after `aliceHandshake` returns `o`. -/
@[expose] def aliceStartState (tr : ExecTrace) (b : DY.Participant) (o : PQXDH.AliceHandshakeOut) :
    TripleRatchet.TRState :=
  let dhsA := randTerm (tr.length + 2) 32
  let (rkA, cksA) := DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA
  { peer := b, myIk := PQXDH.serializedIk o.ikA, peerIk := PQXDH.serializedIk o.ikB,
    rk := rkA, dhs := dhsA, cks := cksA, ns := 0, pn := 0,
    sid := Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk,
    initiator := true, rIdx := 1,
    recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
    spqr := DY.Spqr.spqrInit o.keys.pqr TripleRatchet.spqrA2B }

/-- The 9-entry extension produced by `aliceStart a b idStateIdx regIdxB h` on `tr` when
`aliceHandshake` returns `some o`. -/
@[expose] def aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) : ExecTrace :=
  let dhsA := randTerm (tr.length + 2) 32
  let stA := aliceStartState tr b o
  ((((((((tr.append (RndE 32)).append (RndE 32)).append (RndE 32)).append (NetE o.ek)).append
    (NetE o.ct)).append
    (EvE (PQXDH.PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (DY.ProtocolEvent.ExecEntryT.mk
      (TripleRatchet.TREvent.InitSession a b (DY.DiffieHellman.dhPk dhsA) o.spk))).append
    (DY.ProtocolEvent.ExecEntryT.mk
      (ComposedEvent.HandshakeSession (stA.sessionInfo a) (tr.length + 5)))).append
    (DY.PersistentGlobalState.State.ExecEntryT.mk
      ({ participant := a, state := stA } : DY.PersistentLocalState.LocalState TripleRatchet.TRState))

@[simp] private theorem length_append_entry {T : Type} [ExecTraceTypes.Has T]
    (tr : ExecTrace) (x : T) : (tr.append x).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem length_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    (aliceStartTrOfOut tr a b o).length = tr.length + 9 := by
  simp only [aliceStartTrOfOut, length_append_entry]

theorem bind_aliceHandshake_at' {Inv : ExecTrace → Prop} {α : Type}
    (a b : DY.Participant) (idStateIdx regIdxB : Nat) (bh : PQXDH.BundleHandles)
    {f : PQXDH.AliceHandshakeOut → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (habort : Inv (tr.append (RndE 32)))
    (hf : ∀ (ikA ikB vkB spk spkSig pqpk pqpkSig : DY.Bytes) (opk : Option DY.Bytes) (honest : Bool),
      CompTrace.PQXDHStoredAt tr a { kind := .identity, sk := ikA } idStateIdx →
      tr.EventLoggedAt (PQXDH.PQXDHEvent.IdentityRegistered b ikB vkB honest) regIdxB →
      CompTrace.NetMsgAt spk bh.spk tr →
      CompTrace.NetMsgAt spkSig bh.spkSig tr →
      CompTrace.NetMsgAt pqpk bh.pqpk tr →
      CompTrace.NetMsgAt pqpkSig bh.pqpkSig tr →
      ((bh.opk = none ∧ opk = none) ∨
        (∃ idx u, bh.opk = some idx ∧ opk = some u ∧ CompTrace.NetMsgAt u idx tr)) →
      Inv ((f (CompTrace.aliceOut tr ikA ikB spk pqpk opk)).run
        ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((PQXDH.aliceHandshake a b idStateIdx regIdxB bh >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_getKey_at a idStateIdx .identity tr hInv fun ikA hstA => ?_
  rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_lookupIdentity_at b regIdxB tr hInv fun ikB vkB honest hregB => ?_
  rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_receiveMessage_at bh.spk tr hInv fun spk hspk _ => ?_
  rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_receiveMessage_at bh.spkSig tr hInv fun spkSig hspkSig _ => ?_
  rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_receiveMessage_at bh.pqpk tr hInv fun pqpk hpq _ => ?_
  rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_receiveMessage_at bh.pqpkSig tr hInv fun pqpkSig hpqSig _ => ?_
  rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_guardP_at _ tr hInv fun _ => ?_
  rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_guardP_at _ tr hInv fun _ => ?_
  rcases hbh : bh.opk with _ | opkIdx
  · change Inv ((((Pure.pure none : Traceful (Option DY.Bytes)) >>=
      CompTrace.aliceHandshakeJp ikA ikB spk pqpk >>= f).run tr).2.val)
    rw [CompTrace.run_bind_assoc_snd, CompTrace.run_pure_bind_snd]
    exact CompTrace.bind_aliceHandshakeJp_at ikA ikB spk pqpk none tr habort fun _ _ =>
      hf _ _ _ _ _ _ _ none _ hstA hregB hspk hspkSig hpq hpqSig (Or.inl ⟨hbh, rfl⟩)
  · change Inv ((((DY.Network.receiveMessage opkIdx >>= fun o =>
      (Pure.pure (some o) : Traceful (Option DY.Bytes)) >>=
        CompTrace.aliceHandshakeJp ikA ikB spk pqpk) >>= f).run tr).2.val)
    rw [CompTrace.run_bind_assoc_snd]
    refine CompTrace.bind_receiveMessage_at opkIdx tr hInv fun u hopk _ => ?_
    rw [CompTrace.run_bind_assoc_snd, CompTrace.run_pure_bind_snd]
    exact CompTrace.bind_aliceHandshakeJp_at ikA ikB spk pqpk (some u) tr habort fun _ _ =>
      hf _ _ _ _ _ _ _ (some u) _ hstA hregB hspk hspkSig hpq hpqSig
        (Or.inr ⟨opkIdx, u, hbh, rfl, hopk⟩)

theorem aliceStart_next_cases (a b : DY.Participant) (idStateIdx regIdxB : Nat)
    (bh : PQXDH.BundleHandles) (shown : Nat) (tr : ExecTrace) :
    (Move.aliceStart a b idStateIdx regIdxB bh shown).next tr = tr ∨
    (Move.aliceStart a b idStateIdx regIdxB bh shown).next tr = tr.append (RndE 32) ∨
    ∃ (ikA ikB vkB spk spkSig pqpk pqpkSig : DY.Bytes) (opk : Option DY.Bytes) (honest : Bool),
      CompTrace.PQXDHStoredAt tr a { kind := .identity, sk := ikA } idStateIdx ∧
      tr.EventLoggedAt (PQXDH.PQXDHEvent.IdentityRegistered b ikB vkB honest) regIdxB ∧
      CompTrace.NetMsgAt spk bh.spk tr ∧
      CompTrace.NetMsgAt spkSig bh.spkSig tr ∧
      CompTrace.NetMsgAt pqpk bh.pqpk tr ∧
      CompTrace.NetMsgAt pqpkSig bh.pqpkSig tr ∧
      ((bh.opk = none ∧ opk = none) ∨
        (∃ idx u, bh.opk = some idx ∧ opk = some u ∧ CompTrace.NetMsgAt u idx tr)) ∧
      (Move.aliceStart a b idStateIdx regIdxB bh shown).next tr =
        aliceStartTrOfOut tr a b (CompTrace.aliceOut tr ikA ikB spk pqpk opk) := by
  generalize hx : (Move.aliceStart a b idStateIdx regIdxB bh shown).next tr = t
  rw [b5_aliceStart_next] at hx; sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline] at hx
  revert hx
  refine bind_aliceHandshake_at' (Inv := fun tr' => tr' = t → _) a b idStateIdx regIdxB bh tr ?_ ?_ ?_
  · exact fun h => Or.inl h.symm
  · exact fun h => Or.inr (Or.inl h.symm)
  · intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h
    refine Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h.symm.trans ?_⟩)
    dsimp only [aliceStartTrOfOut, aliceStartState, TripleRatchet.traceLength, randTerm]
    simp only [DY.Random.genRand_eq_1, DY.Network.sendMessage_eq_1, DY.ProtocolEvent.logEvent_eq_1,
      DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure,
      DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]

local macro "at?_tr9_tac" : tactic =>
  `(tactic| (dsimp only [aliceStartTrOfOut]
             repeat (rw [at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp [length_append_entry])]; rfl))

theorem getMessageSentAt_ek_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    (aliceStartTrOfOut tr a b o).getMessageSentAt (tr.length + 3) = some o.ek := by
  simp only [DY.Trace.getMessageSentAt_eq_1]
  rw [show ((aliceStartTrOfOut tr a b o).at? (tr.length + 3) : Option DY.Network.ExecEntryT) =
    some (NetE o.ek) by at?_tr9_tac]

theorem getMessageSentAt_ct_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    (aliceStartTrOfOut tr a b o).getMessageSentAt (tr.length + 4) = some o.ct := by
  simp only [DY.Trace.getMessageSentAt_eq_1]
  rw [show ((aliceStartTrOfOut tr a b o).at? (tr.length + 4) : Option DY.Network.ExecEntryT) =
    some (NetE o.ct) by at?_tr9_tac]

theorem getLocalState_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    ((DY.PersistentLocalState.getLocalState a (tr.length + 8) :
      Traceful TripleRatchet.TRState).run (aliceStartTrOfOut tr a b o)).1 =
      some (aliceStartState tr b o) := by
  rw [CompTrace.getLocalState_tr_fst,
    show ((aliceStartTrOfOut tr a b o).at? (tr.length + 8) : Option CompTrace.TRStEntry) =
      some (CompTrace.TRStE a (aliceStartState tr b o)) by at?_tr9_tac]
  simp

theorem isCurrentSnapshot_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    TripleRatchet.isCurrentSnapshot (aliceStartTrOfOut tr a b o) (tr.length + 8) = true := by
  have hat : ((aliceStartTrOfOut tr a b o).at? (tr.length + 8) : Option CompTrace.TRStEntry) =
      some (CompTrace.TRStE a (aliceStartState tr b o)) := by at?_tr9_tac
  have hsub : (aliceStartTrOfOut tr a b o).length - (tr.length + 8 + 1) = 0 := by
    rw [length_aliceStartTrOfOut]; omega
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]; rw [hat, hsub]; rfl

theorem newIndices_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    newIndices tr (aliceStartTrOfOut tr a b o) =
      [tr.length, tr.length + 1, tr.length + 2, tr.length + 3, tr.length + 4,
       tr.length + 5, tr.length + 6, tr.length + 7, tr.length + 8] := by
  unfold newIndices; rw [length_aliceStartTrOfOut, Nat.add_sub_cancel_left]
  simp [List.range', Nat.add_assoc]

theorem newRandoms_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    newRandoms tr (aliceStartTrOfOut tr a b o) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32),
       (randTerm (tr.length + 2) 32, 32)] := by
  unfold newRandoms; rw [newIndices_aliceStartTrOfOut]
  let t := aliceStartTrOfOut tr a b o
  have h : (t.at? tr.length : Option DY.Random.ExecEntryT) = some (RndE 32) ∧
      (t.at? (tr.length + 1) : Option DY.Random.ExecEntryT) = some (RndE 32) ∧
      (t.at? (tr.length + 2) : Option DY.Random.ExecEntryT) = some (RndE 32) ∧
      (t.at? (tr.length + 3) : Option DY.Random.ExecEntryT) = none ∧
      (t.at? (tr.length + 4) : Option DY.Random.ExecEntryT) = none ∧
      (t.at? (tr.length + 5) : Option DY.Random.ExecEntryT) = none ∧
      (t.at? (tr.length + 6) : Option DY.Random.ExecEntryT) = none ∧
      (t.at? (tr.length + 7) : Option DY.Random.ExecEntryT) = none ∧
      (t.at? (tr.length + 8) : Option DY.Random.ExecEntryT) = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [t]; at?_tr9_tac)
  simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, RndE]

theorem getEventAt_pq_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    let tr' := aliceStartTrOfOut tr a b o
    tr'.getEventAt PQXDH.PQXDHEvent tr.length = none ∧
    tr'.getEventAt PQXDH.PQXDHEvent (tr.length + 1) = none ∧
    tr'.getEventAt PQXDH.PQXDHEvent (tr.length + 2) = none ∧
    tr'.getEventAt PQXDH.PQXDHEvent (tr.length + 3) = none ∧
    tr'.getEventAt PQXDH.PQXDHEvent (tr.length + 4) = none ∧
    tr'.getEventAt PQXDH.PQXDHEvent (tr.length + 5) =
      some (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) ∧
    tr'.getEventAt PQXDH.PQXDHEvent (tr.length + 6) = none ∧
    tr'.getEventAt PQXDH.PQXDHEvent (tr.length + 7) = none ∧
    tr'.getEventAt PQXDH.PQXDHEvent (tr.length + 8) = none := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [DY.Trace.getEventAt_eq_1]; at?_tr9_tac)

theorem getEventAt_tr_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    let tr' := aliceStartTrOfOut tr a b o
    tr'.getEventAt TripleRatchet.TREvent tr.length = none ∧
    tr'.getEventAt TripleRatchet.TREvent (tr.length + 1) = none ∧
    tr'.getEventAt TripleRatchet.TREvent (tr.length + 2) = none ∧
    tr'.getEventAt TripleRatchet.TREvent (tr.length + 3) = none ∧
    tr'.getEventAt TripleRatchet.TREvent (tr.length + 4) = none ∧
    tr'.getEventAt TripleRatchet.TREvent (tr.length + 5) = none ∧
    tr'.getEventAt TripleRatchet.TREvent (tr.length + 6) =
      some (.InitSession a b (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)) o.spk) ∧
    tr'.getEventAt TripleRatchet.TREvent (tr.length + 7) = none ∧
    tr'.getEventAt TripleRatchet.TREvent (tr.length + 8) = none := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [DY.Trace.getEventAt_eq_1]; at?_tr9_tac)

theorem eventIdx_isAliceDone_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    eventIdx isAliceDone tr (aliceStartTrOfOut tr a b o) = some (tr.length + 5) := by
  unfold eventIdx; rw [newIndices_aliceStartTrOfOut]
  obtain ⟨h0, h1, h2, h3, h4, h5, _, _, _⟩ := getEventAt_pq_aliceStartTrOfOut tr a b o
  simp [h0, h1, h2, h3, h4, h5, isAliceDone]

theorem exposures_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    exposures tr (aliceStartTrOfOut tr a b o) = [] := by
  unfold exposures pqExposureAt trExposureAt; rw [newIndices_aliceStartTrOfOut]
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := getEventAt_pq_aliceStartTrOfOut tr a b o
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩ := getEventAt_tr_aliceStartTrOfOut tr a b o
  simp [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

theorem vis_aliceStart_35 {a b : DY.Participant} {idStateIdx regIdxB : Nat}
    {h : PQXDH.BundleHandles} {tr : ExecTrace} {o : PQXDH.AliceHandshakeOut}
    (hnext : (Move.aliceStart a b idStateIdx regIdxB h 35).next tr = aliceStartTrOfOut tr a b o) :
    (Move.aliceStart a b idStateIdx regIdxB h 35).vis tr =
      (⟨.recv, received tr ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList),
        .bundle, none⟩ : VisEntry) ::
        (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  dsimp only [Move.vis]
  rw [hnext, exposures_aliceStartTrOfOut, List.append_nil]
  unfold aliceVis
  rw [newRandoms_aliceStartTrOfOut, eventIdx_isAliceDone_aliceStartTrOfOut]
  dsimp only [List.take, List.map, aliceDraws]
  rw [List.take_of_length_le (by simp [kyberCoinEntries])]

private theorem forall₂_append_split {α β : Type _} {R : α → β → Prop}
    {xs₁ ys₁ : List α} {xs₂ ys₂ : List β}
    (h : List.Forall₂ R (xs₁ ++ ys₁) (xs₂ ++ ys₂)) (hlen : xs₁.length = xs₂.length) :
    List.Forall₂ R xs₁ xs₂ ∧ List.Forall₂ R ys₁ ys₂ := by
  induction xs₁ generalizing xs₂ with
  | nil => cases xs₂ with | nil => exact ⟨.nil, h⟩ | cons _ _ => cases hlen
  | cons a as ih =>
    cases xs₂ with
    | nil => cases hlen
    | cons b bs =>
      cases h with
      | cons hab hrest =>
        have ⟨h1, h2⟩ := ih hrest (by simpa using hlen)
        exact ⟨.cons hab h1, h2⟩

theorem forall₂_append_cancel_left {α β : Type _} {R : α → β → Prop}
    {xs₁ ys₁ : List α} {xs₂ ys₂ : List β}
    (h : List.Forall₂ R (xs₁ ++ ys₁) (xs₂ ++ ys₂)) (hlen : xs₁.length = xs₂.length) :
    List.Forall₂ R ys₁ ys₂ := (forall₂_append_split h hlen).2

theorem forall₂_append_suffix_of_length_eq {α β : Type _} {R : α → β → Prop}
    {xs₁ ys₁ : List α} {xs₂ ys₂ : List β}
    (h : List.Forall₂ R (xs₁ ++ ys₁) (xs₂ ++ ys₂)) (hlen : ys₁.length = ys₂.length) :
    List.Forall₂ R ys₁ ys₂ := by
  have htot := h.length_eq; simp only [List.length_append] at htot
  exact forall₂_append_cancel_left h (by omega)

/-! ## Setup trace lookup and `aliceStart` visible-entry matching -/

local macro "pt_setup_at?_tac" : tactic =>
  `(tactic| (
    dsimp only [Bool.false_eq_true, ↓reduceIte, setupTr5, setupTr4, setupTr3, setupTr2, setupTr1]
    repeat' first
      | exact TR.at?_append_eq _ _ (by simp [DY.Trace.length_eq_1])
      | apply CompTrace.at?_le_some (Trace.append_le _ _)))

theorem at?_4_of_le (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) {tr : ExecTrace}
    (hle : setupTrace r ≤ tr) :
    (tr.at? 4 : Option CompTrace.PQXDHStEntry) =
      some (StE r.alice { kind := .identity, sk := setupSecret r 0 }) := by
  rw [(setupSecret_eq r hNe).1]
  refine CompTrace.at?_le_some hle ?_
  rw [TR.setupTrace_eq r hNe]; cases r.withOpk <;> pt_setup_at?_tac

theorem at?_6_of_le (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) {tr : ExecTrace}
    (hle : setupTrace r ≤ tr) :
    (tr.at? 6 : Option CompTrace.PQXDHEntry) =
      some (EvE (.IdentityRegistered r.bob (setupPublic r 2) (DY.Signature.vk (randTerm 5 32)) true)) := by
  rw [(setupPublic_eq r hNe).2.1, (setupSecret_eq r hNe).2.1]
  refine CompTrace.at?_le_some hle ?_
  rw [TR.setupTrace_eq r hNe]; cases r.withOpk <;> pt_setup_at?_tac

theorem getMessageSentAt_of_netMsgAt {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : CompTrace.NetMsgAt b i tr) : tr.getMessageSentAt i = some b := by
  simp only [DY.Trace.getMessageSentAt_eq_1]; unfold CompTrace.NetMsgAt at h; rw [h]

theorem bundleMatches_honest {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {bundle : HwBytes}
    {spk spkSig pqpk pqpkSig : DY.Bytes} {opk : Option DY.Bytes}
    (hbm : PreKeyBundleLayoutMatches interpretation S g bundle ([spk, spkSig, pqpk, pqpkSig] ++ opk.toList))
    (hhon : HonestBundle interpretation r bundle) :
    gamma interpretation S g spk = pubBytes interpretation (secretBytes r 2) ∧
    gamma interpretation S g pqpk = r.opaqueBytes (setupPublic r 6) ∧
    opk.map (gamma interpretation S g) =
      if bundle[4]? = some 1#8 then some (slice bundle 10 32) else none := by
  cases opk with
  | none =>
    rcases hbm with ⟨⟨hlen, hspk_bm, _, hpq_bm, _⟩, hb4⟩
    have hhon' := hhon hlen
    exact ⟨ecKey_inj (hspk_bm.symm.trans hhon'.1), kyberKey_inj (hpq_bm.symm.trans hhon'.2.2.1),
      by simp [hb4]⟩
  | some u =>
    rcases hbm with ⟨⟨hlen, hspk_bm, _, hpq_bm, _⟩, hb4, h9⟩
    have hhon' := hhon hlen
    have hslice10 : slice bundle 10 32 = gamma interpretation S g u := by
      have : slice bundle 10 32 = (slice bundle 9 33).tail := by
        unfold slice; rw [show (10 : Nat) = 9 + 1 from rfl, ← List.tail_drop]
        cases bundle.drop 9 <;> rfl
      rw [this, show slice bundle 9 33 = _ from h9]; rfl
    exact ⟨ecKey_inj (hspk_bm.symm.trans hhon'.1), kyberKey_inj (hpq_bm.symm.trans hhon'.2.2.1),
      by simp [hb4, hslice10]⟩

theorem rng_vis_aliceStart_35 {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ds : List HwBytes}
    (hds : ds.map List.length = initiateFullDrawLengths)
    (hrel : List.Forall₂ (EventMatchesEntry interpretation r S g) (ds.map MachineEvent.rng)
      (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm ts.succ.succ 32) with anchor := some (ts + 5) }])) :
    gamma interpretation S g (randTerm ts 32) = ds.getD 0 [] ∧
    gamma interpretation S g (randTerm (ts + 1) 32) = entropyBytes ds ∧
    gamma interpretation S g (randTerm (ts + 2) 32) = ds.getD 33 [] := by
  have hlen : ds.length = 34 := by simpa [initiateFullDrawLengths] using congrArg List.length hds
  have hkc : (kyberCoinEntries (randTerm (ts + 1) 32)).length = 32 := by simp [kyberCoinEntries]
  obtain ⟨_, hget⟩ := List.forall₂_iff_get.1 hrel
  have h0 : gamma interpretation S g (randTerm ts 32) = ds.getD 0 [] := by
    have h := (hget 0 (by simp [hlen]) (by simp [hkc])).2
    simpa [List.get_eq_getElem, rngEntry, eventBytes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 0 < ds.length)] using h
  have h33 : gamma interpretation S g (randTerm (ts + 2) 32) = ds.getD 33 [] := by
    have h := (hget 33 (by simp [hlen]) (by simp [hkc])).2
    simp only [List.get_eq_getElem, List.getElem_map, List.cons_append, List.getElem_cons_succ,
      List.getElem_append_right (by omega : (kyberCoinEntries (randTerm (ts + 1) 32)).length ≤ 32),
      hkc, Nat.sub_self, List.getElem_cons_zero] at h
    simpa [rngEntry, eventBytes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 33 < ds.length)] using h
  have hkem : ∀ j (hj : j < 32), (ds.getD (j + 1) []).length = 4 ∧
      (gamma interpretation S g (randTerm (ts + 1) 32)).length = 32 ∧
      (ds.getD (j + 1) []).head? = (gamma interpretation S g (randTerm (ts + 1) 32))[j]? := fun j hj => by
    have h := hget (j + 1) (by simp [hlen]; omega) (by simp [hkc]; omega)
    simp only [List.get_eq_getElem, List.getElem_map, List.cons_append, List.getElem_cons_succ,
      List.getElem_append_left (by omega : j < (kyberCoinEntries (randTerm (ts + 1) 32)).length)] at h
    simp only [kyberCoinEntries, List.getElem_map, List.getElem_range] at h
    rcases h with ⟨_, h4, t, ht, h32, hh⟩
    simp only [List.cons.injEq, and_true] at ht; subst ht
    simpa [eventBytes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j + 1 < ds.length)] using ⟨h4, h32, hh⟩
  refine ⟨h0, List.ext_getElem? fun j => ?_, h33⟩
  have h32 := (hkem 0 (by decide)).2.1
  by_cases hj : j < 32
  · obtain ⟨h4, _, hh⟩ := hkem j hj
    rw [← hh, List.head?_eq_getElem?, ← getElem?_entropyBytes ds hj h4]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem vis_aliceStart_of_next_id {a b : DY.Participant} {idStateIdx regIdxB : Nat}
    {h : PQXDH.BundleHandles} {tr : ExecTrace}
    (hnext : (Move.aliceStart a b idStateIdx regIdxB h 35).next tr = tr) :
    (Move.aliceStart a b idStateIdx regIdxB h 35).vis tr =
      [⟨.recv, received tr ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList), .bundle, none⟩] := by
  dsimp only [Move.vis]; rw [hnext]; simp [aliceVis, newRandoms, exposures, newIndices, aliceDraws]

theorem vis_aliceStart_of_next_rnd {a b : DY.Participant} {idStateIdx regIdxB : Nat}
    {h : PQXDH.BundleHandles} {tr : ExecTrace}
    (hnext : (Move.aliceStart a b idStateIdx regIdxB h 35).next tr = tr.append (RndE 32)) :
    (Move.aliceStart a b idStateIdx regIdxB h 35).vis tr =
      [⟨.recv, received tr ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList), .bundle, none⟩,
       rngEntry (randTerm tr.length 32)] := by
  dsimp only [Move.vis]; rw [hnext]
  have hni : newIndices tr (tr.append (RndE 32)) = [tr.length] := by simp [newIndices]
  have hpq : ((tr.append (RndE 32)).at? tr.length : Option (DY.ProtocolEvent.ExecEntryT PQXDH.PQXDHEvent)) = none := by
    rw [at?_append_eq_of_eq _ _ rfl]; rfl
  have htr : ((tr.append (RndE 32)).at? tr.length : Option (DY.ProtocolEvent.ExecEntryT TripleRatchet.TREvent)) = none := by
    rw [at?_append_eq_of_eq _ _ rfl]; rfl
  simp [aliceVis, aliceDraws, newRandoms, exposures, pqExposureAt, trExposureAt,
    hni, Trace.at?_append, DY.Trace.getEventAt_eq_1, hpq, htr]

/-! ## Concretization of `aliceAgreement` -/

unseal DY.Bytes in
instance (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeSpqrInit S) (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, spqrFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

theorem gamma_spqrInit (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (k d : DY.Bytes) :
    gamma interpretation S g (DY.Spqr.spqrInit k d) =
      S.init (gamma interpretation S g k) (gamma interpretation S g d) := by
  unfold gamma gamma'
  show ((({ authKey := k, params := d } : DY.Spqr.InitState.SubF DY.Bytes).pack).rec
    (concretizeAll interpretation S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interpretation S g)]; rfl

@[expose] def kemEncapCtBytes (interpretation : ExternInterpretation) (pk e : HwBytes) : HwBytes :=
  if e.length = 32 then
    ((interpretation DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [pk, e]).getD []).take 1568
  else []

@[expose] def kemEncapSSBytes (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (pk e : HwBytes) : HwBytes :=
  if e.length = 32 then
    ((interpretation DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [pk, e]).getD []).drop 1568
  else (kyberDecapsBytes interpretation r e).getD []

@[expose] def aliceLitIkmBytes (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (bundle : HwBytes) (ds : List HwBytes) : HwBytes :=
  let dh1 := dhAgreeBytes interpretation (secretBytes r 0) (pubBytes interpretation (secretBytes r 2))
  let dh2 := dhAgreeBytes interpretation (ds.getD 0 []) (pubBytes interpretation (secretBytes r 1))
  let dh3 := dhAgreeBytes interpretation (ds.getD 0 []) (pubBytes interpretation (secretBytes r 2))
  let dh4 := if bundle[4]? = some 1#8 then
    some (dhAgreeBytes interpretation (ds.getD 0 []) (slice bundle 10 32)) else none
  let ss := kemEncapSSBytes interpretation r (r.opaqueBytes (setupPublic r 6)) (entropyBytes ds)
  pqxdhIkmBytes dh1 dh2 dh3 dh4 ss

theorem comp_gamma_aliceAgreement (interpretation : ExternInterpretation)
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    (r : ProtocolSetup) (g : Ghost) (bundle : HwBytes) (ds : List HwBytes)
    {ikA ek ikB spk pqpk e : DY.Bytes} {opk : Option DY.Bytes}
    (hikA : gamma interpretation (compSemOf interpretation r) g ikA = secretBytes r 0)
    (hek : gamma interpretation (compSemOf interpretation r) g ek = ds.getD 0 [])
    (hikB : gamma interpretation (compSemOf interpretation r) g ikB = pubBytes interpretation (secretBytes r 1))
    (hspk : gamma interpretation (compSemOf interpretation r) g spk = pubBytes interpretation (secretBytes r 2))
    (hpqpk : gamma interpretation (compSemOf interpretation r) g pqpk = r.opaqueBytes (setupPublic r 6))
    (hopk : opk.map (gamma interpretation (compSemOf interpretation r) g) =
      if bundle[4]? = some 1#8 then some (slice bundle 10 32) else none)
    (he : gamma interpretation (compSemOf interpretation r) g e = entropyBytes ds) :
    let S := compSemOf interpretation r
    let a := PQXDH.aliceAgreement ikA ek ikB spk pqpk opk e
    let F := DY.Libsignal.Refinement.sha256CompressFunction interpretation
    let kdfB := pqxdhKdfBytes F (aliceLitIkmBytes interpretation r bundle ds)
    gamma interpretation S g a.1 =
      kemEncapCtBytes interpretation (r.opaqueBytes (setupPublic r 6)) (entropyBytes ds) ∧
    gamma interpretation S g a.2.rk = kdfB.1 ∧
    gamma interpretation S g a.2.ck = kdfB.2.1 ∧
    gamma interpretation S g a.2.pqr = kdfB.2.2 := by
  intro S a F kdfB
  dsimp only [a, PQXDH.aliceAgreement]
  have hopk_eq : (opk.map (PQXDH.agree · ek)).map (gamma interpretation S g) =
      if bundle[4]? = some 1#8 then
        some (dhAgreeBytes interpretation (ds.getD 0 []) (slice bundle 10 32))
      else none := by
    cases opk <;> split_ifs at hopk ⊢ <;> simp_all [gamma_agree interpretation hEq]
    rw [hek, hopk]; rfl
  have hikm : gamma interpretation S g (PQXDH.pqxdhIkm (PQXDH.agree spk ikA) (PQXDH.agree ikB ek)
        (PQXDH.agree spk ek) (opk.map (PQXDH.agree · ek)) (DY.PQKem.kemEncap pqpk e).2) =
      aliceLitIkmBytes interpretation r bundle ds := by
    rw [gamma_pqxdhIkm, gamma_agree interpretation hEq, gamma_agree interpretation hEq,
      gamma_agree interpretation hEq, hikA, hek, hikB, hspk, hopk_eq, gamma_kemEncap_snd, hpqpk, he]; rfl
  have hkdf := gamma_pqxdhKdf interpretation S g
    (PQXDH.pqxdhIkm (PQXDH.agree spk ikA) (PQXDH.agree ikB ek) (PQXDH.agree spk ek)
      (opk.map (PQXDH.agree · ek)) (DY.PQKem.kemEncap pqpk e).2)
  rw [hikm] at hkdf
  exact ⟨by rw [gamma_kemEncap_fst, hpqpk, he]; rfl, hkdf.1, hkdf.2.1, hkdf.2.2⟩

/-! ## Pending-record serialization and initial `StateRel` -/

open CryptoVerification.E2E
open CryptoVerification.LibsignalSessionRepr
open Swarm.Phase0WholeFunctionBridge

theorem recordBytes_sessionToRecordRecPending (s : Session (List (BitVec 8)))
    (halice : s.aliceBaseKey.length < 2 ^ 63) (hpq : s.state.pqRatchetState.length < 2 ^ 63)
    (hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63)
    (hrc_len : ∀ rc ∈ s.state.receiverChains, (Record.encReceiverChain rc).length < 2 ^ 64)
    (hsess_len : (Record.encSession s).length < 2 ^ 64) :
    recordBytes (sessionToRecordRecPending s) = Record.encodeRecord ⟨some s⟩ :=
  recordBytes_sessionToRecordRecPending_eq_encodeRecord s
    (Nat.lt_trans halice (by decide)) (Nat.lt_trans hpq (by decide)) hseeds hrc_len hsess_len

theorem length_gamma_pqxdhKdf (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ikm : DY.Bytes) :
    (gamma interpretation S g (PQXDH.pqxdhKdf ikm).rk).length = 32 ∧
    (gamma interpretation S g (PQXDH.pqxdhKdf ikm).ck).length = 32 ∧
    (gamma interpretation S g (PQXDH.pqxdhKdf ikm).pqr).length = 32 := by
  have hk := gamma_pqxdhKdf interpretation S g ikm
  rw [hk.1, hk.2.1, hk.2.2]
  exact ⟨CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _,
         CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _,
         CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _⟩

theorem length_gamma_createChain (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (rk dhPub dhPriv : DY.Bytes) :
    (gamma interpretation S g (DY.Libsignal.TripleRatchet.createChain rk dhPub dhPriv).1).length = 32 ∧
    (gamma interpretation S g (DY.Libsignal.TripleRatchet.createChain rk dhPub dhPriv).2).length = 32 := by
  unfold DY.Libsignal.TripleRatchet.createChain DY.X25519.agree DY.Libsignal.TripleRatchet.kdfRk
    DY.Libsignal.TripleRatchet.hkdfBlock1 DY.Libsignal.TripleRatchet.hkdfBlock2
  dsimp only
  refine ⟨?_, ?_⟩ <;> (rw [gamma_hmac]; exact CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _)

theorem serializedKey_drop1_ecKey (xs : HwBytes) : TR.serializedKey ((ecKey xs).drop 1) = ecKey xs := rfl

/-- Proves `TR.StateRel` for `sessionToRecordRecPending (aliceInitiatedSessionV1 ...)` from the
field equalities against `aliceStartState tr r.bob o`. -/
theorem aliceStart_stateRel_pending (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (g : Ghost) (tr : ExecTrace) (o : PQXDH.AliceHandshakeOut)
    (ourIdentity theirIdentity : IdentityKey) (theirRatchetKey baseKey : PublicKey)
    (rk1 : RootKey) (ck0 : BitVec 256) (sendingKeyPair : KeyPair) (ck1 : ChainKey)
    (opkId? : Option (BitVec 32)) (spkId kyberPreKeyId remoteRegId : BitVec 32)
    (kemCtSer pqBytes : List (BitVec 8))
    (_hdhs_len : (gamma interpretation (compSemOf interpretation r) g (randTerm (tr.length + 2) 32)).length = 32)
    (_hck0_len : (gamma interpretation (compSemOf interpretation r) g o.keys.ck).length = 32)
    (hourId : ourIdentity.serialize = gamma interpretation (compSemOf interpretation r) g (PQXDH.serializedIk o.ikA))
    (htheirId : theirIdentity.serialize = gamma interpretation (compSemOf interpretation r) g (PQXDH.serializedIk o.ikB))
    (hrk1 : CryptoGames.HMAC.keyToBytes32 rk1 = gamma interpretation (compSemOf interpretation r) g
        (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk (randTerm (tr.length + 2) 32)).1)
    (hsendPub : sendingKeyPair.publicKey.bytes.toList =
      gamma interpretation (compSemOf interpretation r) g (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)))
    (hsendPriv : sendingKeyPair.privateKey.bytes.toList =
      clamp (gamma interpretation (compSemOf interpretation r) g (randTerm (tr.length + 2) 32)))
    (hckIdx : ck1.index = 0#32)
    (hckKey : CryptoGames.HMAC.keyToBytes32 ck1.key =
      gamma interpretation (compSemOf interpretation r) g
        (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk (randTerm (tr.length + 2) 32)).2)
    (htheirRatchet : theirRatchetKey.serialize =
      TR.serializedKey (gamma interpretation (compSemOf interpretation r) g o.spk))
    (hck0 : CryptoGames.HMAC.keyToBytes32 ck0 = gamma interpretation (compSemOf interpretation r) g o.keys.ck)
    (hpq : pqBytes =
      gamma interpretation (compSemOf interpretation r) g (DY.Spqr.spqrInit o.keys.pqr TripleRatchet.spqrA2B)) :
    let sess := aliceInitiatedSessionV1
      ourIdentity theirIdentity theirRatchetKey baseKey rk1 ck0 sendingKeyPair ck1 opkId?
      spkId kyberPreKeyId remoteRegId r.regIdA kemCtSer pqBytes
    TR.StateRel interpretation (compSemOf interpretation r) g
      (aliceStartState tr r.bob o) (sessionToRecordRecPending sess) := by
  intro sess; refine ⟨rfl, ?_⟩
  unfold sessionToRecordRecPending Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
    TR.eraseSkipped TR.eraseUnmodelled TR.sessionOf
    sessionToSessionRec senderChainToChainRec receiverChainToChainRec
    sess aliceInitiatedSessionV1 aliceInitiatedStateV1 aliceStartState
  simp only [Option.map_some, Option.getD_some, List.map_cons, List.map_nil]
  have hpub_ser : sendingKeyPair.publicKey.serialize =
      TR.serializedKey ((interpretation DY.Libsignal.Refinement.x25519PublicKeySymbol
        [clamp (gamma interpretation (compSemOf interpretation r) g (randTerm (tr.length + 2) 32))]).getD []) := by
    change 0x05#8 :: sendingKeyPair.publicKey.bytes.toList = _; rw [hsendPub, gamma_dhPk]; rfl
  rw [hourId, htheirId, gamma_serializedIk, gamma_serializedIk,
    serializedKey_drop1_ecKey, serializedKey_drop1_ecKey, hrk1, hpub_ser,
    hsendPriv, hckIdx, hckKey, htheirRatchet, hck0, hpq]
  rfl

theorem trKeyShape_aliceStartState (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (g : Ghost) (tr : ExecTrace) (o : PQXDH.AliceHandshakeOut) (ds : List HwBytes)
    (hds : ds.map List.length = initiateFullDrawLengths)
    (hdhs : gamma interpretation (compSemOf interpretation r) g (randTerm (tr.length + 2) 32) = ds.getD 33 []) :
    TR.TRKeyShape interpretation (compSemOf interpretation r) g (aliceStartState tr r.bob o) := by
  have hlen_dhs : (ds.getD 33 []).length = 32 := by
    rw [length_getD_of_map_length hds]; rfl
  have hcc := length_gamma_createChain interpretation (compSemOf interpretation r) g
    o.keys.rk o.spk (randTerm (tr.length + 2) 32)
  refine ⟨by dsimp only [aliceStartState]; rw [hdhs, hlen_dhs], hcc.2,
    by dsimp only [aliceStartState]; rw [gamma_serializedIk]; rfl,
    by dsimp only [aliceStartState]; rw [gamma_serializedIk]; rfl⟩

theorem forall₂_snoc_inv {α β : Type _} {R : α → β → Prop}
    {xs : List α} {x : α} {ys : List β} {y : β}
    (h : List.Forall₂ R (xs ++ [x]) (ys ++ [y])) :
    List.Forall₂ R xs ys ∧ R x y := by
  have hlen : xs.length = ys.length := by
    have := h.length_eq; simp only [List.length_append, List.length_singleton] at this; omega
  obtain ⟨h1, h2⟩ := forall₂_append_split h hlen
  cases h2 with | cons hxy _ => exact ⟨h1, hxy⟩

end Symbolic.Swarm.CREF
