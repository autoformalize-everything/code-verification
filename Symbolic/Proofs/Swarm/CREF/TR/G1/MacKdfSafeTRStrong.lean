/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Strengthened MAC Truncation Safety Invariant

Instantiates `SafeCoreBase` with constructor-site sender-state and attacker-knowledge witnesses at
`messageEncrypt`, proves `mem_availableStates_of_trStateStoredAt`, and derives
`macKdfSafe_tr_trunc8_inv_strong`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY.PersistentGlobalState (storeGlobalState_eq_1)
open DY.PersistentLocalState (storeLocalState_eq_1)

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (TRState hmac kdfCk trMsgKeys trHonestWireMsg)
open DY.Libsignal.PQXDH (KeyKind getKey registerIdentity genSignedPrekey genPQPrekey
  genOneTimePrekey)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-- State `st` is stored for participant `p` at trace index `i` of `tr`. -/
@[expose] def TRStateStoredAt (p : Participant) (st : TRState) (i : Nat) (tr : ExecTrace) : Prop :=
  (tr.at? i : Option (PersistentGlobalState.State.ExecEntryT
    (PersistentLocalState.LocalState TRState))) = some ⟨⟨p, st⟩⟩

/-- Strengthened `Trunc.trunc8` input validity predicate recording sender-state witnesses. -/
@[expose] def TruncInputValidTRStrong (T : ExecTrace) (inp : DY.Bytes) : Prop :=
  inp.AttackerKnows T ∨
  ∃ (pqSalt seed myIk peerIk a : DY.Bytes) (ns pn : UInt32) (m pqMsg : DY.Bytes)
    (t_s stH : Nat) (me : Participant) (st_s : TRState),
    inp = hmac (trMsgKeys pqSalt seed).macKey (Concat.concat myIk (Concat.concat peerIk
      (trHonestWireMsg (dhPk a) ns pn
        (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m) pqMsg))) ∧
    pqSalt.AttackerKnows T ∧
    (Concat.concat (trHonestWireMsg (dhPk a) ns pn
      (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m) pqMsg)
      (Trunc.trunc8 inp)).AttackerKnows T ∧
    a = randTerm t_s 32 ∧ TRStateStoredAt me st_s stH T ∧
    st_s.myIk = myIk ∧ st_s.peerIk = peerIk ∧ (kdfCk st_s.cks).2 = seed

theorem TruncInputValidTRStrong.mono {T T' : ExecTrace} (hle : T ≤ T') {inp : DY.Bytes}
    (h : TruncInputValidTRStrong T inp) : TruncInputValidTRStrong T' inp := by
  rcases h with hak | ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, stH, me, st_s,
      heq, hpq, ht', ha, hst, hmy, hpeer, hseed⟩
  · exact .inl (DY.Bytes.AttackerKnows_le _ _ _ hle hak)
  · exact .inr ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, stH, me, st_s,
      heq, DY.Bytes.AttackerKnows_le _ _ _ hle hpq, DY.Bytes.AttackerKnows_le _ _ _ hle ht',
      ha, CompTrace.at?_le_some hle hst, hmy, hpeer, hseed⟩

abbrev truncSafeStrongSpec : SafeSpec where
  PTrunc := TruncInputValidTRStrong
  trunc_mono hle h := h.mono hle
  trunc_ak hm := .inl hm

abbrev TruncSafeStrong : ExecTrace → DY.Bytes → Prop := SafeTerm truncSafeStrongSpec

theorem truncSafeStrong_trunc8_iff {T : ExecTrace} (inp : DY.Bytes) :
    TruncSafeStrong T (Trunc.trunc8 inp) ↔ TruncInputValidTRStrong T inp :=
  safeTerm_trunc8_iff inp

theorem TruncSafeStrong.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes}
    (h : TruncSafeStrong T b) : TruncSafeStrong T' b :=
  SafeTerm.mono h hle

private theorem truncStrongReachSpec : SafeReachSpec truncSafeStrongSpec :=
  SafeReachSpec.ofTrueKdf (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun {tr tr3 tr6 tr7 me stateIdx _ st pqSalt m coins wire mac}
        hinv hst hle03 hle36 hle67 htr7 hpq_ak3 hwire hmac _ => by
      obtain ⟨_, _, _, _, _, hdhs, _, _, _, _⟩ := hinv.trStOK me st stateIdx hst
      obtain ⟨t_s, hdhs_eq⟩ : ∃ t_s : Nat, st.dhs = randTerm t_s 32 := by
        rcases hdhs with ⟨t, h, _⟩ | ⟨t, _, h, _, _⟩
        · exact ⟨t + 2, h⟩
        · exact ⟨t, h⟩
      have hle37 : tr3 ≤ tr7 := Trace.le_trans _ _ _ hle36 hle67
      have hmsg_ak7 : (Concat.concat wire mac).AttackerKnows tr7 := by
        rw [htr7]
        exact DY.Bytes.AttackerKnows.prove_from_base _ _
          ((CompTrace.baseAttackerKnows_append_net tr6 _ _).mpr (.inl rfl))
      rw [hmac, hwire] at hmsg_ak7 ⊢
      exact .trunc8 (.inr ⟨pqSalt, (kdfCk st.cks).2, st.myIk, st.peerIk, st.dhs, st.ns, st.pn,
        m, (Spqr.spqrSend st.spqr coins).2.2, t_s, stateIdx, me, st, rfl,
        DY.Bytes.AttackerKnows_le pqSalt tr3 tr7 hle37 hpq_ak3, hmsg_ak7,
        hdhs_eq, CompTrace.at?_le_some (Trace.le_trans _ _ _ hle03 hle37) hst, rfl, rfl, rfl⟩))

theorem truncSafeStrong_of_attackerKnows_reachable {T : ExecTrace}
    (hT : T.Reachable DY.Libsignal.Composed.reachability) {b : DY.Bytes} (hAK : b.AttackerKnows T) :
    TruncSafeStrong T b :=
  safeTerm_of_attackerKnows_reachable truncStrongReachSpec hT hAK

theorem truncInputValidTRStrong_of_attackerKnows_reachable {T : ExecTrace}
    (hT : T.Reachable DY.Libsignal.Composed.reachability) {inp : DY.Bytes}
    (h : (Trunc.trunc8 inp).AttackerKnows T) : TruncInputValidTRStrong T inp :=
  (truncSafeStrong_trunc8_iff inp).mp (truncSafeStrong_of_attackerKnows_reachable hT h)

/-! ## Stored states vs. `availableStates` -/

private def NoTRStored (tr : ExecTrace) : Prop := ∀ p st i, ¬ TRStateStoredAt p st i tr

private theorem noTRStored_app {T : Type} [ExecTraceTypes.Has T] {x : T}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) :
      Option (PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState))) = none)
    {tr : ExecTrace} (htr : NoTRStored tr) : NoTRStored (tr.append x) :=
  fun p st i h => htr p st i (CompInv.CompPresBob.trStoredAt_append_other hnone h)

private theorem noTRStored_setupTrace (r : ProtocolSetup) : NoTRStored (setupTrace r) := by
  have hnil : NoTRStored Trace.nil := fun _ _ _ h => by
    unfold TRStateStoredAt at h; rw [Trace.at?_eq_some] at h; exact DY.Trace.nil_length_not_lt _ h.1
  have hget : ∀ p i k, CompTrace.Preserves NoTRStored (getKey p i k) := fun p i k =>
    CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_pq p i) fun _ =>
      CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ => CompTrace.Preserves.pure _
  have hreg : ∀ p, CompTrace.Preserves NoTRStored (registerIdentity p) := fun p =>
    CompTrace.Preserves.bind (CompTrace.Preserves.requireTracePredicate _) fun _ _ h => by
      rw [CompTrace.run_genRand_bind_snd, CompPresTRExp.run_logEvent_bind_snd,
        CompPresTRExp.run_sendMessage_bind_snd, CompPresTRExp.run_sendMessage_bind_snd]
      simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]
      repeat apply noTRStored_app rfl
      exact h
  have hpre : ∀ (b : Participant) (idB : Nat),
      CompTrace.Preserves NoTRStored (genSignedPrekey b idB) ∧
      CompTrace.Preserves NoTRStored (genPQPrekey b idB) := fun b idB => by
    constructor <;>
    · first | unfold DY.Libsignal.PQXDH.genSignedPrekey | unfold DY.Libsignal.PQXDH.genPQPrekey
      refine CompTrace.Preserves.bind (hget b idB .identity) fun _ _ h => ?_
      rw [CompTrace.run_genRand_bind_snd, CompTrace.run_genRand_bind_snd, CompPresTRExp.run_logEvent_bind_snd]
      simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1]
      rw [CompTrace.run_bind_snd, Traceful.run_mk]; dsimp only
      rw [CompPresTRExp.run_sendMessage_bind_snd, CompPresTRExp.run_sendMessage_bind_snd, Traceful.run_pure]
      repeat apply noTRStored_app rfl
      exact h
  unfold setupTrace setupAct
  refine CompTrace.Preserves.bind (hreg r.alice) (fun _ =>
    CompTrace.Preserves.bind (hreg r.bob) fun idB =>
      CompTrace.Preserves.bind (hpre r.bob idB).1 fun _ =>
        CompTrace.Preserves.bind (hpre r.bob idB).2 fun _ => ?_) Trace.nil hnil
  cases r.withOpk
  · exact CompTrace.Preserves.pure _
  · refine CompTrace.Preserves.bind ?_ fun _ => CompTrace.Preserves.pure _
    unfold DY.Libsignal.PQXDH.genOneTimePrekey; intro _ h
    rw [CompTrace.run_genRand_bind_snd, CompPresTRExp.run_logEvent_bind_snd]
    simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1]
    rw [CompTrace.run_bind_snd, Traceful.run_mk]; dsimp only
    rw [CompPresTRExp.run_sendMessage_bind_snd, Traceful.run_pure]
    repeat apply noTRStored_app rfl
    exact h

theorem le_runMoves_fst : ∀ (ms : List Move) (tr : ExecTrace), tr ≤ (runMoves ms tr).1
  | [], tr => Trace.le_refl tr
  | m :: ms, tr =>
    Trace.le_trans tr (m.next tr) (runMoves ms (m.next tr)).1
      (m.act.run tr).2.property (le_runMoves_fst ms (m.next tr))

theorem mem_availableStates_of_trStateStoredAt (r₀ : ProtocolSetup) (ms : List Move)
    {me : Participant} {st : TRState} {stH : Nat}
    (hst : TRStateStoredAt me st stH (runTraceMoves r₀ ms)) :
    st ∈ availableStates r₀ (runTraceMoves r₀ ms) :=
  Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r₀ ms hst

theorem macKdfSafe_tr_trunc8_inv_strong (r₀ : ProtocolSetup) (ms : List Move) (inp₀ : DY.Bytes)
    (hreach : (runTraceMoves r₀ ms).Reachable DY.Libsignal.Composed.reachability)
    (hknows : (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms)) :
    inp₀.AttackerKnows (runTraceMoves r₀ ms) ∨
    ∃ (pqSalt seed myIk peerIk a : DY.Bytes) (ns pn : UInt32) (m pqMsg : DY.Bytes) (t_s : Nat)
      (st_s : TRState),
      inp₀ = hmac (trMsgKeys pqSalt seed).macKey (Concat.concat myIk (Concat.concat peerIk
        (trHonestWireMsg (dhPk a) ns pn
          (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m) pqMsg))) ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms) ∧
      (Concat.concat (trHonestWireMsg (dhPk a) ns pn
        (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m) pqMsg)
        (Trunc.trunc8 inp₀)).AttackerKnows (runTraceMoves r₀ ms) ∧
      a = randTerm t_s 32 ∧
      st_s ∈ availableStates r₀ (runTraceMoves r₀ ms) ∧
      st_s.myIk = myIk ∧ st_s.peerIk = peerIk ∧ (kdfCk st_s.cks).2 = seed := by
  rcases truncInputValidTRStrong_of_attackerKnows_reachable hreach hknows with
    h | ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, stH, me, st_s,
      h1, h2, h3, h4, hst, h5, h6, h7⟩
  · exact .inl h
  · exact .inr ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, st_s, h1, h2, h3, h4,
      mem_availableStates_of_trStateStoredAt r₀ ms hst, h5, h6, h7⟩

end Symbolic.Swarm.CREF.TR.G1
