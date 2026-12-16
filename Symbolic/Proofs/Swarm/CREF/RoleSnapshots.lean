/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad

/-!
# `RoleSnapshots` Invariant and Move Preservation

Defines `RoleSnapshots r tr`, stating that every stored `TRState` snapshot for `p` in `tr` satisfies
`st.initiator = decide (p = r.alice)`, and proves its preservation across model moves and `OneMove`
blocks via `DyWP.MoveEntryWP`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

cref_open

open TripleRatchet (TRState)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt)

/-- Every `TRState` snapshot stored for `p` in `tr` has `st.initiator = decide (p = r.alice)`. -/
@[expose] def RoleSnapshots (r : ProtocolSetup) (tr : ExecTrace) : Prop :=
  ∀ (p : Participant) (st : TRState) (i : Nat),
    (tr.at? i : Option (PersistentGlobalState.State.ExecEntryT
      (PersistentLocalState.LocalState TRState))) = some ⟨⟨p, st⟩⟩ →
    st.initiator = decide (p = r.alice)

abbrev RoleStE := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)

/-! ## `NoSessionEffect` frame -/

private theorem roleSnapshots_of_noSessionEffect {r : ProtocolSetup} {tr : ExecTrace} {m : Move}
    (hm : NoSessionEffect tr m) (h : RoleSnapshots r tr) : RoleSnapshots r (m.next tr) := by
  have hle : tr ≤ m.next tr := ((Move.act m).run tr).2.property
  intro p st i hat
  by_cases hi : i < tr.length
  · rw [XplSteps.xat?_le_eq hle hi] at hat; exact h p st i hat
  · by_cases hi' : i < (m.next tr).length
    · rw [(hm i (by simp only [newIndices, List.mem_range'_1]; omega)).1] at hat; cases hat
    · simp only [DY.Trace.at?, hi', dite_false] at hat; cases hat

theorem roleSnapshots_of_movesFrom_noSessionEffect {r : ProtocolSetup} {tr : ExecTrace} {δ : List Move}
    (hδ : MovesFrom (fun tr m => NoSessionEffect tr m) tr δ) (h : RoleSnapshots r tr) :
    RoleSnapshots r (runMoves δ tr).1 := by
  induction δ generalizing tr with
  | nil => exact h
  | cons m δ ih => exact ih hδ.2 (roleSnapshots_of_noSessionEffect hδ.1 h)

theorem roleSnapshots_of_movesFrom_invisibleNoEffect {r : ProtocolSetup} {tr : ExecTrace}
    {δ : List Move} (hδ : MovesFrom InvisibleNoEffect tr δ) (h : RoleSnapshots r tr) :
    RoleSnapshots r (runMoves δ tr).1 :=
  roleSnapshots_of_movesFrom_noSessionEffect (movesFrom_mono (fun _ _ h => h.2) _ _ hδ) h

/-! ## `MoveEntryWP` preservation -/

private def roleSpec (r : ProtocolSetup) : EntrySpec where
  Bound := fun _ => True
  PTR := fun _ _ p st => st.initiator = decide (p = r.alice)
  PPQ := fun _ _ _ _ => True
  PEv := fun _ _ _ => True
  bound_le := fun _ _ => trivial
  ptr_mono := fun _ _ => id
  ppq_mono := by intros; trivial
  pev_mono := by intros; trivial

private theorem roleSpec_traceOk_iff (r : ProtocolSetup) (tr : ExecTrace) :
    (roleSpec r).TraceOk tr ↔ RoleSnapshots r tr := by
  constructor
  · intro h p st i hat; exact (h.at?_tr hat).2
  · intro h j hj
    refine ⟨fun ⟨⟨p, st⟩⟩ hat => h p st j (by simp only [DY.Trace.at?, hj, dite_true]; exact hat),
      fun _ _ => trivial, fun _ _ => trivial⟩

private theorem role_dhRatchetStep (r : ProtocolSetup) {tr : ExecTrace} (st : TRState) (pk : DY.Bytes) :
    TracefulAt (roleSpec r) tr (fun _ (x : TRState × TripleRatchet.RecvChain) => x.1.initiator = st.initiator)
      (TripleRatchet.dhRatchetStep st pk) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  exact (TracefulAt.guardP _).bind fun _ _ _ _ =>
    (TracefulAt.genRand 32).bind fun _ _ _ _ => TracefulAt.pure fun _ => rfl

private theorem role_ensureReceiverChain (r : ProtocolSetup) {tr : ExecTrace} (st : TRState) (pk : DY.Bytes) :
    TracefulAt (roleSpec r) tr
      (fun _ (x : TRState × TripleRatchet.RecvChain × Bool) => x.1.initiator = st.initiator)
      (TripleRatchet.ensureReceiverChain st pk) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · exact TracefulAt.pure fun _ => rfl
  · exact (role_dhRatchetStep r st pk).bind fun _ ⟨_, _⟩ _ hx => TracefulAt.pure fun _ => hx
  · exact TracefulAt.failure

private theorem role_messageEncrypt (r : ProtocolSetup) {tr : ExecTrace}
    (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
    TracefulAt (roleSpec r) tr (fun _ _ => True)
      (TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) := by
  unfold TripleRatchet.messageEncrypt
  exact (TracefulAt.getLocalState_tr me stateIdx).bind fun _ _ _ ⟨_, _, hst⟩ =>
    (TracefulAt.guardP _).bind fun _ _ _ _ =>
    (TracefulAt.genRand 32).bind fun _ _ _ _ =>
    (TracefulAt.genRand coinsLen).bind fun _ _ _ _ =>
    (TracefulAt.sendMessage _).bind fun _ _ _ _ =>
    (TracefulAt.receiveMessage pqIdx).bind fun _ _ _ _ =>
    (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
    (TracefulAt.logMessageKeyAndStore me _ .sender _ _ _ _ _ _ fun _ _ _ => hst).bind fun _ _ _ _ =>
    (TracefulAt.sendMessage _).mono fun _ _ _ => trivial

private theorem role_messageDecrypt (r : ProtocolSetup) {tr : ExecTrace}
    (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TracefulAt (roleSpec r) tr (fun _ _ => True)
      (TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine (TracefulAt.getLocalState_tr me stateIdx).bind fun _ st _ ⟨_, _, hst⟩ =>
    (TracefulAt.receiveSignalMsg msgIdx).bind fun _ msg _ _ =>
    (role_ensureReceiverChain r st msg.ratchetKey).bind fun _ ⟨st', c, rat⟩ _ hx => ?_
  dsimp only at hx ⊢
  have hst' : st'.initiator = decide (me = r.alice) := hx.trans hst
  split
  · split
    · refine (TracefulAt.sendMessage _).bind fun _ _ _ _ =>
        (TracefulAt.receiveMessage _).bind fun _ _ _ _ =>
        (TracefulAt.verifyMacAndDecrypt _ _ _ _).bind fun _ _ _ _ => ?_
      split
      · refine (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
          (TracefulAt.logEvent_tr _).bind fun tr₀ _ _ _ =>
          (TracefulAt.logSkippedKeys _ _ _ _ _ _ _ tr₀).bind fun _ _ _ _ =>
          (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
          TracefulAt.logMessageKeyAndStore me _ .receiver _ _ _ _ _ _ fun _ _ _ => hst'
      · exact (TracefulAt.logSkippedKeys _ _ _ _ _ _ _ _).bind fun _ _ _ _ =>
          (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
          TracefulAt.logMessageKeyAndStore me _ .receiver _ _ _ _ _ _ fun _ _ _ => hst'
    · exact TracefulAt.failure
  · exact TracefulAt.failure

private theorem role_messageDecryptSkipped (r : ProtocolSetup) {tr : ExecTrace}
    (me : Participant) (stateIdx msgIdx k pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TracefulAt (roleSpec r) tr (fun _ _ => True)
      (TripleRatchet.messageDecryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx) := by
  unfold TripleRatchet.messageDecryptSkipped
  refine (TracefulAt.getLocalState_tr me stateIdx).bind fun _ _ _ ⟨_, _, hst⟩ =>
    (TracefulAt.receiveSignalMsg msgIdx).bind fun _ _ _ _ =>
    (TracefulAt.getEntry_any (E := ProtocolEvent.ExecEntryT TripleRatchet.TREvent) k).bind
      fun _ ⟨ev⟩ _ _ => ?_
  cases ev with
  | SkippedKeyStored _ _ _ _ _ _ =>
    dsimp only
    refine (TracefulAt.guardP _).bind fun _ _ _ _ =>
      (TracefulAt.guardTrace _).bind fun _ _ _ _ => ?_
    split
    · exact (TracefulAt.sendMessage _).bind fun _ _ _ _ =>
        (TracefulAt.receiveMessage _).bind fun _ _ _ _ =>
        (TracefulAt.verifyMacAndDecrypt _ _ _ _).bind fun _ _ _ _ =>
        (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
        (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
        TracefulAt.logMessageKeyAndStore me _ .receiver _ _ _ _ _ _ fun _ _ _ => hst
    · exact TracefulAt.failure
  | _ => exact TracefulAt.failure

private theorem roleSnapshots_of_traceful {r : ProtocolSetup} {α : Type}
    {Q : ExecTrace → α → Prop} {x : Traceful α} {tr : ExecTrace}
    (hx : TracefulAt (roleSpec r) tr Q x) (h : RoleSnapshots r tr) :
    RoleSnapshots r ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  (roleSpec_traceOk_iff r _).mp (hx.run_snd ((roleSpec_traceOk_iff r tr).mpr h) trivial)

theorem roleSnapshots_aliceStart {r : ProtocolSetup} {a : Participant} (ha : a = r.alice)
    (b : Participant) (ikIdxA regIdxB : Nat) (bh : PQXDH.BundleHandles) (shown : Nat)
    {tr : ExecTrace} (h : RoleSnapshots r tr) :
    RoleSnapshots r ((Move.aliceStart a b ikIdxA regIdxB bh shown).next tr) :=
  roleSnapshots_of_traceful
    (TracefulAt.aliceStart_of (S := roleSpec r) (by intros; trivial) a b ikIdxA regIdxB bh
      (by intros; simp only [roleSpec, ha, decide_true]; rfl)) h

theorem roleSnapshots_bobStart {r : ProtocolSetup} {b : Participant} (hb : b ≠ r.alice)
    (a : Participant) (kh : PQXDH.BobKeyHandles) (regIdxA : Nat)
    (mh : PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (shown : Nat)
    {tr : ExecTrace} (h : RoleSnapshots r tr) :
    RoleSnapshots r ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).next tr) :=
  roleSnapshots_of_traceful
    (TracefulAt.bobStart_of (S := roleSpec r) (by intros; trivial) b a kh regIdxA mh pqIdx spqrMsgIdx
      (by intros; simp only [roleSpec, hb, decide_false]; rfl)) h

theorem roleSnapshots_encrypt {r : ProtocolSetup} (me : Participant)
    (stateIdx coinsLen pqIdx : Nat) (wrap : Option (Nat × Nat))
    {tr : ExecTrace} (h : RoleSnapshots r tr) :
    RoleSnapshots r ((Move.encrypt me stateIdx coinsLen pqIdx wrap).next tr) :=
  roleSnapshots_of_traceful (role_messageEncrypt r me stateIdx coinsLen pqIdx) h

theorem roleSnapshots_encryptAbort {r : ProtocolSetup} (me : Participant) (stateIdx : Nat)
    {tr : ExecTrace} (h : RoleSnapshots r tr) :
    RoleSnapshots r ((Move.encryptAbort me stateIdx).next tr) :=
  roleSnapshots_of_traceful (TracefulAt.messageEncryptAbort (S := roleSpec r) me stateIdx) h

theorem roleSnapshots_encryptFail {r : ProtocolSetup} (me : Participant)
    (stateIdx coinsLen : Nat) {tr : ExecTrace} (h : RoleSnapshots r tr) :
    RoleSnapshots r ((Move.encryptFail me stateIdx coinsLen).next tr) := by
  unfold Move.next Move.act; rw [DY.Traceful.run_bind]
  unfold TripleRatchet.traceLength; rw [DY.Traceful.run_mk]
  exact roleSnapshots_of_traceful (role_messageEncrypt r me stateIdx coinsLen (tr.length + 3)) h

theorem roleSnapshots_decrypt {r : ProtocolSetup} (me : Participant)
    (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    {tr : ExecTrace} (h : RoleSnapshots r tr) :
    RoleSnapshots r ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) :=
  roleSnapshots_of_traceful (role_messageDecrypt r me stateIdx msgIdx pqIdx spqrMsgIdx) h

theorem roleSnapshots_decryptSkipped {r : ProtocolSetup} (me : Participant)
    (stateIdx msgIdx k pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    {tr : ExecTrace} (h : RoleSnapshots r tr) :
    RoleSnapshots r ((Move.decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped).next tr) :=
  roleSnapshots_of_traceful (role_messageDecryptSkipped r me stateIdx msgIdx k pqIdx spqrMsgIdx) h

theorem roleSnapshots_reject {r : ProtocolSetup} (draws : List Nat) {tr : ExecTrace} (h : RoleSnapshots r tr) :
    RoleSnapshots r ((Move.reject draws).next tr) := by
  unfold Move.next Move.act; rw [DY.Traceful.run_pure]; exact h

/-! ## Per-block preservation -/

theorem roleSnapshots_of_oneMove {r : ProtocolSetup} {Q : ExecTrace → Move → Prop}
    (hQ : ∀ tr m, Q tr m → RoleSnapshots r tr → RoleSnapshots r (m.next tr))
    {tr : ExecTrace} {δ : List Move} (hone : OneMove Q tr δ) (h : RoleSnapshots r tr) :
    RoleSnapshots r (runMoves δ tr).1 := by
  obtain ⟨pre, m, post, rfl, hpre, hm, hpost⟩ := hone
  rw [runMoves_append, runMoves]
  exact roleSnapshots_of_movesFrom_invisibleNoEffect hpost
    (hQ (runMoves pre tr).1 m hm (roleSnapshots_of_movesFrom_invisibleNoEffect hpre h))

theorem roleSnapshots_of_rpkMove {r : ProtocolSetup} (hab : r.alice ≠ r.bob)
    {tr : ExecTrace} {m : Move} (hact : ActorIn r.bob m) (hkind : RpkKind m ∨ NoSessionEffect tr m)
    (h : RoleSnapshots r tr) : RoleSnapshots r (m.next tr) := by
  rcases hkind with hrpk | hno
  · cases m <;> try exact False.elim hrpk
    case bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown =>
      have hb : b = r.bob := by rcases hact with h0 | h0 <;> simp [moveActor] at h0; exact h0
      exact roleSnapshots_bobStart (hb ▸ hab.symm) a kh regIdxA mh pqIdx spqrMsgIdx shown h
    case decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
      exact roleSnapshots_decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped h
    case decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped =>
      exact roleSnapshots_decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped h
    case reject draws => exact roleSnapshots_reject draws h
  · exact roleSnapshots_of_noSessionEffect hno h

theorem roleSnapshots_of_bobStartBy_or_decryptBy {r : ProtocolSetup} (hab : r.alice ≠ r.bob)
    {p : Participant} {tr : ExecTrace} {m : Move} (hm : BobStartBy r.bob m ∨ DecryptBy p m)
    (h : RoleSnapshots r tr) : RoleSnapshots r (m.next tr) := by
  rcases hm with hbs | hdec
  · cases m <;> try exact False.elim hbs
    case bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown =>
      exact roleSnapshots_bobStart (hbs ▸ hab.symm) a kh regIdxA mh pqIdx spqrMsgIdx shown h
  · cases m <;> try exact False.elim hdec
    case decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
      exact roleSnapshots_decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped h
    case decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped =>
      exact roleSnapshots_decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped h

theorem roleSnapshots_of_recvMove {r : ProtocolSetup} {tr : ExecTrace} {m : Move}
    (hkind : RecvKind m ∨ NoSessionEffect tr m) (h : RoleSnapshots r tr) :
    RoleSnapshots r (m.next tr) := by
  rcases hkind with hrcv | hno
  · cases m <;> try exact False.elim hrcv
    case decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
      exact roleSnapshots_decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped h
    case decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped =>
      exact roleSnapshots_decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped h
    case reject draws => exact roleSnapshots_reject draws h
  · exact roleSnapshots_of_noSessionEffect hno h

end Symbolic.Swarm.CREF
