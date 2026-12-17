/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.WsIdx1Prefix81EnumAux
public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp81Core

@[expose] public section
set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81Enum

open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.HwEvents
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Common443.CompRVariantFree38
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix40Enum
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.MacGuardGen
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78a
  (at?_append_other_eq' at?_append_same_eq')

attribute [local irreducible] setupPublic setupSecret

theorem at?_pqEv_encNextTr (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq j : Nat) :
    ((encNextTr tr₂ me sIdx stA cl pq).at? j :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
    (tr₂.at? j : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) := by
  unfold encNextTr encPreSaltTr; dsimp only
  rw [at?_append_other_eq' _ (NetE _) rfl, at?_append_other_eq' _ (TRStE _ _) rfl,
      at?_append_other_eq' _ (TREvE _) rfl, at?_append_other_eq' _ (TREvE _) rfl,
      at?_append_other_eq' _ (NetE _) rfl, at?_append_other_eq' _ (RndE _) rfl,
      at?_append_other_eq' _ (RndE _) rfl]

theorem at?_pqEv_iniAliceStartTr (tr : ExecTrace) (a b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((iniAliceStartTr tr a b o).at? j :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
    if j = tr.length + 5 then
      some ⟨DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk
        o.opk o.ek o.ct o.keys⟩
    else
      (tr.at? j : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) := by
  unfold iniAliceStartTr; dsimp only
  rw [at?_append_other_eq' _ (TRStE _ _) rfl, at?_append_other_eq' _ (CEvE _) rfl,
      at?_append_other_eq' _ (TREvE _) rfl, at?_append_same_eq',
      at?_append_other_eq' _ (NetE _) rfl, at?_append_other_eq' _ (NetE _) rfl,
      at?_append_other_eq' _ (RndE _) rfl, at?_append_other_eq' _ (RndE _) rfl,
      at?_append_other_eq' _ (RndE _) rfl]
  simp only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]

theorem aliceDone_tr_bob_pin {r : Records} {pre₀ mid₁ mid₂ mid₃ : List Move} {m₁ m₂ : Move}
    {tr₁ tr₂ tr₃ tr_bob : ExecTrace} {a₀ b₀ : Participant}
    {o₁ : DY.Libsignal.PQXDH.AliceHandshakeOut}
    {me₁ me₂ : Participant} {s₁ cl₁ pq₁ s₂ cl₂ pq₂ : Nat}
    {stA₁ stA₁' : DY.Libsignal.TripleRatchet.TRState}
    {a' b' : Participant} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {j : Nat}
    (hNe : r.alice ≠ r.bob)
    (htr₁ : tr₁ = (runMoves pre₀ (setupTrace r)).1)
    (hpre₀ : MovesFrom InvisibleNoEffect (setupTrace r) pre₀)
    (htr₂ : tr₂ = (runMoves mid₁ (iniAliceStartTr tr₁ a₀ b₀ o₁)).1)
    (hmid₁ : MovesFrom InvisibleNoEffect (iniAliceStartTr tr₁ a₀ b₀ o₁) mid₁)
    (hm₁ : m₁.next tr₂ = encNextTr tr₂ me₁ s₁ stA₁ cl₁ pq₁)
    (htr₃ : tr₃ = (runMoves mid₂ (m₁.next tr₂)).1)
    (hmid₂ : MovesFrom InvisibleNoEffect (m₁.next tr₂) mid₂)
    (hm₂ : m₂.next tr₃ = encNextTr tr₃ me₂ s₂ stA₁' cl₂ pq₂)
    (htr_bob : tr_bob = (runMoves mid₃ (m₂.next tr₃)).1)
    (hmid₃ : MovesFrom InvisibleNoEffect (m₂.next tr₃) mid₃)
    (hEv : tr_bob.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone
      a' b' ikA ikB spk pqpk opk ek ct keys) j) :
    j = tr₁.length + 5 ∧ a' = a₀ ∧ b' = b₀ ∧ ikA = o₁.ikA ∧ ikB = o₁.ikB ∧
    spk = o₁.spk ∧ pqpk = o₁.pqpk ∧ opk = o₁.opk ∧ ek = o₁.ek ∧ ct = o₁.ct ∧
    keys = o₁.keys := by
  have hEvEq :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
      (E := DY.Libsignal.PQXDH.PQXDHEvent)
  rw [htr_bob, eventLoggedAt_of_movesFrom_invisibleNoEffect hmid₃, hm₂] at hEv
  rw [hEvEq, at?_pqEv_encNextTr, ← hEvEq] at hEv
  rw [htr₃, eventLoggedAt_of_movesFrom_invisibleNoEffect hmid₂, hm₁] at hEv
  rw [hEvEq, at?_pqEv_encNextTr, ← hEvEq] at hEv
  rw [htr₂, eventLoggedAt_of_movesFrom_invisibleNoEffect hmid₁] at hEv
  rw [hEvEq, at?_pqEv_iniAliceStartTr] at hEv
  split at hEv
  · next hjeq => cases hEv; exact ⟨hjeq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← hEvEq] at hEv
    rw [htr₁, eventLoggedAt_of_movesFrom_invisibleNoEffect hpre₀] at hEv
    exfalso
    rcases CompSetupSecrecy.setupTrace_eventLoggedAt_cases hNe hEv with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem allSentNet_tr_bob {tr₁ tr₂ tr₃ tr_bob : ExecTrace} {a b : Participant}
    {o₁ : DY.Libsignal.PQXDH.AliceHandshakeOut} {mid₁ mid₂ mid₃ : List Move}
    {me₁ me₂ : Participant} {s₁ cl₁ pq₁ s₂ cl₂ pq₂ : Nat}
    {wr₁ wr₂ : Option (Nat × Nat)} {stA₁ stA₁' : DY.Libsignal.TripleRatchet.TRState}
    (htr₂ : tr₂ = (runMoves mid₁ (iniAliceStartTr tr₁ a b o₁)).1)
    (hmid₁ : MovesFrom InvisibleNoEffect (iniAliceStartTr tr₁ a b o₁) mid₁)
    (hm₁ : (Move.encrypt me₁ s₁ cl₁ pq₁ wr₁).next tr₂ = encNextTr tr₂ me₁ s₁ stA₁ cl₁ pq₁)
    (htr₃ : tr₃ = (runMoves mid₂ ((Move.encrypt me₁ s₁ cl₁ pq₁ wr₁).next tr₂)).1)
    (hmid₂ : MovesFrom InvisibleNoEffect ((Move.encrypt me₁ s₁ cl₁ pq₁ wr₁).next tr₂) mid₂)
    (hm₂ : (Move.encrypt me₂ s₂ cl₂ pq₂ wr₂).next tr₃ = encNextTr tr₃ me₂ s₂ stA₁' cl₂ pq₂)
    (htr_bob : tr_bob = (runMoves mid₃ ((Move.encrypt me₂ s₂ cl₂ pq₂ wr₂).next tr₃)).1)
    (hmid₃ : MovesFrom InvisibleNoEffect ((Move.encrypt me₂ s₂ cl₂ pq₂ wr₂).next tr₃) mid₃) :
    AllSentNet tr₁.length
      (fun raw => raw = encOut tr₂ stA₁ cl₁ pq₁ ∨ raw = encOut tr₃ stA₁' cl₂ pq₂) tr_bob := by
  let P := fun raw => raw = encOut tr₂ stA₁ cl₁ pq₁ ∨ raw = encOut tr₃ stA₁' cl₂ pq₂
  have h1 : AllSentNet tr₁.length P (iniAliceStartTr tr₁ a b o₁) := by
    dsimp only [iniAliceStartTr]
    refine allSentNet_of_xnoSent (Trace.append_le _ _) ?_
      (xnoSent_append_other _ (CompTrace.TRStE a _) rfl)
    refine allSentNet_of_xnoSent (Trace.append_le _ _) ?_
      (xnoSent_append_other _ (CompTrace.CEvE _) rfl)
    refine allSentNet_of_xnoSent (Trace.append_le _ _) ?_
      (xnoSent_append_tr _ _ rfl)
    refine allSentNet_of_xnoSent (Trace.append_le _ _) ?_
      (xnoSent_append_other _ (CompTrace.PQEvE _) rfl)
    refine allSentNet_of_xnoSent (Trace.append_le _ _) ?_
      (xnoSent_append_other _ (CompTrace.NetE o₁.ct) rfl)
    refine allSentNet_of_xnoSent (Trace.append_le _ _) ?_
      (xnoSent_append_other _ (CompTrace.NetE o₁.ek) rfl)
    refine allSentNet_of_xnoSent (Trace.append_le _ _) ?_
      (xnoSent_append_other _ (CompTrace.RndE 32) rfl)
    refine allSentNet_of_xnoSent (Trace.append_le _ _) ?_
      (xnoSent_append_other _ (CompTrace.RndE 32) rfl)
    exact allSentNet_of_xnoSent (Trace.append_le _ _) (allSentNet_self _ _)
      (xnoSent_append_other _ (CompTrace.RndE 32) rfl)
  have h2 : AllSentNet tr₁.length P tr₂ := by
    have h := allSentNet_runMoves_of_movesFrom hmid₁ h1; rw [← htr₂] at h; exact h
  have h3 : AllSentNet tr₁.length P ((Move.encrypt me₁ s₁ cl₁ pq₁ wr₁).next tr₂) :=
    allSentNet_encrypt me₁ s₁ cl₁ pq₁ wr₁ tr₂ h2 fun raw hraw => by
      rw [hm₁, lastSent_encNextTr] at hraw; exact Or.inl (Option.some.inj hraw).symm
  have h4 : AllSentNet tr₁.length P tr₃ := by
    have h := allSentNet_runMoves_of_movesFrom hmid₂ h3; rw [← htr₃] at h; exact h
  have h5 : AllSentNet tr₁.length P ((Move.encrypt me₂ s₂ cl₂ pq₂ wr₂).next tr₃) :=
    allSentNet_encrypt me₂ s₂ cl₂ pq₂ wr₂ tr₃ h4 fun raw hraw => by
      rw [hm₂, lastSent_encNextTr] at hraw; exact Or.inr (Option.some.inj hraw).symm
  rw [htr_bob]; exact allSentNet_runMoves_of_movesFrom hmid₃ h5

abbrev Split81PrefixAtomGen (r : Records) (tr₁ tr₂ tr₃ tr₄ tr₅ : ExecTrace)
    (cl₁ cl₂ cl₅ : Nat) (PBob : DY.Bytes → Prop) (u : DY.Bytes) : Prop :=
  let o₁ := Census443Defs.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₁ := Census443Defs.iniAliceStartState tr₁ r.bob o₁
  let stA₁' := Census443Defs.encSt tr₂ stA₁ cl₁
  let o₂ := Census443Defs.iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₂ := Census443Defs.iniAliceStartState tr₄ r.bob o₂
  u = o₁.ek ∨ u = o₁.ct ∨
  u = Census443Defs.encOut tr₂ stA₁ cl₁ (tr₂.length + 2) ∨
  u = Census443Defs.encOut tr₃ stA₁' cl₂ (tr₃.length + 2) ∨
  u = o₂.ek ∨ u = o₂.ct ∨
  u = Census443Defs.encOut tr₅ stA₂ cl₅ (tr₅.length + 2) ∨
  u = randTerm tr₂.length 32 ∨ u = randTerm tr₃.length 32 ∨ u = randTerm tr₅.length 32 ∨
  u = serAlice r stA₁ ∨ u = serAlice r stA₁' ∨
  u = serAlice r (Census443Defs.encSt tr₃ stA₁' cl₂) ∨
  u = serAlice r stA₂ ∨ u = serAlice r (Census443Defs.encSt tr₅ stA₂ cl₅) ∨ PBob u

end Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81Enum
