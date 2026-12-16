/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.Random
import DY.Actions.ProtocolEvent
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import Symbolic.Proofs.Swarm.Compress.CompPres
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# One-Time Pre-Key Usage Preservation

Proves that Bob's one-time pre-key is unused on `setupTrace r` and that `opkUsedB` is preserved
by quiet (`NoSessionEffect`) moves and by any move sequence outside an OPK-consuming `Move.bobStart`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

open DY DY.Libsignal DY.Libsignal.TripleRatchet DY.Libsignal.PQXDH
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.HwEvents
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Proofs.DyWP.CompStepWP

/-! ## `NoMatchingEvent` and `opkUsedB` -/

private def NoMatchingEvent (p : PQXDHEvent → Bool) (tr : ExecTrace) : Prop :=
  ∀ j (e : PQXDHEntry), tr.at? j = some e → p e.ev = false

private abbrev isOpkUsedPred (b : Participant) (opkPk : DY.Bytes) : PQXDHEvent → Bool
  | .OPKUsed b' o => b' == b && o == opkPk
  | _ => false

private theorem opkUsedB_eq_false_iff (tr : ExecTrace) (b : Participant) (opkPk : DY.Bytes) :
    opkUsedB tr b opkPk = false ↔ NoMatchingEvent (isOpkUsedPred b opkPk) tr := by
  have heq : opkUsedB tr b opkPk =
      (DY.Libsignal.PQXDH.anyEventOnTrace PQXDHEvent) tr (isOpkUsedPred b opkPk) := by
    unfold opkUsedB; congr 1; funext x; cases x <;> rfl
  rw [heq, NoMatchingEvent, DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_false]
  constructor
  · intro h j e hj
    have hlt : j < tr.length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := PQXDHEntry) tr j; rwa [hj] at this
    simpa only [hj, Bool.not_eq_true] using h j (List.mem_range.mpr hlt)
  · intro h i _; rcases hi : (tr.at? i : Option PQXDHEntry) with _ | e
    · simp
    · simpa using h i e hi

private theorem noMatchingEvent_append_nonEvent {p : PQXDHEvent → Bool}
    {T : Type} [ExecTraceTypes.Has T] {x : T}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQXDHEntry) = none)
    {tr : ExecTrace} (htr : NoMatchingEvent p tr) : NoMatchingEvent p (tr.append x) :=
  fun j e h => (at?_append_cases h).elim (fun h' => htr j e h'.2) fun h' => by rw [hnone] at h'; cases h'.2

private theorem noMatchingEvent_append_event {p : PQXDHEvent → Bool}
    {tr : ExecTrace} (htr : NoMatchingEvent p tr) {ev : PQXDHEvent} (hev : p ev = false) :
    NoMatchingEvent p (tr.append (PQEvE ev)) := fun j e h =>
  (at?_append_cases h).elim (fun h' => htr j e h'.2) fun h' => by
    have hp := h'.2; rw [proj_inj_eq] at hp; rcases e with ⟨ev'⟩; cases hp; exact hev

theorem opkUsedB_mono {tr₁ tr₂ : ExecTrace} {b : Participant} {opkPk : DY.Bytes}
    (hle : tr₁ ≤ tr₂) (h : opkUsedB tr₁ b opkPk = true) : opkUsedB tr₂ b opkPk = true := by
  rcases h₂ : opkUsedB tr₂ b opkPk with _ | _
  · have hno₁ : NoMatchingEvent (isOpkUsedPred b opkPk) tr₁ := fun j e hj =>
      (opkUsedB_eq_false_iff tr₂ b opkPk).mp h₂ j e (by
        have := Trace.at?_le (EntryT := PQXDHEntry) tr₁ tr₂ j hle; rwa [hj] at this)
    rw [(opkUsedB_eq_false_iff tr₁ b opkPk).mpr hno₁] at h; cases h
  · rfl

/-! ## Per-move preservation via `CompStepWP` -/

private theorem invOpk_move_of_not_bobStart (b0 : Participant) (opk0 : DY.Bytes) (m : Move)
    (hnot : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx shown, m ≠ .bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown) :
    Preserves (NoMatchingEvent (isOpkUsedPred b0 opk0)) (Move.act m) := by
  have hpq : ∀ {tr} (ev : PQXDHEvent), (match ev with | .OPKUsed .. => False | _ => True) →
      NoMatchingEvent (isOpkUsedPred b0 opk0) tr →
      NoMatchingEvent (isOpkUsedPred b0 opk0) (tr.append (PQEvE ev)) := fun ev hev h =>
    noMatchingEvent_append_event h (by cases ev <;> first | rfl | exact hev.elim)
  exact Symbolic.Proofs.Swarm.Compress.CompPres.preserves_move_inertTR m
    (fun _ => noMatchingEvent_append_nonEvent rfl) (fun _ => noMatchingEvent_append_nonEvent rfl)
    (fun _ => noMatchingEvent_append_nonEvent rfl) (fun _ _ => noMatchingEvent_append_nonEvent rfl)
    (fun ev hev h => noMatchingEvent_append_event h (by cases ev <;> first | exact hev.elim | rfl))
    (fun a b w _ => Symbolic.Proofs.Swarm.Compress.CompPres.preserves_setupAct a b w
      (fun _ => noMatchingEvent_append_nonEvent rfl) (fun _ => noMatchingEvent_append_nonEvent rfl)
      (fun _ _ _ => hpq _ trivial) (fun _ => hpq _ trivial)
      (fun _ => hpq _ trivial) (fun _ => hpq _ trivial)
      (fun _ _ => noMatchingEvent_append_nonEvent rfl))
    (fun a b idStateIdx regIdxB h _ _ => preserves_aliceStart
      (fun _ _ => noMatchingEvent_append_nonEvent rfl) (fun _ _ => noMatchingEvent_append_nonEvent rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ => hpq _ trivial)
      (fun _ _ => noMatchingEvent_append_nonEvent rfl) (fun _ _ => noMatchingEvent_append_nonEvent rfl)
      (fun _ _ _ => noMatchingEvent_append_nonEvent rfl) a b idStateIdx regIdxB h)
    (fun b a kh regIdxA mh pqIdx spqrMsgIdx shown hm =>
      False.elim (hnot b a kh regIdxA mh pqIdx spqrMsgIdx shown hm))

private theorem invOpk_bobStart_or_terms4 (b0 : Participant) (opk0 : DY.Bytes)
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (shown : Nat)
    (tr : ExecTrace) (htr : NoMatchingEvent (isOpkUsedPred b0 opk0) tr) :
    NoMatchingEvent (isOpkUsedPred b0 opk0) ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).next tr) ∨
      ∃ ek ct raw opkPk, received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList = [ek, ct, raw, opkPk] := by
  let Inv := NoMatchingEvent (isOpkUsedPred b0 opk0)
  have htrEv : ∀ t ev, Inv t → Inv (t.append (TREvE ev)) := fun _ _ => noMatchingEvent_append_nonEvent rfl
  have hcEv : ∀ t ev, Inv t → Inv (t.append (CEvE ev)) := fun _ _ => noMatchingEvent_append_nonEvent rfl
  have htrSt : ∀ t p st, Inv t → Inv (t.append (TRStE p st)) := fun _ _ _ => noMatchingEvent_append_nonEvent rfl
  rcases hopk : kh.opk with _ | opkIdx
  · left; unfold Move.next Move.act; rw [XplSteps.xrun_bind_unit]
    sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
    refine bind_bobHandshake_at b a kh regIdxA mh.ek mh.ct tr htr fun _ _ _ opkSk _ _ _ _ _ _ _ _ _ hopk' _ _ _ _ _ => ?_
    have hnone : opkSk = none := hopk'.elim (·.2) fun ⟨_, _, hs, _⟩ => by rw [hopk] at hs; cases hs
    subst hnone
    refine (show Preserves Inv _ by
      dsimp only [Option.map]
      refine Preserves.bind (Preserves.receiveSignalMsg mh.msg) fun msg =>
        Preserves.bind (preserves_ensureReceiverChain (fun _ _ => noMatchingEvent_append_nonEvent rfl) _ msg.ratchetKey)
          fun ⟨st, c, _⟩ => ?_
      dsimp only; split
      · split
        · refine Preserves.bind (preserves_sendMessage (fun _ _ => noMatchingEvent_append_nonEvent rfl) _) fun _ =>
            Preserves.bind (Preserves.receiveMessage pqIdx) fun pqSalt =>
            Preserves.bind (Preserves.verifyMacAndDecrypt st msg pqSalt _) fun _ =>
            Preserves.bind Preserves.traceLength fun _ =>
            Preserves.bind (preserves_logEvent_pq (fun _ h => noMatchingEvent_append_event h rfl)) fun _ => ?_
          split <;>
          · try refine Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ => ?_
            exact Preserves.bind (preserves_logEvent_c (hcEv · _)) fun _ =>
              Preserves.bind Preserves.traceLength fun _ =>
              Preserves.bind (preserves_logSkippedKeys htrEv _ _ _ _ _ _ _) fun _ =>
              Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              preserves_logMessageKeyAndStore htrEv htrSt b _ .receiver _ _ _ _ _ _
        · exact Preserves.failure
      · exact Preserves.failure) tr htr
  · unfold Move.next Move.act; rw [XplSteps.xrun_bind_unit]
    sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
    refine bind_bobHandshake_at (Inv := fun t => Inv t ∨ ∃ ek ct raw opkPk,
          received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList = [ek, ct, raw, opkPk])
      b a kh regIdxA mh.ek mh.ct tr (Or.inl htr) fun _ _ _ _ _ _ ek ct _ _ _ _ _ hopkSt _ hek hct _ _ => ?_
    rcases hopkSt with ⟨hnone, _⟩ | ⟨idx, o, hsome, rfl, hstO⟩
    · rw [hopk] at hnone; cases hnone
    · unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
      rw [run_bind_assoc_snd]
      refine bind_receiveMessage_at (Inv := fun t => Inv t ∨ ∃ ek ct raw opkPk,
            received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList = [ek, ct, raw, opkPk])
        mh.msg tr (Or.inl htr) fun raw hraw _ => Or.inr ⟨ek, ct, raw, DY.DiffieHellman.dhPk o, ?_⟩
      have h4 : bobOpkPk b kh tr = some (DY.DiffieHellman.dhPk o) := by
        unfold bobOpkPk DY.Libsignal.PQXDH.getKey; rcases kh with ⟨_, _, _, oi⟩; dsimp only at hsome ⊢
        subst hsome; dsimp only [Option.bind]
        rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hstO]
        simp [_root_.guard, run_bind_fst, Traceful.run_pure]
      simp only [Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt] at hek hct hraw
      simp [received, DY.Trace.getMessageSentAt_eq_1, hek, hct, hraw, h4]

theorem opkUsedB_next_of_not_bobStart (tr : ExecTrace) (b0 : Participant) (opk0 : DY.Bytes) (m : Move)
    (hnot : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx shown, m ≠ .bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown) :
    opkUsedB (m.next tr) b0 opk0 = opkUsedB tr b0 opk0 := by
  rcases h : opkUsedB tr b0 opk0 with _ | _
  · exact (opkUsedB_eq_false_iff (m.next tr) b0 opk0).mpr
      (invOpk_move_of_not_bobStart b0 opk0 m hnot tr ((opkUsedB_eq_false_iff tr b0 opk0).mp h))
  · exact opkUsedB_mono ((Move.act m).run tr).2.property h

theorem opkUsedB_setupTrace (r : ProtocolSetup) (b0 : Participant) (opk0 : DY.Bytes) :
    opkUsedB (setupTrace r) b0 opk0 = false := by
  change opkUsedB (r.setupMove.next Trace.nil) b0 opk0 = false
  rw [opkUsedB_next_of_not_bobStart Trace.nil b0 opk0 r.setupMove (fun _ _ _ _ _ _ _ _ h => nomatch h)]
  unfold opkUsedB; rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]; simp [DY.Trace.length_eq_1]

/-! ## Explanation-block and quiet-move preservation of `opkUsedB` -/

/-- A move with `NoSessionEffect` leaves `opkUsedB` unchanged. -/
theorem rpk_opkUsedB_quiet {tr : ExecTrace} {m : Move} (h : NoSessionEffect tr m)
    (b0 : Participant) (opk0 : DY.Bytes) :
    opkUsedB (m.next tr) b0 opk0 = opkUsedB tr b0 opk0 := by
  have hle : tr ≤ m.next tr := ((Move.act m).run tr).2.property
  rcases h0 : opkUsedB tr b0 opk0 with _ | _
  · refine (opkUsedB_eq_false_iff _ b0 opk0).2 fun j e hj => ?_
    by_cases hlt : j < tr.length
    · have hj' : j < (m.next tr).length := Nat.lt_of_lt_of_le hlt (Trace.length_le _ _ hle)
      have heq : ((m.next tr).at? j : Option PQXDHEntry) = tr.at? j := by
        simp only [Trace.at?, hlt, hj', ↓reduceDIte, Trace.at_le tr (m.next tr) j hlt hle]
      exact (opkUsedB_eq_false_iff _ b0 opk0).1 h0 j e (heq ▸ hj)
    · have hj' : j < (m.next tr).length := by unfold Trace.at? at hj; split at hj <;> [assumption; cases hj]
      exact Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.nonSessionPQAt_pred_eq_false
        (h j (by simp only [newIndices, List.mem_range'_1]; omega)).2.1 hj
  · exact opkUsedB_mono hle h0

theorem rpk_opkUsedB_movesFrom_quiet (b0 : Participant) (opk0 : DY.Bytes) :
    ∀ (tr : ExecTrace) (δ : List Move), MovesFrom (fun tr m => NoSessionEffect tr m) tr δ →
      opkUsedB (runMoves δ tr).1 b0 opk0 = opkUsedB tr b0 opk0
  | _, [], _ => rfl
  | tr, m :: δ, ⟨h, hδ⟩ => by
    simp only [runMoves]; rw [rpk_opkUsedB_movesFrom_quiet b0 opk0 (m.next tr) δ hδ, rpk_opkUsedB_quiet h]

theorem not_opkNamed_true_of_opkNamed_false {r : ProtocolSetup} {b : HwBytes}
    (h : OpkNamed r b false) : ¬ OpkNamed r b true := by
  rcases h with ⟨p₁, hp₁, hnone⟩; rintro ⟨p₂, hp₂, hsome, _⟩
  cases hp₁.symm.trans hp₂; rw [hnone] at hsome; cases hsome

theorem not_opkNamed_true_of_parsePreKeyWire_none {r : ProtocolSetup} {b : HwBytes}
    (h : parsePreKeyWire b = none) : ¬ OpkNamed r b true := by
  rintro ⟨p, hp, _⟩; rw [h] at hp; cases hp

theorem not_opkNamed_true_of_preKeyId_isNone {r : ProtocolSetup} {b : HwBytes}
    {pf : PreKeyFields} (hp : parsePreKeyWire b = some pf) (hnone : pf.preKeyId = none) :
    ¬ OpkNamed r b true := by
  rintro ⟨p, hp', hsome, _⟩; cases hp.symm.trans hp'; rw [hnone] at hsome; cases hsome

private theorem opkUsedB_next_eq_of_forall₂ {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {b0 : Participant} {opk0 : DY.Bytes} {tr : ExecTrace} {m : Move}
    {blk : List MachineEvent} (hs : m.isSetup = false) (ha : m.LogsSessionCompletion tr)
    (hm : List.Forall₂ (EventMatchesEntry interpretation r S g) blk (m.vis tr))
    (hcond : (∀ e ∈ blk, eventKind e ≠ .accept) ∨ (∀ b, MachineEvent.recv b ∈ blk → ¬ OpkNamed r b true)) :
    opkUsedB (m.next tr) b0 opk0 = opkUsedB tr b0 opk0 := by
  by_cases hbob : ∃ b a kh regIdxA mh pqIdx spqrMsgIdx shown, m = .bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown
  · rcases hbob with ⟨b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx, shown, rfl⟩
    rcases hcond with hnoacc | hnoopk
    · refine rpk_opkUsedB_quiet
        (noSessionEffect_of_no_accept (m := .bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown)
          trivial ha fun v hv hvk => ?_) b0 opk0
      obtain ⟨e, he, hev⟩ := xpl_forall₂_mem_right hm v hv
      exact hnoacc e he ((xpl_kind_of_matches hev).symm.trans hvk)
    · by_cases hv0 : (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).vis tr = []
      · exact rpk_opkUsedB_quiet (noSessionEffect_of_vis_nil hs ha hv0) b0 opk0
      · rcases shown with _ | n
        · exact absurd (by rw [xpl_vis_eq, exposures_nil_of_not_leakKind hs (by rintro ⟨⟩), List.append_nil]; rfl) hv0
        · rcases h0 : opkUsedB tr b0 opk0 with _ | _
          · refine (opkUsedB_eq_false_iff _ b0 opk0).mpr ?_
            rcases invOpk_bobStart_or_terms4 b0 opk0 b a kh regIdxA mh pqIdx spqrMsgIdx (n + 1) tr
                ((opkUsedB_eq_false_iff tr b0 opk0).mp h0) with hinv | ⟨ek, ct, raw, opkPk, h4⟩
            · exact hinv
            · exfalso
              have hvis : ∃ rest, (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx (n + 1)).vis tr =
                    ⟨.recv, [ek, ct, raw, opkPk], .preKeyRecv, none⟩ :: rest := by
                rw [xpl_vis_eq, exposures_nil_of_not_leakKind hs (by rintro ⟨⟩), List.append_nil]
                dsimp only [xpl_ownVis, bobVis]; rw [h4]; exact ⟨_, rfl⟩
              obtain ⟨rest, hvis⟩ := hvis; rw [hvis] at hm
              rcases hm with _ | @⟨e₀, _, _, _, ⟨hk, hlay⟩, _⟩
              cases e₀ with
              | recv bytes => exact hnoopk bytes List.mem_cons_self hlay.2
              | _ => cases hk
          · exact opkUsedB_mono ((Move.act _).run tr).2.property h0
  · exact opkUsedB_next_of_not_bobStart tr b0 opk0 m fun b a kh regIdxA mh pqIdx spqrMsgIdx shown hm' =>
      hbob ⟨b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx, shown, hm'⟩

theorem opkUsedB_runMoves_eq_of_forall₂ {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} (b0 : Participant) (opk0 : DY.Bytes) :
    ∀ (δ : List Move) (tr : ExecTrace) (blk : List MachineEvent),
      MovesFrom (fun tr m => m.isSetup = false ∧ m.LogsSessionCompletion tr) tr δ →
      List.Forall₂ (EventMatchesEntry interpretation r S g) blk (runMoves δ tr).2 →
      ((∀ e ∈ blk, eventKind e ≠ .accept) ∨ (∀ b, MachineEvent.recv b ∈ blk → ¬ OpkNamed r b true)) →
      opkUsedB (runMoves δ tr).1 b0 opk0 = opkUsedB tr b0 opk0
  | [], _, _, _, _, _ => rfl
  | m :: δ, tr, blk, ⟨⟨hs, ha⟩, hδ⟩, hm, hcond => by
    change List.Forall₂ _ blk (m.vis tr ++ (runMoves δ (m.next tr)).2) at hm
    have hlen : (m.vis tr).length ≤ blk.length := by rw [xpl_forall₂_length hm, List.length_append]; omega
    rw [← List.take_append_drop (m.vis tr).length blk] at hm
    obtain ⟨hm₁, hm₂⟩ := xpl_forall₂_append_split (by simp; omega) hm
    exact (opkUsedB_runMoves_eq_of_forall₂ b0 opk0 δ (m.next tr) _ hδ hm₂
      (hcond.elim (fun h => .inl fun e he => h e (List.mem_of_mem_drop he))
        (fun h => .inr fun b hb => h b (List.mem_of_mem_drop hb)))).trans
      (opkUsedB_next_eq_of_forall₂ hs ha hm₁
        (hcond.elim (fun h => .inl fun e he => h e (List.mem_of_mem_take he))
          (fun h => .inr fun b hb => h b (List.mem_of_mem_take hb))))

theorem opkUsedB_xplBlock_eq {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost} {ms₀ δ : List Move} {acc blk : List MachineEvent}
    (b0 : Participant) (opk0 : DY.Bytes) (hB : XplBlock interpretation r S who g ms₀ δ acc blk)
    (hcond : (∀ e ∈ blk, eventKind e ≠ .accept) ∨ (∀ b, MachineEvent.recv b ∈ blk → ¬ OpkNamed r b true)) :
    opkUsedB (runTraceMoves r (ms₀ ++ δ)) b0 opk0 = opkUsedB (runTraceMoves r ms₀) b0 opk0 := by
  have hanc' := xpl_movesAnchored_append_right ms₀ δ (setupTrace r) hB.run.2.2.1.2.1
  rw [← xpl_runTrace_eq] at hanc'; rw [runTrace_append]
  exact opkUsedB_runMoves_eq_of_forall₂ b0 opk0 δ (runTraceMoves r ms₀) blk
    (xpl_movesFrom_of δ _ (fun m hm => hB.run.2.1 m (List.mem_append_right _ hm)) hanc') hB.matched hcond

end Symbolic.Swarm.CREF
