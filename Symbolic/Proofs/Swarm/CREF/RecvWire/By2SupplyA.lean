/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepStart -- proof-setup: allow-public-import
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
public import Symbolic.Proofs.Swarm.CREF.RecvWire.FreshStepInit -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStampInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBob
public import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2 -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Xpl.Steps
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.Compress.CompPres
import VCVio.EvalDist.ProbabilityNotation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Receiver-Chain Ratchet-Key `Nodup` and `TRRecvFreshAll` on `MatchedPrefix` Runs

Proves `traceStatesP_rk_move_next` across all stored `TRState` snapshots and derives
`TR.TRRecvFreshAll` on `MatchedPrefix` executions via `FreshStepInit.trRecvFreshAllAt_nonSetup`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

open DY.Libsignal.PQXDH (BobHandshakeOut BobKeyHandles PreKeyMsgHandles bobHandshake)

cref_open

open DY DY.Libsignal DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (TRState RecvChain findRecvChain setRecvChain)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvHistStep2

variable (interpretation : ExternInterpretation)

/-! ## `Nodup` of `st.recv.map RecvChain.ratchetKey` on `runTraceMoves r₀ ms` -/

private abbrev PRk (st : TRState) : Prop := (st.recv.map RecvChain.ratchetKey).Nodup

private theorem pRk_setRecvChain {st : TRState} (hst : PRk st) (c' : RecvChain) (spqr' : DY.Bytes) :
    PRk { st with recv := setRecvChain st.recv c', spqr := spqr' } := by
  have hmap : (setRecvChain st.recv c').map RecvChain.ratchetKey = st.recv.map RecvChain.ratchetKey := by
    unfold setRecvChain; rw [List.map_map]; apply List.map_congr_left
    intro d _; dsimp only [Function.comp_def]; split
    · next hEq => exact (beq_iff_eq.mp hEq).symm
    · rfl
  unfold PRk at hst ⊢; dsimp only; rwa [hmap]

private theorem pRk_pushRecvChain {st : TRState} {pk rk1 : DY.Bytes} {c : RecvChain}
    (hst : PRk st) (hfind : findRecvChain st.recv pk = none)
    (hhalf : TripleRatchet.recvHalfStep st.toDRState pk = some (rk1, c)) :
    (TripleRatchet.pushRecvChain st.recv c |>.map RecvChain.ratchetKey).Nodup := by
  have hc_pk : c.ratchetKey = pk := by unfold TripleRatchet.recvHalfStep at hhalf; split at hhalf <;> cases hhalf; rfl
  have hnot : pk ∉ st.recv.map RecvChain.ratchetKey := fun hmem => by
    obtain ⟨d, hd, hdk⟩ := List.mem_map.mp hmem
    exact List.find?_eq_none.mp hfind d hd (beq_iff_eq.mpr hdk)
  unfold TripleRatchet.pushRecvChain; rw [List.map_drop, List.map_append, List.map_singleton, hc_pk]
  exact (List.nodup_append.mpr ⟨hst, List.nodup_singleton pk,
    fun x hx y hy => by simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hnot (heq ▸ hx)⟩).drop

theorem traceStatesP_rk_move_next (m : Move) (tr : ExecTrace)
    (htr : TraceStatesP (fun st => (st.recv.map DY.Libsignal.TripleRatchet.RecvChain.ratchetKey).Nodup) tr) :
    TraceStatesP (fun st => (st.recv.map DY.Libsignal.TripleRatchet.RecvChain.ratchetKey).Nodup) (m.next tr) :=
  traceStatesP_move_next (P := PRk) (fun _ _ _ _ _ _ _ _ _ => List.nodup_singleton _)
    (fun _ _ _ _ _ _ _ _ _ _ c c' _ _ spqr' _ _ _ =>
      pRk_setRecvChain (by simp [PRk, TripleRatchet.pushRecvChain, TripleRatchet.maxReceiverChains]) c' spqr')
    (fun _ _ h => h) (fun st pk rk1 _ c hst hfind hhalf => pRk_pushRecvChain hst hfind hhalf)
    (fun _ c' _ _ spqr' _ hst _ => pRk_setRecvChain hst c' spqr') (fun _ _ _ _ _ hst _ => hst)
    m tr htr

/-! ## `TRRecvFreshAll` over `Move` Sequences and `MatchedPrefix` -/

private theorem trRecvFreshAll_snoc_move {r₀ : ProtocolSetup} {ms : List Move} (m : Move)
    (hsetup : m.isSetup = false)
    (hreach_pre : (runTraceMoves r₀ ms).Reachable reachability)
    (hreach_post : (runTraceMoves r₀ (ms ++ [m])).Reachable reachability)
    (hbob : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx shown,
      m = Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown →
      TR.TRRecvFreshAll r₀ (ms ++ [Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown]))
    (h : TR.TRRecvFreshAll r₀ ms) :
    TR.TRRecvFreshAll r₀ (ms ++ [m]) := by
  have hns := TR.trRecvFreshAllAt_nonSetup r₀
  have of_at : ∀ (hstep : TR.TRRecvFreshAllAt r₀ (m.next (runTraceMoves r₀ ms))),
      TR.TRRecvFreshAll r₀ (ms ++ [m]) := fun hstep => by
    change TR.TRRecvFreshAllAt r₀ _; rwa [runTrace_snoc]
  cases m with
  | setup _ _ _ => cases hsetup
  | aliceStart a b idStateIdx regIdxB bh shown =>
    exact TR.trRecvFreshAll_snoc_aliceStart r₀ ms a b idStateIdx regIdxB bh shown h
      (fun L hL rk s hs => TR.trRecvSid_fresh_alice r₀ ms hreach_pre L hL rk s hs)
  | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown =>
    exact hbob b a kh regIdxA mh pqIdx spqrMsgIdx shown rfl
  | encrypt me stateIdx coinsLen pqIdx wrap =>
    exact of_at (TR.trRecvFreshAllAt_encrypt_next me stateIdx coinsLen pqIdx wrap (by rwa [← runTrace_snoc]) h)
  | encryptAbort me stateIdx =>
    exact of_at (TR.trRecvFreshAllAt_encryptAbort_next me stateIdx h)
  | encryptFail me stateIdx coinsLen =>
    exact of_at (TR.trRecvFreshAllAt_encryptFail_next me stateIdx coinsLen h)
  | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
    exact of_at (TR.trRecvFreshAllAt_decrypt_next
      (fun _ hst => traceStatesP_of_getLocalState (traceStatesP_runTraceMoves traceStatesP_rk_move_next r₀ ms) hst)
      (by rwa [← runTrace_snoc]) h)
  | decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped =>
    exact of_at (TR.trRecvFreshAllAt_decryptSkipped_next (by rwa [← runTrace_snoc]) h)
  | _ => exact of_at (hns.preserves_move_admin _ trivial _ h)

private theorem trRecvFreshAll_take_of_modelRun {r₀ : ProtocolSetup} {ms₀ : List Move} (hrun : ModelRun r₀ ms₀)
    (hbob : ∀ (i : Nat) b a kh regIdxA mh pqIdx spqrMsgIdx shown,
      ms₀[i]? = some (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown) →
      TR.TRRecvFreshAll r₀ (ms₀.take i) →
      TR.TRRecvFreshAll r₀ (ms₀.take i ++ [Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown])) :
    ∀ k ≤ ms₀.length, TR.TRRecvFreshAll r₀ (ms₀.take k)
  | 0, _ => TR.trRecvFreshAll_nil r₀
  | k + 1, hk => by
    have htake : ms₀.take (k + 1) = ms₀.take k ++ [ms₀[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
    rw [htake]
    have hpre := trRecvFreshAll_take_of_modelRun hrun hbob k (Nat.le_of_lt hk)
    exact trRecvFreshAll_snoc_move ms₀[k] (hrun.2.1 ms₀[k] (List.getElem_mem hk))
      (hrun.2.2.1.2.2 k) (by rw [← htake]; exact hrun.2.2.1.2.2 (k + 1))
      (fun b a kh regIdxA mh pqIdx spqrMsgIdx shown hm_eq =>
        hbob k b a kh regIdxA mh pqIdx spqrMsgIdx shown
          ((List.getElem?_eq_getElem hk).trans (congrArg some hm_eq)) hpre)
      hpre

private theorem bobHandshake_run_ek_sent {T : ExecTrace} {b a : Participant}
    {kh : BobKeyHandles} {regIdxA ekIdx ctIdx : Nat} {o : BobHandshakeOut}
    (ho : ((bobHandshake b a kh regIdxA ekIdx ctIdx).run T).1 = some o) :
    T.getMessageSentAt ekIdx = some o.ek := by
  classical
  let f (o' : BobHandshakeOut) : Traceful Unit :=
    if o' = o then Random.genRand 32 >>= fun _ => pure () else pure ()
  have hstep : (fun t => t = T ∨ T.getMessageSentAt ekIdx = some o.ek)
      (((bobHandshake b a kh regIdxA ekIdx ctIdx >>= f).run T).2.val) := by
    refine Symbolic.Swarm.COMPOSED.CompTrace.bind_bobHandshake_at
      (Inv := fun t => t = T ∨ T.getMessageSentAt ekIdx = some o.ek) b a kh regIdxA ekIdx ctIdx T
      (Or.inl rfl) (fun _ _ _ _ _ _ ek _ _ _ _ _ _ _ _ hek _ _ _ => ?_)
    dsimp only [f]; split
    · next heq =>
      subst heq; right; show T.getMessageSentAt ekIdx = some ek
      rw [DY.Trace.getMessageSentAt_eq_1]
      simp only [show (T.at? ekIdx : Option Network.ExecEntryT) = some ⟨ek⟩ from hek]
    · left; rw [DY.Traceful.run_pure]
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, ho, TR.bobHandshake_run_snd] at hstep
  simp only [f, ↓reduceIte, DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure] at hstep
  rcases hstep with heq | hgoal
  · have hlen := congrArg Trace.length heq; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen
  · exact hgoal

private theorem bobStart_ek_not_mem_bobDoneBaseKeys
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent} {i : Nat} {b a : Participant} {kh : BobKeyHandles}
    {regIdxA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    {o : BobHandshakeOut} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hpath : PathFaithful interpretation r S g ms τ)
    (hmi : ms[i]? = some (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown))
    (ho : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run (runTraceMoves r (ms.take i))).1 = some o) :
    o.ek ∉ bobDoneBaseKeys (runTraceMoves r (ms.take i)) := by
  intro hmem
  have hlt : i < ms.length := (List.getElem?_eq_some_iff.mp hmi).1
  set m := Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown
  have hms : ms = ms.take i ++ (m :: ms.drop (i + 1)) := by
    have hdrop : ms.drop i = m :: ms.drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := hlt),
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hmi)]
    rw [← hdrop, List.take_append_drop]
  have hanc := hmp.2.1.2.2.1.2.1; rw [hms, b5_movesAnchored_append] at hanc
  obtain ⟨k, hk⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by have := hanc.2.1.1; omega⟩
  have hcons : ∃ tail, m.vis (runTraceMoves r (ms.take i)) =
      ⟨.recv, received (runTraceMoves r (ms.take i)) [mh.ek, mh.ct, mh.msg] ++
        (bobOpkPk b kh (runTraceMoves r (ms.take i))).toList, .preKeyRecv, none⟩ :: tail :=
    ⟨_, by simp only [m, hk, xpl_vis_eq, xpl_ownVis, bobVis, List.cons_append, List.take_succ_cons]; rfl⟩
  obtain ⟨tail, hcons⟩ := hcons
  have hfull := hmp.2.2.2.2.2
  have hvis_split : runVis r ms = runVis r (ms.take i) ++ (m.vis (runTraceMoves r (ms.take i)) ++
      (runMoves (ms.drop (i + 1)) (m.next (runTraceMoves r (ms.take i)))).2) := by
    conv_lhs => rw [hms]; rw [runVis_append, runMoves_cons_snd]
  rw [hvis_split, hcons, List.cons_append] at hfull
  have hle_vis : (runVis r (ms.take i)).length ≤ τ.length := by
    rw [hfull.length_eq, List.length_append]; omega
  have hτ_split : τ = τ.take (runVis r (ms.take i)).length ++ τ.drop (runVis r (ms.take i)).length :=
    (List.take_append_drop _ τ).symm
  rw [hτ_split] at hfull
  obtain ⟨hF₁, hF₂⟩ := xpl_forall₂_append_split (List.length_take_of_le hle_vis) hfull
  rcases hdrop_τ : τ.drop (runVis r (ms.take i)).length with _ | ⟨e, τ₂⟩
  · rw [hdrop_τ] at hF₂; cases hF₂
  · rw [hdrop_τ] at hF₂; cases hF₂ with
    | cons hEME _ =>
      have hkind : eventKind e = .recv := hEME.1
      cases e <;> try cases hkind
      rename_i wire
      have hmatch : PreKeyRecvOpkMatches interpretation r S g wire
          (o.ek :: (received (runTraceMoves r (ms.take i)) [mh.ct, mh.msg] ++
            (bobOpkPk b kh (runTraceMoves r (ms.take i))).toList)) := by
        simpa [received, eventBytes, bobHandshake_run_ek_sent ho] using hEME.2
      have ⟨p, hp, hbk⟩ : ∃ p, parsePreKeyWire wire = some p ∧
          p.baseKey.take 33 = ecKey (gamma interpretation S g o.ek) := by
        unfold PreKeyRecvOpkMatches at hmatch
        match hrest : received (runTraceMoves r (ms.take i)) [mh.ct, mh.msg] ++
            (bobOpkPk b kh (runTraceMoves r (ms.take i))).toList, hmatch with
        | [_, _], ⟨⟨p, hp, hb, _⟩, _⟩ => exact ⟨p, hp, hb⟩
        | [_, _, _], ⟨⟨p, hp, hb, _⟩, _⟩ => exact ⟨p, hp, hb⟩
      have hcs_split : callStarts τ =
          callStarts (τ.take (runVis r (ms.take i)).length) ++ (.recv wire :: callStarts τ₂) := by
        conv_lhs => rw [hτ_split, hdrop_τ]; unfold callStarts; rw [List.filter_append]
        simp [callStarts, eventKind]
      have hcall : (callStarts τ)[callCount (runVis r (ms.take i))]? = some (.recv wire) := by
        rw [hcs_split, Stage1Wire.callCount_of_forall₂_eventMatchesEntry hF₁,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      exact TR.G1.Spine.not_bobStart_of_bobDone hpath hmi hcall hp ⟨o.ek, hmem, hbk.symm⟩ rfl

/-- Full-run `TR.TRRecvFreshAll r ms` from `MatchedPrefix`. -/
theorem trRecvFreshAll_of_matchedPrefix
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent} (hmp : MatchedPrefix interpretation r S who g ms τ) :
    TR.TRRecvFreshAll r ms := by
  simpa [List.take_length] using trRecvFreshAll_take_of_modelRun hmp.2.1
    (fun i b a kh regIdxA mh pqIdx spqrMsgIdx shown hmi hpre =>
      TR.trRecvFreshAll_snoc_bobStart r (ms.take i) b a kh regIdxA mh pqIdx spqrMsgIdx shown hpre
        fun o ho rkey => TR.bobStart_sid_fresh (hmp.2.1.2.2.1.2.2 i) ho
          (bobStart_ek_not_mem_bobDoneBaseKeys interpretation hmp hmp.2.2.2.1 hmi ho) rkey)
    ms.length (Nat.le_refl _)

end Symbolic.Swarm.CREF
