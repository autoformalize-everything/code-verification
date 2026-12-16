/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Network

/-!
# Clean Schedule `stepView` for `bobStart` and Whisper Half-Rounds

Computes `stepView` for Call 3 (`stepView_s3`) and generic DH-ratchet `messageDecrypt` steps
(`stepView_ratchetDecTr`), and packages the inductive trace, state, and `stepView` data across all
10 clean whisper half-rounds (`h < 10`) in `CleanHalfRoundWitness` (`cleanHalfRound_at`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB

open scoped DY.Libsignal.Composed
open DY (Bytes Participant ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (TRState TREvent RecvChain kdfCk)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step VisEntry runTrace runSteps stepView
   bobVis decVis bobOpkPk pendingPreKey newIndices newRandoms
   received receivedPlaintext eventIdx isBobDone exposures pqExposureAt trExposureAt
   rngEntry randTerm)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (RndE NetE EvP EvT EvC rnd encMsg aliceTr aliceTrOpt recvKey ratchetState)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB dhsA t4 t5 t4_length bh1 kh1 o1 keys1)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0
  (evictedHooks0 evictedCompFitsPinned evictedI0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (ValidCoinLens ssClean cleanRecvTerm cleanMsgIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace
  (runSteps_append)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs ratchetKeyTimestamps append_len le_append_of_le at?_mono
   at?_append_at setupTrace_eq_t4
   encTrGen encTrGen_le
   pt2Clean coins2Clean key2Clean stA2Clean m2Clean trClean2 trClean2_length
   trClean3 trClean3_length
   mhClean3 dhsB0Clean stB0'Clean cB0Clean seedB0Clean stB3Clean bobStartSpqrKey0
   trClean4 trClean4_length s0_next_ok s1_next_ok s2_next_ok s3_next_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunRound
  (ratchetDecTr ratchetDecTr_length HalfRoundInv halfRound_step inv_at_4)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace
  (ssClean_succ)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
  (hrSender hrReceiver hrStHSend hrStHRecv hrTsSend hrIkSend hrIkRecv
   hr_swap_eqs hr_next_ts_mem ccs_get_send ccs_get_recv)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
  (pendingPreKey_eq_none_of_receiver_mk encTrGen_stepView_ok)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
  (newRandoms_self newRandoms_append_rnd newRandoms_append_non
   exposures_self exposures_append_nil pqExp_at_self_non trExp_at_self_non
   pqExp_at_self_ev trExp_at_self_ev
   eventIdx_self eventIdx_append_non eventIdx_append_ev
   receivedPlaintext_self receivedPlaintext_append_non receivedPlaintext_append_ev
   t5_def_eq)

local macro "tr_le" : tactic =>
  `(tactic| repeat first | exact DY.Trace.le_refl _ | refine le_append_of_le ?_ _)

local macro "peel_exposures" : tactic =>
  `(tactic| repeat first
    | exact exposures_self _
    | refine exposures_append_nil (by tr_le) _ ?_
        (by first | exact pqExp_at_self_non _ _ rfl | exact pqExp_at_self_ev _ _ rfl)
        (by first | exact trExp_at_self_non _ _ rfl | exact trExp_at_self_ev _ _ rfl))

local macro "peel_newRandoms" : tactic =>
  `(tactic| repeat first
    | rw [newRandoms_append_non (by tr_le) _ rfl]
    | rw [newRandoms_append_rnd (by tr_le)]
    | rw [newRandoms_self])

local macro "peel_receivedPlaintext" : tactic =>
  `(tactic| repeat first
    | rw [receivedPlaintext_append_non (by tr_le) _ rfl]
    | rw [receivedPlaintext_append_ev (by tr_le)]
    | rw [receivedPlaintext_self])

local macro "peel_eventIdx" : tactic =>
  `(tactic| repeat first
    | rw [eventIdx_append_non isBobDone (by tr_le) _ rfl]
    | rw [eventIdx_append_ev isBobDone (by tr_le)]
    | rw [eventIdx_self])

theorem stepView_s3 (cls : Nat → Nat) (w : Bool) :
    stepView (.bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3)) (trClean3 cls) w =
      ⟨.recv, [o1.ek, o1.ct, m2Clean cls], .preKeyRecv, none⟩ ::
      [rngEntry (randTerm 45 32), ⟨.accept, [pt2Clean], .single, some 47⟩] := by
  obtain ⟨hn3, hok3⟩ := s3_next_ok cls
  have h53 : t5 ≤ trClean3 cls := DY.Trace.le_trans _ _ _ (encTrGen_le ..) (encTrGen_le ..)
  have hek : (trClean3 cls).getMessageSentAt 25 = some o1.ek := by
    have hat : (trClean3 cls).at? 25 = some (NetE o1.ek) := by
      refine at?_mono h53 ?_; rw [t5_def_eq]
      exact at?_mono (by tr_le) (at?_append_at _ _ (by simp only [append_len, t4_length]))
    simp [DY.Trace.getMessageSentAt_eq_1, hat]
  have hct : (trClean3 cls).getMessageSentAt 26 = some o1.ct := by
    have hat : (trClean3 cls).at? 26 = some (NetE o1.ct) := by
      refine at?_mono h53 ?_; rw [t5_def_eq]
      exact at?_mono (by tr_le) (at?_append_at _ _ (by simp only [append_len, t4_length]))
    simp [DY.Trace.getMessageSentAt_eq_1, hat]
  have hmsg : (trClean3 cls).getMessageSentAt 44 = some (m2Clean cls) := by
    have hat : (trClean3 cls).at? 44 = some (NetE (m2Clean cls)) := by
      dsimp only [trClean3, encTrGen, m2Clean]
      rw [show rnd (trClean2 cls).length 32 = pt2Clean by rw [trClean2_length]; rfl,
          show rnd ((trClean2 cls).length + 1) (cls 1) = coins2Clean cls by rw [trClean2_length]; rfl]
      exact at?_append_at _ _ (by simp only [append_len, trClean2_length])
    simp [DY.Trace.getMessageSentAt_eq_1, hat]
  have hnr : newRandoms (trClean3 cls) (trClean4 cls) = [(randTerm 45 32, 32)] := by
    dsimp only [trClean4]; peel_newRandoms; simp only [trClean3_length, List.nil_append]
  have hrpt : receivedPlaintext (trClean3 cls) (trClean4 cls) = some pt2Clean := by
    dsimp only [trClean4]; peel_receivedPlaintext; rfl
  have hev : eventIdx isBobDone (trClean3 cls) (trClean4 cls) = some 47 := by
    dsimp only [trClean4]; peel_eventIdx
    simp only [isBobDone, ↓reduceIte, Option.none_or, append_len, trClean3_length]
  have hexp : exposures (trClean3 cls) (trClean4 cls) = [] := by
    dsimp only [trClean4]; peel_exposures
  unfold stepView bobVis
  simp only [hok3, ↓reduceIte, hn3, hexp, List.append_nil, hnr, hrpt, hev]
  dsimp only [bobOpkPk, kh1, Option.bind, Option.toList, List.append_nil, mhClean3,
    received, List.filterMap]
  simp [hek, hct, hmsg]

theorem stepView_ratchetDecTr {tr1 : ExecTrace} {me : Participant} {stH msgH pqH : Nat}
    {st' : TRState} {c : RecvChain} {pk seed pq pt key mSent : Bytes} {stOut : TRState}
    (hok : (Step.messageDecrypt me stH msgH pqH 1).ok tr1 = true)
    (hnext : (Step.messageDecrypt me stH msgH pqH 1).next tr1 =
      ratchetDecTr tr1 me stH st' c pk seed pq pt key stOut)
    (hmsg : tr1.getMessageSentAt msgH = some mSent) :
    stepView (.messageDecrypt me stH msgH pqH 1) tr1 false =
      ⟨.recv, [mSent], .whisper, none⟩ ::
      [rngEntry (randTerm tr1.length 32), ⟨.accept, [pt], .single, none⟩] := by
  let tr2 := ratchetDecTr tr1 me stH st' c pk seed pq pt key stOut
  have hnr : newRandoms tr1 tr2 = [(randTerm tr1.length 32, 32)] := by
    dsimp only [tr2, ratchetDecTr]; peel_newRandoms; simp only [List.nil_append]
  have hrpt : receivedPlaintext tr1 tr2 = some pt := by
    dsimp only [tr2, ratchetDecTr]; peel_receivedPlaintext; rfl
  have hexp : exposures tr1 tr2 = [] := by
    dsimp only [tr2, ratchetDecTr]; peel_exposures
  unfold stepView; rw [hok]; simp only [↓reduceIte, hnext]
  change decVis tr1 tr2 stH msgH false ++ exposures tr1 tr2 = _
  unfold decVis; simp [hmsg, hnr, hrpt, hexp]

/-- Clean-schedule trace, state, and `stepView` data for whisper half-round `h` (`h < 10`). -/
structure CleanHalfRoundWitness (r : ProtocolSetup) (cls : Nat → Nat) (h : Nat) where
  tsRecv : Nat
  stSend : TRState
  stRecv : TRState
  len4 : (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))).length = 55 + 14 * h
  inv : HalfRoundInv (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h)))
    (hrSender h) (hrReceiver h) (hrStHSend h) (hrStHRecv h)
    (hrTsSend h) tsRecv (hrIkSend h) (hrIkRecv h) stSend stRecv
  ppk_none : pendingPreKey (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))) (hrStHSend h) = none
  ok_send : (Step.messageEncrypt (hrSender h) (hrStHSend h) (cls (2 + h)) (55 + 14 * h + 2)).ok
    (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))) = true
  next_send : (Step.messageEncrypt (hrSender h) (hrStHSend h) (cls (2 + h)) (55 + 14 * h + 2)).next
    (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))) =
    runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))
  len5 : (runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))).length = 55 + 14 * h + 7
  ok_recv : (Step.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6)
    (55 + 14 * h + 2) 1).ok (runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))) = true
  next_recv : (Step.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6)
    (55 + 14 * h + 2) 1).next (runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))) =
    runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * (h + 1)))
  term_eq : cleanRecvTerm r cls cleanSpqrIdxs (5 + 2 * h) =
    encMsg stSend (rnd (55 + 14 * h + 1) (cls (2 + h)))
      (DY.Spqr.spqrSend stSend.spqr (rnd (55 + 14 * h + 1) (cls (2 + h)))).2.1
      (rnd (55 + 14 * h) 32)
  msg_sent : (runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))).getMessageSentAt
    (55 + 14 * h + 6) = some (cleanRecvTerm r cls cleanSpqrIdxs (5 + 2 * h))
  view_send : stepView
    (.messageEncrypt (hrSender h) (hrStHSend h) (cls (2 + h)) (55 + 14 * h + 2))
    (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))) false =
    ⟨.pt, [randTerm (55 + 14 * h) 32], .single, none⟩ ::
    ((if cls (2 + h) != 0 then [rngEntry (randTerm (55 + 14 * h + 1) (cls (2 + h)))] else []) ++
     [⟨.send, [cleanRecvTerm r cls cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩])
  view_recv : stepView
    (.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1)
    (runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))) false =
    ⟨.recv, [cleanRecvTerm r cls cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩ ::
    [rngEntry (randTerm (55 + 14 * h + 7) 32),
     ⟨.accept, [rnd (55 + 14 * h) 32], .single, none⟩]

private theorem runTrace_halfRound_steps {r : ProtocolSetup} {cls : Nat → Nat} {h : Nat}
    {tr1 tr2 : ExecTrace} (hh : h < 10)
    (hnext1 : (Step.messageEncrypt (hrSender h) (hrStHSend h) (cls (2 + h)) (55 + 14 * h + 2)).next
      (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))) = tr1)
    (hnext2 : (Step.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1).next
      tr1 = tr2) :
    runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h)) = tr1 ∧
    runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * (h + 1))) = tr2 := by
  have hss5 : ssClean cls cleanSpqrIdxs (5 + 2 * h) =
      ssClean cls cleanSpqrIdxs (4 + 2 * h) ++
        [Step.messageEncrypt (hrSender h) (hrStHSend h) (cls (2 + h)) (55 + 14 * h + 2)] := by
    rw [show 5 + 2 * h = (4 + 2 * h) + 1 by omega]; exact ssClean_succ (ccs_get_send cls hh)
  have hrun5 : runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h)) = tr1 := by
    unfold runTrace at hnext1 ⊢; rw [hss5, runSteps_append]; exact hnext1
  have hss6 : ssClean cls cleanSpqrIdxs (4 + 2 * (h + 1)) =
      ssClean cls cleanSpqrIdxs (5 + 2 * h) ++
        [Step.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1] := by
    rw [show 4 + 2 * (h + 1) = (5 + 2 * h) + 1 by omega]; exact ssClean_succ (ccs_get_recv cls hh)
  refine ⟨hrun5, ?_⟩
  unfold runTrace; rw [hss6, runSteps_append]
  change Step.next _ (runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))) = tr2
  rw [hrun5]; exact hnext2

private theorem cleanHalfRound_inv {r : ProtocolSetup} {cls : Nat → Nat}
    (hfit : evictedCompFitsPinned (evictedI0, evictedHooks0) r)
    (hv : ValidCoinLens cls) :
    ∀ h ≤ 10, ∃ (tsRecv : Nat) (stSend stRecv : TRState),
      (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))).length = 55 + 14 * h ∧
      HalfRoundInv (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h)))
        (hrSender h) (hrReceiver h) (hrStHSend h) (hrStHRecv h)
        (hrTsSend h) tsRecv (hrIkSend h) (hrIkRecv h) stSend stRecv ∧
      ∃ j < hrStHSend h, ∃ seed pq n rIdx pIdx,
        (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))).at? j =
          some (EvT (.MessageKey (stSend.sessionInfo (hrSender h)) .receiver
            seed pq n rIdx pIdx))
  | 0, _ => by
    have hrun4 : runTrace r (ssClean cls cleanSpqrIdxs 4) = trClean4 cls := by
      unfold runTrace; rw [setupTrace_eq_t4 hfit]
      change runSteps [Step.aliceStart "alice" "bob" 4 6 bh1, Step.messageEncrypt "alice" 30 (cls 0) 33,
        Step.messageEncrypt "alice" 36 (cls 1) 40,
        Step.bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3)] t4 = trClean4 cls
      dsimp only [runSteps]
      rw [s0_next_ok.1, (s1_next_ok cls).1, (s2_next_ok cls).1, (s3_next_ok cls).1]
    refine ⟨24, stB3Clean cls, stA2Clean cls, by rw [hrun4, trClean4_length],
      by rw [hrun4]; exact inv_at_4 cls, 53, by decide,
      seedB0Clean cls, key2Clean cls, 1, 2, 54, ?_⟩
    rw [hrun4]; dsimp only [trClean4]
    rw [show (stB3Clean cls).sessionInfo (hrSender 0) = (stB0'Clean cls).sessionInfo "bob" from rfl]
    exact at?_mono (DY.Trace.append_le _ _)
      (at?_append_at _ _ (by simp only [append_len, trClean3_length]))
  | h + 1, hh1 => by
    have hh : h < 10 := by omega
    obtain ⟨tsRecv, stSend, stRecv, hlen4, hinv, _⟩ := cleanHalfRound_inv hfit hv h (by omega)
    obtain ⟨tr1, tr2, stSendNext, stRecvOut,
      _, _, _, hnext1, _, _, _, hnext2, _, _, _, hlen1, hlen2,
      _, htr2_eq, _, hstR_eq, hinvNext⟩ :=
      halfRound_step (cl := cls (2 + h)) hinv (hv (2 + h) (by omega)) (by rw [hlen4]; exact hr_next_ts_mem hh)
    rw [hlen4] at hnext1 hnext2 hlen1 hlen2 htr2_eq hstR_eq hinvNext
    obtain ⟨_, hrun6⟩ := runTrace_halfRound_steps hh hnext1 hnext2
    obtain ⟨hSwapS, hSwapR, _, _, _, hSwapIkS, hSwapIkR⟩ := hr_swap_eqs hh
    have hSwapStS : 55 + 14 * h + 13 = hrStHSend (h + 1) := by unfold hrStHSend; omega
    have hSwapStR : 55 + 14 * h + 5 = hrStHRecv (h + 1) := by
      unfold hrStHRecv; simp only [Nat.succ_ne_zero, ↓reduceIte]; omega
    have hSwapTs : 55 + 14 * h + 7 = hrTsSend (h + 1) := by
      unfold hrTsSend; simp only [Nat.succ_ne_zero, ↓reduceIte]; omega
    rw [← hrun6, hSwapS, hSwapR, hSwapStS, hSwapStR, hSwapTs, hSwapIkS, hSwapIkR] at hinvNext
    refine ⟨hrTsSend h, stRecvOut, stSendNext, by rw [hrun6, hlen2]; omega, hinvNext,
      55 + 14 * h + 12, by rw [← hSwapStS]; omega, ?_⟩
    let coins := rnd (55 + 14 * h + 1) (cls (2 + h))
    let rs := ratchetState stRecv (dhPk stSend.dhs) (rnd (55 + 14 * h + 7) 32)
    refine ⟨(kdfCk rs.2.chainKey).2, (DY.Spqr.spqrSend stSend.spqr coins).2.1, 0, rs.2.rIdx, hrStHRecv h, ?_⟩
    rw [hrun6, show stRecvOut.sessionInfo (hrSender (h + 1)) = rs.1.sessionInfo (hrReceiver h) by
      rw [← hSwapS, hstR_eq]; rfl, htr2_eq]
    dsimp only [ratchetDecTr]
    exact at?_mono (DY.Trace.append_le _ _) (at?_append_at _ _ (by simp [append_len, hlen1]))

theorem cleanHalfRound_at {r : ProtocolSetup} {cls : Nat → Nat} {h : Nat}
    (hfit : evictedCompFitsPinned (evictedI0, evictedHooks0) r)
    (hv : ValidCoinLens cls) (hh : h < 10) :
    Nonempty (CleanHalfRoundWitness r cls h) := by
  obtain ⟨tsRecv, stSend, stRecv, hlen4, hinv, j, hj, seed, pq, n, rIdx, pIdx, hat_mk⟩ :=
    cleanHalfRound_inv hfit hv h (by omega)
  have hppk : pendingPreKey (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))) (hrStHSend h) = none :=
    pendingPreKey_eq_none_of_receiver_mk hinv.at_send hj hat_mk
  obtain ⟨tr1, tr2, stSendNext, stRecvOut,
    _, _, hok1, hnext1, _, _, hok2, hnext2, hmsg1, _, _, hlen1, _,
    htr1_eq, htr2_eq, _, _, _⟩ :=
    halfRound_step (cl := cls (2 + h)) hinv (hv (2 + h) (by omega)) (by rw [hlen4]; exact hr_next_ts_mem hh)
  rw [hlen4] at hok1 hnext1 hok2 hnext2 hmsg1 hlen1 htr1_eq htr2_eq
  obtain ⟨hrun5, hrun6⟩ := runTrace_halfRound_steps hh hnext1 hnext2
  have hmidx : cleanMsgIdx (5 + 2 * h) = 55 + 14 * h + 6 := by
    unfold cleanMsgIdx; simp only [show 5 + 2 * h ≠ 3 by omega, show 5 + 2 * h ≠ 24 by omega, ↓reduceIte]; omega
  have hterm : cleanRecvTerm r cls cleanSpqrIdxs (5 + 2 * h) =
      encMsg stSend (rnd (55 + 14 * h + 1) (cls (2 + h)))
        (DY.Spqr.spqrSend stSend.spqr (rnd (55 + 14 * h + 1) (cls (2 + h)))).2.1
        (rnd (55 + 14 * h) 32) := by
    unfold cleanRecvTerm; rw [hrun5, hmidx, hmsg1]; rfl
  have hmsg_sent : (runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))).getMessageSentAt
      (55 + 14 * h + 6) = some (cleanRecvTerm r cls cleanSpqrIdxs (5 + 2 * h)) := by
    rw [hrun5, hmsg1, hterm]
  have hview_send := encTrGen_stepView_ok (wrapped := false) hok1
    (by rw [hnext1, htr1_eq, hlen4] :
      (Step.messageEncrypt (hrSender h) (hrStHSend h) (cls (2 + h)) (55 + 14 * h + 2)).next
        (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))) =
      encTrGen (runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))) (hrSender h) (hrStHSend h)
        (cls (2 + h)) stSend (DY.Spqr.spqrSend stSend.spqr
          (rnd ((runTrace r (ssClean cls cleanSpqrIdxs (4 + 2 * h))).length + 1) (cls (2 + h)))).2.1)
  rw [hlen4, hppk, ← hterm] at hview_send
  have hview_recv : stepView
      (.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1)
      (runTrace r (ssClean cls cleanSpqrIdxs (5 + 2 * h))) false =
      ⟨.recv, [cleanRecvTerm r cls cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩ ::
      [rngEntry (randTerm (55 + 14 * h + 7) 32), ⟨.accept, [rnd (55 + 14 * h) 32], .single, none⟩] := by
    rw [hrun5] at hmsg_sent ⊢
    have hv0 := stepView_ratchetDecTr hok2 (hnext2.trans htr2_eq) hmsg_sent
    rw [hlen1] at hv0; exact hv0
  exact ⟨{
    tsRecv, stSend, stRecv, len4 := hlen4, inv := hinv, ppk_none := hppk,
    ok_send := hok1, next_send := hnext1.trans hrun5.symm, len5 := hrun5.symm ▸ hlen1,
    ok_recv := hrun5.symm ▸ hok2, next_recv := by rw [hrun5, hnext2, hrun6],
    term_eq := hterm, msg_sent := hmsg_sent, view_send := hview_send, view_recv := hview_recv
  }⟩

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB
