/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Network

/-!
# Clean Schedule `stepView` & `visClean` Formulas (`CleanStepView.lean`)

Defines `visOfSteps` and `visClean r cls m` on `ssClean cls m`, re-exports shared `CleanVisKit`
helpers, and proves explicit `stepView` formulas for `s0Clean .. s4Clean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision

open scoped DY.Libsignal.Composed
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal.PQXDH (encodeEC encodeKEM)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step VisEntry setupTrace runTrace runSteps stepView bobVis decVis bobOpkPk
   pendingPreKey newRandoms received receivedPlaintext eventIdx isBobDone exposures
   rngEntry kyberCoinEntries randTerm runWrapped)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (RndE NetE EvP EvT EvC StT recvKey)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB spkNonce pqskB pqNonce dhsA t4 t4_length t5 t5_length kh1 mh1 o1 keys1)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (ev append_len le_append_of_le at?_mono at?_append_at encTrGen encTrGen_le
   pt0Clean coins0Clean key0Clean m0Clean trClean2 trClean2_length
   dhsB1Clean stB20'Clean seedB0Clean stB2Clean trClean3 trClean3_length
   pt1Clean coins1Clean key1Clean pqm1Clean m1Clean trClean4 trClean4_length
   dhsA1Clean stA3'Clean seedA1Clean stA4Clean trClean5
   s0Clean s1Clean s2Clean s3Clean s4Clean cleanCallSteps cleanCallSteps_length ssClean ssClean_succ
   s0_next_ok s1_next_ok s2_next_ok s3_next_ok s4_next_ok)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
  (newRandoms_self newRandoms_append_rnd newRandoms_append_non
   exposures_self exposures_append_nil pqExp_at_self_non trExp_at_self_non
   pqExp_at_self_ev trExp_at_self_ev eventIdx_self eventIdx_append_non eventIdx_append_ev
   receivedPlaintext_self receivedPlaintext_append_non receivedPlaintext_append_ev)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev

export Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
  (entry_proj_at entry_proj_none pqExp_non trExp_non pendingPreKey_eq_none_of_receiver_mk
   encSendList encTrGen_stepView_ok getEventAt_of_le
   t5_def_eq t4_le_t5 t4_tr_eqs t4_bundle_msgs pendingPreKey_t5_eq)

def visOfSteps : ExecTrace → Nat → List Step → List VisEntry
  | _, _, [] => []
  | tr, j, s :: ss =>
    stepView s tr (runWrapped (ev j)) ++ visOfSteps (s.next tr) (j + 1) ss

def visClean (r : ProtocolSetup) (cls : Nat → Nat) (m : Nat) : List VisEntry :=
  visOfSteps (setupTrace r) 0 (ssClean cls m)

theorem visOfSteps_append :
    ∀ (xs ys : List Step) (tr : ExecTrace) (j : Nat),
      visOfSteps tr j (xs ++ ys) =
        visOfSteps tr j xs ++ visOfSteps (runSteps xs tr) (j + xs.length) ys
  | [], ys, tr, j => by simp [visOfSteps, runSteps]
  | s :: xs, ys, tr, j => by
    simp only [List.cons_append, visOfSteps, List.length_cons,
      visOfSteps_append xs ys (s.next tr) (j + 1), List.append_assoc, runSteps]
    rw [show j + (xs.length + 1) = j + 1 + xs.length by omega]

theorem visClean_succ {r : ProtocolSetup} {cls : Nat → Nat} {k : Nat} {s : Step}
    (hk : k < 5) (hs : (cleanCallSteps cls)[k]? = some s) :
    visClean r cls (k + 1) =
      visClean r cls k ++ stepView s (runTrace r (ssClean cls k)) (runWrapped (ev k)) := by
  have hlen : (ssClean cls k).length = k := by
    unfold ssClean; rw [List.length_take_of_le (by rw [cleanCallSteps_length]; omega)]
  have hss : ssClean cls (k + 1) = ssClean cls k ++ [s] := by
    obtain ⟨s', hs', heq⟩ := ssClean_succ cls hk; rw [hs] at hs'; injection hs' with hs'; subst hs'; exact heq
  unfold visClean; rw [hss, visOfSteps_append, Nat.zero_add, hlen]
  simp only [visOfSteps, List.append_nil, runTrace]

theorem stepView_s0 (w : Bool) :
    stepView s0Clean t4 w =
      ⟨.recv,
        [dhPk spkB, DY.Signature.sign ikB spkNonce (encodeEC (dhPk spkB)),
         kemPk pqskB, DY.Signature.sign ikB pqNonce (encodeKEM (kemPk pqskB))],
        .bundle, none⟩ ::
      rngEntry (randTerm 22 32) ::
      (kyberCoinEntries (randTerm 23 32) ++ [{ rngEntry (randTerm 24 32) with anchor := some 27 }]) :=
  Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit.stepView_aliceStart_t4
    w s0_next_ok.2 s0_next_ok.1

theorem stepView_s1 (cls : Nat → Nat) :
    stepView (s1Clean cls) t5 true =
      ⟨.pt, [randTerm 31 32], .single, none⟩ ::
      ((if cls 0 != 0 then [rngEntry (randTerm 32 (cls 0))] else []) ++
       [⟨.send, [o1.ek, o1.ct, m0Clean cls], .preKeySend, none⟩]) := by
  obtain ⟨hn1, hok1⟩ := s1_next_ok cls; dsimp only [s1Clean] at hn1 hok1 ⊢
  have h := encTrGen_stepView_ok (wrapped := true) hok1 hn1
  rw [t5_length, pendingPreKey_t5_eq] at h; exact h

theorem trClean2_sent_eqs (cls : Nat → Nat) :
    (trClean2 cls).getMessageSentAt 25 = some o1.ek ∧
    (trClean2 cls).getMessageSentAt 26 = some o1.ct ∧
    (trClean2 cls).getMessageSentAt 37 = some (m0Clean cls) := by
  have h52 : t5 ≤ trClean2 cls := encTrGen_le ..
  have hat25 : (trClean2 cls).at? 25 = some (NetE o1.ek) := by
    refine at?_mono h52 ?_; rw [t5_def_eq]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
      (le_append_of_le (DY.Trace.append_le _ _) _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hat26 : (trClean2 cls).at? 26 = some (NetE o1.ct) := by
    refine at?_mono h52 ?_; rw [t5_def_eq]
    exact at?_mono (le_append_of_le (le_append_of_le
      (le_append_of_le (DY.Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hat37 : (trClean2 cls).at? 37 = some (NetE (m0Clean cls)) := by
    dsimp only [trClean2, encTrGen, m0Clean, pt0Clean, coins0Clean]; rw [t5_length]
    exact at?_append_at _ _ (by simp only [append_len, t5_length])
  simp [DY.Trace.getMessageSentAt_eq_1, hat25, hat26, hat37]

theorem stepView_s2 (cls : Nat → Nat) (w : Bool) :
    stepView s2Clean (trClean2 cls) w =
      ⟨.recv, [o1.ek, o1.ct, m0Clean cls], .preKeyRecv, none⟩ ::
      [rngEntry (randTerm 38 32), ⟨.accept, [pt0Clean], .single, some 40⟩] := by
  obtain ⟨hn2, hok2⟩ := s2_next_ok cls; obtain ⟨hek, hct, hmsg⟩ := trClean2_sent_eqs cls
  let b0 := trClean2 cls
  have h1 := DY.Trace.append_le b0 (RndE 32); have h2 := le_append_of_le h1 (NetE (key0Clean cls))
  have h3 := le_append_of_le h2 (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
    (kemPk pqskB) none o1.ek o1.ct keys1))
  have h4 := le_append_of_le h3 (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsB1Clean)))
  have h5 := le_append_of_le h4 (EvT (.HonestDH ((stB20'Clean cls).sessionInfo "bob") dhsB1Clean 0))
  have h6 := le_append_of_le h5 (EvC (.HandshakeSession ((stB20'Clean cls).sessionInfo "bob") 40))
  have h7 := le_append_of_le h6 (EvT (.Received "bob" "alice" (dhPk dhsA) 0 pt0Clean))
  have h8 := le_append_of_le h7
    (EvT (.MessageKey ((stB20'Clean cls).sessionInfo "bob") .receiver seedB0Clean (key0Clean cls) 0 2 46))
  have hnr : newRandoms (trClean2 cls) (trClean3 cls) = [(randTerm 38 32, 32)] := by
    dsimp only [trClean3]
    rw [newRandoms_append_non h8 _ rfl, newRandoms_append_non h7 _ rfl, newRandoms_append_non h6 _ rfl,
        newRandoms_append_non h5 _ rfl, newRandoms_append_non h4 _ rfl, newRandoms_append_non h3 _ rfl,
        newRandoms_append_non h2 _ rfl, newRandoms_append_non h1 _ rfl,
        newRandoms_append_rnd (DY.Trace.le_refl b0), newRandoms_self]
    simp only [b0, trClean2_length, List.nil_append]
  have hrpt : receivedPlaintext (trClean2 cls) (trClean3 cls) = some pt0Clean := by
    dsimp only [trClean3]
    rw [receivedPlaintext_append_non h8 _ rfl, receivedPlaintext_append_ev h7,
        receivedPlaintext_append_ev h6, receivedPlaintext_append_non h5 _ rfl,
        receivedPlaintext_append_ev h4, receivedPlaintext_append_ev h3,
        receivedPlaintext_append_non h2 _ rfl, receivedPlaintext_append_non h1 _ rfl,
        receivedPlaintext_append_non (DY.Trace.le_refl b0) _ rfl, receivedPlaintext_self]; rfl
  have hev : eventIdx isBobDone (trClean2 cls) (trClean3 cls) = some 40 := by
    dsimp only [trClean3]
    rw [eventIdx_append_non isBobDone h8 _ rfl, eventIdx_append_non isBobDone h7 _ rfl,
        eventIdx_append_non isBobDone h6 _ rfl, eventIdx_append_non isBobDone h5 _ rfl,
        eventIdx_append_non isBobDone h4 _ rfl, eventIdx_append_non isBobDone h3 _ rfl,
        eventIdx_append_ev isBobDone h2, eventIdx_append_non isBobDone h1 _ rfl,
        eventIdx_append_non isBobDone (DY.Trace.le_refl b0) _ rfl, eventIdx_self]
    simp only [isBobDone, ↓reduceIte, Option.none_or, append_len, b0, trClean2_length]
  have hexp : exposures (trClean2 cls) (trClean3 cls) = [] := by
    dsimp only [trClean3]
    exact exposures_append_nil h8 _ (exposures_append_nil h7 _ (exposures_append_nil h6 _
      (exposures_append_nil h5 _ (exposures_append_nil h4 _ (exposures_append_nil h3 _
        (exposures_append_nil h2 _ (exposures_append_nil h1 _
          (exposures_append_nil (DY.Trace.le_refl b0) _ (exposures_self b0)
            (pqExp_at_self_non _ _ rfl) (trExp_at_self_non _ _ rfl))
          (pqExp_at_self_non _ _ rfl) (trExp_at_self_non _ _ rfl))
          (pqExp_at_self_ev _ _ rfl) (trExp_at_self_non _ _ rfl))
        (pqExp_at_self_non _ _ rfl) (trExp_at_self_ev _ _ rfl))
        (pqExp_at_self_non _ _ rfl) (trExp_at_self_ev _ _ rfl))
      (pqExp_at_self_non _ _ rfl) (trExp_at_self_non _ _ rfl))
      (pqExp_at_self_non _ _ rfl) (trExp_at_self_ev _ _ rfl))
      (pqExp_at_self_non _ _ rfl) (trExp_at_self_ev _ _ rfl))
      (pqExp_at_self_non _ _ rfl) (trExp_at_self_non _ _ rfl)
  dsimp only [s2Clean] at hn2 hok2 ⊢; unfold stepView bobVis
  simp only [hok2, ↓reduceIte, hn2, hexp, List.append_nil, hnr, hrpt, hev]
  dsimp only [bobOpkPk, kh1, Option.bind, Option.toList, List.append_nil, mh1, received, List.filterMap]
  simp [hek, hct, hmsg]

theorem pendingPreKey_trClean3_eq (cls : Nat → Nat) :
    pendingPreKey (trClean3 cls) 46 = none := by
  have hat_st : (trClean3 cls).at? 46 = some (StT "bob" (stB2Clean cls)) := by
    dsimp only [trClean3]; exact at?_append_at _ _ (by simp only [append_len, trClean2_length])
  have hat_mk : (trClean3 cls).at? 45 =
      some (EvT (.MessageKey ((stB2Clean cls).sessionInfo "bob") .receiver
        seedB0Clean (key0Clean cls) 0 2 46)) := by
    dsimp only [trClean3]
    exact at?_mono (DY.Trace.append_le _ _) (at?_append_at _ _ (by simp only [append_len, trClean2_length]))
  exact pendingPreKey_eq_none_of_receiver_mk hat_st (by decide) hat_mk

theorem stepView_s3 (cls : Nat → Nat) :
    stepView (s3Clean cls) (trClean3 cls) false =
      ⟨.pt, [randTerm 47 32], .single, none⟩ ::
      ((if cls 1 != 0 then [rngEntry (randTerm 48 (cls 1))] else []) ++
       [⟨.send, [m1Clean cls], .whisper, none⟩]) := by
  obtain ⟨hn3, hok3⟩ := s3_next_ok cls; dsimp only [s3Clean] at hn3 hok3 ⊢
  have h := encTrGen_stepView_ok (wrapped := false) hok3 hn3
  rw [trClean3_length, pendingPreKey_trClean3_eq] at h; exact h

theorem trClean4_sent_53 (cls : Nat → Nat) :
    (trClean4 cls).getMessageSentAt 53 = some (m1Clean cls) := by
  have hat53 : (trClean4 cls).at? 53 = some (NetE (m1Clean cls)) := by
    dsimp only [trClean4, encTrGen, m1Clean, pt1Clean, coins1Clean]; rw [trClean3_length]
    exact at?_append_at _ _ (by simp only [append_len, trClean3_length])
  simp [DY.Trace.getMessageSentAt_eq_1, hat53]

theorem stepView_s4 (cls : Nat → Nat) :
    stepView s4Clean (trClean4 cls) false =
      ⟨.recv, [m1Clean cls], .whisper, none⟩ ::
      [rngEntry (randTerm 54 32), ⟨.accept, [pt1Clean], .single, none⟩] := by
  obtain ⟨hn4, hok4⟩ := s4_next_ok cls; have hmsg := trClean4_sent_53 cls
  let d0 := trClean4 cls
  have h1 := DY.Trace.append_le d0 (RndE 32)
  have h2 := le_append_of_le h1 (NetE (recvKey (stA1Clean cls).spqr (pqm1Clean cls)))
  have h3 := le_append_of_le h2 (EvT (.DHRatchet "alice" "bob" (dhPk dhsB1Clean) (dhPk dhsA1Clean)))
  have h4 := le_append_of_le h3 (EvT (.HonestDH ((stA3'Clean cls).sessionInfo "alice") dhsA1Clean 1))
  have h5 := le_append_of_le h4 (EvT (.Received "alice" "bob" (dhPk dhsB1Clean) 0 pt1Clean))
  have h6 := le_append_of_le h5
    (EvT (.MessageKey ((stA3'Clean cls).sessionInfo "alice") .receiver seedA1Clean (key1Clean cls) 0 3 36))
  have hnr : newRandoms (trClean4 cls) (trClean5 cls) = [(randTerm 54 32, 32)] := by
    dsimp only [trClean5]
    rw [newRandoms_append_non h6 _ rfl, newRandoms_append_non h5 _ rfl, newRandoms_append_non h4 _ rfl,
        newRandoms_append_non h3 _ rfl, newRandoms_append_non h2 _ rfl, newRandoms_append_non h1 _ rfl,
        newRandoms_append_rnd (DY.Trace.le_refl d0), newRandoms_self]
    simp only [d0, trClean4_length, List.nil_append]
  have hrpt : receivedPlaintext (trClean4 cls) (trClean5 cls) = some pt1Clean := by
    dsimp only [trClean5]
    rw [receivedPlaintext_append_non h6 _ rfl, receivedPlaintext_append_ev h5,
        receivedPlaintext_append_ev h4, receivedPlaintext_append_ev h3,
        receivedPlaintext_append_ev h2, receivedPlaintext_append_non h1 _ rfl,
        receivedPlaintext_append_non (DY.Trace.le_refl d0) _ rfl, receivedPlaintext_self]; rfl
  have hexp : exposures (trClean4 cls) (trClean5 cls) = [] := by
    dsimp only [trClean5]
    exact exposures_append_nil h6 _ (exposures_append_nil h5 _ (exposures_append_nil h4 _
      (exposures_append_nil h3 _ (exposures_append_nil h2 _ (exposures_append_nil h1 _
        (exposures_append_nil (DY.Trace.le_refl d0) _ (exposures_self d0)
          (pqExp_at_self_non _ _ rfl) (trExp_at_self_non _ _ rfl))
        (pqExp_at_self_non _ _ rfl) (trExp_at_self_non _ _ rfl))
        (pqExp_at_self_non _ _ rfl) (trExp_at_self_ev _ _ rfl))
      (pqExp_at_self_non _ _ rfl) (trExp_at_self_ev _ _ rfl))
      (pqExp_at_self_non _ _ rfl) (trExp_at_self_ev _ _ rfl))
      (pqExp_at_self_non _ _ rfl) (trExp_at_self_ev _ _ rfl))
      (pqExp_at_self_non _ _ rfl) (trExp_at_self_non _ _ rfl)
  dsimp only [s4Clean] at hn4 hok4 ⊢; unfold stepView; rw [hok4]; simp only [↓reduceIte, hn4]
  change decVis (trClean4 cls) (trClean5 cls) 36 53 false ++ exposures (trClean4 cls) (trClean5 cls) = _
  unfold decVis; simp [hmsg, hnr, hrpt, hexp]

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision
