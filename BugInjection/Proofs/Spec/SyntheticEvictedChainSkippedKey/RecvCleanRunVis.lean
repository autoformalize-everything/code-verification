/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit

/-!
# Clean Schedule Visible Entries

Defines the visible-entry list `visClean r cls m` produced by running `ssClean cls cleanSpqrIdxs m`
from `setupTrace r`, and computes explicit `stepView` formulas for Calls `0..2` (`aliceStart` and
Alice's two `messageEncrypt` steps) using `CleanVisKit`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis

open scoped DY.Libsignal.Composed
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal.PQXDH (encodeEC encodeKEM)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step VisEntry setupTrace runTrace runSteps stepView
   pendingPreKey sessionHasDecrypted rngEntry kyberCoinEntries randTerm runWrapped)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (StT rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikB spkB spkNonce pqskB pqNonce t4 t5 t5_length bh1 o1 stA0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanCallSteps ssClean cleanCallSteps_length)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse (ev)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs append_len at?_mono at?_append_at encTrGen encTrGen_le
   coins1Clean stA1Clean m1Clean trClean2 trClean2_length m2Clean
   s0_next_ok s1_next_ok s2_next_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace (ssClean_succ)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
  (no_receiver_mk_encTrGen no_receiver_mk_t5 findSome?_range_29 stepView_aliceStart_t4)

attribute [local irreducible]
  Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

export Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
  (entry_proj_at entry_proj_none pqExp_non trExp_non pendingPreKey_eq_none_of_receiver_mk
   t4_bundle_msgs pendingPreKey_t5_eq encSendList encTrGen_stepView_ok)

/-- Concatenated `stepView` visible entries across a step list starting at event index `j` from `tr`. -/
def visOfSteps : ExecTrace → Nat → List Step → List VisEntry
  | _, _, [] => []
  | tr, j, s :: ss =>
    stepView s tr (runWrapped (ev j)) ++ visOfSteps (s.next tr) (j + 1) ss

/-- Visible entries emitted by the first `m` steps of `cleanCallSteps cls cleanSpqrIdxs` from
`setupTrace r`. -/
def visClean (r : ProtocolSetup) (cls : Nat → Nat) (m : Nat) : List VisEntry :=
  visOfSteps (setupTrace r) 0 (ssClean cls cleanSpqrIdxs m)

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
    (hk : k < 24) (hs : (cleanCallSteps cls cleanSpqrIdxs)[k]? = some s) :
    visClean r cls (k + 1) =
      visClean r cls k ++ stepView s (runTrace r (ssClean cls cleanSpqrIdxs k)) (runWrapped (ev k)) := by
  have hlen : (ssClean cls cleanSpqrIdxs k).length = k := by
    unfold ssClean
    rw [List.length_take_of_le (by rw [cleanCallSteps_length]; omega)]
  unfold visClean
  rw [ssClean_succ hs, visOfSteps_append, Nat.zero_add, hlen]
  simp only [visOfSteps, List.append_nil, runTrace]

theorem stepView_s0 (w : Bool) :
    stepView (.aliceStart "alice" "bob" 4 6 bh1) t4 w =
      ⟨.recv,
        [dhPk spkB, DY.Signature.sign ikB spkNonce (encodeEC (dhPk spkB)),
         kemPk pqskB, DY.Signature.sign ikB pqNonce (encodeKEM (kemPk pqskB))],
        .bundle, none⟩ ::
      rngEntry (randTerm 22 32) ::
      (kyberCoinEntries (randTerm 23 32) ++
        [{ rngEntry (randTerm 24 32) with anchor := some 27 }]) :=
  stepView_aliceStart_t4 w s0_next_ok.2 s0_next_ok.1

theorem pendingPreKey_trClean2_eq (cls : Nat → Nat) :
    pendingPreKey (trClean2 cls) 36 = some (o1.ek, o1.ct) := by
  have hat : (trClean2 cls).at? 36 = some (StT "alice" (stA1Clean cls)) := by
    dsimp only [trClean2, encTrGen, stA1Clean]
    have hc : rnd (t5.length + 1) (cls 0) = coins1Clean cls := by rw [t5_length]; rfl
    rw [hc]
    exact at?_mono (DY.Trace.append_le _ _) (at?_append_at _ _ (by simp only [append_len, t5_length]))
  have hsinfo : (stA1Clean cls).sessionInfo "alice" = stA0.sessionInfo "alice" := rfl
  have hdec : sessionHasDecrypted (trClean2 cls) ((stA1Clean cls).sessionInfo "alice") 36 = false := by
    unfold sessionHasDecrypted
    simp only [List.any_eq_false, Bool.not_eq_true]
    intro j hj
    have hj' : j < (trClean2 cls).length := by
      rw [trClean2_length]; exact Nat.lt_trans (List.mem_range.mp hj) (by decide)
    split
    · next s' _ _ _ _ _ hget =>
      by_cases heq : s' = (stA1Clean cls).sessionInfo "alice"
      · subst heq
        exact absurd hget (no_receiver_mk_encTrGen (no_receiver_mk_t5 _) j hj' _ _ _ _ _)
      · exact decide_eq_false heq
    · rfl
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [hat]; dsimp only [StT, Option.map, Option.bind]
  simp only [hdec, Bool.false_eq_true, ↓reduceIte]
  exact findSome?_range_29 (encTrGen_le ..) (by rw [trClean2_length]; decide) hsinfo

theorem stepView_s1 (cls : Nat → Nat) :
    stepView (.messageEncrypt "alice" 30 (cls 0) 33) t5 true =
      ⟨.pt, [randTerm 31 32], .single, none⟩ ::
      ((if cls 0 != 0 then [rngEntry (randTerm 32 (cls 0))] else []) ++
       [⟨.send, [o1.ek, o1.ct, m1Clean cls], .preKeySend, none⟩]) := by
  obtain ⟨hn1, hok1⟩ := s1_next_ok cls
  have h := encTrGen_stepView_ok (wrapped := true) hok1 hn1
  rw [t5_length, pendingPreKey_t5_eq] at h
  exact h

theorem stepView_s2 (cls : Nat → Nat) :
    stepView (.messageEncrypt "alice" 36 (cls 1) 40) (trClean2 cls) true =
      ⟨.pt, [randTerm 38 32], .single, none⟩ ::
      ((if cls 1 != 0 then [rngEntry (randTerm 39 (cls 1))] else []) ++
       [⟨.send, [o1.ek, o1.ct, m2Clean cls], .preKeySend, none⟩]) := by
  obtain ⟨hn2, hok2⟩ := s2_next_ok cls
  have h := encTrGen_stepView_ok (wrapped := true) hok2 hn2
  rw [trClean2_length, pendingPreKey_trClean2_eq] at h
  exact h

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
