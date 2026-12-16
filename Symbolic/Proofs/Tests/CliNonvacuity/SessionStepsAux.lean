/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionTraces -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.Steps
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRetBridge
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps

/-!
# Auxiliary Cuts, Concrete Trace Tables, and `ModelRunWF`/`GhostWF`

Defines prefix step and `CliEvent` sequences (`msPre3`..`msPre8`, `evsPre3`..`evsPre8`),
pre-computed trace, visible-entry, and honest-salt tables (`trAt`, `visAt`, `saltsAt`) linked to
`runTrace` and `honestSaltsOf`, and `ModelRunWF`/`GhostWF` proofs across all session prefixes.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux

open DY.Libsignal.Composed.Refinement (encryptOwnSpqrKeyIdx rngEntry)
open DY.Libsignal.TripleRatchet (TRState isCurrentSnapshot)
open Symbolic.Proofs.DyWP.ComposedWP
  (at?_mono isCurrentSnapshot_append_self isCurrentSnapshot_append_st_ne)
open Symbolic.Swarm.COMPOSED.CompTrace (mkRand_inj)

set_option maxRecDepth 200000

open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step VisEntry randTerm aliceVis bobVis bobOpkPk encDraws lastSent decVis exposures
   newRandoms setupTrace runSteps runTrace honestKeysOf honestSaltsOf StepsWF StepsStateFaithful
   ModelRunWF GhostWF)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid bobUuid serializeAddresses)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (modelRunWF_of_append ghostWF_of_append)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myParams freshBytes)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (aliceTr aliceTrOpt encTr exposeCkrTr exposeCksTr StT NetE rnd encMsg encSig parse_encMsg encTr_st_at
   isCurrentSnapshot_encTr_self isCurrentSnapshot_encTr_ne)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t4_length t5_length t6_length t7_length t8_length t9_length
   t10_length t11_length t12_length t13_length t14_length t15_length stA0 stA1 stA2 stB2 stB3 key0 key1
   key2 t4_reach)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
  (r0 myGhost myGhostAddr msg0WireTerm msg1WireTerm
   move0_init move1_enc0 move2_enc1 move3_bobStart move4_dec1 move5_encReply0
   move6_decReply0 move7_leakCkr move8_leakCks move9_enc2 move10_dec2
   msHonest msLeaks msExposed
   setupTrace_r0_eq move0_next move1_next move2_next move3_next move4_next
   move5_next move6_next move7_next move8_next move9_next move10_next)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionTraces
  (runEv0 runEv1 runEv2 runEv3 runEv4 runEv5 runEv7 leakEvCkr leakEvCks evsHonest)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (exposures_kind_eq_leak aliceVis_kind_of_mem bobVis_kind_of_mem newRandoms_mem_bounds encDraws_encTr_rng_bounds)

unseal DY.Bytes

/-! ## Prefix `Step` and `CliEvent` Sequences -/

@[expose] def initPieces : List HwBytes :=
  [freshBytes 22 32] ++ List.replicate 32 (List.replicate 4 24#8) ++ [freshBytes 24 32]

@[expose] def msPre3 : List Step := [move0_init, move1_enc0, move2_enc1]
@[expose] def msPre4 : List Step := [move0_init, move1_enc0, move2_enc1, move3_bobStart]
@[expose] def msPre5 : List Step := [move0_init, move1_enc0, move2_enc1, move3_bobStart, move4_dec1]
@[expose] def msPre6 : List Step := [move0_init, move1_enc0, move2_enc1, move3_bobStart, move4_dec1, move5_encReply0]
@[expose] def msPre8 : List Step := msHonest ++ msLeaks ++ [move9_enc2]

@[expose] def evsPre3 : List CliEvent := [.run runEv0, .run runEv1, .run runEv2]
@[expose] def evsPre4 : List CliEvent := [.run runEv0, .run runEv1, .run runEv2, .run runEv3]
@[expose] def evsPre5 : List CliEvent := [.run runEv0, .run runEv1, .run runEv2, .run runEv3, .run runEv4]
@[expose] def evsPre6 : List CliEvent :=
  [.run runEv0, .run runEv1, .run runEv2, .run runEv3, .run runEv4, .run runEv5]
@[expose] def evsPre8 : List CliEvent := evsHonest ++ [.env leakEvCkr, .env leakEvCks, .run runEv7]

/-! ## Concrete Trace, Vis, and Salt Tables -/

@[expose] def trAt : Nat → ExecTrace
  | 0 => t4 | 1 => t5 | 2 => t6 | 3 => t7 | 4 => t8 | 5 => t9
  | 6 => t10 | 7 => t11 | 8 => t12 | 9 => t13 | 10 => t14 | _ => t15

@[expose] def encSendBetween (tr tr' : ExecTrace) (wrap : Option (Nat × Nat)) : List VisEntry :=
  match lastSent tr tr' with
  | some w =>
    match wrap with
    | some (ekIdx, ctIdx) =>
      match tr.getMessageSentAt ekIdx, tr.getMessageSentAt ctIdx with
      | some ek, some ct => [⟨.send, [ek, ct, w], .preKeySend, none⟩]
      | _, _ => []
    | none => [⟨.send, [w], .whisper, none⟩]
  | none => []

@[expose] def visBetween (s : Step) (tr tr' : ExecTrace) (wrap : Option (Nat × Nat)) (wrappedDec : Bool) :
    List VisEntry :=
  (match s with
    | .aliceStart _ _ _ _ h => aliceVis tr tr' h
    | .bobStart b _ kh _ mh _ _ => bobVis tr tr' mh (bobOpkPk b kh tr)
    | .messageEncrypt .. => encDraws (newRandoms tr tr') ++ encSendBetween tr tr' wrap
    | .messageDecrypt _ stateIdx msgIdx .. => decVis tr tr' stateIdx msgIdx wrappedDec
    | .messageDecryptSkipped _ stateIdx msgIdx .. => decVis tr tr' stateIdx msgIdx wrappedDec
    | _ => []) ++
  exposures tr tr'

@[expose] def visSteps : List (List VisEntry) :=
  [visBetween move0_init t4 t5 none false, visBetween move1_enc0 t5 t6 (some (25, 26)) false,
   visBetween move2_enc1 t6 t7 (some (25, 26)) false, visBetween move3_bobStart t7 t8 none false,
   visBetween move4_dec1 t8 t9 none true, visBetween move5_encReply0 t9 t10 none false,
   visBetween move6_decReply0 t10 t11 none false, visBetween move7_leakCkr t11 t12 none false,
   visBetween move8_leakCks t12 t13 none false, visBetween move9_enc2 t13 t14 none false,
   visBetween move10_dec2 t14 t15 none false]

@[expose] def visAt (k : Nat) : List VisEntry := (visSteps.take k).flatten

@[expose] def saltStep (s : Step) (tr tr' : ExecTrace) : List DY.Bytes :=
  match s with
  | .messageEncrypt _ _ _ pqIdx =>
    if pqIdx = tr.length + 3 then [] else (tr'.getMessageSentAt (tr.length + 2)).toList
  | _ => []

@[expose] def saltSteps : List (List DY.Bytes) :=
  [saltStep move0_init t4 t5, saltStep move1_enc0 t5 t6, saltStep move2_enc1 t6 t7,
   saltStep move3_bobStart t7 t8, saltStep move4_dec1 t8 t9, saltStep move5_encReply0 t9 t10,
   saltStep move6_decReply0 t10 t11, saltStep move7_leakCkr t11 t12,
   saltStep move8_leakCks t12 t13, saltStep move9_enc2 t13 t14, saltStep move10_dec2 t14 t15]

@[expose] def saltsAt (k : Nat) : List DY.Bytes := DY.Spqr.zeroKey :: (saltSteps.take k).flatten

theorem move_next_trAt : ∀ (j : Nat) {s : Step}, msExposed[j]? = some s → s.next (trAt j) = trAt (j + 1)
  | 0, _, h => by injection h with h; subst h; exact move0_next
  | 1, _, h => by injection h with h; subst h; exact move1_next
  | 2, _, h => by injection h with h; subst h; exact move2_next
  | 3, _, h => by injection h with h; subst h; exact move3_next
  | 4, _, h => by injection h with h; subst h; exact move4_next
  | 5, _, h => by injection h with h; subst h; exact move5_next
  | 6, _, h => by injection h with h; subst h; exact move6_next
  | 7, _, h => by injection h with h; subst h; exact move7_next
  | 8, _, h => by injection h with h; subst h; exact move8_next
  | 9, _, h => by injection h with h; subst h; exact move9_next
  | 10, _, h => by injection h with h; subst h; exact move10_next
  | _ + 11, _, h => by
    have hlen : msExposed.length = 11 := rfl
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    omega

private theorem runSteps_append_singleton (xs : List Step) (s : Step) (tr : ExecTrace) :
    runSteps (xs ++ [s]) tr = s.next (runSteps xs tr) := by
  induction xs generalizing tr with
  | nil => rfl
  | cons x xs ih => exact ih (x.next tr)

private theorem runSteps_take_le : ∀ k, k ≤ 11 → runSteps (msExposed.take k) t4 = trAt k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < msExposed.length := by change k < 11; omega
    rw [List.take_succ_eq_append_getElem hlt, runSteps_append_singleton, runSteps_take_le k (by omega)]
    exact move_next_trAt k (List.getElem?_eq_getElem hlt)

theorem runSteps_take_eq (k : Nat) : runSteps (msExposed.take k) t4 = trAt k := by
  by_cases hk : k ≤ 11
  · exact runSteps_take_le k hk
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 11 := ⟨k - 11, by omega⟩
    have hlen : msExposed.length = 11 := rfl
    rw [List.take_of_length_le (by omega), ← List.take_of_length_le (show msExposed.length ≤ 11 by omega)]
    exact runSteps_take_le 11 (Nat.le_refl 11)

theorem runTrace_take_eq (k : Nat) : runTrace r0 (msExposed.take k) = trAt k := by
  unfold runTrace; rw [setupTrace_r0_eq, runSteps_take_eq k]

private theorem honestKeysOf_singleton (s : Step) (tr : ExecTrace) :
    honestKeysOf tr [s] = saltStep s tr (s.next tr) := by
  unfold honestKeysOf DY.Libsignal.Composed.Refinement.Step.publishedSpqrKey?
    DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx saltStep
  cases s with
  | messageEncrypt _ _ _ pqIdx => dsimp only; split_ifs <;> simp [honestKeysOf]
  | _ => simp [honestKeysOf]

private theorem honestKeysOf_append_singleton (xs : List Step) (s : Step) (tr : ExecTrace) :
    honestKeysOf tr (xs ++ [s]) =
      honestKeysOf tr xs ++ saltStep s (runSteps xs tr) (s.next (runSteps xs tr)) := by
  induction xs generalizing tr with
  | nil => exact honestKeysOf_singleton s tr
  | cons x xs ih => simp only [List.cons_append, honestKeysOf, runSteps, ih, List.append_assoc]

private theorem saltSteps_getElem? (j : Nat) (hj : j < 11) :
    saltSteps[j]? = some (saltStep (msExposed[j]'(by change j < 11; omega)) (trAt j) (trAt (j + 1))) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem honestKeys_take_le : ∀ k, k ≤ 11 → honestKeysOf t4 (msExposed.take k) = (saltSteps.take k).flatten
  | 0, _ => rfl
  | k + 1, hk => by
    have hm : k < msExposed.length := by change k < 11; omega
    have hs : k < saltSteps.length := by change k < 11; omega
    rw [List.take_succ_eq_append_getElem hm, List.take_succ_eq_append_getElem hs,
      List.flatten_append, List.flatten_singleton, honestKeysOf_append_singleton,
      honestKeys_take_le k (by omega), runSteps_take_le k (by omega),
      move_next_trAt k (List.getElem?_eq_getElem hm)]
    have hss := saltSteps_getElem? k (by omega)
    rw [List.getElem?_eq_getElem hs] at hss
    rw [Option.some.inj hss]

theorem honestSalts_take_eq (k : Nat) : honestSaltsOf r0 (msExposed.take k) = saltsAt k := by
  unfold honestSaltsOf saltsAt
  rw [setupTrace_r0_eq]; congr 1
  by_cases hk : k ≤ 11
  · exact honestKeys_take_le k hk
  · have hm : msExposed.length = 11 := rfl
    have hs : saltSteps.length = 11 := rfl
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      ← List.take_of_length_le (show msExposed.length ≤ 11 by omega),
      ← List.take_of_length_le (show saltSteps.length ≤ 11 by omega)]
    exact honestKeys_take_le 11 (Nat.le_refl 11)

/-! ## `ModelRunWF` and `GhostWF` Across All Prefixes -/

private theorem stepsWF_cons {s : Step} {ss : List Step} {tr tr' : ExecTrace}
    (hp : s.PreCond tr) (hl : s.LocalOk tr) (hnext : s.next tr = tr')
    (hrest : StepsWF ss tr') : StepsWF (s :: ss) tr :=
  ⟨hp, hl, hnext ▸ hrest⟩

open scoped DY.Libsignal.Composed in
theorem stepsWF_msExposed : StepsWF msExposed (setupTrace r0) := by
  have henc_ok : ∀ {tr : ExecTrace} {n : Nat}, tr.length = n →
      (32 = 0 ∨ 32 = 32 ∨ 32 = 64) ∧ (n + 2 = encryptOwnSpqrKeyIdx tr ∨ n + 2 = tr.length + 3) :=
    fun h => ⟨.inr (.inl rfl), .inl (by unfold encryptOwnSpqrKeyIdx; rw [h])⟩
  have hcur5_30 : isCurrentSnapshot t5 30 = true := by
    dsimp only [t5, aliceTr, aliceTrOpt]
    exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t4_length])
  have hcur6_36 : isCurrentSnapshot t6 36 = true :=
    isCurrentSnapshot_encTr_self t5 "alice" 30 stA0 key0 (by rw [t5_length])
  have hcur7_43 : isCurrentSnapshot t7 43 = true :=
    isCurrentSnapshot_encTr_self t6 "alice" 36 stA1 key1 (by rw [t6_length])
  have hst7 : t7.at? 43 = some (StT "alice" stA2) :=
    encTr_st_at t6 "alice" 36 stA1 stA2 key1 (by rw [t6_length]; rfl) (by rw [t6_length])
  have hcur8_53 : isCurrentSnapshot t8 53 = true := by
    dsimp only [t8]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t7_length])
  have hcur8_43 : isCurrentSnapshot t8 43 = true := by
    dsimp only [t8]
    refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) hst7) rfl ?_
    dy_cur_non_st hcur7_43
  have hst8 : t8.at? 43 = some (StT "alice" stA2) := at?_mono (by dsimp only [t8]; dy_le) hst7
  have hcur9_57 : isCurrentSnapshot t9 57 = true := by
    dsimp only [t9]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t8_length])
  have hcur9_43 : isCurrentSnapshot t9 43 = true := by
    dsimp only [t9]
    refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) hst8) rfl ?_
    dy_cur_non_st hcur8_43
  have hst9 : t9.at? 43 = some (StT "alice" stA2) := at?_mono (by dsimp only [t9]; dy_le) hst8
  have hcur10_63 : isCurrentSnapshot t10 63 = true :=
    isCurrentSnapshot_encTr_self t9 "bob" 57 stB2 key2 (by rw [t9_length])
  have hst10 : t10.at? 63 = some (StT "bob" stB3) :=
    encTr_st_at t9 "bob" 57 stB2 stB3 key2 (by rw [t9_length]; rfl) (by rw [t9_length])
  have hcur11_71 : isCurrentSnapshot t11 71 = true := by
    dsimp only [t11]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t10_length])
  have hcur11_63 : isCurrentSnapshot t11 63 = true := by
    dsimp only [t11]
    refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) hst10) rfl ?_
    dy_cur_non_st hcur10_63
  have hst11 : t11.at? 63 = some (StT "bob" stB3) := at?_mono (by dsimp only [t11]; dy_le) hst10
  have hcur12_71 : isCurrentSnapshot t12 71 = true := by dsimp only [t12, exposeCkrTr]; dy_cur_non_st hcur11_71
  have hcur13_71 : isCurrentSnapshot t13 71 = true := by dsimp only [t13, exposeCksTr]; dy_cur_non_st hcur12_71
  have hcur13_63 : isCurrentSnapshot t13 63 = true := by
    dsimp only [t13, exposeCksTr, t12, exposeCkrTr]; dy_cur_non_st hcur11_63
  have hst13 : t13.at? 63 = some (StT "bob" stB3) :=
    at?_mono (by dsimp only [t13, exposeCksTr, t12, exposeCkrTr]; dy_le) hst11
  rw [setupTrace_r0_eq]
  dsimp only [msExposed, msHonest, msLeaks, SessionDefs.msTail, List.cons_append, List.nil_append]
  exact stepsWF_cons trivial trivial move0_next (stepsWF_cons hcur5_30 (henc_ok t5_length) move1_next
    (stepsWF_cons hcur6_36 (henc_ok t6_length) move2_next (stepsWF_cons trivial trivial move3_next
    (stepsWF_cons hcur8_53 trivial move4_next (stepsWF_cons hcur9_57 (henc_ok t9_length) move5_next
    (stepsWF_cons (isCurrentSnapshot_encTr_ne hst9 rfl hcur9_43) trivial move6_next
    (stepsWF_cons trivial hcur11_71 move7_next (stepsWF_cons trivial hcur12_71 move8_next
    (stepsWF_cons hcur13_71 (henc_ok t13_length) move9_next
    (stepsWF_cons (isCurrentSnapshot_encTr_ne hst13 rfl hcur13_63) trivial move10_next trivial))))))))))

@[expose] def stateFaithfulNoDupBool (ss : List Step) : Bool :=
  (List.range ss.length).all fun i =>
    (List.range ss.length).all fun j =>
      !(decide (i < j)) ||
        match ss[i]?, ss[j]? with
        | some si, some sj =>
          match si.stateLoad?, sj.stateLoad? with
          | some (p1, k1, true), some (p2, k2, _) => !(p1 == p2 && k1 == k2)
          | _, _ => true
        | _, _ => true

theorem stateFaithful_of_bool {r : ProtocolSetup} {ss : List Step}
    (h : stateFaithfulNoDupBool ss = true) : StepsStateFaithful r ss := by
  intro i j si sj p k b hij hsi hsj hli _ hlj
  have hjlt : j < ss.length := (List.getElem?_eq_some_iff.mp hsj).1
  have hi := List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_trans hij hjlt))
  have hj := List.all_eq_true.mp hi j (List.mem_range.mpr hjlt)
  rw [hsi, hsj] at hj; dsimp only at hj; rw [hli, hlj] at hj; simp [hij] at hj

theorem modelRunWF_msExposed : ModelRunWF r0 msExposed :=
  ⟨Symbolic.Swarm.CREF.TR.setupRandoms_length r0 (by decide), setupTrace_r0_eq ▸ t4_reach, stepsWF_msExposed,
   stateFaithful_of_bool rfl⟩

theorem modelRunWF_take (k : Nat) : ModelRunWF r0 (msExposed.take k) :=
  modelRunWF_of_append ((List.take_append_drop k msExposed).symm ▸ modelRunWF_msExposed)

private theorem nonEnc_vis_kind_and_rng {s : Step} {tr tr' : ExecTrace} {wrap : Option (Nat × Nat)} {wd : Bool}
    {v : VisEntry} {ts n : Nat} (hv : v ∈ visBetween s tr tr' wrap wd)
    (hne : ∀ a b c d, s ≠ .messageEncrypt a b c d) :
    v.kind ≠ .send ∧ (v.kind = .rng → randTerm ts n ∈ v.terms → tr.length ≤ ts ∧ ts < tr'.length) := by
  have hbad : ∀ {k}, v.kind = k → k ≠ .send → k ≠ .rng →
      v.kind ≠ .send ∧ (v.kind = .rng → randTerm ts n ∈ v.terms → tr.length ≤ ts ∧ ts < tr'.length) :=
    fun hk hs hr => ⟨hk ▸ hs, fun h => absurd (hk.symm.trans h) hr⟩
  cases s with
  | aliceStart =>
    rcases aliceVis_kind_of_mem hv with hk | hk | ⟨hk, ht⟩
    · exact hbad hk (by decide) (by decide)
    · exact hbad hk (by decide) (by decide)
    · exact ⟨by rw [hk]; decide, fun _ hm => newRandoms_mem_bounds (ht _ hm)⟩
  | bobStart =>
    rcases bobVis_kind_of_mem hv with hk | hk | hk | ⟨hk, ht⟩
    · exact hbad hk (by decide) (by decide)
    · exact hbad hk (by decide) (by decide)
    · exact hbad hk (by decide) (by decide)
    · exact ⟨by rw [hk]; decide, fun _ hm => newRandoms_mem_bounds (ht _ hm)⟩
  | messageEncrypt a b c d => exact (hne a b c d rfl).elim
  | messageDecrypt | messageDecryptSkipped =>
    rcases List.mem_append.mp hv with hown | hexp
    · simp only [decVis, List.mem_append, List.mem_map, Option.mem_toList, Option.map_eq_some_iff] at hown
      rcases hown with (⟨_, _, rfl⟩ | ⟨_, hr, rfl⟩) | ⟨_, _, rfl⟩
      · exact ⟨nofun, fun h => nomatch h⟩
      · exact ⟨nofun, fun _ ht => newRandoms_mem_bounds (by
          simp only [rngEntry, List.mem_singleton] at ht; rw [ht]; exact List.mem_map_of_mem (f := (·.1)) hr)⟩
      · exact ⟨nofun, fun h => nomatch h⟩
    · exact hbad (exposures_kind_eq_leak hexp) (by decide) (by decide)
  | _ =>
    rcases List.mem_append.mp hv with h | hexp
    · cases h
    · exact hbad (exposures_kind_eq_leak hexp) (by decide) (by decide)

private theorem encTr_vis_rng_bounds {a : Participant} {b c d : Nat}
    {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState} {pq : DY.Bytes}
    {wrap : Option (Nat × Nat)} {wd : Bool} {v : VisEntry} {ts n : Nat}
    (hv : v ∈ visBetween (.messageEncrypt a b c d) tr (encTr tr me stH st pq) wrap wd)
    (hk : v.kind = .rng) (ht : randTerm ts n ∈ v.terms) : tr.length + 1 ≤ ts ∧ ts < tr.length + 7 := by
  rcases List.mem_append.mp hv with hv_de | hv_x
  · rcases List.mem_append.mp hv_de with hv_d | hsb
    · exact encDraws_encTr_rng_bounds hv_d hk ht
    · unfold encSendBetween at hsb
      rcases hls : lastSent tr (encTr tr me stH st pq) with _ | w <;> rw [hls] at hsb; · cases hsb
      rcases wrap with _ | ⟨ekIdx, ctIdx⟩ <;> dsimp only at hsb
      · simp only [List.mem_singleton] at hsb; subst hsb; cases hk
      · rcases h1 : tr.getMessageSentAt ekIdx with _ | _ <;> rcases h2 : tr.getMessageSentAt ctIdx with _ | _ <;>
          simp only [h1, h2, List.not_mem_nil, List.mem_singleton] at hsb
        subst hsb; cases hk
  · have := exposures_kind_eq_leak hv_x; rw [hk] at this; cases this

private theorem ghostWF_visAt_11_rng : ∀ v ∈ visAt 11, v.kind = .rng →
      ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → (myGhost.σ ts n).length = n := by
  intro v hv hk ts n _ ht
  have hsigma : ts ≠ 31 → ts ≠ 38 → ts ≠ 58 → ts ≠ 76 → (myGhost.σ ts n).length = n := by
    intro h31 h38 h58 h76; dsimp only [myGhost, SessionDefs.myGhostSigma]
    by_cases hn32 : (n == 32) = true
    · obtain rfl : n = 32 := beq_iff_eq.mp hn32
      simp only [beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr h31, beq_eq_false_iff_ne.mpr h38,
        beq_eq_false_iff_ne.mpr h58, beq_eq_false_iff_ne.mpr h76, Bool.false_eq_true]
      split_ifs <;> first | decide | simp [freshBytes]
    · simp only [hn32, Bool.false_eq_true, ↓reduceIte, freshBytes, List.length_replicate]
  obtain ⟨l, hl, hv_l⟩ := List.mem_flatten.mp (show v ∈ visSteps.flatten from hv)
  simp only [visSteps, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (have ⟨hlo, hhi⟩ := encTr_vis_rng_bounds hv_l hk ht
       simp -failIfUnchanged only [t5_length, t6_length, t9_length, t13_length] at hlo hhi
       exact hsigma (by omega) (by omega) (by omega) (by omega))
    | (have ⟨hlo, hhi⟩ := (nonEnc_vis_kind_and_rng hv_l (by intro _ _ _ _ h; cases h)).2 hk ht
       simp -failIfUnchanged only [t4_length, t5_length, t7_length, t8_length, t9_length, t10_length, t11_length,
         t12_length, t13_length, t14_length, t15_length] at hlo hhi
       exact hsigma (by omega) (by omega) (by omega) (by omega))

private theorem lastSent_encTr (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : DY.Bytes) :
    lastSent tr (encTr tr me stH st pq) = some (encMsg st (rnd (tr.length + 1) 32) pq (rnd tr.length 32)) := by
  have hlen : (encTr tr me stH st pq).length = tr.length + 7 := by
    unfold encTr; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  unfold lastSent; simp only [show tr.length < (encTr tr me stH st pq).length by omega, ↓reduceIte]
  rw [hlen, show tr.length + 7 - 1 = tr.length + 6 by omega]; simp only [DY.Trace.getMessageSentAt_eq_1]
  have hat : ((encTr tr me stH st pq).at? (tr.length + 6) : Option DY.Network.ExecEntryT) =
      some (NetE (encMsg st (rnd (tr.length + 1) 32) pq (rnd tr.length 32))) := by
    unfold encTr; dsimp only; convert Trace.at?_append _ _ using 2
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [hat]

private theorem encSig_wire_dhs_eq {st₁ st₂ : TRState}
    {c₁ pq₁ m₁ c₂ pq₂ m₂ : DY.Bytes} (h : (encSig st₁ c₁ pq₁ m₁).wire = (encSig st₂ c₂ pq₂ m₂).wire) :
    st₁.dhs = st₂.dhs := by
  have hf := congrArg DY.TrWire.trWireMsgFields? h
  unfold encSig DY.Libsignal.TripleRatchet.trHonestWireMsg at hf; dsimp only at hf
  rw [DY.TrWire.trWireMsgFields?_trWireMsg, DY.TrWire.trWireMsgFields?_trWireMsg] at hf
  injection hf with hf'
  exact Symbolic.Proofs.Tests.Shared.Composed.Runs.dhPk_inj (congrArg DY.TrWire.TrWireMsg.SubF.senderRatchetKey hf')

private theorem encTr_vis_send_mem {a : Participant} {b c d : Nat}
    {tr tr' : ExecTrace} {wrap : Option (Nat × Nat)} {wd : Bool} {v : VisEntry}
    (hv : v ∈ visBetween (.messageEncrypt a b c d) tr tr' wrap wd) (hk : v.kind = .send) :
    v ∈ encSendBetween tr tr' wrap := by
  rcases List.mem_append.mp hv with hv_de | hv_x
  · rcases List.mem_append.mp hv_de with hv_d | hv_s
    · rcases hnr : newRandoms tr tr' with _ | ⟨_, _⟩ <;> rw [hnr] at hv_d
      · cases hv_d
      · simp only [encDraws, List.mem_cons, List.mem_map] at hv_d
        rcases hv_d with rfl | ⟨_, _, rfl⟩ <;> cases hk
    · exact hv_s
  · have := exposures_kind_eq_leak hv_x; rw [hk] at this; cases this

theorem ghostWF_visAt_11 : GhostWF myGhost (visAt 11) := by
  have haddr_eq : ((CryptoVerification.E2E.pqxdhSessionParams myParams).sendAddrs .A).getD [] =
        serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.sendAddrs_A_getD_eq_serializeAddresses myParams
  refine ⟨ghostWF_visAt_11_rng, fun t => by
    dsimp only [myGhost, myGhostAddr]
    split <;> [exact Or.inr haddr_eq; (split <;> [exact Or.inr haddr_eq; exact Or.inl rfl])], ?_⟩
  intro v hv hk
  let Goal := (v.layout = .preKeySend → ∀ ek ct msg pm, v.terms = [ek, ct, msg] →
      DY.Libsignal.TripleRatchet.parseTrSignalMsg msg = some pm →
      myGhost.addr pm.wire = serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩) ∧
    (v.layout = .whisper → ∀ msg pm, v.terms = [msg] →
      DY.Libsignal.TripleRatchet.parseTrSignalMsg msg = some pm → myGhost.addr pm.wire = [])
  change Goal
  have henc_prekey : ∀ {a b c d} {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState} {pq : DY.Bytes},
      v ∈ visBetween (.messageEncrypt a b c d) tr (encTr tr me stH st pq) (some (25, 26)) false →
      myGhost.addr (encSig st (rnd (tr.length + 1) 32) pq (rnd tr.length 32)).wire =
        serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ → Goal := by
    intro _ _ _ _ tr me stH st pq hv_l haddr_w
    have hv_s := encTr_vis_send_mem hv_l hk; simp only [encSendBetween, lastSent_encTr] at hv_s
    rcases h1 : tr.getMessageSentAt 25 with _ | ek <;> rcases h2 : tr.getMessageSentAt 26 with _ | ct <;>
      simp only [h1, h2, List.not_mem_nil, List.mem_singleton] at hv_s
    subst hv_s
    refine ⟨fun _ _ _ msg pm hterms hpm => ?_, fun hwh => nomatch hwh⟩
    injection hterms with _ htl; injection htl with _ htl'; injection htl' with hmsg _
    rw [← hmsg, parse_encMsg] at hpm; injection hpm with hpm_eq; rw [← hpm_eq]; exact haddr_w
  have henc_whisper : ∀ {a b c d} {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState} {pq : DY.Bytes},
      v ∈ visBetween (.messageEncrypt a b c d) tr (encTr tr me stH st pq) none false →
      st.dhs ≠ stA0.dhs → st.dhs ≠ stA1.dhs → Goal := by
    intro _ _ _ _ tr me stH st pq hv_l hne0 hne1
    have hv_s := encTr_vis_send_mem hv_l hk
    simp only [encSendBetween, lastSent_encTr, List.mem_singleton] at hv_s; subst hv_s
    refine ⟨(fun hpk => nomatch hpk), fun _ msg pm hterms hpm => ?_⟩
    injection hterms with hmsg _; rw [← hmsg, parse_encMsg] at hpm; injection hpm with hpm_eq; rw [← hpm_eq]
    have hw0 : (encSig st (rnd (tr.length + 1) 32) pq (rnd tr.length 32)).wire ≠ msg0WireTerm :=
      fun heq => hne0 (encSig_wire_dhs_eq heq)
    have hw1 : (encSig st (rnd (tr.length + 1) 32) pq (rnd tr.length 32)).wire ≠ msg1WireTerm :=
      fun heq => hne1 (encSig_wire_dhs_eq heq)
    simp [myGhost, myGhostAddr, beq_eq_false_iff_ne.mpr hw0, beq_eq_false_iff_ne.mpr hw1]
  have hnon_send : ∀ {s : Step} {tr tr' : ExecTrace} {wrap : Option (Nat × Nat)} {wd : Bool},
      v ∈ visBetween s tr tr' wrap wd → (∀ a b c d, s ≠ .messageEncrypt a b c d) → Goal :=
    fun hv_l hne => absurd hk (nonEnc_vis_kind_and_rng (ts := 0) (n := 0) hv_l hne).1
  have hrnd_ne : ∀ {ts₁ ts₂ : Nat}, ts₁ ≠ ts₂ → rnd ts₁ 32 ≠ rnd ts₂ 32 := fun hne h => by
    obtain ⟨h', _⟩ := open scoped DY.Libsignal.Composed in mkRand_inj h; exact hne h'
  obtain ⟨l, hl, hv_l⟩ := List.mem_flatten.mp (show v ∈ visSteps.flatten from hv)
  simp only [visSteps, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (refine hnon_send hv_l ?_; intro _ _ _ _ h; cases h; done)
    | exact henc_whisper hv_l (hrnd_ne (by decide)) (hrnd_ne (by decide))
    | exact henc_prekey (tr := t5) hv_l (by
        rw [t5_length, show (encSig stA0 (rnd (31 + 1) 32) key0 (rnd 31 32)).wire = msg0WireTerm from rfl]
        simp [myGhost, myGhostAddr, haddr_eq])
    | exact henc_prekey (tr := t6) hv_l (by
        rw [t6_length, show (encSig stA1 (rnd (38 + 1) 32) key1 (rnd 38 32)).wire = msg1WireTerm from rfl]
        by_cases h01 : (msg1WireTerm == msg0WireTerm) = true <;> simp [myGhost, myGhostAddr, h01, haddr_eq])

theorem ghostWF_visAt (k : Nat) : GhostWF myGhost (visAt k) := by
  have hsplit : visAt 11 = visAt k ++ (visSteps.drop k).flatten := by
    change visSteps.flatten = _; unfold visAt; rw [← List.flatten_append, List.take_append_drop]
  exact ghostWF_of_append (hsplit ▸ ghostWF_visAt_11)

end Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux
