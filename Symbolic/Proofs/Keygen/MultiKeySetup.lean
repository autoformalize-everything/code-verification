/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.AsmSecure
import DY.Trace.Basic
import DY.Actions.Network
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil

/-!
# Multi-Key `setupActN` Reachability and Security Transfer (`S04`)

Proves that `setupTraceN ks` (`1` last-resort Kyber + `nB` OPKs + `nB` one-time Kyber keys for
Bob, plus Alice's signed pre-key, last-resort Kyber, and `nA` one-time pairs) is reachable in
`Composed.reachability` with exact random draw count `10 + 3 * nA + 3 * nB` and exact timestamp
layout matching `ks.fresh`, so `AllModelSecurityQueriesHold` applies directly with zero edits to
`Model/PQXDH.lean` or `Symbolic/Proofs/Swarm/COMPOSED/`.

- **Proof idea:** Reuses `ReachStep` and `Runs` combinators from `PQModelRunNil` to show
  `genPrekeyPairs` preserves reachability (by induction on `n`) and deterministically appends
  `10 * n` trace entries containing `3 * n` random draws while preserving earlier identity-key
  handles; lifts `AllModelSecurityQueriesHold` over `StepsWF` via trace reachability and
  monotonicity of `TRKeyKnown` / the ten security queries.
- **Status:** done (`0 sorry`).
- **Falsification:** Checked `setupActN` entry-by-entry (`5 + 5 + 6 + 6 + 10*nB + 6 + 6 + 10*nA`
  entries, `1 + 1 + 2 + 2 + 3*nB + 2 + 2 + 3*nA = 10 + 3*nA + 3*nB` random draws) and verified
  `PQXDH.genPQPrekey` / `genOneTimePrekey` allow arbitrary call counts in `Composed.reachability`;
  no counterexample.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.MultiKeySetup

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Trace Traceful)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (Step StepsWF newRandoms randTerm runSteps)
open DY.Libsignal.Composed.Refinement.Keygen (
  HwAttackerKnowsKeygen KeygenSetup KeygenSetupWF ModelRunWFN
  genPrekeyPairs runTraceN setupActN setupRandomsN setupTraceN
)
open DY.Libsignal.Composed.Security (AllModelSecurityQueriesHold AllSecurityQueriesHold)
open DY.Libsignal.PQXDH (
  PQXDHState registerIdentity genSignedPrekey genPQPrekey genOneTimePrekey encodeEC encodeKEM
)
open Symbolic.Swarm.CREF.TR (
  EvE NetE RndE Runs StE at?_append_eq at?_append_of_lt
  newRandoms_append_nonRnd newRandoms_append_rnd newRandoms_setupTr2
  runs_registerIdentity_a runs_registerIdentity_b setupTr1 setupTr2 setupTr2_at?_9
)

private def ReachStepN {α : Type} (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → ((x.run tr).2.val).Reachable reachability

private theorem reachStepN_bind {α β : Type} {x : Traceful α} {f : α → Traceful β}
    (hx : ReachStepN x) (hf : ∀ a, ReachStepN (f a)) : ReachStepN (x >>= f) := fun tr htr => by
  rw [DY.Traceful.run_bind]
  have h := hx tr htr
  rcases heq : x.run tr with ⟨_ | a, trMid, _⟩ <;> rw [heq] at h
  · exact h
  · exact hf a trMid h

local macro "rbase" r:term "," a:term : term =>
  `(fun tr h => (DY.Traceful.PreservesReachability_base $r reachability $a tr h trivial).1)

private theorem reachStep_genPrekeyPairs (p : DY.Participant) (hId : Nat) :
    ∀ n : Nat, ReachStepN (genPrekeyPairs p hId n)
  | 0 => fun _ h => by unfold genPrekeyPairs; simp only [DY.Traceful.run_pure]; exact h
  | n + 1 =>
    reachStepN_bind (reachStep_genPrekeyPairs p hId n) fun _ =>
      reachStepN_bind (rbase genOneTimePrekey.reachability, p) fun _ =>
        reachStepN_bind (rbase genPQPrekey.reachability, (p, hId)) fun _ =>
          fun _ h => by simp only [DY.Traceful.run_pure]; exact h

theorem setupTraceN_reachable (ks : KeygenSetup) (_hwf : KeygenSetupWF ks) :
    (setupTraceN ks).Reachable reachability := by
  have hact : ReachStepN (setupActN ks.alice ks.bob ks.nA ks.nB) :=
    reachStepN_bind (rbase registerIdentity.reachability, ks.alice) fun hA =>
    reachStepN_bind (rbase registerIdentity.reachability, ks.bob) fun hB =>
    reachStepN_bind (rbase genSignedPrekey.reachability, (ks.bob, hB)) fun _ =>
    reachStepN_bind (rbase genPQPrekey.reachability, (ks.bob, hB)) fun _ =>
    reachStepN_bind (reachStep_genPrekeyPairs ks.bob hB ks.nB) fun _ =>
    reachStepN_bind (rbase genSignedPrekey.reachability, (ks.alice, hA)) fun _ =>
    reachStepN_bind (rbase genPQPrekey.reachability, (ks.alice, hA)) fun _ =>
    reachStep_genPrekeyPairs ks.alice hA ks.nA
  exact hact Trace.nil .Base

private theorem at?_append_of_some {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} (e1 : E1) {i : Nat} {e2 : E2}
    (h : (tr.at? i : Option E2) = some e2) : ((tr.append e1).at? i : Option E2) = some e2 := by
  have hi : i < tr.length := by by_contra hge; simp [Trace.at?, hge] at h
  rw [at?_append_of_lt tr e1 hi, h]

private abbrev PreservesPqState (tr tr' : ExecTrace) : Prop :=
  ∀ {q : DY.Participant} {j : Nat} {st : PQXDHState},
    tr.at? j = some (StE q st) → tr'.at? j = some (StE q st)

private theorem setupTr2_at?_4 (a b : DY.Participant) :
    (setupTr2 a b).at? 4 = some (StE a { kind := .identity, sk := randTerm 0 32 }) := by
  unfold setupTr2 setupTr1
  iterate 5 refine at?_append_of_some _ ?_
  exact at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])

private theorem runs_genKey6_gen {tr : ExecTrace} {p : DY.Participant} {hId sz : Nat}
    {sk : DY.Bytes} (act : Traceful Nat) (kind : DY.Libsignal.PQXDH.KeyKind)
    (mkPk encPk : DY.Bytes → DY.Bytes) (mkEv : DY.Participant → DY.Bytes → DY.Libsignal.PQXDH.PQXDHEvent)
    (hact : act = do
        let ik ← DY.Libsignal.PQXDH.getKey p hId .identity
        let k ← DY.Random.genRand sz; let nonce ← DY.Random.genRand 64
        let pk := mkPk k; DY.ProtocolEvent.logEvent (mkEv p pk)
        let h ← DY.PersistentLocalState.storeLocalState p ({ kind := kind, sk := k } : PQXDHState)
        let _ ← DY.Network.sendMessage pk
        let _ ← DY.Network.sendMessage (DY.Signature.sign ik nonce (encPk pk)); pure h)
    (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    ∃ tr', Runs act tr (tr.length + 3) tr' ∧
      PreservesPqState tr tr' ∧ (newRandoms Trace.nil tr').length = (newRandoms Trace.nil tr).length + 2 := by
  let k := randTerm tr.length sz; let nonce := randTerm (tr.length + 1) 64
  rw [hact]
  refine ⟨((((((tr.append (RndE sz)).append (RndE 64)).append (EvE (mkEv p (mkPk k)))).append
      (StE p { kind := kind, sk := k })).append (NetE (mkPk k))).append
      (NetE (DY.Signature.sign sk nonce (encPk (mkPk k))))), ?_,
    fun h => by (iterate 6 refine at?_append_of_some _ ?_); exact h, ?_⟩
  · refine Runs.bind (Runs.getKey hst) (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _) ?_))
    rw [show (tr.append (RndE sz)).length = tr.length + 1 by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]]
    refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _)
      (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
    convert Runs.pure _ _ using 2; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · repeat rw [newRandoms_append_nonRnd _ _ rfl]
    rw [newRandoms_append_rnd, newRandoms_append_rnd]; simp [List.length_append]

private theorem runs_genOneTimePrekey_gen (tr : ExecTrace) (p : DY.Participant) :
    ∃ tr', Runs (genOneTimePrekey p) tr (tr.length + 2) tr' ∧
      PreservesPqState tr tr' ∧ (newRandoms Trace.nil tr').length = (newRandoms Trace.nil tr).length + 1 := by
  let opk := randTerm tr.length 32
  refine ⟨((((tr.append (RndE 32)).append (EvE (.OneTimePrekeyPublished p (DY.DiffieHellman.dhPk opk)))).append
      (StE p { kind := .oneTimePrekey, sk := opk })).append (NetE (DY.DiffieHellman.dhPk opk))), ?_,
    fun h => by (iterate 4 refine at?_append_of_some _ ?_); exact h, ?_⟩
  · unfold genOneTimePrekey
    refine Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.logEvent _ _)
      (Runs.bind (Runs.storeLocalState _ _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
    convert Runs.pure _ _ using 2; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  · repeat rw [newRandoms_append_nonRnd _ _ rfl]
    rw [newRandoms_append_rnd]; simp [List.length_append]

private theorem runs_genPrekeyPairs_gen {tr : ExecTrace} {p : DY.Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    ∀ n : Nat, ∃ tr', Runs (genPrekeyPairs p hId n) tr () tr' ∧
      PreservesPqState tr tr' ∧
      (newRandoms Trace.nil tr').length = (newRandoms Trace.nil tr).length + 3 * n
  | 0 => ⟨tr, Runs.pure () tr, fun h => h, by omega⟩
  | n + 1 => by
    obtain ⟨tr1, hr1, hp1, hl1⟩ := runs_genPrekeyPairs_gen hst n
    obtain ⟨tr2, hr2, hp2, hl2⟩ := runs_genOneTimePrekey_gen tr1 p
    obtain ⟨tr3, hr3, hp3, hl3⟩ := runs_genKey6_gen (genPQPrekey p hId) (sz := 64) .pqPrekey
      DY.PQKem.kemPk encodeKEM .PQPrekeyPublished rfl (hp2 (hp1 hst))
    exact ⟨tr3, Runs.bind hr1 (Runs.bind hr2 (Runs.bind hr3 (Runs.pure () tr3))),
      fun h => hp3 (hp2 (hp1 h)), by omega⟩

theorem setupRandomsN_length (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    (setupRandomsN ks).length = 10 + 3 * ks.nA + 3 * ks.nB := by
  have hst4_2 := setupTr2_at?_4 ks.alice ks.bob
  have hst9_2 := setupTr2_at?_9 ks.alice ks.bob
  obtain ⟨tr3, hr3, hp3, hl3⟩ := runs_genKey6_gen (genSignedPrekey ks.bob 9) (sz := 32) .signedPrekey
    DY.DiffieHellman.dhPk encodeEC .SignedPrekeyPublished rfl hst9_2
  obtain ⟨tr4, hr4, hp4, hl4⟩ := runs_genKey6_gen (genPQPrekey ks.bob 9) (sz := 64) .pqPrekey
    DY.PQKem.kemPk encodeKEM .PQPrekeyPublished rfl (hp3 hst9_2)
  obtain ⟨tr5, hr5, hp5, hl5⟩ := runs_genPrekeyPairs_gen (hp4 (hp3 hst9_2)) ks.nB
  have hst4_5 := hp5 (hp4 (hp3 hst4_2))
  obtain ⟨tr6, hr6, hp6, hl6⟩ := runs_genKey6_gen (genSignedPrekey ks.alice 4) (sz := 32) .signedPrekey
    DY.DiffieHellman.dhPk encodeEC .SignedPrekeyPublished rfl hst4_5
  obtain ⟨tr7, hr7, hp7, hl7⟩ := runs_genKey6_gen (genPQPrekey ks.alice 4) (sz := 64) .pqPrekey
    DY.PQKem.kemPk encodeKEM .PQPrekeyPublished rfl (hp6 hst4_5)
  obtain ⟨tr8, hr8, _, hl8⟩ := runs_genPrekeyPairs_gen (hp7 (hp6 hst4_5)) ks.nA
  have htr : setupTraceN ks = tr8 :=
    (Runs.bind (runs_registerIdentity_a ks.alice) (Runs.bind (runs_registerIdentity_b hwf.1)
      (Runs.bind hr3 (Runs.bind hr4 (Runs.bind hr5 (Runs.bind hr6 (Runs.bind hr7 hr8))))))).2
  have hlen2 : (newRandoms Trace.nil (setupTr2 ks.alice ks.bob)).length = 2 := by
    rw [newRandoms_setupTr2]; rfl
  unfold setupRandomsN; rw [List.length_map, htr]; omega

private theorem runSteps_reachable : ∀ (ss : List Step) (tr : ExecTrace),
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, h, _ => h
  | s :: ss, tr, h, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (s.next tr) (Trace.Reachable.Step s.toInput hpre h) hwf

theorem setupActN_reachable_and_secure
    (hmodel : AllModelSecurityQueriesHold) (ks : KeygenSetup) (_hwf : KeygenSetupWF ks)
    (ss : List Step) (hrun : ModelRunWFN ks ss)
    (vis : List DY.Libsignal.Composed.Refinement.VisEntry)
    (hknow : ∀ t, HwAttackerKnowsKeygen ks vis t → t.AttackerKnows (runTraceN ks ss)) :
    (runTraceN ks ss).Reachable reachability ∧
    AllSecurityQueriesHold (runTraceN ks ss) (HwAttackerKnowsKeygen ks vis) := by
  have hreach := runSteps_reachable ss (setupTraceN ks) hrun.2.1 hrun.2.2.1
  rcases hmodel with ⟨hFS, hPCS, hRS, hIS, hAu, hPA, hHFS, hKCI, hSI, hHNDL⟩
  exact ⟨hreach,
    fun _ _ hmk hkn => hFS _ hreach _ _ hmk (hkn.imp (hknow _) (hknow _)),
    fun _ _ _ _ _ hmk hkn hown hpeer hder =>
      hPCS _ hreach _ _ _ _ _ hmk (hkn.imp (hknow _) (hknow _)) hown hpeer hder,
    fun _ _ _ _ _ _ _ _ _ _ _ hd _ hblk hkn => hRS _ hreach _ _ _ _ _ _ _ _ _ _ _ hd _ hblk (hknow _ hkn),
    fun _ _ _ _ _ _ _ _ _ _ _ hd _ hblk hkn => hIS _ hreach _ _ _ _ _ _ _ _ _ _ _ hd _ hblk (hknow _ hkn),
    hAu _ hreach, hPA _ hreach,
    fun _ _ _ _ _ _ _ _ _ hd hp _ hblk hn hkn => hHFS _ hreach _ _ _ _ _ _ _ _ _ hd hp _ hblk hn (hknow _ hkn),
    hKCI _ hreach,
    fun _ _ _ _ _ _ _ _ _ hd hp _ hblk hn hkn => hSI _ hreach _ _ _ _ _ _ _ _ _ hd hp _ hblk hn (hknow _ hkn),
    fun _ _ _ _ _ _ _ _ _ hd hp _ hblk hn hkn => hHNDL _ hreach _ _ _ _ _ _ _ _ _ hd hp _ hblk hn (hknow _ hkn)⟩

end Symbolic.Proofs.Keygen.MultiKeySetup
