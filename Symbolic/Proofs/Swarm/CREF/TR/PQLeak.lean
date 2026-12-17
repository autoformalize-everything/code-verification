/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.LeakableSecretProofDefs
public import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Actions.Network
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TRView
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# PQXDH Setup-Secret Compromise Simulation

Proves `setupLeak_step`: every `.leak k` event of a PQXDH setup secret (`SetupLeak`) on a composed
run is matched by one PQXDH compromise move, preserving `MatchedPrefix` and `AppendsOnlyExposure`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

open DY.Libsignal.PQXDH (KeyKind opkUsedB PQXDHEvent)
open DY.Libsignal.TripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)

cref_open

/-- The `leakPq` flag of a PQXDH compromise event (`none` if not a compromise). -/
@[expose] def pqLeakKind : PQXDHEvent → Option Bool
  | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. => some false
  | .CompromisedPQSPK .. => some true
  | _ => none

theorem exposures_append_pq_pair (tr : ExecTrace) (ev : PQXDHEvent) (msg : DY.Bytes) (pq : Bool)
    (hk : pqLeakKind ev = some pq) :
    exposures tr ((tr.append (EvE ev)).append (NetE msg)) =
      [⟨.leak, [msg], .leakPq pq, some tr.length⟩] := by
  unfold exposures
  rw [newIndices_append_pair]
  have hA0 : ∀ {E₂ : Type} [ExecTraceTypes.Has E₂],
      (((tr.append (EvE ev)).append (NetE msg)).at? tr.length : Option E₂) =
        TraceEntryHas.proj (TraceEntryHas.inj (EvE ev) : ExecTrace.Entry) :=
    fun {_ _} => by rw [at?_append_lt _ _ (by simp [length_append']), at?_append_length]
  have hA1 : ∀ {E₂ : Type} [ExecTraceTypes.Has E₂],
      (((tr.append (EvE ev)).append (NetE msg)).at? (tr.length + 1) : Option E₂) =
        TraceEntryHas.proj (TraceEntryHas.inj (NetE msg) : ExecTrace.Entry) :=
    fun {_ _} => by
      rw [show tr.length + 1 = (tr.append (EvE ev)).length by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2], at?_append_length]
  have hmsg : ((tr.append (EvE ev)).append (NetE msg)).getMessageSentAt (tr.length + 1) =
      some msg := by simp only [DY.Trace.getMessageSentAt_eq_1, hA1, proj_inj_eq]
  have hpq0 : ((tr.append (EvE ev)).append (NetE msg)).getEventAt PQXDHEvent tr.length =
      some ev := by simp only [DY.Trace.getEventAt_eq_1, hA0, proj_inj_eq]
  have hpq1 : ((tr.append (EvE ev)).append (NetE msg)).getEventAt PQXDHEvent (tr.length + 1) =
      none := by simp only [DY.Trace.getEventAt_eq_1, hA1]; rfl
  have htr0 : ((tr.append (EvE ev)).append (NetE msg)).getEventAt TREvent tr.length = none := by
    simp only [DY.Trace.getEventAt_eq_1, hA0]; rfl
  have htr1 : ((tr.append (EvE ev)).append (NetE msg)).getEventAt TREvent (tr.length + 1) =
      none := by simp only [DY.Trace.getEventAt_eq_1, hA1]; rfl
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    hpq0, hpq1, htr0, htr1, hmsg, Option.toList_some]
  cases ev <;> simp_all [pqLeakKind]

theorem appendsOnlyExposure_pq_pair (t : ExecTrace) (ev : PQXDHEvent) (msg : DY.Bytes) :
    AppendsOnlyExposure t ((t.append (EvE ev)).append (NetE msg)) := by
  refine ⟨Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _), fun i h hi => ?_⟩
  have hlen : ((t.append (EvE ev)).append (NetE msg)).length = t.length + 2 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rcases (show i = t.length ∨ i = t.length + 1 by omega) with rfl | rfl
  · have hat : ((t.append (EvE ev)).append (NetE msg)).at t.length h =
        TraceEntryHas.inj (EvE ev) := by
      simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2, DY.Trace.length_eq_2]
    rw [hat]; exact ⟨rfl, fun _ he => by cases he⟩
  · have hat : ((t.append (EvE ev)).append (NetE msg)).at (t.length + 1) h =
        TraceEntryHas.inj (NetE msg) := by
      simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2, DY.Trace.length_eq_2]
    rw [hat]; exact ⟨rfl, fun _ he => by cases he⟩

@[expose] def IsCompromiseMove : Move → Prop
  | .compromiseIK .. | .compromiseSPK .. | .compromisePQSPK .. | .compromiseOPK .. => True
  | _ => False

private theorem run_discard_snd {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((do let _ ← x; pure ()).run tr).2.val = (x.run tr).2.val := by
  rw [Traceful.run_bind]
  rcases x.run tr with ⟨_ | _, _, _⟩ <;> (simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl)

/-- The key a compromise move reads (by kind) and the event it logs. -/
@[expose] def compromiseShape : Move → Option (Participant × Nat × KeyKind × (DY.Bytes → PQXDHEvent))
  | .compromiseIK p i =>
    some (p, i, .identity, fun sk => .CompromisedIK p (DY.DiffieHellman.dhPk sk))
  | .compromiseSPK b i =>
    some (b, i, .signedPrekey, fun sk => .CompromisedSPK b (DY.DiffieHellman.dhPk sk))
  | .compromisePQSPK b i =>
    some (b, i, .pqPrekey, fun sk => .CompromisedPQSPK b (DY.PQKem.kemPk sk))
  | .compromiseOPK b i =>
    some (b, i, .oneTimePrekey, fun sk => .CompromisedOPK b (DY.DiffieHellman.dhPk sk))
  | _ => none

private theorem compromise_next {m : Move} {p : Participant} {i : Nat}
    {kind : KeyKind} {mk : DY.Bytes → PQXDHEvent} {tr : ExecTrace} {sk : DY.Bytes}
    (hm : compromiseShape m = some (p, i, kind, mk)) (hst : tr.at? i = some (StE p { kind, sk }))
    (hguard : m = .compromiseOPK p i → opkUsedB tr p (DY.DiffieHellman.dhPk sk) = false :=
      by exact nofun) :
    m.next tr = (tr.append (EvE (mk sk))).append (NetE sk) := by
  cases m <;> simp only [compromiseShape, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hm <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm <;> (unfold Move.next Move.act; rw [run_discard_snd])
  · exact (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))).2
  · exact (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))).2
  · exact (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))).2
  · exact (Runs.bind (Runs.getKey hst) (Runs.bind
      (Runs.requireTracePredicate (by simp [hguard rfl]))
      (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _)))).2

theorem compromise_vis {m : Move} {p : Participant} {i : Nat}
    {kind : KeyKind} {mk : DY.Bytes → PQXDHEvent} {tr : ExecTrace}
    {sk : DY.Bytes} {pq : Bool} (hm : compromiseShape m = some (p, i, kind, mk))
    (hst : tr.at? i = some (StE p { kind, sk })) (hk : pqLeakKind (mk sk) = some pq)
    (hguard : m = .compromiseOPK p i → opkUsedB tr p (DY.DiffieHellman.dhPk sk) = false :=
      by exact nofun) :
    m.vis tr = [⟨.leak, [sk], .leakPq pq, some tr.length⟩] := by
  have hnext := compromise_next hm hst hguard
  cases m <;> simp only [compromiseShape, reduceCtorEq] at hm <;>
    (unfold Move.vis; dsimp only [List.nil_append]; rw [hnext]) <;>
    exact exposures_append_pq_pair tr _ sk pq hk

private theorem modelRun_snoc_compromise {r : ProtocolSetup} {ms : List Move} {m : Move}
    (hm : IsCompromiseMove m) (hrun : ModelRun r ms) : ModelRun r (ms ++ [m]) := by
  have hreach : (m.next (runTraceMoves r ms)).Reachable reachability := by
    have hr := hrun.2.2.1.1
    cases m <;> cases hm <;> rename_i p idx <;> (unfold Move.next Move.act; rw [run_discard_snd])
    · exact (Traceful.PreservesReachability_base DY.Libsignal.PQXDH.compromiseIK.reachability
        reachability (p, idx) _ hr trivial).1
    · exact (Traceful.PreservesReachability_base DY.Libsignal.PQXDH.compromiseSPK.reachability
        reachability (p, idx) _ hr trivial).1
    · exact (Traceful.PreservesReachability_base DY.Libsignal.PQXDH.compromisePQSPK.reachability
        reachability (p, idx) _ hr trivial).1
    · exact (Traceful.PreservesReachability_base DY.Libsignal.PQXDH.compromiseOPK.reachability
        reachability (p, idx) _ hr trivial).1
  refine modelRun_snoc_of r ms m hrun (by cases m <;> cases hm <;> rfl) hreach
    (by cases m <;> cases hm <;> trivial) ?_ ?_
    (by cases m <;> cases hm <;> trivial) (by cases m <;> cases hm <;> rfl) <;>
    cases m <;> cases hm <;> simp [compromisesCurrentFrom, ownSaltsFrom]

local macro "peel_setup_at" : tactic => `(tactic|
  (simp only [setupTr5, setupTr4, setupTr3, setupTr2, setupTr1]
   repeat (first
     | (rw [at?_append_of_lt _ _ ?hlt]; case hlt =>
         simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])
     | exact at?_append_eq _ _
         (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]))))

theorem setupTrace_state_entries (r : ProtocolSetup) (hne : r.alice ≠ r.bob) :
    (setupTrace r).at? 4 = some (StE r.alice { kind := .identity, sk := setupSecret r 0 }) ∧
    (setupTrace r).at? 9 = some (StE r.bob { kind := .identity, sk := setupSecret r 1 }) ∧
    (setupTrace r).at? 13 = some (StE r.bob { kind := .signedPrekey, sk := setupSecret r 2 }) ∧
    (setupTrace r).at? 19 = some (StE r.bob { kind := .pqPrekey, sk := setupSecret r 4 }) ∧
    (r.withOpk = true →
      (setupTrace r).at? 24 = some (StE r.bob { kind := .oneTimePrekey, sk := setupSecret r 6 })) := by
  obtain ⟨h0, h1, h2, h4, h6⟩ := setupSecret_eq r hne
  rw [h0, h1, h2, h4, setupTrace_eq r hne]
  refine ⟨by split <;> peel_setup_at, by split <;> peel_setup_at,
    by split <;> peel_setup_at, by split <;> peel_setup_at, fun hopk => ?_⟩
  rw [h6 hopk]; simp only [hopk, ↓reduceIte]; peel_setup_at

theorem setupPublic_8_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) (hOpk : r.withOpk = true) :
    setupPublic r 8 = DY.DiffieHellman.dhPk (setupSecret r 6) := by
  obtain ⟨_, _, _, _, hs6⟩ := setupSecret_eq r hNe
  rw [hs6 hOpk]
  have hlen5 : (setupTr5 r.alice r.bob).length = 26 := by
    simp only [setupTr5, setupTr4, setupTr3, setupTr2, setupTr1, DY.Trace.append_eq_1,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  have hr26 : List.range' 0 (26 - 0) =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] := rfl
  rw [setupPublic, setupSent, setupTrace_eq r hNe]
  simp only [hOpk, ↓reduceIte, newIndices, DY.Trace.length_eq_1, hlen5, hr26,
    List.filterMap_cons, List.filterMap_nil]
  simp [DY.Trace.getMessageSentAt_eq_1, setupTr5, setupTr4, setupTr3, setupTr2, setupTr1,
    DY.Trace.append_eq_1, DY.Trace.at?, DY.Trace.at_eq_2,
    DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  rfl

/-- The setup-secret disjuncts of `LeakableSecret`. -/
def SetupLeak (r : ProtocolSetup) (opkUsed : Bool) (k : HwBytes) : Prop :=
  k = secretBytes r 0 ∨ k = secretBytes r 1 ∨ k = secretBytes r 2 ∨ k = r.kyberSecB ∨
    (r.withOpk = true ∧ opkUsed = false ∧ k = secretBytes r 6)

theorem leakableSecret_cases {r : ProtocolSetup} {records : Participant → Option HwBytes}
    {used : Bool} {k : HwBytes} (h : LeakableSecret r records used k) :
    SetupLeak r used k ∨ ∃ p rec, records p = some (recordBytes rec) ∧ KeyInRecord rec k := by
  rcases h with h | (h | h | h | h) | h
  exacts [.inl (.inr (.inr (.inr (.inl h)))), .inl (.inl h), .inl (.inr (.inl h)),
    .inl (.inr (.inr (.inl h))), .inl (.inr (.inr (.inr (.inr h)))), .inr h]

/-- Every `.leak k` event of a `SetupLeak` secret extends `ms` by a single PQXDH compromise move
preserving `MatchedPrefix` and satisfying `AppendsOnlyExposure`. -/
theorem setupLeak_step {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} {used : Bool} {k : HwBytes}
    (hne : r.alice ≠ r.bob) (hmp : MatchedPrefix interpretation r S who g ms acc)
    (hleak : SetupLeak r used k)
    (hopk_unused : r.withOpk = true → used = false →
      opkUsedB (runTraceMoves r ms) r.bob (setupPublic r 8) = false) :
    ∃ m, IsCompromiseMove m ∧ MatchedPrefix interpretation r S who g (ms ++ [m]) (acc ++ [.leak k]) ∧
      AppendsOnlyExposure (runTraceMoves r ms) (runTraceMoves r (ms ++ [m])) := by
  have hle := setupTrace_le_runTrace r ms
  obtain ⟨h4, h9, h13, h19, h24⟩ := setupTrace_state_entries r hne
  obtain ⟨hg0, hg1, hg2, _, hg6⟩ := gamma_setupSecret interpretation r S g hmp.1 hne
  have hst := fun {j} {e : PersistentGlobalState.State.ExecEntryT
      (PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)}
      (h : (setupTrace r).at? j = some e) =>
    _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.at?_le_some hle h
  have hstep : ∀ {m p i kind mk sk pq} {x : HwBytes},
      IsCompromiseMove m → compromiseShape m = some (p, i, kind, mk) →
      (runTraceMoves r ms).at? i = some (StE p { kind, sk }) → pqLeakKind (mk sk) = some pq →
      (m = .compromiseOPK p i → opkUsedB (runTraceMoves r ms) p (DY.DiffieHellman.dhPk sk) = false) →
      EventMatchesEntry interpretation r S g (.leak x)
        ⟨.leak, [sk], .leakPq pq, some (runTraceMoves r ms).length⟩ →
      ∃ m', IsCompromiseMove m' ∧
        MatchedPrefix interpretation r S who g (ms ++ [m']) (acc ++ [.leak x]) ∧
        AppendsOnlyExposure (runTraceMoves r ms) (runTraceMoves r (ms ++ [m'])) := by
    intro m p i kind mk sk pq x hc hm hs hpk hguard hme
    have hvis := compromise_vis hm hs hpk hguard
    refine ⟨m, hc, matchedPrefix_snoc_env hmp (modelRun_snoc_compromise hc hmp.2.1)
      (by cases m <;> cases hc <;> rfl) (by cases m <;> cases hc <;> rfl)
      (fun ev hev => by rw [List.mem_singleton.mp hev]; simp [eventKind])
      (by rw [hvis]; simp) (by rw [hvis]; exact .cons hme .nil), ?_⟩
    rw [runTrace_snoc, compromise_next hm hs hguard]
    exact appendsOnlyExposure_pq_pair _ _ _
  rcases hleak with rfl | rfl | rfl | rfl | ⟨hopk, hused, rfl⟩
  · exact hstep (m := .compromiseIK r.alice 4) trivial rfl (hst h4) rfl nofun
      ⟨rfl, congrArg (· :: []) hg0⟩
  · exact hstep (m := .compromiseIK r.bob 9) trivial rfl (hst h9) rfl nofun
      ⟨rfl, congrArg (· :: []) hg1⟩
  · exact hstep (m := .compromiseSPK r.bob 13) trivial rfl (hst h13) rfl nofun
      ⟨rfl, congrArg (· :: []) hg2⟩
  · exact hstep (m := .compromisePQSPK r.bob 19) trivial rfl (hst h19) rfl nofun ⟨rfl, rfl⟩
  · have hguard : opkUsedB (runTraceMoves r ms) r.bob (DY.DiffieHellman.dhPk (setupSecret r 6)) =
        false := by rw [← setupPublic_8_eq r hne hopk]; exact hopk_unused hopk hused
    exact hstep (m := .compromiseOPK r.bob 24) trivial rfl (hst (h24 hopk)) rfl
      (fun _ => hguard) ⟨rfl, congrArg (· :: []) (hg6 hopk)⟩

end Symbolic.Swarm.CREF.TR
