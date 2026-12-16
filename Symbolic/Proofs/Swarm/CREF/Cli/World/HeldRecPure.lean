/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.LeakableSecretProofDefs
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.ModelSplit -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQLeak -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon -- proof-setup: allow-public-import
import DY.Actions.Network
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Opk
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Stripping Previous Sessions from Held Records

Defines `pureStripBytes` and `pureStripPrev` to drop archived sessions from serialized session
records, and proves that stripping preserves `LeakableSecret` and turns `PureCRecRelH` records into
`TR.PureTRRecordStateInv`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

/-- Record bytes with previous sessions dropped (`recordBytes { rr with previous := [] }`),
returning `b` unchanged outside the image of `recordBytes`. -/
@[expose] def pureStripBytes (b : HwBytes) : HwBytes :=
  match DY.Libsignal.Rust.decodeRecordBytes? b with
  | some rr => recordBytes { rr with previous := [] }
  | none => b

/-- Record table with every record's previous sessions dropped. -/
@[expose] def pureStripPrev (records : Participant → Option HwBytes) : Participant → Option HwBytes :=
  fun p => (records p).map pureStripBytes

theorem pureStripBytes_recordBytes (rr : RecordRec) :
    pureStripBytes (recordBytes rr) = recordBytes { rr with previous := [] } := by
  rw [pureStripBytes, DY.Libsignal.Rust.decodeRecordBytes?_recordBytes]
  obtain ⟨⟨_, _, _, _, _, _, _, pp, pk, _, _, _, _⟩, _⟩ := rr
  cases pp <;> cases pk <;> simp [recordBytes, DY.Libsignal.Rust.DecodeRecord.normPending]

theorem pureStripBytes_of_singleSession {b : HwBytes} (h : SingleSession b) :
    pureStripBytes b = b := by
  obtain ⟨⟨cur, prev⟩, rfl, hp⟩ := h
  change prev = [] at hp; subst hp; exact pureStripBytes_recordBytes _

theorem keyInRecord_pureStripPrev (rr : RecordRec) (k : HwBytes) :
    KeyInRecord { rr with previous := [] } k ↔ KeyInRecord rr k := Iff.rfl

theorem leakableSecret_pureStripPrev_iff (r : ProtocolSetup)
    (records : Participant → Option HwBytes) (used : Bool) (k : HwBytes) :
    LeakableSecret r records used k ↔ LeakableSecret r (pureStripPrev records) used k := by
  have hrec : (∃ p rec, pureStripPrev records p = some (recordBytes rec) ∧ KeyInRecord rec k) ↔
      ∃ p rec, records p = some (recordBytes rec) ∧ KeyInRecord rec k := by
    constructor
    · rintro ⟨p, rec, hp, hk⟩
      unfold pureStripPrev at hp
      rcases hrp : records p with _ | b
      · rw [hrp] at hp; cases hp
      · rw [hrp, Option.map_some] at hp; have hb := Option.some.inj hp
        cases hdec : DY.Libsignal.Rust.decodeRecordBytes? b with
        | some rr =>
          rw [pureStripBytes, hdec] at hb; dsimp only at hb
          exact ⟨p, rr, hrp.trans (congrArg some (DY.Libsignal.Rust.decodeRecordBytes?_sound hdec)),
            (keyInRecord_pureStripPrev rr k).1 (TR.keyInRecord_of_recordBytes_eq hb.symm hk)⟩
        | none =>
          rw [pureStripBytes, hdec] at hb; dsimp only at hb
          exact ⟨p, rec, hrp.trans (congrArg some hb), hk⟩
    · rintro ⟨p, rec, hp, hk⟩
      exact ⟨p, { rec with previous := [] }, by
        unfold pureStripPrev; rw [hp, Option.map_some, pureStripBytes_recordBytes], hk⟩
  unfold LeakableSecret; rw [hrec]

theorem leakEvs_pureStripPrev {r : ProtocolSetup} {records : Participant → Option HwBytes}
    {used : Bool} {evs : List MachineEvent}
    (hevs : ∀ e ∈ evs, ∃ k, LeakableSecret r records used k ∧ e = .leak k) :
    ∀ e ∈ evs, ∃ k, LeakableSecret r (pureStripPrev records) used k ∧ e = .leak k := fun e he =>
  let ⟨k, hk, heq⟩ := hevs e he
  ⟨k, (leakableSecret_pureStripPrev_iff r records used k).1 hk, heq⟩

/-- `TR.PureTRRecordStateInv` of `pureStripPrev records` at any slot set whose `canon` always holds. -/
theorem trRecordStateInv_pureStripPrev {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {Z : TR.PureTRSlots}
    (hZ : ∀ q c, Z.canon q c) {g : Ghost} {ms : List Move}
    {records : Participant → Option HwBytes}
    (hrecs : ∀ p b, records p = some b →
      (p = r.alice ∨ p = r.bob) ∧ b ≠ [] ∧ PureCRecRelH interp r S g ms p b) :
    TR.PureTRRecordStateInv interp r S Z g ms (pureStripPrev records) := by
  have hone : ∀ {p : Participant} {b : HwBytes}, (p = r.alice ∨ p = r.bob) →
      PureCRecRel interp r S g ms p b →
      TR.PureTRRecordStateInv interp r S Z g ms (fun q => if q = p then some b else none) := by
    intro p b hp hrec q c hqc
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte, Option.some.injEq] at hqc; subst hqc
      rcases hrec with hinv | ⟨rfl, hpnd⟩
      · obtain ⟨_, rec, st, sIdx, hb, hget, hcur, hsr, hsk, _, hks, hnd⟩ := hinv q b (by simp)
        exact ⟨hp, rec, st, sIdx, hb, hget, hcur, hsr, hsk, fun _ => hZ _ _, hks, hnd⟩
      · obtain ⟨_, _, _, _, _, st, sIdx, _, _, _, _, _, _, _, hget, hcur, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          recR, hb, hsr, hks, hmk, hnd⟩ := hpnd
        exact ⟨hp, recR, st, sIdx, hb, hget, hcur, hsr,
          (fun c hc k hk => by rw [hmk c hc] at hk; cases hk), (fun _ => hZ _ _), hks, hnd,
          (fun c hc => by rw [hmk c hc]; exact List.nodup_nil),
          (fun c hc k hk => by rw [hmk c hc] at hk; cases hk)⟩
    · simp only [hqp, ↓reduceIte, reduceCtorEq] at hqc
  intro p c hpc
  unfold pureStripPrev at hpc
  rcases hrp : records p with _ | b
  · rw [hrp] at hpc; cases hpc
  · rw [hrp, Option.map_some] at hpc
    obtain ⟨hp, -, hrec⟩ := hrecs p b hrp
    have hstrip : PureCRecRel interp r S g ms p (pureStripBytes b) := by
      rcases hrec with h | ⟨rr, rfl, -, hc⟩
      · have hs : SingleSession b := by
          rcases h with hinv | ⟨-, hpnd⟩
          · obtain ⟨_, rec, _, _, hb, _, _, hsr, _⟩ := hinv p b (by simp)
            exact ⟨rec, hb, hsr.1⟩
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              recR, hb, hsr, _⟩ := hpnd
            exact ⟨recR, hb, hsr.1⟩
        rwa [pureStripBytes_of_singleSession hs]
      · rw [pureStripBytes_recordBytes]; exact hc
    exact hone hp hstrip p c (by simp only [↓reduceIte]; exact hpc)

end

section

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (TREvent TRState)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE Preserves TRStateStoredAt
  bind_getLocalState_tr_at getLocalState_tr_fst)
open Symbolic.Proofs.Swarm.COMPOSED.CompStep (step_exposeSkipped)

private abbrev InitTRStateEntry :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)
private abbrev InitTREventEntry := DY.ProtocolEvent.ExecEntryT TREvent
private abbrev InitPQEventEntry := DY.ProtocolEvent.ExecEntryT PQXDHEvent

private def init_badPQEvent : PQXDHEvent → Bool
  | .BobDone .. | .OPKUsed .. => true
  | _ => false

private def init_isCompPQEvent : PQXDHEvent → Bool
  | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. | .CompromisedPQSPK .. => true
  | _ => false

private def init_badAll : PQXDHEvent → Bool
  | .BobDone .. | .OPKUsed ..
  | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. | .CompromisedPQSPK .. => true
  | _ => false

private def init_TraceInv (bad : PQXDHEvent → Bool) (tr : ExecTrace) : Prop :=
  (∀ i, (tr.at? i : Option InitTRStateEntry) = none) ∧
  (∀ i, (tr.at? i : Option InitTREventEntry) = none) ∧
  (∀ i (e : InitPQEventEntry), tr.at? i = some e → bad e.ev = false)

private theorem init_traceInv_mono {bad bad' : PQXDHEvent → Bool} {tr : ExecTrace}
    (hsub : ∀ ev, bad ev = false → bad' ev = false) (h : init_TraceInv bad tr) :
    init_TraceInv bad' tr :=
  ⟨h.1, h.2.1, fun i e he => hsub e.ev (h.2.2 i e he)⟩

private theorem init_at?_append_cases {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} {e : E1} {i : Nat} {res : E2}
    (h : ((tr.append e).at? i : Option E2) = some res) :
    (tr.at? i : Option E2) = some res ∨
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = some res := by
  by_cases hlt : i < tr.length
  · exact Or.inl (by rw [← TR.at?_append_of_lt tr e hlt]; exact h)
  · by_cases heq : i = tr.length
    · exact Or.inr (by rw [← TR.at?_append_eq_of_proj tr e heq _ rfl]; exact h)
    · have hlen : ¬ i < (tr.append e).length := by
        simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
      simp [Trace.at?, hlen] at h

private theorem init_at?_none_append {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} {e : E1} (htr : ∀ i, (tr.at? i : Option E2) = none)
    (hproj : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = none) :
    ∀ i, ((tr.append e).at? i : Option E2) = none := fun i => by
  cases h : ((tr.append e).at? i : Option E2) with
  | none => rfl
  | some res =>
    rcases init_at?_append_cases h with h1 | h2
    · rw [htr i] at h1; cases h1
    · rw [hproj] at h2; cases h2

private theorem init_traceInv_nil (bad : PQXDHEvent → Bool) : init_TraceInv bad Trace.nil := by
  have hge : ∀ i, ¬ i < (Trace.nil : ExecTrace).length := fun i => by
    simp only [DY.Trace.length_eq_1]; omega
  exact ⟨fun i => by simp only [Trace.at?, hge i, ↓reduceDIte],
    fun i => by simp only [Trace.at?, hge i, ↓reduceDIte],
    fun i _ h => by simp only [Trace.at?, hge i, ↓reduceDIte] at h; cases h⟩

private theorem init_traceInv_append {bad : PQXDHEvent → Bool} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E} (htr : init_TraceInv bad tr)
    (h1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option InitTRStateEntry) =
      none)
    (h2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option InitTREventEntry) =
      none)
    (h3 : (match (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option InitPQEventEntry) with | none => false | some x => bad x.ev) = false) :
    init_TraceInv bad (tr.append e) := by
  refine ⟨init_at?_none_append htr.1 h1, init_at?_none_append htr.2.1 h2, fun i ev h => ?_⟩
  rcases init_at?_append_cases h with h' | h'
  · exact htr.2.2 i ev h'
  · rw [h'] at h3; exact h3

private theorem init_traceInv_append_pqEv {bad : PQXDHEvent → Bool} {tr : ExecTrace}
    {ev : PQXDHEvent} (htr : init_TraceInv bad tr) (hbad : bad ev = false) :
    init_TraceInv bad (tr.append (TR.EvE ev)) :=
  init_traceInv_append htr rfl rfl (by rw [TR.proj_inj_eq]; exact hbad)

private theorem init_traceInv_setupTrace (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    init_TraceInv init_badAll (setupTrace r) := by
  have hnil := init_traceInv_nil init_badAll
  have hstep : ∀ {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E},
      init_TraceInv init_badAll tr →
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option InitTRStateEntry) = none →
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option InitTREventEntry) = none →
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option InitPQEventEntry) = none →
      init_TraceInv init_badAll (tr.append e) := fun htr a b c => init_traceInv_append htr a b (by rw [c])
  rw [TR.setupTrace_eq r hNe]
  cases r.withOpk
  · unfold TR.setupTr4 TR.setupTr3 TR.setupTr2 TR.setupTr1
    repeat first | exact hnil | refine init_traceInv_append_pqEv ?_ rfl | refine hstep ?_ rfl rfl rfl
  · unfold TR.setupTr5 TR.setupTr4 TR.setupTr3 TR.setupTr2 TR.setupTr1
    repeat first | exact hnil | refine init_traceInv_append_pqEv ?_ rfl | refine hstep ?_ rfl rfl rfl

theorem init_runVis_nil (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : runVis r [] = [] := by
  have hinv := init_traceInv_mono (bad' := init_isCompPQEvent)
    (fun ev h => by cases ev <;> simp_all [init_badAll, init_isCompPQEvent])
    (init_traceInv_setupTrace r hNe)
  change (r.setupMove.vis Trace.nil) ++ [] = []
  rw [List.append_nil]
  unfold Move.vis
  change [] ++ exposures Trace.nil (setupTrace r) = []
  rw [List.nil_append]
  unfold exposures
  rw [List.filterMap_eq_nil_iff.mpr fun j _ => by
        unfold pqExposureAt
        simp only [DY.Trace.getEventAt_eq_1]
        rcases hev : ((setupTrace r).at? j : Option InitPQEventEntry) with _ | e
        · rfl
        · have hk := hinv.2.2 j e hev; rcases e with ⟨ev⟩
          cases ev <;> simp_all [init_isCompPQEvent],
      List.filterMap_eq_nil_iff.mpr fun j _ => by
        simp only [trExposureAt, DY.Trace.getEventAt_eq_1, hinv.2.1 j],
      List.nil_append]

private theorem init_traceInv_move {tr : ExecTrace} {m : Move}
    (htr : init_TraceInv init_badPQEvent tr) (hs : m.isSetup = false)
    (ha : m.LogsSessionCompletion tr) (hv : m.vis tr = []) :
    init_TraceInv init_badPQEvent (m.next tr) := by
  have htake : ∀ {α : Type} (x : α) (xs ys : List α) {n : Nat},
      1 ≤ n → (x :: xs).take n ++ ys ≠ [] := fun _ _ _ n hn => by
    cases n with | zero => omega | succ _ => simp
  have htr_bind : ∀ {α : Type} (me : Participant) (idx : Nat) (f : TRState → Traceful α),
      Preserves (init_TraceInv init_badPQEvent) (DY.PersistentLocalState.getLocalState me idx >>= f) :=
    fun me idx f t hI => bind_getLocalState_tr_at me idx t hI fun _ hst => by
      unfold TRStateStoredAt at hst; rw [hI.1 idx] at hst; cases hst
  exact Symbolic.Proofs.Swarm.Compress.CompPres.preserves_move_act m
    (fun _ _ _ hm => by rw [hm] at hs; cases hs)
    (fun _ _ _ _ _ _ hm => by rw [hm] at ha hv; exact False.elim (htake _ _ _ ha.1 hv))
    (fun _ _ _ _ _ _ _ _ hm => by rw [hm] at ha hv; exact False.elim (htake _ _ _ ha.1 hv))
    (fun me idx _ _ => htr_bind me idx _) (fun me idx => htr_bind me idx _)
    (fun me idx _ _ _ => by
      sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]; exact htr_bind me idx _)
    (fun me idx _ _ _ _ => htr_bind me idx _)
    (fun _ h => init_traceInv_append h rfl rfl rfl)
    (fun ev hev h => init_traceInv_append_pqEv h (by cases ev <;> first | rfl | exact hev.elim))
    (fun me idx _ _ => htr_bind me idx _) (fun me idx _ => htr_bind me idx _)
    (fun skIdx _ _ hI => step_exposeSkipped skIdx hI fun _ _ _ _ _ _ hev => by
      rw [DY.Trace.EventLoggedAt_eq_1, hI.2.1 skIdx] at hev; cases hev) tr htr

private theorem init_traceInv_runMoves : ∀ (ms : List Move) (tr : ExecTrace),
    init_TraceInv init_badPQEvent tr → (∀ m ∈ ms, m.isSetup = false) →
    MovesAnchored ms tr → (runMoves ms tr).2 = [] →
    init_TraceInv init_badPQEvent (runMoves ms tr).1
  | [], _, htr, _, _, _ => htr
  | m :: ms, tr, htr, hns, ⟨ha, hanc⟩, hvis => by
    rw [runMoves_cons_snd, List.append_eq_nil_iff] at hvis; rw [runMoves_cons_fst]
    exact init_traceInv_runMoves ms (m.next tr)
      (init_traceInv_move htr (hns m (List.mem_cons_self ..)) ha hvis.1)
      (fun m' hm' => hns m' (List.mem_cons_of_mem _ hm')) hanc hvis.2

private theorem init_availableStates_nil {r : ProtocolSetup} {tr : ExecTrace}
    (htr : init_TraceInv init_badPQEvent tr) {st : TRState}
    (hst : st ∈ DY.Libsignal.Composed.Refinement.availableStates r tr) : False := by
  unfold DY.Libsignal.Composed.Refinement.availableStates DY.Libsignal.Composed.Refinement.storedStates
    DY.ExecTrace.getLocalStateAt at hst
  obtain ⟨ls, hls, -⟩ := List.mem_map.mp hst
  obtain ⟨i, -, hget⟩ := List.mem_filterMap.mp hls
  rw [htr.1 i] at hget; simp at hget

theorem init_matchedPrefix_nil {interpretation : ExternInterpretation} {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} (hS : SemReady interpretation r S)
    (who : List Participant) :
    MatchedPrefix interpretation r S who ⟨r.fresh, fun _ => []⟩ [] [] := by
  refine ⟨hS ⟨r.fresh, fun _ => []⟩ (fun _ _ => rfl), TR.modelRun_nil r hwf,
    by simp [RoleFaithful], by simp [PathFaithful], by simp [ReadFaithful], ?_⟩
  rw [init_runVis_nil r hwf.1]; exact List.Forall₂.nil

theorem init_clean_nil {interpretation : ExternInterpretation} {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} (hS : SemReady interpretation r S)
    (who : List Participant) (ok : Nat → Bool) :
    Clean interpretation r S who ok ⟨r.fresh, fun _ => []⟩ [] [] :=
  ⟨⟨init_matchedPrefix_nil hwf hS who, fun _ _ hi => nomatch hi⟩,
    (fun ⟨_, _, _, _, _, h, _⟩ => by simp at h)⟩

/-- `PureCRel` holds at the initial empty state (`records = fun _ => none`, `sent = []`,
`accepted = []`, `acc = []`). -/
theorem pureCRel_nil {interp : ExternInterpretation} {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool) :
    PureCRel interp r S who ok (fun _ => none) [] [] [] where
  oooAll := fun _ _ h => nomatch h
  sendsFit := TR.sendsFit_nil
  bka := fun _ h => nomatch h
  bkn := pureBobKyberNone_empty r
  clean := fun g ms hc => by
    have hvis : r.setupMove.vis Trace.nil ++ (runMoves ms (setupTrace r)).2 = [] :=
      List.forall₂_nil_left_iff.mp hc.matched.2.2.2.2.2
    rw [List.append_eq_nil_iff] at hvis
    have hinv : init_TraceInv init_badPQEvent (runTraceMoves r ms) :=
      init_traceInv_runMoves ms (setupTrace r)
        (init_traceInv_mono (fun ev h => by cases ev <;> simp_all [init_badAll, init_badPQEvent])
          (init_traceInv_setupTrace r hwf.1))
        hc.matched.2.1.2.1 hc.matched.2.1.2.2.1.2.1 hvis.2
    refine ⟨⟨(fun _ _ h => nomatch h),
      ⟨rfl, (fun p idx _ hget => by rw [getLocalState_tr_fst, hinv.1 idx] at hget; cases hget),
        (fun _ h => nomatch h), fun ek hek => ?_⟩,
      ⟨(fun _ hst => (init_availableStates_nil hinv hst).elim),
        (fun _ hst => (init_availableStates_nil hinv hst).elim),
        (fun _ _ _ _ _ src _ _ _ _ _ hst => by have h0 := hinv.1 src; rw [hst] at h0; cases h0),
        (fun _ hst => (init_availableStates_nil hinv hst).elim)⟩,
      (fun _ _ i hat => by rw [hinv.1 i] at hat; cases hat)⟩,
      bobRecordBaseKeyInSession_of_none rfl⟩
    have hnil : bobDoneBaseKeys (runTraceMoves r ms) = [] := by
      unfold bobDoneBaseKeys; rw [List.filterMap_eq_nil_iff]; intro i _
      simp only [DY.Trace.getEventAt_eq_1]
      cases h : ((runTraceMoves r ms).at? i : Option InitPQEventEntry) with
      | none => rfl
      | some e =>
        have hbad := hinv.2.2 i e h; rcases e with ⟨ev⟩
        cases ev <;> simp [init_badPQEvent] at hbad ⊢
    rw [hnil] at hek; cases hek

end

section

open DY.Libsignal.Composed.Refinement (availableStates)
open DY.Libsignal.PQXDH (getKey)
open DY.ProtocolEvent (logEvent_eq_1)
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (TREvent TRState)
open DY.Libsignal.Composed.Refinement.Cli (CliTurn KeyInDirsV1)

abbrev LeakStEntry :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev LeakTREntry := DY.ProtocolEvent.ExecEntryT TREvent

/-! ## Trace-shape classification for `LeakKind` moves -/

private theorem log_send_next {E : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (tr : ExecTrace) (ev : E) (msg : DY.Bytes) :
    ((DY.ProtocolEvent.logEvent ev >>= fun _ => DY.Network.sendMessage msg).run tr).2.val =
      (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E)).append (⟨msg⟩ : Network.ExecEntryT) := by
  simp [logEvent_eq_1, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
    Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]

private theorem compromise_next_cases {m : Move} {p : Participant} {i : Nat}
    {kind : DY.Libsignal.PQXDH.KeyKind} {mk : DY.Bytes → PQXDHEvent} (tr : ExecTrace)
    (hm : TR.compromiseShape m = some (p, i, kind, mk)) :
    m.next tr = tr ∨ ∃ sk, m.next tr = (tr.append (TR.EvE (mk sk))).append (TR.NetE sk) := by
  cases m <;>
    simp only [TR.compromiseShape, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hm <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm <;>
    (unfold Move.next Move.act; rw [XplSteps.xrun_bind_unit])
  case compromiseIK | compromiseSPK | compromisePQSPK =>
    first
      | unfold DY.Libsignal.PQXDH.compromiseIK
      | unfold DY.Libsignal.PQXDH.compromiseSPK
      | unfold DY.Libsignal.PQXDH.compromisePQSPK
    rw [TR.run_bind_snd, XplSteps.xfix_getKey _ _ _ tr]
    rcases ((getKey _ _ _).run tr).1 with _ | sk
    · exact Or.inl rfl
    · exact Or.inr ⟨sk, log_send_next tr _ sk⟩
  case compromiseOPK =>
    unfold DY.Libsignal.PQXDH.compromiseOPK
    rw [TR.run_bind_snd, XplSteps.xfix_getKey _ _ .oneTimePrekey tr]
    rcases ((getKey _ _ .oneTimePrekey).run tr).1 with _ | sk
    · exact Or.inl rfl
    · dsimp only; rw [TR.run_bind_snd]; unfold DY.Libsignal.PQXDH.guardTrace
      rw [Traceful.run_mk]; dsimp only
      split
      · exact Or.inr ⟨sk, log_send_next tr _ sk⟩
      · exact Or.inl rfl

theorem leakKind_next_cases {m : Move} (tr : ExecTrace) (hk : LeakKind m) :
    (m.next tr = tr ∧ m.vis tr = []) ∨
    (∃ ev msg, TR.IsAnyExposureEv ev ∧
      m.next tr = (tr.append (⟨ev⟩ : LeakTREntry)).append (⟨msg⟩ : Network.ExecEntryT) ∧
      m.vis tr = [⟨.leak, [msg], .leakRecord, some tr.length⟩]) ∨
    (∃ ev msg pq, TR.pqLeakKind ev = some pq ∧
      m.next tr = (tr.append (TR.EvE ev)).append (TR.NetE msg) ∧
      m.vis tr = [⟨.leak, [msg], .leakPq pq, some tr.length⟩]) := by
  let R (m' : Move) : Prop :=
    (m'.next tr = tr ∧ m'.vis tr = []) ∨
    (∃ ev msg, TR.IsAnyExposureEv ev ∧
      m'.next tr = (tr.append (⟨ev⟩ : LeakTREntry)).append (⟨msg⟩ : Network.ExecEntryT) ∧
      m'.vis tr = [⟨.leak, [msg], .leakRecord, some tr.length⟩]) ∨
    (∃ ev msg pq, TR.pqLeakKind ev = some pq ∧
      m'.next tr = (tr.append (TR.EvE ev)).append (TR.NetE msg) ∧
      m'.vis tr = [⟨.leak, [msg], .leakPq pq, some tr.length⟩])
  have hnoop {m' : Move} (hvis : m'.vis tr = exposures tr (m'.next tr)) (hnext : m'.next tr = tr) :
      R m' :=
    Or.inl ⟨hnext, by rw [hvis, hnext, XplSteps.xpl_exposures_self]⟩
  have hcomp {m' : Move} {p : Participant} {i : Nat} {kind : DY.Libsignal.PQXDH.KeyKind}
      {mk : DY.Bytes → PQXDHEvent} {pq : Bool}
      (hm : TR.compromiseShape m' = some (p, i, kind, mk))
      (hvis : m'.vis tr = exposures tr (m'.next tr))
      (hpq : ∀ sk, TR.pqLeakKind (mk sk) = some pq) : R m' := by
    rcases compromise_next_cases tr hm with hnext | ⟨sk, hnext⟩
    · exact hnoop hvis hnext
    · exact Or.inr (Or.inr ⟨mk sk, sk, pq, hpq sk, hnext, by
        rw [hvis, hnext]; exact TR.exposures_append_pq_pair tr _ sk pq (hpq sk)⟩)
  cases m <;> try exact False.elim hk
  case compromiseIK | compromiseSPK | compromisePQSPK | compromiseOPK =>
    exact hcomp rfl (List.nil_append _) (fun _ => rfl)
  case exposeKey p stateIdx k =>
    have hstep : (Move.exposeKey p stateIdx k).next tr =
        ((TripleRatchet.exposeKey p stateIdx k).run tr).2.val := TR.exposeKey_next_eq p stateIdx k tr
    rcases hget : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 with
      _ | st
    · exact hnoop (by unfold Move.vis; exact List.nil_append _)
        (by rw [hstep]; unfold TripleRatchet.exposeKey; rw [TR.run_bind_snd, hget, TR.getLocalState_snd])
    · cases k with
      | rk => exact Or.inr (Or.inl ⟨.ExposedRK (st.sessionInfo p) st.rk st.rIdx, st.rk, trivial,
          by rw [hstep]; unfold TripleRatchet.exposeKey
             rw [TR.run_bind_snd, hget, TR.getLocalState_snd]; exact log_send_next tr _ _,
          TR.visOf_exposeKey_rk hget⟩)
      | dhs => exact Or.inr (Or.inl ⟨.ExposedDHs (st.sessionInfo p) st.dhs st.rIdx, st.dhs, trivial,
          by rw [hstep]; unfold TripleRatchet.exposeKey
             rw [TR.run_bind_snd, hget, TR.getLocalState_snd]; exact log_send_next tr _ _,
          TR.visOf_exposeKey_dhs hget⟩)
      | cks => exact Or.inr (Or.inl ⟨.ExposedCKs (st.sessionInfo p) st.cks st.ns st.rIdx, st.cks,
          trivial,
          by rw [hstep]; unfold TripleRatchet.exposeKey
             rw [TR.run_bind_snd, hget, TR.getLocalState_snd]; exact log_send_next tr _ _,
          TR.visOf_exposeKey_cks hget⟩)
      | ckr pk =>
        rcases hf : TripleRatchet.findRecvChain st.recv pk with _ | c
        · exact hnoop (by unfold Move.vis; exact List.nil_append _) (by
            rw [hstep]; unfold TripleRatchet.exposeKey
            rw [TR.run_bind_snd, hget, TR.getLocalState_snd]
            simp [hf]; (simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl))
        · exact Or.inr (Or.inl ⟨.ExposedCKr (st.sessionInfo p) c.chainKey c.index c.rIdx, c.chainKey,
            trivial, by
              rw [hstep]; unfold TripleRatchet.exposeKey
              rw [TR.run_bind_snd, hget, TR.getLocalState_snd]
              dsimp only; rw [hf]; exact log_send_next tr _ _,
            TR.visOf_exposeKey_ckr hget hf⟩)
  case exposeSpqr p stateIdx =>
    rcases hget : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 with
      _ | st
    · exact hnoop (by unfold Move.vis; exact List.nil_append _) (by
        rw [TR.exposeSpqr_next_eq]; unfold TripleRatchet.exposeSpqr
        rw [TR.run_bind_snd, hget, TR.getLocalState_snd])
    · exact Or.inr (Or.inl ⟨.ExposedSpqr (st.sessionInfo p) st.spqr st.rIdx, st.spqr, trivial, by
        rw [TR.exposeSpqr_next_eq]; unfold TripleRatchet.exposeSpqr
        rw [TR.run_bind_snd, hget, TR.getLocalState_snd]; exact log_send_next tr _ _,
        TR.visOf_exposeSpqr hget⟩)
  case exposeSkipped evH =>
    rcases TR.exposeSkipped_trace evH tr with heq | ⟨s, seed, n, r, heq⟩
    · exact hnoop (by unfold Move.vis; exact List.nil_append _) ((TR.exposeSkipped_next_eq evH tr).trans heq)
    · have hnext := (TR.exposeSkipped_next_eq evH tr).trans heq
      exact Or.inr (Or.inl ⟨.ExposedMK s seed n r, seed, trivial, hnext, by
        unfold Move.vis; rw [List.nil_append, hnext]; exact TR.exposures_append_tr_pair tr _ _ trivial⟩)

/-! ## Leak-block explanation splitting -/

private theorem xpl_ownVis_not_leak (m : Move) (tr : ExecTrace) {v : VisEntry}
    (hv : v ∈ xpl_ownVis m tr) : v.kind ≠ .leak := by
  intro hk
  cases m <;> dsimp only [xpl_ownVis] at hv
  case aliceStart =>
    rcases xpl_aliceVis_kind (List.mem_of_mem_take hv) with h | h <;> rw [hk] at h <;> cases h
  case bobStart =>
    rcases xpl_bobVis_kind (List.mem_of_mem_take hv) with h | h | h <;> rw [hk] at h <;> cases h
  case encrypt | encryptAbort | encryptFail =>
    rcases xpl_encVis_kind hv with h | h | ⟨_, h⟩ <;> rw [hk] at h <;> cases h
  case decrypt | decryptSkipped =>
    rcases xpl_decVis_kind hv with h | h | h <;> rw [hk] at h <;> cases h
  case reject =>
    simp only [List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> cases hk
  all_goals simp at hv

private theorem xpl_not_leakKind_entry {m : Move} {tr : ExecTrace} (hs : m.isSetup = false)
    (hk : ¬ LeakKind m) {v : VisEntry} (hv : v ∈ m.vis tr) : v.kind ≠ .leak := by
  rw [xpl_vis_eq, exposures_nil_of_not_leakKind hs hk, List.append_nil] at hv
  exact xpl_ownVis_not_leak m tr hv

theorem matchedPrefix_split_all_leak {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {acc blk : List MachineEvent} (hne : r.alice ≠ r.bob)
    (h : MatchedPrefix interpretation r S who g ms (acc ++ blk))
    (hblk : ∀ e ∈ blk.head?, eventKind e = .leak)
    (hreach : ∀ ms₀ δ, ms = ms₀ ++ δ → (runTraceMoves r ms₀).Reachable reachability :=
      matchedPrefix_prefix_reachable h) :
    ∃ ms₀ δ, ms = ms₀ ++ δ ∧ MatchedPrefix interpretation r S who g ms₀ acc ∧
      List.Forall₂ (EventMatchesEntry interpretation r S g) blk
        (runMoves δ (runTraceMoves r ms₀)).2 := by
  have hsetup : r.setupMove.vis Trace.nil = [] := by
    have h0 := init_runVis_nil r hne
    change (r.setupMove.vis Trace.nil) ++ [] = [] at h0
    rwa [List.append_nil] at h0
  refine matchedPrefix_split_of_noCut (fun _ b => b.kind = .leak) h
    ⟨(by rw [hsetup]; intro _ _ _ _ ha; cases ha),
     b5_noCutFrom_of_mem _ ms (fun m hm tr k a b hk _ hb hB => by
       by_cases hlk : LeakKind m
       · have hmem := b5_mem_tail_of_getElem? hk hb
         rcases leakKind_next_cases tr hlk with ⟨_, hvis⟩ | ⟨_, _, _, _, hvis⟩ | ⟨_, _, _, _, _, hvis⟩ <;>
           (rw [hvis] at hmem; cases hmem)
       · exact xpl_not_leakKind_entry (h.2.1.2.1 m hm) hlk (List.mem_of_getElem? hb) hB) _⟩
    (fun a b _ _ hb => by
      obtain ⟨e, he, hR⟩ := b5_forall₂_getElem? h.2.2.2.2.2 hb
      rw [b5_getElem?_append_length] at he
      exact hR.1.symm.trans (hblk e (Option.mem_def.2 he)))
    (fun _ => init_runVis_nil r hne) hreach

/-! ## Exposure-only trace effects -/

private theorem appendsOnlyExposure_of_noSessionEffect {tr : ExecTrace} {m : Move}
    (h : NoSessionEffect tr m) : TR.AppendsOnlyExposure tr (m.next tr) := by
  refine ⟨(m.act.run tr).2.property, fun i hi hge => ?_⟩
  obtain ⟨hst, _, htr, _⟩ := h i (by unfold newIndices; exact List.mem_range'.mpr ⟨i - tr.length, by omega, by omega⟩)
  simp only [Trace.at?, hi, ↓reduceDIte] at hst htr
  exact ⟨hst, fun ev hev => by rw [htr] at hev; cases hev⟩

private theorem bobDoneBaseKeys_append_nonBobDone {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace)
    (e : E)
    (hno : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      (tr.append e).getEventAt PQXDHEvent tr.length ≠
        some (.BobDone b a ikB ikA spk pqpk opk ek ct keys)) :
    bobDoneBaseKeys (tr.append e) = bobDoneBaseKeys tr := by
  have hcongr : List.filterMap (fun i => match (tr.append e).getEventAt PQXDHEvent i with
      | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek | _ => none) (List.range tr.length) =
      bobDoneBaseKeys tr :=
    List.filterMap_congr fun i hi => by
      rw [XplSteps.xgetEventAt_le_eq (Trace.append_le tr e) (List.mem_range.1 hi)]; rfl
  unfold bobDoneBaseKeys
  rw [show (tr.append e).length = tr.length + 1 by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2],
    List.range_succ, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  rcases hev : (tr.append e).getEventAt PQXDHEvent tr.length with _ | ev
  · rw [List.append_nil]; exact hcongr
  · cases ev with
    | BobDone b a ikB ikA spk pqpk opk ek ct keys =>
      exact absurd hev (hno b a ikB ikA spk pqpk opk ek ct keys)
    | _ => rw [List.append_nil]; exact hcongr

private theorem bobDoneBaseKeys_of_leakKind {tr : ExecTrace} {m : Move}
    (hk : LeakKind m) : bobDoneBaseKeys (m.next tr) = bobDoneBaseKeys tr := by
  have hnon : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (e : E),
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none →
      bobDoneBaseKeys (t.append e) = bobDoneBaseKeys t := fun t e hp =>
    bobDoneBaseKeys_append_nonBobDone t e fun _ _ _ _ _ _ _ _ _ _ h => by
      simp only [DY.Trace.getEventAt_eq_1] at h
      rw [TR.at?_append_eq_of_proj _ _ rfl none hp] at h; cases h
  rcases leakKind_next_cases tr hk with ⟨hnext, _⟩ | ⟨ev, msg, _, hnext, _⟩ |
      ⟨ev, msg, _, hpq, hnext, _⟩
  · rw [hnext]
  · rw [hnext, hnon _ _ rfl, hnon _ _ rfl]
  · rw [hnext, hnon _ _ rfl, bobDoneBaseKeys_append_nonBobDone _ _ fun _ _ _ _ _ _ _ _ _ _ h => by
      simp only [DY.Trace.getEventAt_eq_1] at h
      rw [TR.at?_append_self] at h; simp only [Option.some.injEq] at h; subst h; cases hpq]

theorem leak_moves_effect {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (δ : List Move) (tr : ExecTrace) (blk : List MachineEvent),
      MovesFrom (fun tr m => m.isSetup = false ∧ m.LogsSessionCompletion tr) tr δ →
      List.Forall₂ (EventMatchesEntry interpretation r S g) blk (runMoves δ tr).2 →
      (∀ e ∈ blk, eventKind e = .leak) →
      TR.AppendsOnlyExposure tr (runMoves δ tr).1 ∧
      bobDoneBaseKeys (runMoves δ tr).1 = bobDoneBaseKeys tr
  | [], tr, _, _, _, _ => ⟨TR.AppendsOnlyExposure.refl tr, rfl⟩
  | m :: δ, tr, blk, ⟨⟨hs, ha⟩, hδ⟩, hm, hleak => by
    rw [runMoves_cons_snd] at hm
    have hlen : (m.vis tr).length ≤ blk.length := by
      rw [xpl_forall₂_length hm, List.length_append]; omega
    rw [← List.take_append_drop (m.vis tr).length blk] at hm
    obtain ⟨hm₁, hm₂⟩ := xpl_forall₂_append_split (by simp; omega) hm
    obtain ⟨hexp₂, hbd₂⟩ := leak_moves_effect δ (m.next tr) _ hδ hm₂
      (fun e he => hleak e (List.mem_of_mem_drop he))
    have hm_eff : NoSessionEffect tr m ∨ LeakKind m := by
      by_cases hv0 : m.vis tr = []
      · exact Or.inl (noSessionEffect_of_vis_nil hs ha hv0)
      · refine Or.inr (by_contra fun hk => ?_)
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hv0
        obtain ⟨e, he, hev⟩ := xpl_forall₂_mem_right hm₁ v hv
        exact xpl_not_leakKind_entry hs hk hv
          ((xpl_kind_of_matches hev).trans (hleak e (List.mem_of_mem_take he)))
    have hexp₁ : TR.AppendsOnlyExposure tr (m.next tr) := hm_eff.elim
      appendsOnlyExposure_of_noSessionEffect fun hlk => by
        rcases leakKind_next_cases tr hlk with ⟨h, _⟩ | ⟨_, _, he, h, _⟩ | ⟨_, _, _, _, h, _⟩
        · rw [h]; exact TR.AppendsOnlyExposure.refl tr
        · rw [h]; exact TR.AppendsOnlyExposure.pair tr _ _ he
        · rw [h]; exact TR.appendsOnlyExposure_pq_pair tr _ _
    have hbd₁ : bobDoneBaseKeys (m.next tr) = bobDoneBaseKeys tr := hm_eff.elim
      (fun h => Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.bobDoneBaseKeys_eq_of_nonSessionPQExt
        (m.act.run tr).2.property fun i h1 h2 =>
          (h i (by simp only [newIndices, List.mem_range'_1]; omega)).2.1)
      bobDoneBaseKeys_of_leakKind
    rw [runMoves_cons_fst]
    exact ⟨TR.AppendsOnlyExposure.trans hexp₁ hexp₂, hbd₂.trans hbd₁⟩

theorem at?_stEntry_of_appendsOnlyExposure {t t' : ExecTrace} (h : TR.AppendsOnlyExposure t t')
    (i : Nat) : (t'.at? i : Option LeakStEntry) = (t.at? i : Option LeakStEntry) := by
  by_cases hi : i < t.length
  · have hi' : i < t'.length := Nat.lt_of_lt_of_le hi (Trace.length_le t t' h.1)
    simp only [Trace.at?, hi, hi', ↓reduceDIte, Trace.at_le t t' i hi h.1]
  · by_cases hi' : i < t'.length
    · simp only [Trace.at?, hi, hi', ↓reduceDIte, (h.2 i hi' (Nat.le_of_not_lt hi)).1]
    · simp only [Trace.at?, hi, hi', ↓reduceDIte]

theorem roleSnapshots_of_appendsOnlyExposure {r : ProtocolSetup} {t t' : ExecTrace}
    (hexp : TR.AppendsOnlyExposure t t') (h : RoleSnapshots r t) : RoleSnapshots r t' :=
  fun p st i hst => h p st i ((at?_stEntry_of_appendsOnlyExposure hexp i).symm.trans hst)

theorem getMessageSentAt_of_le {t t' : ExecTrace} (hle : t ≤ t') {i : Nat} {x : DY.Bytes}
    (hi : t.getMessageSentAt i = some x) : t'.getMessageSentAt i = some x := by
  simp only [DY.Trace.getMessageSentAt_eq_1] at hi ⊢
  rcases hat : (t.at? i : Option Network.ExecEntryT) with _ | e
  · rw [hat] at hi; cases hi
  · rw [XplSteps.xat?_le_some hle hat, ← hat]; exact hi

theorem availableStates_of_appendsOnlyExposure {r : ProtocolSetup} {t t' : ExecTrace}
    (h : TR.AppendsOnlyExposure t t') {st : TRState} (hst : st ∈ availableStates r t') :
    st ∈ availableStates r t := by
  unfold availableStates DY.Libsignal.Composed.Refinement.storedStates
    DY.Libsignal.Composed.Refinement.newIndices DY.ExecTrace.getLocalStateAt at hst ⊢
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, hi, hget⟩ := List.mem_filterMap.mp hls
  rw [List.mem_range'_1] at hi; rw [at?_stEntry_of_appendsOnlyExposure h i] at hget
  have hlt : i < t.length := by
    by_contra hge
    rw [(XplSteps.xnone_of_ge (by omega : t.length ≤ i)).1] at hget; simp at hget
  exact List.mem_map.mpr ⟨ls, List.mem_filterMap.mpr
    ⟨i, List.mem_range'_1.mpr ⟨hi.1, by omega⟩, hget⟩, rfl⟩

theorem skippedKeyStored_of_appendsOnlyExposure {t t' : ExecTrace}
    (h : TR.AppendsOnlyExposure t t') {s : DY.Libsignal.TripleRatchet.SessionInfo}
    {pk : DY.Bytes} {n : UInt32} {seed : DY.Bytes} {rIdx src i : Nat}
    (hlog : t'.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i) :
    t.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i := by
  simp only [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
  by_cases hi : i < t.length
  · have hi' : i < t'.length := Nat.lt_of_lt_of_le hi (Trace.length_le t t' h.1)
    simpa only [Trace.at?, hi, hi', ↓reduceDIte, Trace.at_le t t' i hi h.1] using hlog
  · by_cases hi' : i < t'.length
    · simp only [Trace.at?, hi', ↓reduceDIte] at hlog
      exact False.elim ((h.2 i hi' (Nat.le_of_not_lt hi)).2 _ hlog)
    · rw [(XplSteps.xnone_of_ge (by omega : t'.length ≤ i)).2.2.1] at hlog; cases hlog

/-! ## Stepping `Clean` across `LeakKind` moves -/

private theorem eventIdx_isAliceDone_of_leakKind (tr : ExecTrace) {m : Move} (hk : LeakKind m) :
    eventIdx isAliceDone tr (m.next tr) = none := by
  unfold eventIdx; refine List.find?_eq_none.mpr fun i hi => ?_
  have h1_none : ∀ {E : Type} [ExecTraceTypes.Has E] (e : E) (msg : DY.Bytes),
      (((tr.append e).append (⟨msg⟩ : Network.ExecEntryT)).getEventAt PQXDHEvent (tr.length + 1)) =
        none := fun e msg => by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [TR.at?_append_eq_of_proj (tr.append e) (⟨msg⟩ : Network.ExecEntryT)
      (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) none rfl]
  rcases leakKind_next_cases tr hk with ⟨hnext, _⟩ | ⟨ev, msg, _, hnext, _⟩ |
      ⟨ev, msg, pq, hpq, hnext, _⟩
  · rw [hnext] at hi; simp [newIndices] at hi
  · rw [hnext] at hi ⊢; rw [TR.newIndices_append_pair] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · have h0 : (((tr.append (⟨ev⟩ : LeakTREntry)).append (⟨msg⟩ : Network.ExecEntryT)).getEventAt
          PQXDHEvent tr.length) = none := by
        simp only [DY.Trace.getEventAt_eq_1]
        rw [TR.at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          TR.at?_append_eq_of_proj _ _ rfl none rfl]
      simp [h0]
    · rcases List.mem_singleton.mp hi with rfl; simp [h1_none (⟨ev⟩ : LeakTREntry) msg]
  · rw [hnext] at hi ⊢; rw [TR.newIndices_append_pair] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · have h0 : (((tr.append (TR.EvE ev)).append (TR.NetE msg)).getEventAt PQXDHEvent tr.length) =
          some ev := by
        simp only [DY.Trace.getEventAt_eq_1]
        rw [TR.at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          TR.at?_append_self]
      rw [h0]; cases ev <;> simp_all [TR.pqLeakKind, isAliceDone]
    · rcases List.mem_singleton.mp hi with rfl; simp [h1_none (TR.EvE ev) msg]

theorem clean_snoc_leakKind {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {m : Move} {acc : List MachineEvent} {k : HwBytes}
    (hc : Clean interpretation r S who ok g ms acc) (hlk : LeakKind m)
    (hmp' : MatchedPrefix interpretation r S who g (ms ++ [m]) (acc ++ [.leak k])) :
    Clean interpretation r S who ok g (ms ++ [m]) (acc ++ [.leak k]) :=
  ⟨⟨hmp', outcomeFaithful_snoc_neutral hc.1.2 (fun _ hrej => by subst hrej; exact hlk)
      (eventIdx_isAliceDone_of_leakKind (runTraceMoves r ms) hlk)⟩,
    not_readCollision_append_noAccept hc.2
      (fun _ he _ hacc => by rw [List.mem_singleton.mp he] at hacc; cases hacc)
      (fun _ hm' _ _ hcol => by
        rw [List.mem_singleton.mp hm'] at hcol
        cases m <;> first | exact False.elim hlk | exact False.elim hcol)⟩

private theorem someEventOnTraceB_of_appendsOnlyExposure {t t' : ExecTrace}
    (h : TR.AppendsOnlyExposure t t') {P : TREvent → Bool}
    (hP : ∀ ev, TR.IsAnyExposureEv ev → P ev = false) :
    (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) t' P =
      (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) t P := by
  apply Bool.eq_iff_iff.mpr
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
    DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]
  simp only [List.any_eq_true, List.mem_range]
  have hat : ∀ i (hi : i < t.length),
      (t'.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
        (t.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) := fun i hi => by
    simp only [Trace.at?, hi, Nat.lt_of_lt_of_le hi (Trace.length_le t t' h.1), ↓reduceDIte,
      Trace.at_le t t' i hi h.1]
  constructor
  · rintro ⟨i, hi', hpi⟩
    by_cases hi : i < t.length
    · exact ⟨i, hi, hat i hi ▸ hpi⟩
    · rcases hAt : (t'.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with _ | ev
      · rw [hAt] at hpi; cases hpi
      · rw [hAt] at hpi; dsimp only at hpi
        simp only [Trace.at?, hi', ↓reduceDIte] at hAt
        rw [hP ev.ev ((h.2 i hi' (Nat.le_of_not_lt hi)).2 ev hAt)] at hpi; cases hpi
  · rintro ⟨i, hi, hpi⟩
    exact ⟨i, Nat.lt_of_lt_of_le hi (Trace.length_le t t' h.1), (hat i hi).symm ▸ hpi⟩

private theorem pureRecordStateInv_of_appendsOnlyExposure
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {Z : TR.PureTRSlots} {g : Ghost} {ms ms' : List Move} {records : Participant → Option HwBytes}
    (hexp : TR.AppendsOnlyExposure (runTraceMoves r₀ ms) (runTraceMoves r₀ ms'))
    (hinv : TR.PureTRRecordStateInv interpretation r₀ S Z g ms records) :
    TR.PureTRRecordStateInv interpretation r₀ S Z g ms' records := by
  intro p b hpb
  obtain ⟨hp, rec, st, stIdx, rfl, hget, hcurr, hsr, hkeys, hcanon, hks, hnd⟩ := hinv p b hpb
  refine ⟨hp, rec, st, stIdx, rfl, by rwa [TR.getLocalState_fst_of_appendsOnlyExposure hexp],
    by rwa [TR.isCurrentSnapshot_of_appendsOnlyExposure hexp], hsr, fun c hc k' hk' => ?_,
    hcanon, hks, hnd⟩
  obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam⟩ := hkeys c hc k' hk'
  exact ⟨pk, rIdx, srcIdx, skIdx, seed, Trace.EventLoggedAt_le _ _ _ _ hexp.1 hlog,
    by unfold TripleRatchet.skippedKeyUsedB
       rwa [someEventOnTraceB_of_appendsOnlyExposure hexp
         (fun ev hev => by cases ev <;> simp_all [TR.IsAnyExposureEv])],
    by unfold TripleRatchet.receiverKeyUsedB
       rwa [someEventOnTraceB_of_appendsOnlyExposure hexp
         (fun ev hev => by cases ev <;> simp_all [TR.IsAnyExposureEv])], hgam⟩

private theorem single_record_leak_step
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {Z : TR.PureTRSlots} {who : List Participant} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent}
    {records : Participant → Option HwBytes} {k : HwBytes}
    (hmp : MatchedPrefix interpretation r₀ S who g ms acc)
    (hrecInv : TR.PureTRRecordStateInv interpretation r₀ S Z g ms records)
    (he : ∃ p rec, records p = some (recordBytes rec) ∧ KeyInRecord rec k) :
    ∃ m, LeakKind m ∧ MatchedPrefix interpretation r₀ S who g (ms ++ [m]) (acc ++ [.leak k]) ∧
      TR.PureTRRecordStateInv interpretation r₀ S Z g (ms ++ [m]) records ∧
      TR.AppendsOnlyExposure (runTraceMoves r₀ ms) (runTraceMoves r₀ (ms ++ [m])) := by
  obtain ⟨p, rec_env, hpb, hkey_env⟩ := he
  obtain ⟨_, rec, st, stateIdx, heq_bytes, hget, hcurr, hsr, hkeys, _, _, hnd⟩ :=
    hrecInv p (recordBytes rec_env) hpb
  have hkey := TR.keyInRecord_of_recordBytes_eq heq_bytes hkey_env
  have hsr2 := hsr.2
  have hrk_eq : rec.current.rootKey = gamma interpretation S g st.rk := by
    simpa [TR.eraseSkipped, TR.eraseUnmodelled, TR.sessionOf] using congrArg SessionRec.rootKey hsr2
  have hsc_eq : rec.current.senderChain =
      (TR.sessionOf interpretation (gamma interpretation S g) st).senderChain := by
    simpa [TR.eraseSkipped, TR.eraseUnmodelled] using congrArg SessionRec.senderChain hsr2
  have hrc_eq : rec.current.receiverChains.map (fun c => { c with messageKeys := [] }) =
      (TR.sessionOf interpretation (gamma interpretation S g) st).receiverChains := by
    simpa [TR.eraseSkipped, TR.eraseUnmodelled] using congrArg SessionRec.receiverChains hsr2
  have hpq_eq : rec.current.pqRatchetState = gamma interpretation S g st.spqr := by
    simpa [TR.eraseSkipped, TR.eraseUnmodelled, TR.sessionOf] using
      congrArg SessionRec.pqRatchetState hsr2
  have hnocs : ∀ ev ∈ ([MachineEvent.leak k] : List MachineEvent),
      eventKind ev ≠ .recv ∧ eventKind ev ≠ .pt := by
    intro ev hev; rw [List.mem_singleton.mp hev]; simp [eventKind]
  have finish : ∀ (m : Move), LeakKind m →
      MatchedPrefix interpretation r₀ S who g (ms ++ [m]) (acc ++ [.leak k]) →
      TR.AppendsOnlyExposure (runTraceMoves r₀ ms) (runTraceMoves r₀ (ms ++ [m])) →
      ∃ m', LeakKind m' ∧ MatchedPrefix interpretation r₀ S who g (ms ++ [m']) (acc ++ [.leak k]) ∧
        TR.PureTRRecordStateInv interpretation r₀ S Z g (ms ++ [m']) records ∧
        TR.AppendsOnlyExposure (runTraceMoves r₀ ms) (runTraceMoves r₀ (ms ++ [m'])) :=
    fun m hlk hmp' hexp => ⟨m, hlk, hmp', pureRecordStateInv_of_appendsOnlyExposure hexp hrecInv, hexp⟩
  rcases hkey with rfl | ⟨sc, hsc, rfl | ⟨ck, hck, rfl⟩⟩ |
      ⟨rc, hrc, ⟨hne, _⟩ | ⟨ck, hck, rfl⟩ | ⟨mk, hmk, rfl⟩⟩ | rfl
  · exact finish (.exposeKey p stateIdx .rk) trivial
      (TR.matchedPrefix_snoc_env hmp (TR.modelRun_snoc_exposeKey r₀ ms p stateIdx .rk hmp.2.1 hcurr)
        rfl rfl hnocs (by rw [TR.visOf_exposeKey_rk hget]; intro _ hv; rw [List.mem_singleton.mp hv]; rintro ⟨⟩)
        (by rw [TR.visOf_exposeKey_rk hget]; exact .cons ⟨rfl, _, rfl, .inl hrk_eq⟩ .nil))
      (by rw [TR.runTrace_snoc, TR.exposeKey_next_eq]; exact TR.exposeKey_appendsOnlyExposure ..)
  · rw [hsc_eq] at hsc; dsimp only [TR.sessionOf] at hsc; injection hsc with hsc'; subst hsc'
    exact finish (.exposeKey p stateIdx .dhs) trivial
      (TR.matchedPrefix_snoc_env hmp (TR.modelRun_snoc_exposeKey r₀ ms p stateIdx .dhs hmp.2.1 hcurr)
        rfl rfl hnocs (by rw [TR.visOf_exposeKey_dhs hget]; intro _ hv; rw [List.mem_singleton.mp hv]; rintro ⟨⟩)
        (by rw [TR.visOf_exposeKey_dhs hget]; exact .cons ⟨rfl, _, rfl, .inr rfl⟩ .nil))
      (by rw [TR.runTrace_snoc, TR.exposeKey_next_eq]; exact TR.exposeKey_appendsOnlyExposure ..)
  · rw [hsc_eq] at hsc; dsimp only [TR.sessionOf] at hsc; injection hsc with hsc'; subst hsc'
    dsimp only at hck; injection hck with hck'; subst hck'
    exact finish (.exposeKey p stateIdx .cks) trivial
      (TR.matchedPrefix_snoc_env hmp (TR.modelRun_snoc_exposeKey r₀ ms p stateIdx .cks hmp.2.1 hcurr)
        rfl rfl hnocs (by rw [TR.visOf_exposeKey_cks hget]; intro _ hv; rw [List.mem_singleton.mp hv]; rintro ⟨⟩)
        (by rw [TR.visOf_exposeKey_cks hget]; exact .cons ⟨rfl, _, rfl, .inl rfl⟩ .nil))
      (by rw [TR.runTrace_snoc, TR.exposeKey_next_eq]; exact TR.exposeKey_appendsOnlyExposure ..)
  · have hmem : { rc with messageKeys := [] } ∈
        (TR.sessionOf interpretation (gamma interpretation S g) st).receiverChains :=
      hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩
    obtain ⟨_, _, hc₀_eq⟩ := List.mem_map.mp hmem
    exact absurd (congrArg ChainRec.senderRatchetKeyPrivate hc₀_eq).symm hne
  · have hmem : { rc with messageKeys := [] } ∈
        (TR.sessionOf interpretation (gamma interpretation S g) st).receiverChains :=
      hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩
    obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := List.mem_map.mp hmem
    rw [(congrArg ChainRec.chainKey hc₀_eq).symm] at hck; injection hck with hck'; subst hck'
    have hmap_srk : st.recv.map (fun c => TR.serializedKey (gamma interpretation S g c.ratchetKey)) =
        rec.current.receiverChains.map ChainRec.senderRatchetKey := by
      have h1 := congrArg (List.map ChainRec.senderRatchetKey) hrc_eq.symm
      rw [List.map_map] at h1; dsimp only [TR.sessionOf] at h1; rwa [List.map_map] at h1
    have hfind : DY.Libsignal.TripleRatchet.findRecvChain st.recv c₀.ratchetKey = some c₀ :=
      _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.find?_eq_some_of_mem_nodup
        (fun c => TR.serializedKey (gamma interpretation S g c.ratchetKey))
        (hmap_srk ▸ hnd.1) hc₀_mem (·.ratchetKey == c₀.ratchetKey) (beq_self_eq_true _)
        (fun _ hy => by rw [beq_iff_eq.mp hy])
    exact finish (.exposeKey p stateIdx (.ckr c₀.ratchetKey)) trivial
      (TR.matchedPrefix_snoc_env hmp
        (TR.modelRun_snoc_exposeKey r₀ ms p stateIdx (.ckr c₀.ratchetKey) hmp.2.1 hcurr)
        rfl rfl hnocs
        (by rw [TR.visOf_exposeKey_ckr hget hfind]; intro _ hv; rw [List.mem_singleton.mp hv]; rintro ⟨⟩)
        (by rw [TR.visOf_exposeKey_ckr hget hfind]; exact .cons ⟨rfl, _, rfl, .inl rfl⟩ .nil))
      (by rw [TR.runTrace_snoc, TR.exposeKey_next_eq]; exact TR.exposeKey_appendsOnlyExposure ..)
  · obtain ⟨_, _, _, skIdx, _, hlog, _, hru, hgam, _, _⟩ := hkeys rc hrc mk hmk
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog
    exact finish (.exposeSkipped skIdx) trivial
      (TR.matchedPrefix_snoc_env hmp (TR.modelRun_snoc_exposeSkipped r₀ ms skIdx hmp.2.1)
        rfl rfl hnocs
        (by rw [TR.visOf_exposeSkipped hlog hru]; intro _ hv; rw [List.mem_singleton.mp hv]; rintro ⟨⟩)
        (by rw [TR.visOf_exposeSkipped hlog hru]; exact .cons ⟨rfl, _, rfl, .inl hgam.symm⟩ .nil))
      (by rw [TR.runTrace_snoc, TR.exposeSkipped_next_eq]; exact TR.exposeSkipped_appendsOnlyExposure ..)
  · exact finish (.exposeSpqr p stateIdx) trivial
      (TR.matchedPrefix_snoc_env hmp (TR.modelRun_snoc_exposeSpqr r₀ ms p stateIdx hmp.2.1 hcurr)
        rfl rfl hnocs
        (by rw [TR.visOf_exposeSpqr hget]; intro _ hv; rw [List.mem_singleton.mp hv]; rintro ⟨⟩)
        (by rw [TR.visOf_exposeSpqr hget]; exact .cons ⟨rfl, _, rfl, .inl hpq_eq⟩ .nil))
      (by rw [TR.runTrace_snoc, TR.exposeSpqr_next_eq]; exact TR.exposeSpqr_appendsOnlyExposure ..)

private theorem leakable_leaks_step_clean
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {Z : TR.PureTRSlots} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc evs : List MachineEvent} {records : Participant → Option HwBytes}
    {used : Bool} (hne : r₀.alice ≠ r₀.bob) (hc : Clean interpretation r₀ S who ok g ms acc)
    (hrecInv : TR.PureTRRecordStateInv interpretation r₀ S Z g ms records)
    (hevs : ∀ e ∈ evs, ∃ k, LeakableSecret r₀ records used k ∧ e = .leak k)
    (hopk_unused : r₀.withOpk = true → used = false →
      DY.Libsignal.PQXDH.opkUsedB (runTraceMoves r₀ ms) r₀.bob (setupPublic r₀ 8) = false) :
    ∃ ms₁, Clean interpretation r₀ S who ok g ms₁ (acc ++ evs) := by
  induction evs generalizing ms acc with
  | nil => exact ⟨ms, by rw [List.append_nil]; exact hc⟩
  | cons e evs ih =>
    obtain ⟨k, hk, rfl⟩ := hevs e (List.mem_cons_self ..)
    have hstep : ∃ m, LeakKind m ∧ MatchedPrefix interpretation r₀ S who g (ms ++ [m]) (acc ++ [.leak k]) ∧
        TR.PureTRRecordStateInv interpretation r₀ S Z g (ms ++ [m]) records := by
      rcases TR.leakableSecret_cases hk with hs | ⟨p, rec, hp, hkr⟩
      · obtain ⟨m, hm, hmp', hexp'⟩ := TR.setupLeak_step hne hc.1.1 hs hopk_unused
        exact ⟨m, by cases m <;> cases hm <;> trivial, hmp',
          pureRecordStateInv_of_appendsOnlyExposure hexp' hrecInv⟩
      · obtain ⟨m, hlk, hmp', hri, _⟩ := single_record_leak_step hc.1.1 hrecInv ⟨p, rec, hp, hkr⟩
        exact ⟨m, hlk, hmp', hri⟩
    obtain ⟨m, hlk, hmp', hrecInv'⟩ := hstep
    obtain ⟨ms₁, hc₁⟩ := ih (clean_snoc_leakKind hc hlk hmp') hrecInv'
      (fun e' he' => hevs e' (List.mem_cons_of_mem _ he'))
      (fun hw hu => by
        rw [TR.runTrace_snoc,
          opkUsedB_next_of_not_bobStart _ _ _ m (by intros _ _ _ _ _ _ _ _ h; subst h; exact hlk)]
        exact hopk_unused hw hu)
    exact ⟨ms₁, by simpa using hc₁⟩

private def Z_any_pure : TR.PureTRSlots :=
  { canon := fun _ _ => True, recvSim := fun _ _ => True, tok := fun _ => True }

theorem cliLeak_step {interp : ExternInterpretation} {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t : CliTurn} {accepted : List HwBytes} {acc leaks : List MachineEvent}
    (hleaks : ∀ e ∈ leaks, ∃ k, KeyInDirsV1 r t k ∧ e = .leak k)
    (hclean : ∃ g₀ ms₀, Clean interp r S who ok g₀ ms₀ acc)
    (hrel : PureCRel interp r S who ok (t.leakRecords r) t.sent accepted acc)
    (hopk : COpkRelC interp r S who ok (t.opkUsed r) acc) :
    (∃ g₁ ms₁, Clean interp r S who ok g₁ ms₁ (acc ++ leaks)) ∧
    PureCRel interp r S who ok (t.leakRecords r) t.sent accepted (acc ++ leaks) ∧
    COpkRelC interp r S who ok (t.opkUsed r) (acc ++ leaks) := by
  obtain ⟨g₀, ms₀, hc₀⟩ := hclean
  have hleak_kind : ∀ ev ∈ leaks, eventKind ev = .leak := fun ev hev =>
    let ⟨_, _, h⟩ := hleaks ev hev; h ▸ rfl
  have hhead_leak : ∀ ev ∈ leaks.head?, eventKind ev = .leak := by
    intro ev hev; cases leaks with
    | nil => cases hev
    | cons _ _ =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hev
      exact hev ▸ hleak_kind _ (List.mem_cons_self ..)
  have hsent_append : TR.sentBodies (acc ++ leaks) = TR.sentBodies acc := by
    have hnil : TR.sentBodies leaks = [] := by
      unfold TR.sentBodies
      exact List.filterMap_eq_nil_iff.mpr fun ev hev => let ⟨_, _, h⟩ := hleaks ev hev; h ▸ rfl
    rw [TR.sentBodies_append, hnil, List.append_nil]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ms₁, hc₁⟩ := leakable_leaks_step_clean hwf.1 hc₀
      (trRecordStateInv_pureStripPrev (Z := Z_any_pure) (fun _ _ => trivial) (hrel.recs hc₀))
      (leakEvs_pureStripPrev hleaks) (fun hw hu => hopk.apply hw hu hc₀)
    exact ⟨g₀, ms₁, hc₁⟩
  · refine { oooAll := hrel.oooAll
             sendsFit := TR.sendsFit_append hrel.sendsFit
               (fun _ hb => let ⟨_, _, h⟩ := hleaks _ hb; by cases h)
             bka := hrel.bka, bkn := hrel.bkn, clean := fun g ms hc => ?_ }
    obtain ⟨ms_pre, δ, rfl, hpre, hmatch⟩ := matchedPrefix_split_all_leak hwf.1 hc.matched hhead_leak
    have hc_pre := clean_prefix (matchedPrefix_length_eq hpre) hc
    have hB : XplBlock interp r S who g ms_pre δ acc leaks := ⟨hpre, hc.matched.2.1, hmatch⟩
    have hanc' := xpl_movesAnchored_append_right ms_pre δ (setupTrace r) hB.run.2.2.1.2.1
    rw [← xpl_runTrace_eq] at hanc'
    obtain ⟨hexp, hbd⟩ := leak_moves_effect δ (runTraceMoves r ms_pre) leaks
      (xpl_movesFrom_of δ _ (fun m hm => hB.run.2.1 m (List.mem_append_right _ hm)) hanc')
      hB.matched hleak_kind
    rw [← TR.runTrace_append] at hexp hbd
    obtain ⟨hrec, ⟨hs_eq, hns, hacc1, hacc2⟩, ⟨hlen, hlow, hfresh, hnd⟩, hrole⟩ :=
      (hrel.clean g ms_pre hc_pre).1
    refine ⟨⟨fun p b hpb => ?_, ⟨hs_eq.trans hsent_append.symm,
        TR.trNsBound_of_appendsOnlyExposure hexp hns, hbd ▸ hacc1, hbd ▸ hacc2⟩,
      ⟨fun st hst => hlen st (availableStates_of_appendsOnlyExposure hexp hst),
        fun st hst => hlow st (availableStates_of_appendsOnlyExposure hexp hst),
        fun s pk n seed rIdx src i p₀ st₀ c₀ hlog hst hfor =>
          hfresh s pk n seed rIdx src i p₀ st₀ c₀ (skippedKeyStored_of_appendsOnlyExposure hexp hlog)
            ((at?_stEntry_of_appendsOnlyExposure hexp src).symm.trans hst) hfor,
        fun st hst => hnd st (availableStates_of_appendsOnlyExposure hexp hst)⟩,
      roleSnapshots_of_appendsOnlyExposure hexp hrole⟩,
      bks_of_ext (newBobSinfo_of_noNewSt fun j hj => by
          rw [at?_stEntry_of_appendsOnlyExposure hexp j]; exact (XplSteps.xnone_of_ge hj).1)
        (bks_rec_of_eq rfl) (hrel.bks hc_pre)⟩
    obtain ⟨hmem, hne, hc_r⟩ := hrec p b hpb
    refine ⟨hmem, hne, pureCRecRelH_mono (fun _ hr => ?_) hc_r⟩
    rcases hr with hr | ⟨hpa, sess, sc, rem, items, kpk, st, sIdx, ekIdx, ctIdx, ek, ct,
        h1, h2, h3, hget, hcur, h6, h7, hek, hct, rest⟩
    · exact Or.inl (pureRecordStateInv_of_appendsOnlyExposure hexp hr)
    · exact Or.inr ⟨hpa, sess, sc, rem, items, kpk, st, sIdx, ekIdx, ctIdx, ek, ct, h1, h2, h3,
        by rwa [TR.getLocalState_fst_of_appendsOnlyExposure hexp],
        by rwa [TR.isCurrentSnapshot_of_appendsOnlyExposure hexp], h6, h7,
        getMessageSentAt_of_le hexp.1 hek, getMessageSentAt_of_le hexp.1 hct, rest⟩
  · intro hw hu g ms hclo
    obtain ⟨ms_pre, δ, rfl, hpre, hmatch⟩ := matchedPrefix_split_all_leak hwf.1 hclo.matched hhead_leak
    rw [opkUsedB_xplBlock_eq r.bob (setupPublic r 8) ⟨hpre, hclo.matched.2.1, hmatch⟩
      (Or.inl fun ev hev => by rw [hleak_kind ev hev]; decide)]
    exact hopk hw hu g ms_pre (clean_prefix (matchedPrefix_length_eq hpre) hclo)

end

end

end Symbolic.Swarm.CREF.CliPure
