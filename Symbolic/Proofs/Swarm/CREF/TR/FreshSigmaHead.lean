/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil

/-!
# Prefix Faithfulness Under Fresh Ghost Updates

Proves `matchedPrefix_updateFreshAt`: updating the ghost randomness table `g.σ` at any timestamp
at least `(runTraceMoves r₀ ms).length` preserves `MatchedPrefix`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR.FreshSigma

open DY.Libsignal.PQXDH (guardTrace registerIdentity)

cref_open
open Symbolic.Swarm.CREF.TR
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)

section HeadStamps
variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}

private theorem visStampsLt_singleton {v : VisEntry} {t : DY.Bytes} (hl : layoutKeys v.layout = [])
    (ht : v.terms = [t]) (hst : StampsLt i S g ts t) : VisStampsLt i S g ts v :=
  visStampsLt_of_terms hl fun _ hx => by rw [ht, List.mem_singleton] at hx; exact hx ▸ hst

private theorem at?_of_getEventAt {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {idx : Nat} {ev : Ev} (h : tr.getEventAt Ev idx = some ev) :
    (tr.at? idx : Option (ProtocolEvent.ExecEntryT Ev)) = some ⟨ev⟩ := by
  simp only [DY.Trace.getEventAt_eq_1] at h
  rcases he : (tr.at? idx : Option (ProtocolEvent.ExecEntryT Ev)) with _ | ⟨ev'⟩
  · rw [he] at h; cases h
  · rw [he] at h; cases h; rfl

theorem stampsLt_of_mem_newRandoms {tr tr' : ExecTrace} (hlen : tr'.length ≤ ts) {p : DY.Bytes × Nat}
    (hp : p ∈ newRandoms tr tr') : StampsLt i S g ts p.1 := by
  obtain ⟨idx, hidx, hmap⟩ := List.mem_filterMap.mp hp
  simp only [newIndices, List.mem_range'_1] at hidx
  obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp hmap
  exact stampsLt_rand_of_lt i S g e.length (by omega)

theorem visStampsLt_of_mem_aliceDraws (done : Option Nat) :
    ∀ (L : List DY.Bytes), (∀ t ∈ L, StampsLt i S g ts t) →
      ∀ {v : VisEntry}, v ∈ aliceDraws done L → VisStampsLt i S g ts v
  | [], _, _, hv => by simp [aliceDraws] at hv
  | [ek], hL, _, hv => by
    rcases List.mem_singleton.mp hv with rfl
    exact visStampsLt_singleton rfl rfl (hL ek (by simp))
  | ek :: entropy :: rest, hL, _, hv => by
    simp only [aliceDraws, List.cons_append, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact visStampsLt_singleton rfl rfl (hL ek (by simp))
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact visStampsLt_singleton rfl rfl (hL entropy (by simp))
    · obtain ⟨dhsA, hdhsA, rfl⟩ := List.mem_map.mp hv
      exact visStampsLt_singleton rfl rfl
        (hL dhsA (List.mem_cons_of_mem ek (List.mem_cons_of_mem entropy (List.mem_of_mem_take hdhsA))))

theorem visStampsLt_of_mem_encDraws :
    ∀ (L : List (DY.Bytes × Nat)), (∀ p ∈ L, StampsLt i S g ts p.1) →
      ∀ {v : VisEntry}, v ∈ encDraws L → VisStampsLt i S g ts v
  | [], _, _, hv => by simp [encDraws] at hv
  | (m, sz) :: _, hL, _, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact visStampsLt_singleton rfl rfl (hL (m, sz) (by simp))
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      exact visStampsLt_singleton rfl rfl (hL r (List.mem_cons_of_mem _ (List.mem_filter.mp hr).1))

theorem stampsLt_of_receivedPlaintext {tr tr' T : ExecTrace} (hle : tr' ≤ T)
    (htr : TraceEntriesLt i S g ts T) {m : DY.Bytes} (h : receivedPlaintext tr tr' = some m) :
    StampsLt i S g ts m := by
  obtain ⟨idx, _, hfind⟩ := List.exists_of_findSome?_eq_some h
  split at hfind
  · next hev =>
    cases hfind
    have hatT := DY.Trace.at?_le (EntryT := TREntry) tr' T idx hle
    rw [at?_of_getEventAt hev] at hatT
    exact traceEntriesLt_at?_tr htr hatT
  · cases hfind

theorem stampsLt_of_mem_sessionBaseKeys {tr T : ExecTrace} (hle : tr ≤ T)
    (htr : TraceEntriesLt i S g ts T) {stateIdx : Nat} {ek : DY.Bytes}
    (hek : ek ∈ sessionBaseKeys tr stateIdx) : StampsLt i S g ts ek := by
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt sessionHandshakeEvents at hek
  split at hek
  · obtain ⟨_, hev_mem, hfind⟩ := List.mem_filterMap.mp hek
    obtain ⟨_, _, hget⟩ := List.mem_filterMap.mp hev_mem
    split at hfind <;> try cases hfind
    split at hget <;> try cases hget
    next evIdx _ =>
    split at hget <;> try cases hget
    have hatT := DY.Trace.at?_le (EntryT := PQEvEntry) tr T evIdx hle
    rw [at?_of_getEventAt hget] at hatT
    exact traceEntriesLt_at?_pqev htr hatT
  · cases hek

theorem stampsLt_of_mem_bobDoneBaseKeys {tr T : ExecTrace} (hle : tr ≤ T)
    (htr : TraceEntriesLt i S g ts T) {ek : DY.Bytes} (hek : ek ∈ bobDoneBaseKeys tr) :
    StampsLt i S g ts ek := by
  obtain ⟨idx, _, hfind⟩ := List.mem_filterMap.mp hek
  split at hfind
  · next hev =>
    cases hfind
    have hatT := DY.Trace.at?_le (EntryT := PQEvEntry) tr T idx hle
    rw [at?_of_getEventAt hev] at hatT
    exact traceEntriesLt_at?_pqev htr hatT
  · cases hfind

theorem visOf_visStampsLt (m : Move) (tr : ExecTrace) (hs : OpkNetOK tr) {T : ExecTrace}
    (hle : m.next tr ≤ T) (hlen : T.length ≤ ts) (htr : TraceEntriesLt i S g ts T)
    {v : VisEntry} (hv : v ∈ m.vis tr) : VisStampsLt i S g ts v := by
  have hlen' : (m.next tr).length ≤ ts := Nat.le_trans (DY.Trace.length_le _ _ hle) hlen
  have hvk : VisKnown T v := (move_known m hs hv).mono hle
  have hobsT : (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) →
      ∀ t ∈ v.terms, StampsLt i S g ts t := fun hk t ht => traceEntriesLt_knows htr (hvk hk t ht)
  have hobs : (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) → layoutKeys v.layout = [] →
      VisStampsLt i S g ts v := fun hk hl => visStampsLt_of_terms hl (hobsT hk)
  have hdecVis : ∀ {stH msgIdx wrapped},
      v ∈ decVis tr (m.next tr) stH msgIdx wrapped → VisStampsLt i S g ts v :=
    fun {stH msgIdx wrapped} hv => by
    unfold decVis at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · rcases hm : tr.getMessageSentAt msgIdx with _ | _
        · rw [hm] at hv; cases hv
        · rw [hm] at hv; rcases List.mem_singleton.mp hv with rfl
          refine ⟨hobsT (.inr (.inl rfl)), ?_⟩
          cases wrapped
          · intro _ ht; cases ht
          · exact fun _ hek => stampsLt_of_mem_sessionBaseKeys
              (DY.Trace.le_trans _ _ _ (Move.le_next _ tr) hle) htr hek
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
        exact visStampsLt_singleton rfl rfl (stampsLt_of_mem_newRandoms hlen' hr)
    · rcases hp : receivedPlaintext tr (m.next tr) with _ | _
      · rw [hp] at hv; cases hv
      · rw [hp] at hv; rcases List.mem_singleton.mp hv with rfl
        exact visStampsLt_singleton rfl rfl (stampsLt_of_receivedPlaintext hle htr hp)
  unfold Move.vis at hv
  rcases List.mem_append.mp hv with hv | hv
  · cases m with
    | aliceStart _ _ _ _ _ _ =>
      rcases List.mem_cons.mp (List.mem_of_mem_take hv) with rfl | hv'
      · exact hobs (.inr (.inl rfl)) rfl
      · exact visStampsLt_of_mem_aliceDraws _ _
          (fun _ ht => let ⟨_, hp, hq⟩ := List.mem_map.mp ht; hq ▸ stampsLt_of_mem_newRandoms hlen' hp) hv'
    | bobStart _ _ _ _ _ _ _ _ =>
      rcases List.mem_cons.mp (List.mem_of_mem_take hv) with rfl | hv'
      · exact hobs (.inr (.inl rfl)) rfl
      · rcases List.mem_append.mp hv' with hv' | hv'
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv'
          exact visStampsLt_singleton rfl rfl (stampsLt_of_mem_newRandoms hlen' hr)
        · rcases hp : receivedPlaintext tr _ with _ | _
          · rw [hp] at hv'; cases hv'
          · rw [hp] at hv'; rcases List.mem_singleton.mp hv' with rfl
            exact visStampsLt_singleton rfl rfl (stampsLt_of_receivedPlaintext hle htr hp)
    | encrypt _ _ _ _ _ =>
      rcases List.mem_append.mp hv with hv | hv
      · exact visStampsLt_of_mem_encDraws _ (fun _ hp => stampsLt_of_mem_newRandoms hlen' hp) hv
      · simp only [↓reduceIte] at hv; unfold encSend at hv
        split at hv
        · split at hv <;> (rcases List.mem_singleton.mp hv with rfl; exact hobs (.inl rfl) rfl)
        · cases hv
    | encryptAbort _ _ | encryptFail _ _ _ =>
      rcases List.mem_append.mp hv with hv | hv
      · exact visStampsLt_of_mem_encDraws _ (fun _ hp => stampsLt_of_mem_newRandoms hlen' hp) hv
      · simp at hv
    | decrypt _ _ _ _ _ _ | decryptSkipped _ _ _ _ _ _ _ => exact hdecVis hv
    | reject _ =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact visStampsLt_of_terms rfl fun _ ht => by cases ht
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
        exact visStampsLt_of_terms rfl fun _ ht => by cases ht
    | setup _ _ _ | compromiseIK _ _ | compromiseSPK _ _ | compromisePQSPK _ _
    | compromiseOPK _ _ | exposeKey _ _ _ | exposeSpqr _ _ | exposeSkipped _
    | attackerSend _ | brkDH | brkKEM => cases hv
  · rcases List.mem_append.mp hv with hv | hv <;>
    · obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp hv
      first | unfold pqExposureAt at hj | unfold trExposureAt at hj
      split at hj <;> (try cases hj) <;> exact hobs (.inr (.inr rfl)) rfl

theorem runMoves_visStampsLt :
    ∀ (L : List Move) (tr : ExecTrace), OpkNetOK tr → (runMoves L tr).1.length ≤ ts →
      TraceEntriesLt i S g ts (runMoves L tr).1 → ∀ v ∈ (runMoves L tr).2, VisStampsLt i S g ts v
  | [], _, _, _, _, _, hv => by cases hv
  | m :: ms, tr, hs, hlen, htr, v, hv =>
    (List.mem_append.mp hv).elim (visOf_visStampsLt m tr hs (runMoves_le ms (m.next tr)) hlen htr)
      (runMoves_visStampsLt ms (m.next tr) (hs.next m) hlen htr v)

end HeadStamps

theorem setupTrace_length_pos (r : ProtocolSetup) : 0 < (setupTrace r).length := by
  change 0 < ((setupAct r.alice r.bob r.withOpk).run DY.Trace.nil).2.val.length
  unfold setupAct; rw [run_bind_snd]
  have ha := runs_registerIdentity_a r.alice; rw [ha.1, ha.2]; dsimp only
  have hle := DY.Trace.length_le _ _ ((do
    let hB ← registerIdentity r.bob
    let _ ← DY.Libsignal.PQXDH.genSignedPrekey r.bob hB
    let _ ← DY.Libsignal.PQXDH.genPQPrekey r.bob hB
    if r.withOpk then do let _ ← DY.Libsignal.PQXDH.genOneTimePrekey r.bob; pure () else pure ()).run
      (setupTr1 r.alice)).2.property
  exact Nat.lt_of_lt_of_le
    (by simp only [setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]; omega)
    hle

theorem stampsLt_setupPublic {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {r₀ : ProtocolSetup} {ms : List Move} {ts : Nat} (hts : (runTraceMoves r₀ ms).length ≤ ts)
    (htr : TraceEntriesLt i S g ts (runTraceMoves r₀ ms)) (k : Nat) :
    StampsLt i S g ts (setupPublic r₀ k) := by
  have hle := Nat.le_trans (DY.Trace.length_le _ _ (setupTrace_le_runTrace r₀ ms)) hts
  have hpos := setupTrace_length_pos r₀
  unfold setupPublic; rcases hget : (setupSent r₀)[k]? with _ | t
  · exact stampsLt_rand_of_lt i S g 0 (by omega)
  · exact traceEntriesLt_knows htr (setupSent_known (List.mem_of_getElem? hget))

theorem alice_ne_bob_of_modelRun {r : ProtocolSetup} {ms : List Move}
    (hmr : ModelRun r ms) : r.alice ≠ r.bob := by
  intro hEq
  have hreg : (!DY.Libsignal.PQXDH.isRegisteredB (setupTr1 r.alice) r.alice) = false := by
    have hbeq : (r.alice == r.alice) = true := beq_self_eq_true r.alice
    have hlen : (setupTr1 r.alice).length = 5 := by
      simp only [setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]
    have hrng : List.range 5 = [0, 1, 2, 3, 4] := rfl
    unfold DY.Libsignal.PQXDH.isRegisteredB
    rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hlen, hrng]
    simp only [List.any_cons, List.any_nil, Bool.or_false, setupTr1_at?_ev_0, setupTr1_at?_ev_1,
      setupTr1_at?_ev_2, setupTr1_at?_ev_3, setupTr1_at?_ev_4, hbeq]; rfl
  have hst : setupTrace r = setupTr1 r.alice := by
    change ((setupAct r.alice r.bob r.withOpk).run DY.Trace.nil).2.val = setupTr1 r.alice
    rw [← hEq]; unfold setupAct; rw [run_bind_snd]
    have ha := runs_registerIdentity_a r.alice; rw [ha.1, ha.2]; dsimp only
    rw [run_bind_snd]; unfold registerIdentity; rw [run_bind_fst, run_bind_snd]
    unfold guardTrace; simp only [Traceful.run_mk, hreg, Bool.false_eq_true, ↓reduceIte]
  have hlen := hmr.1
  have h1 : (setupRandoms r).length = 1 := by unfold setupRandoms; rw [hst, newRandoms_setupTr1]; rfl
  rw [h1] at hlen; cases hOpk : r.withOpk <;> rw [hOpk] at hlen <;> exact absurd hlen (by decide)

theorem preKeyRepresentations_updateFreshAt_of_traceEntriesLt {i : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {b : DY.Libsignal.HwBytes} {x : PreKeyRep} (hx : x ∈ preKeyRepresentations i r₀ S g ms b)
    {ts : Nat} (htr : TraceEntriesLt i S g ts (runTraceMoves r₀ ms)) (n : Nat)
    (m : DY.Libsignal.HwBytes) :
    x ∈ preKeyRepresentations i r₀ S { g with σ := updateFreshAt g.σ ts n m } ms b := by
  have hg : ∀ {t}, StampsLt i S g ts t →
      gamma i S { g with σ := updateFreshAt g.σ ts n m } t = gamma i S g t :=
    fun ht => gamma_updateFreshAt_of_stampsLt i S g ts n m _ ht
  have hek_lt := traceEntriesLt_knows htr hx.1
  have hct_lt := traceEntriesLt_knows htr hx.2.1
  have hmsg_lt := traceEntriesLt_knows htr hx.2.2.1
  refine ⟨hx.1, hx.2.1, hx.2.2.1,
    (preKeyRecvMatches_updateFreshAt_of_visStampsLt i r₀ S g ts n m b
      [x.ek, x.ct, x.msg] fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> assumption).mpr
      hx.2.2.2.1, ?_⟩
  obtain ⟨p, hpw, msg, hparse, hw, hmac, hspqr, hct, hrk, hpq, hcnt, hver⟩ := hx.2.2.2.2
  obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt', hpq_lt⟩ := stampsLt_parseTrSignalMsg hmsg_lt hparse
  exact ⟨p, hpw, msg, hparse, by rwa [hg hw_lt], by rwa [hg hm_lt], hspqr,
    by rwa [hg hct_lt'], by rwa [hg hrk_lt], by rwa [hg hpq_lt], hcnt, hver⟩

private theorem recvRepresentations_updateFreshAt {i : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {b : DY.Libsignal.HwBytes} {t : DY.Bytes} (ht : t ∈ recvRepresentations i r₀ S g ms b)
    {ts : Nat} (htr : TraceEntriesLt i S g ts (runTraceMoves r₀ ms)) (n : Nat)
    (m : DY.Libsignal.HwBytes) :
    t ∈ recvRepresentations i r₀ S { g with σ := updateFreshAt g.σ ts n m } ms b := by
  have hg : ∀ {u}, StampsLt i S g ts u →
      gamma i S { g with σ := updateFreshAt g.σ ts n m } u = gamma i S g u :=
    fun hu => gamma_updateFreshAt_of_stampsLt i S g ts n m _ hu
  have ht_lt := traceEntriesLt_knows htr ht.1
  refine ⟨ht.1, by rw [hg ht_lt]; exact ht.2.1, ht.2.2.1, fun msg hparse => ?_⟩
  obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ := stampsLt_parseTrSignalMsg ht_lt hparse
  have hmsg := ht.2.2.2 msg hparse
  exact ⟨by rw [hg hw_lt]; exact hmsg.1, by rw [hg hm_lt]; exact hmsg.2.1, hmsg.2.2.1, fun sm hsm =>
    have hsm' := hmsg.2.2.2 sm hsm
    ⟨by rw [hg hct_lt]; exact hsm'.1, by rw [hg hrk_lt]; exact hsm'.2.1,
     by rw [hg hpq_lt]; exact hsm'.2.2.1, hsm'.2.2.2⟩⟩

private theorem runTrace_take_le (r₀ : ProtocolSetup) (ms : List Move) (idx : Nat) :
    runTraceMoves r₀ (ms.take idx) ≤ runTraceMoves r₀ ms := by
  have happ : ∀ (L₁ L₂ : List Move) (tr : ExecTrace),
      (runMoves (L₁ ++ L₂) tr).1 = (runMoves L₂ (runMoves L₁ tr).1).1 := by
    intro L₁; induction L₁ with
    | nil => intro _ _; rfl
    | cons _ _ ih => intro L₂ tr; simp only [List.cons_append, runMoves]; exact ih L₂ _
  conv => rhs; rw [← List.take_append_drop idx ms]
  unfold runTraceMoves; simp only [runMoves]; rw [happ]; exact runMoves_le (ms.drop idx) _

/-- Updating `g.σ` at a timestamp `ts ≥ (runTraceMoves r₀ ms).length` preserves `MatchedPrefix`. -/
theorem matchedPrefix_updateFreshAt {i : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {τ : List MachineEvent} (hmp : MatchedPrefix i r₀ S who g ms τ) {ts : Nat}
    (hts : (runTraceMoves r₀ ms).length ≤ ts) (n : Nat) (m : DY.Libsignal.HwBytes) :
    MatchedPrefix i r₀ S who { g with σ := updateFreshAt g.σ ts n m } ms τ := by
  have htr := traceEntriesLt_of_reachable i S g ts hmp.2.1.2.2.1.1 hts
  have hsetup_le := Nat.le_trans (DY.Trace.length_le _ _ (setupTrace_le_runTrace r₀ ms)) hts
  have _ := alice_ne_bob_of_modelRun hmp.2.1
  refine ⟨⟨fun p hp => ?_, fun t ht => ?_, hmp.1.2.2⟩, hmp.2.1, hmp.2.2.1, ?_, ?_, ?_⟩
  · obtain ⟨k, hk, hp_eq⟩ := List.mem_filterMap.mp hp
    simp only [newIndices, DY.Trace.length_eq_1, Nat.sub_zero, List.mem_range'_1, Nat.zero_add,
      Option.map_eq_some_iff] at hk hp_eq
    obtain ⟨w, _, rfl⟩ := hp_eq
    have hne : ¬(k = ts ∧ w.length = n) := by omega
    simp only [updateFreshAt, hne, ↓reduceIte]; exact hmp.1.1 _ hp
  · have hsp : ∀ k, gamma i S { g with σ := updateFreshAt g.σ ts n m } (setupPublic r₀ k) =
        gamma i S g (setupPublic r₀ k) := fun k =>
      gamma_updateFreshAt_of_stampsLt i S g ts n m _ (stampsLt_setupPublic hts htr k)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (hsp 5).symm ▸ hmp.1.2.1 r₀.spkSigTerm (by simp)
    · exact (hsp 6).symm ▸ hmp.1.2.1 r₀.pqpkPubTerm (by simp)
    · exact (hsp 7).symm ▸ hmp.1.2.1 r₀.pqpkSigTerm (by simp)
  · intro idx mv promote b p hmi hpp hcs hpw
    rw [hmp.2.2.2.1 idx mv promote b p hmi hpp hcs hpw]
    exact exists_congr fun ek => and_congr_right fun hek => by
      rw [gamma_updateFreshAt_of_stampsLt i S g ts n m ek
        (stampsLt_of_mem_bobDoneBaseKeys (runTrace_take_le r₀ ms idx) htr hek)]
  · intro ev hev hkind
    have h := hmp.2.2.2.2.1 ev hev hkind; revert h; split <;> intro h
    · exact recvRepresentations_updateFreshAt h htr n m
    · exact fun p hp => recvRepresentations_updateFreshAt (h p hp) htr n m
    · exact preKeyRepresentations_updateFreshAt_of_traceEntriesLt h htr n m
    · trivial
  · have hfor : ∀ {es vs}, List.Forall₂ (EventMatchesEntry i r₀ S g) es vs →
        (∀ v ∈ vs, VisStampsLt i S g ts v) →
        List.Forall₂ (EventMatchesEntry i r₀ S { g with σ := updateFreshAt g.σ ts n m }) es vs := by
      intro es vs h; induction h with
      | nil => intro _; exact .nil
      | cons h0 _ ih =>
        intro hvs
        exact .cons
          ((eventMatchesEntry_updateFreshAt_of_visStampsLt i r₀ S g ts n m _ _ (hvs _ (by simp))).mpr h0)
          (ih fun v hv => hvs v (List.mem_cons_of_mem _ hv))
    exact hfor hmp.2.2.2.2.2 (runMoves_visStampsLt (r₀.setupMove :: ms) DY.Trace.nil opkNetOK_nil hts htr)

end Symbolic.Swarm.CREF.TR.FreshSigma
