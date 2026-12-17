/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvSend -- proof-setup: allow-public-import
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.Cli.World.HeldRecPure
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.SendWire.ModelSteps
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import VCVio.Prelude.Core

/-!
# Whisper `SendWire` Block Shape, Quietness, and Encrypt Matching

Proves single-session `PureCRecRelH` reduction, failed-block quietness, `CHist` preservation
across encrypt blocks, and return-block visible-event matching (`snd_encrypt_vis_match`).
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

section

cref_open
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed.Refinement.Cli (CliCall CoinSplit CallsMatchSchedules cliEntryEvents cliExitEvents bundleBlob)

theorem callStarts_eq_nil_of_no_recv_pt {evs : List MachineEvent}
    (h : ∀ e ∈ evs, eventKind e ≠ .recv ∧ eventKind e ≠ .pt) :
    callStarts evs = [] := by
  unfold callStarts
  rw [List.filter_eq_nil_iff]
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  cases hk : eventKind e <;> simp_all

@[simp] theorem callStarts_map_rng (pieces : List HwBytes) : callStarts (pieces.map MachineEvent.rng) = [] :=
  callStarts_eq_nil_of_no_recv_pt fun e he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; simp [eventKind]

theorem coinSplit_callStarts_eq {τ τhw : List MachineEvent} (h : CoinSplit τ τhw) :
    callStarts τhw = callStarts τ := by
  induction h with
  | nil => rfl
  | keep _ _ ih =>
    unfold callStarts at ih ⊢
    rw [List.filter_cons, List.filter_cons, ih]
  | split _ _ _ ih =>
    rw [callStarts_append, callStarts_map_rng, List.nil_append, ih]
    unfold callStarts
    simp [eventKind]

theorem coinSplit_callStarts_length_eq {τ τhw : List MachineEvent} (h : CoinSplit τ τhw) :
    (callStarts τhw).length = (callStarts τ).length :=
  congrArg List.length (coinSplit_callStarts_eq h)

/-- Input event of a `CliCall` (the unique `recv` or `pt` event at entry). -/
@[expose] def cliInputEvent (c : CliCall) : MachineEvent :=
  match c.cmd with
  | .keygen _ _ => .recv c.stdin
  | .init _ _ =>
    .recv (((DY.Libsignal.Composed.Refinement.Cli.parseBundleFiles
      (CryptoVerification.SignalSession.filesOf c.bundle)).map bundleBlob).getD [])
  | .send _ => .pt c.stdin
  | .recv _ => .recv c.stdin

theorem cliEntryEvents_eq (c : CliCall) : cliEntryEvents c = [cliInputEvent c, .rng c.coins] := by
  unfold cliEntryEvents cliInputEvent
  cases c.cmd <;> rfl

end

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet (TREvent TRState)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed.Refinement.Cli (CliCall CoinSplit cliEntryEvents)

namespace PureXplQuiet

open TripleRatchet (TREvent TRState)
open PQXDH (PQXDHEvent)

abbrev QStE := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev QTrE := ProtocolEvent.ExecEntryT TREvent
abbrev QPqE := ProtocolEvent.ExecEntryT PQXDHEvent
abbrev QCE := ProtocolEvent.ExecEntryT ComposedEvent

/-- `tr'` extends `tr` by entries that are no state, PQXDH, TR or composed event. -/
@[expose] def QuietExt (tr tr' : ExecTrace) : Prop :=
  tr ≤ tr' ∧ ∀ i, tr.length ≤ i → i < tr'.length →
    (tr'.at? i : Option QStE) = none ∧
      Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.NonSessionPQAt tr' i ∧
      (tr'.at? i : Option QTrE) = none ∧ (tr'.at? i : Option QCE) = none

private theorem toAppendsOnlyExposure {tr tr' : ExecTrace} (h : QuietExt tr tr') :
    TR.AppendsOnlyExposure tr tr' :=
  ⟨h.1, fun i hi hge => by
    obtain ⟨hst, _, htr, _⟩ := h.2 i hge hi
    simp only [Trace.at?, hi, ↓reduceDIte] at hst htr
    exact ⟨hst, fun ev hev => by rw [htr] at hev; cases hev⟩⟩

theorem quietExt_len {tr tr' : ExecTrace} (h : QuietExt tr tr') : tr.length ≤ tr'.length :=
  Trace.length_le tr tr' h.1

theorem quietExt_at?_lt {EntryT : Type} [TraceEntryHas EntryT ExecTrace.Entry] {tr tr' : ExecTrace}
    (h : QuietExt tr tr') {j : Nat} (hj : j < tr.length) :
    (tr'.at? j : Option EntryT) = tr.at? j := by
  have hj' : j < tr'.length := Nat.lt_of_lt_of_le hj (quietExt_len h)
  simp only [Trace.at?, hj, hj', dite_true, Trace.at_le tr tr' j hj h.1]

theorem at?_none_of_ge {EntryT : Type} [TraceEntryHas EntryT ExecTrace.Entry]
    {tr : ExecTrace} {j : Nat} (hj : tr.length ≤ j) : (tr.at? j : Option EntryT) = none := by
  simp only [Trace.at?, show ¬ j < tr.length by omega, dite_false]

theorem quietExt_refl (tr : ExecTrace) : QuietExt tr tr :=
  ⟨Trace.le_refl tr, fun _ h1 h2 => absurd h2 (by omega)⟩

theorem quietExt_trans {tr₁ tr₂ tr₃ : ExecTrace} (h₁ : QuietExt tr₁ tr₂) (h₂ : QuietExt tr₂ tr₃) :
    QuietExt tr₁ tr₃ := by
  refine ⟨Trace.le_trans _ _ _ h₁.1 h₂.1, fun i hi1 hi3 => ?_⟩
  by_cases hi2 : i < tr₂.length
  · obtain ⟨a, b, c, d⟩ := h₁.2 i hi1 hi2
    exact ⟨(quietExt_at?_lt h₂ hi2).trans a,
      Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.nonSessionPQAt_le h₂.1 hi2 b,
      (quietExt_at?_lt h₂ hi2).trans c, (quietExt_at?_lt h₂ hi2).trans d⟩
  · exact h₂.2 i (by omega) hi3

theorem quietExt_of_noSessionEffect {tr : ExecTrace} {m : Move} (h : NoSessionEffect tr m) :
    QuietExt tr (m.next tr) :=
  ⟨((Move.act m).run tr).2.property, fun i hi1 hi2 =>
    h i (by simp only [newIndices, List.mem_range'_1]; omega)⟩

theorem quietExt_of_movesFrom :
    ∀ (tr : ExecTrace) (δ : List Move), MovesFrom (fun tr m => NoSessionEffect tr m) tr δ →
      QuietExt tr (runMoves δ tr).1
  | tr, [], _ => by simpa [runMoves] using quietExt_refl tr
  | tr, m :: δ, ⟨h, hδ⟩ =>
    quietExt_trans (quietExt_of_noSessionEffect h) (quietExt_of_movesFrom (m.next tr) δ hδ)

private theorem quietExt_at?_eq {EntryT : Type} [TraceEntryHas EntryT ExecTrace.Entry]
    {tr tr' : ExecTrace} (h : QuietExt tr tr')
    (hnone : ∀ j, tr.length ≤ j → j < tr'.length → (tr'.at? j : Option EntryT) = none) (j : Nat) :
    (tr'.at? j : Option EntryT) = tr.at? j := by
  by_cases hj : j < tr.length
  · exact quietExt_at?_lt h hj
  · rw [at?_none_of_ge (by omega : tr.length ≤ j)]
    by_cases hj' : j < tr'.length
    · exact hnone j (by omega) hj'
    · exact at?_none_of_ge (by omega)

theorem quietExt_st {tr tr' : ExecTrace} (h : QuietExt tr tr') (j : Nat) :
    (tr'.at? j : Option QStE) = tr.at? j :=
  quietExt_at?_eq h (fun i h1 h2 => (h.2 i h1 h2).1) j

theorem quietExt_tr {tr tr' : ExecTrace} (h : QuietExt tr tr') (j : Nat) :
    (tr'.at? j : Option QTrE) = tr.at? j :=
  quietExt_at?_eq h (fun i h1 h2 => (h.2 i h1 h2).2.2.1) j

theorem q_run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).1
      | none => none := by
  rw [Traceful.run_bind]
  rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

theorem q_getGlobalState_fst (stateIdx : Nat) (tr : ExecTrace) :
    ((PersistentGlobalState.getGlobalState stateIdx :
      Traceful (PersistentLocalState.LocalState TRState)).run tr).1 =
      (tr.at? stateIdx : Option QStE).map (·.st) := by
  simp only [DY.PersistentGlobalState.getGlobalState_eq_1, DY.getEntry_eq_1]
  rw [q_run_bind_fst]; simp only [Traceful.run_mk, Traceful.run_pure]
  rcases (tr.at? stateIdx : Option QStE) with _ | e <;> rfl

theorem quiet_getLocalState {tr tr' : ExecTrace} (h : QuietExt tr tr') (p : Participant)
    (stateIdx : Nat) :
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr').1 =
      ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 :=
  TR.getLocalState_fst_of_appendsOnlyExposure (toAppendsOnlyExposure h) p stateIdx

theorem q_all_congr_mem {l : List Nat} {f g : Nat → Bool} (h : ∀ j ∈ l, f j = g j) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem a hj))]

theorem q_any_congr_mem {l : List Nat} {f g : Nat → Bool} (h : ∀ j ∈ l, f j = g j) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem a hj))]

theorem quiet_isCurrentSnapshot {tr tr' : ExecTrace} (h : QuietExt tr tr') (stateIdx : Nat) :
    TripleRatchet.isCurrentSnapshot tr' stateIdx = TripleRatchet.isCurrentSnapshot tr stateIdx :=
  TR.isCurrentSnapshot_of_appendsOnlyExposure (toAppendsOnlyExposure h) stateIdx

theorem quiet_someEventOnTraceB {tr tr' : ExecTrace} (h : QuietExt tr tr') (P : TREvent → Bool) :
    (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) tr' P =
      (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) tr P := by
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
    DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]
  simp only [quietExt_tr h]
  have hlen := quietExt_len h
  rw [show tr'.length = tr.length + (tr'.length - tr.length) by omega, List.range_add,
    List.any_append, List.any_map,
    q_any_congr_mem (l := List.range (tr'.length - tr.length)) (g := fun _ => false)
      (fun j _ => by
        simp only [Function.comp_apply]
        rw [at?_none_of_ge (by omega : tr.length ≤ tr.length + j)])]
  simp

theorem quiet_eventLoggedAt {tr tr' : ExecTrace} (h : QuietExt tr tr') (ev : TREvent) (i : Nat) :
    tr'.EventLoggedAt ev i ↔ tr.EventLoggedAt ev i := by
  simp only [DY.Trace.EventLoggedAt_eq_1]; rw [quietExt_tr h]

theorem quiet_getMessageSentAt {tr tr' : ExecTrace} (h : QuietExt tr tr') {i : Nat} {x : DY.Bytes}
    (hi : tr.getMessageSentAt i = some x) : tr'.getMessageSentAt i = some x :=
  getMessageSentAt_of_le h.1 hi

theorem quiet_bobDoneBaseKeys {tr tr' : ExecTrace} (h : QuietExt tr tr') :
    bobDoneBaseKeys tr' = bobDoneBaseKeys tr :=
  Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.bobDoneBaseKeys_eq_of_nonSessionPQExt h.1
    fun i h1 h2 => (h.2 i h1 h2).2.1

theorem quiet_trNsBound {r : ProtocolSetup} {ms ms' : List Move} {sent : List HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms')) (hns : TR.TRNsBound r ms sent) :
    TR.TRNsBound r ms' sent :=
  TR.trNsBound_of_appendsOnlyExposure (toAppendsOnlyExposure h) hns

theorem quiet_trRecordStateInv {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {Z : TR.PureTRSlots} {g : Ghost} {ms ms' : List Move}
    {records : Participant → Option HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hrsi : TR.PureTRRecordStateInv interpretation r S Z g ms records) :
    TR.PureTRRecordStateInv interpretation r S Z g ms' records := by
  intro q b hqb
  obtain ⟨hq_mem, rec, st, stateIdx, hb, hget, hcur, hrel, hsk, hcanon, hks, hnd⟩ := hrsi q b hqb
  refine ⟨hq_mem, rec, st, stateIdx, hb, (quiet_getLocalState h _ _).trans hget,
    (quiet_isCurrentSnapshot h _).trans hcur, hrel, fun c hc k hk => ?_, hcanon, hks, hnd⟩
  obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hsk c hc k hk
  exact ⟨pk, rIdx, srcIdx, skIdx, seed, (quiet_eventLoggedAt h _ _).mpr hlog,
    (by unfold TripleRatchet.skippedKeyUsedB at hsu ⊢; rwa [quiet_someEventOnTraceB h]),
    (by unfold TripleRatchet.receiverKeyUsedB at hru ⊢; rwa [quiet_someEventOnTraceB h]),
    hgam, hsrk, hfind⟩

theorem quiet_pureAliceInitPending {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {b : HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hp : PureAliceInitPending interp r S g ms b) :
    PureAliceInitPending interp r S g ms' b := by
  obtain ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
    h1, h2, h3, hget, hcur, h6, h7, hek, hct, rest⟩ := hp
  exact ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
    h1, h2, h3, (quiet_getLocalState h _ _).trans hget,
    (quiet_isCurrentSnapshot h _).trans hcur, h6, h7,
    quiet_getMessageSentAt h hek, quiet_getMessageSentAt h hct, rest⟩

theorem quiet_pureCRecRel {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {p : Participant} {b : HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hc : PureCRecRel interp r S g ms p b) : PureCRecRel interp r S g ms' p b :=
  hc.elim (fun h1 => Or.inl (quiet_trRecordStateInv h h1))
    (fun ⟨hpa, h2⟩ => Or.inr ⟨hpa, quiet_pureAliceInitPending h h2⟩)

theorem quiet_availableStates {r : ProtocolSetup} {tr tr' : ExecTrace} (h : QuietExt tr tr')
    {st : TRState} (hst : st ∈ DY.Libsignal.Composed.Refinement.availableStates r tr') :
    st ∈ DY.Libsignal.Composed.Refinement.availableStates r tr :=
  availableStates_of_appendsOnlyExposure (toAppendsOnlyExposure h) hst

theorem quiet_cHist {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hc : CHist interp r S g ms) : CHist interp r S g ms' :=
  ⟨fun st hst => hc.1 st (quiet_availableStates h hst),
   fun st hst => hc.2.1 st (quiet_availableStates h hst),
   fun s pk n seed rIdx src i p₀ st₀ c₀ hlog hst hfor =>
     hc.2.2.1 s pk n seed rIdx src i p₀ st₀ c₀ ((quiet_eventLoggedAt h _ _).mp hlog)
       ((quietExt_st h src).symm.trans hst) hfor,
   fun st hst => hc.2.2.2 st (quiet_availableStates h hst)⟩

end PureXplQuiet

namespace RpkCli.XplQuiet

export Symbolic.Swarm.CREF.CliPure.PureXplQuiet (QStE QTrE QPqE QCE QuietExt
  quietExt_len quietExt_at?_lt at?_none_of_ge quietExt_refl quietExt_trans
  quietExt_of_noSessionEffect quietExt_of_movesFrom quietExt_st quietExt_tr
  q_getGlobalState_fst quiet_getLocalState q_all_congr_mem q_any_congr_mem
  quiet_isCurrentSnapshot quiet_someEventOnTraceB quiet_eventLoggedAt
  quiet_getMessageSentAt quiet_bobDoneBaseKeys quiet_trNsBound quiet_trRecordStateInv
  quiet_pureCRecRel quiet_availableStates quiet_cHist q_run_bind_fst)

abbrev quiet_aliceInitPending := @PureXplQuiet.quiet_pureAliceInitPending

end RpkCli.XplQuiet

namespace IniSndPure

namespace XplQuiet

export Symbolic.Swarm.CREF.CliPure.PureXplQuiet (QStE QTrE QCE QuietExt quietExt_len
  quietExt_at?_lt at?_none_of_ge quietExt_refl quietExt_trans
  quietExt_of_noSessionEffect quietExt_of_movesFrom quietExt_st quietExt_tr
  q_getGlobalState_fst quiet_getLocalState q_all_congr_mem q_any_congr_mem
  quiet_isCurrentSnapshot quiet_someEventOnTraceB quiet_eventLoggedAt
  quiet_getMessageSentAt quiet_bobDoneBaseKeys quiet_trNsBound quiet_trRecordStateInv
  quiet_pureAliceInitPending quiet_pureCRecRel quiet_availableStates quiet_cHist
  q_run_bind_fst)

end XplQuiet

theorem ini_pureCRecRelH_mono {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ms ms' : List Move}
    {p : Participant} {b : HwBytes}
    (hf : ∀ b', PureCRecRel interp r S g ms p b' → PureCRecRel interp r S g' ms' p b')
    (h : PureCRecRelH interp r S g ms p b) : PureCRecRelH interp r S g' ms' p b := by
  rcases h with h | ⟨rr, hrr, hp, h⟩
  · exact Or.inl (hf b h)
  · exact Or.inr ⟨rr, hrr, hp, hf _ h⟩

end IniSndPure

theorem pureCRelAt_quiet {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {acc blk : List MachineEvent} {g : Ghost} {ms₀ δ : List Move}
    (_hB : XplBlock interp r S who g ms₀ δ acc blk)
    (hquiet : MovesFrom (fun tr m => NoSessionEffect tr m) (runTraceMoves r ms₀) δ)
    (hsent : TR.sentBodies (acc ++ blk) = TR.sentBodies acc)
    (hrel : PureCRelAt interp r S g ms₀ records sent accepted acc) :
    PureCRelAt interp r S g (ms₀ ++ δ) records sent accepted (acc ++ blk) := by
  have hq : PureXplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ δ)) := by
    rw [TR.runTrace_append]; exact PureXplQuiet.quietExt_of_movesFrom _ δ hquiet
  have hbd := PureXplQuiet.quiet_bobDoneBaseKeys hq
  obtain ⟨hrec, ⟨hs, hns, hacc1, hacc2⟩, hhist, hrole⟩ := hrel
  exact ⟨fun p b hpb =>
      let ⟨hmem, hne, hc⟩ := hrec p b hpb
      ⟨hmem, hne, pureCRecRelH_mono (fun _ => PureXplQuiet.quiet_pureCRecRel hq) hc⟩,
    ⟨hs.trans hsent.symm, PureXplQuiet.quiet_trNsBound hq hns, hbd ▸ hacc1, hbd ▸ hacc2⟩,
    PureXplQuiet.quiet_cHist hq hhist,
    fun p st i hget => hrole p st i ((PureXplQuiet.quietExt_st hq i).symm.trans hget)⟩

theorem bks_quiet {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {records : Participant → Option HwBytes} {g : Ghost} {ms₀ δ : List Move}
    (hquiet : MovesFrom (fun tr m => NoSessionEffect tr m) (runTraceMoves r ms₀) δ)
    (hbks : BobRecordBaseKeyInSession interp r S g ms₀ records) :
    BobRecordBaseKeyInSession interp r S g (ms₀ ++ δ) records := by
  have hq : PureXplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ δ)) := by
    rw [TR.runTrace_append]; exact PureXplQuiet.quietExt_of_movesFrom _ δ hquiet
  exact bks_of_ext (newBobSinfo_of_noNewSt fun j hj => by
      rw [PureXplQuiet.quietExt_st hq j]; exact PureXplQuiet.at?_none_of_ge hj)
    (bks_rec_of_eq rfl) hbks

/-- Full `PureCRel` transfer across any call-boundary block `blk` whose explanations add no session
effect (`NoSessionEffect`), emit no `.send` events, and start with `.recv` or `.pt`. -/
theorem pureCRel_transfer_quiet {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {acc blk : List MachineEvent}
    (hhead : ∀ e ∈ blk.head?, eventKind e = .recv ∨ eventKind e = .pt)
    (hnosend : ∀ b, MachineEvent.send b ∉ blk)
    (hquiet_all : ∀ g ms₀ δ, XplBlock interp r S who g ms₀ δ acc blk →
      MovesFrom (fun tr m => NoSessionEffect tr m) (runTraceMoves r ms₀) δ)
    (hrel : PureCRel interp r S who ok records sent accepted acc) :
    PureCRel interp r S who ok records sent accepted (acc ++ blk) where
  oooAll := hrel.oooAll
  sendsFit := TR.sendsFit_append hrel.sendsFit fun b hb => absurd hb (hnosend b)
  bka := hrel.bka
  bkn := hrel.bkn
  clean := fun g ms hc => by
    obtain ⟨ms₀, δ, rfl, hpre_mp, hmatch⟩ :=
      matchedPrefix_split hc.matched hhead (matchedPrefix_prefix_reachable hc.matched)
    have hB : XplBlock interp r S who g ms₀ δ acc blk := ⟨hpre_mp, hc.matched.2.1, hmatch⟩
    have hq := hquiet_all g ms₀ δ hB
    have hsent : TR.sentBodies (acc ++ blk) = TR.sentBodies acc := by
      have hnil : TR.sentBodies blk = [] := by
        unfold TR.sentBodies
        exact List.filterMap_eq_nil_iff.mpr fun e he => by
          cases e with | send b => exact absurd he (hnosend b) | _ => rfl
      rw [TR.sentBodies_append, hnil, List.append_nil]
    obtain ⟨hat₀, hbks₀⟩ := hrel.clean g ms₀ (clean_prefix hpre_mp.2.2.2.2.2.length_eq hc)
    exact ⟨pureCRelAt_quiet hB hq hsent hat₀, bks_quiet hq hbks₀⟩

/-! ## `CoinSplit` Event-List Algebra -/

theorem coinSplit_append {τ₁ τ₁' τ₂ τ₂' : List MachineEvent} (h₁ : CoinSplit τ₁ τ₁')
    (h₂ : CoinSplit τ₂ τ₂') : CoinSplit (τ₁ ++ τ₂) (τ₁' ++ τ₂') := by
  induction h₁ with
  | nil => exact h₂
  | keep hne _ ih => exact .keep hne ih
  | split hne hpref _ ih => rw [List.append_assoc]; exact .split hne hpref ih

theorem coinSplit_refl_of_no_rng {evs : List MachineEvent} (hno : ∀ e ∈ evs, ∀ b, e ≠ .rng b) :
    CoinSplit evs evs := by
  induction evs with
  | nil => exact .nil
  | cons e tl ih =>
    exact .keep (hno e (List.mem_cons_self ..))
      (ih fun e' he' => hno e' (List.mem_cons_of_mem _ he'))

theorem coinSplit_leaks {leaks : List MachineEvent} (hleaks : ∀ e ∈ leaks, ∃ k, e = .leak k) :
    CoinSplit leaks leaks :=
  coinSplit_refl_of_no_rng fun e he _ => let ⟨_, h⟩ := hleaks e he; h ▸ by rintro ⟨⟩

private theorem coinSplit_cliEntry_pieces (c : CliCall) {pieces : List HwBytes}
    (hne : ∀ p ∈ pieces, p ≠ []) (hpref : pieces.flatten <+: c.coins) :
    CoinSplit (cliEntryEvents c) ([cliInputEvent c] ++ pieces.map MachineEvent.rng) := by
  rw [cliEntryEvents_eq]
  refine .keep ?_ (by simpa using CoinSplit.split hne hpref CoinSplit.nil)
  rcases c with ⟨_, _ | _ | _, _ | _, _, _⟩ <;> rintro _ ⟨⟩

theorem coinSplit_cliEntry_drop_rng (c : CliCall) :
    CoinSplit (cliEntryEvents c) [cliInputEvent c] := by
  simpa using coinSplit_cliEntry_pieces c (pieces := []) (fun _ h => nomatch h) List.nil_prefix

theorem coinSplit_cliEntry_one_piece (c : CliCall) {d : HwBytes} (hne : d ≠ [])
    (hpref : d <+: c.coins) :
    CoinSplit (cliEntryEvents c) [cliInputEvent c, .rng d] :=
  coinSplit_cliEntry_pieces c (pieces := [d])
    (fun _ hp => (List.mem_singleton.mp hp) ▸ hne) (by simpa using hpref)

end

end Symbolic.Swarm.CREF.CliPure

namespace Symbolic.Swarm.CREF.CliPure.SndPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.CREF.CliPure.IniSndPure Symbolic.Swarm.CREF.SendWire
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)

abbrev PureRecPending : HwBytes → Prop := TR.PureRecPending

theorem pureCRecRelH_single {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {p : Participant} {rec : HwBytes}
    (h : PureCRecRelH interp r S g ms p rec) (hss : SingleSession rec) :
    PureCRecRel interp r S g ms p rec := by
  rcases h with h | ⟨rr', hrr', hprev_ne, _⟩
  · exact h
  · obtain ⟨rr, hrr, hprev_eq⟩ := hss
    have hprev := congrArg RecordRec.previous (TR.recordBytes_injective (hrr.symm.trans hrr'))
    exact absurd (hprev.symm.trans hprev_eq) hprev_ne

theorem snd_callStarts_ret (pt msg : HwBytes) {mid : List MachineEvent}
    (hmid : ∃ coins : HwBytes, (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) :
    callStarts ((MachineEvent.pt pt :: mid) ++ [.send msg]) = [.pt pt] := by
  obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hmid <;> rfl

theorem snd_ret_sendsFit (pt : HwBytes) {mid : List MachineEvent}
    (hmid : ∃ coins : HwBytes, (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins]))
    {msg : HwBytes} (hlt : msg.length < 2 ^ 64) :
    TR.SendsFit ((MachineEvent.pt pt :: mid) ++ [.send msg]) := by
  intro b hb; obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hmid <;> simp at hb <;> subst hb <;> omega

theorem not_aliceInitPending_of_not_recPending {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {rec : HwBytes}
    (hnpend : ¬ PureRecPending rec) : ¬ PureAliceInitPending interpretation r S g ms rec := by
  intro ⟨sess, _, _, _, _, _, _, _, _, _, _, hcanon, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hppk, _⟩
  exact hnpend ⟨sess, hcanon, by rw [hppk]; rfl⟩

theorem snd_fail_blockHead (pt : HwBytes) (mid : List MachineEvent) :
    ∀ e ∈ (MachineEvent.pt pt :: mid).head?, eventKind e = .recv ∨ eventKind e = .pt := by
  intro e he; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
  subst he; exact Or.inr rfl

theorem snd_ret_tail_kinds (msg : HwBytes) {mid : List MachineEvent}
    (hmid : ∃ coins : HwBytes, (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) :
    ∀ e ∈ mid ++ [MachineEvent.send msg],
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
  intro e he
  rcases hmid with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp at he <;>
    first | (subst he; simp [eventKind]) | (rcases he with rfl | rfl <;> simp [eventKind])

theorem snd_coins_eq_of_mid {mid : List MachineEvent} {c₁ c₂ : HwBytes}
    (h₁ : (c₁ = [] ∧ mid = []) ∨ (c₁ ≠ [] ∧ mid = [.rng c₁]))
    (h₂ : (c₂ = [] ∧ mid = []) ∨ (c₂ ≠ [] ∧ mid = [.rng c₂])) : c₁ = c₂ := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ <;> rcases h₂ with ⟨rfl, h⟩ | ⟨_, h⟩ <;> simp_all

theorem snd_roleSnapshots_quiet {r : ProtocolSetup} {ms₀ δ : List Move}
    (hq : MovesFrom NoSessionEffect (runTraceMoves r ms₀) δ)
    (hrole : RoleSnapshots r (runTraceMoves r ms₀)) :
    RoleSnapshots r (runTraceMoves r (ms₀ ++ δ)) := by
  rw [runTrace_append]; exact roleSnapshots_of_movesFrom_noSessionEffect hq hrole

section SndQuiet
open XplSteps
open TripleRatchet (TRState)

theorem xquiet_messageEncryptAbort (me : Participant) (si : Nat) :
    XQuiet (TripleRatchet.messageEncryptAbort me si) :=
  xquiet_bind (xquiet_of_fix (xfix_getLocalState _ _)) fun _ =>
    xquiet_bind (xquiet_genRand _) fun _ => xquiet_of_fix xfix_failure

private def XLastSent (n : Nat) (t : ExecTrace) : Prop :=
  n < t.length ∧ ∃ w, t.getMessageSentAt (t.length - 1) = some w

private theorem xmix_messageEncrypt (me : Participant) (si cl pq : Nat) :
    XMix XLastSent (TripleRatchet.messageEncrypt me si cl pq) := by
  have hA : QAnti XLastSent := fun _ _ _ hle ⟨hlt, h⟩ => ⟨Nat.lt_of_le_of_lt hle hlt, h⟩
  have hstore : ∀ (st : TRState), XTotal (PersistentLocalState.storeLocalState me st) :=
    fun st tr => ⟨tr.length, by
      simp only [DY.PersistentLocalState.storeLocalState_eq_1,
        DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]⟩
  have hsend : ∀ (b : DY.Bytes), XEst XLastSent (DY.Network.sendMessage b) := fun b tr => by
    dsimp only [XEst, XLastSent]
    rw [show ((DY.Network.sendMessage b).run tr).2.val = tr.append (⟨b⟩ : DY.Network.ExecEntryT) by
      simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]]
    have hlen : (tr.append (⟨b⟩ : DY.Network.ExecEntryT)).length = tr.length + 1 := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    exact ⟨by omega, b, by rw [hlen, Nat.add_sub_cancel, DY.Trace.getMessageSentAt_eq_1,
      DY.Trace.at?_append tr (⟨b⟩ : DY.Network.ExecEntryT)]⟩
  unfold TripleRatchet.messageEncrypt TripleRatchet.logMessageKeyAndStore
  exact xmix_bind_quiet hA (xquiet_of_fix (xfix_getLocalState _ _)) fun _ =>
    xmix_bind_quiet hA (xquiet_of_fix (xfix_guard _)) fun _ =>
    xmix_bind_quiet hA (xquiet_genRand _) fun _ =>
    xmix_bind_quiet hA (xquiet_genRand _) fun _ =>
    xmix_bind_quiet hA (xquiet_sendMessage _) fun _ =>
    xmix_bind_quiet hA (xquiet_of_fix (xfix_receiveMessage _)) fun _ =>
    xmix_of_est (xest_bind_total hA (xtotal_logEvent_tr _) fun _ =>
      xest_bind_total hA (xtotal_bind (xtotal_logEvent_tr _) fun _ => hstore _) fun _ => hsend _)

end SndQuiet

theorem noSessionEffect_of_no_send {m : Move} {tr : ExecTrace} (hk : SendKind m)
    (_ha : m.LogsSessionCompletion tr) (hnosend : ∀ v ∈ m.vis tr, v.kind ≠ .send) :
    NoSessionEffect tr m := by
  cases m <;> try exact False.elim hk
  case encryptAbort me si =>
    exact XplSteps.xpl_noEff_of_quietFrom (XplSteps.xquiet_bind (xquiet_messageEncryptAbort me si)
      (fun _ => XplSteps.xquiet_of_fix (XplSteps.xfix_pure _)) tr)
  case encryptFail me si cl =>
    refine XplSteps.xpl_noEff_of_quietFrom ?_
    rcases encryptFail_next_cases me si cl tr with h | ⟨_, h⟩
    · rw [h]; exact XplSteps.xquietFrom_self tr
    · rw [h]
      exact XplSteps.xquietFrom_trans (DY.Trace.append_le _ _)
        (XplSteps.xquietFrom_trans (DY.Trace.append_le _ _)
          (XplSteps.xquietFrom_append tr _ rfl rfl rfl rfl)
          (XplSteps.xquietFrom_append _ _ rfl rfl rfl rfl))
        (XplSteps.xquietFrom_append _ _ rfl rfl rfl rfl)
  case encrypt me si cl pq w =>
    have hmix : XplSteps.XQuietFrom tr.length ((Move.encrypt me si cl pq w).next tr) ∨
        XLastSent tr.length ((Move.encrypt me si cl pq w).next tr) :=
      XplSteps.xmix_bind_fix (xmix_messageEncrypt me si cl pq) (fun _ => XplSteps.xfix_pure _) tr
    rcases hmix with hq | ⟨hlt, msg, hmsg⟩
    · exact XplSteps.xpl_noEff_of_quietFrom hq
    · exfalso
      have hls : lastSent tr ((Move.encrypt me si cl pq w).next tr) = some msg := by
        unfold lastSent; simp [hlt, hmsg]
      have hmem : ∀ v, v ∈ encSend tr ((Move.encrypt me si cl pq w).next tr) w → v.kind ≠ .send :=
        fun v hv => hnosend v (by
          rw [xpl_vis_eq]; dsimp only [xpl_ownVis, encVis]
          exact List.mem_append_left _ (List.mem_append_right _ hv))
      cases w with
      | none => exact hmem ⟨.send, [msg], .whisper, none⟩ (by simp [encSend, hls]) rfl
      | some ec =>
        rcases ec with ⟨e, c⟩
        exact hmem ⟨.send, received tr [e, c] ++ [msg], .preKeySend, none⟩
          (by simp [encSend, hls]) rfl

theorem snd_ret_blockHead (pt msg : HwBytes) (mid : List MachineEvent) :
    ∀ e ∈ (((MachineEvent.pt pt :: mid) ++ [MachineEvent.send msg]).head?),
      eventKind e = .recv ∨ eventKind e = .pt :=
  fun e he => snd_fail_blockHead pt (mid ++ [MachineEvent.send msg]) e he

theorem snd_ret_blockShape (pt msg : HwBytes) (mid : List MachineEvent)
    (hmid : ∃ coins : HwBytes, (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) :
    SendBlockShape ((MachineEvent.pt pt :: mid) ++ [MachineEvent.send msg]) where
  head := ⟨pt, rfl⟩
  tail := by
    intro e he; obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hmid <;> simp at he
    · subst he; exact Or.inr rfl
    · rcases he with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl

theorem snd_ret_noAccept (pt msg : HwBytes) (mid : List MachineEvent)
    (hmid : ∃ coins : HwBytes, (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) :
    ∀ e ∈ ((MachineEvent.pt pt :: mid) ++ [MachineEvent.send msg]), eventKind e ≠ .accept := by
  intro e he; obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hmid <;> simp at he
  · rcases he with rfl | rfl <;> nofun
  · rcases he with rfl | rfl | rfl <;> nofun

private theorem snd_quietPre {r : ProtocolSetup} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) :
    XplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ pre)) := by
  rw [TR.runTrace_append]
  exact XplQuiet.quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)

private theorem snd_quietPost {r : ProtocolSetup} {ms₀ pre post : List Move} {m : Move}
    (hpost : MovesFrom InvisibleNoEffect (m.next (runTraceMoves r (ms₀ ++ pre))) post) :
    XplQuiet.QuietExt (runTraceMoves r ((ms₀ ++ pre) ++ [m]))
      (runTraceMoves r (((ms₀ ++ pre) ++ [m]) ++ post)) := by
  have hpost' : MovesFrom InvisibleNoEffect (runTraceMoves r ((ms₀ ++ pre) ++ [m])) post := by
    rwa [TR.runTrace_snoc]
  rw [TR.runTrace_append r _ post]
  exact XplQuiet.quietExt_of_movesFrom _ post (movesFrom_mono (fun _ _ h => h.2) _ _ hpost')

theorem snd_cHist_step (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms₀ pre post : List Move)
    (p : Participant) (stateIdx cLen pqIdx : Nat) (wrap : Option (Nat × Nat))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt p stateIdx cLen pqIdx wrap).next (runTraceMoves r (ms₀ ++ pre))) post)
    (hH : CHist interpretation r S g ms₀) :
    CHist interpretation r S g (ms₀ ++ (pre ++ .encrypt p stateIdx cLen pqIdx wrap :: post)) := by
  set mv := Move.encrypt p stateIdx cLen pqIdx wrap
  obtain ⟨hrk, hlow, hskip, hinv⟩ := XplQuiet.quiet_cHist (snd_quietPre hpre) hH
  have hstep : ∀ {P : TripleRatchet.TRState → Prop},
      (∀ st ∈ availableStates r (runTraceMoves r (ms₀ ++ pre)), P st) →
      TR.RecvHistStep2.RecvDetermined P →
      ∀ st ∈ availableStates r (runTraceMoves r ((ms₀ ++ pre) ++ [mv])), P st :=
    fun hall hdet st hst => by
      rw [TR.runTrace_snoc] at hst
      exact TR.RecvHistStep2.forall_availableStates_of_traceStatesP r
        (TR.RecvHistStep2.traceStatesP_encrypt_next hdet p stateIdx cLen pqIdx wrap
          (TR.RecvHistStep2.traceStatesP_runTrace_of_forall r _ hall)) st hst
  have hH2 : CHist interpretation r S g ((ms₀ ++ pre) ++ [mv]) :=
    ⟨hstep hrk (fun _ _ hrecv h1 c hc => h1 c (hrecv ▸ hc)),
     hstep hlow (TR.recvDetermined_recvRkNotLowP interpretation S g),
     RpkCli.Skr.skippedInstallByteFresh_encrypt' interpretation S g r _ p stateIdx cLen pqIdx
       wrap hskip,
     TR.RecvHistStep2.recvHistInvTR_encrypt p stateIdx cLen pqIdx wrap hinv⟩
  rw [show ms₀ ++ (pre ++ mv :: post) = ((ms₀ ++ pre) ++ [mv]) ++ post by simp]
  exact XplQuiet.quiet_cHist (snd_quietPost hpost) hH2

theorem snd_encrypt_pqIdx {r : ProtocolSetup} {ms₀ pre post : List Move}
    {p : Participant} {stateIdx cLen pqIdx : Nat} {wrap : Option (Nat × Nat)}
    (h : ownSaltsFrom (setupTrace r)
      (ms₀ ++ (pre ++ .encrypt p stateIdx cLen pqIdx wrap :: post)) = true) :
    pqIdx = (runTraceMoves r (ms₀ ++ pre)).length + 2 := by
  rw [← List.append_assoc, ownSaltsFrom_append] at h
  have h2 := (Bool.and_eq_true _ _).mp h |>.2
  simp only [ownSaltsFrom, Bool.and_eq_true] at h2; exact beq_iff_eq.mp h2.1

@[expose] def wrapVisEntry (tr : ExecTrace) (wrap : Option (Nat × Nat)) (v : VisEntry) : VisEntry :=
  match v.kind, wrap with
  | .send, some (e, c) => ⟨.send, received tr [e, c] ++ v.terms, .preKeySend, none⟩
  | _, _ => v

theorem visOf_encrypt_wrap_eq (me : Participant) (stateIdx coinsLen pqIdx : Nat)
    (wrap : Option (Nat × Nat)) (tr : ExecTrace) :
    (Move.encrypt me stateIdx coinsLen pqIdx wrap).vis tr =
      ((Move.encrypt me stateIdx coinsLen pqIdx none).vis tr).map (wrapVisEntry tr wrap) := by
  rw [xpl_vis_eq, xpl_vis_eq]; dsimp only [xpl_ownVis, encVis]
  set tr' := (Move.encrypt me stateIdx coinsLen pqIdx none).next tr
  simp only [↓reduceIte, List.map_append]
  have henc : ∀ r, (encDraws r).map (wrapVisEntry tr wrap) = encDraws r := fun r => by
    match r with | [] | [(_, _)] => rfl | (_, _) :: (_, _) :: _ => simp [encDraws, wrapVisEntry, rngEntry]
  have hsend : (encSend tr tr' none).map (wrapVisEntry tr wrap) = encSend tr tr' wrap := by
    unfold encSend wrapVisEntry; cases wrap <;> cases lastSent tr tr' <;> rfl
  have hexp : ∀ l : List VisEntry, (∀ v ∈ l, v.kind = .leak) →
      l.map (wrapVisEntry tr wrap) = l := fun l hl => by
    induction l with
    | nil => rfl
    | cons v _ ih =>
      simp [wrapVisEntry, hl v List.mem_cons_self, ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
  rw [henc, hsend, hexp _ (fun _ hv => xpl_exposures_kind hv)]; rfl

theorem snd_encrypt_next_eq_self_of_not {p : Participant} {stateIdx cLen pqIdx : Nat}
    {wrap : Option (Nat × Nat)} {tr : ExecTrace}
    (h : ∀ st, ((PersistentLocalState.getLocalState p stateIdx :
      Traceful TripleRatchet.TRState).run tr).1 = some st → st.ns = TripleRatchet.u32Max) :
    (Move.encrypt p stateIdx cLen pqIdx wrap).next tr = tr := by
  change ((TripleRatchet.messageEncrypt p stateIdx cLen pqIdx >>= fun _ => pure ()).run tr).2.val = tr
  unfold TripleRatchet.messageEncrypt; rw [Traceful.run_bind, Traceful.run_bind]
  rcases hst : ((PersistentLocalState.getLocalState p stateIdx :
      Traceful TripleRatchet.TRState).run tr) with ⟨o, t, ht⟩
  have ht_eq : t = tr := by have h2 := getLocalState_run_eq_self p stateIdx tr; rw [hst] at h2; exact h2
  subst ht_eq
  cases o with
  | none => rfl
  | some st =>
    have hns := h st (by rw [hst]); dsimp only
    rw [show (_root_.guard (st.ns ≠ TripleRatchet.u32Max) : Traceful Unit) = failure by
      simp [_root_.guard, hns]]
    simp only [Traceful.run_bind, Traceful.run_failure]

theorem snd_encrypt_vis_match {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {p : Participant}
    {stateIdx cLen : Nat} {wrap : Option (Nat × Nat)} {pt msg coins : HwBytes}
    {mid : List MachineEvent}
    (hm : List.Forall₂ (EventMatchesEntry interpretation r S g) ((.pt pt :: mid) ++ [.send msg])
      ((Move.encrypt p stateIdx cLen (tr.length + 2) wrap).vis tr))
    (hmid : (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins])) :
    (∃ st, ((PersistentLocalState.getLocalState p stateIdx :
        Traceful TripleRatchet.TRState).run tr).1 = some st ∧ st.ns ≠ TripleRatchet.u32Max) ∧
    gamma interpretation S g (randTerm tr.length 32) = pt ∧
    gamma interpretation S g (randTerm (tr.length + 1) cLen) = coins := by
  have hex : ∃ st, ((PersistentLocalState.getLocalState p stateIdx :
      Traceful TripleRatchet.TRState).run tr).1 = some st ∧ st.ns ≠ TripleRatchet.u32Max := by
    by_contra hnot
    have hnext := snd_encrypt_next_eq_self_of_not (p := p) (stateIdx := stateIdx)
      (cLen := cLen) (pqIdx := tr.length + 2) (wrap := wrap) (tr := tr)
      (fun st hst => Decidable.of_not_not fun hns => hnot ⟨st, hst, hns⟩)
    rw [xpl_vis_eq] at hm; dsimp only [xpl_ownVis, encVis] at hm; rw [hnext] at hm
    have hls : lastSent tr tr = none := by unfold lastSent; simp
    simp [newRandoms, exposures, encSend, newIndices, hls, encDraws] at hm
  obtain ⟨st, hst, hns⟩ := hex; refine ⟨⟨st, hst, hns⟩, ?_⟩
  rw [visOf_encrypt_wrap_eq] at hm
  by_cases hc0 : cLen = 0
  · subst hc0; rw [visOf_encrypt_zero hst hns] at hm
    rcases hmid with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.forall₂_cons] at hm
      exact ⟨List.head_eq_of_cons_eq hm.1.2, gamma_randTerm_zero interpretation S g (tr.length + 1)⟩
    · exact absurd hm.length_eq (by simp)
  · rw [visOf_encrypt_ne_zero hst hns hc0] at hm
    rcases hmid with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · exact absurd hm.length_eq (by simp)
    · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.forall₂_cons] at hm
      exact ⟨List.head_eq_of_cons_eq hm.1.2, List.head_eq_of_cons_eq hm.2.1.2⟩

end Symbolic.Swarm.CREF.CliPure.SndPure
