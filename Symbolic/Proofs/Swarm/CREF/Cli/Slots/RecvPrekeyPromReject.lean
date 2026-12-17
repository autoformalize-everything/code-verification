/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.World.TopPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.AcceptCliPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.ModelSplit

/-!
# Promote Pre-Key Receive Reject, Stop, and Turn-Update Lemmas

Proves `CoinSplit`, `MatchedPrefix`, `Clean`, `PureCRel`, and `COpkRelC` preservation for rejected
or stopped promote pre-key `recv` calls (`rpkProm_reject_live`), dispatching parseable pre-key
wires through `Sanitize.sanitizeMoves` and unparseable wires through bare `Move.reject []`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli
open Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (oneTimePreKeyFile)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot CliCall CliTurn CoinSplit
  cliEntryEvents cliExitEvents sessionPathOf)

/-! ## `CoinSplit` Helpers -/

theorem coinSplit_rpkProm_reject {c : CliCall} {peer : CryptoVerification.SignalSession.Address}
    (hcmd : c.cmd = .recv peer) {code : Nat} (hne : code ≠ 0) (out : HwBytes) :
    CoinSplit (cliEntryEvents c ++ cliExitEvents c code out) [.recv c.stdin] := by
  have hexit : cliExitEvents c code out = [] := by
    rcases code with _ | _; exact absurd rfl hne; cases c.cmd <;> rfl
  rw [hexit, List.append_nil]
  simpa [cliInputEvent, hcmd] using coinSplit_cliEntry_drop_rng c

theorem coinSplit_rpkProm_accept_nil {c : CliCall}
    {peer : CryptoVerification.SignalSession.Address} (hcmd : c.cmd = .recv peer) (out : HwBytes) :
    CoinSplit (cliEntryEvents c ++ cliExitEvents c 0 out) (promAccBlk c.stdin [] out) := by
  have hent : CoinSplit (cliEntryEvents c) [.recv c.stdin] := by
    simpa [cliInputEvent, hcmd] using coinSplit_cliEntry_drop_rng c
  have hexit : CoinSplit (cliExitEvents c 0 out) [.accept out] := by
    simp only [cliExitEvents, hcmd]; exact coinSplit_refl_of_no_rng (by simp)
  simpa [promAccBlk] using coinSplit_append hent hexit

theorem coinSplit_rpkProm_accept_rng {c : CliCall}
    {peer : CryptoVerification.SignalSession.Address}
    (hcmd : c.cmd = .recv peer) (hlen : c.coins.length = 32) (out : HwBytes) :
    CoinSplit (cliEntryEvents c ++ cliExitEvents c 0 out)
      (promAccBlk c.stdin [.rng c.coins] out) := by
  have hne : c.coins ≠ [] := fun h => by rw [h] at hlen; cases hlen
  have hent : CoinSplit (cliEntryEvents c) [.recv c.stdin, .rng c.coins] := by
    simpa [cliInputEvent, hcmd] using coinSplit_cliEntry_one_piece c hne (List.prefix_refl c.coins)
  have hexit : CoinSplit (cliExitEvents c 0 out) [.accept out] := by
    simp only [cliExitEvents, hcmd]; exact coinSplit_refl_of_no_rng (by simp)
  simpa [promAccBlk] using coinSplit_append hent hexit

/-! ## Pre-Key Reject Preservation -/

private theorem callStarts_fail_blk {acc : List MachineEvent} (b : HwBytes) (ds : List HwBytes) :
    callStarts (acc ++ (.recv b :: ds.map MachineEvent.rng)) = callStarts acc ++ [.recv b] := by
  have hnil : (ds.map MachineEvent.rng).filter
      (fun e => eventKind e == .recv || eventKind e == .pt) = [] := by
    induction ds with | nil => rfl | cons _ _ ih => exact ih
  unfold callStarts
  rw [List.filter_append, List.filter_cons_of_pos (by simp [eventKind]), hnil]

private theorem rpkProm_fail_quiet {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₀ δ : List Move}
    {acc : List MachineEvent} {b : HwBytes}
    (hB : XplBlock interp r S who g ms₀ δ acc [.recv b]) :
    MovesFrom (fun tr m => NoSessionEffect tr m) (runTraceMoves r ms₀) δ := by
  have hhead : ∀ e ∈ ([MachineEvent.recv b]).head?, eventKind e = .recv ∨ eventKind e = .pt :=
    fun e he => by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact Or.inl rfl
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, ha, hm⟩, hpost⟩ :=
    xpl_oneMove hB hhead (by simp) (by simp)
  have hm_noEff : NoSessionEffect (runMoves pre (runTraceMoves r ms₀)).1 m := by
    obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hm rfl
    have hrk : RecvHeadKind m := xpl_recvHeadKind m _ hv (by simpa [eventKind] using hvk)
    have hlen_vis : (m.vis (runMoves pre (runTraceMoves r ms₀)).1).length < 35 := by
      rw [← xpl_forall₂_length hm]; simp
    have hnoacc_vis : ∀ w ∈ m.vis (runMoves pre (runTraceMoves r ms₀)).1, w.kind ≠ .accept :=
      fun w hw => by
        obtain ⟨e, he, hew⟩ := xpl_forall₂_mem_right hm w hw
        rw [xpl_kind_of_matches hew]
        simp only [List.mem_singleton] at he; subst he; simp [eventKind]
    cases m
    case aliceStart => exact noSessionEffect_aliceStart_short ha hlen_vis
    case bobStart | decrypt | decryptSkipped | reject =>
      exact noSessionEffect_of_no_accept trivial ha hnoacc_vis
    all_goals exact False.elim hrk
  exact (movesFrom_append _ pre (m :: post) _).2
    ⟨movesFrom_mono (fun _ _ h => h.2) _ _ hpre, hm_noEff,
      movesFrom_mono (fun _ _ h => h.2) _ _ hpost⟩

private theorem clearStuckWrap_prekeyPath?_imp {tr : ExecTrace} {m : Move} {promote : Bool}
    (hp : (Sanitize.clearStuckWrap tr m).prekeyPath? = some promote) :
    m.prekeyPath? = some promote := by
  cases m <;> simp only [Sanitize.clearStuckWrap, Move.prekeyPath?] at hp ⊢
  case bobStart => exact hp
  case decrypt => revert hp; cases (tr.getMessageSentAt _).isSome <;> simp
  case decryptSkipped => revert hp; cases (tr.getMessageSentAt _).isSome <;> simp
  all_goals cases hp

theorem rpkProm_sanitize_clean {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} (hc : Clean interp r S who ok g ms acc) :
    Clean interp r S who ok g (Sanitize.sanitizeMoves (setupTrace r) ms) acc := by
  let ms_s := Sanitize.sanitizeMoves (setupTrace r) ms
  have hpath_s : PathFaithful interp r S g ms_s acc := by
    intro i m' promote b' p hi hpath hcall hparse
    rw [Sanitize.getElem?_sanitizeMoves] at hi
    rcases hmi : ms[i]? with _ | m
    · simp [hmi] at hi
    · simp only [hmi, Option.map_some, Option.some.injEq] at hi; subst hi
      simp only [ms_s, Sanitize.sanitizeMoves_take, Sanitize.runVis_sanitizeMoves,
        Sanitize.runTrace_sanitizeMoves] at hcall ⊢
      exact hc.matched.2.2.2.1 i m promote b' p hmi
        (clearStuckWrap_prekeyPath?_imp hpath) hcall hparse
  exact ⟨⟨⟨hc.matched.1, Sanitize.modelRun_sanitizeMoves hc.matched.2.1,
    Sanitize.roleFaithful_sanitizeMoves hc.matched.2.2.1, hpath_s,
    Sanitize.readFaithful_sanitizeMoves hc.matched.2.2.2.2.1,
    by simpa [ms_s] using hc.matched.2.2.2.2.2⟩,
    Sanitize.outcomeFaithful_sanitizeMoves hc.1.2⟩,
    mt Sanitize.readCollision_sanitizeMoves_iff.mp hc.2⟩

theorem rpkProm_sanitize_path_fail {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} (b : HwBytes) (ds : List HwBytes)
    (hc : Clean interp r S who ok g ms acc) :
    PathFaithful interp r S g (Sanitize.sanitizeMoves (setupTrace r) ms)
      (acc ++ (.recv b :: ds.map MachineEvent.rng)) := by
  have hc_s := rpkProm_sanitize_clean hc
  intro i m' promote b' p hi hpath hcall hparse
  have hk := Sanitize.callCount_take_lt_of_sanitizeMoves_prekeyPath? hc.matched hi hpath
  rw [callStarts_fail_blk, List.getElem?_append_left hk] at hcall
  exact hc_s.matched.2.2.2.1 i m' promote b' p hi hpath hcall hparse

/-- Preserves `MatchedPrefix`, `Clean`, `PureCRel`, and `COpkRelC` across a rejected or stopped
`recv` input `b`, dispatching on `parsePreKeyWire b`. -/
theorem rpkProm_reject_live {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t : CliTurn} {accepted : List HwBytes} {acc : List MachineEvent} (b : HwBytes)
    (hlive : CliLiveAt interp r S who ok t accepted acc) :
    (∃ g' ms', MatchedPrefix interp r S who g' ms' (acc ++ [.recv b])) ∧
    (ok (callStarts acc).length = false →
      (∃ g' ms', Clean interp r S who ok g' ms' (acc ++ [.recv b])) ∧
      PureCRel interp r S who ok (t.leakRecords r) t.sent accepted (acc ++ [.recv b]) ∧
      COpkRelC interp r S who ok (t.opkUsed r) (acc ++ [.recv b])) := by
  obtain ⟨⟨g, ms, hc⟩, hrel, hopk⟩ := hlive
  have hprep : ∃ ms₀, Clean interp r S who ok g ms₀ acc ∧
      PathFaithful interp r S g ms₀ (acc ++ [.recv b]) := by
    cases hparse : parsePreKeyWire b with
    | some _ =>
      exact ⟨Sanitize.sanitizeMoves (setupTrace r) ms, rpkProm_sanitize_clean hc,
        rpkProm_sanitize_path_fail b [] hc⟩
    | none =>
      refine ⟨ms, hc, fun i m' promote b' p hi hpath hcall hpw => ?_⟩
      rw [show callStarts (acc ++ [.recv b]) = callStarts acc ++ [.recv b] by
        simpa only [List.map_nil] using callStarts_fail_blk (acc := acc) b []] at hcall
      by_cases hk : callCount (runVis r (ms.take i)) < (callStarts acc).length
      · rw [List.getElem?_append_left hk] at hcall
        exact hc.matched.2.2.2.1 i m' promote b' p hi hpath hcall hpw
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at hcall
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hk) with hEq | hGt
        · rw [← hEq, Nat.sub_self] at hcall
          simp only [List.getElem?_cons_zero, Option.some.injEq, MachineEvent.recv.injEq] at hcall
          subst hcall; rw [hparse] at hpw; cases hpw
        · rw [List.getElem?_eq_none (by simp; omega)] at hcall; cases hcall
  obtain ⟨ms₀, hc₀, hpf⟩ := hprep
  refine ⟨⟨g, ms₀ ++ [.reject []],
      Symbolic.Swarm.Leaves.IC12Stage1MP.matchedPrefix_snoc_reject b [] hc₀.matched hpf⟩,
    fun hok => ?_⟩
  have hhead : ∀ e ∈ ([MachineEvent.recv b]).head?, eventKind e = .recv ∨ eventKind e = .pt :=
    fun e he => by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact Or.inl rfl
  have hnoacc : ∀ e ∈ ([MachineEvent.recv b] : List MachineEvent), eventKind e ≠ .accept :=
    fun e he => by
      simp only [List.mem_singleton] at he; subst he; simp [eventKind]
  have hc' := Symbolic.Swarm.Leaves.IC12Stage1MP.clean_snoc_reject b [] ⟨hc₀.1, hc₀.2⟩ hpf hok
  exact ⟨⟨g, ms₀ ++ [.reject []], ⟨hc'.1, hc'.2⟩⟩,
    pureCRel_transfer_quiet hhead (by simp) (fun _ _ _ hB => rpkProm_fail_quiet hB) hrel,
    cOpkRelC_of_no_accept' hopk id hhead hnoacc⟩

/-! ## `CliTurn.after` Transitions on Rejected `recv` -/

theorem after_unchanged_of_recv_reject {r : ProtocolSetup} {t : CliTurn} {c : CliCall}
    {peer : CryptoVerification.SignalSession.Address}
    (hcmd : c.cmd = .recv peer) {code : Nat} (hne : code ≠ 0) (out : HwBytes)
    (files : DirectorySnapshot)
    (hsess : files (sessionPathOf r c.party) = t.dirs c.party (sessionPathOf r c.party))
    (hopk : c.party = r.bob →
      files (oneTimePreKeyFile r.opkId) = t.dirs r.bob (oneTimePreKeyFile r.opkId)) :
    (t.after r c code out files).records r = t.records r ∧
    (t.after r c code out files).leakRecords r = t.leakRecords r ∧
    (t.after r c code out files).sent = t.sent ∧
    (t.after r c code out files).opkUsed r = t.opkUsed r := by
  have hrec : (t.after r c code out files).records r = t.records r := by
    funext q; by_cases hqc : q = c.party
    · subst hqc; simp [CliTurn.records, CliTurn.after, hsess]
    · simp [CliTurn.records, CliTurn.after, hqc]
  have hleak : (t.after r c code out files).leakRecords r = t.leakRecords r := by
    funext q; unfold CliTurn.leakRecords; rw [hrec]; simp [CliTurn.after, hne]
  have hopk' : (t.after r c code out files).opkUsed r = t.opkUsed r := by
    by_cases hbc : r.bob = c.party
    · simp only [CliTurn.opkUsed, CliTurn.after, hbc, ↓reduceIte, scrub_oneTimePreKeyFile]
      rw [hopk hbc.symm, hbc]
    · simp [CliTurn.opkUsed, CliTurn.after, hbc]
  exact ⟨hrec, hleak, by simp [CliTurn.after, hcmd], hopk'⟩

end Symbolic.Swarm.CREF.Cli
